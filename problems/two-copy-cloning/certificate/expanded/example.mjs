// Exact tests for Shifted Gram squares for two-copy quantum cloning.
// Run node example.mjs with Node.js 24. No package installation is needed.
// Based on the independent cubic-field check by the mathematics reviewer.
// This reproducible sample checks the lower example and identities on it.
// It does not read the large integer factors or verify their expansion.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'

const report = {
  scriptSha256: createHash('sha256').update(readFileSync(new URL(import.meta.url))).digest('hex'),
  limits: 'Lower-strategy identities and displayed totals only. No factor files, elimination or upper-bound replay.',
}
const range = n => Array.from({length: n}, (_, k) => k)
function generator(seed) {
  // Only the sample indices use Numbers here. All products fit in 53 bits.
  return n => {
    seed = (seed * 48271) % 2147483647
    return Math.floor(seed * n / 2147483647)
  }
}

// A basis index has bits R1 R2 A1 A2 EA B1 B2 EB.
// The contraction rows use q1 q2 untested1 untested2 EA EB.
const id = range(8)
const P = [0, 1, 2, 4, 7, 5, 6, 3]
const swap = x => ((x & 2) << 1) | ((x & 4) >> 1) | (x & 1)
const Q = id.map(x => swap(P[swap(x)]))
const inverse = [[id, id], [P, Q], [Q, P], [id, id]]
const classes = [[31, 47], [3, 12, 51, 60], [19, 28, 35, 44]]
const type = i => {
  const t = classes.findIndex(c => c.includes(i))
  return t < 0 ? 3 : t
}
const rows = range(64).map(i => {
  const q = i >> 4, u = (i >> 2) & 3, pa = (i >> 1) & 1, pb = i & 1
  const row = new Set()
  for (const r of range(4)) {
    const ax = (u & q) | (r & ~q), bx = (r & q) | (u & ~q)
    const A = inverse[q][0][2 * ax + pa], B = inverse[q][1][2 * bx + pb]
    row.add((r * 8 + A) * 8 + B)
  }
  assert.equal(row.size, 4)
  return row
})
const quotient = []
for (const [i, row] of rows.entries()) {
  const sums = classes.map(c => c.reduce((n, j) =>
    n + [...row].filter(b => rows[j].has(b)).length, 0))
  quotient[type(i)] ??= sums
  assert.deepEqual(sums, quotient[type(i)])
}
assert.deepEqual(quotient, [[4, 0, 2], [0, 5, 4], [1, 4, 5], [0, 0, 0]])
for (const q of range(4)) {
  const support = rows.slice(16 * q, 16 * q + 16).flatMap(row => [...row])
  assert.equal(new Set(support).size, 64)
}

// Work over Z[h]/(h³−2h²−17h+2). Triples are coefficients of 1,h,h².
// Clear h(h−1) in y. Then g_x = N_x^T y_x and S = N_0^T y,
// where N_x denotes the x-block of the stacked matrix N_0 in the paper.
const zero = [0n, 0n, 0n]
const equal = (a,b) => a.every((v,i) => v === b[i])
const scale = (a,t) => a.map(v => v * BigInt(t))
const add = (a,b,t = 1) => a.map((v,i) => v + BigInt(t) * b[i])
function mul(a,b) {
  const c4 = a[2] * b[2]
  const c3 = a[1] * b[2] + a[2] * b[1] + 2n * c4
  return [
    a[0]*b[0] - 2n*c3,
    a[0]*b[1] + a[1]*b[0] + 17n*c3 - 2n*c4,
    a[0]*b[2] + a[1]*b[1] + a[2]*b[0] + 2n*c3 + 17n*c4
  ]
}
const yClass = [[-2n, 2n, 0n], [0n, 4n, 0n], [0n, -1n, 1n], zero]
const g = range(4).map(() => range(256).map(() => zero))
const S = range(256).map(() => zero)
for (const [i,row] of rows.entries()) {
  for (const b of row) {
    g[i >> 4][b] = add(g[i >> 4][b], yClass[type(i)])
    S[b] = add(S[b], yClass[type(i)])
  }
}
for (const [i,row] of rows.entries()) {
  const lhs = [...row].reduce((a,b) => add(a,S[b]), zero)
  assert.deepEqual(lhs, mul([4n,1n,0n], yClass[type(i)]))
}
function polynomial(p,d) {
  const h = 16n*p - 4n*d
  return h**3n - 2n*h*h*d - 17n*h*d*d + 2n*d**3n
}
const den = 10n**11n
const left = 57481515620n, right = 57481515621n
const values = [polynomial(left, den), polynomial(right, den)]
assert(values[0] < 0n && values[1] > 0n)
let lo = left * 10n**24n, hi = right * 10n**24n
while (hi - lo > 1n) {
  const mid = (hi + lo) / 2n
  if (polynomial(mid, 10n**35n) > 0n) hi = mid
  else lo = mid
}
report.lower = {
  rows: rows.length, ones: rows.reduce((n,row) => n + row.size, 0),
  quotientIncludingOutside: quotient, cubicRowsVerified: 64,
  endpointNumeratorsOver10To33: values,
  scoreBracket: ['0.' + lo, '0.' + hi],
}

// Internally add 64 to Bob's letters. Each table entry
// stores the output basis index in bits 0..7 and the power of i in 8..9.
// 'omit' lets us compute a merged referee product without a phase table.
const masks = [[15, 12, 3, 0], [0, 3, 12, 15]]
const labels = (j,x) => range(16).filter(v => (v & masks[j][x]) === v)
  .map(v => 64*j + 16*x + v)
const letters = j => range(4).flatMap(x => labels(j,x)).filter(v => v & 15)
const As = letters(0), Bs = letters(1)
const xor = word => word.reduce((a,b) => a ^ (b & 15), 0)
const rev = word => word.slice().reverse()
function exchange(x,y) {
  let s = 1
  for (const k of [0,2]) {
    const a = (x >> k) & 3, b = (y >> k) & 3
    if (a && b && a !== b) s = -s
  }
  return s
}
function pauli(i,m,conjugate) {
  let p = 0
  for (const k of [0,1]) {
    const a = (m >> (k*2)) & 3
    if (a === 2) p += conjugate ? -1 : 1
    if (a >= 2) p += 2 * ((i >> k) & 1)
    if (a === 1 || a === 2) i ^= 1 << k
  }
  return [i, p & 3]
}
function makeTables(omit) {
  return range(128).map(letter => {
    const H = letter >> 6, q = (letter >> 4) & 3, m = letter & 15
    const perm = inverse[q][H], shift = H ? 0 : 3
    const table = new Uint16Array(256)
    for (const pos of range(256)) {
      const [r,s] = pauli(pos >> 6, m & ~omit, true)
      const localOut = perm.indexOf((pos >> shift) & 7)
      const [bits,t] = pauli(localOut >> 1, m, false)
      const image = perm[(bits << 1) + (localOut & 1)]
      table[pos] = (r << 6) | (pos & (63 ^ (7 << shift))) |
        (image << shift) | (((s + t) & 3) << 8)
    }
    return table
  })
}
const full = makeTables(0), merged = [makeTables(3), makeTables(12)]
function apply(word, i, tables = full, referee = 0) {
  let v = i
  for (let j = word.length - 1; j >= 0; j--) {
    v = (tables[word[j]][v & 255] + (v & 768)) & 1023
  }
  if (referee) {
    const [r,t] = pauli((v >> 6) & 3, referee, true)
    v = (v & 63) | (r << 6) | ((((v >> 8) + t) & 3) << 8)
  }
  return v
}
const vectors = [...g,S]
const supp = vectors.map(v => range(256).filter(i => !equal(v[i],zero)))
// Return the real part after multiplying by i^phase. No complex rounding.
function moment(x,y,word,tables = full,referee = 0,phase = 0) {
  let out = zero
  for (const i of supp[y]) {
    const v = apply(word,i,tables,referee)
    const p = ((v >> 8) + phase) & 3
    if (p % 2 === 0) {
      out = add(out, mul(vectors[x][v & 255],vectors[y][i]), p ? -1 : 1)
    }
  }
  return out
}

// Evaluate both 16P insertions directly, then compare the adjoint rule.
// Here 4p = (h+4)/4, so the unnormalized target is 4(h+4)M.
// This finite-strategy identity does not assume optimality.
const tests = range(4).map(x => labels(0,x).flatMap(u =>
  labels(1,x).map(v => [u,v].filter(m => m & 15))))
const plus = (x,y,w) => tests[y].reduce((t,d) =>
  add(t,moment(x,4,[...w,...d])),zero)
const minus = (x,y,w) => tests[x].reduce((t,d) =>
  add(t,moment(4,y,[...d,...w])),zero)
function testWords() {
  const seed = 1973, rand = generator(seed)
  const rnd = (letters,n) => range(n).map(() => letters[rand(letters.length)])
  let count = 0, negative = 0, nonzero = 0, nonzeroNegative = 0, example
  function checkJ(x,y,a,b) {
    const word = [...a,...b], sign = exchange(xor(a),xor(b))
    const m = moment(x,y,word)
    const target = mul([16n,4n,0n],m)
    const jp = plus(x,y,word), jm = minus(x,y,word)
    const jmReverse = scale(plus(y,x,[...rev(a),...rev(b)]),sign)
    assert.deepEqual(jp, target)
    assert.deepEqual(jm, target)
    assert.deepEqual(jmReverse, target)
    count++
    if (sign === -1) negative++
    if (!equal(m,zero)) {
      nonzero++
      if (sign === -1) {
        nonzeroNegative++
        example ??= {x,y,a,b:b.map(v => v-64),m,jp,jm,sign}
      }
    }
  }
  for (const x of range(4)) for (const y of range(4)) {
    for (const a of As) for (const b of Bs) checkJ(x,y,[a],[b])
  }
  const allSinglePairs = count
  let basisChecks = 0
  for (let k = 0; k < 500; k++) {
    const a = rnd(As,1+rand(4)), b = rnd(Bs,1+rand(4))
    const c = rnd(As,1+rand(3)), d = rnd(Bs,1+rand(3))
    checkJ(rand(4),rand(4),a,b)
    const raw = [...rev(b),...rev(a),...c,...d]
    const ordered = [...rev(a),...c,...rev(b),...d]
    const delta = exchange(xor(b),xor(a)^xor(c)) === 1 ? 0 : 512
    for (const i of range(256)) {
      assert.equal(apply(raw,i) ^ delta, apply(ordered,i))
      basisChecks++
    }
  }
  assert(nonzeroNegative > 0)
  return {seed,allSinglePairs,count,negative,nonzero,nonzeroNegative,basisChecks,example}
}
report.words = testWords()

// Use the conjugate Pauli multiplication table. For each word, average exactly over
// rotations in a single coordinate plane. This suffices to test the
// identities in that plane. It does not evaluate a full SU(2) integral.
const phaseTable = [[0,0,0,0],[0,0,1,3],[0,3,0,1],[0,1,3,0]]
function phase(word) {
  let a = 0, p = 0
  for (const v of word) {
    p -= phaseTable[a][v]  // conjugate Pauli on the referee
    a ^= v
  }
  return p & 3
}
const doubleFact = n => n <= 1 ? 1 : n * doubleFact(n-2)
function testRotations() {
  const seed = 51347, rand = generator(seed)
  const rnd = (letters,n) => range(n).map(() => letters[rand(letters.length)])
  let derivative = 0, finite = 0, negative = 0, nontrivial = 0
  let maxM = 0, oddChecks = 0, mergedChecks = 0
  function test(word,slot,i,j,x,y) {
    const shift = 2 * slot
    const tail = word.map(t => (t >> shift) & 3)
    const a = [xor(tail),...tail]
    const ids = range(a.length).filter(k => a[k] === i || a[k] === j)
    const m = ids.length
    assert.equal(m % 2, 0)
    if (m === 0) return
    maxM = Math.max(m,maxM)
    // A subset of positions is a bit mask. Switching i and j adds i XOR j.
    const all = range(1 << m)
    const wt = all.map(v => v.toString(2).split('1').length - 1)
    const even = all.filter(v => !(wt[v] & 1))
    const setJ = ids.reduce((s,k,l) => s + (a[k] === j ? 1 << l : 0),0)
    const signs = all.map(v => 1 - 2 * (wt[v] & 1))
    const ph = [], raw = [], avg = []
    for (const z of all) {
      const b = a.slice()
      for (const k of range(m)) if (z & (1 << k)) b[ids[k]] ^= i ^ j
      if (wt[z] & 1) {
        // The sign of a half-turn about i is the product of the
        // commutation signs of all the labels, including the referee.
        assert.equal(b.reduce((s,v) => s * exchange(i,v), 1), -1)
        oddChecks++
        continue
      }
      assert.equal(xor(b),0)
      ph[z] = phase(b.slice(1))
      assert.equal(ph[z] & 1, b.filter(v => v === 2).length & 1)
      assert.equal((ph[z] - ph[0]) & 1, 0)
      const sign = ph[z] === ph[0] ? 1 : -1
      if (sign < 0) negative++
      const wz = word.map((v,k) => v ^ ((b[k+1] ^ tail[k]) << shift))
      // Compute the compressed product directly, including the original
      // common phase. Compare to the product of physically dressed letters.
      raw[z] = moment(x,y,wz,merged[slot],b[0] << shift,ph[0])
      assert.deepEqual(raw[z],scale(moment(x,y,wz),sign))
      mergedChecks++
    }
    // For even k the circle average of cos^(m-k) sin^k, multiplied
    // by m!!, is (m-k-1)!! (k-1)!!. For odd k it vanishes.
    const coeff = all.map(v => doubleFact(wt[v]-1) * doubleFact(m-wt[v]-1))
    const ratio = (p,q) => ph[p] === ph[q] ? 1 : -1
    for (const z of even) {
      let integral = zero
      for (const w of even) {
        integral = add(integral,raw[z ^ w],coeff[w] * signs[(setJ ^ z) & w])
      }
      avg[z] = scale(integral, ratio(0,z))
    }
    let finiteSum = zero
    for (const w of even) finiteSum = add(finiteSum,avg[w],ratio(0,w)*signs[setJ & w])
    assert.deepEqual(finiteSum,scale(avg[0],1 << (m/2)))
    finite++
    if (!equal(finiteSum,zero)) nontrivial++
    for (const k of range(m)) {
      const u = 1 << k  // first switch creates the auxiliary product
      let sum = zero
      for (const r of range(m)) {
        const v = u ^ (1 << r)
        sum = add(sum,avg[v],ratio(u ^ 1,v) * signs[(setJ ^ u) & (1 << r)])
      }
      assert.deepEqual(sum,zero)
      derivative++
    }
  }
  for (let k = 0; k < 128; k++) {
    const word = [...rnd(As,1+rand(4)),...rnd(Bs,1+rand(4))]
    for (const slot of [0,1]) for (const [i,j] of [[1,2],[2,3],[3,1]]) {
      test(word,slot,i,j,rand(4),rand(4))
    }
  }
  assert(nontrivial > 0 && negative > 0)
  return {seed,derivative,finite,nontrivial,negative,mergedChecks,oddChecks,maxM}
}
report.rotations = testRotations()

// Check the numerical
// implication of each printed table with integer cross multiplication.
const q = 22995589536n, qDen = 10n**10n
assert.equal(q, 4n * 5748897384n)
assert(4n * (q - qDen) * 1000n > 5197n * qDen)
assert(10000n * q < 23013n * qDen)
assert(32n * 12000n < 9n * (11n * (5197n - 3500n) + 24000n))
const D = 10n**15n, L = D, K = 10n**20n, total = D*D*L*L
const T = 38587276798409686860636160000n, N = 32523337649474930608n
const d0 = 4599117811150727247005869062633302153754892677851235139991296n
const d1 = 4599117811107059884713008233263318255930420998330539250658432n
const primary = [
  73086705021075689623210451478582712285303539807189504n,
  24061898004488611636088234725135424570856866647499776n,
  2991159116157440262197629836403946344563991739626880n,
  94888989317660535681880559519047798243009627988757248n,
  12936817746097168477919518467419293487390819079346176n
]
const alternative = [
  73092060517558746033962451478582712285303539807189504n,
  24122399634498072872183860799546294074856866647499776n,
  2998493589151058444233650612023262312563991739626880n,
  94905633971946951766020023725366193891009627988757248n,
  12963902504256805838615097924103939119390819079346176n
]
function decimal(n,d,places = 40) {
  return String(n/d) + '.' + String((n%d) * 10n**BigInt(places) / d).padStart(places,'0')
}
function gaps([r00,r01,r03,r11,r12]) {
  const x0 = 4n*(d0 + r00) + r03 + r01
  const x1 = 4n*(d1 + r11) + 2n*r12 + r01
  return [7n,8n].map(a => {
    const weighted = a*x0 + (16n - a)*x1
    const numerator = q*128n*total - qDen*weighted
    assert(numerator > 3n*128n*total)
    return decimal(numerator,qDen*128n*total)
  })
}
const slopeNum = 128n*L*L*T*K + 9n*total*N, slopeDen = 32n*K*total
assert(1000n*slopeNum < 246n*slopeDen)
report.totals = {
  masses: ['7/32','8/32'], decimalPlacesTruncated: 40,
  primaryGaps: gaps(primary), alternativeGaps: gaps(alternative),
  variationSlope: decimal(4n*T,D*D), eigenSlope: decimal(9n*N,32n*K),
  slope: decimal(slopeNum,slopeDen)
}
report.result = 'pass'
console.log(JSON.stringify(report, (_,v) => typeof v === 'bigint' ? String(v) : v, 2))
