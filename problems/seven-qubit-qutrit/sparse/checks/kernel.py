"""Check the companion plane on the charts of cases.json."""
from collections import Counter
from subprocess import run

import charts
from charts import check
from split import Proof
from families import covered_by_signs, encode, five_rows, five_term, sectors


class Finish:
    def __init__(self, program):
        self.program = program
        self.count = Counter()

    def cubic(self, A, M, Z, D):
        data = encode(A, M, Z, D)
        result = run([self.program], input=data, capture_output=True, check=True)
        n = len(D)
        prefix = f'verified {n} {n*(n-1)//2} '
        end = result.stdout.decode('ascii').splitlines()[-1]
        check(end in (prefix+'0', prefix+'1'), 'cubic response')
        self.count['Plucker' if end[-1] == '1' else 'linear'] += 1

    def __call__(self, j, k, n, A, M, Z, D, avoid):
        if j == 7:
            check(five_term(A), 'five terms')
            self.count['transition'] += 1
        elif j == 11 and covered_by_signs(A, avoid):
            self.count['signs'] += 1
        elif (j, k, n) == (26, 0, 0):
            five_rows(A, M, Z, D)
            self.count['five rows'] += 1
        elif (j, k, n) == (23, 0, 6):
            for case in sectors(A, M, Z, D, avoid):
                self.cubic(*case)
            self.count['sectors'] += 1
        else:
            self.cubic(A, M, Z, D)


def test(exe):
    S, table = charts.read_cases()
    proof = Finish(exe)
    total = Counter()
    for (j, k), chart in table.items():
        count = Proof(j, k, S[j], chart, proof).run()
        print('chart', j, k, 'nodes', count['nodes'], 'terminal', count['last'], flush=True)
        total.update(count)
    print('Kernel pass', dict(total))
    print('Terminal pass', dict(proof.count))
    check(total['last'] == 107 and proof.count == {
        'transition': 5, 'signs': 9, 'five rows': 1, 'sectors': 1,
        'linear': 93, 'Plucker': 2}, 'terminal counts')
