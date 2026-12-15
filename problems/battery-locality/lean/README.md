# Lean checks for battery locality

Lean 4.19.0 and the checked-in Lake manifest pin the environment. From this directory run

```sh
lake exe cache get
lake build Battery
lake env lean -DwarningAsError=true Acceptance.lean
```

The [manual Linux build](https://github.com/nazeeh111/open-physics/actions/workflows/battery-lean.yml) checks the selected revision. It runs only on explicit request.

This initial group of modules proves the connected-word counting bound, finite packing identities, the key triangular evaluation, the occupied-label count, the contraction estimate for a cover multiplier on a polydisk, strip estimates and Pauli relations. It does not yet connect them into a kernel proof of the full asymptotic theorem. See [the manuscript](../paper/locality.pdf) for the complete mathematical argument.
