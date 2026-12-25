# Prime divisors and composite divisor sums in odd perfect numbers

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

- **Published manuscript:** https://hexagonmath.org/works/2612.07777 (`hexagon:2612.07777v1`)
- **Main repository:** https://github.com/jacobalansussman/odd-perfect-numbers
- **Companion Prove2.me DAG:** https://prove2.me/theorems/6f0ec788-4bff-55f6-aec7-d503151800de

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `Solution`)

## Headline Challenge Theorems (Zero Custom Definitions, Literal `Nat.Perfect N`)
- `OddPerfect.Palomar.odd_perfect_five_sixteenths_from_explicit_abc` — Conditional on an explicit `abc` hypothesis (`c <= cutoff(delta) * rad(abc)^(1 + delta)` for all `delta > 0`, used at `delta = 1/1000`), every prime divisor `P | N` of an odd `Nat.Perfect N` satisfies `P^16 <= K * N^5`. This repository does not discharge the `abc` hypothesis.
- `OddPerfect.Palomar.bsplit24_literal_nat_perfect` — Unconditional: every odd `Nat.Perfect N` with regular exponents in `{2, 4}` has at least `4` composite regular divisor sums (Euler exponent unrestricted).
- `OddPerfect.Palomar.bsplit246_literal_nat_perfect` — Unconditional: every odd `Nat.Perfect N` with regular exponents in `{2, 4, 6}` has at least `3` composite regular divisor sums (Euler exponent unrestricted).

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

## License
Apache-2.0
