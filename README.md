# Prime divisors and reciprocal divisibility in odd perfect numbers

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `Solution`)

## Headline Challenge Theorems (Zero Custom Definitions)
- `OddPerfect.Palomar.odd_perfect_five_sixteenths_from_explicit_abc`
- `OddPerfect.Palomar.bsplit24_literal_nat_perfect`
- `OddPerfect.Palomar.bsplit246_literal_nat_perfect`
- `OddPerfect.Palomar.prime_graph_page6_j1_impossible`
- `OddPerfect.Palomar.lr_predecessor_obstruction`
- `OddPerfect.Palomar.pade1_poly_dvd_cube`
- `OddPerfect.Palomar.pade2_poly_dvd_fifth`
- `OddPerfect.Palomar.independent_set_count`
- `OddPerfect.Palomar.contraction_count`

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

## Provenance & Scope
- Sourced from the scrubbed Lean `v4.37.1` proof library in `https://github.com/jacobalansussman/odd-perfect-numbers`.
- `Challenge.lean` contains zero custom definitions and holds the only `sorry` occurrences per the Palomar Comparator interface.
- `odd_perfect_five_sixteenths_from_explicit_abc` takes OpenAI's explicit `abc` bound as a hypothesis; the companion `abc/` project (`v4.34.1`) discharges it unconditionally via `openai/math@25d68c07`.

## License
Apache-2.0
