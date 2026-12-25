module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Palomar Challenge — Prime Divisors and Composite Divisor Sums in Odd Perfect Numbers

Three end-to-end headline theorem statements on `Nat.Perfect N` using zero custom definitions
(pure Lean / Mathlib types only). The `sorry` proofs belong exclusively to this challenge file.
-/

open scoped BigOperators

namespace OddPerfect.Palomar

theorem odd_perfect_five_sixteenths_from_explicit_abc {cutoff : ℝ → ℕ}
    (hcut : ∀ δ : ℝ, 0 < δ → 0 < cutoff δ)
    (habc : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → N % 2 = 1 → Nat.Perfect N →
      ∀ P : ℕ, P.Prime → P ∣ N → P ^ 16 ≤ K * N ^ 5 := by
  sorry

theorem bsplit24_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h24 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4) :
    4 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card := by
  sorry

theorem bsplit246_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h246 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 6) :
    3 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card := by
  sorry

end OddPerfect.Palomar

end
