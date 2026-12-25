module

public import OddPerfectPalomar

@[expose] public section

open scoped BigOperators

namespace OddPerfect.Palomar

theorem odd_perfect_five_sixteenths_from_explicit_abc {cutoff : ℝ → ℕ}
    (hcut : ∀ δ : ℝ, 0 < δ → 0 < cutoff δ)
    (habc : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → N % 2 = 1 → Nat.Perfect N →
      ∀ P : ℕ, P.Prime → P ∣ N → P ^ 16 ≤ K * N ^ 5 :=
  OddPerfect.Paper.V79Bridge.odd_perfect_five_sixteenths_from_openai_abc ⟨hcut, habc⟩

theorem bsplit24_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h24 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4) :
    4 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card :=
  OddPerfect.Paper.BSplitAdapter.bsplit24_literal_nat_perfect hperf hodd h24

theorem bsplit246_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h246 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 6) :
    3 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card :=
  OddPerfect.Paper.BSplitAdapter.bsplit246_literal_nat_perfect hperf hodd h246

end OddPerfect.Palomar

end
