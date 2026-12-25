module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OddPerfectPalomar.MultiplierTransferOddPerfectV79

@[expose] public section

/-!
# Multiplier transfer from the real abc inequality

This interface takes the inequality as an argument. The companion project
imports its proof on the upstream toolchain.
-/

open scoped BigOperators

namespace OddPerfect.Paper.V79Bridge

/-- Exact radical definition matching `OAI.NumberTheory.ABC.radical`. -/
def oaiRadical (n : ℕ) : ℕ := n.primeFactors.prod id

lemma oaiRadical_eq_prod (n : ℕ) :
    oaiRadical n = ∏ p ∈ n.primeFactors, p := rfl

/-- Exact literal type of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`
from `openai/math` (`lean/OAI/NumberTheory/ABC/Effective/Main.lean`),
parameterized by any positive multiplier function `cutoff : ℝ → ℕ`
(upstream: `cutoff δ := 3 ^ heightThreshold (eta δ)`, which is strictly positive). -/
def OpenAIExplicitABCBound (cutoff : ℝ → ℕ) : Prop :=
  (∀ δ : ℝ, 0 < δ → 0 < cutoff δ) ∧
  ∀ (δ : ℝ), 0 < δ → ∀ (a b c : ℕ),
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (cutoff δ : ℝ) * (oaiRadical (a * b * c) : ℝ) ^ (1 + δ)

/-- Specializing OpenAI's `explicit_abc_bound` at `δ = 1 / 1000` discharges
`MultiplierTransfer.ABC1001` with `C = (cutoff (1 / 1000)) ^ 1000`. -/
theorem openai_explicit_abc_implies_ABC1001 {cutoff : ℝ → ℕ}
    (hOAI : OpenAIExplicitABCBound cutoff) :
    MultiplierTransfer.ABC1001 := by
  have hδ : (0 : ℝ) < (1 : ℝ) / 1000 := by norm_num
  have hcut_pos : 0 < cutoff ((1 : ℝ) / 1000) := hOAI.1 _ hδ
  refine ⟨(cutoff ((1 : ℝ) / 1000)) ^ 1000, Nat.pow_pos hcut_pos, ?_⟩
  intro a b c ha hb hadd hcop
  have hreal := hOAI.2 ((1 : ℝ) / 1000) hδ a b c ha hb hadd hcop
  have hpow : ((c : ℝ) ^ (1000 : ℕ)) ≤
      ((cutoff ((1 : ℝ) / 1000) : ℝ) * (oaiRadical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) ^ (1000 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) hreal 1000
  have hrhs :
      ((cutoff ((1 : ℝ) / 1000) : ℝ) * (oaiRadical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) ^ (1000 : ℕ) =
      (((cutoff ((1 : ℝ) / 1000)) ^ 1000 : ℕ) : ℝ) * ((oaiRadical (a * b * c) : ℝ) ^ (1001 : ℕ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((oaiRadical (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 1000)) 1000,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (1 + (1 : ℝ) / 1000) * (1000 : ℕ) = (1001 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  rw [hrhs] at hpow
  have hnat : c ^ 1000 ≤ (cutoff ((1 : ℝ) / 1000)) ^ 1000 * (oaiRadical (a * b * c)) ^ 1001 := by
    exact_mod_cast hpow
  simpa only [oaiRadical_eq_prod] using hnat

theorem odd_perfect_five_sixteenths_from_openai_abc {cutoff : ℝ → ℕ}
    (hOAI : OpenAIExplicitABCBound cutoff) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → N % 2 = 1 → Nat.Perfect N →
      ∀ P : ℕ, P.Prime → P ∣ N → P ^ 16 ≤ K * N ^ 5 :=
  MultiplierTransferGlobal.conditional_odd_perfect_five_sixteenths
    (openai_explicit_abc_implies_ABC1001 hOAI)

/-- Full prime-multiplier transfer target from OpenAI's `explicit_abc_bound`. -/
theorem prime_multiplier_transfer_from_openai_abc {cutoff : ℝ → ℕ}
    (hOAI : OpenAIExplicitABCBound cutoff) :
    MultiplierTransfer.PrimeMultiplierTransferTarget :=
  MultiplierTransferGlobal.abc1001_prime_multiplier_transfer
    (openai_explicit_abc_implies_ABC1001 hOAI)

#check @openai_explicit_abc_implies_ABC1001
#check @odd_perfect_five_sixteenths_from_openai_abc
#check @prime_multiplier_transfer_from_openai_abc

#print axioms openai_explicit_abc_implies_ABC1001
#print axioms odd_perfect_five_sixteenths_from_openai_abc
#print axioms prime_multiplier_transfer_from_openai_abc

end OddPerfect.Paper.V79Bridge

end
