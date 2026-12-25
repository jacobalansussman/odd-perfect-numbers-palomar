module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorization.Basic
public import OddPerfectPalomar.MultiplierTransferOddPerfectV79
public import OddPerfectPalomar.BSplit24Final
public import OddPerfectPalomar.BSplit246Final

@[expose] public section

/-!
# From a perfect number to the two finite row certificates

Use the Euler decomposition already proved in the multiplier module. In particular,
no separate library of facts about odd perfect numbers is needed.
-/

open ArithmeticFunction
open scoped BigOperators
open OddPerfect.Paper.SplitRowCert

namespace OddPerfect.Paper.BSplitAdapter

private lemma sigmaPow_eq_sigma_prime_pow {p a : ℕ} (hp : Nat.Prime p) :
    sigmaPow p a = sigma 1 (p ^ a) := by
  rw [sigma_apply_prime_pow hp]
  unfold sigmaPow
  simp

private lemma sigma_one_eq_two_mul_of_perfect {N : ℕ} (hperf : Nat.Perfect N) :
    sigma 1 N = 2 * N := by
  have hsum : ∑ d ∈ N.divisors, d = 2 * N :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [sigma_apply]
  simpa using hsum

private lemma odd_pow_add_one_dvd_sigma_prime_pow {Q a : ℕ} (hQ : Nat.Prime Q) (ha : a % 2 = 1) :
    Q + 1 ∣ sigma 1 (Q ^ a) := by
  have hsum : ∀ k, (∑ i ∈ Finset.range (2 * k + 2), Q ^ i) =
      (Q + 1) * ∑ j ∈ Finset.range (k + 1), Q ^ (2 * j) := by
    intro k
    induction k with
    | zero =>
      simp [Finset.sum_range_succ]
      ring
    | succ k ih =>
      have h2 : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (n := k + 1)]
      ring
  rw [sigma_apply_prime_pow hQ]
  simp only [mul_one]
  set k := a / 2
  have ha_eq : a + 1 = 2 * k + 2 := by omega
  rw [ha_eq, hsum k]
  exact dvd_mul_right _ _

/-- Shared exact structural extraction from literal `Nat.Perfect N` and `Odd N`. -/
private lemma extract_opn_core {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N) :
    ∃ Q ∈ N.primeFactors,
      Q % 4 = 1 ∧
      (∀ p ∈ N.primeFactors, Nat.Prime p ∧ 3 ≤ p) ∧
      N.factorization Q % 4 = 1 ∧
      (∀ p ∈ N.primeFactors, p ≠ Q ↔ Even (N.factorization p)) ∧
      (∏ p ∈ N.primeFactors, abundancy p (N.factorization p)) = 2 ∧
      (∀ p ∈ N.primeFactors, p ≠ Q → ∀ q, Nat.Prime q →
        q ∣ sigmaPow p (N.factorization p) → q ∈ N.primeFactors) ∧
      (∀ q, Nat.Prime q → 3 ≤ q → q ∣ Q + 1 → q ∈ N.primeFactors) ∧
      (∀ q ∈ N.primeFactors,
        (∑ p ∈ N.primeFactors.erase Q, (sigmaPow p (N.factorization p)).factorization q) +
          (Q + 1).factorization q ≤ N.factorization q) := by
  have hN_pos : 0 < N := hperf.2
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN_not2 : ¬ 2 ∣ N := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hsig_eq : sigma 1 N = 2 * N := sigma_one_eq_two_mul_of_perfect hperf
  have ho : N % 2 = 1 := by omega
  obtain ⟨Q, hQ_mem, hQ_mod4, hQ_exp4, hreg⟩ :=
    MultiplierTransfer.odd_perfect_euler_exponents N hN_pos ho hperf
  have hreg_even : ∀ p ∈ N.primeFactors, p ≠ Q → Even (N.factorization p) :=
    fun p hp hne => Nat.even_iff.mpr (hreg p hp hne)
  have hS_prime : ∀ p ∈ N.primeFactors, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpne2 : p ≠ 2 := fun h => hN_not2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    exact ⟨hpP, by have := hpP.two_le; omega⟩
  have hiff_even : ∀ p ∈ N.primeFactors, p ≠ Q ↔ Even (N.factorization p) := by
    intro p hp
    constructor
    · exact hreg_even p hp
    · intro hev heq
      subst heq
      rcases hev with ⟨m, hm⟩
      omega
  -- Abundancy product `∏_{p ∈ S} σ(p^{e_p}) / p^{e_p} = σ(N) / N = 2`:
  have hprod_sig : (∏ p ∈ N.primeFactors, sigmaPow p (N.factorization p)) = sigma 1 N := by
    rw [MultiplierTransferGlobal.sigma_product N hN_ne]
    refine Finset.prod_congr rfl fun p hp => sigmaPow_eq_sigma_prime_pow (hS_prime p hp).1
  have hprod_pow : (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) = N := by
    have hfp := Nat.prod_factorization_pow_eq_self hN_ne
    simpa [Finsupp.prod, Nat.support_factorization] using hfp
  have hAbund : (∏ p ∈ N.primeFactors, abundancy p (N.factorization p)) = 2 := by
    unfold abundancy
    rw [Finset.prod_div_distrib]
    have hnum : (∏ p ∈ N.primeFactors, (sigmaPow p (N.factorization p) : ℚ)) = 2 * (N : ℚ) := by
      rw [← Nat.cast_prod, hprod_sig, hsig_eq]
      push_cast; ring
    have hden : (∏ p ∈ N.primeFactors, ((p : ℚ) ^ (N.factorization p))) = (N : ℚ) := by
      have : (∏ p ∈ N.primeFactors, ((p : ℚ) ^ (N.factorization p))) =
          ((∏ p ∈ N.primeFactors, p ^ (N.factorization p) : ℕ) : ℚ) := by
        simp [Nat.cast_prod]
      rw [this, hprod_pow]
    rw [hnum, hden]
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
    field_simp
  -- Regular row divisibility closure:
  have hRow_div : ∀ p ∈ N.primeFactors, p ≠ Q → ∀ q, Nat.Prime q →
      q ∣ sigmaPow p (N.factorization p) → q ∈ N.primeFactors := by
    intro p hp hne q hqP hq_dvd
    have hpP := (hS_prime p hp).1
    have hpne2 : p ≠ 2 := by have := (hS_prime p hp).2; omega
    have hmod2 : sigmaPow p (N.factorization p) % 2 = 1 := by
      unfold sigmaPow
      have hgeom := MultiplierTransfer.odd_geom_mod4 p (N.factorization p)
        (MultiplierTransfer.odd_primeFactor N p ho hp)
      have heven := hreg p hp hne
      split_ifs at hgeom <;> omega
    have hqne2 : q ≠ 2 := by
      intro h2; subst h2
      rcases hq_dvd with ⟨t, ht⟩
      omega
    have hdvd_2N : q ∣ 2 * N := by
      rw [← hsig_eq, ← hprod_sig]
      exact dvd_trans hq_dvd (Finset.dvd_prod_of_mem _ hp)
    have hq_dvd_N : q ∣ N := by
      rcases hqP.dvd_mul.mp hdvd_2N with hq2 | hqN
      · exfalso
        have := Nat.le_of_dvd (by decide) hq2
        have := hqP.two_le
        omega
      · exact hqN
    exact Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_N, hN_ne⟩
  -- Euler `Q + 1` odd-prime divisibility closure:
  have hQ_dvd_sigQ : Q + 1 ∣ sigmaPow Q (N.factorization Q) := by
    rw [sigmaPow_eq_sigma_prime_pow (hS_prime Q hQ_mem).1]
    exact odd_pow_add_one_dvd_sigma_prime_pow (hS_prime Q hQ_mem).1 (by omega)
  have hQ_div : ∀ q, Nat.Prime q → 3 ≤ q → q ∣ Q + 1 → q ∈ N.primeFactors := by
    intro q hqP hq3 hq_dvd
    have hdvd_2N : q ∣ 2 * N := by
      rw [← hsig_eq, ← hprod_sig]
      exact dvd_trans (dvd_trans hq_dvd hQ_dvd_sigQ) (Finset.dvd_prod_of_mem _ hQ_mem)
    have hq_dvd_N : q ∣ N := by
      rcases hqP.dvd_mul.mp hdvd_2N with hq2 | hqN
      · exfalso; have := Nat.le_of_dvd (by decide) hq2; omega
      · exact hqN
    exact Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_N, hN_ne⟩
  -- Column valuation budget:
  have hCol_budget : ∀ q ∈ N.primeFactors,
      (∑ p ∈ N.primeFactors.erase Q, (sigmaPow p (N.factorization p)).factorization q) +
        (Q + 1).factorization q ≤ N.factorization q := by
    intro q hq
    have hqne2 : q ≠ 2 := by have := (hS_prime q hq).2; omega
    have hprod_split : (∏ p ∈ N.primeFactors.erase Q, sigmaPow p (N.factorization p)) *
        sigmaPow Q (N.factorization Q) = 2 * N := by
      rw [← hsig_eq, ← hprod_sig, mul_comm]
      exact Finset.mul_prod_erase N.primeFactors (fun p => sigmaPow p (N.factorization p)) hQ_mem
    have hdvd_lhs : (∏ p ∈ N.primeFactors.erase Q, sigmaPow p (N.factorization p)) * (Q + 1) ∣
        2 * N := by
      rw [← hprod_split]
      exact mul_dvd_mul_left _ hQ_dvd_sigQ
    have hterm_ne : ∀ p ∈ N.primeFactors.erase Q, sigmaPow p (N.factorization p) ≠ 0 := by
      intro p hp
      have hpP := (hS_prime p (Finset.mem_of_mem_erase hp)).1
      rw [sigmaPow_eq_sigma_prime_pow hpP]
      exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hpP.ne_zero)).ne'
    have hprod_ne : (∏ p ∈ N.primeFactors.erase Q, sigmaPow p (N.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hterm_ne
    have hQ1_ne : Q + 1 ≠ 0 := Nat.succ_ne_zero Q
    have hle_fac : ((∏ p ∈ N.primeFactors.erase Q, sigmaPow p (N.factorization p)) * (Q + 1)).factorization q ≤
        (2 * N).factorization q :=
      (Nat.factorization_le_iff_dvd (mul_ne_zero hprod_ne hQ1_ne) (by omega)).mpr hdvd_lhs q
    rw [Nat.factorization_mul hprod_ne hQ1_ne, Nat.factorization_prod hterm_ne,
      Nat.factorization_mul (by decide) hN_ne] at hle_fac
    simp only [FunLike.coe_add, Pi.add_apply] at hle_fac
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ x ∈ s, f x) q = ∑ x ∈ s, f x q := by
      intro s f
      classical
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a t ha ih
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_app] at hle_fac
    have h2q : (2 : ℕ).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h; have := Nat.le_of_dvd (by decide) h; have := (hS_prime q hq).2; omega)
    rw [h2q, zero_add] at hle_fac
    exact hle_fac
  exact ⟨Q, hQ_mem, hQ_mod4, hS_prime, hQ_exp4, hiff_even, hAbund, hRow_div, hQ_div, hCol_budget⟩

theorem bsplit24_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h24 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4) :
    4 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧ ¬ Nat.Prime (sigmaPow p (N.factorization p))).card := by
  classical
  obtain ⟨Q, hQ_mem, hQ_mod4, hS_prime, hQ_exp4, hiff_even, hAbund, hRow_div, hQ_div, hCol_budget⟩ :=
    extract_opn_core hperf hodd
  let opn : OddPerfect.Paper.BSplit24.OPN24 := {
    S := N.primeFactors
    Q := Q
    exp := N.factorization
    hQ_mem := hQ_mem
    hQ_mod4 := hQ_mod4
    hS_prime := hS_prime
    hExp_reg := fun p hp hne => h24 p hp ((hiff_even p hp).mp hne)
    hExp_Q := hQ_exp4
    hAbund := hAbund
    hRow_div := hRow_div
    hQ_div := hQ_div
    hCol_budget := hCol_budget
  }
  have hge4 : 4 ≤ opn.splitRowCount :=
    OddPerfect.Paper.BSplit24Final.bsplit24_unconditional_b_ge_4 opn
  have heq : opn.splitRowCount = (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧ ¬ Nat.Prime (sigmaPow p (N.factorization p))).card := by
    unfold OddPerfect.Paper.BSplit24.OPN24.splitRowCount OddPerfect.Paper.BSplit24.OPN24.isSplit
    congr 1
    ext p
    simp only [Finset.mem_filter, opn]
    constructor
    · rintro ⟨hp, _, hne, hnp⟩
      exact ⟨hp, (hiff_even p hp).mp hne, hnp⟩
    · rintro ⟨hp, hev, hnp⟩
      exact ⟨hp, hp, (hiff_even p hp).mpr hev, hnp⟩
  rw [← heq]
  exact hge4

theorem bsplit246_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h246 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 6) :
    3 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧ ¬ Nat.Prime (sigmaPow p (N.factorization p))).card := by
  classical
  obtain ⟨Q, hQ_mem, hQ_mod4, hS_prime, hQ_exp4, hiff_even, hAbund, hRow_div, hQ_div, hCol_budget⟩ :=
    extract_opn_core hperf hodd
  let opn : OddPerfect.Paper.BSplit246.OPN246 := {
    S := N.primeFactors
    Q := Q
    exp := N.factorization
    hQ_mem := hQ_mem
    hQ_mod4 := hQ_mod4
    hS_prime := hS_prime
    hExp_reg := fun p hp hne => h246 p hp ((hiff_even p hp).mp hne)
    hExp_Q := hQ_exp4
    hAbund := hAbund
    hRow_div := hRow_div
    hQ_div := hQ_div
    hCol_budget := hCol_budget
  }
  have hge3 : 3 ≤ opn.splitRowCount :=
    OddPerfect.Paper.BSplit246Final.bsplit246_unconditional_b_ge_3 opn
  have heq : opn.splitRowCount = (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧ ¬ Nat.Prime (sigmaPow p (N.factorization p))).card := by
    unfold OddPerfect.Paper.BSplit246.OPN246.splitRowCount OddPerfect.Paper.BSplit246.OPN246.isSplit
    congr 1
    ext p
    simp only [Finset.mem_filter, opn]
    constructor
    · rintro ⟨hp, _, hne, hnp⟩
      exact ⟨hp, (hiff_even p hp).mp hne, hnp⟩
    · rintro ⟨hp, hev, hnp⟩
      exact ⟨hp, hp, (hiff_even p hp).mpr hev, hnp⟩
  rw [← heq]
  exact hge3

end OddPerfect.Paper.BSplitAdapter

end
