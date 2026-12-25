module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert

namespace OddPerfect.Paper.BSplit24

/-- Exact mathematical model of a hypothetical `{2, 4}` odd perfect number
`N = Q^α ∏_{p ∈ S \ {Q}} p^{exp p}` with `exp p ∈ {2, 4}` (`p ≠ Q`), `Q ≡ α ≡ 1 (mod 4)`,
abundancy `I(N) = 2`, and exact valuation conservation `σ(N) = 2 N`. -/
structure OPN24 where
  S : Finset ℕ
  Q : ℕ
  exp : ℕ → ℕ
  hQ_mem : Q ∈ S
  hQ_mod4 : Q % 4 = 1
  hS_prime : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p
  hExp_reg : ∀ p ∈ S, p ≠ Q → exp p = 2 ∨ exp p = 4
  hExp_Q : exp Q % 4 = 1
  hAbund : (∏ p ∈ S, abundancy p (exp p)) = 2
  hRow_div : ∀ p ∈ S, p ≠ Q → ∀ q, Nat.Prime q → q ∣ sigmaPow p (exp p) → q ∈ S
  hQ_div : ∀ q, Nat.Prime q → 3 ≤ q → q ∣ Q + 1 → q ∈ S
  hCol_budget : ∀ q ∈ S,
    (∑ p ∈ S.erase Q, (sigmaPow p (exp p)).factorization q) + (Q + 1).factorization q ≤ exp q

namespace OPN24

/-- Regular pure-row predicate: `p ∈ S`, `p ≠ Q`, and `σ(p^{exp p})` is prime. -/
def isPure (N : OPN24) (p : ℕ) : Prop :=
  p ∈ N.S ∧ p ≠ N.Q ∧ Nat.Prime (sigmaPow p (N.exp p))

/-- Regular split-row predicate: `p ∈ S`, `p ≠ Q`, and `σ(p^{exp p})` is composite. -/
def isSplit (N : OPN24) (p : ℕ) : Prop :=
  p ∈ N.S ∧ p ≠ N.Q ∧ ¬ Nat.Prime (sigmaPow p (N.exp p))

/-- Number of split regular rows `b(N)`. -/
noncomputable def splitRowCount (N : OPN24) : ℕ := by
  classical exact (N.S.filter (isSplit N)).card

/-- Pure-row successor `pureNext N p = σ(p^{exp p})`. -/
def pureNext (N : OPN24) (p : ℕ) : ℕ := sigmaPow p (N.exp p)

/-- Set of pure regular rows of `N`. -/
noncomputable def pureSet (N : OPN24) : Finset ℕ := by
  classical exact N.S.filter (isPure N)

/-- Set of component heads of `N`: primes in `S` with no incoming pure row in `S`. -/
noncomputable def heads (N : OPN24) : Finset ℕ := by
  classical exact N.S \ (pureSet N).image (pureNext N)

lemma sigmaPow_two (p : ℕ) : sigmaPow p 2 = p ^ 2 + p + 1 := by
  unfold sigmaPow; simp [Finset.sum_range_succ]; ring

lemma sigmaPow_four (p : ℕ) : sigmaPow p 4 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  unfold sigmaPow; simp [Finset.sum_range_succ]; ring

lemma sigmaPow_two_strictMono : StrictMono (fun p : ℕ => sigmaPow p 2) := by
  intro a b hab; dsimp only; rw [sigmaPow_two, sigmaPow_two]; nlinarith

lemma sigmaPow_four_strictMono : StrictMono (fun p : ℕ => sigmaPow p 4) := by
  intro a b hab; dsimp only; rw [sigmaPow_four, sigmaPow_four]
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have h2 : a ^ 3 < b ^ 3 := by nlinarith
  have h3 : a ^ 4 < b ^ 4 := by nlinarith
  omega

/-- **4-Line Zero-Merger Theorem (`B-SPLIT-24`)**: For all `u` and all `v ≥ 3`,
`sigmaPow u 2 ≠ sigmaPow v 4`, since `4 * sigmaPow u 2 - 3 = (2*u + 1)^2` while
`(2*v^2 + v)^2 < 4 * sigmaPow v 4 - 3 < (2*v^2 + v + 1)^2`. -/
theorem sigmaPow_two_ne_four {u v : ℕ} (hv : 3 ≤ v) : sigmaPow u 2 ≠ sigmaPow v 4 := by
  rw [sigmaPow_two, sigmaPow_four]
  intro heq
  have hsq : (2 * u + 1) ^ 2 = 4 * v ^ 4 + 4 * v ^ 3 + 4 * v ^ 2 + 4 * v + 1 := by linarith only [heq]
  have hlo : (2 * v ^ 2 + v) ^ 2 < (2 * u + 1) ^ 2 := by nlinarith only [hsq, hv]
  have hhi : (2 * u + 1) ^ 2 < (2 * v ^ 2 + v + 1) ^ 2 := by
    nlinarith only [hsq, hv]
  rcases le_or_gt (2 * u + 1) (2 * v ^ 2 + v) with hle | hgt
  · exact not_lt_of_ge (Nat.pow_le_pow_left hle 2) hlo
  · exact not_lt_of_ge (Nat.pow_le_pow_left (by omega : 2 * v ^ 2 + v + 1 ≤ 2 * u + 1) 2) hhi

/-- Injectivity of `pureNext N` on `pureSet N` (zero mergers in `{2, 4}`-OPNs!). -/
theorem no_pure_merger_24 (N : OPN24) {p₁ p₂ : ℕ}
    (hp₁ : isPure N p₁) (hp₂ : isPure N p₂) (heq : pureNext N p₁ = pureNext N p₂) : p₁ = p₂ := by
  unfold pureNext at heq
  have h1 := N.hExp_reg p₁ hp₁.1 hp₁.2.1
  have h2 := N.hExp_reg p₂ hp₂.1 hp₂.2.1
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rw [e1, e2] at heq
  · exact sigmaPow_two_strictMono.injective heq
  · exact False.elim (sigmaPow_two_ne_four (N.hS_prime p₂ hp₂.1).2 heq)
  · exact False.elim (sigmaPow_two_ne_four (N.hS_prime p₁ hp₁.1).2 heq.symm)
  · exact sigmaPow_four_strictMono.injective heq

/-- Every pure row maps into `N.S` and strictly exceeds `p^2 + p`. -/
lemma pureNext_mem_and_gt (N : OPN24) {p : ℕ} (hp : isPure N p) :
    pureNext N p ∈ N.S ∧ p ^ 2 + p + 1 ≤ pureNext N p := by
  refine ⟨N.hRow_div p hp.1 hp.2.1 _ hp.2.2 dvd_rfl, ?_⟩
  unfold pureNext
  rcases N.hExp_reg p hp.1 hp.2.1 with h2 | h4
  · rw [h2, sigmaPow_two]
  · rw [h4, sigmaPow_four]; nlinarith

/-- **5-Line Head–Sink Bijection**: `(heads N).card = N.splitRowCount + 1`! -/
theorem heads_card_eq_splits_add_one (N : OPN24) : (heads N).card = N.splitRowCount + 1 := by
  classical
  have hPsub : pureSet N ⊆ N.S := Finset.filter_subset _ _
  have hIsub : (pureSet N).image (pureNext N) ⊆ N.S := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (pureNext_mem_and_gt N (Finset.mem_filter.mp hp).2).1
  have hinj : Set.InjOn (pureNext N) (pureSet N : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq =>
    no_pure_merger_24 N (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
  have himg_card : ((pureSet N).image (pureNext N)).card = (pureSet N).card :=
    Finset.card_image_of_injOn hinj
  have hheads : (heads N).card = N.S.card - (pureSet N).card := by
    unfold heads; rw [Finset.card_sdiff_of_subset hIsub, himg_card]
  have hsinks_eq : N.S \ pureSet N = insert N.Q (N.S.filter (isSplit N)) := by
    ext p; simp only [Finset.mem_sdiff, pureSet, Finset.mem_filter, Finset.mem_insert, isPure, isSplit]
    constructor
    · rintro ⟨hpS, hnp⟩
      by_cases hQ : p = N.Q
      · exact Or.inl hQ
      · exact Or.inr ⟨hpS, hpS, hQ, fun hpr => hnp ⟨hpS, hpS, hQ, hpr⟩⟩
    · rintro (rfl | ⟨hpS, _, hQ, hnp⟩)
      · exact ⟨N.hQ_mem, fun h => h.2.2.1 rfl⟩
      · exact ⟨hpS, fun h => hnp h.2.2.2⟩
  have hQ_not_split : N.Q ∉ N.S.filter (isSplit N) := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have hsinks_card : (N.S \ pureSet N).card = N.splitRowCount + 1 := by
    rw [hsinks_eq, Finset.card_insert_of_notMem hQ_not_split]; rfl
  rw [Finset.card_sdiff_of_subset hPsub] at hsinks_card
  omega

/-- Universal antitone pure-chain abundancy ceiling `pathUB(p) = (p/(p-1)) * ((p^2+p)/(p^2+p-1))`. -/
def pathUB (p : ℕ) : ℚ :=
  ((p : ℚ) / ((p : ℚ) - 1)) * (((p : ℚ) ^ 2 + p) / ((p : ℚ) ^ 2 + p - 1))

lemma pathUB_ge_one {p : ℕ} (hp : 3 ≤ p) : (1 : ℚ) ≤ pathUB p := by
  unfold pathUB
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith only [hpQ])]; linarith only [hpQ]
  have h2 : (1 : ℚ) ≤ ((p : ℚ) ^ 2 + p) / ((p : ℚ) ^ 2 + p - 1) := by
    rw [le_div_iff₀ (by nlinarith only [hpQ])]; linarith only [hpQ]
  nlinarith only [h1, h2]

/-- Exact antitonicity: for `3 ≤ p ≤ q`, `pathUB q ≤ pathUB p`. -/
theorem pathUB_anti {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) : pathUB q ≤ pathUB p := by
  unfold pathUB
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have h1 : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
    div_sub_one_anti (by linarith only [hpQ]) hqQ
  have h2 : ((q : ℚ) ^ 2 + q) / ((q : ℚ) ^ 2 + q - 1) ≤ ((p : ℚ) ^ 2 + p) / ((p : ℚ) ^ 2 + p - 1) :=
    div_sub_one_anti (by nlinarith only [hpQ]) (by nlinarith only [hpQ, hqQ])
  have hnn1 : 0 ≤ (q : ℚ) / ((q : ℚ) - 1) := div_nonneg (by linarith only [hpQ, hqQ]) (by linarith only [hpQ, hqQ])
  have hnn2 : 0 ≤ ((p : ℚ) ^ 2 + p) / ((p : ℚ) ^ 2 + p - 1) :=
    div_nonneg (by nlinarith only [hpQ]) (by nlinarith only [hpQ])
  exact mul_le_mul h1 h2 (div_nonneg (by nlinarith only [hpQ, hqQ]) (by nlinarith only [hpQ, hqQ]))
    (le_trans hnn1 h1)

/-- Every prime's abundancy is strictly positive and `≥ 1`. -/
lemma abundancy_ge_one (p a : ℕ) (hp : 1 ≤ p) : 1 ≤ abundancy p a := by
  have h0 : abundancy p 0 = 1 := by unfold abundancy sigmaPow; simp
  rw [← h0]; exact abundancy_mono p 0 a hp (Nat.zero_le a)

/-- **Universal Pure-Chain Product Ceiling**: For ANY finite pure-row chain `v 0, …, v (k-1)` in
`N.S` (`3 ≤ v 0`, `v (i+1) = pureNext N (v i)` for `i + 1 < k`), the product of abundancies
along the chain is bounded above by `pathUB (v 0)`! -/
theorem chain_prod_le_pathUB (N : OPN24) (k : ℕ) (v : ℕ → ℕ)
    (hv_mem : ∀ i < k, v i ∈ N.S)
    (hv_step : ∀ i, i + 1 < k → isPure N (v i) ∧ v (i + 1) = pureNext N (v i)) :
    k = 0 ∨ ∏ i ∈ Finset.range k, abundancy (v i) (N.exp (v i)) ≤ pathUB (v 0) := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    have hv0_ge3 : 3 ≤ v 0 := (N.hS_prime (v 0) (hv_mem 0 (Nat.zero_lt_succ k))).2
    rw [Finset.prod_range_succ']
    have hhead : abundancy (v 0) (N.exp (v 0)) ≤ (v 0 : ℚ) / ((v 0 : ℚ) - 1) :=
      le_of_lt (abundancy_lt_div_sub_one (v 0) (N.exp (v 0)) (by omega))
    have hhead_nn : 0 ≤ abundancy (v 0) (N.exp (v 0)) :=
      le_trans zero_le_one (abundancy_ge_one (v 0) (N.exp (v 0)) (by omega))
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      unfold pathUB
      have hpQ : (3 : ℚ) ≤ v 0 := by exact_mod_cast hv0_ge3
      have hfac : (1 : ℚ) ≤ ((v 0 : ℚ) ^ 2 + v 0) / ((v 0 : ℚ) ^ 2 + v 0 - 1) := by
        rw [le_div_iff₀ (by nlinarith only [hpQ])]; linarith only [hpQ]
      have h0nn : 0 ≤ (v 0 : ℚ) / ((v 0 : ℚ) - 1) :=
        div_nonneg (by linarith only [hpQ]) (by linarith only [hpQ])
      nlinarith only [hhead, hfac, h0nn]
    | succ m =>
      -- Tail `v 1, …, v (m+1)` satisfies `v 1 ≥ (v 0)^2 + v 0 + 1` and `(v (i+1))^2 ≤ v (i+2)`!
      let w : ℕ → ℚ := fun i =>
        if i ≤ m then (v (i + 1) : ℚ)
        else ((v (m + 1) : ℚ)) ^ (2 ^ (i - m))
      have hw_eq : ∀ i ∈ Finset.range (m + 1), w i = (v (i + 1) : ℚ) := by
        intro i hi; have : i ≤ m := by rw [Finset.mem_range] at hi; omega
        simp [w, this]
      have hw0 : ((v 0 : ℚ) ^ 2 + v 0 + 1) ≤ w 0 := by
        have hstep0 := hv_step 0 (by omega)
        have hgt := (pureNext_mem_and_gt N hstep0.1).2
        rw [← hstep0.2] at hgt
        simp only [w, Nat.zero_le, ↓reduceIte, zero_add]
        exact_mod_cast hgt
      have hw_sq : ∀ i, (w i) ^ 2 ≤ w (i + 1) := by
        intro i
        by_cases hi : i + 1 ≤ m
        · have hi0 : i ≤ m := by omega
          simp only [w, hi0, hi, ↓reduceIte]
          have hst := hv_step (i + 1) (by omega)
          have hgt := (pureNext_mem_and_gt N hst.1).2
          have hgt' : v (i + 1) ^ 2 + v (i + 1) + 1 ≤ v (i + 2) := by
            have heq2 : v (i + 2) = N.pureNext (v (i + 1)) := hst.2
            omega
          have hle : (v (i + 1)) ^ 2 ≤ v (i + 2) := by omega
          exact_mod_cast hle
        · by_cases hi0 : i ≤ m
          · have him : i = m := by omega
            simp only [w, him, le_refl, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            norm_num
          · simp only [w, hi0, hi, ↓reduceIte]
            rw [← pow_mul, show 2 ^ (i - m) * 2 = 2 ^ (i + 1 - m) by
              rw [show i + 1 - m = (i - m) + 1 by omega, pow_succ]]
      have htail_each :
          ∏ i ∈ Finset.range (m + 1), abundancy (v (i + 1)) (N.exp (v (i + 1))) ≤
            ∏ i ∈ Finset.range (m + 1), (w i / (w i - 1)) := by
        have hstep_le : ∀ n ≤ m + 1,
            ∏ i ∈ Finset.range n, abundancy (v (i + 1)) (N.exp (v (i + 1))) ≤
              ∏ i ∈ Finset.range n, (w i / (w i - 1)) := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hle_prev := ih (by omega)
            have hi_mem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
            have hp3 := (N.hS_prime (v (n + 1)) (hv_mem (n + 1) (by omega))).2
            have h1 : abundancy (v (n + 1)) (N.exp (v (n + 1))) ≤ w n / (w n - 1) := by
              rw [hw_eq n hi_mem]
              exact le_of_lt (abundancy_lt_div_sub_one _ _ (by omega))
            have hnn_a : 0 ≤ abundancy (v (n + 1)) (N.exp (v (n + 1))) :=
              le_trans zero_le_one (abundancy_ge_one _ _ (by omega))
            have hnn_w : 0 ≤ ∏ i ∈ Finset.range n, (w i / (w i - 1)) :=
              Finset.prod_nonneg fun i hi => by
                have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)
                have hp3' := (N.hS_prime (v (i + 1)) (hv_mem (i + 1) (by rw [Finset.mem_range] at hi; omega))).2
                rw [hw_eq i hi']
                have hq : (3 : ℚ) ≤ v (i + 1) := by exact_mod_cast hp3'
                exact div_nonneg (by linarith only [hq]) (by linarith only [hq])
            exact mul_le_mul hle_prev h1 hnn_a hnn_w
        exact hstep_le (m + 1) le_rfl
      have hpQ : (3 : ℚ) ≤ v 0 := by exact_mod_cast hv0_ge3
      have htail_sq := superquad_tail_prod_bound (m + 1) ((v 0 : ℚ) ^ 2 + v 0 + 1) w
        (by nlinarith only [hpQ]) hw0 hw_sq
      have htail := le_trans htail_each htail_sq
      have htail_nn : 0 ≤ ∏ i ∈ Finset.range (m + 1), abundancy (v (i + 1)) (N.exp (v (i + 1))) :=
        Finset.prod_nonneg fun i hi => le_trans zero_le_one (abundancy_ge_one _ _ (by
          have := (N.hS_prime (v (i + 1)) (hv_mem (i + 1) (by rw [Finset.mem_range] at hi; omega))).2; omega))
      have hrat_eq : (((v 0 : ℚ) ^ 2 + v 0 + 1) - 1) / (((v 0 : ℚ) ^ 2 + v 0 + 1) - 2) =
          ((v 0 : ℚ) ^ 2 + v 0) / ((v 0 : ℚ) ^ 2 + v 0 - 1) := by ring
      rw [hrat_eq] at htail
      unfold pathUB
      have hprod_mul := mul_le_mul htail hhead hhead_nn
        (div_nonneg (by nlinarith only [hpQ]) (by nlinarith only [hpQ]))
      linarith only [hprod_mul]

end OPN24
end OddPerfect.Paper.BSplit24

end
