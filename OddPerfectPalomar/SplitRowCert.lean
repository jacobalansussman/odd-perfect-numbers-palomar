module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace OddPerfect.Paper.SplitRowCert

open scoped BigOperators

/-! ## Section 1: Exact Prime-Power Abundancy & Super-Quadratic Tail Product Bound -/

/-- Sum of divisors `σ(p^a) = ∑_{i=0}^a p^i` of a prime power. -/
def sigmaPow (p a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (a + 1), p ^ i

/-- Rational abundancy index `I(p^a) = σ(p^a) / p^a`. -/
def abundancy (p a : ℕ) : ℚ :=
  (sigmaPow p a : ℚ) / ((p : ℚ) ^ a)

lemma sigmaPow_succ (p a : ℕ) : sigmaPow p (a + 1) = sigmaPow p a + p ^ (a + 1) := by
  unfold sigmaPow
  rw [Finset.sum_range_succ]

lemma mul_sigmaPow_add_one (p a : ℕ) : p * sigmaPow p a + 1 = sigmaPow p (a + 1) := by
  induction a with
  | zero =>
    unfold sigmaPow
    simp
  | succ a ih =>
    rw [sigmaPow_succ, mul_add, add_right_comm, ih, ← pow_succ', ← sigmaPow_succ]

lemma mul_sub_one_sigmaPow (p a : ℕ) :
    ((p : ℚ) - 1) * (sigmaPow p a : ℚ) + 1 = (p : ℚ) ^ (a + 1) := by
  have h1 : (p : ℚ) * (sigmaPow p a : ℚ) + 1 = (sigmaPow p (a + 1) : ℚ) := by
    exact_mod_cast mul_sigmaPow_add_one p a
  have h2 : (sigmaPow p (a + 1) : ℚ) = (sigmaPow p a : ℚ) + (p : ℚ) ^ (a + 1) := by
    exact_mod_cast sigmaPow_succ p a
  linarith only [h1, h2]

/-- Strict ceiling: for every `p ≥ 2` and `a ≥ 0`, `I(p^a) < p / (p - 1)`. -/
theorem abundancy_lt_div_sub_one (p a : ℕ) (hp : 2 ≤ p) :
    abundancy p a < (p : ℚ) / ((p : ℚ) - 1) := by
  unfold abundancy
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith only [hpQ]
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith only [hpQ]
  have hpow : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hp_pos a
  rw [div_lt_div_iff₀ hpow hpm1]
  have hid := mul_sub_one_sigmaPow p a
  have hmul : (p : ℚ) * (p : ℚ) ^ a = (p : ℚ) ^ (a + 1) := by ring
  linarith only [hid, hmul]

private lemma abundancy_le_succ (p a : ℕ) (hp : 1 ≤ p) :
    abundancy p a ≤ abundancy p (a + 1) := by
  unfold abundancy
  have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith only [hpQ]
  have hpow : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hp_pos a
  have hpow1 : (0 : ℚ) < (p : ℚ) ^ (a + 1) := pow_pos hp_pos (a + 1)
  rw [div_le_div_iff₀ hpow hpow1]
  have h1 : (p : ℚ) * (sigmaPow p a : ℚ) + 1 = (sigmaPow p (a + 1) : ℚ) := by
    exact_mod_cast mul_sigmaPow_add_one p a
  have hmul : (sigmaPow p a : ℚ) * (p : ℚ) ^ (a + 1) =
      ((p : ℚ) * (sigmaPow p a : ℚ)) * (p : ℚ) ^ a := by ring
  have hr : ((p : ℚ) * (sigmaPow p a : ℚ) + 1) * (p : ℚ) ^ a =
      ((p : ℚ) * (sigmaPow p a : ℚ)) * (p : ℚ) ^ a + (p : ℚ) ^ a := by ring
  rw [hmul, ← h1, hr]
  linarith only [hpow]

/-- Exact monotonicity: for `p ≥ 1` and `a ≤ b`, `I(p^a) ≤ I(p^b)`. -/
theorem abundancy_mono (p a b : ℕ) (hp : 1 ≤ p) (hab : a ≤ b) :
    abundancy p a ≤ abundancy p b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (abundancy_le_succ p _ hp)

lemma div_sub_one_anti {a b : ℚ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have ha1 : 0 < a - 1 := by linarith only [ha]
  have hb1 : 0 < b - 1 := by linarith only [ha, hab]
  rw [div_le_div_iff₀ hb1 ha1]
  have hid : a * (b - 1) - b * (a - 1) = b - a := by ring
  linarith only [hid, hab]

lemma sub_one_div_sub_two_anti {a b : ℚ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (b - 1) / (b - 2) ≤ (a - 1) / (a - 2) := by
  have ha2 : 0 < a - 2 := by linarith only [ha]
  have hb2 : 0 < b - 2 := by linarith only [ha, hab]
  rw [div_le_div_iff₀ hb2 ha2]
  have hid : (a - 1) * (b - 2) - (b - 1) * (a - 2) = b - a := by ring
  linarith only [hid, hab]

/-- Exact 1-step super-quadratic inequality: for all `y ≥ 3`,
`(y / (y - 1)) * ((y^2 - 1) / (y^2 - 2)) < (y - 1) / (y - 2)`. -/
theorem tail_step_lt (y : ℚ) (hy : 3 ≤ y) :
    (y / (y - 1)) * ((y ^ 2 - 1) / (y ^ 2 - 2)) < (y - 1) / (y - 2) := by
  have h1 : 0 < y - 1 := by linarith only [hy]
  have h2 : 0 < y - 2 := by linarith only [hy]
  have h3 : 0 < y ^ 2 - 2 := by nlinarith only [hy]
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos h1 h3) h2]
  have hid :
      (y - 1) * ((y - 1) * (y ^ 2 - 2)) - y * (y ^ 2 - 1) * (y - 2) = 2 * (y - 1) := by
    ring
  linarith only [hid, h1]

/-- **Pure-`ℚ` Super-Quadratic Tail Product Bound (`Branching.md` §5)**:
For any finite chain `v 0, …, v (k-1)` with `3 ≤ y ≤ v 0` and `(v i)^2 ≤ v (i + 1)`,
`∏_{i < k} v i / (v i - 1) ≤ (y - 1) / (y - 2)`. -/
theorem superquad_tail_prod_bound (k : ℕ) :
    ∀ (y : ℚ) (v : ℕ → ℚ), 3 ≤ y → y ≤ v 0 → (∀ i, (v i) ^ 2 ≤ v (i + 1)) →
      ∏ i ∈ Finset.range k, (v i / (v i - 1)) ≤ (y - 1) / (y - 2) := by
  induction k with
  | zero =>
    intro y _ hy _ _
    simp only [Finset.range_zero, Finset.prod_empty]
    have h2 : 0 < y - 2 := by linarith only [hy]
    rw [le_div_iff₀ h2]
    linarith only [hy]
  | succ k ih =>
    intro y v hy hv0 hsq
    rw [Finset.prod_range_succ']
    have hy2_ge3 : 3 ≤ y ^ 2 := by nlinarith only [hy]
    have hv1_ge : y ^ 2 ≤ v 1 := by
      have h0sq : y ^ 2 ≤ (v 0) ^ 2 := by nlinarith only [hy, hv0]
      linarith only [h0sq, hsq 0]
    have htail :
        ∏ i ∈ Finset.range k, (v (i + 1) / (v (i + 1) - 1)) ≤ (y ^ 2 - 1) / (y ^ 2 - 2) :=
      ih (y ^ 2) (fun i => v (i + 1)) hy2_ge3 hv1_ge (fun i => hsq (i + 1))
    have hhead : v 0 / (v 0 - 1) ≤ y / (y - 1) :=
      div_sub_one_anti (by linarith only [hy]) hv0
    have hhead_nn : 0 ≤ v 0 / (v 0 - 1) := by
      have hp0 : 0 ≤ v 0 := by linarith only [hy, hv0]
      have hp1 : 0 ≤ v 0 - 1 := by linarith only [hy, hv0]
      exact div_nonneg hp0 hp1
    have htail_ub_nn : 0 ≤ (y ^ 2 - 1) / (y ^ 2 - 2) := by
      have hn : 0 ≤ y ^ 2 - 1 := by linarith only [hy2_ge3]
      have hd : 0 ≤ y ^ 2 - 2 := by linarith only [hy2_ge3]
      exact div_nonneg hn hd
    have hmul :
        (∏ i ∈ Finset.range k, (v (i + 1) / (v (i + 1) - 1))) * (v 0 / (v 0 - 1)) ≤
          (y / (y - 1)) * ((y ^ 2 - 1) / (y ^ 2 - 2)) := by
      calc
        (∏ i ∈ Finset.range k, (v (i + 1) / (v (i + 1) - 1))) * (v 0 / (v 0 - 1))
            ≤ ((y ^ 2 - 1) / (y ^ 2 - 2)) * (v 0 / (v 0 - 1)) :=
          mul_le_mul_of_nonneg_right htail hhead_nn
        _ ≤ ((y ^ 2 - 1) / (y ^ 2 - 2)) * (y / (y - 1)) :=
          mul_le_mul_of_nonneg_left hhead htail_ub_nn
        _ = (y / (y - 1)) * ((y ^ 2 - 1) / (y ^ 2 - 2)) := mul_comm _ _
    exact le_trans hmul (le_of_lt (tail_step_lt y hy))

/-! ## Section 2: Branch-and-Bound Soundness Framework -/

/-- Soundness of component-count pruning (`c_min = max c_heads c_endpoints > max_b + 1`). -/
theorem patched_component_pruning_sound {m max_b c_heads c_endpoints : ℕ}
    (h_heads : c_heads ≤ m) (h_ends : c_endpoints ≤ m) (hm : m ≤ max_b + 1)
    (h_prune : max_b + 1 < max c_heads c_endpoints) : False := by
  omega

/-- Every unseen component head (`m - c_heads` of them) is covered
by `r_rem := (max_b + 1) - c_heads` available prime slots (independent of `c_endpoints`). -/
theorem patched_r_rem_bound {m max_b c_heads : ℕ}
    (h_heads : c_heads ≤ m) (hm : m ≤ max_b + 1) :
    m - c_heads ≤ (max_b + 1) - c_heads := by
  omega

/-- Soundness of rational lower/upper abundancy pruning for an exact OPN (`I = 2`). -/
theorem abundancy_lb_ub_pruning {I lb ub : ℚ} (hI : I = 2) :
    (lb ≤ I → 2 < lb → False) ∧ (I ≤ ub → ub < 2 → False) := by
  constructor <;> intro h1 h2 <;> linarith only [hI, h1, h2]

/-- Exhaustive pure-kernel branch-and-bound refutation tree for a predicate `P` on `α`. -/
inductive RefuteTree {α : Type*} : (α → Prop) → Prop where
  | leafFalse {P : α → Prop} (h : ∀ x, ¬ P x) : RefuteTree P
  | branch2 {P : α → Prop} (Q : α → Prop)
      (t1 : RefuteTree (fun x => P x ∧ Q x))
      (t2 : RefuteTree (fun x => P x ∧ ¬ Q x)) : RefuteTree P
  | branchFin {P : α → Prop} {n : ℕ} (Q : Fin n → α → Prop)
      (hcov : ∀ x, P x → ∃ i : Fin n, Q i x)
      (sub : ∀ i : Fin n, RefuteTree (fun x => P x ∧ Q i x)) : RefuteTree P

/-- Universal soundness: any `RefuteTree P` unconditionally refutes `P x` for all `x`. -/
theorem RefuteTree.sound {α : Type*} {P : α → Prop} (T : RefuteTree P) : ∀ x, ¬ P x := by
  induction T with
  | leafFalse h => exact h
  | branch2 Q _ _ ih1 ih2 =>
    intro x hx
    by_cases hq : Q x
    · exact ih1 x ⟨hx, hq⟩
    · exact ih2 x ⟨hx, hq⟩
  | branchFin Q hcov _ ih =>
    intro x hx
    rcases hcov x hx with ⟨i, hi⟩
    exact ih i x ⟨hx, hi⟩

/-! ## Section 3: Certified `b = 2` Core `{2, 4, 6}` Refutation Branches & Sharp Near-Misses -/

/-- Exact rational upper-bound certificates closing all core `b = 2` (`≤ 3` components)
`{2, 4, 6}` branches (`3 ∉ N`; `3^4` and `3^6` with `5 ∉ N`; `3^2` with `5, 7 ∉ N`),
using `path_ub(3) = 52/33`, `path_ub(5) = 186/145`, `path_ub(7) = 1120400/960057`,
`path_ub(11) = 11/10`, `path_ub(17) = 5526/5185`, `m_ub = (19/18)*(13/12)^2`,
and `m_no13 = (19/18)*(41/40)^2`. -/
theorem b_le_2_core_ub_exclusions :
    -- 3 ∉ N (all 3 merger/path combinations of ≤ 3 components):
    ((186 : ℚ) / 145) * ((19 / 18) * (13 / 12) ^ 2) ^ 2 < 2 ∧
    ((186 : ℚ) / 145) * (1120400 / 960057) * ((19 / 18) * (13 / 12) ^ 2) < 2 ∧
    ((186 : ℚ) / 145) * (1120400 / 960057) * (11 / 10) < 2 ∧
    -- 3^4 (121 = 11^2 split) & 3^6 (1093 pure) with 5 ∉ N:
    ((121 : ℚ) / 81) * (1120400 / 960057) * (11 / 10) < 2 ∧
    ((121 : ℚ) / 81) * (1120400 / 960057) * ((19 / 18) * (41 / 40) ^ 2) < 2 ∧
    ((1093 : ℚ) / 729) * (1092 / 1091) * (1120400 / 960057) * (11 / 10) < 2 ∧
    -- 3^2 (13 used, so merger arm y ≥ 41!) with 5 ∉ N and 7 ∉ N:
    ((52 : ℚ) / 33) * (11 / 10) * (5526 / 5185) < 2 ∧
    ((52 : ℚ) / 33) * (11 / 10) * ((19 / 18) * (41 / 40) ^ 2) < 2 ∧
    ((52 : ℚ) / 33) * ((19 / 18) * (41 / 40) ^ 2) ^ 2 < 2 := by
  norm_num

/-- Exact rational lower-bound contradictions closing the dense small-prime cores
`(3^2, 5^2, 7^2)` (forcing `13, 31, 19`, even if `13 = Q^1`) and `(3^2, 5^5, 7^2)`
(forcing `13^2, 19^2` since `5 = Q`). -/
theorem b_le_2_core_lb_exclusions :
    abundancy 3 2 * abundancy 5 2 * abundancy 7 2 *
      abundancy 13 1 * abundancy 31 2 * abundancy 19 2 > 2 ∧
    abundancy 3 2 * abundancy 5 5 * abundancy 7 2 *
      abundancy 13 2 * abundancy 19 2 > 2 := by
  unfold abundancy sigmaPow
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero]

/-- Sharpness near-miss witnesses right at the threshold of `B-SPLIT-24` (`b = 4`:
`{3^2, 5^1, 13^4, 17^4, 419^2}` hits `1.999905 < 2`) and `B-SPLIT-246` (`b = 3`:
`{3^2, 5^{≥5}, 13^6, 71^2, 127^4}` hits `1.999701 < 2`). -/
theorem sharp_near_miss_witnesses :
    (1999905 : ℚ) / 1000000 <
      abundancy 3 2 * abundancy 5 1 * abundancy 13 4 * abundancy 17 4 * abundancy 419 2 ∧
    abundancy 3 2 * abundancy 5 1 * abundancy 13 4 * abundancy 17 4 * abundancy 419 2 < 2 ∧
    (1999701 : ℚ) / 1000000 <
      abundancy 3 2 * ((5 : ℚ) / 4) * abundancy 13 6 * abundancy 71 2 * abundancy 127 4 ∧
    abundancy 3 2 * ((5 : ℚ) / 4) * abundancy 13 6 * abundancy 71 2 * abundancy 127 4 < 2 := by
  unfold abundancy sigmaPow
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero]

end OddPerfect.Paper.SplitRowCert

end
