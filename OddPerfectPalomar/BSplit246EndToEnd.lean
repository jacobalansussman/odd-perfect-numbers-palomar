module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Sound
public import OddPerfectPalomar.BSplit24SoundUB
public import OddPerfectPalomar.BSplit246Core
public import OddPerfectPalomar.BSplit246Verifier
public import OddPerfectPalomar.BSplit246Sound
public import OddPerfectPalomar.BSplit246SoundUB

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Sound
open OddPerfect.Paper.BSplit24SoundUB
open OddPerfect.Paper.BSplit246
open OddPerfect.Paper.BSplit246.OPN246
open OddPerfect.Paper.BSplit246Verifier
open OddPerfect.Paper.BSplit246Sound
open OddPerfect.Paper.BSplit246SoundUB

namespace OddPerfect.Paper.BSplit246EndToEnd

def slFactor (k : ℕ) : ℚ := ((k : ℚ) - 1) / ((k : ℚ) - 2)

lemma slFactor_ge_one {k : ℕ} (hk : 19 ≤ k) : (1 : ℚ) ≤ slFactor k := by
  unfold slFactor
  have hq : (19 : ℚ) ≤ k := by exact_mod_cast hk
  rw [le_div_iff₀ (by linarith only [hq])]; linarith only [hq]

lemma catPathUBFrac_eq {w xMin : ℕ} (hw : 3 ≤ w) (hx : 19 ≤ xMin) :
    (0 : ℚ) < ((catPathUBFrac w xMin).2 : ℚ) ∧
    ((catPathUBFrac w xMin).1 : ℚ) / ((catPathUBFrac w xMin).2 : ℚ) =
      pathUB w * slFactor (max xMin (sideLeafLB w)) := by
  unfold catPathUBFrac pathUBFrac246 pathUB slFactor
  dsimp only
  set xLb := max xMin (sideLeafLB w)
  have hxLb : 19 ≤ xLb := le_trans hx (le_max_left _ _)
  have hwQ : (3 : ℚ) ≤ w := by exact_mod_cast hw
  have hxQ : (19 : ℚ) ≤ xLb := by exact_mod_cast hxLb
  have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith only [hwQ]
  have h2 : (0 : ℚ) < (w : ℚ) ^ 2 + w - 1 := by nlinarith only [hwQ]
  have h3 : (0 : ℚ) < (xLb : ℚ) - 2 := by linarith only [hxQ]
  have hc1 : (((w - 1 : ℕ) : ℚ)) = (w : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc2 : (((w * w + w - 1 : ℕ) : ℚ)) = (w : ℚ) ^ 2 + w - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hc3 : (((xLb - 1 : ℕ) : ℚ)) = (xLb : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc4 : (((xLb - 2 : ℕ) : ℚ)) = (xLb : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.cast_mul, hc1, hc2, hc3, hc4]
  refine ⟨mul_pos (mul_pos h1 h2) h3, ?_⟩
  push_cast; field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]

lemma finset_prod_le_prod_rat {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℚ)
    (h0 : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a S)
    have hlea := hle a (Finset.mem_insert_self a S)
    have h0S : ∀ x ∈ S, 0 ≤ f x := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hleS : ∀ x ∈ S, f x ≤ g x := fun x hx => hle x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hlea (ih h0S hleS) (Finset.prod_nonneg h0S) (le_trans h0a hlea)

lemma availCatFrac_eq {q xMin : ℕ} (hq : 3 ≤ q) (hx : 19 ≤ xMin) :
    let pr : ℕ × ℕ := ((pathUBFrac246 q).1 * (xMin - 1), (pathUBFrac246 q).2 * (xMin - 2))
    (0 : ℚ) < (pr.2 : ℚ) ∧
    (pr.1 : ℚ) / (pr.2 : ℚ) = pathUB q * slFactor xMin := by
  have hqQ : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hxQ : (19 : ℚ) ≤ xMin := by exact_mod_cast hx
  have h1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith only [hqQ]
  have h2 : (0 : ℚ) < (q : ℚ) ^ 2 + q - 1 := by nlinarith only [hqQ]
  have h3 : (0 : ℚ) < (xMin : ℚ) - 2 := by linarith only [hxQ]
  have hc1 : (((q - 1 : ℕ) : ℚ)) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc2 : (((q * q + q - 1 : ℕ) : ℚ)) = (q : ℚ) ^ 2 + q - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hc3 : (((xMin - 1 : ℕ) : ℚ)) = (xMin : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc4 : (((xMin - 2 : ℕ) : ℚ)) = (xMin : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  dsimp only [pathUBFrac246, pathUB, slFactor]
  simp only [Nat.cast_mul, hc1, hc2, hc3, hc4]
  refine ⟨mul_pos (mul_pos h1 h2) h3, ?_⟩
  push_cast; field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]

lemma roleUB246_ge_target (N : OPN246) {st : State246} (hv : ValidState246 N st)
    {xMin : ℕ} (hx19 : 19 ≤ xMin) {pr : ℕ × Role246} (hpr : pr ∈ st.inN) :
    let (n, d) := roleUBFrac246 xMin pr.1 pr.2
    (0 : ℚ) < (d : ℚ) ∧
    (if pr.2.isAssigned then abundancy pr.1 (N.exp pr.1)
      else pathUB pr.1 * slFactor (max xMin (sideLeafLB pr.1))) ≤ (n : ℚ) / (d : ℚ) := by
  rcases pr with ⟨p, r⟩
  have ⟨hpS, hrm⟩ := hv.hIn (p, r) hpr
  dsimp only at hpS hrm ⊢
  have hp3 : 3 ≤ p := (N.hS_prime p hpS).2
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  cases r with
  | none =>
    simp only [Role246.isAssigned, Bool.false_eq_true, ↓reduceIte, roleUBFrac246]
    have ⟨hd, heq⟩ := catPathUBFrac_eq hp3 hx19
    exact ⟨hd, le_of_eq heq.symm⟩
  | r2 =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom2_246_eq]; push_cast; rfl
  | r4 =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom4_246_eq]; push_cast; rfl
  | r6 =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom6_246_eq]; push_cast; rfl
  | rQ1 =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    refine ⟨by linarith only [hpQ], ?_⟩
    rw [hrm.2]; unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; rw [add_comm]
  | rQ5 =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    have hcast : (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    exact ⟨by linarith only [hpQ], le_of_lt (abundancy_lt_div_sub_one p (N.exp p) (by omega))⟩
  | rQ =>
    simp only [Role246.isAssigned, ↓reduceIte, roleUBFrac246]
    have hcast : (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    exact ⟨by linarith only [hpQ], le_of_lt (abundancy_lt_div_sub_one p (N.exp p) (by omega))⟩

private lemma list_prod_mul_const {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ) :
    (L.map fun x => f x * c).prod = (L.map f).prod * c ^ L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]; ring

/-- **Soundness of `leafUB` for `B-SPLIT-246`** (`n2 < 2 * d2` contradicts `I(N) = 2`). -/
lemma leafUB246_sound {T : Table246} (hT : Table246Sound T) (N : OPN246) {st : State246}
    (hv : ValidState246 N st) (h : checkUBLeaf246 T st = true) : False := by
  classical
  unfold checkUBLeaf246 at h
  set cHeads := countSpineHeads st
  have hcLe3 : ¬ (3 < cHeads) := by
    intro hgt; simp only [hgt, ↓reduceIte] at h; cases h
  simp only [hcLe3, ↓reduceIte] at h
  set rRem := 3 - cHeads
  set avail := takeAvail246 T st rRem
  have hav_len : avail.length = rRem := by
    by_contra hne
    have hne' : (avail.length != rRem) = true := bne_iff_ne.mpr hne
    simp only [hne', ↓reduceIte] at h; cases h
  set xMin := minAvailX T st
  have hx19 : 19 ≤ xMin := minAvailX_ge19 hT st
  let avF : ℕ → ℕ × ℕ := fun q => ((pathUBFrac246 q).1 * (xMin - 1), (pathUBFrac246 q).2 * (xMin - 2))
  have hlt :
      (avail.foldl (fun (acc : ℕ × ℕ) q => let (n, d) := avF q; (acc.1 * n, acc.2 * d))
        (st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac246 xMin pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1))).1 <
      2 * (avail.foldl (fun (acc : ℕ × ℕ) q => let (n, d) := avF q; (acc.1 * n, acc.2 * d))
        (st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac246 xMin pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1))).2 := by
    have hfl : (avail.length != rRem) = false := by simp [hav_len]
    have hstep_eq : (fun (acc : ℕ × ℕ) q =>
        let (pn, pd) := pathUBFrac246 q; (acc.1 * pn * (xMin - 1), acc.2 * pd * (xMin - 2))) =
      (fun (acc : ℕ × ℕ) q => let (n, d) := avF q; (acc.1 * n, acc.2 * d)) := by
      funext acc q; dsimp only [avF]; ext <;> ring
    simpa [cHeads, rRem, avail, xMin, hfl, hstep_eq] using h
  have hf1 := foldl_frac_prod246 st.inN (fun pr => roleUBFrac246 xMin pr.1 pr.2) 1 1
  simp only [one_mul] at hf1
  set r1 := st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac246 xMin pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1)
  have hf2 := foldl_frac_prod246 avail avF r1.1 r1.2
  rw [hf2.1, hf2.2, hf1.1, hf1.2] at hlt
  have hav_ge3 : ∀ q ∈ avail, 3 ≤ q := fun q hq =>
    hT.hOddPrimes_ge3 q (List.mem_filter.mp (List.mem_of_mem_take hq)).1
  have ⟨hd1, hdiv1⟩ := list_frac_prod_div st.inN (fun pr => roleUBFrac246 xMin pr.1 pr.2)
    (fun pr hpr => (roleUB246_ge_target N hv hx19 hpr).1)
  have ⟨hd2, hdiv2⟩ := list_frac_prod_div avail avF
    (fun q hq => (availCatFrac_eq (hav_ge3 q hq) hx19).1)
  have hub_lt2 :
      (st.inN.map fun pr => ((roleUBFrac246 xMin pr.1 pr.2).1 : ℚ) / ((roleUBFrac246 xMin pr.1 pr.2).2 : ℚ)).prod *
      ((avail.map pathUB).prod * (slFactor xMin) ^ avail.length) < 2 := by
    have hav_eq : (avail.map fun q => ((avF q).1 : ℚ) / ((avF q).2 : ℚ)) =
        avail.map fun q => pathUB q * slFactor xMin :=
      List.map_congr_left fun q hq => (availCatFrac_eq (hav_ge3 q hq) hx19).2
    rw [← list_prod_mul_const, ← hav_eq, ← hdiv1, ← hdiv2, div_mul_div_comm, div_lt_iff₀ (mul_pos hd1 hd2)]
    have hltQ :
        (((st.inN.map fun pr => (roleUBFrac246 xMin pr.1 pr.2).1).prod * (avail.map fun q => (avF q).1).prod : ℕ) : ℚ) <
        2 * (((st.inN.map fun pr => (roleUBFrac246 xMin pr.1 pr.2).2).prod * (avail.map fun q => (avF q).2).prod : ℕ) : ℚ) := by
      exact_mod_cast hlt
    simp only [Nat.cast_mul] at hltQ; linarith only [hltQ]
  -- Cover `N.S ⊆ A ∪ C` where `C := (U ∪ H_unseen).biUnion (fun r => chainSet246 N r ... ∪ unseenSideLeaves N st r)`!
  let inSet := (st.inN.map Prod.fst).toFinset
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  let U := ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).toFinset
  let H_unseen := N.spineHeads \ inSet
  let catSet : ℕ → Finset ℕ := fun r =>
    chainSet246 N r (chainLen246 N A r (N.S.card + 1)) ∪ unseenSideLeaves N st r
  let C := (U ∪ H_unseen).biUnion catSet
  have hA_sub : A ⊆ N.S := by
    intro p hp; simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨pr, ⟨hpr, _⟩, rfl⟩; exact (hv.hIn pr hpr).1
  have hU_sub : U ⊆ N.S := by
    intro p hp; simp only [U, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨pr, ⟨hpr, _⟩, rfl⟩; exact (hv.hIn pr hpr).1
  have hH_sub : H_unseen ⊆ N.S := fun p hp =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).1
  have hcat_sub : ∀ r, catSet r ⊆ N.S := fun r x hx => by
    rcases Finset.mem_union.mp hx with hch | hsl
    · rcases Finset.mem_image.mp hch with ⟨i, hi, rfl⟩
      exact ((chainLen246_props N A (N.S.card + 1) r).1 i (Finset.mem_range.mp hi)).1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((mem_unseenSideLeaves N st r x).mp hsl).1).1).1
  have hC_sub : C ⊆ N.S := fun x hx => by
    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩; exact hcat_sub r hxr
  have hcov : N.S ⊆ A ∪ C := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    · by_cases hxSL : x ∈ N.sideLeaves
      · by_cases hxIn : x ∈ inSet
        · -- `x ∈ inSet \ A`, so `x ∈ U`, hence `x ∈ chainSet246 N x ... ⊆ catSet x`!
          have hxU : x ∈ U := by
            rw [List.mem_toFinset, List.mem_map] at hxIn
            rcases hxIn with ⟨⟨p, r⟩, hpr, hp⟩; dsimp only at hp; subst p
            cases hr : r.isAssigned
            · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, r), List.mem_filter.mpr ⟨hpr, by simp [hr]⟩, rfl⟩)
            · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, r), List.mem_filter.mpr ⟨hpr, hr⟩, rfl⟩)) hxA
          have h0lt : 0 < chainLen246 N A x (N.S.card + 1) :=
            pureIter246_mem_chainSet N A x 0 (fun i hi => by rw [show i = 0 by omega]; exact ⟨hx, hxA⟩) (fun i hi => by omega)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hxU,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h0lt, rfl⟩)⟩)
        · rcases unseen_sideLeaf_covered N hv x (Finset.mem_sdiff.mpr ⟨hxSL, hxIn⟩) with ⟨r, hr, hxr⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_right _ hxr⟩)
      · rcases exists_spine_root_covering N hv x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩) hxSL with ⟨r, hr, hxr⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_left _ hxr⟩)
  -- Per-caterpillar product bound!
  have hcat_bound : ∀ r x_lb, r ∈ N.S → 19 ≤ x_lb →
      (∀ x ∈ unseenSideLeaves N st r, x_lb ≤ x) →
      ∏ x ∈ catSet r, abundancy x (N.exp x) ≤ pathUB r * slFactor x_lb := by
    intro r x_lb hrS hxlb hbd
    have hsplit : ∏ x ∈ catSet r, abundancy x (N.exp x) ≤
        (∏ x ∈ chainSet246 N r (chainLen246 N A r (N.S.card + 1)), abundancy x (N.exp x)) *
        (∏ x ∈ unseenSideLeaves N st r, abundancy x (N.exp x)) := by
      dsimp only [catSet]
      have hu : chainSet246 N r (chainLen246 N A r (N.S.card + 1)) ∪ unseenSideLeaves N st r =
          chainSet246 N r (chainLen246 N A r (N.S.card + 1)) ∪
          (unseenSideLeaves N st r \ chainSet246 N r (chainLen246 N A r (N.S.card + 1))) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hu, Finset.prod_union Finset.disjoint_sdiff]
      have hsub := prod_le_prod_of_subset_ge_one
        (S := unseenSideLeaves N st r \ chainSet246 N r (chainLen246 N A r (N.S.card + 1)))
        (T := unseenSideLeaves N st r)
        (f := fun x => abundancy x (N.exp x)) Finset.sdiff_subset fun x hx =>
          abundancy_ge_one x (N.exp x) (by
            have hxS : x ∈ N.S := hcat_sub r (Finset.mem_union_right _ hx)
            have := (N.hS_prime x hxS).2; omega)
      have hnn := Finset.prod_nonneg fun x hx => le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by
        have hxS : x ∈ N.S := hcat_sub r (Finset.mem_union_left _ hx)
        have := (N.hS_prime x hxS).2; omega))
      exact mul_le_mul_of_nonneg_left hsub hnn
    have hch := chainSet246_prod_le_pathUB N A r hrS
    have hsl := unseenSideLeaves_prod_le N st r x_lb hxlb hbd
    have hnn_sl := Finset.prod_nonneg fun x hx => le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by
      have hxS : x ∈ N.S := hcat_sub r (Finset.mem_union_right _ hx)
      have := (N.hS_prime x hxS).2; omega))
    have hnn_p : 0 ≤ pathUB r := le_trans zero_le_one (pathUB_ge_one (N.hS_prime r hrS).2)
    exact le_trans hsplit (mul_le_mul hch hsl hnn_sl hnn_p)
  have h2_le_AUH :
      (2 : ℚ) ≤ (∏ p ∈ A, abundancy p (N.exp p)) *
        (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) *
        (∏ h ∈ H_unseen, pathUB h * slFactor xMin) := by
    rw [← N.hAbund]
    have hstep1 : ∏ x ∈ N.S, abundancy x (N.exp x) ≤ ∏ x ∈ A ∪ C, abundancy x (N.exp x) :=
      prod_le_prod_of_subset_ge_one hcov fun x hx => by
        have hxS : x ∈ N.S := (Finset.mem_union.mp hx).elim (fun h => hA_sub h) (fun h => hC_sub h)
        exact abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x hxS).2; omega)
    have hstep2 : ∏ x ∈ A ∪ C, abundancy x (N.exp x) ≤
        (∏ x ∈ A, abundancy x (N.exp x)) * (∏ x ∈ C, abundancy x (N.exp x)) := by
      have hu : A ∪ C = A ∪ (C \ A) := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hu, Finset.prod_union Finset.disjoint_sdiff]
      have hsub := prod_le_prod_of_subset_ge_one (S := C \ A) (T := C) (f := fun x => abundancy x (N.exp x))
        Finset.sdiff_subset fun x hx => abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hC_sub hx)).2; omega)
      have hnn := Finset.prod_nonneg fun x hx => le_trans zero_le_one (abundancy_ge_one x (N.exp x)
        (by have := (N.hS_prime x (hA_sub hx)).2; omega))
      exact mul_le_mul_of_nonneg_left hsub hnn
    have hdisj_UH : Disjoint U H_unseen := Finset.disjoint_left.mpr fun p hpU hpH => by
      have hpIn : p ∈ inSet := by
        simp only [U, List.mem_toFinset, List.mem_map, List.mem_filter] at hpU
        rcases hpU with ⟨pr, ⟨hpr, _⟩, rfl⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
      exact (Finset.mem_sdiff.mp hpH).2 hpIn
    have hstep3 : ∏ x ∈ C, abundancy x (N.exp x) ≤
        (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) *
        (∏ h ∈ H_unseen, pathUB h * slFactor xMin) := by
      have hbi := prod_biUnion_le_prod_prod (U ∪ H_unseen) catSet (fun x => abundancy x (N.exp x)) fun r _ x hx =>
        abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hcat_sub r hx)).2; omega)
      rw [Finset.prod_union hdisj_UH] at hbi
      have hU_le : ∏ p ∈ U, ∏ x ∈ catSet p, abundancy x (N.exp x) ≤
          ∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p)) := by
        refine finset_prod_le_prod_rat U _ _ (fun p _ => Finset.prod_nonneg fun x hx =>
          le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hcat_sub p hx)).2; omega))) ?_
        intro p hp
        refine hcat_bound p (max xMin (sideLeafLB p)) (hU_sub hp) (le_trans hx19 (le_max_left _ _)) fun x hx => ?_
        have ⟨hxSL, hxNotIn⟩ := Finset.mem_sdiff.mp ((mem_unseenSideLeaves N st p x).mp hx).1
        exact max_le (minAvailX_le_unseen_sideLeaf hT N hv hxSL hxNotIn) (sideLeafLB_le_unseen N st p x hx)
      have hH_le : ∏ h ∈ H_unseen, ∏ x ∈ catSet h, abundancy x (N.exp x) ≤
          ∏ h ∈ H_unseen, pathUB h * slFactor xMin := by
        refine finset_prod_le_prod_rat H_unseen _ _ (fun h _ => Finset.prod_nonneg fun x hx =>
          le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hcat_sub h hx)).2; omega))) ?_
        intro h hh
        refine hcat_bound h xMin (hH_sub hh) hx19 fun x hx => ?_
        have ⟨hxSL, hxNotIn⟩ := Finset.mem_sdiff.mp ((mem_unseenSideLeaves N st h x).mp hx).1
        exact minAvailX_le_unseen_sideLeaf hT N hv hxSL hxNotIn
      have hnn_H0 := Finset.prod_nonneg fun h (_ : h ∈ H_unseen) => Finset.prod_nonneg fun x hx =>
        le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hcat_sub h hx)).2; omega))
      have hnn_U1 : 0 ≤ ∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p)) :=
        Finset.prod_nonneg fun p (hp : p ∈ U) => mul_nonneg
          (le_trans zero_le_one (pathUB_ge_one (N.hS_prime p (hU_sub hp)).2))
          (le_trans zero_le_one (slFactor_ge_one (le_trans hx19 (le_max_left xMin (sideLeafLB p)))))
      exact le_trans hbi (mul_le_mul hU_le hH_le hnn_H0 hnn_U1)
    have hnnA := Finset.prod_nonneg fun x (hx : x ∈ A) =>
      le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hA_sub hx)).2; omega))
    have hcomb := le_trans (le_trans hstep1 hstep2) (mul_le_mul_of_nonneg_left hstep3 hnnA)
    linarith only [hcomb]
  -- Relate `(∏ A) * (∏ U)` to `(st.inN.map roleUBFrac246).prod`:
  have hAU_eq :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) =
        (st.inN.map fun pr => if pr.2.isAssigned then abundancy pr.1 (N.exp pr.1)
          else pathUB pr.1 * slFactor (max xMin (sideLeafLB pr.1))).prod := by
    have hnodupA : ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hv.hNodup
    have hnodupU : ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hv.hNodup
    have hA_eq : ∏ p ∈ A, abundancy p (N.exp p) =
        ((st.inN.filter fun pr => pr.2.isAssigned).map fun pr => abundancy pr.1 (N.exp pr.1)).prod := by
      dsimp only [A]; rw [List.prod_toFinset _ hnodupA, List.map_map]; rfl
    have hU_eq : ∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p)) =
        ((st.inN.filter fun pr => !pr.2.isAssigned).map fun pr => pathUB pr.1 * slFactor (max xMin (sideLeafLB pr.1))).prod := by
      dsimp only [U]; rw [List.prod_toFinset _ hnodupU, List.map_map]; rfl
    rw [hA_eq, hU_eq]; clear hA_eq hU_eq hnodupA hnodupU
    induction st.inN with
    | nil => simp
    | cons pr tl ih =>
      cases hr : pr.2.isAssigned <;> simp [hr, ← ih] <;> ring
  have hAU_le :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) ≤
        (st.inN.map fun pr => ((roleUBFrac246 xMin pr.1 pr.2).1 : ℚ) / ((roleUBFrac246 xMin pr.1 pr.2).2 : ℚ)).prod := by
    rw [hAU_eq]
    refine list_prod_rat_le st.inN _ _ ?_ (fun pr hpr => (roleUB246_ge_target N hv hx19 hpr).2)
    intro pr hpr
    have hp3 := (N.hS_prime pr.1 (hv.hIn pr hpr).1).2
    split_ifs
    · exact le_trans zero_le_one (abundancy_ge_one _ _ (by omega))
    · exact mul_nonneg (le_trans zero_le_one (pathUB_ge_one hp3))
        (le_trans zero_le_one (slFactor_ge_one (le_trans hx19 (le_max_left _ _))))
  -- Bound `∏ h ∈ H_unseen, pathUB h * slFactor xMin ≤ (avail.map pathUB).prod * (slFactor xMin)^avail.length`!
  have hH_le_av : ∏ h ∈ H_unseen, pathUB h * slFactor xMin ≤
      (avail.map pathUB).prod * (slFactor xMin) ^ avail.length := by
    let hs := H_unseen.sort (· ≤ ·)
    have hhs_prod : ∏ h ∈ H_unseen, pathUB h * slFactor xMin = (hs.map pathUB).prod * (slFactor xMin) ^ hs.length := by
      have hnd : hs.Nodup := Finset.sort_nodup H_unseen (· ≤ ·)
      have hto : hs.toFinset = H_unseen := by ext x; simp [hs]
      rw [← hto, List.prod_toFinset _ hnd, list_prod_mul_const]
    rw [hhs_prod]
    let L := T.oddPrimes.filter fun q => !(st.inN.any fun pr => pr.1 == q) && !st.outN.contains q
    have hL_pw : L.Pairwise (· < ·) := List.Pairwise.filter _ hT.hOddPrimes_sorted
    have hhs_pw : hs.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort H_unseen (· ≤ ·)
      have hnd := Finset.sort_nodup H_unseen (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
          (fun heq => absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (ne_of_lt hij))
    have hH_card_le : hs.length ≤ avail.length := by
      rw [hav_len, Finset.length_sort]
      have h1 : cHeads ≤ (N.spineHeads ∩ inSet).card := countSpineHeads_le_card_inter hT N hv
      have h2 : H_unseen.card + (N.spineHeads ∩ inSet).card = N.spineHeads.card :=
        Finset.card_sdiff_add_card_inter N.spineHeads inSet
      have h3 := spineHeads_card_eq_splits_add_one N
      have h4 := hv.hSplitsLe2
      dsimp only [rRem]; omega
    have hdom := sorted_avail_dominates_pathUB L avail hs hL_pw hhs_pw (by rw [hav_len]; rfl) hH_card_le hav_ge3 (by
      intro h hh
      have hhH : h ∈ H_unseen := (Finset.mem_sort (· ≤ ·)).mp hh
      have hhS : h ∈ N.S := hH_sub hhH
      have ⟨hh_prime, hh3⟩ := N.hS_prime h hhS
      refine ⟨hh3, ?_⟩
      by_cases hle109 : h ≤ 109
      · left
        refine List.mem_filter.mpr ⟨hT.hOddPrimes_complete h hh_prime hh3 hle109, ?_⟩
        have hnotin : h ∉ inSet := (Finset.mem_sdiff.mp hhH).2
        have hnotout : h ∉ st.outN := fun ho => hv.hOut h ho hhS
        have b1 : (st.inN.any fun pr => pr.1 == h) = false := by
          cases hb : st.inN.any (fun pr => pr.1 == h) with
          | false => rfl
          | true =>
            exfalso; rcases List.any_eq_true.mp hb with ⟨pr, hpr, heq⟩
            exact hnotin (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, beq_iff_eq.mp heq⟩))
        have b2 : st.outN.contains h = false := by
          cases hb : st.outN.contains h with
          | false => rfl
          | true => exact absurd (by simpa using hb) hnotout
        rw [b1, b2]; rfl
      · right
        intro a ha
        have ha109 := hT.hOddPrimes_le109 a (List.mem_filter.mp ha).1
        omega)
    have hpow_le : (slFactor xMin) ^ hs.length ≤ (slFactor xMin) ^ avail.length :=
      pow_le_pow_right₀ (slFactor_ge_one hx19) hH_card_le
    have hnn_av : 0 ≤ (avail.map pathUB).prod := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → (0 : ℚ) ≤ (l.map pathUB).prod := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_nonneg (le_trans zero_le_one (pathUB_ge_one (hl x (List.mem_cons_self ..))))
            (ihx fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact h1 avail hav_ge3
    have hnn_pow : 0 ≤ (slFactor xMin) ^ hs.length :=
      pow_nonneg (le_trans zero_le_one (slFactor_ge_one hx19)) _
    exact mul_le_mul hdom hpow_le hnn_pow hnn_av
  have hnn_AU : 0 ≤ (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) :=
    mul_nonneg (Finset.prod_nonneg fun p hp => le_trans zero_le_one (abundancy_ge_one p (N.exp p)
      (by have := (N.hS_prime p (hA_sub hp)).2; omega)))
      (Finset.prod_nonneg fun p hp => mul_nonneg
        (le_trans zero_le_one (pathUB_ge_one (N.hS_prime p (hU_sub hp)).2))
        (le_trans zero_le_one (slFactor_ge_one (le_trans hx19 (le_max_left _ _)))))
  have hnn_H : 0 ≤ ∏ h ∈ H_unseen, pathUB h * slFactor xMin :=
    Finset.prod_nonneg fun h hh => mul_nonneg
      (le_trans zero_le_one (pathUB_ge_one (N.hS_prime h (hH_sub hh)).2))
      (le_trans zero_le_one (slFactor_ge_one hx19))
  have hprod_le :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p * slFactor (max xMin (sideLeafLB p))) *
        (∏ h ∈ H_unseen, pathUB h * slFactor xMin) ≤
        (st.inN.map fun pr => ((roleUBFrac246 xMin pr.1 pr.2).1 : ℚ) / ((roleUBFrac246 xMin pr.1 pr.2).2 : ℚ)).prod *
        ((avail.map pathUB).prod * (slFactor xMin) ^ avail.length) :=
    mul_le_mul hAU_le hH_le_av hnn_H (le_trans hnn_AU hAU_le)
  linarith only [h2_le_AUH, hprod_le, hub_lt2]

end OddPerfect.Paper.BSplit246EndToEnd

end
