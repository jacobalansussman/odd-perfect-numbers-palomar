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

namespace OddPerfect.Paper.BSplit246SoundUB

def pureIter246 (N : OPN246) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => N.pureNext (pureIter246 N r k)

lemma pureIter246_succ_eq (N : OPN246) (r : ℕ) :
    ∀ j, pureIter246 N r (j + 1) = pureIter246 N (N.pureNext r) j
  | 0 => rfl
  | j + 1 => congrArg N.pureNext (pureIter246_succ_eq N r j)

noncomputable def chainLen246 (N : OPN246) (A : Finset ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    letI := Classical.decPred (fun x : ℕ => x ∈ N.S ∧ x ∉ A)
    letI := Classical.decPred (fun x : ℕ => N.isPure x ∧ N.pureNext x ∉ A)
    if r ∈ N.S ∧ r ∉ A then
      if N.isPure r ∧ N.pureNext r ∉ A then 1 + chainLen246 N A (N.pureNext r) fuel else 1
    else 0

def chainSet246 (N : OPN246) (r : ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (pureIter246 N r)

lemma chainLen246_props (N : OPN246) (A : Finset ℕ) (fuel : ℕ) :
    ∀ r,
      (∀ i < chainLen246 N A r fuel, pureIter246 N r i ∈ N.S ∧ pureIter246 N r i ∉ A) ∧
      (∀ i, i + 1 < chainLen246 N A r fuel →
        N.isPure (pureIter246 N r i) ∧ pureIter246 N r (i + 1) = N.pureNext (pureIter246 N r i)) := by
  induction fuel with
  | zero => intro r; simp [chainLen246]
  | succ fuel ih =>
    intro r; unfold chainLen246
    split_ifs with h1 h2
    · have ⟨hm, hs⟩ := ih (N.pureNext r)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact h1
        | succ j => rw [pureIter246_succ_eq]; exact hm j (by omega)
      · cases i with
        | zero => exact ⟨h2.1, rfl⟩
        | succ j => rw [pureIter246_succ_eq, pureIter246_succ_eq]; exact hs j (by omega)
    · refine ⟨fun i hi => ?_, fun i hi => by omega⟩
      have : i = 0 := by omega
      subst this; exact h1
    · simp

lemma pureIter246_strictMono (N : OPN246) {r k : ℕ}
    (hstep : ∀ i, i + 1 < k → N.isPure (pureIter246 N r i) ∧ pureIter246 N r (i + 1) = N.pureNext (pureIter246 N r i)) :
    ∀ i j, i < j → j < k → pureIter246 N r i < pureIter246 N r j := by
  intro i j hij hjk
  induction j with
  | zero => omega
  | succ j ih =>
    have hst := hstep j (by omega)
    have hgt := (OPN246.pureNext_mem_and_gt N hst.1).2
    have hlt1 : pureIter246 N r j < pureIter246 N r (j + 1) := by rw [hst.2]; nlinarith only [hgt]
    by_cases hEq : i = j
    · subst hEq; exact hlt1
    · exact lt_trans (ih (by omega) (by omega)) hlt1

lemma chainSet246_prod_le_pathUB (N : OPN246) (A : Finset ℕ) (r : ℕ) (hr : r ∈ N.S) :
    ∏ x ∈ chainSet246 N r (chainLen246 N A r (N.S.card + 1)), abundancy x (N.exp x) ≤ pathUB r := by
  let k := chainLen246 N A r (N.S.card + 1)
  have ⟨hm, hs⟩ := chainLen246_props N A (N.S.card + 1) r
  have hinj : Set.InjOn (pureIter246 N r) (Finset.range k : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (pureIter246_strictMono N hs i j hlt hj'))
    · rfl
    · exact absurd heq.symm (ne_of_lt (pureIter246_strictMono N hs j i hgt hi'))
  unfold chainSet246; rw [Finset.prod_image hinj]
  rcases chain_prod_le_pathUB_246 N k (pureIter246 N r) (fun i hi => (hm i hi).1) hs with hk0 | hle
  · rw [hk0, Finset.range_zero, Finset.prod_empty]
    exact pathUB_ge_one (N.hS_prime r hr).2
  · exact hle

lemma pureIter246_mem_chainSet (N : OPN246) (A : Finset ℕ) (r : ℕ) :
    ∀ k, (∀ i ≤ k, pureIter246 N r i ∈ N.S ∧ pureIter246 N r i ∉ A) →
      (∀ i < k, N.isPure (pureIter246 N r i)) →
      k < chainLen246 N A r (N.S.card + 1) := by
  classical
  have haux : ∀ fuel r k, k < fuel →
      (∀ i ≤ k, pureIter246 N r i ∈ N.S ∧ pureIter246 N r i ∉ A) →
      (∀ i < k, N.isPure (pureIter246 N r i)) →
      k < chainLen246 N A r fuel := by
    intro fuel; induction fuel with
    | zero => intro _ _ hk; omega
    | succ fuel ih =>
      intro r k hk hmem hpure; unfold chainLen246
      have h0 := hmem 0 (Nat.zero_le k)
      cases k with
      | zero => split_ifs with ha hb <;> first | omega | exact absurd h0 ha
      | succ k' =>
        have hp0 : N.isPure r := hpure 0 (Nat.zero_lt_succ k')
        have h1A : N.pureNext r ∉ A := (hmem 1 (by omega)).2
        have hrec := ih (N.pureNext r) k' (by omega)
          (fun j hj => by rw [← pureIter246_succ_eq]; exact hmem (j + 1) (by omega))
          (fun j hj => by rw [← pureIter246_succ_eq]; exact hpure (j + 1) (by omega))
        split_ifs with ha hb
        · omega
        · exact absurd ⟨hp0, h1A⟩ hb
        · exact absurd h0 ha
  intro k hmem hpure
  have hstep : ∀ i, i + 1 < k + 1 →
      N.isPure (pureIter246 N r i) ∧ pureIter246 N r (i + 1) = N.pureNext (pureIter246 N r i) :=
    fun i hi => ⟨hpure i (by omega), rfl⟩
  have hinj : Set.InjOn (pureIter246 N r) (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (pureIter246_strictMono N hstep i j hlt hj'))
    · rfl
    · exact absurd heq.symm (ne_of_lt (pureIter246_strictMono N hstep j i hgt hi'))
  have hsub : (Finset.range (k + 1)).image (pureIter246 N r) ⊆ N.S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (hmem i (by have := Finset.mem_range.mp hi; omega)).1
  have hcard : k + 1 ≤ N.S.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1; exact h1
  exact haux (N.S.card + 1) r k (by omega) hmem hpure

/-- Backward spine walk: every non-side-leaf `x ∈ (N.S \ N.sideLeaves) \ A` lies in
`chainSet246 N r (chainLen246 N A r (N.S.card + 1))` for some `r ∈ U ∪ (N.spineHeads \ inSet)`! -/
lemma exists_spine_root_covering (N : OPN246) {st : State246} (hv : ValidState246 N st) :
    let inSet := (st.inN.map Prod.fst).toFinset
    let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
    let U := ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).toFinset
    ∀ x ∈ N.S \ A, x ∉ N.sideLeaves →
      ∃ r ∈ U ∪ (N.spineHeads \ inSet),
        x ∈ chainSet246 N r (chainLen246 N A r (N.S.card + 1)) := by
  classical
  intro inSet A U x hx hxSL
  suffices hwalk : ∀ y, y ∈ N.S \ A → y ∉ N.sideLeaves →
      ∃ r ∈ U ∪ (N.spineHeads \ inSet), ∃ k,
        pureIter246 N r k = y ∧
        (∀ i ≤ k, pureIter246 N r i ∈ N.S ∧ pureIter246 N r i ∉ A) ∧
        (∀ i < k, N.isPure (pureIter246 N r i)) by
    rcases hwalk x hx hxSL with ⟨r, hr, k, hkeq, hmem, hpure⟩
    refine ⟨r, hr, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (pureIter246_mem_chainSet N A r k hmem hpure), hkeq⟩⟩
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hy hySL
    have ⟨hyS, hyA⟩ := Finset.mem_sdiff.mp hy
    by_cases hyU : y ∈ U
    · exact ⟨y, Finset.mem_union_left _ hyU, 0, rfl, fun i hi => by
        rw [show i = 0 by omega]; exact ⟨hyS, hyA⟩, fun i hi => by omega⟩
    · have hy_notin : y ∉ inSet := by
        intro hyin; rw [List.mem_toFinset, List.mem_map] at hyin
        rcases hyin with ⟨⟨p, r⟩, hpr, hp⟩; dsimp only at hp; subst p
        cases hr : r.isAssigned
        · exact hyU (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, r), List.mem_filter.mpr ⟨hpr, by simp [hr]⟩, rfl⟩))
        · exact hyA (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, r), List.mem_filter.mpr ⟨hpr, hr⟩, rfl⟩))
      by_cases hyH : y ∈ N.heads
      · have hySH : y ∈ N.spineHeads := Finset.mem_sdiff.mpr ⟨hyH, hySL⟩
        exact ⟨y, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hySH, hy_notin⟩), 0, rfl,
          fun i hi => by rw [show i = 0 by omega]; exact ⟨hyS, hyA⟩, fun i hi => by omega⟩
      · -- `y ∈ (pureSet N).image (pureNext N) = (spinePureSet N).image (pureNext N)`!
        unfold OPN246.heads at hyH; rw [Finset.mem_sdiff] at hyH
        have hy_img : y ∈ (N.spinePureSet).image (N.pureNext) := by
          rw [← pureSet_image_eq_spinePureSet_image]
          by_contra hni; exact hyH ⟨hyS, hni⟩
        rcases Finset.mem_image.mp hy_img with ⟨z, hzSP, hzy⟩
        have ⟨hzP, hzSL⟩ := Finset.mem_sdiff.mp hzSP
        have hzPure : N.isPure z := (Finset.mem_filter.mp hzP).2
        have hzA : z ∉ A := by
          intro hzA_mem
          simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter] at hzA_mem
          rcases hzA_mem with ⟨⟨z', rz⟩, ⟨hzm, hrz⟩, hz'eq⟩; dsimp only at hz'eq; subst z'
          have hrm := (hv.hIn (z, rz) hzm).2; dsimp only at hrm
          have hrz_reg : rz.isReg = true := by
            cases rz <;> simp [Role246.isAssigned, Role246.isReg] at hrz ⊢
            · exact absurd hrm.1 hzPure.2.1
            · exact absurd hrm.1 hzPure.2.1
            · exact absurd hrm hzPure.2.1
          have hcl := hv.hPureCl (z, rz) hzm hrz_reg hzPure
          rw [hzy] at hcl
          exact hy_notin (List.mem_toFinset.mpr hcl)
        have hlt : z < y := by
          have hgt := (OPN246.pureNext_mem_and_gt N hzPure).2; rw [hzy] at hgt; nlinarith only [hgt]
        rcases ih z hlt (Finset.mem_sdiff.mpr ⟨hzPure.1, hzA⟩) hzSL with ⟨r, hr, k, hkeq, hmem, hpure⟩
        refine ⟨r, hr, k + 1, ?_, ?_, ?_⟩
        · simp only [pureIter246, hkeq, hzy]
        · intro i hi
          by_cases hik : i ≤ k
          · exact hmem i hik
          · have : i = k + 1 := by omega
            subst this; simp only [pureIter246, hkeq, hzy]; exact ⟨hyS, hyA⟩
        · intro i hi
          by_cases hik : i < k
          · exact hpure i hik
          · have : i = k := by omega
            subst this; rw [hkeq]; exact hzPure

/-- Unseen side-leaves attached to the pure spine chain starting at root `r`. -/
noncomputable def unseenSideLeaves (N : OPN246) (st : State246) (r : ℕ) : Finset ℕ := by
  classical
  let inSet := (st.inN.map Prod.fst).toFinset
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  exact (N.sideLeaves \ inSet).filter fun x =>
    ∃ y ∈ chainSet246 N r (chainLen246 N A r (N.S.card + 1)),
      N.isPure y ∧ N.exp y = 4 ∧ N.pureNext x = N.pureNext y

lemma mem_unseenSideLeaves (N : OPN246) (st : State246) (r x : ℕ) :
    x ∈ unseenSideLeaves N st r ↔
      x ∈ N.sideLeaves \ (st.inN.map Prod.fst).toFinset ∧
      ∃ y ∈ chainSet246 N r (chainLen246 N ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset r (N.S.card + 1)),
        N.isPure y ∧ N.exp y = 4 ∧ N.pureNext x = N.pureNext y := by
  classical
  unfold unseenSideLeaves
  simp only [Finset.mem_filter]
lemma unseen_sideLeaf_covered (N : OPN246) {st : State246} (hv : ValidState246 N st) :
    let inSet := (st.inN.map Prod.fst).toFinset
    let U := ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).toFinset
    ∀ x ∈ N.sideLeaves \ inSet, ∃ r ∈ U ∪ (N.spineHeads \ inSet), x ∈ unseenSideLeaves N st r := by
  classical
  intro inSet U x hx
  have ⟨hxSL, hx_notin⟩ := Finset.mem_sdiff.mp hx
  rcases (Finset.mem_filter.mp hxSL).2 with ⟨hxP, hx6, y, hyP, hy4, heq⟩
  have hlocks := merger_46_locks (N.hS_prime x hxP.1).1 (N.hS_prime y hyP.1).1
    (N.hS_prime x hxP.1).2 (N.hS_prime y hyP.1).2
    (by simpa [hx6] using hxP.2.2) (by simpa [OPN246.pureNext, hx6, hy4] using heq)
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  -- `y ∉ A` because every `r4` in `A` has `σ(y^4) < σ(19^6) ≤ σ(x^6)`!
  have hyA : y ∉ A := by
    intro hyA_mem
    simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter] at hyA_mem
    rcases hyA_mem with ⟨⟨y', ry⟩, ⟨hym, hry⟩, hy'eq⟩; dsimp only at hy'eq; subst y'
    have hrm := (hv.hIn (y, ry) hym).2; dsimp only at hrm
    have hry4 : ry = .r4 := by
      cases ry <;> simp [Role246.isAssigned] at hry
      · rw [hrm.2] at hy4; omega
      · rfl
      · rw [hrm.2] at hy4; omega
      · exact absurd hrm.1 hyP.2.1
      · exact absurd hrm.1 hyP.2.1
      · exact absurd hrm hyP.2.1
    have hlt := hv.hNoMergerInA (y, ry) hym hry4 hyP
    dsimp only at hlt
    have hge := sigmaPow_six_strictMono.monotone hlocks.2.1
    have heq' : sigmaPow x 6 = sigmaPow y 4 := by simpa [OPN246.pureNext, hx6, hy4] using heq
    omega
  have hySL : y ∉ N.sideLeaves := by
    intro hysl; have := (Finset.mem_filter.mp hysl).2.2.1; omega
  rcases exists_spine_root_covering N hv y (Finset.mem_sdiff.mpr ⟨hyP.1, hyA⟩) hySL with ⟨r, hr, hy_ch⟩
  exact ⟨r, hr, (mem_unseenSideLeaves N st r x).mpr ⟨hx, y, hy_ch, hyP, hy4, heq⟩⟩

/-- **Caterpillar Unseen Side-Leaf Product Ceiling**: For ANY root `r ∈ N.S` and ANY uniform lower
bound `19 ≤ x_lb` valid on `unseenSideLeaves N st r`, the abundancy product over `unseenSideLeaves N st r`
is bounded above by `(x_lb - 1) / (x_lb - 2)`! -/
lemma unseenSideLeaves_prod_le (N : OPN246) (st : State246) (r x_lb : ℕ)
    (hxlb : 19 ≤ x_lb)
    (hbound : ∀ x ∈ unseenSideLeaves N st r, x_lb ≤ x) :
    ∏ x ∈ unseenSideLeaves N st r, abundancy x (N.exp x) ≤
      ((x_lb : ℚ) - 1) / ((x_lb : ℚ) - 2) := by
  classical
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  let K := chainLen246 N A r (N.S.card + 1)
  have ⟨_, hstep⟩ := chainLen246_props N A (N.S.card + 1) r
  let S_sl := unseenSideLeaves N st r
  let L := S_sl.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S_sl (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S_sl (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    have h1 : ∀ l : List ℕ, l.Nodup → l.Pairwise (· ≤ ·) → l.Pairwise (· < ·) := by
      intro l; induction l with
      | nil => intros; simp
      | cons a tl ih =>
        intro hnd hle
        rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hle ⊢
        exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hnd.2 hle.2⟩
    exact h1 L hL_nodup hL_sorted
  have hprod_eq : ∏ x ∈ S_sl, abundancy x (N.exp x) =
      ∏ i ∈ Finset.range L.length, abundancy (L.getD i 0) (N.exp (L.getD i 0)) := by
    have hL_toFinset : L.toFinset = S_sl := by
      ext x; simp [L, Finset.mem_sort]
    rw [← hL_toFinset, List.prod_toFinset _ hL_nodup]
    clear hL_toFinset hL_lt hL_sorted hL_nodup
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ', ih]
      simp [List.getD]; ring
  rw [hprod_eq]
  cases hlen : L.length with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have hq : (19 : ℚ) ≤ x_lb := by exact_mod_cast hxlb
    rw [le_div_iff₀ (by linarith only [hq])]; linarith only [hq]
  | succ m =>
    have hmem_getD : ∀ i < m + 1, L.getD i 0 ∈ S_sl := fun i hi => by
      have hiL : i < L.length := by omega
      have : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
      rw [this]; exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hiL)
    have hlt_getD : ∀ i, i + 1 < m + 1 → L.getD i 0 < L.getD (i + 1) 0 := fun i hi => by
      have hi1 : i < L.length := by omega
      have hi2 : i + 1 < L.length := by omega
      have e1 : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      have e2 : L.getD (i + 1) 0 = L[i + 1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
      rw [e1, e2]
      exact List.pairwise_iff_getElem.mp hL_lt i (i + 1) hi1 hi2 (by omega)
    refine sideLeaves_chain_prod_le N (m + 1) x_lb (fun i => L.getD i 0) hxlb
      (hbound _ (hmem_getD 0 (by omega)))
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((mem_unseenSideLeaves N st r _).mp (hmem_getD i hi)).1).1).1)
      (fun i hi => ?_)
    -- Prove `(x₁)^2 ≤ x₂` for `x₁ = L[i] < x₂ = L[i+1]` via `sideLeaf_next_gt_sq`!
    set x₁ := L.getD i 0
    set x₂ := L.getD (i + 1) 0
    have hx₁_lt_x₂ : x₁ < x₂ := hlt_getD i hi
    have h1 := (mem_unseenSideLeaves N st r x₁).mp (hmem_getD i (by omega))
    have h2 := (mem_unseenSideLeaves N st r x₂).mp (hmem_getD (i + 1) (by omega))
    rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).2 with ⟨hx₁P, hx₁6, _, _, _, _⟩
    rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2.1).1).2 with ⟨hx₂P, hx₂6, _, _, _, _⟩
    rcases h1.2 with ⟨y₁, hy₁_ch, hy₁P, hy₁4, heq₁⟩
    rcases h2.2 with ⟨y₂, hy₂_ch, hy₂P, hy₂4, heq₂⟩
    have hlocks₁ := merger_46_locks (N.hS_prime x₁ hx₁P.1).1 (N.hS_prime y₁ hy₁P.1).1
      (N.hS_prime x₁ hx₁P.1).2 (N.hS_prime y₁ hy₁P.1).2
      (by simpa [hx₁6] using hx₁P.2.2) (by simpa [OPN246.pureNext, hx₁6, hy₁4] using heq₁)
    have hlocks₂ := merger_46_locks (N.hS_prime x₂ hx₂P.1).1 (N.hS_prime y₂ hy₂P.1).1
      (N.hS_prime x₂ hx₂P.1).2 (N.hS_prime y₂ hy₂P.1).2
      (by simpa [hx₂6] using hx₂P.2.2) (by simpa [OPN246.pureNext, hx₂6, hy₂4] using heq₂)
    have hy₁_lt_y₂ : y₁ < y₂ := by
      have hs1 : sigmaPow x₁ 6 < sigmaPow x₂ 6 := sigmaPow_six_strictMono hx₁_lt_x₂
      have he1 : sigmaPow x₁ 6 = sigmaPow y₁ 4 := by simpa [OPN246.pureNext, hx₁6, hy₁4] using heq₁
      have he2 : sigmaPow x₂ 6 = sigmaPow y₂ 4 := by simpa [OPN246.pureNext, hx₂6, hy₂4] using heq₂
      rw [he1, he2] at hs1
      by_contra hge
      exact not_lt_of_ge (sigmaPow_four_strictMono.monotone (show y₂ ≤ y₁ by omega)) hs1
    -- Both `y₁ = pureIter246 N r j₁` and `y₂ = pureIter246 N r j₂` lie on `chainSet246 N r K`!
    rcases Finset.mem_image.mp hy₁_ch with ⟨j₁, hj₁, hj₁eq⟩
    rcases Finset.mem_image.mp hy₂_ch with ⟨j₂, hj₂, hj₂eq⟩
    have hj₁K : j₁ < chainLen246 N A r (N.S.card + 1) := Finset.mem_range.mp hj₁
    have hj₂K : j₂ < chainLen246 N A r (N.S.card + 1) := Finset.mem_range.mp hj₂
    have hj₁_lt_j₂ : j₁ < j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hlt
      · rw [hj₁eq] at hj₂eq; omega
      · have := pureIter246_strictMono N hstep j₂ j₁ hgt hj₁K
        rw [hj₁eq, hj₂eq] at this; omega
    have hnext_le : sigmaPow x₁ 6 ≤ y₂ := by
      have h1step : pureIter246 N r (j₁ + 1) = sigmaPow x₁ 6 := by
        rw [(hstep j₁ (by omega)).2, hj₁eq, ← heq₁]; simp [OPN246.pureNext, hx₁6]
      rw [← h1step, ← hj₂eq]
      by_cases hEq : j₁ + 1 = j₂
      · rw [hEq]
      · exact le_of_lt (pureIter246_strictMono N hstep (j₁ + 1) j₂ (by omega) hj₂K)
    exact le_of_lt (sideLeaf_next_gt_sq hlocks₁.2.1 hnext_le hlocks₂.2.2.2.2.2)

/-- For any seen unassigned vertex `r`, EVERY `x ∈ unseenSideLeaves N st r` satisfies `sideLeafLB r ≤ x`! -/
lemma sideLeafLB_le_unseen (N : OPN246) (st : State246) (r x : ℕ)
    (hx : x ∈ unseenSideLeaves N st r) : sideLeafLB r ≤ x := by
  classical
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  have ⟨_, hstep⟩ := chainLen246_props N A (N.S.card + 1) r
  have hxm := (mem_unseenSideLeaves N st r x).mp hx
  rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxm.1).1).2 with ⟨hxP, hx6, _, _, _, _⟩
  rcases hxm.2 with ⟨y, hy_ch, hyP, hy4, heq⟩
  have hlocks := merger_46_locks (N.hS_prime x hxP.1).1 (N.hS_prime y hyP.1).1
    (N.hS_prime x hxP.1).2 (N.hS_prime y hyP.1).2
    (by simpa [hx6] using hxP.2.2) (by simpa [OPN246.pureNext, hx6, hy4] using heq)
  rcases Finset.mem_image.mp hy_ch with ⟨j, hj, hjeq⟩
  have hjK : j < chainLen246 N A r (N.S.card + 1) := Finset.mem_range.mp hj
  unfold sideLeafLB
  set wEff := if 13 ≤ r && r % 7 == 6 && r % 5 != 1 then r else r * r + r + 1
  have hwEff_le_y : wEff ≤ y := by
    by_cases hcond : (decide (13 ≤ r) && (r % 7 == 6) && (r % 5 != 1)) = true
    · have hw : wEff = r := by simp [wEff, hcond]
      rw [hw, ← hjeq]
      cases j with
      | zero => simp [pureIter246]
      | succ j' => exact le_of_lt (pureIter246_strictMono N hstep 0 (j' + 1) (by omega) hjK)
    · have hw : wEff = r * r + r + 1 := by simp [wEff, hcond]
      rw [hw]
      cases j with
      | zero =>
        exfalso; simp only [pureIter246] at hjeq; subst hjeq
        have htrue : (decide (13 ≤ r) && (r % 7 == 6) && (r % 5 != 1)) = true := by
          simp [hlocks.2.2.1, hlocks.2.2.2.1, hlocks.2.2.2.2.1]
        exact hcond htrue
      | succ j' =>
        have h1 : r ^ 2 + r + 1 ≤ pureIter246 N r 1 := by
          have hst0 := hstep 0 (by omega)
          rw [hst0.2]; exact (OPN246.pureNext_mem_and_gt N hst0.1).2
        have h2 : pureIter246 N r 1 ≤ y := by
          rw [← hjeq]
          by_cases hj0 : j' = 0
          · subst hj0; exact le_rfl
          · exact le_of_lt (pureIter246_strictMono N hstep 1 (j' + 1) (by omega) hjK)
        nlinarith only [h1, h2]
  have hpow : wEff ^ 4 < 2 * x ^ 6 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hwEff_le_y 4) hlocks.2.2.2.2.2
  exact (sideLeafLBFromVal_le hlocks.2.1 hpow).2

end OddPerfect.Paper.BSplit246SoundUB

end
