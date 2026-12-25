module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Verifier
public import OddPerfectPalomar.BSplit24Sound

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Verifier
open OddPerfect.Paper.BSplit24Sound

namespace OddPerfect.Paper.BSplit24SoundUB

/-! ## Section 1: Pure-Chain Cover & Sorted `avail` Domination (`leafUB_sound`) -/

/-- `k`-fold iteration of `pureNext N` starting at `r`. -/
def pureIter (N : OPN24) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => N.pureNext (pureIter N r k)

lemma pureIter_succ_eq (N : OPN24) (r : ℕ) : ∀ j, pureIter N r (j + 1) = pureIter N (N.pureNext r) j
  | 0 => rfl
  | j + 1 => congrArg N.pureNext (pureIter_succ_eq N r j)

/-- Maximal chain length starting at `r ∈ N.S \ A` staying outside `A`. -/
noncomputable def chainLen (N : OPN24) (A : Finset ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    letI := Classical.decPred (fun x : ℕ => x ∈ N.S ∧ x ∉ A)
    letI := Classical.decPred (fun x : ℕ => N.isPure x ∧ N.pureNext x ∉ A)
    if r ∈ N.S ∧ r ∉ A then
      if N.isPure r ∧ N.pureNext r ∉ A then 1 + chainLen N A (N.pureNext r) fuel else 1
    else 0

/-- Elements of the chain of length `k` starting at `r`. -/
def chainSet (N : OPN24) (r : ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (pureIter N r)

lemma chainLen_props (N : OPN24) (A : Finset ℕ) (fuel : ℕ) :
    ∀ r,
      (∀ i < chainLen N A r fuel, pureIter N r i ∈ N.S ∧ pureIter N r i ∉ A) ∧
      (∀ i, i + 1 < chainLen N A r fuel → N.isPure (pureIter N r i) ∧ pureIter N r (i + 1) = N.pureNext (pureIter N r i)) := by
  induction fuel with
  | zero => intro r; simp [chainLen]
  | succ fuel ih =>
    intro r
    unfold chainLen
    split_ifs with h1 h2
    · have ⟨hm, hs⟩ := ih (N.pureNext r)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact h1
        | succ j => rw [pureIter_succ_eq]; exact hm j (by omega)
      · cases i with
        | zero => exact ⟨h2.1, rfl⟩
        | succ j =>
          rw [pureIter_succ_eq, pureIter_succ_eq]
          exact hs j (by omega)
    · refine ⟨fun i hi => ?_, fun i hi => by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact h1
    · simp

lemma pureIter_strictMono (N : OPN24) {r k : ℕ}
    (hstep : ∀ i, i + 1 < k → N.isPure (pureIter N r i) ∧ pureIter N r (i + 1) = N.pureNext (pureIter N r i)) :
    ∀ i j, i < j → j < k → pureIter N r i < pureIter N r j := by
  intro i j hij hjk
  induction j with
  | zero => omega
  | succ j ih =>
    have hst := hstep j (by omega)
    have hgt := (pureNext_mem_and_gt N hst.1).2
    have hlt1 : pureIter N r j < pureIter N r (j + 1) := by
      rw [hst.2]; nlinarith only [hgt]
    by_cases hEq : i = j
    · subst hEq; exact hlt1
    · exact lt_trans (ih (by omega) (by omega)) hlt1

lemma chainSet_prod_le_pathUB (N : OPN24) (A : Finset ℕ) (r : ℕ) (hr : r ∈ N.S) :
    ∏ x ∈ chainSet N r (chainLen N A r (N.S.card + 1)), abundancy x (N.exp x) ≤ pathUB r := by
  let k := chainLen N A r (N.S.card + 1)
  have ⟨hm, hs⟩ := chainLen_props N A (N.S.card + 1) r
  have hinj : Set.InjOn (pureIter N r) (Finset.range k : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < k := Finset.mem_range.mp hi
    have hj' : j < k := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (pureIter_strictMono N hs i j hlt hj'))
    · rfl
    · exact absurd heq.symm (ne_of_lt (pureIter_strictMono N hs j i hgt hi'))
  unfold chainSet
  rw [Finset.prod_image hinj]
  rcases chain_prod_le_pathUB N k (pureIter N r) (fun i hi => (hm i hi).1) hs with hk0 | hle
  · rw [hk0, Finset.range_zero, Finset.prod_empty]
    exact pathUB_ge_one (N.hS_prime r hr).2
  · exact hle

lemma pureIter_mem_chainSet (N : OPN24) (A : Finset ℕ) (r : ℕ) :
    ∀ k, (∀ i ≤ k, pureIter N r i ∈ N.S ∧ pureIter N r i ∉ A) →
      (∀ i < k, N.isPure (pureIter N r i)) →
      k < chainLen N A r (N.S.card + 1) := by
  classical
  have haux : ∀ fuel r k, k < fuel →
      (∀ i ≤ k, pureIter N r i ∈ N.S ∧ pureIter N r i ∉ A) →
      (∀ i < k, N.isPure (pureIter N r i)) →
      k < chainLen N A r fuel := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hk; omega
    | succ fuel ih =>
      intro r k hk hmem hpure
      unfold chainLen
      have h0 := hmem 0 (Nat.zero_le k)
      cases k with
      | zero =>
        split_ifs with ha hb
        · omega
        · omega
        · exact absurd h0 ha
      | succ k' =>
        have hp0 : N.isPure r := hpure 0 (Nat.zero_lt_succ k')
        have h1A : N.pureNext r ∉ A := (hmem 1 (by omega)).2
        have hrec := ih (N.pureNext r) k' (by omega)
          (fun j hj => by rw [← pureIter_succ_eq]; exact hmem (j + 1) (by omega))
          (fun j hj => by rw [← pureIter_succ_eq]; exact hpure (j + 1) (by omega))
        split_ifs with ha hb
        · omega
        · exact absurd ⟨hp0, h1A⟩ hb
        · exact absurd h0 ha
  intro k hmem hpure
  -- Because `pureIter N r` is strictly increasing on `0..k`, `k + 1 ≤ N.S.card`, so `k < N.S.card + 1`!
  have hstep : ∀ i, i + 1 < k + 1 → N.isPure (pureIter N r i) ∧ pureIter N r (i + 1) = N.pureNext (pureIter N r i) :=
    fun i hi => ⟨hpure i (by omega), rfl⟩
  have hinj : Set.InjOn (pureIter N r) (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (pureIter_strictMono N hstep i j hlt hj'))
    · rfl
    · exact absurd heq.symm (ne_of_lt (pureIter_strictMono N hstep j i hgt hi'))
  have hsub : (Finset.range (k + 1)).image (pureIter N r) ⊆ N.S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (hmem i (by have := Finset.mem_range.mp hi; omega)).1
  have hcard : k + 1 ≤ N.S.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1; exact h1
  exact haux (N.S.card + 1) r k (by omega) hmem hpure

/-- Backward walk: every `x ∈ N.S \ A` lies in `chainSet N r (chainLen N A r (N.S.card + 1))`
for some root `r ∈ U ∪ (N.heads \ inSet)`. -/
lemma exists_root_covering (N : OPN24) {st : State24} (hv : ValidState N st) :
    let inSet := (st.inN.map Prod.fst).toFinset
    let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
    let U := ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).toFinset
    ∀ x ∈ N.S \ A, ∃ r ∈ U ∪ (N.heads \ inSet),
      x ∈ chainSet N r (chainLen N A r (N.S.card + 1)) := by
  classical
  intro inSet A U x hx
  suffices hwalk : ∀ y, y ∈ N.S \ A →
      ∃ r ∈ U ∪ (N.heads \ inSet), ∃ k,
        pureIter N r k = y ∧
        (∀ i ≤ k, pureIter N r i ∈ N.S ∧ pureIter N r i ∉ A) ∧
        (∀ i < k, N.isPure (pureIter N r i)) by
    rcases hwalk x hx with ⟨r, hr, k, hkeq, hmem, hpure⟩
    refine ⟨r, hr, ?_⟩
    unfold chainSet
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (pureIter_mem_chainSet N A r k hmem hpure), hkeq⟩
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hy
    have ⟨hyS, hyA⟩ := Finset.mem_sdiff.mp hy
    by_cases hyU : y ∈ U
    · exact ⟨y, Finset.mem_union_left _ hyU, 0, rfl, fun i hi => by
        rw [show i = 0 by omega]; exact ⟨hyS, hyA⟩, fun i hi => by omega⟩
    · have hy_notin : y ∉ inSet := by
        intro hyin
        rw [List.mem_toFinset, List.mem_map] at hyin
        rcases hyin with ⟨⟨p, r⟩, hpr, hp⟩; dsimp only at hp; subst p
        cases hr : r.isAssigned
        · exact hyU (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, r), List.mem_filter.mpr ⟨hpr, by simp [hr]⟩, rfl⟩))
        · exact hyA (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, r), List.mem_filter.mpr ⟨hpr, hr⟩, rfl⟩))
      by_cases hyH : y ∈ N.heads
      · exact ⟨y, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyH, hy_notin⟩), 0, rfl,
          fun i hi => by rw [show i = 0 by omega]; exact ⟨hyS, hyA⟩, fun i hi => by omega⟩
      · -- `y ∉ N.heads`, so `y = pureNext N z` for some `z ∈ N.S` with `isPure N z` and `z < y`!
        unfold heads at hyH; rw [Finset.mem_sdiff] at hyH
        have hy_img : y ∈ (pureSet N).image (pureNext N) := by
          by_contra hni; exact hyH ⟨hyS, hni⟩
        rcases Finset.mem_image.mp hy_img with ⟨z, hzP, hzy⟩
        have hzPure : N.isPure z := (Finset.mem_filter.mp hzP).2
        have hzA : z ∉ A := by
          intro hzA_mem
          simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter] at hzA_mem
          rcases hzA_mem with ⟨⟨z', rz⟩, ⟨hzm, hrz⟩, hz'eq⟩; dsimp only at hz'eq; subst z'
          have hrm := (hv.hIn (z, rz) hzm).2; dsimp only at hrm
          have hrz_reg : rz = .r2 ∨ rz = .r4 := by
            cases rz <;> simp [Role24.isAssigned] at hrz
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hrm.1 hzPure.2.1
            · exact absurd hrm.1 hzPure.2.1
            · exact absurd hrm hzPure.2.1
          have hcl := hv.hPureCl (z, rz) hzm hrz_reg hzPure
          rw [hzy] at hcl
          exact hy_notin (List.mem_toFinset.mpr hcl)
        have hlt : z < y := by
          have hgt := (pureNext_mem_and_gt N hzPure).2; rw [hzy] at hgt; nlinarith only [hgt]
        rcases ih z hlt (Finset.mem_sdiff.mpr ⟨hzPure.1, hzA⟩) with ⟨r, hr, k, hkeq, hmem, hpure⟩
        refine ⟨r, hr, k + 1, ?_, ?_, ?_⟩
        · simp only [pureIter, hkeq, hzy]
        · intro i hi
          by_cases hik : i ≤ k
          · exact hmem i hik
          · have hi_eq : i = k + 1 := by omega
            subst hi_eq; simp only [pureIter, hkeq, hzy]; exact ⟨hyS, hyA⟩
        · intro i hi
          by_cases hik : i < k
          · exact hpure i hik
          · have hi_eq : i = k := by omega
            subst hi_eq; rw [hkeq]; exact hzPure

/-- Covering product inequality: if `S ⊆ T` and `f ≥ 1` on `T`, then `∏_S f ≤ ∏_T f`. -/
lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (hf : ∀ x ∈ T, 1 ≤ f x) : ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have h1 : 1 ≤ ∏ x ∈ T \ S, f x := finset_one_le_prod_rat (T \ S) f fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  have hnn : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hST hx))
  nlinarith only [h1, hnn]

/-- BiUnion product inequality: `∏_{x ∈ R.biUnion g} f x ≤ ∏_{r ∈ R} ∏_{x ∈ g r} f x` when `f ≥ 1`. -/
lemma prod_biUnion_le_prod_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Finset α) (g : α → Finset β) (f : β → ℚ)
    (hf : ∀ r ∈ R, ∀ x ∈ g r, 1 ≤ f x) :
    ∏ x ∈ R.biUnion g, f x ≤ ∏ r ∈ R, ∏ x ∈ g r, f x := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hfR : ∀ r ∈ R, ∀ x ∈ g r, 1 ≤ f x := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hfa : ∀ x ∈ g a, 1 ≤ f x := hf a (Finset.mem_insert_self a R)
    have h1 := ih hfR
    have hunion : ∏ x ∈ g a ∪ R.biUnion g, f x ≤ (∏ x ∈ g a, f x) * (∏ x ∈ R.biUnion g, f x) := by
      have hcov : g a ∪ R.biUnion g = g a ∪ ((R.biUnion g) \ g a) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hcov, Finset.prod_union Finset.disjoint_sdiff]
      have hsub : ∏ x ∈ (R.biUnion g) \ g a, f x ≤ ∏ x ∈ R.biUnion g, f x :=
        prod_le_prod_of_subset_ge_one Finset.sdiff_subset fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩; exact hfR r hr x hxr
      have hnn : 0 ≤ ∏ x ∈ g a, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hfa x hx)
      exact mul_le_mul_of_nonneg_left hsub hnn
    have hnn_a : 0 ≤ ∏ x ∈ g a, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hfa x hx)
    exact le_trans hunion (mul_le_mul_of_nonneg_left h1 hnn_a)

/-- Pointwise sorted list domination: if `avail` is the first `k` elements of `L` (`L` strictly
increasing), `hs` is strictly increasing of length `≤ k`, and every `h ∈ hs` satisfies either
`h ∈ L` or `∀ a ∈ L, a < h`, then `avail[i] ≤ hs[i]` for every `i < hs.length`, hence
`(hs.map pathUB).prod ≤ (avail.map pathUB).prod`! -/
lemma sorted_avail_dominates_pathUB :
    ∀ (L avail hs : List ℕ),
      L.Pairwise (· < ·) →
      hs.Pairwise (· < ·) →
      avail = L.take avail.length →
      hs.length ≤ avail.length →
      (∀ a ∈ avail, 3 ≤ a) →
      (∀ h ∈ hs, 3 ≤ h ∧ (h ∈ L ∨ ∀ a ∈ L, a < h)) →
      (hs.map pathUB).prod ≤ (avail.map pathUB).prod := by
  intro L
  induction L with
  | nil =>
    intro avail hs _ _ hav hlen _ _
    have h0 : avail = [] := by rw [hav]; simp
    have hhs0 : hs.length = 0 := by rw [h0] at hlen; simpa using hlen
    have : hs = [] := List.eq_nil_of_length_eq_zero hhs0
    subst h0; subst this; simp
  | cons a tl ih =>
    intro avail hs hLp hhs hav hlen hge3 hmem
    cases hs with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → (1 : ℚ) ≤ (l.map pathUB).prod := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.prod_cons]
          have hx := pathUB_ge_one (hl x (List.mem_cons_self ..))
          have hxs := ihx fun y hy => hl y (List.mem_cons_of_mem _ hy)
          nlinarith only [hx, hxs]
      exact h1 avail hge3
    | cons h htl =>
      cases avail with
      | nil => simp at hlen
      | cons a' atl =>
        have ha_eq : a' = a := by
          have h1 : a' :: atl = a :: tl.take atl.length := by simpa [List.take] using hav
          exact (List.cons.inj h1).1
        have hatl : atl = tl.take atl.length := by
          have h1 : a' :: atl = a :: tl.take atl.length := by simpa [List.take] using hav
          exact (List.cons.inj h1).2
        subst a'
        have ⟨ha_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hLp
        have ⟨hh_lt_htl, hhtl_pw⟩ := List.pairwise_cons.mp hhs
        have ha_le_h : a ≤ h := by
          rcases (hmem h (List.mem_cons_self ..)).2 with hin | hgt
          · rcases List.mem_cons.mp hin with rfl | hintl
            · exact le_rfl
            · exact le_of_lt (ha_lt_tl h hintl)
          · exact le_of_lt (hgt a (List.mem_cons_self ..))
        have hrec := ih atl htl htl_pw hhtl_pw hatl (by simp at hlen; omega)
          (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
          (fun y hy => by
            have hy_mem := hmem y (List.mem_cons_of_mem _ hy)
            have ha_lt_y : a < y := lt_of_le_of_lt ha_le_h (hh_lt_htl y hy)
            refine ⟨hy_mem.1, ?_⟩
            rcases hy_mem.2 with hin | hgt
            · rcases List.mem_cons.mp hin with rfl | hintl
              · omega
              · exact Or.inl hintl
            · exact Or.inr fun z hz => hgt z (List.mem_cons_of_mem _ hz))
        simp only [List.map_cons, List.prod_cons]
        have hanti := pathUB_anti (hge3 a (List.mem_cons_self ..)) ha_le_h
        have hnn_h : 0 ≤ pathUB h := le_trans zero_le_one (pathUB_ge_one (hmem h (List.mem_cons_self ..)).1)
        have hnn_htl : 0 ≤ (htl.map pathUB).prod := by
          have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → (0 : ℚ) ≤ (l.map pathUB).prod := by
            intro l hl; induction l with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.map_cons, List.prod_cons]
              exact mul_nonneg (le_trans zero_le_one (pathUB_ge_one (hl x (List.mem_cons_self ..))))
                (ihx fun y hy => hl y (List.mem_cons_of_mem _ hy))
          exact h1 htl fun y hy => (hmem y (List.mem_cons_of_mem _ hy)).1
        exact mul_le_mul hanti hrec hnn_htl (le_trans hnn_h hanti)

end OddPerfect.Paper.BSplit24SoundUB

end
