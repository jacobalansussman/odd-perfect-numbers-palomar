module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Verifier

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Verifier

namespace OddPerfect.Paper.BSplit24Sound

/-! ## Section 1: Semantic State Invariant & Algebraic Helper Lemmas -/

def roleMatches (N : OPN24) (p : ℕ) : Role24 → Prop
  | .none => True
  | .r2 => p ≠ N.Q ∧ N.exp p = 2
  | .r4 => p ≠ N.Q ∧ N.exp p = 4
  | .rQ1 => p = N.Q ∧ N.exp p = 1
  | .rQ5 => p = N.Q ∧ 5 ≤ N.exp p
  | .rQ => p = N.Q

noncomputable def assignedRegFinset (st : State24) : Finset ℕ := by
  classical exact ((st.inN.filter fun pr => pr.2.isReg).map Prod.fst).toFinset

/-- Soundness invariant linking search state `st` to a hypothetical `N : OPN24` with `≤ 3` splits. -/
structure ValidState (N : OPN24) (st : State24) : Prop where
  hSplitsLe3 : N.splitRowCount ≤ 3
  hNodup : (st.inN.map Prod.fst).Nodup
  hIn : ∀ pr ∈ st.inN, pr.1 ∈ N.S ∧ roleMatches N pr.1 pr.2
  hOut : ∀ p ∈ st.outN, p ∉ N.S
  hPureCl : ∀ pr ∈ st.inN, (pr.2 = .r2 ∨ pr.2 = .r4) → N.isPure pr.1 →
    N.pureNext pr.1 ∈ st.inN.map Prod.fst
  hPureTo : ∀ q ∈ st.pureTo, q ∉ N.heads
  hHasQ : st.hasQ = true → ∃ pr ∈ st.inN, pr.1 = N.Q ∧ pr.2.isQ = true
  hSplitSet : ∃ L : Finset ℕ, L.card = st.splits ∧
    ∀ p ∈ L, N.isSplit p ∧ ∃ r, (p, r) ∈ st.inN ∧ r.isReg = true
  hCol : ∀ q ∈ N.S, lookupCol st.col q ≤
    (∑ p ∈ assignedRegFinset st, (sigmaPow p (N.exp p)).factorization q) +
    (if st.hasQ then (N.Q + 1).factorization q else 0)

lemma geom2_eq (p : ℕ) : geom2 p = sigmaPow p 2 := by
  unfold geom2; rw [sigmaPow_two]; ring

lemma geom4_eq (p : ℕ) : geom4 p = sigmaPow p 4 := by
  unfold geom4; rw [sigmaPow_four]; ring

lemma geom5_eq (p : ℕ) : geom5 p = sigmaPow p 5 := by
  unfold geom5 sigmaPow; simp [Finset.sum_range_succ]; ring

lemma lookupRole_some_mem {inN : List (ℕ × Role24)} {p : ℕ} {r : Role24}
    (h : lookupRole inN p = some r) : (p, r) ∈ inN := by
  unfold lookupRole at h
  cases hf : inN.find? (fun pr => pr.1 == p) with
  | none => rw [hf] at h; cases h
  | some pr =>
    rw [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp : pr.1 = p := by simpa using List.find?_some hf
    have hr : pr.2 = r := Option.some.inj (by simpa using h)
    rcases pr with ⟨p', r'⟩; dsimp only at hp hr; subst hp; subst hr; exact hmem

lemma mem_of_lookupRole_nodup {inN : List (ℕ × Role24)} (hn : (inN.map Prod.fst).Nodup)
    {p : ℕ} {r₁ r₂ : Role24} (h1 : (p, r₁) ∈ inN) (h2 : (p, r₂) ∈ inN) : r₁ = r₂ := by
  induction inN with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with h2h | h2t
    · cases h2h; rfl
    · exfalso; exact hn.1 (List.mem_map.mpr ⟨(p, r₂), h2t, rfl⟩)
    · exfalso; rw [← h2h] at hn; exact hn.1 (List.mem_map.mpr ⟨(p, r₁), h1t, rfl⟩)
    · exact ih hn.2 h1t h2t

lemma lookupRole_eq_some_of_mem {inN : List (ℕ × Role24)} (hn : (inN.map Prod.fst).Nodup)
    {p : ℕ} {r : Role24} (hm : (p, r) ∈ inN) : lookupRole inN p = some r := by
  unfold lookupRole
  cases hf : inN.find? (fun pr => pr.1 == p) with
  | none =>
    exfalso; have := List.find?_eq_none.mp hf (p, r) hm; simp at this
  | some pr =>
    have hmem := List.mem_of_find?_eq_some hf
    have hp : pr.1 = p := by simpa using List.find?_some hf
    rcases pr with ⟨p', r'⟩; dsimp only at hp; subst hp
    have heq := mem_of_lookupRole_nodup hn hmem hm
    subst heq; rfl

lemma assignedRegFinset_sub_erase (N : OPN24) {st : State24} (hv : ValidState N st) :
    assignedRegFinset st ⊆ N.S.erase N.Q := by
  classical
  intro p hp
  simp only [assignedRegFinset, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨⟨p', r⟩, ⟨hmem, hreg⟩, rfl⟩
  have ⟨hpS, hrm⟩ := hv.hIn (p', r) hmem
  refine Finset.mem_erase.mpr ⟨?_, hpS⟩
  cases r <;> simp [Role24.isReg] at hreg
  · exact hrm.1
  · exact hrm.1

lemma lookupCol_le_exp (N : OPN24) {st : State24} (hv : ValidState N st) {q : ℕ} (hq : q ∈ N.S) :
    lookupCol st.col q ≤ N.exp q := by
  have h1 := hv.hCol q hq
  have hsub := assignedRegFinset_sub_erase N hv
  have hsum : ∑ p ∈ assignedRegFinset st, (sigmaPow p (N.exp p)).factorization q ≤
      ∑ p ∈ N.S.erase N.Q, (sigmaPow p (N.exp p)).factorization q :=
    Finset.sum_le_sum_of_subset hsub
  have hqterm : (if st.hasQ then (N.Q + 1).factorization q else 0) ≤ (N.Q + 1).factorization q := by
    split_ifs <;> omega
  have hbud := N.hCol_budget q hq
  omega

/-! ## Section 2: Soundness of `leafCol`, `leafLB`, and `leafComp` -/

lemma leafCol_sound (N : OPN24) {st : State24} (hv : ValidState N st) (p : ℕ)
    (h : checkColLeaf st p = true) : False := by
  unfold checkColLeaf at h
  cases hl : lookupRole st.inN p with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl] at h
    have hmem := lookupRole_some_mem hl
    have ⟨hpS, hrm⟩ := hv.hIn (p, r) hmem
    dsimp only at hpS hrm
    have hle := lookupCol_le_exp N hv hpS
    cases r with
    | r2 => simp at h; rw [hrm.2] at hle; omega
    | r4 => simp at h; rw [hrm.2] at hle; omega
    | rQ1 => simp at h; rw [hrm.2] at hle; omega
    | none => simp at h
    | rQ5 => simp at h
    | rQ => simp at h

lemma roleLB_le_abundancy (N : OPN24) {st : State24} (hv : ValidState N st)
    {p : ℕ} {r : Role24} (hm : (p, r) ∈ st.inN) :
    let (n, d) := roleLBFrac st.hasQ p r
    (0 : ℚ) < d ∧ (n : ℚ) / (d : ℚ) ≤ abundancy p (N.exp p) := by
  have ⟨hpS, hrm⟩ := hv.hIn (p, r) hm
  dsimp only at hpS hrm
  have hp3 : 3 ≤ p := (N.hS_prime p hpS).2
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  cases r with
  | rQ1 =>
    simp only [roleLBFrac]; refine ⟨by linarith only [hpQ], ?_⟩
    rw [hrm.2]; unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; rw [add_comm]
  | rQ =>
    simp only [roleLBFrac]; refine ⟨by linarith only [hpQ], ?_⟩
    have h1 : 1 ≤ N.exp p := by rw [hrm]; have := N.hExp_Q; omega
    have hle := abundancy_mono p 1 (N.exp p) (by omega) h1
    have heq : abundancy p 1 = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
      unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; ring
    linarith only [hle, heq]
  | rQ5 =>
    simp only [roleLBFrac]; refine ⟨by positivity, ?_⟩
    have hle := abundancy_mono p 5 (N.exp p) (by omega) hrm.2
    have heq : abundancy p 5 = ((geom5 p : ℕ) : ℚ) / ((p ^ 5 : ℕ) : ℚ) := by
      unfold abundancy; rw [geom5_eq]; push_cast; rfl
    linarith only [hle, heq]
  | r2 =>
    simp only [roleLBFrac]; refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom2_eq]; push_cast; rfl
  | r4 =>
    simp only [roleLBFrac]; refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom4_eq]; push_cast; rfl
  | none =>
    simp only [roleLBFrac]
    split_ifs with hcond
    · refine ⟨by linarith only [hpQ], ?_⟩
      have h1 : 1 ≤ N.exp p := by
        by_cases hQ : p = N.Q
        · rw [hQ]; have := N.hExp_Q; omega
        · rcases N.hExp_reg p hpS hQ with h | h <;> omega
      have hle := abundancy_mono p 1 (N.exp p) (by omega) h1
      have heq : abundancy p 1 = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
        unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; ring
      linarith only [hle, heq]
    · refine ⟨by positivity, ?_⟩
      have hneQ : p ≠ N.Q := by
        intro hQ; subst hQ
        have hmod : N.Q % 4 = 1 := N.hQ_mod4
        by_cases hhq : st.hasQ = true
        · rcases hv.hHasQ hhq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
          subst hqeq
          have hreq := mem_of_lookupRole_nodup hv.hNodup hm hqm
          rw [← hreq] at hqisQ; simp [Role24.isQ] at hqisQ
        · simp [hhq, hmod] at hcond
      have h2 : 2 ≤ N.exp p := by rcases N.hExp_reg p hpS hneQ with h | h <;> omega
      have hle := abundancy_mono p 2 (N.exp p) (by omega) h2
      have heq : abundancy p 2 = ((geom2 p : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ) := by
        unfold abundancy; rw [geom2_eq]; push_cast; rfl
      linarith only [hle, heq]

lemma foldl_frac_prod (L : List (ℕ × Role24)) (f : ℕ × Role24 → ℕ × ℕ) (n0 d0 : ℕ) :
    let res := L.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := f pr; (acc.1 * n, acc.2 * d)) (n0, d0)
    res.1 = n0 * (L.map fun pr => (f pr).1).prod ∧
    res.2 = d0 * (L.map fun pr => (f pr).2).prod := by
  induction L generalizing n0 d0 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ⟨h1, h2⟩ := ih (n0 * (f hd).1) (d0 * (f hd).2)
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

lemma finset_one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith only [h1, h2]

lemma prod_sub_le_two (N : OPN24) {A : Finset ℕ} (hA : A ⊆ N.S) :
    ∏ p ∈ A, abundancy p (N.exp p) ≤ 2 := by
  rw [← N.hAbund, ← Finset.prod_sdiff hA]
  have hge1 : 1 ≤ ∏ p ∈ N.S \ A, abundancy p (N.exp p) :=
    finset_one_le_prod_rat (N.S \ A) (fun p => abundancy p (N.exp p)) fun p hp =>
      abundancy_ge_one p (N.exp p) (by have := (N.hS_prime p (Finset.mem_sdiff.mp hp).1).2; omega)
  have hnn : 0 ≤ ∏ p ∈ A, abundancy p (N.exp p) :=
    Finset.prod_nonneg fun p hp =>
      le_trans zero_le_one (abundancy_ge_one p (N.exp p) (by have := (N.hS_prime p (hA hp)).2; omega))
  nlinarith only [hge1, hnn]

private lemma list_prod_nonneg_rat {α : Type*} (L : List α) (g : α → ℚ)
    (hg : ∀ x ∈ L, 0 ≤ g x) : 0 ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hg x (List.mem_cons_self ..)) (ih fun y hy => hg y (List.mem_cons_of_mem _ hy))

lemma list_prod_rat_le {α : Type*} (L : List α) (g h : α → ℚ)
    (hg : ∀ x ∈ L, 0 ≤ g x) (hle : ∀ x ∈ L, g x ≤ h x) :
    (L.map g).prod ≤ (L.map h).prod := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
      (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    have hnn_g : 0 ≤ (tl.map g).prod :=
      list_prod_nonneg_rat tl g fun y hy => hg y (List.mem_cons_of_mem _ hy)
    have hx := hle x (List.mem_cons_self ..)
    have hgx := hg x (List.mem_cons_self ..)
    exact mul_le_mul hx h1 hnn_g (le_trans hgx hx)

lemma list_frac_prod_div {α : Type*} (L : List α) (f : α → ℕ × ℕ)
    (hpos : ∀ x ∈ L, (0 : ℚ) < ((f x).2 : ℚ)) :
    (0 : ℚ) < ((L.map fun x => (f x).2).prod : ℕ) ∧
    (((L.map fun x => (f x).1).prod : ℕ) : ℚ) / (((L.map fun x => (f x).2).prod : ℕ) : ℚ) =
      (L.map fun x => ((f x).1 : ℚ) / ((f x).2 : ℚ)).prod := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    have ⟨hd_pos, hdiv⟩ := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    have hx_pos := hpos x (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    refine ⟨mul_pos hx_pos hd_pos, ?_⟩
    rw [mul_div_mul_comm, hdiv]

lemma leafLB_sound (N : OPN24) {st : State24} (hv : ValidState N st)
    (h : checkLBLeaf st = true) : False := by
  unfold checkLBLeaf at h
  have hfp := foldl_frac_prod st.inN (fun pr => roleLBFrac st.hasQ pr.1 pr.2) 1 1
  simp only [one_mul] at hfp
  set res := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
    let (n, d) := roleLBFrac st.hasQ pr.1 pr.2
    (acc.1 * n, acc.2 * d)) (1, 1)
  have hlt : 2 * res.2 < res.1 := by simpa [res] using h
  rw [hfp.1, hfp.2] at hlt
  have hltQ : (2 : ℚ) * ((st.inN.map fun pr => (roleLBFrac st.hasQ pr.1 pr.2).2).prod : ℕ) <
      ((st.inN.map fun pr => (roleLBFrac st.hasQ pr.1 pr.2).1).prod : ℕ) := by exact_mod_cast hlt
  have ⟨hd_pos, hdiv⟩ := list_frac_prod_div st.inN (fun pr => roleLBFrac st.hasQ pr.1 pr.2)
    (fun pr hpr => (roleLB_le_abundancy N hv hpr).1)
  have hgt2 : (2 : ℚ) < (st.inN.map fun pr =>
      ((roleLBFrac st.hasQ pr.1 pr.2).1 : ℚ) / ((roleLBFrac st.hasQ pr.1 pr.2).2 : ℚ)).prod := by
    rw [← hdiv, lt_div_iff₀ hd_pos]; linarith only [hltQ]
  have hle_ab :
      (st.inN.map fun pr =>
        ((roleLBFrac st.hasQ pr.1 pr.2).1 : ℚ) / ((roleLBFrac st.hasQ pr.1 pr.2).2 : ℚ)).prod ≤
      (st.inN.map fun pr => abundancy pr.1 (N.exp pr.1)).prod := by
    refine list_prod_rat_le st.inN _ _ ?_ (fun pr hpr => (roleLB_le_abundancy N hv hpr).2)
    intro pr hpr; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (roleLB_le_abundancy N hv hpr).1)
  have hfin : (st.inN.map fun pr => abundancy pr.1 (N.exp pr.1)).prod =
      ∏ p ∈ (st.inN.map Prod.fst).toFinset, abundancy p (N.exp p) := by
    rw [List.prod_toFinset _ hv.hNodup, List.map_map]; rfl
  have hsub : (st.inN.map Prod.fst).toFinset ⊆ N.S := by
    intro p hp; rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨pr, hpr, rfl⟩; exact (hv.hIn pr hpr).1
  have hle2 := prod_sub_le_two N hsub
  linarith only [hgt2, hle_ab, hfin, hle2]

lemma isKnownHead_mem_heads {T : Table24} (hT : Table24Sound T) (N : OPN24) {st : State24}
    (hv : ValidState N st) {pr : ℕ × Role24} (hpr : pr ∈ st.inN)
    (hh : isKnownHead T st pr.1 = true) : pr.1 ∈ N.heads := by
  classical
  unfold isKnownHead at hh
  have hpS : pr.1 ∈ N.S := (hv.hIn pr hpr).1
  cases h1 : st.pureTo.contains pr.1 with
  | true => rw [h1] at hh; simp at hh
  | false =>
    rw [h1] at hh
    cases h2 : T.predFree.contains pr.1 with
    | true =>
      have hpf : pr.1 ∈ T.predFree := by simpa using h2
      unfold heads; rw [Finset.mem_sdiff]; refine ⟨hpS, ?_⟩
      intro himg; rcases Finset.mem_image.mp himg with ⟨u, hu, heq⟩
      have huP := (Finset.mem_filter.mp hu).2
      have hu3 : 3 ≤ u := (N.hS_prime u huP.1).2
      have ⟨hne2, hne4⟩ := hT.hPredFree pr.1 hpf u (N.hS_prime u huP.1).1 hu3
      unfold pureNext at heq
      rcases N.hExp_reg u huP.1 huP.2.1 with e2 | e4
      · rw [e2] at heq; exact hne2 heq
      · rw [e4] at heq; exact hne4 heq
    | false =>
      rw [h2] at hh
      cases h3 : (pr.1 == 31) with
      | false => rw [h3] at hh; simp at hh
      | true =>
        rw [h3] at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh
        have h31 : pr.1 = 31 := beq_iff_eq.mp h3
        unfold heads; rw [Finset.mem_sdiff]; refine ⟨hpS, ?_⟩
        intro himg; rcases Finset.mem_image.mp himg with ⟨u, hu, heq⟩
        have huP := (Finset.mem_filter.mp hu).2
        have hu3 : 3 ≤ u := (N.hS_prime u huP.1).2
        rw [h31] at heq; unfold pureNext at heq
        have ⟨h5, hne4⟩ := hT.hPred31 u hu3
        have ⟨hu5, hexp5⟩ : u = 5 ∧ N.exp 5 = 2 := by
          rcases N.hExp_reg u huP.1 huP.2.1 with e2 | e4
          · rw [e2] at heq; have := h5 heq; subst this; exact ⟨rfl, e2⟩
          · rw [e4] at heq; exact absurd heq hne4
        subst hu5
        simp only [Bool.or_eq_true] at hh
        rcases hh with hout | hrole
        · have h5out : 5 ∈ st.outN := by simpa using hout
          exact hv.hOut 5 h5out huP.1
        · cases hl : lookupRole st.inN 5 with
          | none => rw [hl] at hrole; cases hrole
          | some r5 =>
            rw [hl] at hrole
            have hrm := (hv.hIn (5, r5) (lookupRole_some_mem hl)).2
            dsimp only at hrm
            cases r5 <;> simp at hrole
            · rw [hrm.2] at hexp5; omega
            · exact huP.2.1 hrm.1
            · exact huP.2.1 hrm.1
            · exact huP.2.1 hrm

lemma countHeads_le_card_inter {T : Table24} (hT : Table24Sound T) (N : OPN24) {st : State24}
    (hv : ValidState N st) :
    countHeads T st ≤ (N.heads ∩ (st.inN.map Prod.fst).toFinset).card := by
  classical
  unfold countHeads
  let F := st.inN.filter fun pr => isKnownHead T st pr.1
  have hnodupF : (F.map Prod.fst).Nodup :=
    List.Nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) hv.hNodup
  have hlen : F.length = (F.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodupF, List.length_map]
  rw [hlen]
  refine Finset.card_le_card fun p hp => ?_
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨pr, hprF, rfl⟩
  have ⟨hpr, hh⟩ := List.mem_filter.mp hprF
  exact Finset.mem_inter.mpr ⟨isKnownHead_mem_heads hT N hv hpr hh,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, rfl⟩)⟩

lemma leafComp_sound {T : Table24} (hT : Table24Sound T) (N : OPN24) {st : State24}
    (hv : ValidState N st) (h : checkCompLeaf T st = true) : False := by
  classical
  unfold checkCompLeaf at h
  have hgt : 4 < max (countHeads T st) (st.splits + if st.hasQ then 1 else 0) := by simpa using h
  have hheads_le : countHeads T st ≤ 4 := by
    have h1 := countHeads_le_card_inter hT N hv
    have h2 : (N.heads ∩ (st.inN.map Prod.fst).toFinset).card ≤ N.heads.card :=
      Finset.card_le_card Finset.inter_subset_left
    have h3 := heads_card_eq_splits_add_one N
    have h4 := hv.hSplitsLe3
    omega
  have hsp_le : st.splits ≤ N.splitRowCount := by
    rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
    rw [← hLcard]; unfold splitRowCount
    exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨(hL p hp).1.1, (hL p hp).1⟩
  have hends_le : st.splits + (if st.hasQ then 1 else 0) ≤ 4 := by
    have h4 := hv.hSplitsLe3; split_ifs <;> omega
  omega

end OddPerfect.Paper.BSplit24Sound

end
