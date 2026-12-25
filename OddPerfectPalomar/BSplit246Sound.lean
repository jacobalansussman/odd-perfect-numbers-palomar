module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Sound
public import OddPerfectPalomar.BSplit246Core
public import OddPerfectPalomar.BSplit246Verifier

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Sound
open OddPerfect.Paper.BSplit246
open OddPerfect.Paper.BSplit246.OPN246
open OddPerfect.Paper.BSplit246Verifier

namespace OddPerfect.Paper.BSplit246Sound

def _root_.OddPerfect.Paper.BSplit246Verifier.Role246.isAssigned : Role246 → Bool
  | .none => false
  | _ => true

def roleMatches246 (N : OPN246) (p : ℕ) : Role246 → Prop
  | .none => True
  | .r2 => p ≠ N.Q ∧ N.exp p = 2
  | .r4 => p ≠ N.Q ∧ N.exp p = 4
  | .r6 => p ≠ N.Q ∧ N.exp p = 6
  | .rQ1 => p = N.Q ∧ N.exp p = 1
  | .rQ5 => p = N.Q ∧ 5 ≤ N.exp p
  | .rQ => p = N.Q

noncomputable def assignedRegFinset246 (st : State246) : Finset ℕ := by
  classical exact ((st.inN.filter fun pr => pr.2.isReg).map Prod.fst).toFinset

/-- Soundness invariant linking search state `st` to a hypothetical `N : OPN246` with `≤ 2` splits.
Includes the two zero-merger guards (`hNoMergerInA`, `hNoSideLeafInA`) discharged directly by
`Table246Sound.hRow`! -/
structure ValidState246 (N : OPN246) (st : State246) : Prop where
  hSplitsLe2 : N.splitRowCount ≤ 2
  hNodup : (st.inN.map Prod.fst).Nodup
  hIn : ∀ pr ∈ st.inN, pr.1 ∈ N.S ∧ roleMatches246 N pr.1 pr.2
  hOut : ∀ p ∈ st.outN, p ∉ N.S
  hPureCl : ∀ pr ∈ st.inN, pr.2.isReg = true → N.isPure pr.1 →
    N.pureNext pr.1 ∈ st.inN.map Prod.fst
  hPureTo : ∀ q ∈ st.pureTo, q ∉ N.heads
  hHasQ : st.hasQ = true → ∃ pr ∈ st.inN, pr.1 = N.Q ∧ pr.2.isQ = true
  hSplitSet : ∃ L : Finset ℕ, L.card = st.splits ∧
    ∀ p ∈ L, N.isSplit p ∧ ∃ r, (p, r) ∈ st.inN ∧ r.isReg = true
  hCol : ∀ q ∈ N.S, lookupCol246 st.col q ≤
    (∑ p ∈ assignedRegFinset246 st, (sigmaPow p (N.exp p)).factorization q) +
    (if st.hasQ then (N.Q + 1).factorization q else 0)
  hNoMergerInA : ∀ pr ∈ st.inN, pr.2 = .r4 → N.isPure pr.1 →
    sigmaPow pr.1 4 < sigmaPow 19 6
  hNoSideLeafInA : ∀ pr ∈ st.inN, pr.2.isAssigned = true → ¬ N.isSideLeaf pr.1

lemma geom2_246_eq (p : ℕ) : BSplit246Verifier.geom2 p = sigmaPow p 2 := by
  unfold BSplit246Verifier.geom2; rw [sigmaPow_two]; ring

lemma geom4_246_eq (p : ℕ) : BSplit246Verifier.geom4 p = sigmaPow p 4 := by
  unfold BSplit246Verifier.geom4; rw [sigmaPow_four]

lemma geom5_246_eq (p : ℕ) : BSplit246Verifier.geom5 p = sigmaPow p 5 := by
  unfold BSplit246Verifier.geom5 sigmaPow; simp [Finset.sum_range_succ]; ring

lemma geom6_246_eq (p : ℕ) : BSplit246Verifier.geom6 p = sigmaPow p 6 := by
  unfold BSplit246Verifier.geom6; rw [sigmaPow_six]

lemma lookupRole246_some_mem {inN : List (ℕ × Role246)} {p : ℕ} {r : Role246}
    (h : lookupRole246 inN p = some r) : (p, r) ∈ inN := by
  unfold lookupRole246 at h
  cases hf : inN.find? (fun pr => pr.1 == p) with
  | none => rw [hf] at h; cases h
  | some pr =>
    rw [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp : pr.1 = p := by simpa using List.find?_some hf
    have hr : pr.2 = r := Option.some.inj (by simpa using h)
    rcases pr with ⟨p', r'⟩; dsimp only at hp hr; subst hp; subst hr; exact hmem

lemma mem_of_lookupRole246_nodup {inN : List (ℕ × Role246)} (hn : (inN.map Prod.fst).Nodup)
    {p : ℕ} {r₁ r₂ : Role246} (h1 : (p, r₁) ∈ inN) (h2 : (p, r₂) ∈ inN) : r₁ = r₂ := by
  induction inN with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with h2h | h2t
    · cases h2h; rfl
    · exfalso; exact hn.1 (List.mem_map.mpr ⟨(p, r₂), h2t, rfl⟩)
    · exfalso; rw [← h2h] at hn; exact hn.1 (List.mem_map.mpr ⟨(p, r₁), h1t, rfl⟩)
    · exact ih hn.2 h1t h2t

lemma assignedRegFinset246_sub_erase (N : OPN246) {st : State246} (hv : ValidState246 N st) :
    assignedRegFinset246 st ⊆ N.S.erase N.Q := by
  classical
  intro p hp
  simp only [assignedRegFinset246, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨⟨p', r⟩, ⟨hmem, hreg⟩, rfl⟩
  have ⟨hpS, hrm⟩ := hv.hIn (p', r) hmem
  refine Finset.mem_erase.mpr ⟨?_, hpS⟩
  cases r <;> simp [Role246.isReg] at hreg
  · exact hrm.1
  · exact hrm.1
  · exact hrm.1

lemma lookupCol246_le_exp (N : OPN246) {st : State246} (hv : ValidState246 N st)
    {q : ℕ} (hq : q ∈ N.S) : lookupCol246 st.col q ≤ N.exp q := by
  have h1 := hv.hCol q hq
  have hsub := assignedRegFinset246_sub_erase N hv
  have hsum : ∑ p ∈ assignedRegFinset246 st, (sigmaPow p (N.exp p)).factorization q ≤
      ∑ p ∈ N.S.erase N.Q, (sigmaPow p (N.exp p)).factorization q :=
    Finset.sum_le_sum_of_subset hsub
  have hqterm : (if st.hasQ then (N.Q + 1).factorization q else 0) ≤ (N.Q + 1).factorization q := by
    split_ifs <;> omega
  have hbud := N.hCol_budget q hq
  omega

lemma leafCol246_sound (N : OPN246) {st : State246} (hv : ValidState246 N st) (p : ℕ)
    (h : checkColLeaf246 st p = true) : False := by
  unfold checkColLeaf246 at h
  cases hl : lookupRole246 st.inN p with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl] at h
    have hmem := lookupRole246_some_mem hl
    have ⟨hpS, hrm⟩ := hv.hIn (p, r) hmem
    dsimp only at hpS hrm
    have hle := lookupCol246_le_exp N hv hpS
    cases r with
    | r2 => simp at h; rw [hrm.2] at hle; omega
    | r4 => simp at h; rw [hrm.2] at hle; omega
    | r6 => simp at h; rw [hrm.2] at hle; omega
    | rQ1 => simp at h; rw [hrm.2] at hle; omega
    | none => simp at h
    | rQ5 => simp at h
    | rQ => simp at h

lemma roleLB246_le_abundancy (N : OPN246) {st : State246} (hv : ValidState246 N st)
    {p : ℕ} {r : Role246} (hm : (p, r) ∈ st.inN) :
    let (n, d) := roleLBFrac246 st.hasQ p r
    (0 : ℚ) < d ∧ (n : ℚ) / (d : ℚ) ≤ abundancy p (N.exp p) := by
  have ⟨hpS, hrm⟩ := hv.hIn (p, r) hm
  dsimp only at hpS hrm
  have hp3 : 3 ≤ p := (N.hS_prime p hpS).2
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  cases r with
  | rQ1 =>
    simp only [roleLBFrac246]; refine ⟨by linarith only [hpQ], ?_⟩
    rw [hrm.2]; unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; rw [add_comm]
  | rQ =>
    simp only [roleLBFrac246]; refine ⟨by linarith only [hpQ], ?_⟩
    have h1 : 1 ≤ N.exp p := by rw [hrm]; have := N.hExp_Q; omega
    have hle := abundancy_mono p 1 (N.exp p) (by omega) h1
    have heq : abundancy p 1 = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
      unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; ring
    linarith only [hle, heq]
  | rQ5 =>
    simp only [roleLBFrac246]; refine ⟨by positivity, ?_⟩
    have hle := abundancy_mono p 5 (N.exp p) (by omega) hrm.2
    have heq : abundancy p 5 = ((BSplit246Verifier.geom5 p : ℕ) : ℚ) / ((p ^ 5 : ℕ) : ℚ) := by
      unfold abundancy; rw [geom5_246_eq]; push_cast; rfl
    linarith only [hle, heq]
  | r2 =>
    simp only [roleLBFrac246]; refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom2_246_eq]; push_cast; rfl
  | r4 =>
    simp only [roleLBFrac246]; refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom4_246_eq]; push_cast; rfl
  | r6 =>
    simp only [roleLBFrac246]; refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom6_246_eq]; push_cast; rfl
  | none =>
    simp only [roleLBFrac246]
    split_ifs with hcond
    · refine ⟨by linarith only [hpQ], ?_⟩
      have h1 : 1 ≤ N.exp p := by
        by_cases hQ : p = N.Q
        · rw [hQ]; have := N.hExp_Q; omega
        · rcases N.hExp_reg p hpS hQ with h | h | h <;> omega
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
          dsimp only at hqeq hqisQ; subst hqeq
          have hreq := mem_of_lookupRole246_nodup hv.hNodup hm hqm
          rw [← hreq] at hqisQ; simp [Role246.isQ] at hqisQ
        · simp [hhq, hmod] at hcond
      have h2 : 2 ≤ N.exp p := by rcases N.hExp_reg p hpS hneQ with h | h | h <;> omega
      have hle := abundancy_mono p 2 (N.exp p) (by omega) h2
      have heq : abundancy p 2 = ((BSplit246Verifier.geom2 p : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ) := by
        unfold abundancy; rw [geom2_246_eq]; push_cast; rfl
      linarith only [hle, heq]

lemma foldl_frac_prod246 {α : Type*} (L : List α) (f : α → ℕ × ℕ) (n0 d0 : ℕ) :
    let res := L.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := f pr; (acc.1 * n, acc.2 * d)) (n0, d0)
    res.1 = n0 * (L.map fun pr => (f pr).1).prod ∧
    res.2 = d0 * (L.map fun pr => (f pr).2).prod := by
  induction L generalizing n0 d0 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ⟨h1, h2⟩ := ih (n0 * (f hd).1) (d0 * (f hd).2)
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

lemma prod_sub_le_two_246 (N : OPN246) {A : Finset ℕ} (hA : A ⊆ N.S) :
    ∏ p ∈ A, abundancy p (N.exp p) ≤ 2 := by
  rw [← N.hAbund, ← Finset.prod_sdiff hA]
  have hge1 : 1 ≤ ∏ p ∈ N.S \ A, abundancy p (N.exp p) :=
    finset_one_le_prod_rat (N.S \ A) (fun p => abundancy p (N.exp p)) fun p hp =>
      abundancy_ge_one p (N.exp p) (by have := (N.hS_prime p (Finset.mem_sdiff.mp hp).1).2; omega)
  have hnn : 0 ≤ ∏ p ∈ A, abundancy p (N.exp p) :=
    Finset.prod_nonneg fun p hp =>
      le_trans zero_le_one (abundancy_ge_one p (N.exp p) (by have := (N.hS_prime p (hA hp)).2; omega))
  nlinarith only [hge1, hnn]

lemma leafLB246_sound (N : OPN246) {st : State246} (hv : ValidState246 N st)
    (h : checkLBLeaf246 st = true) : False := by
  unfold checkLBLeaf246 at h
  have hfp := foldl_frac_prod246 st.inN (fun pr => roleLBFrac246 st.hasQ pr.1 pr.2) 1 1
  simp only [one_mul] at hfp
  set res := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
    let (n, d) := roleLBFrac246 st.hasQ pr.1 pr.2
    (acc.1 * n, acc.2 * d)) (1, 1)
  have hlt : 2 * res.2 < res.1 := by simpa [res] using h
  rw [hfp.1, hfp.2] at hlt
  have hltQ : (2 : ℚ) * ((st.inN.map fun pr => (roleLBFrac246 st.hasQ pr.1 pr.2).2).prod : ℕ) <
      ((st.inN.map fun pr => (roleLBFrac246 st.hasQ pr.1 pr.2).1).prod : ℕ) := by exact_mod_cast hlt
  have ⟨hd_pos, hdiv⟩ := list_frac_prod_div st.inN (fun pr => roleLBFrac246 st.hasQ pr.1 pr.2)
    (fun pr hpr => (roleLB246_le_abundancy N hv hpr).1)
  have hgt2 : (2 : ℚ) < (st.inN.map fun pr =>
      ((roleLBFrac246 st.hasQ pr.1 pr.2).1 : ℚ) / ((roleLBFrac246 st.hasQ pr.1 pr.2).2 : ℚ)).prod := by
    rw [← hdiv, lt_div_iff₀ hd_pos]; linarith only [hltQ]
  have hle_ab :
      (st.inN.map fun pr =>
        ((roleLBFrac246 st.hasQ pr.1 pr.2).1 : ℚ) / ((roleLBFrac246 st.hasQ pr.1 pr.2).2 : ℚ)).prod ≤
      (st.inN.map fun pr => abundancy pr.1 (N.exp pr.1)).prod := by
    refine list_prod_rat_le st.inN _ _ ?_ (fun pr hpr => (roleLB246_le_abundancy N hv hpr).2)
    intro pr hpr; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (roleLB246_le_abundancy N hv hpr).1)
  have hfin : (st.inN.map fun pr => abundancy pr.1 (N.exp pr.1)).prod =
      ∏ p ∈ (st.inN.map Prod.fst).toFinset, abundancy p (N.exp p) := by
    rw [List.prod_toFinset _ hv.hNodup, List.map_map]; rfl
  have hsub : (st.inN.map Prod.fst).toFinset ⊆ N.S := by
    intro p hp; rw [List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨pr, hpr, rfl⟩; exact (hv.hIn pr hpr).1
  have hle2 := prod_sub_le_two_246 N hsub
  linarith only [hgt2, hle_ab, hfin, hle2]

lemma isKnownSpineHead_mem_spineHeads {T : Table246} (hT : Table246Sound T) (N : OPN246)
    {st : State246} (hv : ValidState246 N st) {pr : ℕ × Role246} (hpr : pr ∈ st.inN)
    (hh : isKnownSpineHead st pr.1 pr.2 = true) : pr.1 ∈ N.spineHeads := by
  classical
  unfold isKnownSpineHead at hh
  have hpS : pr.1 ∈ N.S := (hv.hIn pr hpr).1
  cases h1 : st.pureTo.contains pr.1 with
  | true => rw [h1] at hh; simp at hh
  | false =>
    rw [h1] at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh
    cases h2 : (decide (19 ≤ pr.1) && (pr.1 % 5 == 4) && (pr.2 == .none)) with
    | true => rw [h2] at hh; simp at hh
    | false =>
      rw [h2] at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh
      by_cases h3 : 200 < pr.1
      · simp only [h3, ↓reduceIte] at hh; cases hh
      · simp only [h3, ↓reduceIte] at hh
        have hle200 : pr.1 ≤ 200 := by omega
        -- First show `pr.1 ∉ N.sideLeaves`:
        have hnotSL : pr.1 ∉ N.sideLeaves := by
          intro hsl
          have hxs := (Finset.mem_filter.mp hsl).2
          by_cases hass : pr.2.isAssigned = true
          · exact hv.hNoSideLeafInA pr hpr hass hxs
          · have hrn : pr.2 = .none := by cases h : pr.2 <;> simp [Role246.isAssigned, h] at hass ⊢
            rcases hxs with ⟨hxP, hx6, y, hyP, hy4, heq⟩
            have hlocks := merger_46_locks (N.hS_prime pr.1 hxP.1).1 (N.hS_prime y hyP.1).1
              (N.hS_prime pr.1 hxP.1).2 (N.hS_prime y hyP.1).2
              (by simpa [hx6] using hxP.2.2) (by simpa [OPN246.pureNext, hx6, hy4] using heq)
            have ht : (decide (19 ≤ pr.1) && (pr.1 % 5 == 4) && (pr.2 == .none)) = true := by
              simp [hlocks.1, hlocks.2.1, hrn]
            rw [ht] at h2; cases h2
        -- Now show `pr.1 ∈ N.heads`:
        suffices hhead : pr.1 ∈ N.heads by exact Finset.mem_sdiff.mpr ⟨hhead, hnotSL⟩
        unfold OPN246.heads; rw [Finset.mem_sdiff]; refine ⟨hpS, ?_⟩
        intro himg; rcases Finset.mem_image.mp himg with ⟨u, hu, heq⟩
        have huP := (Finset.mem_filter.mp hu).2
        have huPr := (N.hS_prime u huP.1).1
        have hu3 := (N.hS_prime u huP.1).2
        unfold OPN246.pureNext at heq
        cases h13 : (pr.1 == 13) with
        | true =>
          rw [h13] at hh; simp only [↓reduceIte, Bool.or_eq_true] at hh
          have hp13 : pr.1 = 13 := beq_iff_eq.mp h13
          rw [hp13] at heq
          have ⟨h3eq, hne4, hne6⟩ := hT.hPred13 u huPr hu3
          have ⟨hu3eq, hexp3⟩ : u = 3 ∧ N.exp 3 = 2 := by
            rcases N.hExp_reg u huP.1 huP.2.1 with e2 | e4 | e6
            · rw [e2] at heq; have := h3eq heq; subst this; exact ⟨rfl, e2⟩
            · rw [e4] at heq; exact absurd heq hne4
            · rw [e6] at heq; exact absurd heq hne6
          subst hu3eq
          rcases hh with hout | hrole
          · exact hv.hOut 3 (by simpa using hout) huP.1
          · cases hl : lookupRole246 st.inN 3 with
            | none => rw [hl] at hrole; cases hrole
            | some r3 =>
              rw [hl] at hrole
              have hrm := (hv.hIn (3, r3) (lookupRole246_some_mem hl)).2
              dsimp only at hrm
              cases r3 <;> simp at hrole
              · rw [hrm.2] at hexp3; omega
              · rw [hrm.2] at hexp3; omega
              · exact huP.2.1 hrm.1
              · exact huP.2.1 hrm.1
              · exact huP.2.1 hrm
        | false =>
          rw [h13] at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh
          have hne13 : pr.1 ≠ 13 := beq_eq_false_iff_ne.mp h13
          cases h31 : (pr.1 == 31) with
          | true =>
            rw [h31] at hh; simp only [↓reduceIte, Bool.or_eq_true] at hh
            have hp31 : pr.1 = 31 := beq_iff_eq.mp h31
            rw [hp31] at heq
            have ⟨h5eq, hne4, hne6⟩ := hT.hPred31 u huPr hu3
            have ⟨hu5eq, hexp5⟩ : u = 5 ∧ N.exp 5 = 2 := by
              rcases N.hExp_reg u huP.1 huP.2.1 with e2 | e4 | e6
              · rw [e2] at heq; have := h5eq heq; subst this; exact ⟨rfl, e2⟩
              · rw [e4] at heq; exact absurd heq hne4
              · rw [e6] at heq; exact absurd heq hne6
            subst hu5eq
            rcases hh with hout | hrole
            · exact hv.hOut 5 (by simpa using hout) huP.1
            · cases hl : lookupRole246 st.inN 5 with
              | none => rw [hl] at hrole; cases hrole
              | some r5 =>
                rw [hl] at hrole
                have hrm := (hv.hIn (5, r5) (lookupRole246_some_mem hl)).2
                dsimp only at hrm
                cases r5 <;> simp at hrole
                · rw [hrm.2] at hexp5; omega
                · rw [hrm.2] at hexp5; omega
                · exact huP.2.1 hrm.1
                · exact huP.2.1 hrm.1
                · exact huP.2.1 hrm
          | false =>
            have hne31 : pr.1 ≠ 31 := beq_eq_false_iff_ne.mp h31
            have ⟨hne2, hne4, hne6⟩ := hT.hPred200 pr.1 (N.hS_prime pr.1 hpS).1 hle200 hne13 hne31 u huPr hu3
            rcases N.hExp_reg u huP.1 huP.2.1 with e2 | e4 | e6
            · rw [e2] at heq; exact hne2 heq
            · rw [e4] at heq; exact hne4 heq
            · rw [e6] at heq; exact hne6 heq

lemma countSpineHeads_le_card_inter {T : Table246} (hT : Table246Sound T) (N : OPN246)
    {st : State246} (hv : ValidState246 N st) :
    countSpineHeads st ≤ (N.spineHeads ∩ (st.inN.map Prod.fst).toFinset).card := by
  classical
  unfold countSpineHeads
  let F := st.inN.filter fun pr => isKnownSpineHead st pr.1 pr.2
  have hnodupF : (F.map Prod.fst).Nodup :=
    List.Nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) hv.hNodup
  have hlen : F.length = (F.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodupF, List.length_map]
  rw [hlen]
  refine Finset.card_le_card fun p hp => ?_
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨pr, hprF, rfl⟩
  have ⟨hpr, hh⟩ := List.mem_filter.mp hprF
  exact Finset.mem_inter.mpr ⟨isKnownSpineHead_mem_spineHeads hT N hv hpr hh,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, rfl⟩)⟩

lemma leafComp246_sound {T : Table246} (hT : Table246Sound T) (N : OPN246) {st : State246}
    (hv : ValidState246 N st) (h : checkCompLeaf246 st = true) : False := by
  classical
  unfold checkCompLeaf246 at h
  have hgt : 3 < max (countSpineHeads st) (st.splits + if st.hasQ then 1 else 0) := by simpa using h
  have hheads_le : countSpineHeads st ≤ 3 := by
    have h1 := countSpineHeads_le_card_inter hT N hv
    have h2 : (N.spineHeads ∩ (st.inN.map Prod.fst).toFinset).card ≤ N.spineHeads.card :=
      Finset.card_le_card Finset.inter_subset_left
    have h3 := spineHeads_card_eq_splits_add_one N
    have h4 := hv.hSplitsLe2
    omega
  have hsp_le : st.splits ≤ N.splitRowCount := by
    rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
    rw [← hLcard]; unfold OPN246.splitRowCount
    exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨(hL p hp).1.1, (hL p hp).1⟩
  have hends_le : st.splits + (if st.hasQ then 1 else 0) ≤ 3 := by
    have h4 := hv.hSplitsLe2; split_ifs <;> omega
  omega

/-! ## Section 2: Side-Leaf Lower-Bound Soundness (`sideLeafLBFromVal`, `minAvailX`) -/

private lemma sideLeafLBStep_sound (v : ℕ) :
    ∀ fuel lo hi, 19 ≤ lo → (lo = 19 ∨ 2 * (lo - 1) ^ 6 ≤ v ^ 4) →
      let k := sideLeafLBStep v fuel lo hi
      19 ≤ k ∧ (k = 19 ∨ 2 * (k - 1) ^ 6 ≤ v ^ 4) := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h19 hinv; exact ⟨h19, hinv⟩
  | succ fuel ih =>
    intro lo hi h19 hinv
    dsimp only
    unfold sideLeafLBStep
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      by_cases hle : 2 * ((lo + hi + 1) / 2 - 1) ^ 6 ≤ v ^ 4
      · simp only [hle, ↓reduceIte]; exact ih ((lo + hi + 1) / 2) hi (by omega) (Or.inr hle)
      · simp only [hle, ↓reduceIte]; exact ih lo ((lo + hi + 1) / 2 - 1) h19 hinv
    · simp only [hlt, ↓reduceIte]; exact ⟨h19, hinv⟩

/-- Every value returned by `sideLeafLBFromVal v` satisfies `19 ≤ k` and either `k = 19` or
`2 * (k - 1)^6 ≤ v^4`, hence `k ≤ x` for EVERY side-leaf `x ≥ 19` with `v^4 < 2 * x^6`! -/
lemma sideLeafLBFromVal_le {v x : ℕ} (hx19 : 19 ≤ x) (hlt : v ^ 4 < 2 * x ^ 6) :
    19 ≤ sideLeafLBFromVal v ∧ sideLeafLBFromVal v ≤ x := by
  unfold sideLeafLBFromVal
  split_ifs with h0
  · exact ⟨le_rfl, hx19⟩
  · have ⟨h19, hinv⟩ := sideLeafLBStep_sound v 40 19 (max 20 v) le_rfl (Or.inl rfl)
    refine ⟨h19, ?_⟩
    rcases hinv with heq | hle
    · omega
    · by_contra hgt
      have hxle : x ≤ sideLeafLBStep v 40 19 (max 20 v) - 1 := by omega
      have hpow : x ^ 6 ≤ (sideLeafLBStep v 40 19 (max 20 v) - 1) ^ 6 := Nat.pow_le_pow_left hxle 6
      omega

/-- `minAvailX T st` is ALWAYS `≥ 19` and `≤ x` for every unseen side-leaf `x ∈ N.sideLeaves \ inSet`! -/
lemma minAvailX_ge19 {T : Table246} (hT : Table246Sound T) (st : State246) :
    19 ≤ minAvailX T st := by
  unfold minAvailX
  cases hf : T.xCands.find? (fun x => !(st.inN.any fun pr => pr.1 == x) && !st.outN.contains x) with
  | none => dsimp only; omega
  | some x => dsimp only; exact hT.hXCands_ge19 x (List.mem_of_find?_eq_some hf)

lemma minAvailX_le_unseen_sideLeaf {T : Table246} (hT : Table246Sound T) (N : OPN246)
    {st : State246} (hv : ValidState246 N st) {x : ℕ}
    (hxSL : x ∈ N.sideLeaves) (hx_unseen : x ∉ (st.inN.map Prod.fst).toFinset) :
    minAvailX T st ≤ x := by
  classical
  rcases (Finset.mem_filter.mp hxSL).2 with ⟨hxP, hx6, y, hyP, hy4, heq⟩
  have hlocks := merger_46_locks (N.hS_prime x hxP.1).1 (N.hS_prime y hyP.1).1
    (N.hS_prime x hxP.1).2 (N.hS_prime y hyP.1).2
    (by simpa [hx6] using hxP.2.2) (by simpa [OPN246.pureNext, hx6, hy4] using heq)
  have hx_not_in : (st.inN.any fun pr => pr.1 == x) = false := by
    cases hb : st.inN.any (fun pr => pr.1 == x) with
    | false => rfl
    | true =>
      exfalso; rcases List.any_eq_true.mp hb with ⟨pr, hpr, heqp⟩
      exact hx_unseen (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, beq_iff_eq.mp heqp⟩))
  have hx_not_out : st.outN.contains x = false := by
    cases hb : st.outN.contains x with
    | false => rfl
    | true => exfalso; exact hv.hOut x (by simpa using hb) hxP.1
  have hpred_x : (!(st.inN.any fun pr => pr.1 == x) && !st.outN.contains x) = true := by
    rw [hx_not_in, hx_not_out]; rfl
  unfold minAvailX
  cases hf : T.xCands.find? (fun z => !(st.inN.any fun pr => pr.1 == z) && !st.outN.contains z) with
  | none =>
    dsimp only
    by_contra hlt
    have hxle : x ≤ 109 := by omega
    have hxmem := hT.hXCands_complete x (N.hS_prime x hxP.1).1 hlocks.2.1 hlocks.1 hxle
    have hnone := List.find?_eq_none.mp hf x hxmem
    rw [hpred_x] at hnone; exact hnone rfl
  | some m =>
    dsimp only
    by_cases hxle : x ≤ 109
    · have hxmem := hT.hXCands_complete x (N.hS_prime x hxP.1).1 hlocks.2.1 hlocks.1 hxle
      have hfirst : ∀ L : List ℕ, L.Pairwise (· < ·) →
          ∀ p : ℕ → Bool, L.find? p = some m → x ∈ L → p x = true → m ≤ x := by
        intro L; induction L with
        | nil => intro _ _ hf; cases hf
        | cons hd tl ih =>
          intro hpw p hfind hxm hpx
          rw [List.pairwise_cons] at hpw
          rw [List.find?_cons] at hfind
          cases hphd : p hd with
          | true =>
            rw [hphd] at hfind; cases hfind
            rcases List.mem_cons.mp hxm with rfl | hxt
            · exact le_rfl
            · exact le_of_lt (hpw.1 x hxt)
          | false =>
            rw [hphd] at hfind
            rcases List.mem_cons.mp hxm with rfl | hxt
            · rw [hpx] at hphd; cases hphd
            · exact ih hpw.2 p hfind hxt hpx
      exact hfirst T.xCands hT.hXCands_sorted _ hf hxmem hpred_x
    · have hmle := hT.hXCands_le109 m (List.mem_of_find?_eq_some hf)
      omega

end OddPerfect.Paper.BSplit246Sound

end
