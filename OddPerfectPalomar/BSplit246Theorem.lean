module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Theorem
public import OddPerfectPalomar.BSplit246Core
public import OddPerfectPalomar.BSplit246Verifier
public import OddPerfectPalomar.BSplit246Sound
public import OddPerfectPalomar.BSplit246SoundUB
public import OddPerfectPalomar.BSplit246EndToEnd

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Theorem
open OddPerfect.Paper.BSplit246
open OddPerfect.Paper.BSplit246.OPN246
open OddPerfect.Paper.BSplit246Verifier
open OddPerfect.Paper.BSplit246Sound
open OddPerfect.Paper.BSplit246SoundUB
open OddPerfect.Paper.BSplit246EndToEnd

namespace OddPerfect.Paper.BSplit246Theorem

/-! ## Section 1: List Transition Lemmas (`setRole246`, `ensureInN246`, `addCol246`) -/

lemma setRole246_map_fst (inN : List (ℕ × Role246)) (p : ℕ) (r : Role246) :
    (setRole246 inN p r).map Prod.fst = inN.map Prod.fst := by
  unfold setRole246; rw [List.map_map]
  refine List.map_congr_left fun pr _ => ?_
  cases h : (pr.1 == p) with
  | true => simp [Function.comp_apply, beq_iff_eq.mp h]
  | false => simp [Function.comp_apply, beq_eq_false_iff_ne.mp h]

lemma mem_setRole246_iff {inN : List (ℕ × Role246)}
    {p : ℕ} {r : Role246} (hmem : ∃ r0, (p, r0) ∈ inN) {q : ℕ} {rq : Role246} :
    (q, rq) ∈ setRole246 inN p r ↔ (q = p ∧ rq = r) ∨ (q ≠ p ∧ (q, rq) ∈ inN) := by
  unfold setRole246; rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, ra⟩, ha, heq⟩
    by_cases h : (a == p) = true
    · simp only [h, ↓reduceIte] at heq; cases heq; exact Or.inl ⟨rfl, rfl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
      exact Or.inr ⟨fun hqp => h (beq_iff_eq.mpr hqp), ha⟩
  · rintro (⟨hqp, hrqr⟩ | ⟨hne, hq⟩)
    · subst q; subst rq; rcases hmem with ⟨r0, hr0⟩; exact ⟨(p, r0), hr0, by simp⟩
    · exact ⟨(q, rq), hq, by simp [hne]⟩

lemma ensureInN246_nodup (inN : List (ℕ × Role246)) (ps : List ℕ) (hn : (inN.map Prod.fst).Nodup) :
    ((ensureInN246 inN ps).map Prod.fst).Nodup := by
  unfold ensureInN246
  induction ps generalizing inN with
  | nil => exact hn
  | cons f fs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    split_ifs with hany
    · exact hn
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hany ?_, hn⟩
      rcases List.mem_map.mp hmem with ⟨pr, hpr, hpf⟩
      exact List.any_eq_true.mpr ⟨pr, hpr, beq_iff_eq.mpr hpf⟩

lemma ensureInN246_mem_iff (inN : List (ℕ × Role246)) (ps : List ℕ) (pr : ℕ × Role246) :
    pr ∈ ensureInN246 inN ps ↔ pr ∈ inN ∨ (pr.1 ∈ ps ∧ pr.2 = .none ∧ pr.1 ∉ inN.map Prod.fst) := by
  unfold ensureInN246
  induction ps generalizing inN with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons]
    by_cases hf : (inN.any fun x => x.1 == f) = true
    · simp only [hf, ↓reduceIte]; rw [ih inN]
      have hf_in : f ∈ inN.map Prod.fst := by
        rcases List.any_eq_true.mp hf with ⟨x, hx, hxf⟩
        exact List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp hxf⟩
      constructor
      · rintro (h | ⟨hfs, hr, hni⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem f hfs, hr, hni⟩
      · rintro (h | ⟨hfs, hr, hni⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hfs with rfl | hfs'
          · exact absurd hf_in hni
          · exact Or.inr ⟨hfs', hr, hni⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [ih ((f, .none) :: inN)]
      have hf_not : f ∉ inN.map Prod.fst := by
        intro hm; rcases List.mem_map.mp hm with ⟨x, hx, hxf⟩
        exact hf (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hxf⟩)
      simp only [List.mem_cons, List.map_cons, not_or]
      constructor
      · rintro ((rfl | h) | ⟨hfs, hr, hni⟩)
        · exact Or.inr ⟨Or.inl rfl, rfl, hf_not⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hfs, hr, fun hm => hni.2 hm⟩
      · rintro (h | ⟨h1 | hfs, hr, hni⟩)
        · exact Or.inl (Or.inr h)
        · rcases pr with ⟨a, r⟩; dsimp only at h1 hr; subst h1; subst hr
          exact Or.inl (Or.inl rfl)
        · by_cases hfa : pr.1 = f
          · rcases pr with ⟨a, r⟩; dsimp only at hfa hr; subst hfa; subst hr
            exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hfs, hr, ⟨hfa, hni⟩⟩

lemma ensureInN246_keys_sup (inN : List (ℕ × Role246)) (ps : List ℕ) :
    ∀ x, x ∈ inN.map Prod.fst ∨ x ∈ ps → x ∈ (ensureInN246 inN ps).map Prod.fst := by
  intro x hx
  rcases hx with hin | hps
  · rcases List.mem_map.mp hin with ⟨pr, hpr, rfl⟩
    exact List.mem_map.mpr ⟨pr, (ensureInN246_mem_iff inN ps pr).mpr (Or.inl hpr), rfl⟩
  · by_cases hin : x ∈ inN.map Prod.fst
    · rcases List.mem_map.mp hin with ⟨pr, hpr, rfl⟩
      exact List.mem_map.mpr ⟨pr, (ensureInN246_mem_iff inN ps pr).mpr (Or.inl hpr), rfl⟩
    · exact List.mem_map.mpr ⟨(x, .none), (ensureInN246_mem_iff inN ps (x, .none)).mpr (Or.inr ⟨hps, rfl, hin⟩), rfl⟩

lemma lookupCol246_addCol246_le (col pf : List (ℕ × ℕ)) (q : ℕ) :
    lookupCol246 (addCol246 col pf) q ≤
      lookupCol246 col q + ((pf.filter fun fm => fm.1 == q).map Prod.snd).sum :=
  lookupCol_addCol_le col pf q

/-! ## Section 2: `stepReg246_sound`, `stepEuler246_sound`, & `checkCert246_sound` -/

lemma stepReg246_sound {T : Table246} (hT : Table246Sound T)
    (N : OPN246) {st : State246} (hv : ValidState246 N st)
    {p a : ℕ} {r : Role246}
    (hp_none : lookupRole246 st.inN p = some .none)
    (ha_match : (a = 2 ∧ r = .r2) ∨ (a = 4 ∧ r = .r4) ∨ (a = 6 ∧ r = .r6))
    (hN_reg : p ≠ N.Q ∧ N.exp p = a) :
    match stepReg246 T st p a r with
    | .pruned => False
    | .missing => True
    | .ok st' => ValidState246 N st' := by
  classical
  have hp_mem : (p, .none) ∈ st.inN := lookupRole246_some_mem hp_none
  have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
  have hr_reg : r.isReg = true := by rcases ha_match with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hr_ass : r.isAssigned = true := by rcases ha_match with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  unfold stepReg246
  by_cases hcol : a < lookupCol246 st.col p
  · simp only [hcol, ↓reduceIte]
    have hle := lookupCol246_le_exp N hv hpS
    omega
  · simp only [hcol, ↓reduceIte]
    cases hrl : T.rowLookup p a with
    | none => trivial
    | some e =>
      have ⟨hnd_pf, hre⟩ := hT.hRow p a e hrl
      have hpf_in_S : ∀ fm ∈ e.pf, fm.1 ∈ N.S ∧ Nat.Prime fm.1 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a := by
        intro fm hfm
        cases hpure : e.isPure with
        | true =>
          simp only [hpure, ↓reduceIte] at hre
          rw [hre.2.1] at hfm; simp only [List.mem_singleton] at hfm; subst hfm
          exact ⟨N.hRow_div p hpS hN_reg.1 _ hre.1 (by rw [hN_reg.2]), hre.1, by simp⟩
        | false =>
          simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
          have ⟨hpr, h1, hdvd⟩ := hre.2 fm hfm
          have h1d : fm.1 ∣ sigmaPow p a := dvd_trans (dvd_pow_self fm.1 (by omega)) hdvd
          exact ⟨N.hRow_div p hpS hN_reg.1 fm.1 hpr (by rw [hN_reg.2]; exact h1d), hpr, hdvd⟩
      by_cases hsp : (!e.isPure && decide (2 < st.splits + 1)) = true
      · simp only [hsp, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
        rcases hsp with ⟨hnp, hgt2⟩
        simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hre
        rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
        have hp_not_L : p ∉ L := by
          intro hpL; rcases (hL p hpL).2 with ⟨r0, hr0m, hr0reg⟩
          have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hr0m
          rw [← this] at hr0reg; cases hr0reg
        have hsub : insert p L ⊆ N.S.filter (OPN246.isSplit N) := by
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqL
          · exact Finset.mem_filter.mpr ⟨hpS, hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩
          · exact Finset.mem_filter.mpr ⟨(hL q hqL).1.1, (hL q hqL).1⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hp_not_L, hLcard] at hcard
        have hle2 := hv.hSplitsLe2; unfold OPN246.splitRowCount at hle2; omega
      · have hsp_f : (!e.isPure && decide (2 < st.splits + 1)) = false := Bool.eq_false_iff.mpr hsp
        simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hout : (e.pf.any fun fm => st.outN.contains fm.1) = true
        · simp only [hout, ↓reduceIte]
          rcases List.any_eq_true.mp hout with ⟨fm, hfm, hfo⟩
          exact hv.hOut fm.1 (by simpa using hfo) (hpf_in_S fm hfm).1
        · have hout_f : (e.pf.any fun fm => st.outN.contains fm.1) = false := Bool.eq_false_iff.mpr hout
          simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
          have hnodup1 : ((setRole246 st.inN p r).map Prod.fst).Nodup := by
            rw [setRole246_map_fst]; exact hv.hNodup
          exact
            { hSplitsLe2 := hv.hSplitsLe2
              hNodup := ensureInN246_nodup _ _ hnodup1
              hIn := fun ⟨x, rx⟩ hxm => by
                rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨hpfm, hrn, _⟩
                · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                  · refine ⟨hpS, ?_⟩
                    rcases ha_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hN_reg
                  · exact hv.hIn (x, rx) hm
                · rcases List.mem_map.mp hpfm with ⟨fm, hfm, hfx⟩
                  subst hrn; rw [← hfx]; exact ⟨(hpf_in_S fm hfm).1, trivial⟩
              hOut := hv.hOut
              hPureCl := fun ⟨x, rx⟩ hpr hpr_reg hpr_pure => by
                rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨_, hrn, _⟩
                · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨hpeq, _⟩ | ⟨_, hm⟩
                  · subst hpeq
                    cases hpure : e.isPure with
                    | true =>
                      simp only [hpure, ↓reduceIte] at hre
                      apply ensureInN246_keys_sup; right
                      rw [hre.2.1]; simp [OPN246.pureNext, hN_reg.2]
                    | false =>
                      simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
                      exact absurd (by rw [← hN_reg.2]; exact hpr_pure.2.2) hre.1
                  · apply ensureInN246_keys_sup; left
                    rw [setRole246_map_fst]; exact hv.hPureCl (x, rx) hm hpr_reg hpr_pure
                · rw [hrn] at hpr_reg; cases hpr_reg
              hPureTo := fun q hq => by
                split_ifs at hq with hpure
                · rcases List.mem_append.mp hq with hnew | hold
                  · simp only [hpure, ↓reduceIte] at hre
                    rw [hre.2.1] at hnew; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
                    subst hnew
                    unfold OPN246.heads; rw [Finset.mem_sdiff]; intro hnot
                    apply hnot.2; apply Finset.mem_image.mpr
                    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩,
                      by simp [OPN246.pureNext, hN_reg.2]⟩
                  · exact hv.hPureTo q hold
                · exact hv.hPureTo q hq
              hHasQ := fun hhq => by
                rcases hv.hHasQ hhq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
                dsimp only at hqeq hqisQ
                have hne : q ≠ p := by rintro rfl; exact hN_reg.1 hqeq
                refine ⟨(q, rq), (ensureInN246_mem_iff _ _ (q, rq)).mpr (Or.inl ?_), hqeq, hqisQ⟩
                exact (mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hqm⟩)
              hSplitSet := by
                rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
                have hL_pres : ∀ q ∈ L, N.isSplit q ∧ ∃ r', (q, r') ∈ ensureInN246 (setRole246 st.inN p r) (e.pf.map Prod.fst) ∧ r'.isReg = true := by
                  intro q hqL; rcases hL q hqL with ⟨hspL, r0, hr0m, hr0reg⟩
                  have hne : q ≠ p := by
                    rintro rfl; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hr0m
                    rw [← this] at hr0reg; cases hr0reg
                  refine ⟨hspL, r0, (ensureInN246_mem_iff _ _ _).mpr (Or.inl ?_), hr0reg⟩
                  exact (mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hr0m⟩)
                split_ifs with hpure
                · exact ⟨L, hLcard, hL_pres⟩
                · have hne_p : ¬ e.isPure = true := hpure
                  simp only [Bool.eq_false_iff.mpr hne_p, Bool.false_eq_true, ↓reduceIte] at hre
                  have hpSplit : N.isSplit p := ⟨hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩
                  have hp_not_L : p ∉ L := by
                    intro hpL; rcases (hL p hpL).2 with ⟨r0, hr0m, hr0reg⟩
                    have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hr0m
                    rw [← this] at hr0reg; cases hr0reg
                  refine ⟨insert p L, by rw [Finset.card_insert_of_notMem hp_not_L, hLcard], fun q hq => ?_⟩
                  rcases Finset.mem_insert.mp hq with rfl | hqL
                  · exact ⟨hpSplit, r, (ensureInN246_mem_iff _ _ _).mpr (Or.inl
                      ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hr_reg⟩
                  · exact hL_pres q hqL
              hCol := fun q hqS => by
                have hcol_add := lookupCol246_addCol246_le st.col e.pf q
                have hcol_old := hv.hCol q hqS
                have hsig_pos : sigmaPow p a ≠ 0 := by
                  unfold sigmaPow; have h1 : 1 ≤ ∑ i ∈ Finset.range (a + 1), p ^ i := by
                    simpa using Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_range.mpr (Nat.zero_lt_succ a))
                  omega
                have hfac_le := sum_pf_le_factorization (q := q) hsig_pos e.pf (fun fm hfm => (hpf_in_S fm hfm).2) hnd_pf
                have hreg_eq : assignedRegFinset246 ⟨ensureInN246 (setRole246 st.inN p r) (e.pf.map Prod.fst),
                    st.outN, if e.isPure then e.pf.map Prod.fst ++ st.pureTo else st.pureTo,
                    addCol246 st.col e.pf, if e.isPure then st.splits else st.splits + 1, st.hasQ⟩ =
                    insert p (assignedRegFinset246 st) := by
                  ext x
                  simp only [assignedRegFinset246, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨⟨x', rx⟩, ⟨hxm, hxreg⟩, rfl⟩
                    rcases (ensureInN246_mem_iff _ _ (x', rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                    · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                      · exact Or.inl rfl
                      · exact Or.inr ⟨(x', rx), ⟨hm, hxreg⟩, rfl⟩
                    · rw [hrn] at hxreg; cases hxreg
                  · rintro (hxp | ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, rfl⟩)
                    · subst x
                      exact ⟨(p, r), ⟨(ensureInN246_mem_iff _ _ _).mpr (Or.inl
                        ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hr_reg⟩, rfl⟩
                    · have hne : x' ≠ p := by
                        rintro rfl; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hm
                        rw [← this] at hxreg; cases hxreg
                      exact ⟨(x', rx), ⟨(ensureInN246_mem_iff _ _ _).mpr (Or.inl
                        ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hm⟩))), hxreg⟩, rfl⟩
                have hp_not_reg : p ∉ assignedRegFinset246 st := by
                  simp only [assignedRegFinset246, List.mem_toFinset, List.mem_map, List.mem_filter]
                  rintro ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, hxp⟩; dsimp only at hxp; subst hxp
                  have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hm
                  rw [← this] at hxreg; cases hxreg
                change lookupCol246 (addCol246 st.col e.pf) q ≤
                  (∑ p' ∈ assignedRegFinset246 ⟨ensureInN246 (setRole246 st.inN p r) (e.pf.map Prod.fst),
                    st.outN, if e.isPure then e.pf.map Prod.fst ++ st.pureTo else st.pureTo,
                    addCol246 st.col e.pf, if e.isPure then st.splits else st.splits + 1, st.hasQ⟩,
                    (sigmaPow p' (N.exp p')).factorization q) +
                  (if st.hasQ then (N.Q + 1).factorization q else 0)
                rw [hreg_eq, Finset.sum_insert hp_not_reg, hN_reg.2]; omega
              hNoMergerInA := fun ⟨x, rx⟩ hxm hrx4 hxPure => by
                rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                  · dsimp only at hrx4
                    have ha4 : a = 4 := by
                      rcases ha_match with ⟨_, h⟩ | ⟨ha, _⟩ | ⟨_, h⟩
                      · rw [hrx4] at h; cases h
                      · exact ha
                      · rw [hrx4] at h; cases h
                    subst ha4
                    cases hpure : e.isPure with
                    | true =>
                      simp only [hpure, ↓reduceIte] at hre
                      exact hre.2.2.1 trivial
                    | false =>
                      simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
                      exact absurd (by rw [← hN_reg.2]; exact hxPure.2.2) hre.1
                  · exact hv.hNoMergerInA (x, rx) hm hrx4 hxPure
                · rw [hrn] at hrx4; cases hrx4
              hNoSideLeafInA := fun ⟨x, rx⟩ hxm hrxass hxsl => by
                rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                  · rcases hxsl with ⟨hxP, hx6, y, hyP, hy4, heq⟩
                    have ha6 : a = 6 := by rw [← hN_reg.2, hx6]
                    subst ha6
                    cases hpure : e.isPure with
                    | true =>
                      simp only [hpure, ↓reduceIte] at hre
                      exact hre.2.2.2 trivial y (N.hS_prime y hyP.1).1 (N.hS_prime y hyP.1).2
                        (by simpa [OPN246.pureNext, hx6, hy4] using heq)
                    | false =>
                      simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
                      exact absurd (by rw [← hN_reg.2]; exact hxP.2.2) hre.1
                  · exact hv.hNoSideLeafInA (x, rx) hm hrxass hxsl
                · rw [hrn] at hrxass; cases hrxass }

lemma stepEuler246_sound {T : Table246} (hT : Table246Sound T)
    (N : OPN246) {st : State246} (hv : ValidState246 N st)
    {p : ℕ} {r : Role246}
    (hp_none : lookupRole246 st.inN p = some .none)
    (hr_isQ : r.isQ = true)
    (hrm_N : roleMatches246 N p r) :
    match stepEuler246 T st p r with
    | .pruned => False
    | .missing => True
    | .ok st' => ValidState246 N st' := by
  classical
  have hp_mem : (p, .none) ∈ st.inN := lookupRole246_some_mem hp_none
  have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
  have hpQ : p = N.Q := by cases r <;> simp [Role246.isQ] at hr_isQ <;> first | exact hrm_N.1 | exact hrm_N
  have hhasQ_f : st.hasQ = false := by
    cases hq : st.hasQ with
    | false => rfl
    | true =>
      exfalso; rcases hv.hHasQ hq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
      dsimp only at hqeq hqisQ
      have : q = p := by rw [hqeq, hpQ]
      subst this; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hqm
      rw [← this] at hqisQ; cases hqisQ
  have hmod4 : p % 4 = 1 := by rw [hpQ]; exact N.hQ_mod4
  unfold stepEuler246
  have hc1 : (st.hasQ || p % 4 != 1) = false := by simp [hhasQ_f, hmod4]
  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  by_cases hq1 : (r == .rQ1 && decide (1 < lookupCol246 st.col p)) = true
  · simp only [hq1, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq1
    rcases hq1 with ⟨rfl, hgt1⟩
    have hle := lookupCol246_le_exp N hv hpS
    have hexp1 : N.exp p = 1 := hrm_N.2
    omega
  · have hq1_f : (r == .rQ1 && decide (1 < lookupCol246 st.col p)) = false := Bool.eq_false_iff.mpr hq1
    simp only [hq1_f, Bool.false_eq_true, ↓reduceIte]
    cases hql : T.qLookup p with
    | none => trivial
    | some pf =>
      have ⟨hnd_pf, hqf⟩ := hT.hQ p pf hql
      have hpf_in_S : ∀ fm ∈ pf, fm.1 ∈ N.S ∧ Nat.Prime fm.1 ∧ fm.1 ^ fm.2 ∣ p + 1 := by
        intro fm hfm
        have ⟨hpr, h3, h1, hdvd⟩ := hqf fm hfm
        have h1d : fm.1 ∣ N.Q + 1 := by rw [← hpQ]; exact dvd_trans (dvd_pow_self fm.1 (by omega)) hdvd
        exact ⟨N.hQ_div fm.1 hpr h3 h1d, hpr, hdvd⟩
      by_cases hout : (pf.any fun fm => st.outN.contains fm.1) = true
      · simp only [hout, ↓reduceIte]
        rcases List.any_eq_true.mp hout with ⟨fm, hfm, hfo⟩
        exact hv.hOut fm.1 (by simpa using hfo) (hpf_in_S fm hfm).1
      · have hout_f : (pf.any fun fm => st.outN.contains fm.1) = false := Bool.eq_false_iff.mpr hout
        simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
        have hnodup1 : ((setRole246 st.inN p r).map Prod.fst).Nodup := by
          rw [setRole246_map_fst]; exact hv.hNodup
        have hr_not_reg : r.isReg = false := by cases r <;> simp [Role246.isQ] at hr_isQ <;> rfl
        have hr_ne4 : r ≠ .r4 := by cases r <;> simp [Role246.isQ] at hr_isQ <;> decide
        exact
          { hSplitsLe2 := hv.hSplitsLe2
            hNodup := ensureInN246_nodup _ _ hnodup1
            hIn := fun ⟨x, rx⟩ hxm => by
              rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨hpfm, hrn, _⟩
              · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                · exact ⟨hpS, hrm_N⟩
                · exact hv.hIn (x, rx) hm
              · rcases List.mem_map.mp hpfm with ⟨fm, hfm, hfx⟩
                subst hrn; rw [← hfx]; exact ⟨(hpf_in_S fm hfm).1, trivial⟩
            hOut := hv.hOut
            hPureCl := fun ⟨x, rx⟩ hpr hpr_reg hpr_pure => by
              rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨_, hrn, _⟩
              · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨_, rfl⟩ | ⟨_, hm⟩
                · rw [hr_not_reg] at hpr_reg; cases hpr_reg
                · apply ensureInN246_keys_sup; left
                  rw [setRole246_map_fst]; exact hv.hPureCl (x, rx) hm hpr_reg hpr_pure
              · rw [hrn] at hpr_reg; cases hpr_reg
            hPureTo := hv.hPureTo
            hHasQ := fun _ => ⟨(p, r), (ensureInN246_mem_iff _ _ _).mpr (Or.inl
              ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hpQ, hr_isQ⟩
            hSplitSet := by
              rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
              refine ⟨L, hLcard, fun q hqL => ?_⟩
              rcases hL q hqL with ⟨hsp, r0, hr0m, hr0reg⟩
              have hne : q ≠ p := by
                rintro rfl; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hr0m
                rw [← this] at hr0reg; cases hr0reg
              exact ⟨hsp, r0, (ensureInN246_mem_iff _ _ _).mpr (Or.inl
                ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hr0m⟩))), hr0reg⟩
            hCol := fun q hqS => by
              have hcol_add := lookupCol246_addCol246_le st.col pf q
              have hcol_old := hv.hCol q hqS
              rw [hhasQ_f] at hcol_old; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcol_old
              have hfac_le := sum_pf_le_factorization (n := p + 1) (q := q) (by omega) pf
                (fun fm hfm => (hpf_in_S fm hfm).2) hnd_pf
              have hreg_eq : assignedRegFinset246 ⟨ensureInN246 (setRole246 st.inN p r) (pf.map Prod.fst),
                  st.outN, st.pureTo, addCol246 st.col pf, st.splits, true⟩ = assignedRegFinset246 st := by
                ext x
                simp only [assignedRegFinset246, List.mem_toFinset, List.mem_map, List.mem_filter]
                constructor
                · rintro ⟨⟨x', rx⟩, ⟨hxm, hxreg⟩, rfl⟩
                  rcases (ensureInN246_mem_iff _ _ (x', rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                  · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨_, rfl⟩ | ⟨_, hm⟩
                    · rw [hr_not_reg] at hxreg; cases hxreg
                    · exact ⟨(x', rx), ⟨hm, hxreg⟩, rfl⟩
                  · rw [hrn] at hxreg; cases hxreg
                · rintro ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, rfl⟩
                  have hne : x' ≠ p := by
                    rintro rfl; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hm
                    rw [← this] at hxreg; cases hxreg
                  exact ⟨(x', rx), ⟨(ensureInN246_mem_iff _ _ _).mpr (Or.inl
                    ((mem_setRole246_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hm⟩))), hxreg⟩, rfl⟩
              change lookupCol246 (addCol246 st.col pf) q ≤
                (∑ p' ∈ assignedRegFinset246 ⟨ensureInN246 (setRole246 st.inN p r) (pf.map Prod.fst),
                  st.outN, st.pureTo, addCol246 st.col pf, st.splits, true⟩,
                  (sigmaPow p' (N.exp p')).factorization q) +
                (if true = true then (N.Q + 1).factorization q else 0)
              rw [hreg_eq]; simp only [↓reduceIte, ← hpQ]; omega
            hNoMergerInA := fun ⟨x, rx⟩ hxm hrx4 hxPure => by
              rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨_, hrn, _⟩
              · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨_, rfl⟩ | ⟨_, hm⟩
                · exact absurd hrx4 hr_ne4
                · exact hv.hNoMergerInA (x, rx) hm hrx4 hxPure
              · rw [hrn] at hrx4; cases hrx4
            hNoSideLeafInA := fun ⟨x, rx⟩ hxm hrxass hxsl => by
              rcases (ensureInN246_mem_iff _ _ (x, rx)).mp hxm with h1 | ⟨_, hrn, _⟩
              · rcases (mem_setRole246_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                · exact hxsl.1.2.1 hpQ
                · exact hv.hNoSideLeafInA (x, rx) hm hrxass hxsl
              · rw [hrn] at hrxass; cases hrxass }

/-- **Main Reflective Soundness Theorem (`B-SPLIT-246`)**. -/
theorem checkCert246_refutes {T : Table246} (hT : Table246Sound T) (N : OPN246) :
    ∀ (cert : Cert246) (st : State246), ValidState246 N st → checkCert246 T st cert = true → False
  | .leafCol p, st, hv, h => leafCol246_sound N hv p h
  | .leafLB, st, hv, h => leafLB246_sound N hv h
  | .leafComp, st, hv, h => leafComp246_sound hT N hv h
  | .leafUB, st, hv, h => leafUB246_sound hT N hv h
  | .brInOut p tIn tOut, st, hv, h => by
      unfold checkCert246 at h
      by_cases hcond : (st.inN.any (fun pr => pr.1 == p) || st.outN.contains p) = true
      · rw [hcond] at h; simp at h
      · have hcf : (st.inN.any (fun pr => pr.1 == p) || st.outN.contains p) = false := Bool.eq_false_iff.mpr hcond
        rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hp_not_in : p ∉ st.inN.map Prod.fst := by
          intro hm; rcases List.mem_map.mp hm with ⟨pr, hpr, hpeq⟩
          have : (st.inN.any fun pr => pr.1 == p) = true := List.any_eq_true.mpr ⟨pr, hpr, beq_iff_eq.mpr hpeq⟩
          simp [this] at hcf
        by_cases hpS : p ∈ N.S
        · have hvIn : ValidState246 N { st with inN := (p, .none) :: st.inN } :=
            { hSplitsLe2 := hv.hSplitsLe2
              hNodup := by simp only [List.map_cons, List.nodup_cons]; exact ⟨hp_not_in, hv.hNodup⟩
              hIn := fun pr hpr => by
                rcases List.mem_cons.mp hpr with rfl | hpr'
                · exact ⟨hpS, trivial⟩
                · exact hv.hIn pr hpr'
              hOut := hv.hOut
              hPureCl := fun pr hpr hreg hpure => by
                rcases List.mem_cons.mp hpr with rfl | hpr'
                · cases hreg
                · exact List.mem_cons_of_mem _ (hv.hPureCl pr hpr' hreg hpure)
              hPureTo := hv.hPureTo
              hHasQ := fun hhq => by
                rcases hv.hHasQ hhq with ⟨pr, hpr, h1, h2⟩
                exact ⟨pr, List.mem_cons_of_mem _ hpr, h1, h2⟩
              hSplitSet := by
                rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
                exact ⟨L, hLcard, fun q hq => by
                  rcases hL q hq with ⟨hs, r, hr, hreg⟩
                  exact ⟨hs, r, List.mem_cons_of_mem _ hr, hreg⟩⟩
              hCol := fun q hq => by
                have heq : assignedRegFinset246 { st with inN := (p, .none) :: st.inN } = assignedRegFinset246 st := by
                  ext x; simp [assignedRegFinset246, Role246.isReg]
                change lookupCol246 st.col q ≤ _
                rw [heq]; exact hv.hCol q hq
              hNoMergerInA := fun pr hpr h4 hpure => by
                rcases List.mem_cons.mp hpr with rfl | hpr'
                · cases h4
                · exact hv.hNoMergerInA pr hpr' h4 hpure
              hNoSideLeafInA := fun pr hpr hass hsl => by
                rcases List.mem_cons.mp hpr with rfl | hpr'
                · cases hass
                · exact hv.hNoSideLeafInA pr hpr' hass hsl }
          exact checkCert246_refutes hT N tIn _ hvIn h.1
        · have hvOut : ValidState246 N { st with outN := p :: st.outN } :=
            { hSplitsLe2 := hv.hSplitsLe2
              hNodup := hv.hNodup
              hIn := hv.hIn
              hOut := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hpS
                · exact hv.hOut q hq'
              hPureCl := hv.hPureCl
              hPureTo := hv.hPureTo
              hHasQ := hv.hHasQ
              hSplitSet := hv.hSplitSet
              hCol := hv.hCol
              hNoMergerInA := hv.hNoMergerInA
              hNoSideLeafInA := hv.hNoSideLeafInA }
          exact checkCert246_refutes hT N tOut _ hvOut h.2
  | .brRole p o2 o4 o6 oQ1 oQ5 oQ, st, hv, h => by
      unfold checkCert246 at h
      by_cases hne : (lookupRole246 st.inN p != some .none) = true
      · rw [hne] at h; simp at h
      · have hl : (lookupRole246 st.inN p == some .none) = true := by
          cases hb : (lookupRole246 st.inN p == some .none) with
          | true => rfl
          | false => exfalso; exact hne (by simp [bne, hb])
        have hnef : (lookupRole246 st.inN p != some .none) = false := Bool.eq_false_iff.mpr hne
        have hp_none : lookupRole246 st.inN p = some .none := beq_iff_eq.mp hl
        have hp_mem : (p, .none) ∈ st.inN := lookupRole246_some_mem hp_none
        have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
        rw [hnef] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨hok2, hok4⟩, hok6⟩, hokQ⟩
        by_cases hpQ : p = N.Q
        · have hhasQ_f : st.hasQ = false := by
            cases hq : st.hasQ with
            | false => rfl
            | true =>
              exfalso; rcases hv.hHasQ hq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
              dsimp only at hqeq hqisQ
              have : q = p := by rw [hqeq, hpQ]
              subst this; have := mem_of_lookupRole246_nodup hv.hNodup hp_mem hqm
              rw [← this] at hqisQ; cases hqisQ
          have hmod4 : p % 4 = 1 := by rw [hpQ]; exact N.hQ_mod4
          have hcQ : (st.hasQ || p % 4 != 1) = false := by simp [hhasQ_f, hmod4]
          simp only [hcQ, Bool.false_eq_true, ↓reduceIte] at hokQ
          by_cases hp13 : p ≤ 13
          · simp only [hp13, ↓reduceIte, Bool.and_eq_true] at hokQ
            have hexpQ_cases : N.exp p = 1 ∨ 5 ≤ N.exp p := by rw [hpQ]; have := N.hExp_Q; omega
            rcases hexpQ_cases with h1 | h5
            · have hst := stepEuler246_sound hT N hv hp_none (r := .rQ1) rfl ⟨hpQ, h1⟩
              cases hs : stepEuler246 T st p .rQ1 with
              | pruned => rw [hs] at hst; exact hst
              | missing => rw [hs] at hokQ; cases hokQ.1
              | ok st1 =>
                rw [hs] at hst hokQ
                cases oQ1 with
                | none => cases hokQ.1
                | some t1 => exact checkCert246_refutes hT N t1 st1 hst hokQ.1
            · have hst := stepEuler246_sound hT N hv hp_none (r := .rQ5) rfl ⟨hpQ, h5⟩
              cases hs : stepEuler246 T st p .rQ5 with
              | pruned => rw [hs] at hst; exact hst
              | missing => rw [hs] at hokQ; cases hokQ.2
              | ok st5 =>
                rw [hs] at hst hokQ
                cases oQ5 with
                | none => cases hokQ.2
                | some t5 => exact checkCert246_refutes hT N t5 st5 hst hokQ.2
          · simp only [hp13, ↓reduceIte] at hokQ
            have hst := stepEuler246_sound hT N hv hp_none (r := .rQ) rfl hpQ
            cases hs : stepEuler246 T st p .rQ with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hokQ; cases hokQ
            | ok stq =>
              rw [hs] at hst hokQ
              cases oQ with
              | none => cases hokQ
              | some tq => exact checkCert246_refutes hT N tq stq hst hokQ
        · rcases N.hExp_reg p hpS hpQ with h2 | h4 | h6
          · have hst := stepReg246_sound hT N hv hp_none (Or.inl ⟨rfl, rfl⟩) ⟨hpQ, h2⟩
            cases hs : stepReg246 T st p 2 .r2 with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hok2; cases hok2
            | ok st2 =>
              rw [hs] at hst hok2
              cases o2 with
              | none => cases hok2
              | some t2 => exact checkCert246_refutes hT N t2 st2 hst hok2
          · have hst := stepReg246_sound hT N hv hp_none (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨hpQ, h4⟩
            cases hs : stepReg246 T st p 4 .r4 with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hok4; cases hok4
            | ok st4 =>
              rw [hs] at hst hok4
              cases o4 with
              | none => cases hok4
              | some t4 => exact checkCert246_refutes hT N t4 st4 hst hok4
          · have hst := stepReg246_sound hT N hv hp_none (Or.inr (Or.inr ⟨rfl, rfl⟩)) ⟨hpQ, h6⟩
            cases hs : stepReg246 T st p 6 .r6 with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hok6; cases hok6
            | ok st6 =>
              rw [hs] at hst hok6
              cases o6 with
              | none => cases hok6
              | some t6 => exact checkCert246_refutes hT N t6 st6 hst hok6

/-- **General Reflective Soundness Corollary (`B-SPLIT-246`)**:
`checkCert246 T initState246 cert = true` unconditionally implies `3 ≤ N.splitRowCount`
for EVERY `N : OPN246`! -/
theorem checkCert246_sound {T : Table246} (hT : Table246Sound T) (cert : Cert246)
    (hcert : checkCert246 T initState246 cert = true) (N : OPN246) : 3 ≤ N.splitRowCount := by
  by_contra hlt
  have hle2 : N.splitRowCount ≤ 2 := by omega
  have hinit : ValidState246 N initState246 :=
    { hSplitsLe2 := hle2, hNodup := by simp [initState246]
      hIn := by simp [initState246], hOut := by simp [initState246]
      hPureCl := by simp [initState246], hPureTo := by simp [initState246]
      hHasQ := by simp [initState246]
      hSplitSet := ⟨∅, by simp [initState246], by simp⟩
      hCol := fun q _ => by simp [initState246, lookupCol246]
      hNoMergerInA := by simp [initState246]
      hNoSideLeafInA := by simp [initState246] }
  exact checkCert246_refutes hT N cert initState246 hinit hcert

end OddPerfect.Paper.BSplit246Theorem

end
