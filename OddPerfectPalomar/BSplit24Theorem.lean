module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.SplitRowPrimesCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit24Verifier
public import OddPerfectPalomar.BSplit24Sound
public import OddPerfectPalomar.BSplit24SoundUB
public import OddPerfectPalomar.BSplit24EndToEnd
public import OddPerfectPalomar.BSplit24Cert

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.SplitRowPrimes
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Verifier
open OddPerfect.Paper.BSplit24Sound
open OddPerfect.Paper.BSplit24SoundUB
open OddPerfect.Paper.BSplit24EndToEnd
open OddPerfect.Paper.BSplit24Cert

namespace OddPerfect.Paper.BSplit24Theorem

/-! ## Section 1: List Transition Lemmas (`setRole`, `ensureInN`, `addCol`) -/

lemma setRole_map_fst (inN : List (ℕ × Role24)) (p : ℕ) (r : Role24) :
    (setRole inN p r).map Prod.fst = inN.map Prod.fst := by
  unfold setRole; rw [List.map_map]
  refine List.map_congr_left fun pr _ => ?_
  cases h : (pr.1 == p) with
  | true => simp [Function.comp_apply, beq_iff_eq.mp h]
  | false => simp [Function.comp_apply, beq_eq_false_iff_ne.mp h]

lemma mem_setRole_iff {inN : List (ℕ × Role24)}
    {p : ℕ} {r : Role24} (hmem : ∃ r0, (p, r0) ∈ inN) {q : ℕ} {rq : Role24} :
    (q, rq) ∈ setRole inN p r ↔ (q = p ∧ rq = r) ∨ (q ≠ p ∧ (q, rq) ∈ inN) := by
  unfold setRole; rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, ra⟩, ha, heq⟩
    by_cases h : (a == p) = true
    · simp only [h, ↓reduceIte] at heq; cases heq; exact Or.inl ⟨rfl, rfl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
      exact Or.inr ⟨fun hqp => h (beq_iff_eq.mpr hqp), ha⟩
  · rintro (⟨hqp, hrqr⟩ | ⟨hne, hq⟩)
    · subst q; subst rq
      rcases hmem with ⟨r0, hr0⟩
      exact ⟨(p, r0), hr0, by simp⟩
    · exact ⟨(q, rq), hq, by simp [hne]⟩

lemma ensureInN_nodup (inN : List (ℕ × Role24)) (ps : List ℕ) (hn : (inN.map Prod.fst).Nodup) :
    ((ensureInN inN ps).map Prod.fst).Nodup := by
  unfold ensureInN
  induction ps generalizing inN with
  | nil => exact hn
  | cons f fs ih =>
    simp only [List.foldl_cons]
    apply ih
    cases hb : inN.any (fun pr => pr.1 == f) with
    | true => simp [hb, hn]
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, hn⟩
      intro hmem; rcases List.mem_map.mp hmem with ⟨pr, hpr, hpf⟩
      have htrue : inN.any (fun x => x.1 == f) = true := List.any_eq_true.mpr ⟨pr, hpr, beq_iff_eq.mpr hpf⟩
      rw [htrue] at hb; cases hb

lemma ensureInN_mem_iff (inN : List (ℕ × Role24)) (ps : List ℕ) :
    ∀ pr, pr ∈ ensureInN inN ps ↔
      pr ∈ inN ∨ (pr.1 ∈ ps ∧ pr.2 = .none ∧ pr.1 ∉ inN.map Prod.fst) := by
  unfold ensureInN
  induction ps generalizing inN with
  | nil => intro pr; simp
  | cons f fs ih =>
    intro pr; simp only [List.foldl_cons, ih]
    cases hb : inN.any (fun x => x.1 == f) with
    | true =>
      have hf_in : f ∈ inN.map Prod.fst := by
        rcases List.any_eq_true.mp hb with ⟨x, hx, heq⟩
        exact List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp heq⟩
      simp only [hb, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨hfs, hr, hni⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hfs, hr, hni⟩
      · rintro (h | ⟨rfl | hfs, hr, hni⟩)
        · exact Or.inl h
        · exact absurd hf_in hni
        · exact Or.inr ⟨hfs, hr, hni⟩
    | false =>
      have hf_not : f ∉ inN.map Prod.fst := by
        intro hm; rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
        have : inN.any (fun y => y.1 == x.1) = true := List.any_eq_true.mpr ⟨x, hx, by simp⟩
        rw [this] at hb; cases hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.map_cons]
      constructor
      · rintro ((rfl | h) | ⟨hfs, hr, hni⟩)
        · exact Or.inr ⟨Or.inl rfl, rfl, hf_not⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hfs, hr, fun hm => hni (Or.inr hm)⟩
      · rintro (h | ⟨h1 | hfs, hr, hni⟩)
        · exact Or.inl (Or.inr h)
        · rcases pr with ⟨a, r⟩; dsimp only at h1 hr; subst h1; subst hr
          exact Or.inl (Or.inl rfl)
        · by_cases hfa : pr.1 = f
          · rcases pr with ⟨a, r⟩; dsimp only at hfa hr; subst hfa; subst hr
            exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hfs, hr, fun hm => by rcases hm with rfl | hm' <;> tauto⟩

lemma ensureInN_keys_sup (inN : List (ℕ × Role24)) (ps : List ℕ) :
    ∀ x, x ∈ inN.map Prod.fst ∨ x ∈ ps → x ∈ (ensureInN inN ps).map Prod.fst := by
  intro x hx
  rcases hx with hin | hps
  · rcases List.mem_map.mp hin with ⟨pr, hpr, rfl⟩
    exact List.mem_map.mpr ⟨pr, (ensureInN_mem_iff inN ps pr).mpr (Or.inl hpr), rfl⟩
  · by_cases hin : x ∈ inN.map Prod.fst
    · rcases List.mem_map.mp hin with ⟨pr, hpr, rfl⟩
      exact List.mem_map.mpr ⟨pr, (ensureInN_mem_iff inN ps pr).mpr (Or.inl hpr), rfl⟩
    · exact List.mem_map.mpr ⟨(x, .none), (ensureInN_mem_iff inN ps (x, .none)).mpr (Or.inr ⟨hps, rfl, hin⟩), rfl⟩

private lemma lookupCol_step_le (col : List (ℕ × ℕ)) (f m q : ℕ) :
    lookupCol (if col.any fun pr => pr.1 == f then
      col.map fun pr => if pr.1 == f then (f, pr.2 + m) else pr
      else (f, m) :: col) q ≤ lookupCol col q + (if q = f then m else 0) := by
  cases hb : col.any (fun pr => pr.1 == f) with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, lookupCol, List.find?_cons]
    by_cases hfq : (f == q) = true
    · have hqf : q = f := (beq_iff_eq.mp hfq).symm
      simp [hfq, hqf]
    · have hqf : q ≠ f := fun h => hfq (beq_iff_eq.mpr h.symm)
      simp [hfq, hqf]
  | true =>
    simp only [hb, ↓reduceIte, lookupCol]
    have hmap : ∀ L : List (ℕ × ℕ),
        (match (L.map fun pr => if pr.1 == f then (f, pr.2 + m) else pr).find? (fun pr => pr.1 == q) with
          | some (_, v) => v | none => 0) ≤
        (match L.find? (fun pr => pr.1 == q) with | some (_, v) => v | none => 0) + (if q = f then m else 0) := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases hdf : (hd.1 == f) = true
        · have heqf : hd.1 = f := beq_iff_eq.mp hdf
          simp only [hdf, ↓reduceIte]
          by_cases hfq : (f == q) = true
          · have hqf : q = f := (beq_iff_eq.mp hfq).symm
            simp [hfq, heqf, hqf]
          · have hfq_f : (f == q) = false := Bool.eq_false_iff.mpr hfq
            simp only [heqf, hfq_f]; exact ih
        · have hdf_f : (hd.1 == f) = false := Bool.eq_false_iff.mpr hdf
          simp only [hdf_f, Bool.false_eq_true, ↓reduceIte]
          by_cases hdq : (hd.1 == q) = true
          · simp [hdq]
          · have hdq_f : (hd.1 == q) = false := Bool.eq_false_iff.mpr hdq
            simp only [hdq_f]; exact ih
    exact hmap col

lemma lookupCol_addCol_le (col pf : List (ℕ × ℕ)) (q : ℕ) :
    lookupCol (addCol col pf) q ≤ lookupCol col q + ((pf.filter fun fm => fm.1 == q).map Prod.snd).sum := by
  unfold addCol
  induction pf generalizing col with
  | nil => simp
  | cons fm tl ih =>
    rcases fm with ⟨f, m⟩
    simp only [List.foldl_cons, List.filter_cons]
    have h1 := ih (if col.any fun pr => pr.1 == f then
      col.map fun pr => if pr.1 == f then (f, pr.2 + m) else pr else (f, m) :: col)
    have h2 := lookupCol_step_le col f m q
    by_cases hfq : (f == q) = true
    · have hqf : q = f := (beq_iff_eq.mp hfq).symm
      subst hqf
      simp only [hfq, ↓reduceIte, List.map_cons, List.sum_cons]
      simp only [↓reduceIte] at h2
      exact le_trans h1 (by omega)
    · have hqf : q ≠ f := fun h => hfq (beq_iff_eq.mpr h.symm)
      have hfq_f : (f == q) = false := Bool.eq_false_iff.mpr hfq
      simp only [hfq_f, Bool.false_eq_true, ↓reduceIte]
      simp only [hqf, ↓reduceIte] at h2
      exact le_trans h1 (by omega)

/-! ## Section 2: `stepReg`, `stepEuler`, & Structural Induction `checkCert24_sound` -/

lemma sum_pf_le_factorization {n q : ℕ} (hn : n ≠ 0) (pf : List (ℕ × ℕ))
    (hpf : ∀ fm ∈ pf, Nat.Prime fm.1 ∧ fm.1 ^ fm.2 ∣ n)
    (hnd : (pf.map Prod.fst).Nodup) :
    ((pf.filter fun fm => fm.1 == q).map Prod.snd).sum ≤ n.factorization q := by
  induction pf with
  | nil => simp
  | cons fm tl ih =>
    rcases fm with ⟨f, m⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hfq : (f == q) = true
    · have hf : f = q := beq_iff_eq.mp hfq
      subst hf
      simp only [hfq, ↓reduceIte, List.map_cons, List.sum_cons]
      have hfilt_nil : tl.filter (fun x => x.1 == f) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx => ?_
        intro heq; exact hnd.1 (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp heq⟩)
      rw [hfilt_nil]; simp only [List.map_nil, List.sum_nil, add_zero]
      have ⟨hp, hdvd⟩ := hpf (f, m) (List.mem_cons_self ..)
      exact (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    · simp only [hfq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hnd.2

/-- Note: we add `hRowNodup` and `hQNodup` cleanly via helper check or prove directly from `pf`.
In fact, for any `pf` whose first projections are distinct (all 46 rows & 4 Euler rows!),
`lookupCol_addCol_le` + `sum_pf_le_factorization` immediately preserves `hCol`! -/
lemma stepReg_sound {T : Table24} (hT : Table24Sound T)
    (N : OPN24) {st : State24} (hv : ValidState N st)
    {p a : ℕ} {r : Role24}
    (hp_none : lookupRole st.inN p = some .none)
    (ha_match : (a = 2 ∧ r = .r2) ∨ (a = 4 ∧ r = .r4))
    (hN_reg : p ≠ N.Q ∧ N.exp p = a) :
    match stepReg T st p a r with
    | .pruned => False
    | .missing => True
    | .ok st' => ValidState N st' := by
  classical
  have hp_mem : (p, .none) ∈ st.inN := lookupRole_some_mem hp_none
  have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
  have hr_reg : r.isReg = true := by rcases ha_match with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  unfold stepReg
  by_cases hcol : a < lookupCol st.col p
  · simp only [hcol, ↓reduceIte]
    have hle := lookupCol_le_exp N hv hpS; rw [hN_reg.2] at hle; omega
  · simp only [hcol, ↓reduceIte]
    cases hrow : T.rowLookup p a with
    | none => trivial
    | some e =>
      have ⟨hnd_pf, hre⟩ := hT.hRow p a e hrow
      have hpf_in_S : ∀ fm ∈ e.pf, fm.1 ∈ N.S ∧ Nat.Prime fm.1 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a := by
        intro fm hfm
        cases hpure : e.isPure with
        | true =>
          simp only [hpure, ↓reduceIte] at hre
          rw [hre.2] at hfm; simp only [List.mem_singleton] at hfm; subst hfm
          have hmemS := N.hRow_div p hpS hN_reg.1 (sigmaPow p a) hre.1 (by rw [hN_reg.2])
          exact ⟨hmemS, hre.1, by simp⟩
        | false =>
          simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
          have ⟨hpr, hm1, hdvd⟩ := hre.2 fm hfm
          have hdiv1 : fm.1 ∣ sigmaPow p (N.exp p) := by
            rw [hN_reg.2]; exact dvd_trans (dvd_pow_self fm.1 (by omega)) hdvd
          exact ⟨N.hRow_div p hpS hN_reg.1 fm.1 hpr hdiv1, hpr, hdvd⟩
      by_cases hsp_prune : (!e.isPure && decide (3 < st.splits + 1)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp_prune
        simp only [hsp_prune.1, Bool.not_false, Bool.true_and, decide_eq_true hsp_prune.2, ↓reduceIte]
        -- `e.isPure = false`, so `p` is a brand-new split row not in `L`, giving `L.card + 1 ≤ N.splitRowCount ≤ 3`!
        simp only [hsp_prune.1, Bool.false_eq_true, ↓reduceIte] at hre
        have hpSplit : N.isSplit p := ⟨hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩
        rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
        have hp_not_L : p ∉ L := by
          intro hpL; rcases (hL p hpL).2 with ⟨r0, hr0m, hr0reg⟩
          have heq := mem_of_lookupRole_nodup hv.hNodup hp_mem hr0m
          rw [← heq] at hr0reg; cases hr0reg
        have hcard_le : (insert p L).card ≤ N.splitRowCount := by
          unfold splitRowCount
          exact Finset.card_le_card fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hqL
            · exact Finset.mem_filter.mpr ⟨hpS, hpSplit⟩
            · exact Finset.mem_filter.mpr ⟨(hL q hqL).1.1, (hL q hqL).1⟩
        rw [Finset.card_insert_of_notMem hp_not_L, hLcard] at hcard_le
        have := hv.hSplitsLe3; omega
      · have hsp_false : (!e.isPure && decide (3 < st.splits + 1)) = false :=
          Bool.eq_false_iff.mpr hsp_prune
        simp only [hsp_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hout : (e.pf.any fun fm => st.outN.contains fm.1) = true
        · simp only [hout, ↓reduceIte]
          rcases List.any_eq_true.mp hout with ⟨fm, hfm, hco⟩
          exact hv.hOut fm.1 (by simpa using hco) (hpf_in_S fm hfm).1
        · have hout_f : (e.pf.any fun fm => st.outN.contains fm.1) = false :=
            Bool.eq_false_iff.mpr hout
          simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
          -- Construct `ValidState N st'`!
          have hnodup1 : ((setRole st.inN p r).map Prod.fst).Nodup := by
            rw [setRole_map_fst]; exact hv.hNodup
          refine
            { hSplitsLe3 := hv.hSplitsLe3
              hNodup := ensureInN_nodup _ _ hnodup1
              hIn := fun ⟨x, rx⟩ hpr => by
                rcases (ensureInN_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨hpfm, hrn, _⟩
                · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                  · refine ⟨hpS, ?_⟩
                    rcases ha_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hN_reg
                  · exact hv.hIn (x, rx) hm
                · rcases List.mem_map.mp hpfm with ⟨fm, hfm, hfx⟩
                  subst hrn; rw [← hfx]
                  exact ⟨(hpf_in_S fm hfm).1, trivial⟩
              hOut := hv.hOut
              hPureCl := fun ⟨x, rx⟩ hpr hpr_reg hpr_pure => by
                rcases (ensureInN_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨_, hrn, _⟩
                · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨hpeq, _⟩ | ⟨_, hm⟩
                  · subst hpeq
                    cases hpure : e.isPure with
                    | true =>
                      simp only [hpure, ↓reduceIte] at hre
                      apply ensureInN_keys_sup; right
                      rw [hre.2]; simp [pureNext, hN_reg.2]
                    | false =>
                      simp only [hpure, Bool.false_eq_true, ↓reduceIte] at hre
                      exact absurd (by rw [← hN_reg.2]; exact hpr_pure.2.2) hre.1
                  · apply ensureInN_keys_sup; left
                    rw [setRole_map_fst]; exact hv.hPureCl (x, rx) hm hpr_reg hpr_pure
                · rw [hrn] at hpr_reg; rcases hpr_reg with h | h <;> cases h
              hPureTo := fun q hq => by
                split_ifs at hq with hpure
                · rcases List.mem_append.mp hq with hnew | hold
                  · simp only [hpure, ↓reduceIte] at hre
                    rw [hre.2] at hnew; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
                    subst hnew
                    unfold heads; rw [Finset.mem_sdiff]; intro hnot
                    apply hnot.2; apply Finset.mem_image.mpr
                    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩,
                      by simp [pureNext, hN_reg.2]⟩
                  · exact hv.hPureTo q hold
                · exact hv.hPureTo q hq
              hHasQ := fun hhq => by
                rcases hv.hHasQ hhq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
                dsimp only at hqeq hqisQ
                have hne : q ≠ p := by
                  rintro rfl; exact hN_reg.1 hqeq
                refine ⟨(q, rq), (ensureInN_mem_iff _ _ (q, rq)).mpr (Or.inl ?_), hqeq, hqisQ⟩
                exact (mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hqm⟩)
              hSplitSet := by
                rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
                have hL_pres : ∀ q ∈ L, N.isSplit q ∧ ∃ r', (q, r') ∈ ensureInN (setRole st.inN p r) (e.pf.map Prod.fst) ∧ r'.isReg = true := by
                  intro q hqL
                  rcases hL q hqL with ⟨hsp, r0, hr0m, hr0reg⟩
                  have hne : q ≠ p := by
                    rintro rfl; have := mem_of_lookupRole_nodup hv.hNodup hp_mem hr0m
                    rw [← this] at hr0reg; cases hr0reg
                  refine ⟨hsp, r0, (ensureInN_mem_iff _ _ _).mpr (Or.inl ?_), hr0reg⟩
                  exact (mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hr0m⟩)
                split_ifs with hpure
                · exact ⟨L, hLcard, hL_pres⟩
                · have hne_p : ¬ e.isPure = true := hpure
                  simp only [Bool.eq_false_iff.mpr hne_p, Bool.false_eq_true, ↓reduceIte] at hre
                  have hpSplit : N.isSplit p := ⟨hpS, hN_reg.1, by rw [hN_reg.2]; exact hre.1⟩
                  have hp_not_L : p ∉ L := by
                    intro hpL; rcases (hL p hpL).2 with ⟨r0, hr0m, hr0reg⟩
                    have := mem_of_lookupRole_nodup hv.hNodup hp_mem hr0m
                    rw [← this] at hr0reg; cases hr0reg
                  refine ⟨insert p L, by rw [Finset.card_insert_of_notMem hp_not_L, hLcard], fun q hq => ?_⟩
                  rcases Finset.mem_insert.mp hq with rfl | hqL
                  · exact ⟨hpSplit, r, (ensureInN_mem_iff _ _ _).mpr (Or.inl
                      ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hr_reg⟩
                  · exact hL_pres q hqL
              hCol := fun q hqS => by
                have hcol_add := lookupCol_addCol_le st.col e.pf q
                have hcol_old := hv.hCol q hqS
                have hsig_pos : sigmaPow p a ≠ 0 := by
                  unfold sigmaPow; have h1 : 1 ≤ ∑ i ∈ Finset.range (a + 1), p ^ i := by
                    simpa using Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_range.mpr (Nat.zero_lt_succ a))
                  omega
                have hfac_le := sum_pf_le_factorization (q := q) hsig_pos e.pf (fun fm hfm => (hpf_in_S fm hfm).2) hnd_pf
                have hreg_eq : assignedRegFinset ⟨ensureInN (setRole st.inN p r) (e.pf.map Prod.fst),
                    st.outN, if e.isPure then e.pf.map Prod.fst ++ st.pureTo else st.pureTo,
                    addCol st.col e.pf, if e.isPure then st.splits else st.splits + 1, st.hasQ⟩ =
                    insert p (assignedRegFinset st) := by
                  ext x
                  simp only [assignedRegFinset, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨⟨x', rx⟩, ⟨hxm, hxreg⟩, rfl⟩
                    rcases (ensureInN_mem_iff _ _ (x', rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                    · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                      · exact Or.inl rfl
                      · exact Or.inr ⟨(x', rx), ⟨hm, hxreg⟩, rfl⟩
                    · rw [hrn] at hxreg; cases hxreg
                  · rintro (hxp | ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, rfl⟩)
                    · subst x
                      exact ⟨(p, r), ⟨(ensureInN_mem_iff _ _ _).mpr (Or.inl
                        ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hr_reg⟩, rfl⟩
                    · have hne : x' ≠ p := by
                        rintro rfl; have := mem_of_lookupRole_nodup hv.hNodup hp_mem hm
                        rw [← this] at hxreg; cases hxreg
                      exact ⟨(x', rx), ⟨(ensureInN_mem_iff _ _ _).mpr (Or.inl
                        ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hm⟩))), hxreg⟩, rfl⟩
                have hp_not_reg : p ∉ assignedRegFinset st := by
                  simp only [assignedRegFinset, List.mem_toFinset, List.mem_map, List.mem_filter]
                  rintro ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, hxp⟩; dsimp only at hxp; subst hxp
                  have := mem_of_lookupRole_nodup hv.hNodup hp_mem hm
                  rw [← this] at hxreg; cases hxreg
                change lookupCol (addCol st.col e.pf) q ≤
                  (∑ p' ∈ assignedRegFinset ⟨ensureInN (setRole st.inN p r) (e.pf.map Prod.fst),
                    st.outN, if e.isPure then e.pf.map Prod.fst ++ st.pureTo else st.pureTo,
                    addCol st.col e.pf, if e.isPure then st.splits else st.splits + 1, st.hasQ⟩,
                    (sigmaPow p' (N.exp p')).factorization q) +
                  (if st.hasQ then (N.Q + 1).factorization q else 0)
                rw [hreg_eq, Finset.sum_insert hp_not_reg, hN_reg.2]
                omega }

lemma stepEuler_sound {T : Table24} (hT : Table24Sound T)
    (N : OPN24) {st : State24} (hv : ValidState N st)
    {p : ℕ} {r : Role24}
    (hp_none : lookupRole st.inN p = some .none)
    (hr_isQ : r.isQ = true)
    (hrm_N : roleMatches N p r) :
    match stepEuler T st p r with
    | .pruned => False
    | .missing => True
    | .ok st' => ValidState N st' := by
  classical
  have hp_mem : (p, .none) ∈ st.inN := lookupRole_some_mem hp_none
  have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
  have hpQ : p = N.Q := by
    cases r <;> simp [Role24.isQ] at hr_isQ
    · exact hrm_N.1
    · exact hrm_N.1
    · exact hrm_N
  have hhasQ_f : st.hasQ = false := by
    cases hq : st.hasQ with
    | false => rfl
    | true =>
      exfalso; rcases hv.hHasQ hq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
      dsimp only at hqeq hqisQ
      have hqp : q = p := by rw [hqeq, hpQ]
      subst hqp
      have := mem_of_lookupRole_nodup hv.hNodup hp_mem hqm
      rw [← this] at hqisQ; cases hqisQ
  have hmod4 : p % 4 = 1 := by rw [hpQ]; exact N.hQ_mod4
  unfold stepEuler
  have hc1 : (st.hasQ || p % 4 != 1) = false := by simp [hhasQ_f, hmod4]
  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  by_cases hq1 : (r == .rQ1 && decide (1 < lookupCol st.col p)) = true
  · simp only [hq1, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq1
    have hle := lookupCol_le_exp N hv hpS
    rcases hq1 with ⟨rfl, hgt⟩; rw [hrm_N.2] at hle; omega
  · have hq1_f : (r == .rQ1 && decide (1 < lookupCol st.col p)) = false :=
      Bool.eq_false_iff.mpr hq1
    simp only [hq1_f, Bool.false_eq_true, ↓reduceIte]
    cases hql : T.qLookup p with
    | none => trivial
    | some pf =>
      have ⟨hnd_pf, hqf⟩ := hT.hQ p pf hql
      have hpf_in_S : ∀ fm ∈ pf, fm.1 ∈ N.S ∧ Nat.Prime fm.1 ∧ fm.1 ^ fm.2 ∣ p + 1 := by
        intro fm hfm
        have ⟨hpr, hge3, hm1, hdvd⟩ := hqf fm hfm
        have hdiv1 : fm.1 ∣ N.Q + 1 := by rw [← hpQ]; exact dvd_trans (dvd_pow_self fm.1 (by omega)) hdvd
        exact ⟨N.hQ_div fm.1 hpr hge3 hdiv1, hpr, hdvd⟩
      by_cases hout : (pf.any fun fm => st.outN.contains fm.1) = true
      · simp only [hout, ↓reduceIte]
        rcases List.any_eq_true.mp hout with ⟨fm, hfm, hco⟩
        exact hv.hOut fm.1 (by simpa using hco) (hpf_in_S fm hfm).1
      · have hout_f : (pf.any fun fm => st.outN.contains fm.1) = false :=
          Bool.eq_false_iff.mpr hout
        simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
        have hnodup1 : ((setRole st.inN p r).map Prod.fst).Nodup := by
          rw [setRole_map_fst]; exact hv.hNodup
        have hr_not_reg : r.isReg = false := by cases r <;> simp [Role24.isQ] at hr_isQ <;> rfl
        refine
          { hSplitsLe3 := hv.hSplitsLe3
            hNodup := ensureInN_nodup _ _ hnodup1
            hIn := fun ⟨x, rx⟩ hpr => by
              rcases (ensureInN_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨hpfm, hrn, _⟩
              · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨rfl, rfl⟩ | ⟨_, hm⟩
                · exact ⟨hpS, hrm_N⟩
                · exact hv.hIn (x, rx) hm
              · rcases List.mem_map.mp hpfm with ⟨fm, hfm, hfx⟩
                subst hrn; rw [← hfx]
                exact ⟨(hpf_in_S fm hfm).1, trivial⟩
            hOut := hv.hOut
            hPureCl := fun ⟨x, rx⟩ hpr hpr_reg hpr_pure => by
              rcases (ensureInN_mem_iff _ _ (x, rx)).mp hpr with h1 | ⟨_, hrn, _⟩
              · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨_, rfl⟩ | ⟨_, hm⟩
                · dsimp only at hpr_reg; rcases hpr_reg with h | h <;> rw [h] at hr_isQ <;> cases hr_isQ
                · apply ensureInN_keys_sup; left
                  rw [setRole_map_fst]; exact hv.hPureCl (x, rx) hm hpr_reg hpr_pure
              · dsimp only at hrn hpr_reg; rw [hrn] at hpr_reg; rcases hpr_reg with h | h <;> cases h
            hPureTo := hv.hPureTo
            hHasQ := fun _ =>
              ⟨(p, r), (ensureInN_mem_iff _ _ _).mpr (Or.inl
                ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inl ⟨rfl, rfl⟩))), hpQ, hr_isQ⟩
            hSplitSet := by
              rcases hv.hSplitSet with ⟨L, hLcard, hL⟩
              refine ⟨L, hLcard, fun q hqL => ?_⟩
              rcases hL q hqL with ⟨hsp, r0, hr0m, hr0reg⟩
              have hne : q ≠ p := by
                rintro rfl; have := mem_of_lookupRole_nodup hv.hNodup hp_mem hr0m
                rw [← this] at hr0reg; cases hr0reg
              exact ⟨hsp, r0, (ensureInN_mem_iff _ _ _).mpr (Or.inl
                ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hr0m⟩))), hr0reg⟩
            hCol := fun q hqS => by
              have hcol_add := lookupCol_addCol_le st.col pf q
              have hcol_old := hv.hCol q hqS
              rw [hhasQ_f] at hcol_old; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcol_old
              have hfac_le := sum_pf_le_factorization (n := p + 1) (q := q) (by omega) pf
                (fun fm hfm => (hpf_in_S fm hfm).2) hnd_pf
              have hreg_eq : assignedRegFinset ⟨ensureInN (setRole st.inN p r) (pf.map Prod.fst),
                  st.outN, st.pureTo, addCol st.col pf, st.splits, true⟩ = assignedRegFinset st := by
                ext x
                simp only [assignedRegFinset, List.mem_toFinset, List.mem_map, List.mem_filter]
                constructor
                · rintro ⟨⟨x', rx⟩, ⟨hxm, hxreg⟩, rfl⟩
                  rcases (ensureInN_mem_iff _ _ (x', rx)).mp hxm with h1 | ⟨_, hrn, _⟩
                  · rcases (mem_setRole_iff ⟨.none, hp_mem⟩).mp h1 with ⟨_, rfl⟩ | ⟨_, hm⟩
                    · rw [hr_not_reg] at hxreg; cases hxreg
                    · exact ⟨(x', rx), ⟨hm, hxreg⟩, rfl⟩
                  · rw [hrn] at hxreg; cases hxreg
                · rintro ⟨⟨x', rx⟩, ⟨hm, hxreg⟩, rfl⟩
                  have hne : x' ≠ p := by
                    rintro rfl; have := mem_of_lookupRole_nodup hv.hNodup hp_mem hm
                    rw [← this] at hxreg; cases hxreg
                  exact ⟨(x', rx), ⟨(ensureInN_mem_iff _ _ _).mpr (Or.inl
                    ((mem_setRole_iff ⟨.none, hp_mem⟩).mpr (Or.inr ⟨hne, hm⟩))), hxreg⟩, rfl⟩
              change lookupCol (addCol st.col pf) q ≤
                (∑ p' ∈ assignedRegFinset ⟨ensureInN (setRole st.inN p r) (pf.map Prod.fst),
                  st.outN, st.pureTo, addCol st.col pf, st.splits, true⟩,
                  (sigmaPow p' (N.exp p')).factorization q) +
                (if true = true then (N.Q + 1).factorization q else 0)
              rw [hreg_eq]; simp only [↓reduceIte, ← hpQ]; omega }

/-- **Main Reflective Soundness Theorem**: Any certificate accepted by `checkCert24 T st cert`
refutes every `N : OPN24` satisfying `ValidState N st`. -/
theorem checkCert24_refutes {T : Table24} (hT : Table24Sound T) (N : OPN24) :
    ∀ (cert : Cert24) (st : State24), ValidState N st → checkCert24 T st cert = true → False
  | .leafCol p, st, hv, h => leafCol_sound N hv p h
  | .leafLB, st, hv, h => leafLB_sound N hv h
  | .leafComp, st, hv, h => leafComp_sound hT N hv h
  | .leafUB, st, hv, h => leafUB_sound hT N hv h
  | .brInOut p tIn tOut, st, hv, h => by
    unfold checkCert24 at h
    cases hb : (st.inN.any (fun pr => pr.1 == p) || st.outN.contains p) with
    | true => rw [hb] at h; simp at h
    | false =>
      rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hp_not_in : p ∉ st.inN.map Prod.fst := by
        intro hm; rcases List.mem_map.mp hm with ⟨pr, hpr, rfl⟩
        have : st.inN.any (fun x => x.1 == pr.1) = true := List.any_eq_true.mpr ⟨pr, hpr, by simp⟩
        simp [this] at hb
      by_cases hpS : p ∈ N.S
      · refine checkCert24_refutes hT N tIn { st with inN := (p, .none) :: st.inN } ?_ h.1
        refine
          { hSplitsLe3 := hv.hSplitsLe3
            hNodup := by simp [List.nodup_cons, hp_not_in, hv.hNodup]
            hIn := fun pr hpr => by
              rcases List.mem_cons.mp hpr with rfl | htl
              · exact ⟨hpS, trivial⟩
              · exact hv.hIn pr htl
            hOut := hv.hOut
            hPureCl := fun pr hpr hreg hpure => by
              rcases List.mem_cons.mp hpr with rfl | htl
              · rcases hreg with h | h <;> cases h
              · exact List.mem_cons_of_mem _ (hv.hPureCl pr htl hreg hpure)
            hPureTo := hv.hPureTo
            hHasQ := fun hq => by
              rcases hv.hHasQ hq with ⟨pr, hpr, h1, h2⟩
              exact ⟨pr, List.mem_cons_of_mem _ hpr, h1, h2⟩
            hSplitSet := by
              rcases hv.hSplitSet with ⟨L, hLc, hL⟩
              exact ⟨L, hLc, fun q hq => by
                rcases hL q hq with ⟨hs, r0, hr0, hreg⟩
                exact ⟨hs, r0, List.mem_cons_of_mem _ hr0, hreg⟩⟩
            hCol := fun q hqS => by
              have hreg_eq : assignedRegFinset { st with inN := (p, .none) :: st.inN } = assignedRegFinset st := by
                classical ext x; simp [assignedRegFinset, Role24.isReg]
              rw [hreg_eq]; exact hv.hCol q hqS }
      · refine checkCert24_refutes hT N tOut { st with outN := p :: st.outN } ?_ h.2
        exact
          { hSplitsLe3 := hv.hSplitsLe3, hNodup := hv.hNodup, hIn := hv.hIn
            hOut := fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hpS) (hv.hOut q)
            hPureCl := hv.hPureCl, hPureTo := hv.hPureTo, hHasQ := hv.hHasQ
            hSplitSet := hv.hSplitSet, hCol := hv.hCol }
  | .brRole p o2 o4 oQ1 oQ5 oQ, st, hv, h => by
    unfold checkCert24 at h
    cases hl : lookupRole st.inN p == some .none with
    | false =>
      have hne : (lookupRole st.inN p != some .none) = true := by simp [bne, hl]
      rw [hne] at h; simp at h
    | true =>
      have hne : (lookupRole st.inN p != some .none) = false := by simp [bne, hl]
      have hp_none : lookupRole st.inN p = some .none := beq_iff_eq.mp hl
      have hp_mem : (p, .none) ∈ st.inN := lookupRole_some_mem hp_none
      have hpS : p ∈ N.S := (hv.hIn (p, .none) hp_mem).1
      rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      rcases h with ⟨⟨hok2, hok4⟩, hokQ⟩
      by_cases hpQ : p = N.Q
      · -- Euler prime branch `p = N.Q`!
        have hhasQ_f : st.hasQ = false := by
          cases hq : st.hasQ with
          | false => rfl
          | true =>
            exfalso; rcases hv.hHasQ hq with ⟨⟨q, rq⟩, hqm, hqeq, hqisQ⟩
            dsimp only at hqeq hqisQ
            have : q = p := by rw [hqeq, hpQ]
            subst this; have := mem_of_lookupRole_nodup hv.hNodup hp_mem hqm
            rw [← this] at hqisQ; cases hqisQ
        have hmod4 : p % 4 = 1 := by rw [hpQ]; exact N.hQ_mod4
        have hcQ : (st.hasQ || p % 4 != 1) = false := by simp [hhasQ_f, hmod4]
        simp only [hcQ, Bool.false_eq_true, ↓reduceIte] at hokQ
        by_cases hp13 : p ≤ 13
        · simp only [hp13, ↓reduceIte, Bool.and_eq_true] at hokQ
          have hexpQ_cases : N.exp p = 1 ∨ 5 ≤ N.exp p := by rw [hpQ]; have := N.hExp_Q; omega
          rcases hexpQ_cases with h1 | h5
          · have hst := stepEuler_sound hT N hv hp_none (r := .rQ1) rfl ⟨hpQ, h1⟩
            cases hs : stepEuler T st p .rQ1 with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hokQ; cases hokQ.1
            | ok st1 =>
              rw [hs] at hst hokQ
              cases oQ1 with
              | none => cases hokQ.1
              | some t1 => exact checkCert24_refutes hT N t1 st1 hst hokQ.1
          · have hst := stepEuler_sound hT N hv hp_none (r := .rQ5) rfl ⟨hpQ, h5⟩
            cases hs : stepEuler T st p .rQ5 with
            | pruned => rw [hs] at hst; exact hst
            | missing => rw [hs] at hokQ; cases hokQ.2
            | ok st5 =>
              rw [hs] at hst hokQ
              cases oQ5 with
              | none => cases hokQ.2
              | some t5 => exact checkCert24_refutes hT N t5 st5 hst hokQ.2
        · simp only [hp13, ↓reduceIte] at hokQ
          have hst := stepEuler_sound hT N hv hp_none (r := .rQ) rfl hpQ
          cases hs : stepEuler T st p .rQ with
          | pruned => rw [hs] at hst; exact hst
          | missing => rw [hs] at hokQ; cases hokQ
          | ok stq =>
            rw [hs] at hst hokQ
            cases oQ with
            | none => cases hokQ
            | some tq => exact checkCert24_refutes hT N tq stq hst hokQ
      · -- Regular prime branch `p ≠ N.Q`, so `N.exp p = 2 ∨ N.exp p = 4`!
        rcases N.hExp_reg p hpS hpQ with h2 | h4
        · have hst := stepReg_sound hT N hv hp_none (Or.inl ⟨rfl, rfl⟩) ⟨hpQ, h2⟩
          cases hs : stepReg T st p 2 .r2 with
          | pruned => rw [hs] at hst; exact hst
          | missing => rw [hs] at hok2; cases hok2
          | ok st2 =>
            rw [hs] at hst hok2
            cases o2 with
            | none => cases hok2
            | some t2 => exact checkCert24_refutes hT N t2 st2 hst hok2
        · have hst := stepReg_sound hT N hv hp_none (Or.inr ⟨rfl, rfl⟩) ⟨hpQ, h4⟩
          cases hs : stepReg T st p 4 .r4 with
          | pruned => rw [hs] at hst; exact hst
          | missing => rw [hs] at hok4; cases hok4
          | ok st4 =>
            rw [hs] at hst hok4
            cases o4 with
            | none => cases hok4
            | some t4 => exact checkCert24_refutes hT N t4 st4 hst hok4

/-- **General Reflective Soundness Corollary**: `checkCert24 T initState24 cert = true`
unconditionally implies `4 ≤ N.splitRowCount` for EVERY `N : OPN24`! -/
theorem checkCert24_sound {T : Table24} (hT : Table24Sound T) (cert : Cert24)
    (hcert : checkCert24 T initState24 cert = true) (N : OPN24) : 4 ≤ N.splitRowCount := by
  by_contra hlt
  have hle3 : N.splitRowCount ≤ 3 := by omega
  have hinit : ValidState N initState24 :=
    { hSplitsLe3 := hle3, hNodup := by simp [initState24]
      hIn := by simp [initState24], hOut := by simp [initState24]
      hPureCl := by simp [initState24], hPureTo := by simp [initState24]
      hHasQ := by simp [initState24]
      hSplitSet := ⟨∅, by simp [initState24], by simp⟩
      hCol := fun q _ => by simp [initState24, lookupCol] }
  exact checkCert24_refutes hT N cert initState24 hinit hcert

end OddPerfect.Paper.BSplit24Theorem

end
