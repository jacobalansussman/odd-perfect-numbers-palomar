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
public import OddPerfectPalomar.BSplit24SoundUB

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit24Verifier
open OddPerfect.Paper.BSplit24Sound
open OddPerfect.Paper.BSplit24SoundUB

namespace OddPerfect.Paper.BSplit24EndToEnd

/-! ## Section 1: `leafUB_sound` (Combining Pure-Chain Cover + `sorted_avail_dominates_pathUB`) -/

lemma pathUBFrac_eq_pathUB {p : ℕ} (hp : 3 ≤ p) :
    (0 : ℚ) < ((pathUBFrac p).2 : ℚ) ∧
    ((pathUBFrac p).1 : ℚ) / ((pathUBFrac p).2 : ℚ) = pathUB p := by
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith only [hpQ]
  have h2 : (0 : ℚ) < (p : ℚ) ^ 2 + p - 1 := by nlinarith only [hpQ]
  have hcast1 : (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hcast2 : (((p * p + p - 1 : ℕ) : ℚ)) = (p : ℚ) ^ 2 + p - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  unfold pathUBFrac pathUB
  simp only [Nat.cast_mul, hcast1, hcast2]
  refine ⟨mul_pos h1 h2, ?_⟩
  push_cast; field_simp [ne_of_gt h1, ne_of_gt h2]

lemma roleUB_ge_target (N : OPN24) {st : State24} (hv : ValidState N st)
    {pr : ℕ × Role24} (hpr : pr ∈ st.inN) :
    let (n, d) := roleUBFrac pr.1 pr.2
    (0 : ℚ) < (d : ℚ) ∧
    (if pr.2.isAssigned then abundancy pr.1 (N.exp pr.1) else pathUB pr.1) ≤ (n : ℚ) / (d : ℚ) := by
  rcases pr with ⟨p, r⟩
  have ⟨hpS, hrm⟩ := hv.hIn (p, r) hpr
  dsimp only at hpS hrm ⊢
  have hp3 : 3 ≤ p := (N.hS_prime p hpS).2
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  cases r with
  | none =>
    simp only [Role24.isAssigned, Bool.false_eq_true, ↓reduceIte, roleUBFrac]
    have ⟨hd, heq⟩ := pathUBFrac_eq_pathUB hp3
    exact ⟨hd, le_of_eq heq.symm⟩
  | r2 =>
    simp only [Role24.isAssigned, ↓reduceIte, roleUBFrac]
    refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom2_eq]; push_cast; rfl
  | r4 =>
    simp only [Role24.isAssigned, ↓reduceIte, roleUBFrac]
    refine ⟨by positivity, ?_⟩
    rw [hrm.2]; unfold abundancy; rw [geom4_eq]; push_cast; rfl
  | rQ1 =>
    simp only [Role24.isAssigned, ↓reduceIte, roleUBFrac]
    refine ⟨by linarith only [hpQ], ?_⟩
    rw [hrm.2]; unfold abundancy sigmaPow; simp [Finset.sum_range_succ]; rw [add_comm]
  | rQ5 =>
    simp only [Role24.isAssigned, ↓reduceIte, roleUBFrac]
    have hcast : (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    exact ⟨by linarith only [hpQ], le_of_lt (abundancy_lt_div_sub_one p (N.exp p) (by omega))⟩
  | rQ =>
    simp only [Role24.isAssigned, ↓reduceIte, roleUBFrac]
    have hcast : (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    exact ⟨by linarith only [hpQ], le_of_lt (abundancy_lt_div_sub_one p (N.exp p) (by omega))⟩

private lemma foldl_nat_frac_prod (L : List ℕ) (f : ℕ → ℕ × ℕ) (n0 d0 : ℕ) :
    let res := L.foldl (fun (acc : ℕ × ℕ) q => let (n, d) := f q; (acc.1 * n, acc.2 * d)) (n0, d0)
    res.1 = n0 * (L.map fun q => (f q).1).prod ∧
    res.2 = d0 * (L.map fun q => (f q).2).prod := by
  induction L generalizing n0 d0 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ⟨h1, h2⟩ := ih (n0 * (f hd).1) (d0 * (f hd).2)
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- Soundness of `leafUB` (`ub_num < 2 * ub_den`). -/
lemma leafUB_sound {T : Table24} (hT : Table24Sound T) (N : OPN24) {st : State24}
    (hv : ValidState N st) (h : checkUBLeaf T st = true) : False := by
  classical
  unfold checkUBLeaf at h
  set cHeads := countHeads T st
  set rRem := 4 - cHeads
  set avail := takeAvail T st rRem
  have hav_len : avail.length = rRem := by
    by_contra hne
    have hne' : (avail.length != rRem) = true := bne_iff_ne.mpr hne
    change (if avail.length != rRem then false else _) = true at h
    rw [hne'] at h; cases h
  have hlt :
      (avail.foldl (fun (acc : ℕ × ℕ) q => let (n, d) := pathUBFrac q; (acc.1 * n, acc.2 * d))
        (st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1))).1 <
      2 * (avail.foldl (fun (acc : ℕ × ℕ) q => let (n, d) := pathUBFrac q; (acc.1 * n, acc.2 * d))
        (st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1))).2 := by
    have : (avail.length != rRem) = false := by simp [hav_len]
    simpa [cHeads, rRem, avail, this] using h
  -- Rewrite the nested foldls as rational product `(inN_prod) * (avail_prod)`!
  have hf1 := foldl_frac_prod st.inN (fun pr => roleUBFrac pr.1 pr.2) 1 1
  simp only [one_mul] at hf1
  set r1 := st.inN.foldl (fun (acc : ℕ × ℕ) pr => let (n, d) := roleUBFrac pr.1 pr.2; (acc.1 * n, acc.2 * d)) (1, 1)
  have hf2 := foldl_nat_frac_prod avail pathUBFrac r1.1 r1.2
  rw [hf2.1, hf2.2, hf1.1, hf1.2] at hlt
  have hav_ge3 : ∀ q ∈ avail, 3 ≤ q := fun q hq =>
    hT.hOddPrimes_ge3 q (List.mem_filter.mp (List.mem_of_mem_take hq)).1
  have ⟨hd1, hdiv1⟩ := list_frac_prod_div st.inN (fun pr => roleUBFrac pr.1 pr.2)
    (fun pr hpr => (roleUB_ge_target N hv hpr).1)
  have ⟨hd2, hdiv2⟩ := list_frac_prod_div avail pathUBFrac
    (fun q hq => (pathUBFrac_eq_pathUB (hav_ge3 q hq)).1)
  have hub_lt2 :
      (st.inN.map fun pr => ((roleUBFrac pr.1 pr.2).1 : ℚ) / ((roleUBFrac pr.1 pr.2).2 : ℚ)).prod *
      (avail.map pathUB).prod < 2 := by
    have hav_eq : (avail.map fun q => ((pathUBFrac q).1 : ℚ) / ((pathUBFrac q).2 : ℚ)) = avail.map pathUB :=
      List.map_congr_left fun q hq => (pathUBFrac_eq_pathUB (hav_ge3 q hq)).2
    rw [← hav_eq, ← hdiv1, ← hdiv2, div_mul_div_comm, div_lt_iff₀ (mul_pos hd1 hd2)]
    have hltQ :
        (((st.inN.map fun pr => (roleUBFrac pr.1 pr.2).1).prod * (avail.map fun q => (pathUBFrac q).1).prod : ℕ) : ℚ) <
        2 * (((st.inN.map fun pr => (roleUBFrac pr.1 pr.2).2).prod * (avail.map fun q => (pathUBFrac q).2).prod : ℕ) : ℚ) := by
      exact_mod_cast hlt
    simp only [Nat.cast_mul] at hltQ; linarith only [hltQ]
  -- Now prove `2 ≤ (inN_target_prod) * (avail.map pathUB).prod`!
  let inSet := (st.inN.map Prod.fst).toFinset
  let A := ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).toFinset
  let U := ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).toFinset
  let H_unseen := N.heads \ inSet
  -- 1. Cover `N.S ⊆ A ∪ (U ∪ H_unseen).biUnion (chainSet N · (chainLen N A · (N.S.card+1)))`
  let C := (U ∪ H_unseen).biUnion fun r => chainSet N r (chainLen N A r (N.S.card + 1))
  have hcov : N.S ⊆ A ∪ C := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    · rcases exists_root_covering N hv x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩) with ⟨r, hr, hxr⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩)
  have hC_sub : C ⊆ N.S := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
    rcases Finset.mem_image.mp hxr with ⟨i, hi, rfl⟩
    exact ((chainLen_props N A (N.S.card + 1) r).1 i (Finset.mem_range.mp hi)).1
  have hA_sub : A ⊆ N.S := by
    intro p hp; simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨pr, ⟨hpr, _⟩, rfl⟩; exact (hv.hIn pr hpr).1
  have hU_sub : U ⊆ N.S := by
    intro p hp; simp only [U, List.mem_toFinset, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨pr, ⟨hpr, _⟩, rfl⟩; exact (hv.hIn pr hpr).1
  have hH_sub : H_unseen ⊆ N.S := fun p hp =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have h2_le_AU :
      (2 : ℚ) ≤ (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p) * (∏ h ∈ H_unseen, pathUB h) := by
    rw [← N.hAbund]
    have hstep1 : ∏ x ∈ N.S, abundancy x (N.exp x) ≤ ∏ x ∈ A ∪ C, abundancy x (N.exp x) :=
      prod_le_prod_of_subset_ge_one hcov fun x hx => by
        have hxS : x ∈ N.S := (Finset.mem_union.mp hx).elim (fun h => hA_sub h) (fun h => hC_sub h)
        exact abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x hxS).2; omega)
    have hstep2 : ∏ x ∈ A ∪ C, abundancy x (N.exp x) ≤
        (∏ x ∈ A, abundancy x (N.exp x)) * (∏ x ∈ C, abundancy x (N.exp x)) := by
      have hu : A ∪ C = A ∪ (C \ A) := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hu, Finset.prod_union Finset.disjoint_sdiff]
      have hsub := prod_le_prod_of_subset_ge_one (S := C \ A) (T := C) (f := fun x => abundancy x (N.exp x)) Finset.sdiff_subset
        fun x hx => abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hC_sub hx)).2; omega)
      have hnn := Finset.prod_nonneg fun x (hx : x ∈ A) =>
        le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hA_sub hx)).2; omega))
      exact mul_le_mul_of_nonneg_left hsub hnn
    have hstep3 : ∏ x ∈ C, abundancy x (N.exp x) ≤ ∏ r ∈ U ∪ H_unseen, pathUB r := by
      refine le_trans (prod_biUnion_le_prod_prod (U ∪ H_unseen)
        (fun r => chainSet N r (chainLen N A r (N.S.card + 1))) (fun x => abundancy x (N.exp x)) ?_) ?_
      · intro r _ x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hxS := ((chainLen_props N A (N.S.card + 1) r).1 i (Finset.mem_range.mp hi)).1
        exact abundancy_ge_one _ _ (by have := (N.hS_prime _ hxS).2; omega)
      · -- Termwise `chainSet_prod_le_pathUB`:
        have hstep_le : ∀ S : Finset ℕ, S ⊆ U ∪ H_unseen →
            ∏ r ∈ S, ∏ x ∈ chainSet N r (chainLen N A r (N.S.card + 1)), abundancy x (N.exp x) ≤
              ∏ r ∈ S, pathUB r := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | @insert r S hr ih =>
            rw [Finset.prod_insert hr, Finset.prod_insert hr]
            have hrS : r ∈ N.S := (Finset.mem_union.mp (hS (Finset.mem_insert_self r S))).elim
              (fun h => hU_sub h) (fun h => hH_sub h)
            have h1 := chainSet_prod_le_pathUB N A r hrS
            have h2 := ih fun z hz => hS (Finset.mem_insert_of_mem hz)
            have hnn1 : 0 ≤ ∏ x ∈ chainSet N r (chainLen N A r (N.S.card + 1)), abundancy x (N.exp x) :=
              Finset.prod_nonneg fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                have hxS := ((chainLen_props N A (N.S.card + 1) r).1 i (Finset.mem_range.mp hi)).1
                exact le_trans zero_le_one (abundancy_ge_one _ _ (by have := (N.hS_prime _ hxS).2; omega))
            have hnn2 : 0 ≤ ∏ z ∈ S, pathUB z := Finset.prod_nonneg fun z hz => by
              have hzS : z ∈ N.S := (Finset.mem_union.mp (hS (Finset.mem_insert_of_mem hz))).elim
                (fun h => hU_sub h) (fun h => hH_sub h)
              exact le_trans zero_le_one (pathUB_ge_one (N.hS_prime z hzS).2)
            exact mul_le_mul h1 h2 (Finset.prod_nonneg fun z hz =>
              Finset.prod_nonneg fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                have hxS := ((chainLen_props N A (N.S.card + 1) z).1 i (Finset.mem_range.mp hi)).1
                exact le_trans zero_le_one (abundancy_ge_one _ _ (by have := (N.hS_prime _ hxS).2; omega)))
              (le_trans hnn1 h1)
        exact hstep_le (U ∪ H_unseen) Finset.Subset.rfl
    have hdisj_UH : Disjoint U H_unseen := Finset.disjoint_left.mpr fun p hpU hpH => by
      have hpIn : p ∈ inSet := by
        simp only [U, List.mem_toFinset, List.mem_map, List.mem_filter] at hpU
        rcases hpU with ⟨pr, ⟨hpr, _⟩, rfl⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
      exact (Finset.mem_sdiff.mp hpH).2 hpIn
    rw [Finset.prod_union hdisj_UH] at hstep3
    have hnnA : 0 ≤ ∏ x ∈ A, abundancy x (N.exp x) := Finset.prod_nonneg fun x hx =>
      le_trans zero_le_one (abundancy_ge_one x (N.exp x) (by have := (N.hS_prime x (hA_sub hx)).2; omega))
    have hcomb := le_trans (le_trans hstep1 hstep2) (mul_le_mul_of_nonneg_left hstep3 hnnA)
    linarith only [hcomb]
  -- 2. Relate `(∏ A) * (∏ U)` to `(st.inN.map roleUB).prod`!
  have hAU_eq :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p) =
        (st.inN.map fun pr => if pr.2.isAssigned then abundancy pr.1 (N.exp pr.1) else pathUB pr.1).prod := by
    have hnodupA : ((st.inN.filter fun pr => pr.2.isAssigned).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hv.hNodup
    have hnodupU : ((st.inN.filter fun pr => !pr.2.isAssigned).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hv.hNodup
    have hA_eq : ∏ p ∈ A, abundancy p (N.exp p) =
        ((st.inN.filter fun pr => pr.2.isAssigned).map fun pr => abundancy pr.1 (N.exp pr.1)).prod := by
      dsimp only [A]; rw [List.prod_toFinset _ hnodupA, List.map_map]; rfl
    have hU_eq : ∏ p ∈ U, pathUB p =
        ((st.inN.filter fun pr => !pr.2.isAssigned).map fun pr => pathUB pr.1).prod := by
      dsimp only [U]; rw [List.prod_toFinset _ hnodupU, List.map_map]; rfl
    rw [hA_eq, hU_eq]
    clear hA_eq hU_eq hnodupA hnodupU
    induction st.inN with
    | nil => simp
    | cons pr tl ih =>
      cases hr : pr.2.isAssigned <;> simp [hr, ← ih] <;> ring
  have hAU_le :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p) ≤
        (st.inN.map fun pr => ((roleUBFrac pr.1 pr.2).1 : ℚ) / ((roleUBFrac pr.1 pr.2).2 : ℚ)).prod := by
    rw [hAU_eq]
    refine list_prod_rat_le st.inN _ _ ?_ (fun pr hpr => (roleUB_ge_target N hv hpr).2)
    intro pr hpr
    have hp3 := (N.hS_prime pr.1 (hv.hIn pr hpr).1).2
    split_ifs
    · exact le_trans zero_le_one (abundancy_ge_one _ _ (by omega))
    · exact le_trans zero_le_one (pathUB_ge_one hp3)
  -- 3. Bound `∏ h ∈ H_unseen, pathUB h ≤ (avail.map pathUB).prod` via `sorted_avail_dominates_pathUB`!
  have hH_le_av : ∏ h ∈ H_unseen, pathUB h ≤ (avail.map pathUB).prod := by
    let hs := H_unseen.sort (· ≤ ·)
    have hhs_prod : ∏ h ∈ H_unseen, pathUB h = (hs.map pathUB).prod := by
      have hnd : hs.Nodup := Finset.sort_nodup H_unseen (· ≤ ·)
      have hto : hs.toFinset = H_unseen := by ext x; simp [hs]
      rw [← hto, List.prod_toFinset _ hnd]
    rw [hhs_prod]
    let L := T.oddPrimes.filter fun q => !(st.inN.any fun pr => pr.1 == q) && !st.outN.contains q
    have hL_pw : L.Pairwise (· < ·) := List.Pairwise.filter _ hT.hOddPrimes_sorted
    have hhs_pw : hs.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort H_unseen (· ≤ ·)
      have hnd := Finset.sort_nodup H_unseen (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
          (fun heq => absurd (List.Nodup.getElem_inj_iff hnd |>.mp heq) (ne_of_lt hij)))
    have hH_card_le : hs.length ≤ avail.length := by
      rw [hav_len, Finset.length_sort]
      have h1 : cHeads ≤ (N.heads ∩ inSet).card := countHeads_le_card_inter hT N hv
      have h2 : H_unseen.card + (N.heads ∩ inSet).card = N.heads.card :=
        Finset.card_sdiff_add_card_inter N.heads inSet
      have h3 := heads_card_eq_splits_add_one N
      have h4 := hv.hSplitsLe3
      dsimp only [rRem]
      omega
    refine sorted_avail_dominates_pathUB L avail hs hL_pw hhs_pw (by rw [hav_len]; rfl) hH_card_le hav_ge3 ?_
    intro h hh
    have hhH : h ∈ H_unseen := (Finset.mem_sort (· ≤ ·)).mp hh
    have hhS : h ∈ N.S := hH_sub hhH
    have ⟨hh_prime, hh3⟩ := N.hS_prime h hhS
    refine ⟨hh3, ?_⟩
    by_cases hle421 : h ≤ 421
    · left
      refine List.mem_filter.mpr ⟨hT.hOddPrimes_complete h hh_prime hh3 hle421, ?_⟩
      have hnotin : h ∉ inSet := (Finset.mem_sdiff.mp hhH).2
      have hnotout : h ∉ st.outN := fun ho => hv.hOut h ho hhS
      have b1 : (st.inN.any fun pr => pr.1 == h) = false := by
        cases hb : st.inN.any (fun pr => pr.1 == h) with
        | false => rfl
        | true =>
          exfalso; rcases List.any_eq_true.mp hb with ⟨pr, hpr, heq⟩
          have : pr.1 = h := beq_iff_eq.mp heq
          exact hnotin (List.mem_toFinset.mpr (List.mem_map.mpr ⟨pr, hpr, this⟩))
      have b2 : st.outN.contains h = false := by
        cases hb : st.outN.contains h with
        | false => rfl
        | true => exact absurd (by simpa using hb) hnotout
      rw [b1, b2]; rfl
    · right
      intro a ha
      have ha421 := hT.hOddPrimes_le421 a (List.mem_filter.mp ha).1
      omega
  have hnn_AU : 0 ≤ (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p) :=
    mul_nonneg (Finset.prod_nonneg fun p hp => le_trans zero_le_one (abundancy_ge_one p (N.exp p)
      (by have := (N.hS_prime p (hA_sub hp)).2; omega)))
      (Finset.prod_nonneg fun p hp => le_trans zero_le_one (pathUB_ge_one (N.hS_prime p (hU_sub hp)).2))
  have hnn_H : 0 ≤ ∏ h ∈ H_unseen, pathUB h :=
    Finset.prod_nonneg fun h hh => le_trans zero_le_one (pathUB_ge_one (N.hS_prime h (hH_sub hh)).2)
  have hprod_le :
      (∏ p ∈ A, abundancy p (N.exp p)) * (∏ p ∈ U, pathUB p) * (∏ h ∈ H_unseen, pathUB h) ≤
        (st.inN.map fun pr => ((roleUBFrac pr.1 pr.2).1 : ℚ) / ((roleUBFrac pr.1 pr.2).2 : ℚ)).prod *
        (avail.map pathUB).prod :=
    mul_le_mul hAU_le hH_le_av hnn_H (le_trans hnn_AU hAU_le)
  linarith only [h2_le_AU, hprod_le, hub_lt2]

end OddPerfect.Paper.BSplit24EndToEnd

end
