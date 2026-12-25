module

public import Mathlib.Tactic
public import OddPerfectPalomar.SplitRowPrimesCert
public import OddPerfectPalomar.BSplit24Cert
public import OddPerfectPalomar.BSplit24Theorem

@[expose] public section

open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.SplitRowPrimes
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24Verifier
open OddPerfect.Paper.BSplit24Cert
open OddPerfect.Paper.BSplit24Theorem

namespace OddPerfect.Paper.BSplit24Final

private lemma sigmaPow_2 (p : ℕ) : sigmaPow p 2 = p ^ 2 + p + 1 := by
  unfold sigmaPow
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma sigmaPow_4 (p : ℕ) : sigmaPow p 4 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  unfold sigmaPow
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ Nat.Prime n := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- Pure-kernel helper certifying a `isPure = true` row in `rowLookup24`. -/
private lemma pure_row_ok {p a q : ℕ} (ha : sigmaPow p a = q) (hp : Nat.Prime q) :
    ([(q, 1)].map Prod.fst).Nodup ∧
      (if true = true then Nat.Prime (sigmaPow p a) ∧ [(q, 1)] = [(sigmaPow p a, 1)] else False) := by
  rw [ha]; exact ⟨by simp, by simpa using hp⟩

/-- Decidable soundness check for a composite (`isPure = false`) row entry. -/
private def checkCompRow (s : ℕ) (e : RowEntry) : Bool :=
  decide (e.pf.map Prod.fst).Nodup &&
  decide (1 < e.wit) &&
  decide (e.wit < s) &&
  (s % e.wit == 0) &&
  e.pf.all fun fm => decide (Nat.Prime fm.1) && decide (1 ≤ fm.2) && (s % (fm.1 ^ fm.2) == 0)

private lemma comp_row_ok {p a s : ℕ} {e : RowEntry}
    (hs : sigmaPow p a = s) (hnp : e.isPure = false) (hchk : checkCompRow s e = true) :
    (e.pf.map Prod.fst).Nodup ∧
      (if e.isPure = true then
        Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)]
      else
        ¬ Nat.Prime (sigmaPow p a) ∧
        ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a) := by
  rw [hs, hnp]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold checkCompRow at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hnd, hw1⟩, hws⟩, hwdvd⟩, hall⟩
  refine ⟨hnd, not_prime_of_dvd hw1 hws (Nat.dvd_of_mod_eq_zero hwdvd), fun fm hfm => ?_⟩
  rcases hall fm hfm with ⟨⟨hpr, h1⟩, hdvd⟩
  exact ⟨hpr, h1, Nat.dvd_of_mod_eq_zero hdvd⟩

set_option maxRecDepth 4096 in
private lemma rowLookup24_sound :
    ∀ p a e, rowLookup24 p a = some e →
      (e.pf.map Prod.fst).Nodup ∧
      (if e.isPure then
        Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)]
      else
        ¬ Nat.Prime (sigmaPow p a) ∧
        ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a) := by
  intro p a e h
  unfold rowLookup24 at h
  split at h <;> cases h
  · exact pure_row_ok (by rw [sigmaPow_2]; rfl) (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_2]; rfl) (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_2801
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_30941
  · exact pure_row_ok (by rw [sigmaPow_2]; rfl) prime_307
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_88741
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_292561
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_732541
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_2]; rfl) prime_3541
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_2]; rfl) prime_5113
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_28792661
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_39449441
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact pure_row_ok (by rw [sigmaPow_4]; rfl) prime_48037081
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_2]) rfl (by decide)
  · exact comp_row_ok (by rw [sigmaPow_4]) rfl (by decide)

private lemma qLookup24_sound :
    ∀ p pf, qLookup24 p = some pf →
      (pf.map Prod.fst).Nodup ∧
      ∀ fm ∈ pf, Nat.Prime fm.1 ∧ 3 ≤ fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ p + 1 := by
  intro p pf h
  unfold qLookup24 at h
  split at h <;> cases h <;> decide

private lemma predFreeList24_le_419 : ∀ q ∈ predFreeList24, q ≤ 419 := by decide

private lemma predFreeList24_small :
    ∀ q ∈ predFreeList24, ∀ u ∈ [3, 5, 7, 11, 13, 17, 19],
      u ^ 2 + u + 1 ≠ q ∧ u ^ 4 + u ^ 3 + u ^ 2 + u + 1 ≠ q := by
  decide

private lemma odd_prime_lt21_mem :
    ∀ u ∈ List.range 21, 3 ≤ u →
      (([2, 3, 5].all fun d => d == u || u % d != 0) = true) →
      u ∈ [3, 5, 7, 11, 13, 17, 19] := by
  decide

private lemma predFreeList24_sound :
    ∀ q ∈ predFreeList24, ∀ u, Nat.Prime u → 3 ≤ u → sigmaPow u 2 ≠ q ∧ sigmaPow u 4 ≠ q := by
  intro q hq u huP hu3
  rw [sigmaPow_2, sigmaPow_4]
  by_cases hu21 : u < 21
  · have hnodiv : ([2, 3, 5].all fun d => d == u || u % d != 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      by_cases hdu : d = u
      · simp [hdu]
      · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
        right; intro hmod
        rcases huP.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
        · simp at hd
        · exact hdu rfl
    have hum : u ∈ [3, 5, 7, 11, 13, 17, 19] :=
      odd_prime_lt21_mem u (List.mem_range.mpr hu21) hu3 hnodiv
    exact predFreeList24_small q hq u hum
  · have hqle := predFreeList24_le_419 q hq
    constructor <;> nlinarith

private lemma pred31_sound :
    ∀ u, 3 ≤ u → (sigmaPow u 2 = 31 → u = 5) ∧ sigmaPow u 4 ≠ 31 := by
  intro u hu
  rw [sigmaPow_2, sigmaPow_4]
  by_cases hu6 : u < 6
  · interval_cases u <;> decide
  · constructor <;> intro h <;> nlinarith

set_option maxRecDepth 4096 in
private lemma oddPrimesList421_complete_nodiv :
    ∀ p ∈ List.range 422, 3 ≤ p →
      (([2, 3, 5, 7, 11, 13, 17, 19].all fun d => d == p || p % d != 0) = true) →
      p ∈ oddPrimesList421 := by
  decide

private lemma oddPrimesList421_complete_range (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) (h421 : p ≤ 421) :
    p ∈ oddPrimesList421 := by
  refine oddPrimesList421_complete_nodiv p (List.mem_range.mpr (by omega)) h3 ?_
  rw [List.all_eq_true]
  intro d hd
  by_cases hdp : d = p
  · simp [hdp]
  · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    right; intro hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · simp at hd
    · exact hdp rfl

/-- Pure-kernel soundness proof for `table24`. -/
theorem table24_sound : Table24Sound table24 where
  hRow := rowLookup24_sound
  hQ := qLookup24_sound
  hPredFree := predFreeList24_sound
  hPred31 := pred31_sound
  hOddPrimes_sorted := by decide
  hOddPrimes_complete := oddPrimesList421_complete_range
  hOddPrimes_ge3 := by decide
  hOddPrimes_le421 := by decide

theorem bsplit24_unconditional_b_ge_4 (N : OPN24) : 4 ≤ N.splitRowCount :=
  checkCert24_sound table24_sound bsplit24Cert bsplit24_cert_valid N

end OddPerfect.Paper.BSplit24Final

end
