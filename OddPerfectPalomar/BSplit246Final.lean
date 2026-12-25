module

public import Mathlib.Tactic
public import OddPerfectPalomar.SplitRowPrimesCert
public import OddPerfectPalomar.BSplit246Core
public import OddPerfectPalomar.BSplit246Verifier
public import OddPerfectPalomar.BSplit246Cert
public import OddPerfectPalomar.BSplit246Theorem

@[expose] public section

open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.SplitRowPrimes
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit246
open OddPerfect.Paper.BSplit246.OPN246
open OddPerfect.Paper.BSplit246Verifier
open OddPerfect.Paper.BSplit246Cert
open OddPerfect.Paper.BSplit246Theorem

namespace OddPerfect.Paper.BSplit246Final

private lemma not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ Nat.Prime n := by
  intro hp; rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma pure_row246_ok {p a q : ℕ}
    (ha : sigmaPow p a = q) (hp : Nat.Prime q)
    (h4 : a = 4 → sigmaPow p 4 < sigmaPow 19 6)
    (h6 : a = 6 → ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4) :
    ([(q, 1)].map Prod.fst).Nodup ∧
      (if true = true then
        Nat.Prime (sigmaPow p a) ∧ [(q, 1)] = [(sigmaPow p a, 1)] ∧
        (a = 4 → sigmaPow p 4 < sigmaPow 19 6) ∧
        (a = 6 → ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4)
      else False) := by
  refine ⟨by simp, ?_⟩
  simp only [↓reduceIte]
  exact ⟨ha ▸ hp, by rw [ha], h4, h6⟩

/-- Helper for pure `r6` rows with `p % 5 ≠ 4`: `merger_46_locks` rules out `σ(p^6) = σ(y^4)` in 1 line! -/
private lemma r6_not_merger_of_mod5 {p : ℕ} (hpP : Nat.Prime p) (hp3 : 3 ≤ p)
    (hpr : Nat.Prime (sigmaPow p 6)) (hmod : p % 5 ≠ 4) :
    ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4 := by
  intro y hyP hy3 heq
  exact hmod (merger_46_locks hpP hyP hp3 hy3 hpr heq).1

/-- Exact sandwich for the sole `r6` pure row with `p % 5 = 4` (`p = 89`):
`σ(841^4) < σ(89^6) = 502628805631 < σ(842^4)`! -/
private lemma r6_89_not_merger :
    ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow 89 6 ≠ sigmaPow y 4 := by
  intro y _ _ heq
  have h89 : sigmaPow 89 6 = 502628805631 := by rw [sigmaPow_six]; norm_num
  have hlo : sigmaPow 841 4 < 502628805631 := by rw [sigmaPow_four]; norm_num
  have hhi : 502628805631 < sigmaPow 842 4 := by rw [sigmaPow_four]; norm_num
  rw [h89] at heq
  rcases le_or_gt y 841 with hle | hgt
  · have := sigmaPow_four_strictMono.monotone hle; omega
  · have := sigmaPow_four_strictMono.monotone (show 842 ≤ y by omega); omega

private lemma r4_lt_19_6 {p : ℕ} (hp : p ≤ 83) : sigmaPow p 4 < sigmaPow 19 6 := by
  have h1 := sigmaPow_four_strictMono.monotone hp
  have h83 : sigmaPow 83 4 = 48037081 := by rw [sigmaPow_four]; norm_num
  have h19 : sigmaPow 19 6 = 49659541 := by rw [sigmaPow_six]; norm_num
  omega

private def checkCompRow246 (s : ℕ) (e : RowEntry246) : Bool :=
  decide (e.pf.map Prod.fst).Nodup &&
  decide (1 < e.wit) &&
  decide (e.wit < s) &&
  (s % e.wit == 0) &&
  e.pf.all fun fm => decide (Nat.Prime fm.1) && decide (1 ≤ fm.2) && (s % (fm.1 ^ fm.2) == 0)

private lemma comp_row246_ok {p a s : ℕ} {e : RowEntry246}
    (hs : sigmaPow p a = s) (hnp : e.isPure = false) (hchk : checkCompRow246 s e = true) :
    (e.pf.map Prod.fst).Nodup ∧
      (if e.isPure = true then
        Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)] ∧
        (a = 4 → sigmaPow p 4 < sigmaPow 19 6) ∧
        (a = 6 → ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4)
      else
        ¬ Nat.Prime (sigmaPow p a) ∧
        ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a) := by
  rw [hs, hnp]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold checkCompRow246 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hnd, hw1⟩, hws⟩, hwdvd⟩, hall⟩
  refine ⟨hnd, not_prime_of_dvd hw1 hws (Nat.dvd_of_mod_eq_zero hwdvd), fun fm hfm => ?_⟩
  rcases hall fm hfm with ⟨⟨hpr, h1⟩, hdvd⟩
  exact ⟨hpr, h1, Nat.dvd_of_mod_eq_zero hdvd⟩

set_option maxRecDepth 4096 in
private lemma rowLookup246_sound :
    ∀ p a e, rowLookup246 p a = some e →
      (e.pf.map Prod.fst).Nodup ∧
      (if e.isPure then
        Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)] ∧
        (a = 4 → sigmaPow p 4 < sigmaPow 19 6) ∧
        (a = 6 → ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4)
      else
        ¬ Nat.Prime (sigmaPow p a) ∧
        ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a) := by
  intro p a e h
  unfold rowLookup246 at h
  split at h <;> cases h
  · exact pure_row246_ok (by rw [sigmaPow_two]; rfl) (by decide) (by omega) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_1093 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_1093) (by decide))
  · exact pure_row246_ok (by rw [sigmaPow_two]; rfl) (by decide) (by omega) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_19531 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_19531) (by decide))
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_2801 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_30941 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_5229043 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_5229043) (by decide))
  · exact pure_row246_ok (by rw [sigmaPow_two]; rfl) prime_307 (by omega) (by omega)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_88741 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_25646167 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_25646167) (by decide))
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_292561 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_732541 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_917087137 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_917087137) (by decide))
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_two]; rfl) prime_3541 (by omega) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_52379047267 (by omega)
      (fun _ => r6_not_merger_of_mod5 (by decide) (by omega) (by rw [sigmaPow_six]; exact prime_52379047267) (by decide))
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_39449441 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_four]; rfl) prime_48037081 (fun _ => r4_lt_19_6 (by omega)) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_two]; rfl) prime_8011 (by omega) (by omega)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact pure_row246_ok (by rw [sigmaPow_six]; rfl) prime_502628805631 (by omega) (fun _ => r6_89_not_merger)
  · exact comp_row246_ok (by rw [sigmaPow_two]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_four]) rfl (by decide)
  · exact comp_row246_ok (by rw [sigmaPow_six]) rfl (by decide)

private lemma qLookup246_sound :
    ∀ p pf, qLookup246 p = some pf →
      (pf.map Prod.fst).Nodup ∧
      ∀ fm ∈ pf, Nat.Prime fm.1 ∧ 3 ≤ fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ p + 1 := by
  intro p pf h
  unfold qLookup246 at h
  split at h <;> cases h <;> decide

private lemma odd_prime_lt14_mem :
    ∀ u ∈ List.range 14, 3 ≤ u →
      (([2, 3].all fun d => d == u || u % d != 0) = true) →
      u ∈ [3, 5, 7, 11, 13] := by
  decide

private lemma odd_prime_lt14 {u : ℕ} (huP : Nat.Prime u) (hu3 : 3 ≤ u) (h14 : u < 14) :
    u ∈ [3, 5, 7, 11, 13] := by
  refine odd_prime_lt14_mem u (List.mem_range.mpr h14) hu3 ?_
  rw [List.all_eq_true]; intro d hd
  by_cases hdu : d = u
  · simp [hdu]
  · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    right; intro hmod
    rcases huP.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · simp at hd
    · exact hdu rfl

private lemma pred200_sound :
    ∀ q, Nat.Prime q → q ≤ 200 → q ≠ 13 → q ≠ 31 → ∀ u, Nat.Prime u → 3 ≤ u →
      sigmaPow u 2 ≠ q ∧ sigmaPow u 4 ≠ q ∧ sigmaPow u 6 ≠ q := by
  intro q hqP hq h13 h31 u huP hu3
  have h6 : sigmaPow u 6 ≠ q := by
    have := sigmaPow_six_strictMono.monotone hu3
    have h3 : sigmaPow 3 6 = 1093 := by rw [sigmaPow_six]; norm_num
    omega
  by_cases hu14 : u < 14
  · have hum := odd_prime_lt14 huP hu3 hu14
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl | rfl | rfl | rfl
    · have h2 : sigmaPow 3 2 = 13 := by rw [sigmaPow_two]; norm_num
      have h4 : sigmaPow 3 4 = 121 := by rw [sigmaPow_four]; norm_num
      refine ⟨by omega, fun h => absurd (h ▸ hqP) (by rw [h4]; exact not_prime_of_dvd (d := 11) (by omega) (by omega) (by norm_num)), h6⟩
    · have h2 : sigmaPow 5 2 = 31 := by rw [sigmaPow_two]; norm_num
      have h4 : sigmaPow 5 4 = 781 := by rw [sigmaPow_four]; norm_num
      exact ⟨by omega, by omega, h6⟩
    · have h2 : sigmaPow 7 2 = 57 := by rw [sigmaPow_two]; norm_num
      have h4 : sigmaPow 7 4 = 2801 := by rw [sigmaPow_four]; norm_num
      exact ⟨fun h => absurd (h ▸ hqP) (by rw [h2]; exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num)), by omega, h6⟩
    · have h2 : sigmaPow 11 2 = 133 := by rw [sigmaPow_two]; norm_num
      have h4 : sigmaPow 11 4 = 16105 := by rw [sigmaPow_four]; norm_num
      exact ⟨fun h => absurd (h ▸ hqP) (by rw [h2]; exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by norm_num)), by omega, h6⟩
    · have h2 : sigmaPow 13 2 = 183 := by rw [sigmaPow_two]; norm_num
      have h4 : sigmaPow 13 4 = 30941 := by rw [sigmaPow_four]; norm_num
      exact ⟨fun h => absurd (h ▸ hqP) (by rw [h2]; exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num)), by omega, h6⟩
  · have h2 : 211 ≤ sigmaPow u 2 := by rw [sigmaPow_two]; nlinarith
    have h4 : 211 ≤ sigmaPow u 4 := by rw [sigmaPow_four]; nlinarith
    exact ⟨by omega, by omega, h6⟩

private lemma pred13_sound :
    ∀ u, Nat.Prime u → 3 ≤ u →
      (sigmaPow u 2 = 13 → u = 3) ∧ sigmaPow u 4 ≠ 13 ∧ sigmaPow u 6 ≠ 13 := by
  intro u _ hu3
  have h4 : 121 ≤ sigmaPow u 4 := by
    have := sigmaPow_four_strictMono.monotone hu3
    have h3 : sigmaPow 3 4 = 121 := by rw [sigmaPow_four]; norm_num
    omega
  have h6 : 1093 ≤ sigmaPow u 6 := by
    have := sigmaPow_six_strictMono.monotone hu3
    have h3 : sigmaPow 3 6 = 1093 := by rw [sigmaPow_six]; norm_num
    omega
  refine ⟨fun h2 => ?_, by omega, by omega⟩
  rw [sigmaPow_two] at h2; nlinarith

private lemma pred31_sound :
    ∀ u, Nat.Prime u → 3 ≤ u →
      (sigmaPow u 2 = 31 → u = 5) ∧ sigmaPow u 4 ≠ 31 ∧ sigmaPow u 6 ≠ 31 := by
  intro u _ hu3
  have h4 : 121 ≤ sigmaPow u 4 := by
    have := sigmaPow_four_strictMono.monotone hu3
    have h3 : sigmaPow 3 4 = 121 := by rw [sigmaPow_four]; norm_num
    omega
  have h6 : 1093 ≤ sigmaPow u 6 := by
    have := sigmaPow_six_strictMono.monotone hu3
    have h3 : sigmaPow 3 6 = 1093 := by rw [sigmaPow_six]; norm_num
    omega
  refine ⟨fun h2 => ?_, by omega, by omega⟩
  rw [sigmaPow_two] at h2; nlinarith

set_option maxRecDepth 2048 in
private lemma oddPrimesList109_complete_nodiv :
    ∀ p ∈ List.range 110, 3 ≤ p →
      (([2, 3, 5, 7].all fun d => d == p || p % d != 0) = true) →
      p ∈ oddPrimesList109 := by
  decide

private lemma oddPrimesList109_complete (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) (h109 : p ≤ 109) :
    p ∈ oddPrimesList109 := by
  refine oddPrimesList109_complete_nodiv p (List.mem_range.mpr (by omega)) h3 ?_
  rw [List.all_eq_true]; intro d hd
  by_cases hdp : d = p
  · simp [hdp]
  · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    right; intro hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · simp at hd
    · exact hdp rfl

private lemma xCandsList109_complete (p : ℕ) (hp : Nat.Prime p) (h19 : 19 ≤ p) (hmod : p % 5 = 4) (h109 : p ≤ 109) :
    p ∈ xCandsList109 := by
  have hm := oddPrimesList109_complete p hp (by omega) h109
  have hfilt : ∀ q ∈ oddPrimesList109, 19 ≤ q → q % 5 = 4 → q ∈ xCandsList109 := by decide
  exact hfilt p hm h19 hmod

/-- Pure-kernel soundness proof for `table246`. -/
theorem table246_sound : Table246Sound table246 where
  hRow := rowLookup246_sound
  hQ := qLookup246_sound
  hPred200 := pred200_sound
  hPred13 := pred13_sound
  hPred31 := pred31_sound
  hOddPrimes_sorted := by decide
  hOddPrimes_complete := oddPrimesList109_complete
  hOddPrimes_ge3 := by decide
  hOddPrimes_le109 := by decide
  hXCands_sorted := by decide
  hXCands_complete := xCandsList109_complete
  hXCands_ge19 := by decide
  hXCands_le109 := by decide

theorem bsplit246_unconditional_b_ge_3 (N : OPN246) : 3 ≤ N.splitRowCount :=
  checkCert246_sound table246_sound bsplit246Cert bsplit246_cert_valid N

end OddPerfect.Paper.BSplit246Final

end
