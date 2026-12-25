module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24

namespace OddPerfect.Paper.BSplit246

/-- Exact mathematical model of a hypothetical `{2, 4, 6}` odd perfect number
`N = Q^α ∏_{p ∈ S \ {Q}} p^{exp p}` with `exp p ∈ {2, 4, 6}` (`p ≠ Q`), `Q ≡ α ≡ 1 (mod 4)`,
abundancy `I(N) = 2`, and exact valuation conservation `σ(N) = 2 N`. -/
structure OPN246 where
  S : Finset ℕ
  Q : ℕ
  exp : ℕ → ℕ
  hQ_mem : Q ∈ S
  hQ_mod4 : Q % 4 = 1
  hS_prime : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p
  hExp_reg : ∀ p ∈ S, p ≠ Q → exp p = 2 ∨ exp p = 4 ∨ exp p = 6
  hExp_Q : exp Q % 4 = 1
  hAbund : (∏ p ∈ S, abundancy p (exp p)) = 2
  hRow_div : ∀ p ∈ S, p ≠ Q → ∀ q, Nat.Prime q → q ∣ sigmaPow p (exp p) → q ∈ S
  hQ_div : ∀ q, Nat.Prime q → 3 ≤ q → q ∣ Q + 1 → q ∈ S
  hCol_budget : ∀ q ∈ S,
    (∑ p ∈ S.erase Q, (sigmaPow p (exp p)).factorization q) + (Q + 1).factorization q ≤ exp q

namespace OPN246

def isPure (N : OPN246) (p : ℕ) : Prop :=
  p ∈ N.S ∧ p ≠ N.Q ∧ Nat.Prime (sigmaPow p (N.exp p))

def isSplit (N : OPN246) (p : ℕ) : Prop :=
  p ∈ N.S ∧ p ≠ N.Q ∧ ¬ Nat.Prime (sigmaPow p (N.exp p))

noncomputable def splitRowCount (N : OPN246) : ℕ := by
  classical exact (N.S.filter (isSplit N)).card

def pureNext (N : OPN246) (p : ℕ) : ℕ := sigmaPow p (N.exp p)

noncomputable def pureSet (N : OPN246) : Finset ℕ := by
  classical exact N.S.filter (isPure N)

noncomputable def heads (N : OPN246) : Finset ℕ := by
  classical exact N.S \ (pureSet N).image (pureNext N)

/-- A `(4, 6)` merger side-leaf: a pure degree-6 row `x` whose prime image `σ(x^6)`
equals the prime image `σ(y^4)` of a pure degree-4 row `y` in `N`. -/
def isSideLeaf (N : OPN246) (x : ℕ) : Prop :=
  isPure N x ∧ N.exp x = 6 ∧ ∃ y, isPure N y ∧ N.exp y = 4 ∧ pureNext N x = pureNext N y

noncomputable def sideLeaves (N : OPN246) : Finset ℕ := by
  classical exact N.S.filter (isSideLeaf N)

noncomputable def spinePureSet (N : OPN246) : Finset ℕ := by
  classical exact pureSet N \ sideLeaves N

noncomputable def spineHeads (N : OPN246) : Finset ℕ := by
  classical exact heads N \ sideLeaves N

lemma sigmaPow_six (p : ℕ) :
    sigmaPow p 6 = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  unfold sigmaPow; simp [Finset.sum_range_succ]; ring

lemma sigmaPow_six_strictMono : StrictMono (fun p : ℕ => sigmaPow p 6) := by
  intro a b hab; dsimp only; rw [sigmaPow_six, sigmaPow_six]
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have h3 : a ^ 3 < b ^ 3 := by nlinarith
  have h4 : a ^ 4 < b ^ 4 := by nlinarith
  have h5 : a ^ 5 < b ^ 5 := Nat.pow_lt_pow_left hab (by decide)
  have h6 : a ^ 6 < b ^ 6 := Nat.pow_lt_pow_left hab (by decide)
  omega

/-- **Zero `(2, 6)` Pure Mergers**: For all `u` and all `v ≥ 3`, `σ(u^2) ≠ σ(v^6)`. -/
theorem sigmaPow_two_ne_six {u v : ℕ} (hv : 3 ≤ v) : sigmaPow u 2 ≠ sigmaPow v 6 := by
  rw [sigmaPow_two, sigmaPow_six]
  intro heq
  by_cases hv6 : v < 6
  · interval_cases v
    · have : (2 * u + 1) ^ 2 = 4369 := by linarith
      rcases le_or_gt (2 * u + 1) 66 with hle | hgt
      · have := Nat.pow_le_pow_left hle 2; omega
      · have := Nat.pow_le_pow_left (by omega : 67 ≤ 2 * u + 1) 2; omega
    · have : (2 * u + 1) ^ 2 = 21841 := by linarith
      rcases le_or_gt (2 * u + 1) 147 with hle | hgt
      · have := Nat.pow_le_pow_left hle 2; omega
      · have := Nat.pow_le_pow_left (by omega : 148 ≤ 2 * u + 1) 2; omega
    · have : (2 * u + 1) ^ 2 = 78121 := by linarith
      rcases le_or_gt (2 * u + 1) 279 with hle | hgt
      · have := Nat.pow_le_pow_left hle 2; omega
      · have := Nat.pow_le_pow_left (by omega : 280 ≤ 2 * u + 1) 2; omega
  · have hv_ge6 : 6 ≤ v := by omega
    have hsq : (8 * u + 4) ^ 2 =
        64 * v ^ 6 + 64 * v ^ 5 + 64 * v ^ 4 + 64 * v ^ 3 + 64 * v ^ 2 + 64 * v + 16 := by
      linarith only [heq]
    have hlo : (8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 2) ^ 2 < (8 * u + 4) ^ 2 := by
      have hexp : (8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 2) ^ 2 =
          64 * v ^ 6 + 64 * v ^ 5 + 64 * v ^ 4 + 56 * v ^ 3 + 25 * v ^ 2 + 12 * v + 4 := by ring
      omega
    have hhi : (8 * u + 4) ^ 2 < (8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 3) ^ 2 := by
      have hexp : (8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 3) ^ 2 =
          64 * v ^ 6 + 64 * v ^ 5 + 64 * v ^ 4 + 72 * v ^ 3 + 33 * v ^ 2 + 18 * v + 9 := by ring
      have hv2 : 36 ≤ v ^ 2 := by nlinarith only [hv_ge6]
      have hdiff : 31 * v ^ 2 + 46 * v + 7 < 8 * v ^ 3 := by nlinarith only [hv_ge6, hv2]
      linarith only [hsq, hexp, hdiff]
    rcases le_or_gt (8 * u + 4) (8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 2) with hle | hgt
    · exact not_lt_of_ge (Nat.pow_le_pow_left hle 2) hlo
    · exact not_lt_of_ge (Nat.pow_le_pow_left (by omega : 8 * v ^ 3 + 4 * v ^ 2 + 3 * v + 3 ≤ 8 * u + 4) 2) hhi

/-- **Mod-5 Side-Leaf Lock**: For EVERY `u : ℕ` and `a ∈ {2, 4, 6}`, `σ(u^a) % 5 ≠ 4`. -/
theorem sigmaPow_mod5_ne_four {u a : ℕ} (ha : a = 2 ∨ a = 4 ∨ a = 6) :
    sigmaPow u a % 5 ≠ 4 := by
  have hr : u % 5 < 5 := Nat.mod_lt u (by decide)
  rcases ha with rfl | rfl | rfl
  · rw [sigmaPow_two]
    have hmod : (u ^ 2 + u + 1) % 5 = ((u % 5) ^ 2 + (u % 5) + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hmod]; generalize u % 5 = r at hr; interval_cases r <;> decide
  · rw [sigmaPow_four]
    have hmod : (u ^ 4 + u ^ 3 + u ^ 2 + u + 1) % 5 =
        ((u % 5) ^ 4 + (u % 5) ^ 3 + (u % 5) ^ 2 + (u % 5) + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hmod]; generalize u % 5 = r at hr; interval_cases r <;> decide
  · rw [sigmaPow_six]
    have hmod : (u ^ 6 + u ^ 5 + u ^ 4 + u ^ 3 + u ^ 2 + u + 1) % 5 =
        ((u % 5) ^ 6 + (u % 5) ^ 5 + (u % 5) ^ 4 + (u % 5) ^ 3 + (u % 5) ^ 2 + (u % 5) + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hmod]; generalize u % 5 = r at hr; interval_cases r <;> decide

private lemma sigmaPow_four_mod5 {y : ℕ} (hpr : Nat.Prime (sigmaPow y 4)) (hy3 : 3 ≤ y) :
    y % 5 ≠ 1 ∧ sigmaPow y 4 % 5 = 1 := by
  have hgt5 : 5 < sigmaPow y 4 := by rw [sigmaPow_four]; nlinarith
  have hndvd5 : ¬ (5 ∣ sigmaPow y 4) := by
    intro hd; rcases hpr.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  have hmod5 : sigmaPow y 4 % 5 ≠ 0 := fun h => hndvd5 (Nat.dvd_of_mod_eq_zero h)
  have hr : y % 5 < 5 := Nat.mod_lt y (by decide)
  rw [sigmaPow_four] at hmod5 ⊢
  have hcongr : (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) % 5 =
      ((y % 5) ^ 4 + (y % 5) ^ 3 + (y % 5) ^ 2 + (y % 5) + 1) % 5 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hcongr] at hmod5 ⊢
  generalize hyr : y % 5 = r at hr hmod5 ⊢
  interval_cases r <;> simp_all

private lemma sigmaPow_six_mod7 {x : ℕ} (hpr : Nat.Prime (sigmaPow x 6)) (hx3 : 3 ≤ x) :
    sigmaPow x 6 % 7 = 1 := by
  have hgt7 : 7 < sigmaPow x 6 := by
    rw [sigmaPow_six]; have := Nat.pow_le_pow_left hx3 6; omega
  have hndvd7 : ¬ (7 ∣ sigmaPow x 6) := by
    intro hd; rcases hpr.eq_one_or_self_of_dvd 7 hd with h | h <;> omega
  have hmod7 : sigmaPow x 6 % 7 ≠ 0 := fun h => hndvd7 (Nat.dvd_of_mod_eq_zero h)
  have hr : x % 7 < 7 := Nat.mod_lt x (by decide)
  rw [sigmaPow_six] at hmod7 ⊢
  have hcongr : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 7 =
      ((x % 7) ^ 6 + (x % 7) ^ 5 + (x % 7) ^ 4 + (x % 7) ^ 3 + (x % 7) ^ 2 + (x % 7) + 1) % 7 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hcongr] at hmod7 ⊢
  generalize hxr : x % 7 = r at hr hmod7 ⊢
  interval_cases r <;> simp_all

/-- **Mod-5 & Mod-7 `(4, 6)` Merger Locks**: Every prime merger `σ(x^6) = σ(y^4)` with odd
primes `x, y ≥ 3` satisfies:
`x % 5 = 4`, `19 ≤ x`, `y % 7 = 6`, `y % 5 ≠ 1`, `13 ≤ y`, and `y ^ 4 < 2 * x ^ 6`! -/
theorem merger_46_locks {x y : ℕ} (hxP : Nat.Prime x) (hyP : Nat.Prime y)
    (hx3 : 3 ≤ x) (hy3 : 3 ≤ y)
    (hpr : Nat.Prime (sigmaPow x 6)) (heq : sigmaPow x 6 = sigmaPow y 4) :
    x % 5 = 4 ∧ 19 ≤ x ∧ y % 7 = 6 ∧ y % 5 ≠ 1 ∧ 13 ≤ y ∧ y ^ 4 < 2 * x ^ 6 := by
  have hpr4 : Nat.Prime (sigmaPow y 4) := heq ▸ hpr
  obtain ⟨hy5ne1, hy4mod5⟩ := sigmaPow_four_mod5 hpr4 hy3
  have hx6mod5 : sigmaPow x 6 % 5 = 1 := heq ▸ hy4mod5
  have hx5 : x % 5 = 4 ∨ x % 5 = 0 := by
    have hr : x % 5 < 5 := Nat.mod_lt x (by decide)
    rw [sigmaPow_six] at hx6mod5
    have hcongr : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 5 =
        ((x % 5) ^ 6 + (x % 5) ^ 5 + (x % 5) ^ 4 + (x % 5) ^ 3 + (x % 5) ^ 2 + (x % 5) + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hcongr] at hx6mod5
    generalize hxr : x % 5 = r at hr hx6mod5 ⊢
    interval_cases r <;> simp_all
  have hx_ne5 : x ≠ 5 := by
    rintro rfl
    have h19531 : sigmaPow y 4 = 19531 := by
      have : sigmaPow 5 6 = 19531 := by rw [sigmaPow_six]; norm_num
      omega
    have hy_lt13 : y < 13 := by
      by_contra hge
      have := sigmaPow_four_strictMono.monotone (show 13 ≤ y by omega)
      have h13 : sigmaPow 13 4 = 30941 := by rw [sigmaPow_four]; norm_num
      omega
    have hy_gt11 : 11 < y := by
      by_contra hle
      have := sigmaPow_four_strictMono.monotone (show y ≤ 11 by omega)
      have h11 : sigmaPow 11 4 = 16105 := by rw [sigmaPow_four]; norm_num
      omega
    have hy12 : y = 12 := by omega
    subst hy12; exact absurd hyP (by decide)
  have hx_mod5 : x % 5 = 4 := by
    rcases hx5 with h4 | h0
    · exact h4
    · exfalso
      have hd : 5 ∣ x := Nat.dvd_of_mod_eq_zero h0
      rcases hxP.eq_one_or_self_of_dvd 5 hd with h | h
      · omega
      · exact hx_ne5 h.symm
  have hx19 : 19 ≤ x := by
    by_contra hlt
    have : x < 19 := by omega
    interval_cases x <;> first | exact absurd hxP (by decide) | omega
  have hy4mod7 : sigmaPow y 4 % 7 = 1 := heq ▸ sigmaPow_six_mod7 hpr hx3
  have hy7 : y % 7 = 6 ∨ y % 7 = 0 := by
    have hr : y % 7 < 7 := Nat.mod_lt y (by decide)
    rw [sigmaPow_four] at hy4mod7
    have hcongr : (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) % 7 =
        ((y % 7) ^ 4 + (y % 7) ^ 3 + (y % 7) ^ 2 + (y % 7) + 1) % 7 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hcongr] at hy4mod7
    generalize hyr : y % 7 = r at hr hy4mod7 ⊢
    interval_cases r <;> simp_all
  have hy_ne7 : y ≠ 7 := by
    rintro rfl
    have h2801 : sigmaPow 7 4 = 2801 := by rw [sigmaPow_four]; norm_num
    have h19 : sigmaPow 19 6 = 49659541 := by rw [sigmaPow_six]; norm_num
    have := sigmaPow_six_strictMono.monotone hx19
    omega
  have hy_mod7 : y % 7 = 6 := by
    rcases hy7 with h6 | h0
    · exact h6
    · exfalso
      have hd : 7 ∣ y := Nat.dvd_of_mod_eq_zero h0
      rcases hyP.eq_one_or_self_of_dvd 7 hd with h | h
      · omega
      · exact hy_ne7 h.symm
  have hy13 : 13 ≤ y := by
    by_contra hlt
    have : y < 13 := by omega
    interval_cases y <;> first | exact absurd hyP (by decide) | omega
  have hlt_pow : y ^ 4 < 2 * x ^ 6 := by
    have h1 : y ^ 4 < sigmaPow y 4 := by rw [sigmaPow_four]; nlinarith
    have h2 : sigmaPow x 6 < 2 * x ^ 6 := by
      rw [sigmaPow_six]
      have hx2 : 19 ^ 2 ≤ x ^ 2 := by nlinarith only [hx19]
      have hx3p : 19 ^ 3 ≤ x ^ 3 := by nlinarith only [hx19, hx2]
      have hx4p : 19 ^ 4 ≤ x ^ 4 := by nlinarith only [hx19, hx3p]
      have hx5p : 19 ^ 5 ≤ x ^ 5 := by nlinarith only [hx19, hx4p]
      nlinarith only [hx19, hx2, hx3p, hx4p, hx5p]
    omega
  exact ⟨hx_mod5, hx19, hy_mod7, hy5ne1, hy13, hlt_pow⟩

/-- Every side-leaf has `x % 5 = 4` and `19 ≤ x`, hence has in-degree `0` (`sideLeaves N ⊆ heads N`)! -/
lemma sideLeaves_subset_heads (N : OPN246) : sideLeaves N ⊆ heads N := by
  classical
  intro x hx
  have hxs := (Finset.mem_filter.mp hx).2
  rcases hxs with ⟨hxP, hx6, y, hyP, hy4, heq⟩
  have hlocks := merger_46_locks (N.hS_prime x hxP.1).1 (N.hS_prime y hyP.1).1
    (N.hS_prime x hxP.1).2 (N.hS_prime y hyP.1).2 (by simpa [hx6] using hxP.2.2)
    (by simpa [pureNext, hx6, hy4] using heq)
  unfold heads; rw [Finset.mem_sdiff]; refine ⟨hxP.1, ?_⟩
  intro himg; rcases Finset.mem_image.mp himg with ⟨u, hu, hu_eq⟩
  have huP := (Finset.mem_filter.mp hu).2
  have hne4 := sigmaPow_mod5_ne_four (u := u) (N.hExp_reg u huP.1 huP.2.1)
  unfold pureNext at hu_eq; rw [hu_eq] at hne4
  exact hne4 hlocks.1

/-- `pureNext N` is injective on `spinePureSet N`! -/
lemma spinePureSet_injOn (N : OPN246) : Set.InjOn (pureNext N) (spinePureSet N : Set ℕ) := by
  classical
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.mem_coe, spinePureSet, Finset.mem_sdiff, pureSet, sideLeaves, Finset.mem_filter] at hp₁ hp₂
  have hP1 := hp₁.1.2; have hP2 := hp₂.1.2
  have hnot1 : ¬ isSideLeaf N p₁ := fun h => hp₁.2 ⟨hP1.1, h⟩
  have hnot2 : ¬ isSideLeaf N p₂ := fun h => hp₂.2 ⟨hP2.1, h⟩
  unfold pureNext at heq
  rcases N.hExp_reg p₁ hP1.1 hP1.2.1 with e1 | e1 | e1 <;>
    rcases N.hExp_reg p₂ hP2.1 hP2.2.1 with e2 | e2 | e2 <;>
    rw [e1, e2] at heq
  · exact sigmaPow_two_strictMono.injective heq
  · exact False.elim (sigmaPow_two_ne_four (N.hS_prime p₂ hP2.1).2 heq)
  · exact False.elim (sigmaPow_two_ne_six (N.hS_prime p₂ hP2.1).2 heq)
  · exact False.elim (sigmaPow_two_ne_four (N.hS_prime p₁ hP1.1).2 heq.symm)
  · exact sigmaPow_four_strictMono.injective heq
  · exact False.elim (hnot2 ⟨hP2, e2, p₁, hP1, e1, by simp [pureNext, e1, e2, heq]⟩)
  · exact False.elim (sigmaPow_two_ne_six (N.hS_prime p₁ hP1.1).2 heq.symm)
  · exact False.elim (hnot1 ⟨hP1, e1, p₂, hP2, e2, by simp [pureNext, e1, e2, heq]⟩)
  · exact sigmaPow_six_strictMono.injective heq

/-- Every side-leaf shares its pure image with a degree-4 spine row, so `(pureSet N).image`
equals `(spinePureSet N).image`! -/
lemma pureSet_image_eq_spinePureSet_image (N : OPN246) :
    (pureSet N).image (pureNext N) = (spinePureSet N).image (pureNext N) := by
  classical
  ext z; simp only [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases hsl : p ∈ sideLeaves N
    · rcases (Finset.mem_filter.mp hsl).2 with ⟨_, _, y, hyP, hy4, heq⟩
      refine ⟨y, ?_, heq.symm⟩
      simp only [spinePureSet, Finset.mem_sdiff, pureSet, sideLeaves, Finset.mem_filter]
      refine ⟨⟨hyP.1, hyP⟩, fun h => ?_⟩
      have := h.2.2.1; omega
    · exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, hsl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (Finset.mem_sdiff.mp hp).1, rfl⟩

lemma pureNext_mem_and_gt (N : OPN246) {p : ℕ} (hp : isPure N p) :
    pureNext N p ∈ N.S ∧ p ^ 2 + p + 1 ≤ pureNext N p := by
  refine ⟨N.hRow_div p hp.1 hp.2.1 _ hp.2.2 dvd_rfl, ?_⟩
  unfold pureNext
  rcases N.hExp_reg p hp.1 hp.2.1 with h2 | h4 | h6
  · rw [h2, sigmaPow_two]
  · rw [h4, sigmaPow_four]; nlinarith
  · rw [h6, sigmaPow_six]
    have hp3 := (N.hS_prime p hp.1).2
    have h2 : p ^ 2 ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    omega

/-- **Exact 10-Line Caterpillar Spine-Head Bijection (`Theorem B-246-CATERPILLAR`)**:
`(spineHeads N).card = N.splitRowCount + 1` (zero path-walking)! -/
theorem spineHeads_card_eq_splits_add_one (N : OPN246) :
    (spineHeads N).card = N.splitRowCount + 1 := by
  classical
  have hSL_sub_P : sideLeaves N ⊆ pureSet N := by
    intro x hx; have := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨this.1.1, this.1⟩
  have hPsub : pureSet N ⊆ N.S := Finset.filter_subset _ _
  have hIsub : (pureSet N).image (pureNext N) ⊆ N.S := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (pureNext_mem_and_gt N (Finset.mem_filter.mp hp).2).1
  have himg_card : ((pureSet N).image (pureNext N)).card = (pureSet N).card - (sideLeaves N).card := by
    rw [pureSet_image_eq_spinePureSet_image, Finset.card_image_of_injOn (spinePureSet_injOn N)]
    exact Finset.card_sdiff_of_subset hSL_sub_P
  have hheads : (heads N).card = N.S.card - ((pureSet N).card - (sideLeaves N).card) := by
    unfold heads; rw [Finset.card_sdiff_of_subset hIsub, himg_card]
  have hspine : (spineHeads N).card = (heads N).card - (sideLeaves N).card := by
    unfold spineHeads; exact Finset.card_sdiff_of_subset (sideLeaves_subset_heads N)
  have hcard_le : (sideLeaves N).card ≤ (pureSet N).card := Finset.card_le_card hSL_sub_P
  have hP_le_S : (pureSet N).card ≤ N.S.card := Finset.card_le_card hPsub
  have hsinks_eq : N.S \ pureSet N = insert N.Q (N.S.filter (isSplit N)) := by
    ext p; simp only [Finset.mem_sdiff, pureSet, Finset.mem_filter, Finset.mem_insert, isPure, isSplit]
    constructor
    · rintro ⟨hpS, hnp⟩
      by_cases hQ : p = N.Q
      · exact Or.inl hQ
      · exact Or.inr ⟨hpS, hpS, hQ, fun hpr => hnp ⟨hpS, hpS, hQ, hpr⟩⟩
    · rintro (rfl | ⟨hpS, _, hQ, hnp⟩)
      · exact ⟨N.hQ_mem, fun h => h.2.2.1 rfl⟩
      · exact ⟨hpS, fun h => hnp h.2.2.2⟩
  have hQ_not_split : N.Q ∉ N.S.filter (isSplit N) := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
  have hsinks_card : (N.S \ pureSet N).card = N.splitRowCount + 1 := by
    rw [hsinks_eq, Finset.card_insert_of_notMem hQ_not_split]; rfl
  rw [Finset.card_sdiff_of_subset hPsub] at hsinks_card
  omega

/-- Pure-chain abundancy ceiling for `OPN246` (identical to `BSplit24.OPN24.chain_prod_le_pathUB`!). -/
theorem chain_prod_le_pathUB_246 (N : OPN246) (k : ℕ) (v : ℕ → ℕ)
    (hv_mem : ∀ i < k, v i ∈ N.S)
    (hv_step : ∀ i, i + 1 < k → isPure N (v i) ∧ v (i + 1) = pureNext N (v i)) :
    k = 0 ∨ ∏ i ∈ Finset.range k, abundancy (v i) (N.exp (v i)) ≤ pathUB (v 0) := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    have hv0_ge3 : 3 ≤ v 0 := (N.hS_prime (v 0) (hv_mem 0 (Nat.zero_lt_succ k))).2
    rw [Finset.prod_range_succ']
    have hhead : abundancy (v 0) (N.exp (v 0)) ≤ (v 0 : ℚ) / ((v 0 : ℚ) - 1) :=
      le_of_lt (abundancy_lt_div_sub_one (v 0) (N.exp (v 0)) (by omega))
    have hhead_nn : 0 ≤ abundancy (v 0) (N.exp (v 0)) :=
      le_trans zero_le_one (abundancy_ge_one (v 0) (N.exp (v 0)) (by omega))
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      unfold pathUB
      have hpQ : (3 : ℚ) ≤ v 0 := by exact_mod_cast hv0_ge3
      have hfac : (1 : ℚ) ≤ ((v 0 : ℚ) ^ 2 + v 0) / ((v 0 : ℚ) ^ 2 + v 0 - 1) := by
        rw [le_div_iff₀ (by nlinarith only [hpQ])]; linarith only [hpQ]
      have h0nn : 0 ≤ (v 0 : ℚ) / ((v 0 : ℚ) - 1) :=
        div_nonneg (by linarith only [hpQ]) (by linarith only [hpQ])
      nlinarith only [hhead, hfac, h0nn]
    | succ m =>
      let w : ℕ → ℚ := fun i =>
        if i ≤ m then (v (i + 1) : ℚ)
        else ((v (m + 1) : ℚ)) ^ (2 ^ (i - m))
      have hw_eq : ∀ i ∈ Finset.range (m + 1), w i = (v (i + 1) : ℚ) := by
        intro i hi; have : i ≤ m := by rw [Finset.mem_range] at hi; omega
        simp [w, this]
      have hw0 : ((v 0 : ℚ) ^ 2 + v 0 + 1) ≤ w 0 := by
        have hstep0 := hv_step 0 (by omega)
        have hgt := (pureNext_mem_and_gt N hstep0.1).2
        rw [← hstep0.2] at hgt
        simp only [w, Nat.zero_le, ↓reduceIte, zero_add]
        exact_mod_cast hgt
      have hw_sq : ∀ i, (w i) ^ 2 ≤ w (i + 1) := by
        intro i
        by_cases hi : i + 1 ≤ m
        · have hi0 : i ≤ m := by omega
          simp only [w, hi0, hi, ↓reduceIte]
          have hst := hv_step (i + 1) (by omega)
          have hgt := (pureNext_mem_and_gt N hst.1).2
          have hgt' : v (i + 1) ^ 2 + v (i + 1) + 1 ≤ v (i + 2) := by
            have heq2 : v (i + 2) = N.pureNext (v (i + 1)) := hst.2
            omega
          have hle : (v (i + 1)) ^ 2 ≤ v (i + 2) := by omega
          exact_mod_cast hle
        · by_cases hi0 : i ≤ m
          · have him : i = m := by omega
            simp only [w, him, le_refl, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            norm_num
          · simp only [w, hi0, hi, ↓reduceIte]
            rw [← pow_mul, show 2 ^ (i - m) * 2 = 2 ^ (i + 1 - m) by
              rw [show i + 1 - m = (i - m) + 1 by omega, pow_succ]]
      have htail_each :
          ∏ i ∈ Finset.range (m + 1), abundancy (v (i + 1)) (N.exp (v (i + 1))) ≤
            ∏ i ∈ Finset.range (m + 1), (w i / (w i - 1)) := by
        have hstep_le : ∀ n ≤ m + 1,
            ∏ i ∈ Finset.range n, abundancy (v (i + 1)) (N.exp (v (i + 1))) ≤
              ∏ i ∈ Finset.range n, (w i / (w i - 1)) := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hle_prev := ih (by omega)
            have hi_mem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
            have hp3 := (N.hS_prime (v (n + 1)) (hv_mem (n + 1) (by omega))).2
            have h1 : abundancy (v (n + 1)) (N.exp (v (n + 1))) ≤ w n / (w n - 1) := by
              rw [hw_eq n hi_mem]
              exact le_of_lt (abundancy_lt_div_sub_one _ _ (by omega))
            have hnn_a : 0 ≤ abundancy (v (n + 1)) (N.exp (v (n + 1))) :=
              le_trans zero_le_one (abundancy_ge_one _ _ (by omega))
            have hnn_w : 0 ≤ ∏ i ∈ Finset.range n, (w i / (w i - 1)) :=
              Finset.prod_nonneg fun i hi => by
                have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)
                have hp3' := (N.hS_prime (v (i + 1)) (hv_mem (i + 1) (by rw [Finset.mem_range] at hi; omega))).2
                rw [hw_eq i hi']
                have hq : (3 : ℚ) ≤ v (i + 1) := by exact_mod_cast hp3'
                exact div_nonneg (by linarith only [hq]) (by linarith only [hq])
            exact mul_le_mul hle_prev h1 hnn_a hnn_w
        exact hstep_le (m + 1) le_rfl
      have hpQ : (3 : ℚ) ≤ v 0 := by exact_mod_cast hv0_ge3
      have htail_sq := superquad_tail_prod_bound (m + 1) ((v 0 : ℚ) ^ 2 + v 0 + 1) w
        (by nlinarith only [hpQ]) hw0 hw_sq
      have htail := le_trans htail_each htail_sq
      have htail_nn : 0 ≤ ∏ i ∈ Finset.range (m + 1), abundancy (v (i + 1)) (N.exp (v (i + 1))) :=
        Finset.prod_nonneg fun i hi => le_trans zero_le_one (abundancy_ge_one _ _ (by
          have := (N.hS_prime (v (i + 1)) (hv_mem (i + 1) (by rw [Finset.mem_range] at hi; omega))).2; omega))
      have hrat_eq : (((v 0 : ℚ) ^ 2 + v 0 + 1) - 1) / (((v 0 : ℚ) ^ 2 + v 0 + 1) - 2) =
          ((v 0 : ℚ) ^ 2 + v 0) / ((v 0 : ℚ) ^ 2 + v 0 - 1) := by ring
      rw [hrat_eq] at htail
      unfold pathUB
      have hprod_mul := mul_le_mul htail hhead hhead_nn
        (div_nonneg (by nlinarith only [hpQ]) (by nlinarith only [hpQ]))
      linarith only [hprod_mul]

/-- **Super-Quadratic Side-Leaf Step**: If `x₁` merges into `y₁` (`σ(x₁^6) = σ(y₁^4)`) and `x₂`
merges into a strictly later spine vertex `y₂` (`σ(y₁^4) < y₂` or `σ(y₁^4) ≤ y₂`), then
`x₁ ^ 2 < x₂`! Specifically: `y₂ ≥ σ(x₁^6) > x₁^6`, so `2 * x₂^6 > y₂^4 > x₁^24 ≥ 2 * (x₁^2)^6`! -/
theorem sideLeaf_next_gt_sq {x₁ x₂ y₂ : ℕ}
    (hx₁ : 19 ≤ x₁) (hy₂_ge : sigmaPow x₁ 6 ≤ y₂) (hlt : y₂ ^ 4 < 2 * x₂ ^ 6) :
    x₁ ^ 2 < x₂ := by
  by_contra hle
  have hle' : x₂ ≤ x₁ ^ 2 := by omega
  have hx1_pow : x₁ ^ 6 < sigmaPow x₁ 6 := by rw [sigmaPow_six]; omega
  have hy2_gt : x₁ ^ 6 < y₂ := by omega
  have h1 : (x₁ ^ 6) ^ 4 < y₂ ^ 4 := Nat.pow_lt_pow_left hy2_gt (by decide)
  have h2 : x₂ ^ 6 ≤ (x₁ ^ 2) ^ 6 := Nat.pow_le_pow_left hle' 6
  have h3 : (x₁ ^ 2) ^ 6 = x₁ ^ 12 := by ring
  have h4 : (x₁ ^ 6) ^ 4 = x₁ ^ 24 := by ring
  have h5 : 2 * x₁ ^ 12 ≤ x₁ ^ 24 := by
    have hpow : 2 ≤ x₁ ^ 12 := by
      have : 19 ≤ x₁ ^ 12 := le_trans hx₁ (Nat.le_self_pow (by decide) x₁)
      omega
    calc 2 * x₁ ^ 12 ≤ x₁ ^ 12 * x₁ ^ 12 := Nat.mul_le_mul_right _ hpow
      _ = x₁ ^ 24 := by ring
  omega

/-- **Super-Quadratic Side-Leaf Tower Abundancy Ceiling**: Any strictly increasing sequence
of side-leaves `x 0, …, x (k-1)` with `19 ≤ x_lb ≤ x 0` and `(x i)^2 ≤ x (i + 1)` has
abundancy product `≤ (x_lb - 1) / (x_lb - 2)`! -/
theorem sideLeaves_chain_prod_le (N : OPN246) (k x_lb : ℕ) (x : ℕ → ℕ)
    (hxlb : 19 ≤ x_lb) (hx0 : x_lb ≤ x 0)
    (hx_mem : ∀ i < k, x i ∈ N.S)
    (hx_sq : ∀ i, i + 1 < k → (x i) ^ 2 ≤ x (i + 1)) :
    ∏ i ∈ Finset.range k, abundancy (x i) (N.exp (x i)) ≤
      ((x_lb : ℚ) - 1) / ((x_lb : ℚ) - 2) := by
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have hq : (19 : ℚ) ≤ x_lb := by exact_mod_cast hxlb
    rw [le_div_iff₀ (by linarith only [hq])]; linarith only [hq]
  | succ m =>
    let w : ℕ → ℚ := fun i =>
      if i ≤ m then (x i : ℚ) else ((x m : ℚ)) ^ (2 ^ (i - m))
    have hw_eq : ∀ i ∈ Finset.range (m + 1), w i = (x i : ℚ) := fun i hi => by
      have : i ≤ m := by rw [Finset.mem_range] at hi; omega
      simp [w, this]
    have hw0 : (x_lb : ℚ) ≤ w 0 := by
      simp only [w, Nat.zero_le, ↓reduceIte]; exact_mod_cast hx0
    have hw_sq : ∀ i, (w i) ^ 2 ≤ w (i + 1) := by
      intro i
      by_cases hi : i + 1 ≤ m
      · have hi0 : i ≤ m := by omega
        simp only [w, hi0, hi, ↓reduceIte]
        exact_mod_cast hx_sq i (by omega)
      · by_cases hi0 : i ≤ m
        · have him : i = m := by omega
          simp only [w, him, le_refl, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          norm_num
        · simp only [w, hi0, hi, ↓reduceIte]
          rw [← pow_mul, show 2 ^ (i - m) * 2 = 2 ^ (i + 1 - m) by
            rw [show i + 1 - m = (i - m) + 1 by omega, pow_succ]]
    have heach : ∏ i ∈ Finset.range (m + 1), abundancy (x i) (N.exp (x i)) ≤
        ∏ i ∈ Finset.range (m + 1), (w i / (w i - 1)) := by
      have hstep_le : ∀ n ≤ m + 1,
          ∏ i ∈ Finset.range n, abundancy (x i) (N.exp (x i)) ≤
            ∏ i ∈ Finset.range n, (w i / (w i - 1)) := by
        intro n hn; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hle_prev := ih (by omega)
          have hi_mem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          have hp3 := (N.hS_prime (x n) (hx_mem n (by omega))).2
          have h1 : abundancy (x n) (N.exp (x n)) ≤ w n / (w n - 1) := by
            rw [hw_eq n hi_mem]
            exact le_of_lt (abundancy_lt_div_sub_one _ _ (by omega))
          have hnn_a : 0 ≤ abundancy (x n) (N.exp (x n)) :=
            le_trans zero_le_one (abundancy_ge_one _ _ (by omega))
          have hnn_w : 0 ≤ ∏ i ∈ Finset.range n, (w i / (w i - 1)) :=
            Finset.prod_nonneg fun i hi => by
              have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)
              have hp3' := (N.hS_prime (x i) (hx_mem i (by rw [Finset.mem_range] at hi; omega))).2
              rw [hw_eq i hi']
              have hq : (3 : ℚ) ≤ x i := by exact_mod_cast hp3'
              exact div_nonneg (by linarith only [hq]) (by linarith only [hq])
          exact mul_le_mul hle_prev h1 hnn_a hnn_w
      exact hstep_le (m + 1) le_rfl
    have hq : (19 : ℚ) ≤ x_lb := by exact_mod_cast hxlb
    exact le_trans heach (superquad_tail_prod_bound (m + 1) (x_lb : ℚ) w (by linarith only [hq]) hw0 hw_sq)

end OPN246
end OddPerfect.Paper.BSplit246

end
