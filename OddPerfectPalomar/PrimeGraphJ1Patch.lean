module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public section

/-!
# Prime-Graph Page 6 `j = 1` Patch & Page 3 Padé Divisibility / Positivity Kernel

Self-contained, pure-kernel Lean 4 formalization (`ℕ`/`ℤ`/`CommRing`/`ℤ[X]`, zero `Real`,
100% kernel-checked):

1. **Page 6 Line 168 `j = 1` Gap Patch (`prime_graph_page6_j1_impossible`, `_modEq`)**:
   Kills the omitted `j = 1` branch of the split at `t` in `Prime-graph.tex` p. 6 L168
   for **arbitrary** `r = h_{tb} ≥ 0` (removing all assumptions on `h_{tb}`, `a_b`, and `g`!):
   from `G_v(z) = v * t`, `z * b ^ r ≡ 1 + t [MOD t ^ 2]`, `v ∣ n_b`, `b ^ n_b ≡ 1 [MOD t ^ 2]`,
   and `¬ t ∣ n_b` (`v ≥ 5`, `z ≥ 3`, `t` prime), derives `t ∣ z - 2`, contradicting `0 < z - 2 < z < t`.
2. **Page 3 Padé Rational-Identity Numerators (`pade1_dvd_cube`, `pade2_dvd_fifth`, `pade1_poly_dvd_cube`, `pade2_poly_dvd_fifth`)**:
   Proves `x ^ 3 ∣ P_1(x) ^ d - (1 - x) ^ 2 * Q_1(x) ^ d` and
   `x ^ 5 ∣ P_2(x) ^ d - (1 - x) ^ 2 * Q_2(x) ^ d` for **all** `d ≥ 1` over **any `CommRing R`**
   (instantiated explicitly for `Polynomial ℤ` at `Polynomial.X` with zero division!).
3. **Page 3 Positivity & Ordering (`padeQ1_pos`, `padeP1_gt_Q1`, `padeQ2_pos`, `padeP2_gt_Q2`)**:
   Exact sum-of-positive-terms proof of `Q_2(2 * (d + 2) + t) > 0` for all `d ≥ 5, t ≥ 0`
   and `P_j(x) > Q_j(x) > 0` for `x > 2 * (d + 2)`.
-/

open scoped BigOperators

namespace OddPerfect.Paper.PrimeGraphPatch

/-! ## Section 1: Assumption-Free Mod-`t²` Patch Killing the `j = 1` Branch (Page 6 L168) -/

private lemma geom_sum_mul_sub_one {R : Type*} [CommRing R] (z : R) (v : ℕ) :
    (z - 1) * ∑ i ∈ Finset.range v, z ^ i = z ^ v - 1 := by
  induction v with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma geom_sum_gt_mul (v z : ℕ) (hv : 5 ≤ v) (hz : 3 ≤ z) :
    v * z < ∑ i ∈ Finset.range v, z ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  have hpow : (k + 5) * z < z ^ (k + 4) := by
    induction k with
    | zero =>
      have hz2 : 9 ≤ z * z := Nat.mul_le_mul hz hz
      have hz3 : 27 ≤ z * (z * z) := Nat.mul_le_mul hz hz2
      have hz4 : 27 * z ≤ z * (z * z) * z := Nat.mul_le_mul_right z hz3
      have hring : z ^ (0 + 4) = z * (z * z) * z := by ring
      change 5 * z < z ^ (0 + 4)
      omega
    | succ k ih =>
      have hle : z ≤ (k + 5) * z := Nat.le_mul_of_pos_left z (by omega)
      have hadd : (k + 1 + 5) * z = (k + 5) * z + z := by ring
      have h2 : 3 * z ^ (k + 4) ≤ z * z ^ (k + 4) := Nat.mul_le_mul_right _ hz
      have h3 : z ^ (k + 1 + 4) = z * z ^ (k + 4) := by ring
      omega
  rw [Finset.sum_range_succ]
  omega

private lemma one_add_mul_pow_sub_dvd_sq (c t : ℤ) (k : ℕ) :
    t ^ 2 ∣ (1 + c * t) ^ k - (1 + (k : ℤ) * c * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (1 + c * t) + (k : ℤ) * c ^ 2, ?_⟩
    push_cast; linear_combination (1 + c * t) * hq

private lemma dvd_pow_sub_one {a m : ℤ} (h : m ∣ a - 1) (r : ℕ) : m ∣ a ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨q1, hq1⟩ := h; obtain ⟨q2, hq2⟩ := ih
    refine ⟨a * q2 + q1, by linear_combination a * hq2 + hq1⟩

private lemma dvd_pow_sub_pow {a b m : ℤ} (h : m ∣ a - b) (k : ℕ) : m ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q1, hq1⟩ := h; obtain ⟨q2, hq2⟩ := ih
    refine ⟨a * q2 + b ^ k * q1, by linear_combination a * hq2 + b ^ k * hq1⟩

private lemma natModEq_to_intDvd {a c m : ℕ} (h : a ≡ c [MOD m]) :
    (m : ℤ) ∣ (a : ℤ) - (c : ℤ) := by
  refine ⟨(a / m : ℤ) - (c / m : ℤ), ?_⟩
  have ha : (m : ℤ) * (a / m : ℤ) + (a % m : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a m
  have hc : (m : ℤ) * (c / m : ℤ) + (c % m : ℤ) = (c : ℤ) := by exact_mod_cast Nat.div_add_mod c m
  have hm : (a % m : ℤ) = (c % m : ℤ) := by exact_mod_cast h
  linear_combination -ha + hc + hm

theorem lr_predecessor_obstruction {w n L b D : ℕ} {Z x C : ℤ}
    (hw : Nat.Prime w) (hn : ¬ w ∣ n)
    (hZ : (w : ℤ) ^ 2 ∣ Z ^ n - 1)
    (hx : x ^ L = 1 + C * (w : ℤ))
    (hS : (w : ℤ) ^ 2 ∣ Z * x ^ b - (1 + (w : ℤ)))
    (hD : (D : ℤ) = (b : ℤ) * C - (L : ℤ))
    (hpos : 0 < D) (hsmall : D < w) : False := by
  have ha := dvd_pow_sub_pow hS (n * L)
  have hb : (w : ℤ) ^ 2 ∣ (1 + (w : ℤ)) ^ (n * L) -
      (1 + ((n * L : ℕ) : ℤ) * (w : ℤ)) := by
    simpa only [one_mul, mul_one] using one_add_mul_pow_sub_dvd_sq 1 (w : ℤ) (n * L)
  have hc : (w : ℤ) ^ 2 ∣ (x ^ L) ^ (b * n) -
      (1 + ((b * n : ℕ) : ℤ) * C * (w : ℤ)) := by
    rw [hx]
    exact one_add_mul_pow_sub_dvd_sq _ _ _
  have hd := dvd_pow_sub_one hZ L
  have hp : (Z * x ^ b) ^ (n * L) = (Z ^ n) ^ L * (x ^ L) ^ (b * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show b * (n * L) = L * (b * n) by ring]
  rw [hp] at ha
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  obtain ⟨m, hm⟩ := hd
  have hmul : ((n * D : ℕ) : ℤ) * (w : ℤ) =
      ((w : ℤ) * (i + j - k - (x ^ L) ^ (b * n) * m)) * (w : ℤ) := by
    push_cast at hj hk ⊢
    rw [hD]
    linear_combination hi + hj - hk - (x ^ L) ^ (b * n) * hm
  have hwdiv : (w : ℤ) ∣ ((n * D : ℕ) : ℤ) :=
    ⟨_, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hw.ne_zero) hmul⟩
  have hwD := (hw.dvd_mul.mp (Int.natCast_dvd_natCast.mp hwdiv)).resolve_left hn
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd hpos hwD)

/-- **Page 6 Line 168 `j = 1` Patch (Divisibility Form)**: Kills `j = 1` for arbitrary `r = h_{tb} ≥ 0`. -/
theorem prime_graph_page6_j1_impossible {v z t b n_b r : ℕ}
    (hv : 5 ≤ v) (hz : 3 ≤ z) (htP : Nat.Prime t)
    (hGv : ∑ i ∈ Finset.range v, z ^ i = v * t)
    (hSt : (t ^ 2 : ℤ) ∣ (z : ℤ) * (b : ℤ) ^ r - (1 + (t : ℤ)))
    (hvb : v ∣ n_b)
    (hb : (t ^ 2 : ℤ) ∣ (b : ℤ) ^ n_b - 1)
    (hndvd : ¬ t ∣ n_b) : False := by
  have hzt : z < t := Nat.lt_of_mul_lt_mul_left (hGv ▸ geom_sum_gt_mul v z hv hz)
  obtain ⟨m, rfl⟩ := hvb
  have hGvZ : ∑ i ∈ Finset.range v, (z : ℤ) ^ i = (v : ℤ) * (t : ℤ) := by exact_mod_cast hGv
  have hzv : (z : ℤ) ^ v = 1 + ((v : ℤ) * ((z : ℤ) - 1)) * (t : ℤ) := by
    have hg := geom_sum_mul_sub_one (z : ℤ) v; rw [hGvZ] at hg; linear_combination -hg
  have hzm : (t ^ 2 : ℤ) ∣ ((z : ℤ) ^ v) ^ m - (1 + (m : ℤ) * ((v : ℤ) * ((z : ℤ) - 1)) * (t : ℤ)) := by
    rw [hzv]; exact one_add_mul_pow_sub_dvd_sq _ _ m
  have hbr : (t ^ 2 : ℤ) ∣ ((b : ℤ) ^ (v * m)) ^ r - 1 := dvd_pow_sub_one hb r
  have hSt_pow : (t ^ 2 : ℤ) ∣ ((z : ℤ) * (b : ℤ) ^ r) ^ (v * m) - (1 + (t : ℤ)) ^ (v * m) :=
    dvd_pow_sub_pow hSt (v * m)
  have h1t_pow : (t ^ 2 : ℤ) ∣ (1 + (t : ℤ)) ^ (v * m) - (1 + ((v * m : ℕ) : ℤ) * (t : ℤ)) := by
    simpa [one_mul] using one_add_mul_pow_sub_dvd_sq 1 (t : ℤ) (v * m)
  obtain ⟨q1, hq1⟩ := hzm; obtain ⟨q2, hq2⟩ := hbr
  obtain ⟨q3, hq3⟩ := hSt_pow; obtain ⟨q4, hq4⟩ := h1t_pow
  rw [← pow_mul] at hq1
  have hpow_eq : ((z : ℤ) * (b : ℤ) ^ r) ^ (v * m) = (z : ℤ) ^ (v * m) * ((b : ℤ) ^ (v * m)) ^ r := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r (v * m)]
  rw [hpow_eq] at hq3
  have hfinal : (t ^ 2 : ℤ) ∣ ((v * m : ℕ) : ℤ) * ((z : ℤ) - 2) * (t : ℤ) := by
    refine ⟨q3 + q4 - q1 - (z : ℤ) ^ (v * m) * q2, ?_⟩
    push_cast at hq4 ⊢; linear_combination hq3 + hq4 - hq1 - (z : ℤ) ^ (v * m) * hq2
  obtain ⟨k, hk⟩ := hfinal
  have ht_dvdZ : (t : ℤ) ∣ ((v * m * (z - 2) : ℕ) : ℤ) := by
    refine ⟨k, ?_⟩
    have hsub : ((z - 2 : ℕ) : ℤ) = (z : ℤ) - 2 := Nat.cast_sub (by omega)
    have hmul : ((v * m * (z - 2) : ℕ) : ℤ) * (t : ℤ) = ((t : ℤ) * k) * (t : ℤ) := by
      push_cast at hk ⊢; rw [hsub]; linear_combination hk
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr htP.ne_zero) hmul
  have ht_dvd : t ∣ (v * m) * (z - 2) := Int.natCast_dvd_natCast.mp ht_dvdZ
  rcases htP.dvd_mul.mp ht_dvd with hvm | hz2
  · exact hndvd hvm
  · have hle := Nat.le_of_dvd (by omega) hz2; omega

/-- **Page 6 Line 168 `j = 1` Patch (`Nat.ModEq` Form)**. -/
theorem prime_graph_page6_j1_impossible_modEq {v z t b n_b r : ℕ}
    (hv : 5 ≤ v) (hz : 3 ≤ z) (htP : Nat.Prime t)
    (hGv : ∑ i ∈ Finset.range v, z ^ i = v * t)
    (hSt : z * b ^ r ≡ 1 + t [MOD t ^ 2])
    (hvb : v ∣ n_b)
    (hb : b ^ n_b ≡ 1 [MOD t ^ 2])
    (hndvd : ¬ t ∣ n_b) : False :=
  prime_graph_page6_j1_impossible hv hz htP hGv
    (by simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using natModEq_to_intDvd hSt)
    hvb (by simpa [Nat.cast_pow] using natModEq_to_intDvd hb) hndvd

/-! ## Section 2: Page 3 Padé Rational-Identity Numerators over Any `CommRing R` and `ℤ[X]` -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * Nat.choose (n + 3) 2 = (n + 3) * (n + 2) := two_mul_choose_two (n + 1)
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 6 * Nat.choose (n + 3) 2 = 3 * (2 * Nat.choose (n + 3) 2) by ring, h2]
    ring

private lemma twentyfour_mul_choose_four (n : ℕ) :
    24 * Nat.choose (n + 4) 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h3 : 6 * Nat.choose (n + 4) 3 = (n + 4) * (n + 3) * (n + 2) := six_mul_choose_three (n + 1)
    rw [Nat.choose_succ_succ, mul_add, ih,
      show 24 * Nat.choose (n + 4) 3 = 4 * (6 * Nat.choose (n + 4) 3) by ring, h3]
    ring

private def trunc3 {R : Type*} [CommRing R] (a b x : R) (m : ℕ) : R :=
  a ^ m * (a ^ 2 + ((m + 2 : ℕ) : R) * a * b * x + ((Nat.choose (m + 2) 2 : ℕ) : R) * b ^ 2 * x ^ 2)

private lemma trunc3_dvd {R : Type*} [CommRing R] (a b x : R) (m : ℕ) :
    x ^ 3 ∣ (a + b * x) ^ (m + 2) - trunc3 a b x m := by
  induction m with
  | zero =>
    have h2 : Nat.choose 2 2 = 1 := by decide
    refine ⟨0, ?_⟩
    simp only [trunc3, zero_add, h2]; push_cast; ring
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hc2 : ((Nat.choose (m + 1 + 2) 2 : ℕ) : R) =
        ((Nat.choose (m + 2) 2 : ℕ) : R) + ((m + 2 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    refine ⟨(a + b * x) * q + a ^ m * (b ^ 3 * ((Nat.choose (m + 2) 2 : ℕ) : R)), ?_⟩
    simp only [trunc3] at hq ⊢; rw [hc2, show m + 1 + 2 = (m + 2) + 1 by omega,
      pow_succ (a + b * x), pow_succ a]
    push_cast at hq ⊢; linear_combination (a + b * x) * hq

private def trunc5 {R : Type*} [CommRing R] (a b c x : R) (m : ℕ) : R :=
  a ^ m * (a ^ 4 + ((m + 4 : ℕ) : R) * a ^ 3 * b * x
    + (((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * b ^ 2 + ((m + 4 : ℕ) : R) * a ^ 3 * c) * x ^ 2
    + (((Nat.choose (m + 4) 3 : ℕ) : R) * a * b ^ 3 + 2 * ((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * b * c) * x ^ 3
    + (((Nat.choose (m + 4) 4 : ℕ) : R) * b ^ 4 + 3 * ((Nat.choose (m + 4) 3 : ℕ) : R) * a * b ^ 2 * c
        + ((Nat.choose (m + 4) 2 : ℕ) : R) * a ^ 2 * c ^ 2) * x ^ 4)

private lemma trunc5_dvd {R : Type*} [CommRing R] (a b c x : R) (m : ℕ) :
    x ^ 5 ∣ (a + b * x + c * x ^ 2) ^ (m + 4) - trunc5 a b c x m := by
  induction m with
  | zero =>
    have h2 : Nat.choose 4 2 = 6 := by decide
    have h3 : Nat.choose 4 3 = 4 := by decide
    have h4 : Nat.choose 4 4 = 1 := by decide
    refine ⟨c ^ 4 * x ^ 3 + 4 * b * c ^ 3 * x ^ 2 + 6 * b ^ 2 * c ^ 2 * x + 4 * b ^ 3 * c
      + 4 * a * c ^ 3 * x + 12 * a * b * c ^ 2, ?_⟩
    simp only [trunc5, zero_add, h2, h3, h4]; push_cast; ring
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hc2 : ((Nat.choose (m + 1 + 4) 2 : ℕ) : R) =
        ((Nat.choose (m + 4) 2 : ℕ) : R) + ((m + 4 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm])
    have hc3 : ((Nat.choose (m + 1 + 4) 3 : ℕ) : R) =
        ((Nat.choose (m + 4) 3 : ℕ) : R) + ((Nat.choose (m + 4) 2 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, add_comm])
    have hc4 : ((Nat.choose (m + 1 + 4) 4 : ℕ) : R) =
        ((Nat.choose (m + 4) 4 : ℕ) : R) + ((Nat.choose (m + 4) 3 : ℕ) : R) := by
      rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.choose_succ_succ, add_comm])
    refine ⟨(a + b * x + c * x ^ 2) * q + a ^ m * (b ^ 4 * c * x * ((Nat.choose (m + 4) 4 : ℕ) : R)
      + b ^ 5 * ((Nat.choose (m + 4) 4 : ℕ) : R) + 3 * a * b ^ 2 * c ^ 2 * x * ((Nat.choose (m + 4) 3 : ℕ) : R)
      + 4 * a * b ^ 3 * c * ((Nat.choose (m + 4) 3 : ℕ) : R) + a ^ 2 * c ^ 3 * x * ((Nat.choose (m + 4) 2 : ℕ) : R)
      + 3 * a ^ 2 * b * c ^ 2 * ((Nat.choose (m + 4) 2 : ℕ) : R)), ?_⟩
    simp only [trunc5] at hq ⊢; rw [hc2, hc3, hc4, show m + 1 + 4 = (m + 4) + 1 by omega,
      pow_succ (a + b * x + c * x ^ 2), pow_succ a]
    push_cast at hq ⊢; linear_combination (a + b * x + c * x ^ 2) * hq

/-- **Page 3 Padé `j = 1` Divisibility (`P_1^d - (1 - x)^2 Q_1^d ≡ 0 mod x^3`) over any `CommRing R`**. -/
theorem pade1_dvd_cube {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (x : R) :
    x ^ 3 ∣ ((d + 2 : R) * x - 2 * d) ^ d - (1 - x) ^ 2 * ((d - 2 : R) * x - 2 * d) ^ d := by
  match d with
  | 0 => omega
  | 1 => refine ⟨1, by push_cast; ring⟩
  | m + 2 =>
    set D : R := ((m + 2 : ℕ) : R) with hD_def
    set C2 : R := ((Nat.choose (m + 2) 2 : ℕ) : R) with hC2_def
    have hP : x ^ 3 ∣ ((D + 2) * x - 2 * D) ^ (m + 2) - trunc3 (-2 * D) (D + 2) x m := by
      convert trunc3_dvd (-2 * D) (D + 2) x m using 1; ring
    have hQ : x ^ 3 ∣ ((D - 2) * x - 2 * D) ^ (m + 2) - trunc3 (-2 * D) (D - 2) x m := by
      convert trunc3_dvd (-2 * D) (D - 2) x m using 1; ring
    have hC2 : (2 : R) * C2 - D * (D - 1) = 0 := by
      have h : ((2 * Nat.choose (m + 2) 2 : ℕ) : R) = (((m + 2) * (m + 1) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (two_mul_choose_two m)
      dsimp only [D, C2]; push_cast at h ⊢; linear_combination h
    have hT : x ^ 3 ∣ trunc3 (-2 * D) (D + 2) x m - (1 - x) ^ 2 * trunc3 (-2 * D) (D - 2) x m := by
      refine ⟨(-2 * D) ^ m * (8 * C2 - 8 * D * C2 - 4 * D ^ 2 + 2 * D ^ 2 * C2 + 2 * D ^ 3
        - 4 * x * C2 + 4 * x * D * C2 - x * D ^ 2 * C2), ?_⟩
      simp only [trunc3, ← hD_def, ← hC2_def]
      linear_combination (-2 * D) ^ m * (4 * x ^ 2 * D) * hC2
    have hsum := dvd_add (dvd_sub hP (dvd_mul_of_dvd_right hQ ((1 - x) ^ 2))) hT
    convert hsum using 1; dsimp only [D]; push_cast; ring

/-- **Page 3 Padé `j = 2` Divisibility (`P_2^d - (1 - x)^2 Q_2^d ≡ 0 mod x^5`) over any `CommRing R`**. -/
theorem pade2_dvd_fifth {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (x : R) :
    x ^ 5 ∣ ((d + 1 : R) * (d + 2 : R) * x ^ 2 - 6 * d * (d + 1 : R) * x + 6 * (d : R) ^ 2) ^ d -
      (1 - x) ^ 2 * ((d - 1 : R) * (d - 2 : R) * x ^ 2 - 6 * d * (d - 1 : R) * x + 6 * (d : R) ^ 2) ^ d := by
  match d with
  | 0 => omega
  | 1 => refine ⟨0, by push_cast; ring⟩
  | 2 => refine ⟨0, by push_cast; ring⟩
  | 3 => refine ⟨864 - 1296 * x + 448 * x ^ 2 - 8 * x ^ 3, by push_cast; ring⟩
  | m + 4 =>
    set D : R := ((m + 4 : ℕ) : R) with hD_def
    set C2 : R := ((Nat.choose (m + 4) 2 : ℕ) : R) with hC2_def
    set C3 : R := ((Nat.choose (m + 4) 3 : ℕ) : R) with hC3_def
    set C4 : R := ((Nat.choose (m + 4) 4 : ℕ) : R) with hC4_def
    have hP : x ^ 5 ∣ ((D + 1) * (D + 2) * x ^ 2 - 6 * D * (D + 1) * x + 6 * D ^ 2) ^ (m + 4) -
        trunc5 (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m := by
      convert trunc5_dvd (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m using 1; ring
    have hQ : x ^ 5 ∣ ((D - 1) * (D - 2) * x ^ 2 - 6 * D * (D - 1) * x + 6 * D ^ 2) ^ (m + 4) -
        trunc5 (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m := by
      convert trunc5_dvd (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m using 1; ring
    have hC2 : (2 : R) * C2 - D * (D - 1) = 0 := by
      have h : ((2 * Nat.choose (m + 4) 2 : ℕ) : R) = (((m + 4) * (m + 3) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (two_mul_choose_two (m + 2))
      dsimp only [D, C2]; push_cast at h ⊢; linear_combination h
    have hC3 : (6 : R) * C3 - D * (D - 1) * (D - 2) = 0 := by
      have h : ((6 * Nat.choose (m + 4) 3 : ℕ) : R) = (((m + 4) * (m + 3) * (m + 2) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (six_mul_choose_three (m + 1))
      dsimp only [D, C3]; push_cast at h ⊢; linear_combination h
    have hC4 : (24 : R) * C4 - D * (D - 1) * (D - 2) * (D - 3) = 0 := by
      have h : ((24 * Nat.choose (m + 4) 4 : ℕ) : R) =
          (((m + 4) * (m + 3) * (m + 2) * (m + 1) : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (twentyfour_mul_choose_four m)
      dsimp only [D, C4]; push_cast at h ⊢; linear_combination h
    have hT : x ^ 5 ∣ trunc5 (6 * D ^ 2) (-6 * D * (D + 1)) ((D + 1) * (D + 2)) x m -
        (1 - x) ^ 2 * trunc5 (6 * D ^ 2) (-6 * D * (D - 1)) ((D - 1) * (D - 2)) x m := by
      refine ⟨(6 * D ^ 2) ^ m * (2592 * D ^ 4 * C4 + 2592 * D ^ 4 * C3 + 288 * D ^ 4 * C2
        - 10368 * D ^ 5 * C4 - 10368 * D ^ 5 * C3 - 1728 * D ^ 5 * C2 + 15552 * D ^ 6 * C4
        + 15552 * D ^ 6 * C3 + 3096 * D ^ 6 * C2 - 10368 * D ^ 7 * C4 - 10368 * D ^ 7 * C3
        - 2160 * D ^ 7 * C2 + 2592 * D ^ 8 * C4 + 2592 * D ^ 8 * C3 + 504 * D ^ 8 * C2
        - 1296 * x * D ^ 4 * C4 - 1296 * x * D ^ 4 * C3 - 144 * x * D ^ 4 * C2
        + 5184 * x * D ^ 5 * C4 + 4536 * x * D ^ 5 * C3 + 432 * x * D ^ 5 * C2
        - 7776 * x * D ^ 6 * C4 - 5832 * x * D ^ 6 * C3 - 468 * x * D ^ 6 * C2
        + 5184 * x * D ^ 7 * C4 + 3240 * x * D ^ 7 * C3 + 216 * x * D ^ 7 * C2
        - 1296 * x * D ^ 8 * C4 - 648 * x * D ^ 8 * C3 - 36 * x * D ^ 8 * C2), ?_⟩
      simp only [trunc5, ← hD_def, ← hC2_def, ← hC3_def, ← hC4_def]
      linear_combination (6 * D ^ 2) ^ m * ((432 * x ^ 4 * D ^ 5 + 432 * x ^ 4 * D ^ 7) * hC4
        + (-432 * x ^ 3 * D ^ 5 - 1296 * x ^ 3 * D ^ 7 + 1944 * x ^ 4 * D ^ 5 - 1296 * x ^ 4 * D ^ 6
            + 2376 * x ^ 4 * D ^ 7 - 432 * x ^ 4 * D ^ 8) * hC3
        + (2592 * x ^ 2 * D ^ 7 - 864 * x ^ 3 * D ^ 5 + 1296 * x ^ 3 * D ^ 6 - 4320 * x ^ 3 * D ^ 7
            + 1296 * x ^ 3 * D ^ 8 + 1296 * x ^ 4 * D ^ 5 - 2808 * x ^ 4 * D ^ 6 + 3240 * x ^ 4 * D ^ 7
            - 1080 * x ^ 4 * D ^ 8) * hC2)
    have hsum := dvd_add (dvd_sub hP (dvd_mul_of_dvd_right hQ ((1 - x) ^ 2))) hT
    convert hsum using 1; dsimp only [D]; push_cast; ring

/-- **Page 3 Padé `j = 1` over `ℤ[X]`**. -/
theorem pade1_poly_dvd_cube (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 3 ∣
      (((d : Polynomial ℤ) + 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d :=
  pade1_dvd_cube d hd Polynomial.X

/-- **Page 3 Padé `j = 2` over `ℤ[X]`**. -/
theorem pade2_poly_dvd_fifth (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 5 ∣
      (((d : Polynomial ℤ) + 1) * ((d : Polynomial ℤ) + 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) + 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 1) * ((d : Polynomial ℤ) - 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) - 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d :=
  pade2_dvd_fifth d hd Polynomial.X

/-! ## Section 3: Positivity & Ordering of Padé Numerators `P_j(x) > Q_j(x) > 0` -/

theorem padeQ1_pos (d t : ℤ) (hd : 3 ≤ d) (ht : 0 ≤ t) :
    0 < (d - 2) * (2 * (d + 2) + t) - 2 * d := by
  set u := d - 3
  have hu : 0 ≤ u := by omega
  have hid : (d - 2) * (2 * (d + 2) + t) - 2 * d = (u + 1) * t + (2 * u ^ 2 + 10 * u + 4) := by
    dsimp only [u]; ring
  rw [hid]; positivity

theorem padeP1_gt_Q1 (d x : ℤ) (hx : 0 < x) :
    (d - 2) * x - 2 * d < (d + 2) * x - 2 * d := by
  have hid : ((d + 2) * x - 2 * d) - ((d - 2) * x - 2 * d) = 4 * x := by ring
  linarith only [hid, hx]

theorem padeQ2_pos (d t : ℤ) (hd : 5 ≤ d) (ht : 0 ≤ t) :
    0 < (d - 1) * (d - 2) * (2 * (d + 2) + t) ^ 2 - 6 * d * (d - 1) * (2 * (d + 2) + t) + 6 * d ^ 2 := by
  set u := d - 5
  have hu : 0 ≤ u := by omega
  have hid : (d - 1) * (d - 2) * (2 * (d + 2) + t) ^ 2 - 6 * d * (d - 1) * (2 * (d + 2) + t) + 6 * d ^ 2 =
      (u + 4) * (u + 3) * t ^ 2 + (4 * u ^ 3 + 50 * u ^ 2 + 190 * u + 216) * t
        + (4 * u ^ 4 + 72 * u ^ 3 + 450 * u ^ 2 + 1108 * u + 822) := by
    dsimp only [u]; ring
  rw [hid]; positivity

theorem padeP2_gt_Q2 (d x : ℤ) (hd : 1 ≤ d) (hx : 2 < x) :
    (d - 1) * (d - 2) * x ^ 2 - 6 * d * (d - 1) * x + 6 * d ^ 2 <
      (d + 1) * (d + 2) * x ^ 2 - 6 * d * (d + 1) * x + 6 * d ^ 2 := by
  have hid : ((d + 1) * (d + 2) * x ^ 2 - 6 * d * (d + 1) * x + 6 * d ^ 2) -
      ((d - 1) * (d - 2) * x ^ 2 - 6 * d * (d - 1) * x + 6 * d ^ 2) = 6 * d * x * (x - 2) := by ring
  have hpos : 0 < 6 * d * x * (x - 2) := by
    have hx2 : 0 < x - 2 := by omega
    positivity
  linarith only [hid, hpos]

end OddPerfect.Paper.PrimeGraphPatch

end
