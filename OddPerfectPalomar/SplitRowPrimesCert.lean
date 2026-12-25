module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Pure-Kernel Lucas–Pratt Primality Engine & Certified Prime Table for `B-SPLIT-24` / `B-SPLIT-246`

Zero `sorry`, zero custom axioms, zero `native_decide`!
Uses structurally recursive binary modular exponentiation `powModFuel` (`fuel = 32`, reducing
directly in the Lean 4 kernel with zero `WellFounded.fix`) to prove a universal Lucas–Pratt
primality theorem and certify `Nat.Prime p` for **all 19 pure-row cyclotomic primes** appearing in
`B-SPLIT-24` (`b ≥ 4`, 511 nodes) and `B-SPLIT-246` (`b ≥ 3`, 278 nodes) — up to
`917,087,137 = Φ_7(31)`!
-/

namespace OddPerfect.Paper.SplitRowPrimes

/-- Structurally recursive binary modular exponentiation `a^e % m` (valid whenever `e < 2^fuel`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Exact correctness: whenever `e < 2 ^ fuel`, `powModFuel fuel a e m = a ^ e % m`. -/
theorem powModFuel_eq (fuel a e m : ℕ) (h : e < 2 ^ fuel) : powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simp at h; omega
    subst he; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with h0 hev
    · subst h0; simp
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      rw [ih (e / 2) hdiv]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      rw [Nat.mul_mod]
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      rw [ih (e / 2) hdiv]
      have heq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_add]
      rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2))]

/-- Product of prime-power factorization list `∏ (q, e) ∈ L, q ^ e`. -/
def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * listProd rest

private lemma mem_of_prime_dvd_listProd {r : ℕ} (hr : Nat.Prime r) :
    ∀ L : List (ℕ × ℕ), (∀ qe ∈ L, Nat.Prime qe.1) → r ∣ listProd L → ∃ qe ∈ L, qe.1 = r
  | [], _, hdvd => False.elim (hr.not_dvd_one hdvd)
  | (q, e) :: rest, hL, hdvd => by
    simp only [listProd] at hdvd
    rcases hr.dvd_mul.mp hdvd with hq | hrest
    · have hrq : r ∣ q := hr.dvd_of_dvd_pow hq
      have hqp : Nat.Prime q := hL (q, e) (List.mem_cons_self ..)
      exact ⟨(q, e), List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq).symm⟩
    · rcases mem_of_prime_dvd_listProd hr rest (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hrest
        with ⟨qe, hmem, hqe⟩
      exact ⟨qe, List.mem_cons_of_mem _ hmem, hqe⟩

private lemma prime_of_sub_one_le_totient {p : ℕ} (hp2 : 2 ≤ p) (h : p - 1 ≤ Nat.totient p) :
    Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp2, fun m hm hmp => ?_⟩
  by_contra hm1
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · rw [zero_dvd_iff] at hmp; omega
    · exact hm1 rfl
  -- Both `0` and `m` lie in `range p` and are NOT coprime to `p`, so `totient p ≤ p - 2`!
  have hsub : (Finset.range p).filter (Nat.Coprime p) ⊆ ((Finset.range p).erase 0).erase m := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx.1⟩⟩
    · intro hxm; subst hxm
      have hg : x ∣ Nat.gcd p x := Nat.dvd_gcd hmp dvd_rfl
      rw [hx.2.gcd_eq_one] at hg
      have := Nat.le_of_dvd (by decide) hg; omega
    · rintro rfl
      have := hx.2.gcd_eq_one
      simp at this; omega
  have hcard_le : Nat.totient p ≤ (((Finset.range p).erase 0).erase m).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hmmem : m ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hm⟩
  have hc1 := Finset.card_erase_add_one hmmem
  have hc2 := Finset.card_erase_add_one h0mem
  rw [Finset.card_range] at hc2
  omega

/-- **Universal Pure-Kernel Lucas–Pratt Primality Theorem** (structurally recursive `powModFuel`):
If `2 ≤ p`, `p - 1 < 2 ^ fuel`, `listProd L = p - 1` with every factor prime,
`powModFuel fuel a (p - 1) p = 1`, and `powModFuel fuel a ((p - 1) / q) p ≠ 1` for every
`(q, _) ∈ L`, then `Nat.Prime p`. -/
theorem lucas_pratt_prime {fuel p a : ℕ} {L : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hfuel : p - 1 < 2 ^ fuel)
    (hprod : listProd L = p - 1)
    (hprimes : ∀ qe ∈ L, Nat.Prime qe.1)
    (hfull : powModFuel fuel a (p - 1) p = 1)
    (hsub : ∀ qe ∈ L, powModFuel fuel a ((p - 1) / qe.1) p ≠ 1) :
    Nat.Prime p := by
  have hne : NeZero p := ⟨by omega⟩
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) % p = 1 % p := by
      rw [← powModFuel_eq fuel a (p - 1) p hfuel, hfull, h1mod]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
    simpa using hcast
  have hunit : IsUnit (a : ZMod p) := by
    have hpm1 : p - 1 = (p - 2) + 1 := by omega
    rw [hpm1, pow_succ] at hpow_zmod
    exact isUnit_iff_exists_inv'.mpr ⟨(a : ZMod p) ^ (p - 2), hpow_zmod⟩
  rcases hunit with ⟨u, hu⟩
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, hu]; exact hpow_zmod
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne_ord
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne_ord
    rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos u
      by_contra hk1; push Not at hk1
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
    obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hr_pm1 : r ∣ p - 1 := by rw [hk]; exact dvd_mul_of_dvd_right hrk _
    rw [← hprod] at hr_pm1
    obtain ⟨qe, hqe_mem, hqe_eq⟩ := mem_of_prime_dvd_listProd hrp L hprimes hr_pm1
    have hord_dvd_div : orderOf u ∣ (p - 1) / qe.1 := by
      rw [hqe_eq, hk]
      rcases hrk with ⟨m, rfl⟩
      rw [← mul_assoc, mul_comm (orderOf u) r, mul_assoc, Nat.mul_div_right _ hrp.pos]
      exact dvd_mul_right _ _
    have hu_sub : u ^ ((p - 1) / qe.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have ha_sub : ((a ^ ((p - 1) / qe.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa [hu] using congrArg Units.val hu_sub
    have hmod_sub : a ^ ((p - 1) / qe.1) % p = 1 :=
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp ha_sub).trans h1mod
    have hfuel_sub : (p - 1) / qe.1 < 2 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    exact hsub qe hqe_mem ((powModFuel_eq fuel a _ p hfuel_sub).trans hmod_sub)
  have hcard : Fintype.card (ZMod p)ˣ = Nat.totient p := ZMod.card_units_eq_totient p
  have hdvd_tot : p - 1 ∣ Nat.totient p := by
    rw [← hord_eq, ← hcard]; exact orderOf_dvd_card
  exact prime_of_sub_one_le_totient hp2 (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot)

/-! ## Certified Pratt Primality Proofs for ALL 19 Pure-Row Primes (Up to `917,087,137`) -/

-- 5 auxiliary Pratt primes (used inside p - 1 factorizations below):
theorem prime_157 : Nat.Prime 157 :=
  lucas_pratt_prime (fuel := 32) (a := 5) (L := [(2, 2), (3, 1), (13, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_307 : Nat.Prime 307 :=
  lucas_pratt_prime (fuel := 32) (a := 5) (L := [(2, 1), (3, 2), (17, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_331 : Nat.Prime 331 :=
  lucas_pratt_prime (fuel := 32) (a := 3) (L := [(2, 1), (3, 1), (5, 1), (11, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_421 : Nat.Prime 421 :=
  lucas_pratt_prime (fuel := 32) (a := 2) (L := [(2, 2), (3, 1), (5, 1), (7, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_3121 : Nat.Prime 3121 :=
  lucas_pratt_prime (fuel := 32) (a := 7) (L := [(2, 4), (3, 1), (5, 1), (13, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- All remaining pure-row cyclotomic primes of B-SPLIT-24 (b ≥ 4) & B-SPLIT-246 (b ≥ 3):
theorem prime_1093 : Nat.Prime 1093 :=
  lucas_pratt_prime (fuel := 32) (a := 5) (L := [(2, 2), (3, 1), (7, 1), (13, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_1723 : Nat.Prime 1723 :=
  lucas_pratt_prime (fuel := 32) (a := 3) (L := [(2, 1), (3, 1), (7, 1), (41, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_2801 : Nat.Prime 2801 :=
  lucas_pratt_prime (fuel := 32) (a := 3) (L := [(2, 4), (5, 2), (7, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_3541 : Nat.Prime 3541 :=
  lucas_pratt_prime (fuel := 32) (a := 7) (L := [(2, 2), (3, 1), (5, 1), (59, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_5113 : Nat.Prime 5113 :=
  lucas_pratt_prime (fuel := 32) (a := 19) (L := [(2, 3), (3, 2), (71, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_19531 : Nat.Prime 19531 :=
  lucas_pratt_prime (fuel := 32) (a := 13) (L := [(2, 1), (3, 2), (5, 1), (7, 1), (31, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_30941 : Nat.Prime 30941 :=
  lucas_pratt_prime (fuel := 32) (a := 2) (L := [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_88741 : Nat.Prime 88741 :=
  lucas_pratt_prime (fuel := 32) (a := 2) (L := [(2, 2), (3, 2), (5, 1), (17, 1), (29, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_292561 : Nat.Prime 292561 :=
  lucas_pratt_prime (fuel := 32) (a := 7) (L := [(2, 4), (3, 1), (5, 1), (23, 1), (53, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_732541 : Nat.Prime 732541 :=
  lucas_pratt_prime (fuel := 32) (a := 10) (L := [(2, 2), (3, 1), (5, 1), (29, 1), (421, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · exact prime_421)
    (by decide) (by decide)

theorem prime_5229043 : Nat.Prime 5229043 :=
  lucas_pratt_prime (fuel := 32) (a := 26) (L := [(2, 1), (3, 1), (7, 1), (13, 1), (61, 1), (157, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_157)
    (by decide) (by decide)

theorem prime_25646167 : Nat.Prime 25646167 :=
  lucas_pratt_prime (fuel := 32) (a := 3) (L := [(2, 1), (3, 3), (7, 1), (13, 1), (17, 1), (307, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_307)
    (by decide) (by decide)

theorem prime_28792661 : Nat.Prime 28792661 :=
  lucas_pratt_prime (fuel := 32) (a := 2) (L := [(2, 2), (5, 1), (13, 1), (37, 1), (41, 1), (73, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_39449441 : Nat.Prime 39449441 :=
  lucas_pratt_prime (fuel := 32) (a := 7) (L := [(2, 5), (5, 1), (79, 1), (3121, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact prime_3121)
    (by decide) (by decide)

theorem prime_48037081 : Nat.Prime 48037081 :=
  lucas_pratt_prime (fuel := 32) (a := 17) (L := [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1), (83, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_917087137 : Nat.Prime 917087137 :=
  lucas_pratt_prime (fuel := 32) (a := 5) (L := [(2, 5), (3, 1), (7, 2), (19, 1), (31, 1), (331, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_331)
    (by decide) (by decide)

/-- Combined pure-kernel certificate of all 19 cyclotomic pure-row primes for `B-SPLIT-24` & `B-SPLIT-246`. -/
theorem all_19_bsplit_pure_row_primes :
    Nat.Prime 13 ∧ Nat.Prime 31 ∧ Nat.Prime 307 ∧ Nat.Prime 1093 ∧ Nat.Prime 1723 ∧
    Nat.Prime 2801 ∧ Nat.Prime 3541 ∧ Nat.Prime 5113 ∧ Nat.Prime 19531 ∧ Nat.Prime 30941 ∧
    Nat.Prime 88741 ∧ Nat.Prime 292561 ∧ Nat.Prime 732541 ∧ Nat.Prime 5229043 ∧
    Nat.Prime 25646167 ∧ Nat.Prime 28792661 ∧ Nat.Prime 39449441 ∧
    Nat.Prime 48037081 ∧ Nat.Prime 917087137 :=
  ⟨by decide, by decide, prime_307, prime_1093, prime_1723, prime_2801, prime_3541,
   prime_5113, prime_19531, prime_30941, prime_88741, prime_292561, prime_732541,
   prime_5229043, prime_25646167, prime_28792661, prime_39449441, prime_48037081,
   prime_917087137⟩

theorem prime_373 : Nat.Prime 373 :=
  lucas_pratt_prime (fuel := 10) (a := 2) (L := [(2, 2), (3, 1), (31, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_523 : Nat.Prime 523 :=
  lucas_pratt_prime (fuel := 10) (a := 2) (L := [(2, 1), (3, 2), (29, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_8011 : Nat.Prime 8011 :=
  lucas_pratt_prime (fuel := 14) (a := 14) (L := [(2, 1), (3, 2), (5, 1), (89, 1)])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem prime_52379047267 : Nat.Prime 52379047267 :=
  lucas_pratt_prime (fuel := 37) (a := 2)
    (L := [(2, 1), (3, 1), (7, 1), (13, 1), (31, 1), (61, 1), (97, 1), (523, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_523)
    (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_502628805631 : Nat.Prime 502628805631 :=
  lucas_pratt_prime (fuel := 40) (a := 3)
    (L := [(2, 1), (3, 3), (5, 1), (7, 1), (89, 1), (373, 1), (8011, 1)])
    (by decide) (by decide) (by decide)
    (by intro qe hqe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_373
        · exact prime_8011)
    (by decide) (by decide)

theorem all_22_bsplit_pure_row_primes :
    Nat.Prime 13 ∧ Nat.Prime 31 ∧ Nat.Prime 307 ∧ Nat.Prime 1093 ∧ Nat.Prime 1723 ∧
    Nat.Prime 2801 ∧ Nat.Prime 3541 ∧ Nat.Prime 5113 ∧ Nat.Prime 8011 ∧ Nat.Prime 19531 ∧
    Nat.Prime 30941 ∧ Nat.Prime 88741 ∧ Nat.Prime 292561 ∧ Nat.Prime 732541 ∧
    Nat.Prime 5229043 ∧ Nat.Prime 25646167 ∧ Nat.Prime 28792661 ∧ Nat.Prime 39449441 ∧
    Nat.Prime 48037081 ∧ Nat.Prime 917087137 ∧ Nat.Prime 52379047267 ∧ Nat.Prime 502628805631 :=
  ⟨by decide, by decide, prime_307, prime_1093, prime_1723, prime_2801, prime_3541,
   prime_5113, prime_8011, prime_19531, prime_30941, prime_88741, prime_292561, prime_732541,
   prime_5229043, prime_25646167, prime_28792661, prime_39449441, prime_48037081,
   prime_917087137, prime_52379047267, prime_502628805631⟩

end OddPerfect.Paper.SplitRowPrimes

end
