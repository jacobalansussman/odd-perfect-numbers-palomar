module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

open Finset
namespace MultiplierTransfer
theorem mul_mod_four_two (a b : ℕ) (h : a*b%4=2) :
 (a%4=2 ∧ b%2=1) ∨ (a%2=1 ∧ b%4=2) := by
 have ha := Nat.mod_lt a (by decide : 0<4)
 have hb := Nat.mod_lt b (by decide : 0<4)
 have hm := Nat.mul_mod a b 4
 interval_cases hA : a%4 <;> interval_cases hB : b%4 <;> simp_all <;> omega

theorem odd_factors {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
 (h : (∏ i ∈ s, f i)%2=1) : ∀ i ∈ s, f i%2=1 := by
 intro i hi
 have hd : f i ∣ ∏ j ∈ s, f j := dvd_prod_of_mem f hi
 obtain ⟨k,hk⟩ := hd
 rw [hk, Nat.mul_mod] at h
 have hh := Nat.mod_lt (f i) (by decide : 0<2)
 interval_cases hI : f i%2 <;> simp_all

theorem product_classification {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
 (h : (∏ i ∈ s, f i)%4=2) :
 ∃ q ∈ s, f q%4=2 ∧ ∀ r ∈ s, r≠q → f r%2=1 := by
 induction s using Finset.induction_on with
 | empty => simp at h
 | @insert a s ha ih =>
   rw [prod_insert ha] at h
   rcases mul_mod_four_two _ _ h with h1 | h2
   · refine ⟨a, mem_insert_self _ _, h1.1, ?_⟩
     intro r hr hne
     exact odd_factors s f h1.2 r ((mem_insert.mp hr).resolve_left hne)
   · obtain ⟨q,hq,hq4,hrest⟩ := ih h2.2
     refine ⟨q, mem_insert_of_mem hq, hq4, ?_⟩
     intro r hr hne
     rcases mem_insert.mp hr with rfl | hrs
     · exact h2.1
     · exact hrest r hrs hne

theorem tau_classification (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q ∈ n.primeFactors, n.factorization q%4=1 ∧
 ∀ r ∈ n.primeFactors, r≠q → n.factorization r%2=0 := by
 rw [Nat.card_divisors hn] at ht
 obtain ⟨q,hq,he,hr⟩ := product_classification n.primeFactors (fun p => n.factorization p+1) ht
 refine ⟨q,hq,by omega,?_⟩
 intro r hm hne
 have := hr r hm hne
 omega
#print axioms tau_classification
theorem tau_unique (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃! q, q ∈ n.primeFactors ∧ n.factorization q%4=1 := by
 obtain ⟨q,hq,he,hr⟩ := tau_classification n hn ht
 refine ⟨q,⟨hq,he⟩,?_⟩
 intro r hh
 by_contra hne
 have := hr r hh.1 hne
 omega

theorem tau_representation (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A := by
 obtain ⟨q,hq,he,hr⟩ := tau_classification n hn ht
 have hp := Nat.prime_of_mem_primeFactors hq
 let h := (n.factorization q-1)/2
 have hex : n.factorization q=2*h+1 := by dsimp [h]; omega
 have hh : Even h := by
   rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
   dsimp [h]
   omega
 refine ⟨q,h,ordCompl[q] n,hp,hh,?_,Nat.coprime_ordCompl hp hn,?_⟩
 · apply Nat.isSquare_iff_even_factorization.mpr
   intro r hpr
   rw [Nat.factorization_ordCompl]
   by_cases heq : r=q
   · subst r
     simp
   · rw [Finsupp.erase_ne heq]
     rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
     by_cases hm : r ∈ n.primeFactors
     · exact hr r hm heq
     · have hz : n.factorization r=0 := Finsupp.notMem_support_iff.mp hm
       simp [hz]
 · simpa only [hex] using (Nat.ordProj_mul_ordCompl_eq_self n q).symm
#print axioms tau_unique
#print axioms tau_representation
end MultiplierTransfer


open Finset ArithmeticFunction
namespace MultiplierTransfer
theorem geometric_double (q h : ℕ) :
 (∑ i ∈ range (2*h+2), q^i) =
 (1+q^(h+1)) * ∑ i ∈ range (h+1), q^i := by
 rw [show 2*h+2=(h+1)+(h+1) by omega, sum_range_add]
 simp only [pow_add]
 rw [← mul_sum]
 ring

theorem matched_sigma (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 1 (q^(2*h+1)*A) =
 (1+q^(h+1))*sigma 1 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq]
 rw [show 2*h+1+1=2*h+2 by omega, geometric_double]
 ring

theorem matched_tau (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 sigma 0 (q^(2*h+1)*A) = 2*sigma 0 (q^h*A) := by
 rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
   sigma_zero_apply_prime_pow hq, sigma_zero_apply_prime_pow hq]
 ring

theorem matched_number (q h A : ℕ) :
 (q^h*A)*q^(h+1)=q^(2*h+1)*A := by
 rw [mul_right_comm, ← pow_add, show h+(h+1)=2*h+1 by omega]

#print axioms geometric_double
#print axioms matched_sigma
#print axioms matched_tau
#print axioms matched_number
def HarmonicDiv (n : ℕ) : Prop := sigma 1 n ∣ n * sigma 0 n

theorem matched_harmonic_iff (q h A : ℕ) (hq : q.Prime) (hc : q.Coprime A) :
 HarmonicDiv (q^(2*h+1)*A) ↔
 (1+q^(h+1))*sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*sigma 0 (q^h*A)) := by
 unfold HarmonicDiv
 rw [matched_sigma q h A hq hc, matched_tau q h A hq hc]
 have hn := matched_number q h A
 rw [← hn]
 congr 1 <;> ring

#print axioms matched_harmonic_iff
theorem normalized_formal_iff (A B G x d S T : ℕ)
 (hG : 0<G) (hS : S=G*B) (hT : T=G*A)
 (hd : 1+x=2*d) (hAB : A.Coprime B) (hdx : d.Coprime x) :
 (1+x)*S ∣ 2*x*T ↔ d ∣ A ∧ B ∣ x := by
 rw [hS, hT, hd]
 have he : 2*d*(G*B) = (2*G)*(d*B) := by ring
 have hf : 2*x*(G*A) = (2*G)*(x*A) := by ring
 rw [he, hf, Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by decide) hG)]
 constructor
 · intro h
   have ha : d ∣ x*A := dvd_trans (dvd_mul_right d B) h
   have hb : B ∣ x*A := dvd_trans (dvd_mul_left B d) h
   exact ⟨hdx.dvd_mul_right.mp (by simpa [Nat.mul_comm] using ha), hAB.symm.dvd_mul_right.mp hb⟩
 · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
   use b*a
   ring
#print axioms normalized_formal_iff
end MultiplierTransfer
namespace MultiplierTransfer
theorem matched_coverage (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A ∧
 (HarmonicDiv n ↔ (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A))) := by
 obtain ⟨q,h,A,hp,hh,hA,hc,he⟩ := tau_representation n hn ht
 refine ⟨q,h,A,hp,hh,hA,hc,he,?_⟩
 rw [he]
 exact matched_harmonic_iff q h A hp hc
#print axioms matched_coverage
end MultiplierTransfer

namespace MultiplierTransfer
noncomputable def H (n : ℕ) : ℚ := (n*ArithmeticFunction.sigma 0 n : ℕ) / (ArithmeticFunction.sigma 1 n : ℚ)

theorem harmonic_rational_bridge (n : ℕ) (hn : n≠0) :
 (∃ z : ℤ, H n = z) ↔ HarmonicDiv n := by
 have hs := (ArithmeticFunction.sigma_pos 1 n hn).ne'
 have hd := Rat.den_div_natCast_eq_one_iff (n*ArithmeticFunction.sigma 0 n) (ArithmeticFunction.sigma 1 n) hs
 change (∃ z : ℤ, H n = z) ↔ _
 change (H n).den=1 ↔ HarmonicDiv n at hd
 constructor
 · rintro ⟨z,hz⟩
   apply hd.mp
   simp [hz]
 · intro h
   exact ⟨(H n).num, (Rat.den_eq_one_iff _).mp (hd.mpr h) |>.symm⟩

theorem perfect_sigma_iff (n : ℕ) (hn : 0<n) :
 Nat.Perfect n ↔ ArithmeticFunction.sigma 1 n=2*n := by
 rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn]
 simp only [ArithmeticFunction.sigma_one_apply]

#print axioms harmonic_rational_bridge
#print axioms perfect_sigma_iff
end MultiplierTransfer

namespace MultiplierTransfer
theorem rational_matched_existence (n : ℕ) (hn : n≠0) (ht : n.divisors.card%4=2) :
 (∃ z : ℤ, H n=z) ↔
 ∃ q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 n=q^(2*h+1)*A ∧
 (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A)) := by
 rw [harmonic_rational_bridge n hn]
 constructor
 · intro hh
   obtain ⟨q,h,A,hp,he,hA,hc,hnq,hiff⟩ := matched_coverage n hn ht
   exact ⟨q,h,A,hp,he,hA,hc,hnq,hiff.mp hh⟩
 · rintro ⟨q,h,A,hp,he,hA,hc,hnq,hdiv⟩
   rw [hnq]
   exact (matched_harmonic_iff q h A hp hc).mpr hdiv
#print axioms rational_matched_existence
end MultiplierTransfer

open Finset
namespace MultiplierTransfer
theorem odd_pow_mod4 (q e : ℕ) (hq : q%2=1) :
 q^e%4 = if e%2=0 then 1 else q%4 := by
 induction e with
 | zero => simp
 | succ e ih =>
   rw [pow_succ, Nat.mul_mod, ih]
   have hq4 := Nat.mod_lt q (by decide : 0<4)
   have he2 := Nat.mod_lt e (by decide : 0<2)
   interval_cases hQ : q%4 <;> interval_cases hE : e%2 <;> simp_all <;> (try split_ifs at *) <;> omega

theorem odd_geom_mod4 (q e : ℕ) (hq : q%2=1) :
 (∑ i ∈ range (e+1), q^i)%4 =
 if q%4=1 then (e+1)%4 else if e%2=0 then 1 else 0 := by
 induction e with
 | zero => simp
 | succ e ih =>
   rw [sum_range_succ, Nat.add_mod, ih, odd_pow_mod4 q (e+1) hq]
   have hq4 := Nat.mod_lt q (by decide : 0<4)
   have he4 := Nat.mod_lt e (by decide : 0<4)
   interval_cases hQ : q%4 <;> interval_cases hE : e%4 <;> simp_all <;> (try split_ifs at *) <;> omega
#print axioms odd_pow_mod4
#print axioms odd_geom_mod4
end MultiplierTransfer
namespace MultiplierTransfer
theorem odd_primeFactor (n r : ℕ) (ho : n%2=1) (hr : r∈n.primeFactors) : r%2=1 := by
 have hd := Nat.dvd_of_mem_primeFactors hr
 by_contra hh
 have he : 2∣r := by omega
 have hn := dvd_trans he hd
 omega
theorem odd_perfect_euler_exponents (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 ∃ q∈n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧
 ∀ r∈n.primeFactors, r≠q → n.factorization r%2=0 := by
 have hs := (perfect_sigma_iff n hn).mp hp
 have hmod : ArithmeticFunction.sigma 1 n%4=2 := by omega
 rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at hmod
 simp only [Nat.mul_one] at hmod
 obtain ⟨q,hq,hqg,hr⟩ := product_classification n.primeFactors
   (fun r => ∑ i∈Finset.range (n.factorization r+1), r^i) hmod
 have hqo := odd_primeFactor n q ho hq
 have hg := odd_geom_mod4 q (n.factorization q) hqo
 have hqe : q%4=1 ∧ n.factorization q%4=1 := by
   split_ifs at hg <;> omega
 refine ⟨q,hq,hqe.1,hqe.2,?_⟩
 intro r hrr hne
 have hrmod := hr r hrr hne
 have hrg := odd_geom_mod4 r (n.factorization r) (odd_primeFactor n r ho hrr)
 split_ifs at hrg <;> omega
#print axioms odd_perfect_euler_exponents
end MultiplierTransfer

namespace MultiplierTransfer
theorem product_odd_of_factors {α : Type*} [DecidableEq α] (s : Finset α) (f : α→ℕ)
 (h : ∀r∈s, f r%2=1) : (∏r∈s,f r)%2=1 := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha, Nat.mul_mod, h a (by simp), ih (by intro r hr; exact h r (by simp [hr]))]
theorem product_two_mod4 {α : Type*} [DecidableEq α] (s : Finset α) (f : α→ℕ)
 (q : α) (hq : q∈s) (hqf : f q%4=2) (hr : ∀r∈s,r≠q→f r%2=1) :
 (∏r∈s,f r)%4=2 := by
 have ho : (∏r∈s.erase q,f r)%2=1 := product_odd_of_factors _ _ (by
   intro r hm
   exact hr r (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1)
 have heq : (∏r∈s.erase q,f r)*f q=∏r∈s,f r := Finset.prod_erase_mul _ _ hq
 rw [←heq, Nat.mul_mod, hqf]
 have hb := Nat.mod_lt (∏r∈s.erase q,f r) (by decide : 0<4)
 interval_cases hh : (∏r∈s.erase q,f r)%4 <;> simp_all <;> omega
theorem odd_perfect_tau (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 n.divisors.card%4=2 := by
 obtain ⟨q,hq,hq4,he,hr⟩ := odd_perfect_euler_exponents n hn ho hp
 rw [Nat.card_divisors hn.ne']
 apply product_two_mod4 _ _ q hq
 · omega
 · intro r hm hne
   have := hr r hm hne
   omega
theorem odd_perfect_harmonic (n : ℕ) (hn : 0<n) (ho : n%2=1) (hp : Nat.Perfect n) :
 ∃z : ℤ, H n=z := by
 apply (harmonic_rational_bridge n hn.ne').mpr
 have ht := odd_perfect_tau n hn ho hp
 have he : n.divisors.card=2*(n.divisors.card/2) := by omega
 unfold HarmonicDiv
 rw [(perfect_sigma_iff n hn).mp hp, ArithmeticFunction.sigma_zero_apply, he]
 use n.divisors.card/2
 ring
theorem weakened_ore_no_odd_perfect
 (weak : ∀n : ℕ, 0<n → n%2=1 → n.divisors.card%4=2 → ¬∃z : ℤ,H n=z) :
 ∀n : ℕ, 0<n → n%2=1 → ¬Nat.Perfect n := by
 intro n hn ho hp
 exact weak n hn ho (odd_perfect_tau n hn ho hp) (odd_perfect_harmonic n hn ho hp)
#print axioms odd_perfect_tau
#print axioms odd_perfect_harmonic
#print axioms weakened_ore_no_odd_perfect
end MultiplierTransfer

namespace MultiplierTransfer
theorem square_tau_odd (A : ℕ) (hA : A≠0) (hs : IsSquare A) :
 A.divisors.card%2=1 := by
 rw [Nat.card_divisors hA]
 apply product_odd_of_factors
 intro r hr
 have he := Nat.isSquare_iff_even_factorization.mp hs r (Nat.prime_of_mem_primeFactors hr)
 rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at he
 omega
theorem matched_tau_mod4 (q h A : ℕ) (hq : q.Prime) (hh : Even h)
 (hA : A≠0) (hs : IsSquare A) (hc : q.Coprime A) :
 (q^(2*h+1)*A).divisors.card%4=2 := by
 rw [←ArithmeticFunction.sigma_zero_apply,
 ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
 ArithmeticFunction.sigma_zero_apply_prime_pow hq, ArithmeticFunction.sigma_zero_apply]
 have ht := square_tau_odd A hA hs
 obtain ⟨k,hk⟩ := hh
 have he : A.divisors.card=2*(A.divisors.card/2)+1 := by omega
 rw [hk,he]
 have hr : (2*(k+k)+1+1)*(2*(A.divisors.card/2)+1)=
 4*((k+k)*(A.divisors.card/2)+k+A.divisors.card/2)+2 := by ring
 rw [hr]
 omega
theorem global_matched_existence :
 (∃n : ℕ, 0<n ∧ n%2=1 ∧ n.divisors.card%4=2 ∧ ∃z : ℤ,H n=z) ↔
 ∃q h A : ℕ, q.Prime ∧ Even h ∧ IsSquare A ∧ q.Coprime A ∧
 0<q^(2*h+1)*A ∧ (q^(2*h+1)*A)%2=1 ∧
 (1+q^(h+1))*ArithmeticFunction.sigma 1 (q^h*A) ∣
 2*q^(h+1)*((q^h*A)*ArithmeticFunction.sigma 0 (q^h*A)) := by
 constructor
 · rintro ⟨n,hn,ho,ht,hH⟩
   obtain ⟨q,h,A,hq,hh,hA,hc,he,hd⟩ := (rational_matched_existence n hn.ne' ht).mp hH
   exact ⟨q,h,A,hq,hh,hA,hc,he ▸ hn,he ▸ ho,hd⟩
 · rintro ⟨q,h,A,hq,hh,hA,hc,hn,ho,hd⟩
   have hAz : A≠0 := by intro hz; simp [hz] at hn
   refine ⟨q^(2*h+1)*A,hn,ho,matched_tau_mod4 q h A hq hh hAz hA hc,?_⟩
   apply (harmonic_rational_bridge _ hn.ne').mpr
   exact (matched_harmonic_iff q h A hq hc).mpr hd
#print axioms matched_tau_mod4
#print axioms global_matched_existence
end MultiplierTransfer

namespace MultiplierTransfer
theorem direct_matched_harmonic (m q : ℕ) (hm : m≠0) (hq : q.Prime) :
 HarmonicDiv (m*q^(m.factorization q+1)) ↔
 (1+q^(m.factorization q+1))*ArithmeticFunction.sigma 1 m ∣
 2*q^(m.factorization q+1)*(m*ArithmeticFunction.sigma 0 m) := by
 have he := Nat.ordProj_mul_ordCompl_eq_self m q
 have hn := matched_number q (m.factorization q) (ordCompl[q] m)
 rw [he] at hn
 have hi := matched_harmonic_iff q (m.factorization q) (ordCompl[q] m) hq (Nat.coprime_ordCompl hq hm)
 rw [←hn,he] at hi
 exact hi
theorem half_successor_coprime (x d : ℕ) (hd : 1+x=2*d) : d.Coprime x := by
 have h1 : Nat.gcd d x ∣ 1+x := by
   rw [hd]
   exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left d x) 2
 have hg : Nat.gcd d x ∣ 1 := by simpa using Nat.dvd_sub h1 (Nat.gcd_dvd_right d x)
 exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hg)
theorem canonical_formal_iff (S T x d : ℕ) (hS : 0<S) (hd : 1+x=2*d) :
 (1+x)*S ∣ 2*x*T ↔
 d ∣ T / Nat.gcd T S ∧ S / Nat.gcd T S ∣ x := by
 have hg := Nat.gcd_pos_of_pos_right T hS
 apply normalized_formal_iff _ _ (Nat.gcd T S) _ _ _ _ hg
 · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right T S)).symm
 · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T S)).symm
 · exact hd
 · exact Nat.coprime_div_gcd_div_gcd hg
 · exact half_successor_coprime x d hd
theorem canonical_matched_criterion (m q x d : ℕ) (hm : m≠0) (hq : q.Prime)
 (hx : x=q^(m.factorization q+1)) (hd : 1+x=2*d) :
 (∃z : ℤ, H (m*x)=z) ↔
 d ∣ (m*ArithmeticFunction.sigma 0 m)/Nat.gcd (m*ArithmeticFunction.sigma 0 m) (ArithmeticFunction.sigma 1 m) ∧
 ArithmeticFunction.sigma 1 m/Nat.gcd (m*ArithmeticFunction.sigma 0 m) (ArithmeticFunction.sigma 1 m) ∣ x := by
 have hx0 : x≠0 := by rw [hx]; exact pow_ne_zero _ hq.ne_zero
 rw [harmonic_rational_bridge _ (mul_ne_zero hm hx0)]
 have hi := direct_matched_harmonic m q hm hq
 rw [←hx] at hi
 rw [hi]
 exact canonical_formal_iff _ _ _ _ (ArithmeticFunction.sigma_pos 1 m hm) hd
#print axioms direct_matched_harmonic
#print axioms canonical_formal_iff
#print axioms canonical_matched_criterion
end MultiplierTransfer

namespace MultiplierTransfer
theorem no_unit_square_matched (q d : ℕ) (hq : q.Prime) (hd : 1+q=2*d) :
 ¬∃z : ℤ,H (1*q)=z := by
 intro hh
 have hi := canonical_matched_criterion 1 q q d (by decide) hq (by simp) hd
 have hd1 : d∣1 := by simpa using (hi.mp hh).1
 have he := Nat.eq_one_of_dvd_one hd1
 have hq2 := hq.two_le
 omega

/-- Integer-power form of the precise fixed ABC input, exponent 1001/1000.
No proof of this hypothesis is asserted. -/
def ABC1001 : Prop :=
 ∃ C : ℕ, 0<C ∧ ∀ a b c : ℕ, 0<a → 0<b → a+b=c → a.Coprime b →
 c^1000 ≤ C*(∏p∈(a*b*c).primeFactors,p)^1001

/-- Remaining target, not a theorem. The balance and coprimality specify U/D
as the reduced fraction (x+1)*sigma(m)/(x*m). -/
def PrimeMultiplierTransferTarget : Prop :=
 ∃ C : ℕ, 0<C ∧ ∀ m x U D P : ℕ,
 0<m → m%2=1 → IsSquare m → x.Prime → x%2=1 →
 0<U → 0<D → U.Coprime D →
 U*(x*m)=D*((x+1)*ArithmeticFunction.sigma 1 m) →
 P.Prime → P∣m*x → U<P →
 P^16 ≤ C*((m*x)*U^2)^5
#print axioms no_unit_square_matched
end MultiplierTransfer

namespace MultiplierTransferCertificates
def RA21 (p T z d : ℤ) : ℤ := (-1)*p*T*z + (-1)*T*z + (-1)*z
def RB21 (p T z d : ℤ) : ℤ := 1*T^2
def RR21 (T z d : ℤ) : ℤ := 1*T^2*z + 1*T^2*d + 1*T*z + 1*z
set_option maxHeartbeats 2000000 in
theorem certificate21 (p T z d : ℤ) :
 RR21 T z d = RA21 p T z d*(T*p^1-1)+RB21 p T z d*(1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR21 RA21 RB21
 ring
#print axioms certificate21
def RA22 (p T z d : ℤ) : ℤ := 1*p*T*z^2 + (-1)*T*z*d + (-1)*z^2
def RB22 (p T z d : ℤ) : ℤ := (-1)*p*T^2*z + 1*T^2*z + 1*T^2*d + 1*T*z
def RR22 (T z d : ℤ) : ℤ := 1*T^2*z^2 + 2*T^2*z*d + 1*T^2*d^2 + 1*T*z^2 + 2*T*z*d + 1*z^2
set_option maxHeartbeats 2000000 in
theorem certificate22 (p T z d : ℤ) :
 RR22 T z d = RA22 p T z d*(T*p^2-1)+RB22 p T z d*(1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR22 RA22 RB22
 ring
#print axioms certificate22
def RA41 (p T z d : ℤ) : ℤ := (-1)*p^3*T^3*z + (-1)*p^2*T^3*z + (-1)*p^2*T^2*z + (-1)*p*T^3*z + (-1)*p*T^2*z + (-1)*p*T*z + (-1)*T^3*z + (-1)*T^2*z + (-1)*T*z + (-1)*z
def RB41 (p T z d : ℤ) : ℤ := 1*T^4
def RR41 (T z d : ℤ) : ℤ := 1*T^4*z + 1*T^4*d + 1*T^3*z + 1*T^2*z + 1*T*z + 1*z
set_option maxHeartbeats 2000000 in
theorem certificate41 (p T z d : ℤ) :
 RR41 T z d = RA41 p T z d*(T*p^1-1)+RB41 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR41 RA41 RB41
 ring
#print axioms certificate41
def RA42 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2 + 1*p^3*T^2*z^2 + (-1)*p^2*T^3*z*d + (-1)*p^2*T*z^2 + (-1)*p*T^3*z*d + 1*p*T^2*z^2 + (-1)*T^3*z*d + (-1)*T^2*z*d + (-1)*T*z^2 + (-1)*z^2
def RB42 (p T z d : ℤ) : ℤ := (-1)*p*T^4*z + (-1)*p*T^3*z + 1*T^4*z + 1*T^4*d + 1*T^3*z + 1*T^2*z
def RR42 (T z d : ℤ) : ℤ := 1*T^4*z^2 + 2*T^4*z*d + 1*T^4*d^2 + 1*T^3*z^2 + 2*T^3*z*d + 1*T^2*z^2 + 2*T^2*z*d + 1*T*z^2 + 1*z^2
set_option maxHeartbeats 2000000 in
theorem certificate42 (p T z d : ℤ) :
 RR42 T z d = RA42 p T z d*(T*p^2-1)+RB42 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR42 RA42 RB42
 ring
#print axioms certificate42
def RA43 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2*d + (-1)*p^3*T^2*z^3 + (-1)*p^3*T*z^3 + 1*p^2*T^3*z^3 + 2*p^2*T^3*z^2*d + 1*p^2*T^2*z^2*d + (-1)*p*T^3*z*d^2 + (-1)*p*T^2*z^3 + (-1)*p*T^2*z^2*d + (-1)*T^3*z*d^2 + (-1)*T^2*z^3 + (-1)*T*z^3 + (-1)*z^3
def RB43 (p T z d : ℤ) : ℤ := (-1)*p^2*T^4*z*d + 1*p^2*T^3*z^2 + 1*p^2*T^2*z^2 + (-1)*p*T^4*z^2 + (-1)*p*T^4*z*d + (-1)*p*T^3*z^2 + (-1)*p*T^3*z*d + (-1)*p*T^2*z^2 + 1*T^4*z^2 + 2*T^4*z*d + 1*T^4*d^2 + 1*T^3*z^2 + 2*T^3*z*d
def RR43 (T z d : ℤ) : ℤ := 1*T^4*z^3 + 3*T^4*z^2*d + 3*T^4*z*d^2 + 1*T^4*d^3 + 1*T^3*z^3 + 3*T^3*z^2*d + 3*T^3*z*d^2 + 1*T^2*z^3 + 1*T*z^3 + 1*z^3
set_option maxHeartbeats 2000000 in
theorem certificate43 (p T z d : ℤ) :
 RR43 T z d = RA43 p T z d*(T*p^3-1)+RB43 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR43 RA43 RB43
 ring
#print axioms certificate43
def RA44 (p T z d : ℤ) : ℤ := 1*p^3*T^3*z^2*d^2 + 2*p^3*T^2*z^3*d + 1*p^3*T*z^4 + 1*p^2*T^3*z^3*d + 2*p^2*T^3*z^2*d^2 + 1*p^2*T^2*z^4 + 3*p^2*T^2*z^3*d + 1*p^2*T*z^4 + 1*p*T^3*z^4 + 3*p*T^3*z^3*d + 3*p*T^3*z^2*d^2 + 1*p*T^2*z^4 + 3*p*T^2*z^3*d + 1*p*T*z^4 + (-1)*T^3*z*d^3 + (-3)*T^2*z^2*d^2 + (-3)*T*z^3*d + (-1)*z^4
def RB44 (p T z d : ℤ) : ℤ := (-1)*p^3*T^4*z*d^2 + (-2)*p^3*T^3*z^2*d + (-1)*p^3*T^2*z^3 + (-1)*p^2*T^4*z^2*d + (-1)*p^2*T^4*z*d^2 + (-1)*p^2*T^3*z^3 + (-1)*p^2*T^3*z^2*d + (-1)*p*T^4*z^3 + (-2)*p*T^4*z^2*d + (-1)*p*T^4*z*d^2 + 1*T^4*z^3 + 3*T^4*z^2*d + 3*T^4*z*d^2 + 1*T^4*d^3 + 1*T^3*z^3 + 3*T^3*z^2*d + 3*T^3*z*d^2 + 1*T^2*z^3 + 3*T^2*z^2*d + 1*T*z^3
def RR44 (T z d : ℤ) : ℤ := 1*T^4*z^4 + 4*T^4*z^3*d + 6*T^4*z^2*d^2 + 4*T^4*z*d^3 + 1*T^4*d^4 + 1*T^3*z^4 + 4*T^3*z^3*d + 6*T^3*z^2*d^2 + 4*T^3*z*d^3 + 1*T^2*z^4 + 4*T^2*z^3*d + 6*T^2*z^2*d^2 + 1*T*z^4 + 4*T*z^3*d + 1*z^4
set_option maxHeartbeats 2000000 in
theorem certificate44 (p T z d : ℤ) :
 RR44 T z d = RA44 p T z d*(T*p^4-1)+RB44 p T z d*(1*p^4*z + 1*p^3*z + 1*p^2*z + 1*p*z + 1*z + 1*d) := by
 unfold RR44 RA44 RB44
 ring
#print axioms certificate44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem weighted_certificate (M E R A B G F : ℤ) (he : R=A*G+B*F)
 (hG : M∣G) (hF : M∣E*F) : M∣E*R := by
 rw [he, mul_add]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hG A) E) (by
   simpa [mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left hF B)
theorem weighted21 (M E p T z d : ℤ)
 (hG : M∣T*p^1-1) (hF : M∣E*(z*(1+p+p^2)+d)) : M∣E*RR21 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate21 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted21
theorem weighted22 (M E p T z d : ℤ)
 (hG : M∣T*p^2-1) (hF : M∣E*(z*(1+p+p^2)+d)) : M∣E*RR22 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate22 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted22
theorem weighted41 (M E p T z d : ℤ)
 (hG : M∣T*p^1-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR41 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate41 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted41
theorem weighted42 (M E p T z d : ℤ)
 (hG : M∣T*p^2-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR42 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate42 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted42
theorem weighted43 (M E p T z d : ℤ)
 (hG : M∣T*p^3-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR43 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate43 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted43
theorem weighted44 (M E p T z d : ℤ)
 (hG : M∣T*p^4-1) (hF : M∣E*(z*(1+p+p^2+p^3+p^4)+d)) : M∣E*RR44 T z d := by
 apply weighted_certificate M E _ _ _ _ _ (certificate44 p T z d) hG
 convert hF using 1 <;> ring
#print axioms weighted44
theorem table41 (T z d : ℤ) : RR41 T z d=(z+d)*T^4+z*T^3+z*T^2+z*T+z := by unfold RR41; ring
#print axioms table41
theorem table42 (T z d : ℤ) : RR42 T z d=(z+d)^2*T^4+((z+d)^2-d^2)*T^3+((z+d)^2-d^2)*T^2+z^2*T+z^2 := by unfold RR42; ring
#print axioms table42
theorem table43 (T z d : ℤ) : RR43 T z d=(z+d)^3*T^4+((z+d)^3-d^3)*T^3+z^3*T^2+z^3*T+z^3 := by unfold RR43; ring
#print axioms table43
theorem table44 (T z d : ℤ) : RR44 T z d=(z+d)^4*T^4+((z+d)^4-d^4)*T^3+z^2*(6*d^2+4*d*z+z^2)*T^2+z^3*(4*d+z)*T+z^4 := by unfold RR44; ring
#print axioms table44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem supplier_resultant21 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^1=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2)+d)) : r^v∣E*RR21 ((1-r)*h) z d := by
 apply weighted21
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant21
theorem supplier_resultant22 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^2=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2)+d)) : r^v∣E*RR22 ((1-r)*h) z d := by
 apply weighted22
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant22
theorem supplier_resultant41 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^1=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR41 ((1-r)*h) z d := by
 apply weighted41
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant41
theorem supplier_resultant42 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^2=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR42 ((1-r)*h) z d := by
 apply weighted42
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant42
theorem supplier_resultant43 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^3=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR43 ((1-r)*h) z d := by
 apply weighted43
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant43
theorem supplier_resultant44 (r h e E p z d : ℤ) (v : ℕ)
(hc : IsCoprime r h) (he : e=h*E)
(hgeo : (1-r)*h*p^4=1-r^(v+1))
(hbal : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d)) : r^v∣E*RR44 ((1-r)*h) z d := by
 apply weighted44
 · use -r
   rw [hgeo,pow_succ]
   ring
 · apply (hc.pow_left : IsCoprime (r^v) h).dvd_of_dvd_mul_left
   simpa only [he,mul_assoc] using hbal
#print axioms supplier_resultant44
theorem cancel_exact_valuation (r e0 R : ℤ) (v ν : ℕ)
 (hr : r≠0) (hv : ν≤v) (hc : IsCoprime r e0)
 (hd : r^v∣(r^ν*e0)*R) : r^(v-ν)∣R := by
 apply (hc.pow_left : IsCoprime (r^(v-ν)) e0).dvd_of_dvd_mul_left
 obtain ⟨k,hk⟩ := hd
 refine ⟨k,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero ν hr)
 calc
  r^ν*(e0*R)=(r^ν*e0)*R := by ring
  _=r^v*k := hk
  _=r^ν*(r^(v-ν)*k) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hv]
#print axioms cancel_exact_valuation
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem quartic_upper (h B c0 c1 c2 c3 c4 : ℤ) (hh : 1≤h) (hB : 0≤B)
 (h0 : c0≤B) (h1 : c1≤B) (h2 : c2≤B) (h3 : c3≤B) (h4 : c4≤B) :
 c4*h^4+c3*h^3+c2*h^2+c1*h+c0≤5*B*h^4 := by
 have hh0 : 0≤h := by omega
 have a : 1≤h^2 := by nlinarith
 have b : h≤h^2 := by nlinarith
 have c : h^2≤h^3 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (sq_nonneg h)]
 have d : h^3≤h^4 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (pow_nonneg hh0 3)]
 have b0 := h0.trans (by nlinarith [mul_nonneg hB (show 0≤h^4-1 by nlinarith)] : B≤B*h^4)
 have b1 := (mul_le_mul_of_nonneg_right h1 hh0).trans (mul_le_mul_of_nonneg_left (b.trans (c.trans d)) hB)
 have b2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans (mul_le_mul_of_nonneg_left (c.trans d) hB)
 have b3 := (mul_le_mul_of_nonneg_right h3 (pow_nonneg hh0 3)).trans (mul_le_mul_of_nonneg_left d hB)
 have b4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hh0 4)
 nlinarith only [b0,b1,b2,b3,b4]
theorem carry_upper (h B c0 c1 c2 c3 : ℤ) (hh : 1≤h) (hB : 0≤B)
 (h0 : c0≤B) (h1 : c1≤B) (h2 : c2≤B) (h3 : c3≤B) :
 c3*h^3+2*c2*h^2+3*c1*h+4*c0≤10*B*h^3 := by
 have hh0 : 0≤h := by omega
 have a : 1≤h^2 := by nlinarith
 have b : h≤h^2 := by nlinarith
 have c : h^2≤h^3 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (sq_nonneg h)]
 have b0 := h0.trans (by nlinarith [mul_nonneg hB (show 0≤h^3-1 by nlinarith)] : B≤B*h^3)
 have b1 := (mul_le_mul_of_nonneg_right h1 hh0).trans (mul_le_mul_of_nonneg_left (b.trans c) hB)
 have b2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans (mul_le_mul_of_nonneg_left c hB)
 have b3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hh0 3)
 nlinarith only [b0,b1,b2,b3]

def WW41 (h z d : ℤ) : ℤ := 1*h^3*z + 2*h^2*z + 3*h*z + 4*z
theorem positive_bounds41 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR41 h z d ∧ RR41 h z d≤5*h^4*(z+d)^1 ∧
 0<WW41 h z d ∧ WW41 h z d≤10*h^3*(z+d)^1 := by
 have hc0 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc1 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc2 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc3 : (1*z)≤(z+d)^1 := by
   have he : (0:ℤ)≤1*d := by positivity
   nlinarith only [he]
 have hc4 : (1*z + 1*d)≤(z+d)^1 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^1) (1*z) (1*z) (1*z) (1*z) (1*z + 1*d) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^1) (1*z) (1*z) (1*z) (1*z) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR41 WW41
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds41
def WW42 (h z d : ℤ) : ℤ := 1*h^3*z^2 + 2*h^3*z*d + 2*h^2*z^2 + 4*h^2*z*d + 3*h*z^2 + 4*z^2
theorem positive_bounds42 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR42 h z d ∧ RR42 h z d≤5*h^4*(z+d)^2 ∧
 0<WW42 h z d ∧ WW42 h z d≤10*h^3*(z+d)^2 := by
 have hc0 : (1*z^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤2*z*d + 1*d^2 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤2*z*d + 1*d^2 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^2 + 2*z*d)≤(z+d)^2 := by
   have he : (0:ℤ)≤1*d^2 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^2 + 2*z*d)≤(z+d)^2 := by
   have he : (0:ℤ)≤1*d^2 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^2 + 2*z*d + 1*d^2)≤(z+d)^2 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^2) (1*z^2) (1*z^2) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d + 1*d^2) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^2) (1*z^2) (1*z^2) (1*z^2 + 2*z*d) (1*z^2 + 2*z*d) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR42 WW42
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds42
def WW43 (h z d : ℤ) : ℤ := 1*h^3*z^3 + 3*h^3*z^2*d + 3*h^3*z*d^2 + 2*h^2*z^3 + 3*h*z^3 + 4*z^3
theorem positive_bounds43 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR43 h z d ∧ RR43 h z d≤5*h^4*(z+d)^3 ∧
 0<WW43 h z d ∧ WW43 h z d≤10*h^3*(z+d)^3 := by
 have hc0 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤3*z^2*d + 3*z*d^2 + 1*d^3 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^3 + 3*z^2*d + 3*z*d^2)≤(z+d)^3 := by
   have he : (0:ℤ)≤1*d^3 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^3 + 3*z^2*d + 3*z*d^2 + 1*d^3)≤(z+d)^3 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^3) (1*z^3) (1*z^3) (1*z^3) (1*z^3 + 3*z^2*d + 3*z*d^2) (1*z^3 + 3*z^2*d + 3*z*d^2 + 1*d^3) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^3) (1*z^3) (1*z^3) (1*z^3) (1*z^3 + 3*z^2*d + 3*z*d^2) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR43 WW43
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds43
def WW44 (h z d : ℤ) : ℤ := 1*h^3*z^4 + 4*h^3*z^3*d + 6*h^3*z^2*d^2 + 4*h^3*z*d^3 + 2*h^2*z^4 + 8*h^2*z^3*d + 12*h^2*z^2*d^2 + 3*h*z^4 + 12*h*z^3*d + 4*z^4
theorem positive_bounds44 (h z d : ℤ) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) :
 0<RR44 h z d ∧ RR44 h z d≤5*h^4*(z+d)^4 ∧
 0<WW44 h z d ∧ WW44 h z d≤10*h^3*(z+d)^4 := by
 have hc0 : (1*z^4)≤(z+d)^4 := by
   have he : (0:ℤ)≤4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc1 : (1*z^4 + 4*z^3*d)≤(z+d)^4 := by
   have he : (0:ℤ)≤6*z^2*d^2 + 4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc2 : (1*z^4 + 4*z^3*d + 6*z^2*d^2)≤(z+d)^4 := by
   have he : (0:ℤ)≤4*z*d^3 + 1*d^4 := by positivity
   nlinarith only [he]
 have hc3 : (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3)≤(z+d)^4 := by
   have he : (0:ℤ)≤1*d^4 := by positivity
   nlinarith only [he]
 have hc4 : (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4)≤(z+d)^4 := by
   have he : (0:ℤ)≤0 := by positivity
   nlinarith only [he]
 have hR := quartic_upper h ((z+d)^4) (1*z^4) (1*z^4 + 4*z^3*d) (1*z^4 + 4*z^3*d + 6*z^2*d^2) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3 + 1*d^4) hh (by positivity) hc0 hc1 hc2 hc3 hc4
 have hW := carry_upper h ((z+d)^4) (1*z^4) (1*z^4 + 4*z^3*d) (1*z^4 + 4*z^3*d + 6*z^2*d^2) (1*z^4 + 4*z^3*d + 6*z^2*d^2 + 4*z*d^3) hh (by positivity) hc0 hc1 hc2 hc3
 unfold RR44 WW44
 refine ⟨by positivity,?_,by positivity,?_⟩
 · nlinarith only [hR]
 · nlinarith only [hW]
#print axioms positive_bounds44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem second_carry_bound (r R W Q V : ℤ) (hr : 0<r) (hR : 0<R) (hW : 0<W)
 (hid : V*(1+4*r)=R+r*W+r^2*Q) (hd : r^2∣V) :
 r^2≤2*R ∨ r≤2*W := by
 obtain ⟨k,hk⟩ := hd
 have hj : r∣R := by
  refine ⟨r*k*(1+4*r)-W-r*Q,?_⟩
  nlinarith [hid]
 obtain ⟨j,hj⟩ := hj
 have hjp : 0<j := by nlinarith
 have hdj : r∣j+W := by
  refine ⟨k*(1+4*r)-Q,?_⟩
  have he : r*(j+W)=r*(r*(k*(1+4*r)-Q)) := by nlinarith [hid]
  exact mul_left_cancel₀ (ne_of_gt hr) he
 have hb := Int.le_of_dvd (show 0<j+W by omega) hdj
 by_cases hs : r≤2*W
 · exact Or.inr hs
 · left
   nlinarith
#print axioms second_carry_bound
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
def QQ41 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z + 4*r^3*h^4*d - 15*r^2*h^4*z - 15*r^2*h^4*d - 4*r^2*h^3*z + 20*r*h^4*z + 20*r*h^4*d + 11*r*h^3*z + 4*r*h^2*z - 10*h^4*z - 10*h^4*d - 9*h^3*z - 7*h^2*z - 4*h*z
theorem carry_identity41 (r h z d : ℤ) :
 RR41 ((1-r)*h) z d*(1+4*r)=RR41 h z d+r*WW41 h z d+r^2*QQ41 r h z d := by
 unfold RR41 WW41 QQ41
 ring
#print axioms carry_identity41
theorem second_carry41 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR41 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^1 ∨ r≤20*h^3*(z+d)^1 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds41 h z d hh hz hd
 have hc := second_carry_bound r (RR41 h z d) (WW41 h z d) (QQ41 r h z d)
   (RR41 ((1-r)*h) z d) hr hRp hWp (carry_identity41 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry41
def QQ42 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^2 + 8*r^3*h^4*z*d + 4*r^3*h^4*d^2 - 15*r^2*h^4*z^2 - 30*r^2*h^4*z*d - 15*r^2*h^4*d^2 - 4*r^2*h^3*z^2 - 8*r^2*h^3*z*d + 20*r*h^4*z^2 + 40*r*h^4*z*d + 20*r*h^4*d^2 + 11*r*h^3*z^2 + 22*r*h^3*z*d + 4*r*h^2*z^2 + 8*r*h^2*z*d - 10*h^4*z^2 - 20*h^4*z*d - 10*h^4*d^2 - 9*h^3*z^2 - 18*h^3*z*d - 7*h^2*z^2 - 14*h^2*z*d - 4*h*z^2
theorem carry_identity42 (r h z d : ℤ) :
 RR42 ((1-r)*h) z d*(1+4*r)=RR42 h z d+r*WW42 h z d+r^2*QQ42 r h z d := by
 unfold RR42 WW42 QQ42
 ring
#print axioms carry_identity42
theorem second_carry42 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR42 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^2 ∨ r≤20*h^3*(z+d)^2 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds42 h z d hh hz hd
 have hc := second_carry_bound r (RR42 h z d) (WW42 h z d) (QQ42 r h z d)
   (RR42 ((1-r)*h) z d) hr hRp hWp (carry_identity42 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry42
def QQ43 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^3 + 12*r^3*h^4*z^2*d + 12*r^3*h^4*z*d^2 + 4*r^3*h^4*d^3 - 15*r^2*h^4*z^3 - 45*r^2*h^4*z^2*d - 45*r^2*h^4*z*d^2 - 15*r^2*h^4*d^3 - 4*r^2*h^3*z^3 - 12*r^2*h^3*z^2*d - 12*r^2*h^3*z*d^2 + 20*r*h^4*z^3 + 60*r*h^4*z^2*d + 60*r*h^4*z*d^2 + 20*r*h^4*d^3 + 11*r*h^3*z^3 + 33*r*h^3*z^2*d + 33*r*h^3*z*d^2 + 4*r*h^2*z^3 - 10*h^4*z^3 - 30*h^4*z^2*d - 30*h^4*z*d^2 - 10*h^4*d^3 - 9*h^3*z^3 - 27*h^3*z^2*d - 27*h^3*z*d^2 - 7*h^2*z^3 - 4*h*z^3
theorem carry_identity43 (r h z d : ℤ) :
 RR43 ((1-r)*h) z d*(1+4*r)=RR43 h z d+r*WW43 h z d+r^2*QQ43 r h z d := by
 unfold RR43 WW43 QQ43
 ring
#print axioms carry_identity43
theorem second_carry43 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR43 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^3 ∨ r≤20*h^3*(z+d)^3 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds43 h z d hh hz hd
 have hc := second_carry_bound r (RR43 h z d) (WW43 h z d) (QQ43 r h z d)
   (RR43 ((1-r)*h) z d) hr hRp hWp (carry_identity43 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry43
def QQ44 (r h z d : ℤ) : ℤ := 4*r^3*h^4*z^4 + 16*r^3*h^4*z^3*d + 24*r^3*h^4*z^2*d^2 + 16*r^3*h^4*z*d^3 + 4*r^3*h^4*d^4 - 15*r^2*h^4*z^4 - 60*r^2*h^4*z^3*d - 90*r^2*h^4*z^2*d^2 - 60*r^2*h^4*z*d^3 - 15*r^2*h^4*d^4 - 4*r^2*h^3*z^4 - 16*r^2*h^3*z^3*d - 24*r^2*h^3*z^2*d^2 - 16*r^2*h^3*z*d^3 + 20*r*h^4*z^4 + 80*r*h^4*z^3*d + 120*r*h^4*z^2*d^2 + 80*r*h^4*z*d^3 + 20*r*h^4*d^4 + 11*r*h^3*z^4 + 44*r*h^3*z^3*d + 66*r*h^3*z^2*d^2 + 44*r*h^3*z*d^3 + 4*r*h^2*z^4 + 16*r*h^2*z^3*d + 24*r*h^2*z^2*d^2 - 10*h^4*z^4 - 40*h^4*z^3*d - 60*h^4*z^2*d^2 - 40*h^4*z*d^3 - 10*h^4*d^4 - 9*h^3*z^4 - 36*h^3*z^3*d - 54*h^3*z^2*d^2 - 36*h^3*z*d^3 - 7*h^2*z^4 - 28*h^2*z^3*d - 42*h^2*z^2*d^2 - 4*h*z^4 - 16*h*z^3*d
theorem carry_identity44 (r h z d : ℤ) :
 RR44 ((1-r)*h) z d*(1+4*r)=RR44 h z d+r*WW44 h z d+r^2*QQ44 r h z d := by
 unfold RR44 WW44 QQ44
 ring
#print axioms carry_identity44
theorem second_carry44 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r^2∣RR44 ((1-r)*h) z d) :
 r^2≤10*h^4*(z+d)^4 ∨ r≤20*h^3*(z+d)^4 := by
 obtain ⟨hRp,hRb,hWp,hWb⟩ := positive_bounds44 h z d hh hz hd
 have hc := second_carry_bound r (RR44 h z d) (WW44 h z d) (QQ44 r h z d)
   (RR44 ((1-r)*h) z d) hr hRp hWp (carry_identity44 r h z d) hv
 rcases hc with hc | hc
 · left; linarith
 · right; linarith
#print axioms second_carry44
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem square_supplier_numeric (r h L P : ℤ) (hr : 0≤r) (hh : 1≤h) (hL : 1≤L)
 (hs : 2*h*P≤3*r^2)
 (hc : r^2≤10*h^4*L ∨ r≤20*h^3*L) :
 P≤600*h^5*L^2 := by
 have hh0 : 0<h := by omega
 have hL0 : 0<L := by omega
 rcases hc with hc | hc
 · have hp : P≤15*h^3*L := by
     nlinarith only [hs,hc,hh0]
   have ha : 1≤h^2 := by nlinarith
   have hb : L≤h^2*L^2 := by
     nlinarith [mul_nonneg (show 0≤h^2-1 by omega) (sq_nonneg L)]
   have hm := mul_le_mul_of_nonneg_left hb (show 0≤h^3 by positivity)
   have hn : 0≤h^5*L^2 := by positivity
   nlinarith only [hp,hm,hn]
 · have hb : 0≤20*h^3*L := by positivity
   have hsq : r^2≤400*h^6*L^2 := by nlinarith only [sq_nonneg (20*h^3*L-r),hc,hr,hb]
   nlinarith only [hs,hsq,hh0]
#print axioms square_supplier_numeric
theorem square_supplier_geometric_bound (r h P : ℤ) (hr : 3≤r)
 (he : h*P=r^2+r+1) : 2*h*P≤3*r^2 := by
 nlinarith
#print axioms square_supplier_geometric_bound
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates

theorem square_supplier41 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^1=r^2+r+1) (hv : r^2∣RR41 ((1-r)*h) z d) :
 p^1≤600*h^5*(z+d)^2 := by
 have hc := second_carry41 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^1) (p^1) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^1) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier41
theorem weighted_square_supplier41 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^1=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR41 ((1-r)*h) z d) :
 p^1≤600*h^5*(z+d)^2 :=
 square_supplier41 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier41

theorem square_supplier42 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^2=r^2+r+1) (hv : r^2∣RR42 ((1-r)*h) z d) :
 p^2≤600*h^5*(z+d)^4 := by
 have hc := second_carry42 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^2) (p^2) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^2) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier42
theorem weighted_square_supplier42 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^2=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR42 ((1-r)*h) z d) :
 p^2≤600*h^5*(z+d)^4 :=
 square_supplier42 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier42

theorem square_supplier43 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^3=r^2+r+1) (hv : r^2∣RR43 ((1-r)*h) z d) :
 p^3≤600*h^5*(z+d)^6 := by
 have hc := second_carry43 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^3) (p^3) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^3) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier43
theorem weighted_square_supplier43 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^3=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR43 ((1-r)*h) z d) :
 p^3≤600*h^5*(z+d)^6 :=
 square_supplier43 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier43

theorem square_supplier44 (r h z d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^4=r^2+r+1) (hv : r^2∣RR44 ((1-r)*h) z d) :
 p^4≤600*h^5*(z+d)^8 := by
 have hc := second_carry44 r h z d (by omega) hh hz hd hv
 have hb := square_supplier_numeric r h ((z+d)^4) (p^4) (by omega) hh
   (by exact one_le_pow₀ (by omega : (1:ℤ)≤z+d))
   (square_supplier_geometric_bound r h (p^4) hr he) hc
 convert hb using 1 <;> ring
#print axioms square_supplier44
theorem weighted_square_supplier44 (r h z d p E : ℤ) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (he : h*p^4=r^2+r+1) (hc : IsCoprime r E)
 (hv : r^2∣E*RR44 ((1-r)*h) z d) :
 p^4≤600*h^5*(z+d)^8 :=
 square_supplier44 r h z d p hr hh hz hd he (hc.pow_left.dvd_of_dvd_mul_left hv)
#print axioms weighted_square_supplier44
end MultiplierTransferCertificates
namespace MultiplierTransferResultants
def F (z d p : ℤ) : ℤ := z*(1+p+p^2+p^3+p^4)+d
def R1 (z d T : ℤ) : ℤ := (z+d)*T^4+z*T^3+z*T^2+z*T+z
def B1 (z T p : ℤ) : ℤ :=
 z*((T*p)^3+(T*p)^2+T*p+1+T*((T*p)^2+T*p+1)+T^2*(T*p+1)+T^3)
theorem certificate_k1 (z d T p : ℤ) :
 T^4*F z d p-R1 z d T=(T*p-1)*B1 z T p := by
 unfold F R1 B1
 ring
theorem weighted_resultant_k1 (M E z d T p : ℤ)
 (hF : M∣E*F z d p) (hT : M∣T*p-1) : M∣E*R1 z d T := by
 have he : E*R1 z d T=T^4*(E*F z d p)-E*((T*p-1)*B1 z T p) := by
   have hi := certificate_k1 z d T p
   calc
    E*R1 z d T=E*(T^4*F z d p-(T*p-1)*B1 z T p) := by rw [←hi]; ring
    _=T^4*(E*F z d p)-E*((T*p-1)*B1 z T p) := by ring
 rw [he]
 exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hT _) _)

def T1 (h : ℤ) := h^3+2*h^2+3*h+4
def T2 (h : ℤ) := h^3+3*h^2+6*h+10
def CarryQ (r h z d : ℤ) := - 20*h^4*z + 45*r*h^4*z - 36*r^2*h^4*z + 10*r^3*h^4*z - 20*h^4*d + 45*r*h^4*d - 36*r^2*h^4*d + 10*r^3*h^4*d - 19*h^3*z + 26*r*h^3*z - 10*r^2*h^3*z - 16*h^2*z + 10*r*h^2*z - 10*h*z
theorem third_carry_identity (r h z d : ℤ) :
 R1 z d ((1-r)*h)*(1+4*r+10*r^2)=
 R1 z d h+r*z*T1 h+r^2*z*T2 h+r^3*CarryQ r h z d := by
 unfold R1 T1 T2 CarryQ
 ring
theorem third_carry_divisibility (r h z d : ℤ)
 (hd : r^3∣R1 z d ((1-r)*h)) :
 r^3∣R1 z d h+r*z*T1 h+r^2*z*T2 h := by
 have hm := dvd_mul_of_dvd_left hd (1+4*r+10*r^2)
 have hs := dvd_sub hm (dvd_mul_right (r^3) (CarryQ r h z d))
 rw [third_carry_identity] at hs
 simpa using hs
#print axioms certificate_k1
#print axioms weighted_resultant_k1
#print axioms third_carry_identity
#print axioms third_carry_divisibility
end MultiplierTransferResultants

namespace MultiplierTransferResultants
open Finset ArithmeticFunction
theorem numerator_gt_denominator (m x U D : ℕ) (hm : 0<m) (hD : 0<D)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) : D<U := by
 have hs : m≤sigma 1 m := by
   rw [sigma_one_apply]
   exact Finset.single_le_sum (fun i hi => Nat.zero_le i) (Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩)
 by_contra h
 have hud : U≤D := by omega
 have h1 := Nat.mul_le_mul_right (x*m) hud
 have h2 := Nat.mul_le_mul_left (D*(x+1)) hs
 have h3 := Nat.mul_pos hD hm
 nlinarith
theorem multiplier_prime_divides_sigma (m x U D P : ℕ) (hm : 0<m) (hD : 0<D)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) : P∣sigma 1 m := by
 have hdu := numerator_gt_denominator m x U D hm hD he
 have hnotD : ¬P∣D := fun hh => by have := Nat.le_of_dvd hD hh; omega
 have hnotx : ¬P∣x+1 := by
   intro hh
   have h1 : P∣1 := by simpa using Nat.dvd_sub hh hPx
   exact hP.not_dvd_one h1
 have hpbal : P∣D*((x+1)*sigma 1 m) := by
   rw [←he]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPx m) U
 exact (hP.dvd_mul.mp ((hP.dvd_mul.mp hpbal).resolve_left hnotD)).resolve_left hnotx

theorem prime_dvd_product {α : Type*} [DecidableEq α] (s : Finset α)
 (f : α→ℕ) (P : ℕ) (hP : P.Prime) (hd : P∣∏r∈s,f r) :
 ∃r∈s,P∣f r := by
 induction s using Finset.induction_on with
 | empty => simp [hP.not_dvd_one] at hd
 | @insert a s ha ih =>
   rw [prod_insert ha,hP.dvd_mul] at hd
   rcases hd with h | h
   · exact ⟨a,by simp,h⟩
   · obtain ⟨r,hr,hh⟩ := ih h
     exact ⟨r,by simp [hr],hh⟩
theorem supplier_exists (m x U D P : ℕ) (hm : 0<m) (hD : 0<D)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) :
 ∃p∈m.primeFactors,P∣sigma 1 (p^(m.factorization p)) := by
 have hs := multiplier_prime_divides_sigma m x U D P hm hD hP hPx hUP he
 rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne'] at hs
 simp only [Nat.mul_one] at hs
 obtain ⟨p,hp,hd⟩ := prime_dvd_product m.primeFactors
   (fun p => ∑i∈range (m.factorization p+1),p^i) P hP hs
 refine ⟨p,hp,?_⟩
 rwa [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
#print axioms numerator_gt_denominator
#print axioms multiplier_prime_divides_sigma
#print axioms supplier_exists
end MultiplierTransferResultants

namespace MultiplierTransferResultants
open ArithmeticFunction
theorem supplier_data (m x U D P : ℕ) (hm : 0<m) (hD : 0<D) (hsq : IsSquare m)
 (hP : P.Prime) (hPx : P∣x) (hUP : U<P)
 (he : U*(x*m)=D*((x+1)*sigma 1 m)) :
 ∃p a d A : ℕ, p.Prime ∧ 0<a ∧ Even a ∧ 0<d ∧ 0<A ∧
 IsSquare A ∧ p.Coprime A ∧ m=p^a*A ∧ sigma 1 (p^a)=d*P := by
 obtain ⟨p,hp,hd⟩ := supplier_exists m x U D P hm hD hP hPx hUP he
 have hpp := Nat.prime_of_mem_primeFactors hp
 obtain ⟨d,hd⟩ := hd
 have ha := hpp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
 have hdpos : 0<d := by
   have hpows := sigma_pos 1 (p^m.factorization p) (pow_ne_zero _ hpp.ne_zero)
   rw [hd] at hpows
   by_contra hz
   have : d=0 := by omega
   simp [this] at hpows
 refine ⟨p,m.factorization p,d,ordCompl[p] m,hpp,ha,
   Nat.isSquare_iff_even_factorization.mp hsq p hpp,hdpos,
   Nat.ordCompl_pos p hm.ne',?_,Nat.coprime_ordCompl hpp hm.ne',
   (Nat.ordProj_mul_ordCompl_eq_self m p).symm,by simpa [Nat.mul_comm] using hd⟩
 apply Nat.isSquare_iff_even_factorization.mpr
 intro r hr
 rw [Nat.factorization_ordCompl]
 by_cases hh : r=p
 · subst r
   simp
 · rw [Finsupp.erase_ne hh]
   exact Nat.isSquare_iff_even_factorization.mp hsq r hr
#print axioms supplier_data
end MultiplierTransferResultants

namespace MultiplierTransferResultants
set_option maxHeartbeats 2000000 in
theorem third_carry_bound (r h z d : ℤ)
 (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hdiv : r^3∣R1 z d ((1-r)*h)) : r≤20*(z+d)*h^2 := by
 by_contra hlarge
 have hl : 20*(z+d)*h^2<r := by omega
 obtain ⟨k,hk⟩ := third_carry_divisibility r h z d hdiv
 let j := r^2*k-z*T1 h-r*z*T2 h
 let l := r*k-z*T2 h
 have hj : r*j=R1 z d h := by dsimp [j]; nlinarith [hk]
 have hll : r*l=j+z*T1 h := by dsimp [l,j]; ring
 have hsdiv : r∣l-j+z*(h^2+3*h+6) := by
   use k-l
   dsimp [l,j]
   unfold T1 T2
   ring
 have hh0 : 0<h := by omega
 have hh2 : h≤h^2 := by nlinarith
 have hh23 : h^2≤h^3 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (sq_nonneg h)]
 have hh34 : h^3≤h^4 := by nlinarith [mul_nonneg (by omega : 0≤h-1) (pow_nonneg (by omega : 0≤h) 3)]
 have hz0 : 0≤z := by omega
 have hL0 : 0≤z+d := by omega
 have hRpos : 0<R1 z d h := by unfold R1; positivity
 have hjpos : 0<j := by nlinarith
 have hTpos : 0<T1 h := by unfold T1; positivity
 have hlpos : 0<l := by nlinarith [mul_pos (by omega : 0<z) hTpos]
 have hsum : h^3+h^2+h+1≤4*h^4 := by nlinarith
 have hRu : R1 z d h≤5*(z+d)*h^4 := by
   unfold R1
   nlinarith [mul_le_mul_of_nonneg_left hsum hz0, mul_nonneg (by omega : 0≤d) (pow_nonneg (by omega : 0≤h) 4)]
 have hj4 : 4*j<h^2 := by
   by_contra hc
   have he : h^2≤4*j := by omega
   have ha := mul_lt_mul_of_pos_right hl hjpos
   have hb := mul_le_mul_of_nonneg_left he (show 0≤5*(z+d)*h^2 by positivity)
   nlinarith
 have hTup : T1 h≤10*h^3 := by unfold T1; nlinarith
 have hRhs : j+z*T1 h≤11*(z+d)*h^4 := by
   have a := mul_le_mul_of_nonneg_left hTup hz0
   have b := mul_le_mul_of_nonneg_left hh34 (show 0≤10*z by omega)
   have c := mul_nonneg (show 0≤z+d-1 by omega) (pow_nonneg (show 0≤h by omega) 4)
   have e := mul_nonneg (show 0≤10*d by omega) (pow_nonneg (show 0≤h by omega) 4)
   nlinarith
 have hlh : l<h^2 := by
   by_contra hc
   have ha := mul_le_mul_of_nonneg_left (show h^2≤l by omega) (le_of_lt hr)
   have hb := mul_lt_mul_of_pos_right hl (pow_pos hh0 2)
   have hp : 0<(z+d)*h^4 := by positivity
   nlinarith
 have hpoly : h^2+3*h+6≤10*h^2 := by nlinarith
 have hslow : 0<l-j+z*(h^2+3*h+6) := by
   have he := mul_nonneg (show 0≤z-1 by omega) (show 0≤h^2+3*h+6 by positivity)
   nlinarith
 have hsupper : l-j+z*(h^2+3*h+6)<r := by
   have he := mul_le_mul_of_nonneg_left hpoly hz0
   have hd2 := mul_nonneg (show 0≤10*d-1 by omega) (sq_nonneg h)
   nlinarith
 have := Int.le_of_dvd hslow hsdiv
 omega
#print axioms third_carry_bound
end MultiplierTransferResultants
namespace MultiplierTransferCertificates
theorem drop_power (r R : ℤ) (n m : ℕ) (hm : m≤n) (hd : r^n∣R) : r^m∣R := by
 obtain ⟨a,ha⟩ := hd
 refine ⟨r^(n-m)*a,?_⟩
 rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hm]
 exact ha

theorem first_carry41 (r h z d : ℤ) (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hv : r∣RR41 ((1-r)*h) z d) : r≤5*h^4*(z+d) := by
 obtain ⟨a,ha⟩ := hv
 have hi := carry_identity41 r h z d
 have hdiv : r∣RR41 h z d := by
  refine ⟨a*(1+4*r)-WW41 h z d-r*QQ41 r h z d,?_⟩
  rw [ha] at hi
  nlinarith only [hi]
 obtain ⟨hp,hb,_,_⟩ := positive_bounds41 h z d hh hz hd
 have hl := Int.le_of_dvd hp hdiv
 simpa using hl.trans hb

theorem valuation_first_carry (r h z d e0 : ℤ) (v ν : ℕ)
 (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) (hν : ν<v)
 (hc : IsCoprime r e0) (hv : r^v∣(r^ν*e0)*RR41 ((1-r)*h) z d) :
 r≤5*h^4*(z+d) := by
 have hn : ν≤v := by omega
 have hcan := cancel_exact_valuation r e0 (RR41 ((1-r)*h) z d) v ν (ne_of_gt hr) hn hc hv
 have hdrop := drop_power r (RR41 ((1-r)*h) z d) (v-ν) 1 (by omega) hcan
 exact first_carry41 r h z d hr hh hz hd (by simpa using hdrop)
#print axioms valuation_first_carry

theorem valuation_third_carry (r h z d e0 : ℤ) (v ν : ℕ)
 (hr : 0<r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d) (hν : ν+3≤v)
 (hc : IsCoprime r e0) (hv : r^v∣(r^ν*e0)*RR41 ((1-r)*h) z d) :
 r≤20*(z+d)*h^2 := by
 have hn : ν≤v := by omega
 have hcan := cancel_exact_valuation r e0 (RR41 ((1-r)*h) z d) v ν (ne_of_gt hr) hn hc hv
 have hdrop := drop_power r (RR41 ((1-r)*h) z d) (v-ν) 3 (by omega) hcan
 have heq : RR41 ((1-r)*h) z d=MultiplierTransferResultants.R1 z d ((1-r)*h) := by
  unfold RR41 MultiplierTransferResultants.R1
  ring
 rw [heq] at hdrop
 exact MultiplierTransferResultants.third_carry_bound r h z d hr hh hz hd hdrop
#print axioms valuation_third_carry
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
open Nat
theorem factorization_first_carry (r E : ℕ) (h z d : ℤ) (v : ℕ)
 (hr : r.Prime) (hE : E≠0) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hν : E.factorization r<v)
 (hv : (r:ℤ)^v∣(E:ℤ)*RR41 ((1-(r:ℤ))*h) z d) :
 (r:ℤ)≤5*h^4*(z+d) := by
 have he : (E:ℤ)=(r:ℤ)^(E.factorization r)*(ordCompl[r] E:ℤ) := by
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self E r).symm
 rw [he] at hv
 exact valuation_first_carry (r:ℤ) h z d (ordCompl[r] E:ℤ) v (E.factorization r)
   (by exact_mod_cast hr.pos) hh hz hd hν
   (Nat.coprime_ordCompl hr hE).isCoprime hv
#print axioms factorization_first_carry

theorem factorization_third_carry (r E : ℕ) (h z d : ℤ) (v : ℕ)
 (hr : r.Prime) (hE : E≠0) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hν : E.factorization r+3≤v)
 (hv : (r:ℤ)^v∣(E:ℤ)*RR41 ((1-(r:ℤ))*h) z d) :
 (r:ℤ)≤20*(z+d)*h^2 := by
 have he : (E:ℤ)=(r:ℤ)^(E.factorization r)*(ordCompl[r] E:ℤ) := by
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self E r).symm
 rw [he] at hv
 exact valuation_third_carry (r:ℤ) h z d (ordCompl[r] E:ℤ) v (E.factorization r)
   (by exact_mod_cast hr.pos) hh hz hd hν
   (Nat.coprime_ordCompl hr hE).isCoprime hv
#print axioms factorization_third_carry
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem prime_carry_upper41 (h d : ℤ) (hh : 1≤h) (hd : 1≤d) :
 WW41 h 1 d≤70*h^3*d^0 := by
 have hc0 : (1)≤7*d^0 := by nlinarith [sq_nonneg (d-1)]
 have hc1 : (1)≤7*d^0 := by nlinarith [sq_nonneg (d-1)]
 have hc2 : (1)≤7*d^0 := by nlinarith [sq_nonneg (d-1)]
 have hc3 : (1)≤7*d^0 := by nlinarith [sq_nonneg (d-1)]
 have hw := carry_upper h (7*d^0) (1) (1) (1) (1) hh (by positivity) hc0 hc1 hc2 hc3
 unfold WW41
 nlinarith only [hw]
#print axioms prime_carry_upper41
theorem prime_square_alternatives41 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d)
 (he : h*p^1=r^2+r+1) (hv : r^2∣RR41 ((1-r)*h) 1 d) :
 p^1≤30*h^3*d^1 ∨ p^1≤29400*h^5*d^0 := by
 obtain ⟨hRp,hRb,hWp,_⟩ := positive_bounds41 h 1 d hh (by omega) hd
 have hWb := prime_carry_upper41 h d hh hd
 have hc := second_carry_bound r (RR41 h 1 d) (WW41 h 1 d) (QQ41 r h 1 d)
   (RR41 ((1-r)*h) 1 d) (by omega) hRp hWp (carry_identity41 r h 1 d) hv
 have hs := square_supplier_geometric_bound r h (p^1) hr he
 have hh0 : 0<h := by omega
 rcases hc with hc | hc
 · left
   have hdPow : (1+d)^1≤2*d^1 := by
    nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]
   have hm := mul_le_mul_of_nonneg_left hdPow (show 0≤5*h^4 by positivity)
   nlinarith only [hm,hRb,hc,hs,hh0]
 · right
   have hb : r≤140*h^3*d^0 := by linarith
   have h0 : 0≤140*h^3*d^0 := by positivity
   have hsq : r^2≤19600*h^6*d^0 := by
    nlinarith [sq_nonneg (140*h^3*d^0-r)]
   nlinarith only [hs,hsq,hh0]
#print axioms prime_square_alternatives41
theorem prime_carry_upper42 (h d : ℤ) (hh : 1≤h) (hd : 1≤d) :
 WW42 h 1 d≤70*h^3*d^1 := by
 have hc0 : (1)≤7*d^1 := by nlinarith [sq_nonneg (d-1)]
 have hc1 : (1)≤7*d^1 := by nlinarith [sq_nonneg (d-1)]
 have hc2 : (2*d + 1)≤7*d^1 := by nlinarith [sq_nonneg (d-1)]
 have hc3 : (2*d + 1)≤7*d^1 := by nlinarith [sq_nonneg (d-1)]
 have hw := carry_upper h (7*d^1) (1) (1) (2*d + 1) (2*d + 1) hh (by positivity) hc0 hc1 hc2 hc3
 unfold WW42
 nlinarith only [hw]
#print axioms prime_carry_upper42
theorem prime_square_alternatives42 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d)
 (he : h*p^2=r^2+r+1) (hv : r^2∣RR42 ((1-r)*h) 1 d) :
 p^2≤60*h^3*d^2 ∨ p^2≤29400*h^5*d^2 := by
 obtain ⟨hRp,hRb,hWp,_⟩ := positive_bounds42 h 1 d hh (by omega) hd
 have hWb := prime_carry_upper42 h d hh hd
 have hc := second_carry_bound r (RR42 h 1 d) (WW42 h 1 d) (QQ42 r h 1 d)
   (RR42 ((1-r)*h) 1 d) (by omega) hRp hWp (carry_identity42 r h 1 d) hv
 have hs := square_supplier_geometric_bound r h (p^2) hr he
 have hh0 : 0<h := by omega
 rcases hc with hc | hc
 · left
   have hdPow : (1+d)^2≤4*d^2 := by
    nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]
   have hm := mul_le_mul_of_nonneg_left hdPow (show 0≤5*h^4 by positivity)
   nlinarith only [hm,hRb,hc,hs,hh0]
 · right
   have hb : r≤140*h^3*d^1 := by linarith
   have h0 : 0≤140*h^3*d^1 := by positivity
   have hsq : r^2≤19600*h^6*d^2 := by
    nlinarith [sq_nonneg (140*h^3*d^1-r)]
   nlinarith only [hs,hsq,hh0]
#print axioms prime_square_alternatives42
theorem prime_carry_upper43 (h d : ℤ) (hh : 1≤h) (hd : 1≤d) :
 WW43 h 1 d≤70*h^3*d^2 := by
 have hc0 : (1)≤7*d^2 := by nlinarith [sq_nonneg (d-1)]
 have hc1 : (1)≤7*d^2 := by nlinarith [sq_nonneg (d-1)]
 have hc2 : (1)≤7*d^2 := by nlinarith [sq_nonneg (d-1)]
 have hc3 : (3*d^2 + 3*d + 1)≤7*d^2 := by nlinarith [sq_nonneg (d-1)]
 have hw := carry_upper h (7*d^2) (1) (1) (1) (3*d^2 + 3*d + 1) hh (by positivity) hc0 hc1 hc2 hc3
 unfold WW43
 nlinarith only [hw]
#print axioms prime_carry_upper43
theorem prime_square_alternatives43 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d)
 (he : h*p^3=r^2+r+1) (hv : r^2∣RR43 ((1-r)*h) 1 d) :
 p^3≤120*h^3*d^3 ∨ p^3≤29400*h^5*d^4 := by
 obtain ⟨hRp,hRb,hWp,_⟩ := positive_bounds43 h 1 d hh (by omega) hd
 have hWb := prime_carry_upper43 h d hh hd
 have hc := second_carry_bound r (RR43 h 1 d) (WW43 h 1 d) (QQ43 r h 1 d)
   (RR43 ((1-r)*h) 1 d) (by omega) hRp hWp (carry_identity43 r h 1 d) hv
 have hs := square_supplier_geometric_bound r h (p^3) hr he
 have hh0 : 0<h := by omega
 rcases hc with hc | hc
 · left
   have hdPow : (1+d)^3≤8*d^3 := by
    nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]
   have hm := mul_le_mul_of_nonneg_left hdPow (show 0≤5*h^4 by positivity)
   nlinarith only [hm,hRb,hc,hs,hh0]
 · right
   have hb : r≤140*h^3*d^2 := by linarith
   have h0 : 0≤140*h^3*d^2 := by positivity
   have hsq : r^2≤19600*h^6*d^4 := by
    nlinarith [sq_nonneg (140*h^3*d^2-r)]
   nlinarith only [hs,hsq,hh0]
#print axioms prime_square_alternatives43
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem power_mono_one (x : ℤ) (hx : 1≤x) (a b : ℕ) (hab : a≤b) : x^a≤x^b := by
 calc
  x^a=x^a*1 := by ring
  _≤x^a*x^(b-a) := mul_le_mul_of_nonneg_left (one_le_pow₀ hx) (by positivity)
  _=x^b := by rw [←pow_add,Nat.add_sub_of_le hab]
theorem cube_mono (a b : ℤ) (ha : 0≤a) (hb : a≤b) : a^3≤b^3 := by
 have hb0 : 0≤b := by omega
 have hpos : 0≤b^2+b*a+a^2 := by positivity
 have hm := mul_nonneg (show 0≤b-a by omega) hpos
 nlinarith only [hm]

theorem prime_square_power41 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) (hp : 0≤p)
 (he : h*p^1=r^2+r+1) (hv : r^2∣RR41 ((1-r)*h) 1 d) :
 p^3≤29400^3*h^15*d^4 := by
 have hc := prime_square_alternatives41 r h d p hr hh hd he hv
 rcases hc with hc | hc
 · have hcub := cube_mono (p^1) (30*h^3*d^1) (by positivity) hc
   have hm := mul_le_mul (power_mono_one h hh 9 15 (by omega))
     (power_mono_one d hd 3 4 (by omega)) (by positivity) (by positivity)
   have hn : 0≤h^15*d^4 := by positivity
   nlinarith only [hcub,hm,hn]
 · have hcub := cube_mono (p^1) (29400*h^5*d^0) (by positivity) hc
   have hm := mul_le_mul_of_nonneg_left
     (power_mono_one d hd 0 4 (by omega)) (show 0≤h^15 by positivity)
   nlinarith only [hcub,hm]
#print axioms prime_square_power41

theorem prime_square_power42 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) (hp : 0≤p)
 (he : h*p^2=r^2+r+1) (hv : r^2∣RR42 ((1-r)*h) 1 d) :
 p^6≤29400^3*h^15*d^8 := by
 have hc := prime_square_alternatives42 r h d p hr hh hd he hv
 rcases hc with hc | hc
 · have hcub := cube_mono (p^2) (60*h^3*d^2) (by positivity) hc
   have hm := mul_le_mul (power_mono_one h hh 9 15 (by omega))
     (power_mono_one d hd 6 8 (by omega)) (by positivity) (by positivity)
   have hn : 0≤h^15*d^8 := by positivity
   nlinarith only [hcub,hm,hn]
 · have hcub := cube_mono (p^2) (29400*h^5*d^2) (by positivity) hc
   have hm := mul_le_mul_of_nonneg_left
     (power_mono_one d hd 6 8 (by omega)) (show 0≤h^15 by positivity)
   nlinarith only [hcub,hm]
#print axioms prime_square_power42

theorem prime_square_power43 (r h d p : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) (hp : 0≤p)
 (he : h*p^3=r^2+r+1) (hv : r^2∣RR43 ((1-r)*h) 1 d) :
 p^9≤29400^3*h^15*d^12 := by
 have hc := prime_square_alternatives43 r h d p hr hh hd he hv
 rcases hc with hc | hc
 · have hcub := cube_mono (p^3) (120*h^3*d^3) (by positivity) hc
   have hm := mul_le_mul (power_mono_one h hh 9 15 (by omega))
     (power_mono_one d hd 9 12 (by omega)) (by positivity) (by positivity)
   have hn : 0≤h^15*d^12 := by positivity
   nlinarith only [hcub,hm,hn]
 · have hcub := cube_mono (p^3) (29400*h^5*d^4) (by positivity) hc
   have hm := mul_le_mul_of_nonneg_left
     (power_mono_one d hd 12 12 (by omega)) (show 0≤h^15 by positivity)
   nlinarith only [hcub,hm]
#print axioms prime_square_power43
end MultiplierTransferCertificates

namespace MultiplierTransferCertificates
theorem geometric_identity (r : ℤ) (n : ℕ) :
 (1-r)*Finset.sum (Finset.range n) (fun i => r^i)=1-r^n := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ,pow_succ]
   nlinarith only [ih]

theorem balanced_supplier41 (r h e p z d U A P : ℤ) (v : ℕ)
 (hs : h*p=Finset.sum (Finset.range (v+1)) (fun i => r^i))
 (hp : 1+p+p^2+p^3+p^4=d*P)
 (he : e*d*(z*P+1)=U*z*A) (hA : r^v∣A) :
 r^v∣e*RR41 ((1-r)*h) z d := by
 have hgeo : (1-r)*h*p=1-r^(v+1) := by
  calc
   (1-r)*h*p=(1-r)*(h*p) := by ring
   _=1-r^(v+1) := by rw [hs]; exact geometric_identity r (v+1)
 have hG : r^v∣((1-r)*h)*p^1-1 := by
  refine ⟨-r,?_⟩
  rw [pow_succ] at hgeo
  nlinarith only [hgeo]
 have hF : r^v∣e*(z*(1+p+p^2+p^3+p^4)+d) := by
  obtain ⟨a,ha⟩ := hA
  refine ⟨U*z*a,?_⟩
  rw [hp]
  calc
   e*(z*(d*P)+d)=e*d*(z*P+1) := by ring
   _=U*z*A := he
   _=r^v*(U*z*a) := by rw [ha]; ring
 exact weighted41 (r^v) e p ((1-r)*h) z d hG hF
#print axioms balanced_supplier41

theorem balanced_supplier_third_carry (r e : ℕ) (h p z d U A P : ℤ) (v : ℕ)
 (hr : r.Prime) (he0 : e≠0) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hν : e.factorization r+3≤v)
 (hs : h*p=Finset.sum (Finset.range (v+1)) (fun i => (r:ℤ)^i))
 (hp : 1+p+p^2+p^3+p^4=d*P)
 (he : (e:ℤ)*d*(z*P+1)=U*z*A) (hA : (r:ℤ)^v∣A) :
 (r:ℤ)≤20*(z+d)*h^2 := by
 exact factorization_third_carry r e h z d v hr he0 hh hz hd hν
   (balanced_supplier41 (r:ℤ) h (e:ℤ) p z d U A P v hs hp he hA)
#print axioms balanced_supplier_third_carry

theorem balanced_supplier_first_carry (r e : ℕ) (h p z d U A P : ℤ) (v : ℕ)
 (hr : r.Prime) (he0 : e≠0) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hν : e.factorization r<v)
 (hs : h*p=Finset.sum (Finset.range (v+1)) (fun i => (r:ℤ)^i))
 (hp : 1+p+p^2+p^3+p^4=d*P)
 (he : (e:ℤ)*d*(z*P+1)=U*z*A) (hA : (r:ℤ)^v∣A) :
 (r:ℤ)≤5*h^4*(z+d) := by
 exact factorization_first_carry r e h z d v hr he0 hh hz hd hν
   (balanced_supplier41 (r:ℤ) h (e:ℤ) p z d U A P v hs hp he hA)
#print axioms balanced_supplier_first_carry
end MultiplierTransferCertificates

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem product_prime_parts {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
 s.prod f = p^(s.sum fun i => (f i).factorization p) *
   s.prod (fun i => ordCompl[p] (f i)) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
   rw [ih]
   have he := Nat.ordProj_mul_ordCompl_eq_self (f i) p
   change p^(f i).factorization p * ordCompl[p] (f i) = f i at he
   nth_rw 1 [←he]
   ring
#print axioms product_prime_parts

theorem sigma_product (A : ℕ) (hA : A≠0) :
 sigma 1 A = A.primeFactors.prod (fun r => sigma 1 (r^A.factorization r)) := by
 rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hA]
 apply Finset.prod_congr rfl
 intro r hr
 simp only [mul_one]
 exact (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)).symm
#print axioms sigma_product

theorem sigma_supplier_valuation (A p : ℕ) (hA : A≠0) :
 (sigma 1 A).factorization p =
 A.primeFactors.sum (fun r => (sigma 1 (r^A.factorization r)).factorization p) := by
 rw [sigma_product A hA]
 apply Nat.factorization_prod_apply
 intro r hr
 exact (sigma_pos 1 (r^A.factorization r)
   (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'
#print axioms sigma_supplier_valuation

theorem sigma_supplier_product (A p : ℕ) (hA : A≠0) :
 sigma 1 A = p^((sigma 1 A).factorization p) *
 A.primeFactors.prod (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))) := by
 rw [sigma_supplier_valuation A p hA,sigma_product A hA]
 exact product_prime_parts A.primeFactors _ p
#print axioms sigma_supplier_product

theorem reduced_supplier_product (A p D a : ℕ) (hA : A≠0)
 (ha : (sigma 1 A).factorization p=a) (hp : p≠0) :
 D*sigma 1 A / p^a =
 D*A.primeFactors.prod (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))) := by
 rw [sigma_supplier_product A p hA,ha]
 have he : D*(p^a*A.primeFactors.prod (fun r => ordCompl[p] (sigma 1 (r^A.factorization r)))) =
  (D*A.primeFactors.prod (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))))*p^a := by ring
 rw [he,Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero hp) _)]
#print axioms reduced_supplier_product
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem positive_filter_sum {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
 (s.filter (fun i => 0<k i)).sum k = s.sum k := by
 classical
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro i hi hni
 have hn : ¬0<k i := by
  intro hk
  exact hni (Finset.mem_filter.mpr ⟨hi,hk⟩)
 omega
theorem positive_filter_card {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
 (s.filter (fun i => 0<k i)).card ≤ s.sum k := by
 classical
 rw [←positive_filter_sum s k]
 calc
  (s.filter (fun i => 0<k i)).card = (s.filter (fun i => 0<k i)).sum (fun _ => 1) := by simp
  _≤_ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)

theorem supplier_count (A p a : ℕ) (hA : A≠0) (ha : (sigma 1 A).factorization p=a) :
 (A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)).card ≤ a := by
 rw [←ha,sigma_supplier_valuation A p hA]
 exact positive_filter_card _ _
#print axioms supplier_count

theorem split_cofactor_product {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
 s.prod (fun i => ordCompl[p] (f i)) =
 (s.filter (fun i => 0<(f i).factorization p)).prod (fun i => ordCompl[p] (f i)) *
 (s.filter (fun i => ¬0<(f i).factorization p)).prod f := by
 classical
 rw [←Finset.prod_filter_mul_prod_filter_not s (fun i => 0<(f i).factorization p)]
 congr 1
 apply Finset.prod_congr rfl
 intro i hi
 have hz : (f i).factorization p=0 := by
  have hn := (Finset.mem_filter.mp hi).2
  omega
 change f i / p^((f i).factorization p)=f i
 simp [hz]
#print axioms split_cofactor_product

theorem exact_supplier_product (A p D a : ℕ) (hA : A≠0)
 (ha : (sigma 1 A).factorization p=a) (hp : p≠0) :
 D*sigma 1 A / p^a =
 D*(A.primeFactors.filter (fun r => ¬0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => sigma 1 (r^A.factorization r)) *
 (A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))) := by
 rw [reduced_supplier_product A p D a hA ha hp,split_cofactor_product]
 ring
#print axioms exact_supplier_product
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem product_deficit {ι : Type*} (s : Finset ι) (q : ι → ℚ)
 (hq : ∀i∈s, 0≤q i ∧ q i≤1) :
 0≤s.prod q ∧ s.prod q≤1 ∧ 1-s.prod q≤s.sum (fun i => 1-q i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   obtain ⟨h0,h1⟩ := hq i (Finset.mem_insert_self _ _)
   have hs : ∀j∈s, 0≤q j ∧ q j≤1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
   obtain ⟨hs0,hs1,hsd⟩ := ih hs
   rw [Finset.prod_insert hi,Finset.sum_insert hi]
   refine ⟨mul_nonneg h0 hs0,?_,?_⟩
   · nlinarith [mul_nonneg (show 0≤1-q i by linarith) hs0]
   · nlinarith [mul_nonneg (show 0≤1-q i by linarith) (show 0≤1-s.prod q by linarith)]
#print axioms product_deficit

theorem gap_six {ι : Type*} (s : Finset ι) (r : ι → ℚ) (T p : ℚ)
 (hT : 0<T) (hp : 0<p) (hr : ∀i∈s, 0<r i) (hcard : s.card≤4)
 (hgap : 1≤T*(2/p+s.sum (fun i => 1/r i))) :
 p≤6*T ∨ ∃i∈s, r i≤6*T := by
 classical
 by_contra hn
 have hpbig : 6*T<p := by
  by_contra hh
  exact hn (Or.inl (by linarith))
 have hrbig : ∀i∈s, 6*T<r i := by
  intro i hi
  by_contra hh
  exact hn (Or.inr ⟨i,hi,by linarith⟩)
 have hpfrac : T/p<(1:ℚ)/6 := by
  apply (div_lt_iff₀ hp).2
  linarith
 have hterm : ∀i∈s, T/r i≤(1:ℚ)/6 := by
  intro i hi
  apply le_of_lt
  apply (div_lt_iff₀ (hr i hi)).2
  linarith [hrbig i hi]
 have hsum : s.sum (fun i => T/r i)≤(s.card:ℚ)*((1:ℚ)/6) := by
  simpa using Finset.sum_le_sum hterm
 have hc : (s.card:ℚ)≤4 := by exact_mod_cast hcard
 have he : T*(2/p+s.sum (fun i => 1/r i)) =
  2*(T/p)+s.sum (fun i => T/r i) := by
  rw [mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring
 rw [he] at hgap
 linarith
#print axioms gap_six
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem valuation_from_balance (p a B C N : ℕ) (hp : p.Prime)
 (hB : B≠0) (hC : C≠0) (hN : N≠0)
 (hb : p.Coprime B) (hc : p.Coprime C) (he : p^a*B=C*N) :
 N.factorization p=a := by
 have hbe := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hb)
 have hce := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)
 have hf := congrArg (fun n : ℕ => n.factorization p) he
 rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hB,
   Nat.factorization_mul hC hN] at hf
 simp only [Finsupp.add_apply,Nat.factorization_pow_self hp,hbe,hce,add_zero,zero_add] at hf
 exact hf.symm
#print axioms valuation_from_balance

theorem sigma_subproduct (A : ℕ) (t : Finset ℕ) (ht : t⊆A.primeFactors) :
 sigma 1 (t.prod (fun r => r^A.factorization r)) =
 t.prod (fun r => sigma 1 (r^A.factorization r)) := by
 apply ArithmeticFunction.IsMultiplicative.map_prod _ isMultiplicative_sigma
 intro r hr s hs hrs
 exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (ht hr))
   (Nat.prime_of_mem_primeFactors (ht hs))).mpr hrs).pow _ _
#print axioms sigma_subproduct

theorem exact_supplier_product_with_B (A p D a : ℕ) (hA : A≠0)
 (ha : (sigma 1 A).factorization p=a) (hp : p≠0) :
 D*sigma 1 A / p^a =
 D*sigma 1 ((A.primeFactors.filter (fun r => ¬0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => r^A.factorization r)) *
 (A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))) := by
 rw [sigma_subproduct A _ (Finset.filter_subset _ _)]
 exact exact_supplier_product A p D a hA ha hp
#print axioms exact_supplier_product_with_B

theorem t_zero_supplier_valuation (p a U z A D d P : ℕ) (hp : p.Prime) (hA : A≠0)
 (hU : U≠0) (hz : z≠0) (hD : D≠0) (hd : d≠0)
 (hleft : p.Coprime (U*z*A)) (hright : p.Coprime (D*d*(z*P+1)))
 (he : U*z*p^a*A=D*d*(z*P+1)*sigma 1 A) :
 (sigma 1 A).factorization p=a := by
 apply valuation_from_balance p a (U*z*A) (D*d*(z*P+1)) (sigma 1 A) hp
   (by positivity) (by positivity) (sigma_pos 1 A hA).ne' hleft hright
 calc
  p^a*(U*z*A)=U*z*p^a*A := by ring
  _=D*d*(z*P+1)*sigma 1 A := he
#print axioms t_zero_supplier_valuation
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem sigma_prime_power_coprime (p a : ℕ) (hp : p.Prime) :
 p.Coprime (sigma 1 (p^a)) := by
 have he : sigma 1 (p^a)=1+p*(Finset.range a).sum (fun i => p^i) := by
  rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ']
  simp only [pow_zero,pow_add,pow_one,←Finset.sum_mul,←Finset.mul_sum]
  ring
 apply hp.coprime_iff_not_dvd.mpr
 intro hd
 have hs := Nat.dvd_sub hd (dvd_mul_right p ((Finset.range a).sum (fun i => p^i)))
 have heq : sigma 1 (p^a)-p*(Finset.range a).sum (fun i => p^i)=1 := by omega
 rw [heq] at hs
 exact hp.not_dvd_one hs
#print axioms sigma_prime_power_coprime

theorem supplier_cofactor_coprime (p a d P : ℕ) (hp : p.Prime)
 (hs : sigma 1 (p^a)=d*P) : p.Coprime d := by
 apply hp.coprime_iff_not_dvd.mpr
 intro hd
 have hh : p∣sigma 1 (p^a) := by rw [hs]; exact dvd_mul_of_dvd_left hd P
 exact (hp.coprime_iff_not_dvd.mp (sigma_prime_power_coprime p a hp)) hh
#print axioms supplier_cofactor_coprime

theorem original_to_supplier_balance (m x U D p a A z d P : ℕ)
 (hP : P≠0) (hc : p.Coprime A) (hm : m=p^a*A) (hx : x=z*P)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m) :
 U*z*p^a*A=D*d*(z*P+1)*sigma 1 A := by
 rw [hm,hx,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a),hs] at hb
 apply mul_left_cancel₀ hP
 calc
  P*(U*z*p^a*A)=U*(p^a*A)*(z*P) := by ring
  _=D*(z*P+1)*(d*P*sigma 1 A) := hb
  _=P*(D*d*(z*P+1)*sigma 1 A) := by ring
#print axioms original_to_supplier_balance

theorem canonical_reduction (p a U z A D d P : ℕ) (hp : p.Prime)
 (hpd : p.Coprime d)
 (ht : (z*P+1).factorization p≤a)
 (hb : U*z*p^a*A=D*d*(z*P+1)*sigma 1 A) :
 ∃e : ℕ, D*sigma 1 A=p^(a-(z*P+1).factorization p)*e ∧
 U*z*A=e*d*ordCompl[p] (z*P+1) := by
 let t := (z*P+1).factorization p
 let L := ordCompl[p] (z*P+1)
 have ht' : t≤a := ht
 have hL : p.Coprime L := Nat.coprime_ordCompl hp (by omega)
 have hsplit : z*P+1=p^t*L := (Nat.ordProj_mul_ordCompl_eq_self (z*P+1) p).symm
 have hpow : p^a=p^t*p^(a-t) := by rw [←pow_add,Nat.add_sub_of_le ht']
 have he : p^(a-t)*(U*z*A)=D*d*L*sigma 1 A := by
  apply mul_left_cancel₀ (pow_ne_zero t hp.ne_zero)
  calc
   p^t*(p^(a-t)*(U*z*A))=U*z*p^a*A := by rw [hpow]; ring
   _=D*d*(z*P+1)*sigma 1 A := hb
   _=p^t*(D*d*L*sigma 1 A) := by rw [hsplit]; ring
 have hdiv : p^(a-t)∣(d*L)*(D*sigma 1 A) := by
  refine ⟨U*z*A,?_⟩
  calc
   d*L*(D*sigma 1 A)=D*d*L*sigma 1 A := by ring
   _=p^(a-t)*(U*z*A) := he.symm
 have hcop : (p^(a-t)).Coprime (d*L) := (hpd.mul_right hL).pow_left (a-t)
 obtain ⟨e,heq⟩ := hcop.dvd_of_dvd_mul_left hdiv
 refine ⟨e,heq,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero (a-t) hp.ne_zero)
 calc
  p^(a-t)*(U*z*A)=D*d*L*sigma 1 A := he
  _=(D*sigma 1 A)*(d*L) := by ring
  _=p^(a-t)*(e*d*L) := by rw [heq]; ring
#print axioms canonical_reduction
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem canonical_reduction_from_original (m x U D p a A z d P : ℕ)
 (hp : p.Prime) (hP : P≠0) (hc : p.Coprime A) (hm : m=p^a*A) (hx : x=z*P)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p≤a) :
 ∃e : ℕ, D*sigma 1 A=p^(a-(z*P+1).factorization p)*e ∧
 U*z*A=e*d*ordCompl[p] (z*P+1) := by
 exact canonical_reduction p a U z A D d P hp (supplier_cofactor_coprime p a d P hp hs) ht
   (original_to_supplier_balance m x U D p a A z d P hP hc hm hx hs hb)
#print axioms canonical_reduction_from_original

theorem multiplier_divides_cofactors (p t U z A e d P L : ℕ)
 (hL : z*P+1=p^t*L) (hb : U*z*A=e*d*L) : z∣e*d := by
 have hz : z∣e*d*(z*P+1) := by
  refine ⟨U*A*p^t,?_⟩
  calc
   e*d*(z*P+1)=p^t*(e*d*L) := by rw [hL]; ring
   _=p^t*(U*z*A) := by rw [←hb]
   _=z*(U*A*p^t) := by ring
 have hfirst : z∣e*d*(z*P) := by
  refine ⟨e*d*P,?_⟩
  ring
 have hsum : z∣e*d*(z*P)+e*d := by
  convert hz using 1 <;> ring
 have hh := Nat.dvd_sub hsum hfirst
 simpa using hh
#print axioms multiplier_divides_cofactors

theorem t_zero_valuation_from_branch (p a U z A D d P : ℕ) (hp : p.Prime)
 (hA : A≠0) (hU : U≠0) (hz : z≠0) (hD : D≠0) (hd : d≠0)
 (hc : p.Coprime A) (hs : sigma 1 (p^a)=d*P)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z)
 (hb : U*z*p^a*A=D*d*(z*P+1)*sigma 1 A) :
 (sigma 1 A).factorization p=a := by
 have hcu : p.Coprime U := hp.coprime_iff_not_dvd.mpr (fun h => hbranch (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h D) z))
 have hcd : p.Coprime D := hp.coprime_iff_not_dvd.mpr (fun h => hbranch (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h U) z))
 have hcz : p.Coprime z := hp.coprime_iff_not_dvd.mpr (fun h => hbranch (dvd_mul_of_dvd_right h (U*D)))
 have hcx : p.Coprime (z*P+1) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hx
  have hh := hp.factorization_pos_of_dvd (by omega : z*P+1≠0) hx
  omega
 exact t_zero_supplier_valuation p a U z A D d P hp hA hU hz hD hd
   ((hcu.mul_right hcz).mul_right hc)
   ((hcd.mul_right (supplier_cofactor_coprime p a d P hp hs)).mul_right hcx) hb
#print axioms t_zero_valuation_from_branch

theorem t_zero_exact_product_from_original (m x U D p a A z d P : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : A≠0) (hU : U≠0) (hz : z≠0) (hD : D≠0) (hd : d≠0)
 (hc : p.Coprime A) (hm : m=p^a*A) (hx : x=z*P)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z) :
 (A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)).card≤a ∧
 D*sigma 1 A / p^a =
 D*sigma 1 ((A.primeFactors.filter (fun r => ¬0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => r^A.factorization r)) *
 (A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)).prod
   (fun r => ordCompl[p] (sigma 1 (r^A.factorization r))) := by
 have hv := t_zero_valuation_from_branch p a U z A D d P hp hA hU hz hD hd hc hs ht hbranch
   (original_to_supplier_balance m x U D p a A z d P hP hc hm hx hs hb)
 exact ⟨supplier_count A p a hA hv,exact_supplier_product_with_B A p D a hA hv hp.ne_zero⟩
#print axioms t_zero_exact_product_from_original
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem integer_product_gap {ι : Type*} (s : Finset ι) (q r : ι → ℚ)
 (T V : ℕ) (x p qx qp : ℚ)
 (hT : 0<T) (hp : 0<p) (hxp : p≤x)
 (hqx : 0≤qx ∧ qx<1) (hqp : 0≤qp ∧ qp≤1)
 (hq : ∀i∈s, 0≤q i ∧ q i≤1) (hr : ∀i∈s, 0<r i)
 (hdx : 1-qx≤1/x) (hdp : 1-qp≤1/p)
 (hdi : ∀i∈s, 1-q i≤1/r i) (hcard : s.card≤4)
 (hV : (V:ℚ)=(T:ℚ)*qx*qp*s.prod q) :
 p≤6*(T:ℚ) ∨ ∃i∈s, r i≤6*(T:ℚ) := by
 obtain ⟨hq0,hq1,hqd⟩ := product_deficit s q hq
 have hTq : (0:ℚ)<T := by exact_mod_cast hT
 have hqpq : qp*s.prod q≤1 := by
  nlinarith [mul_nonneg (show 0≤1-qp by linarith [hqp.2]) hq0]
 have htot : qx*qp*s.prod q<1 := by
  have hm := mul_le_mul_of_nonneg_left hqpq hqx.1
  nlinarith [hqx.2]
 have hlt : (V:ℚ)<T := by
  have hm := mul_lt_mul_of_pos_left htot hTq
  nlinarith only [hm,hV]
 have hn : V<T := by exact_mod_cast hlt
 have hn' : V+1≤T := by omega
 have hgap : (1:ℚ)≤(T:ℚ)-V := by
  have hh : (V:ℚ)+1≤T := by exact_mod_cast hn'
  linarith
 have hproddef : 1-qx*qp*s.prod q≤(1-qx)+(1-qp)+(1-s.prod q) := by
  have ha := mul_nonneg (show 0≤1-qx by linarith [hqx.2]) (show 0≤1-qp*s.prod q by linarith)
  have hb := mul_nonneg (show 0≤1-qp by linarith [hqp.2]) (show 0≤1-s.prod q by linarith)
  nlinarith only [ha,hb]
 have hsum := Finset.sum_le_sum hdi
 have hxrec : (1:ℚ)/x≤1/p := div_le_div_of_nonneg_left (by norm_num) hp hxp
 have hdef : 1-qx*qp*s.prod q≤2/p+s.sum (fun i => 1/r i) := by
  have htwo : (2:ℚ)/p=1/p+1/p := by ring
  rw [htwo]
  linarith
 have hm := mul_le_mul_of_nonneg_left hdef (le_of_lt hTq)
 apply gap_six s r (T:ℚ) p hTq hp hr hcard
 nlinarith only [hm,hgap,hV]
#print axioms integer_product_gap
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem rational_geometric_identity (r : ℚ) (n : ℕ) :
 (r-1)*(Finset.range n).sum (fun i => r^i)=r^n-1 := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ,pow_succ]
   nlinarith only [ih]

theorem geometric_reciprocal_bounds (r : ℚ) (v : ℕ) (hr : 1<r) :
 0≤r^v/((Finset.range (v+1)).sum (fun i => r^i)) ∧
 r^v/((Finset.range (v+1)).sum (fun i => r^i))≤1 ∧
 1-r^v/((Finset.range (v+1)).sum (fun i => r^i))≤1/r := by
 let S := (Finset.range (v+1)).sum (fun i => r^i)
 have hr0 : 0<r := by linarith
 have hv : 0<r^v := pow_pos hr0 _
 have hlast : r^v≤S := by
  apply Finset.single_le_sum
  · intro i hi
    exact le_of_lt (pow_pos hr0 _)
  · exact Finset.mem_range.mpr (by omega)
 have hS : 0<S := lt_of_lt_of_le hv hlast
 have hg : (r-1)*S=r^(v+1)-1 := rational_geometric_identity r (v+1)
 change 0≤r^v/S ∧ r^v/S≤1 ∧ 1-r^v/S≤1/r
 refine ⟨div_nonneg (le_of_lt hv) (le_of_lt hS),?_,?_⟩
 · apply (div_le_iff₀ hS).2
   simpa using hlast
 · have he : 1-r^v/S=(S-r^v)/S := by
     rw [sub_div,div_self (ne_of_gt hS)]
   rw [he]
   apply (div_le_div_iff₀ hS hr0).2
   rw [pow_succ] at hg
   nlinarith only [hg]
#print axioms geometric_reciprocal_bounds

theorem multiplier_reciprocal_bounds (x : ℚ) (hx : 0<x) :
 (0≤x/(x+1) ∧ x/(x+1)<1) ∧ 1-x/(x+1)≤1/x := by
 have hden : 0<x+1 := by linarith
 refine ⟨⟨div_nonneg (le_of_lt hx) (le_of_lt hden),?_⟩,?_⟩
 · apply (div_lt_iff₀ hden).2
   linarith
 · have he : 1-x/(x+1)=1/(x+1) := by
     calc
      1-x/(x+1)=((x+1)-x)/(x+1) := by rw [sub_div,div_self (ne_of_gt hden)]
      _=1/(x+1) := by congr 1; ring
   rw [he]
   apply (div_le_div_iff₀ hden hx).2
   linarith
#print axioms multiplier_reciprocal_bounds
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
def supplierSet (A p : ℕ) : Finset ℕ :=
 A.primeFactors.filter (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)
def residualSet (A p : ℕ) : Finset ℕ :=
 A.primeFactors.filter (fun r => ¬0<(sigma 1 (r^A.factorization r)).factorization p)
def residualPart (A p : ℕ) : ℕ :=
 (residualSet A p).prod (fun r => r^A.factorization r)

theorem component_partition (A p : ℕ) (hA : A≠0) :
 A=residualPart A p*(supplierSet A p).prod (fun r => r^A.factorization r) := by
 have hh := Finset.prod_filter_mul_prod_filter_not A.primeFactors
   (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p) (fun r => r^A.factorization r)
 have hn := Nat.prod_factorization_pow_eq_self hA
 change A.primeFactors.prod (fun r => r^A.factorization r)=A at hn
 rw [hn] at hh
 change (supplierSet A p).prod (fun r => r^A.factorization r)*residualPart A p=A at hh
 exact hh.symm.trans (mul_comm _ _)
#print axioms component_partition

theorem sigma_component_partition (A p : ℕ) (hA : A≠0) :
 sigma 1 A=sigma 1 (residualPart A p)*
 (supplierSet A p).prod (fun r => sigma 1 (r^A.factorization r)) := by
 have hh := Finset.prod_filter_mul_prod_filter_not A.primeFactors
   (fun r => 0<(sigma 1 (r^A.factorization r)).factorization p)
   (fun r => sigma 1 (r^A.factorization r))
 rw [←sigma_product A hA] at hh
 have hr : sigma 1 (residualPart A p)=(residualSet A p).prod (fun r => sigma 1 (r^A.factorization r)) :=
  sigma_subproduct A _ (Finset.filter_subset _ _)
 rw [hr]
 exact hh.symm.trans (mul_comm _ _)
#print axioms sigma_component_partition

theorem residual_positive (A p : ℕ) : 0<residualPart A p := by
 apply Finset.prod_pos
 intro r hr
 exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
#print axioms residual_positive

theorem sigma_reciprocal_bounds (p a : ℕ) (hp : p.Prime) :
 0≤(p:ℚ)^a/(sigma 1 (p^a):ℚ) ∧
 (p:ℚ)^a/(sigma 1 (p^a):ℚ)≤1 ∧
 1-(p:ℚ)^a/(sigma 1 (p^a):ℚ)≤1/(p:ℚ) := by
 have hs : (sigma 1 (p^a):ℚ)=(Finset.range (a+1)).sum (fun i => (p:ℚ)^i) := by
  exact_mod_cast sigma_one_apply_prime_pow hp
 rw [hs]
 exact geometric_reciprocal_bounds (p:ℚ) a (by exact_mod_cast hp.one_lt)
#print axioms sigma_reciprocal_bounds
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_gap_identity (m x U D p a A : ℕ) (hp : p.Prime) (hA : A≠0)
 (hc : p.Coprime A) (hm : m=p^a*A) (hb : U*m*x=D*(x+1)*sigma 1 m) :
 (D*sigma 1 (residualPart A p):ℚ) =
 (U*residualPart A p:ℚ)*((x:ℚ)/(x+1))*((p:ℚ)^a/(sigma 1 (p^a):ℚ))*
 (supplierSet A p).prod (fun r => (r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ)) := by
 let S := supplierSet A p
 let B := residualPart A p
 let N := S.prod (fun r => r^A.factorization r)
 let G := S.prod (fun r => sigma 1 (r^A.factorization r))
 have hm' : m=p^a*(B*N) := hm.trans (congrArg (fun n => p^a*n) (component_partition A p hA))
 have hsm : sigma 1 m=sigma 1 (p^a)*(sigma 1 B*G) := by
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a),sigma_component_partition A p hA]
 rw [hsm,hm'] at hb
 have hQ : (U:ℚ)*((p:ℚ)^a*((B:ℚ)*(N:ℚ)))*(x:ℚ) =
  (D:ℚ)*((x:ℚ)+1)*((sigma 1 (p^a):ℚ)*((sigma 1 B:ℚ)*(G:ℚ))) := by
  exact_mod_cast hb
 have hprod : S.prod (fun r => (r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ)) =
  (N:ℚ)/(G:ℚ) := by
  simp only [Finset.prod_div_distrib,←Nat.cast_pow,←Nat.cast_prod]
  rfl
 have hsig : (sigma 1 (p^a):ℚ)≠0 := by
  exact_mod_cast (sigma_pos 1 (p^a) (pow_ne_zero _ hp.ne_zero)).ne'
 have hgNat : 0<G := by
  apply Finset.prod_pos
  intro r hr
  exact sigma_pos 1 (r^A.factorization r)
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)
 have hg : (G:ℚ)≠0 := by exact_mod_cast hgNat.ne'
 have hx : (x:ℚ)+1≠0 := by positivity
 change (D*sigma 1 B:ℚ)=(U*B:ℚ)*((x:ℚ)/(x+1))*((p:ℚ)^a/(sigma 1 (p^a):ℚ))*_
 rw [hprod]
 push_cast
 field_simp [hsig,hg,hx]
 nlinarith only [hQ]
#print axioms original_gap_identity

theorem original_supplier_gap (m x U D p a A : ℕ) (hp : p.Prime) (hA : A≠0) (hU : 0<U)
 (hc : p.Coprime A) (hm : m=p^a*A) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (hxp : p≤x) (hcard : (supplierSet A p).card≤4) :
 p≤6*U*residualPart A p ∨ ∃r∈supplierSet A p, r≤6*U*residualPart A p := by
 let S := supplierSet A p
 let B := residualPart A p
 have hrprime : ∀r∈S, r.Prime := fun r hr =>
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
 have hx : (0:ℚ)<x := by exact_mod_cast (lt_of_lt_of_le hp.pos hxp)
 obtain ⟨hqx,hdx⟩ := multiplier_reciprocal_bounds (x:ℚ) hx
 obtain ⟨hqp0,hqp1,hdp⟩ := sigma_reciprocal_bounds p a hp
 have hqi : ∀r∈S, 0≤(r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ) ∧
   (r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ)≤1 := by
  intro r hr
  have hh := sigma_reciprocal_bounds r (A.factorization r) (hrprime r hr)
  exact ⟨hh.1,hh.2.1⟩
 have hdi : ∀r∈S, 1-(r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ)≤1/(r:ℚ) := by
  intro r hr
  exact (sigma_reciprocal_bounds r (A.factorization r) (hrprime r hr)).2.2
 have hres := integer_product_gap S
  (fun r => (r:ℚ)^A.factorization r/(sigma 1 (r^A.factorization r):ℚ))
  (fun r => (r:ℚ)) (U*B) (D*sigma 1 B) (x:ℚ) (p:ℚ)
  ((x:ℚ)/(x+1)) ((p:ℚ)^a/(sigma 1 (p^a):ℚ))
  (Nat.mul_pos hU (residual_positive A p)) (by exact_mod_cast hp.pos) (by exact_mod_cast hxp)
  hqx ⟨hqp0,hqp1⟩ hqi (fun r hr => by exact_mod_cast (hrprime r hr).pos)
  hdx hdp hdi hcard (by simpa only [Nat.cast_mul] using original_gap_identity m x U D p a A hp hA hc hm hb)
 rcases hres with hres | ⟨r,hr,hle⟩
 · left
   have hh : p≤6*(U*B) := by exact_mod_cast hres
   simpa [B,mul_assoc] using hh
 · right
   refine ⟨r,hr,?_⟩
   have hh : r≤6*(U*B) := by exact_mod_cast hle
   simpa [B,mul_assoc] using hh
#print axioms original_supplier_gap
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem residual_le_sigma (A p : ℕ) : residualPart A p≤sigma 1 (residualPart A p) := by
 rw [sigma_one_apply]
 apply Finset.single_le_sum (fun i hi => Nat.zero_le i)
 exact Nat.mem_divisors.mpr ⟨dvd_rfl,(residual_positive A p).ne'⟩
#print axioms residual_le_sigma

theorem t_zero_gap_from_original (m x U D p a A z d P : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : A≠0) (hU : 0<U) (hz : z≠0) (hD : 0<D) (hd : d≠0)
 (hc : p.Coprime A) (hm : m=p^a*A) (hx : x=z*P)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z)
 (ha : a≤4) (hxp : p≤x) :
 p≤6*U*residualPart A p ∨
 ∃r∈supplierSet A p, r≤6*U*D*sigma 1 (residualPart A p) := by
 have hv := t_zero_valuation_from_branch p a U z A D d P hp hA hU.ne' hz hD.ne' hd hc hs ht hbranch
   (original_to_supplier_balance m x U D p a A z d P hP hc hm hx hs hb)
 have hcard : (supplierSet A p).card≤4 := (supplier_count A p a hA hv).trans ha
 have hgap := original_supplier_gap m x U D p a A hp hA hU hc hm hb hxp hcard
 rcases hgap with hgap | ⟨r,hr,hrb⟩
 · exact Or.inl hgap
 · right
   refine ⟨r,hr,?_⟩
   have hmult := Nat.mul_le_mul_right (sigma 1 (residualPart A p)) hD
   have hB : residualPart A p≤D*sigma 1 (residualPart A p) :=
    (residual_le_sigma A p).trans (by simpa using hmult)
   have hh := Nat.mul_le_mul_left (6*U) hB
   nlinarith only [hh,hrb]
#print axioms t_zero_gap_from_original
end MultiplierTransferGlobal
namespace MultiplierTransferRadical
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
lemma rad_pos (n : ℕ) : 0<radical n := by
  unfold radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_dvd (n : ℕ) (hn : n ≠ 0) : radical n ∣ n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (h.1.factorization_pos_of_dvd hn h.2.1).ne'
  rw [hk,pow_succ]
  exact dvd_mul_left _ _

lemma rad_le {n : ℕ} (hn : 0<n) : radical n ≤ n := Nat.le_of_dvd hn (rad_dvd n hn.ne')

lemma rad_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m∣n) :
    radical m ∣ radical n :=
  Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Nat.primeFactors_mono h hn)

lemma rad_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m*n) ≤ radical m*radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁:=m.primeFactors) (s₂:=n.primeFactors) (f:=fun p=>p)
  rw [← h]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos ?_)
  exact fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

lemma rad_sq_le {A : ℕ} (hA : 0<A) (h : IsSquare A) : radical A ^ 2 ≤ A := by
  obtain ⟨a,rfl⟩ := h
  rw [← pow_two] at hA ⊢ 
  have ha : 0<a := by
    by_contra! hzero
    have hz : a=0 := by omega
    simp [hz] at hA
  simpa [radical,Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0)] using
    (Nat.pow_le_pow_left (rad_le ha) 2)

lemma rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p^k)=p := by
  simp [radical,Nat.primeFactors_pow p hk,hp.primeFactors]

theorem multiplier_radical_bound (p b t v U A d : ℕ)
 (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hw : p^(b+1)+v ∣ (p-1)*U*A) (hval : p^t*v ≤ p*d) :
 p^t*radical (p^(b+1)*v*(p^(b+1)+v)) ≤ p^3*d*U*radical A := by
 have hpw : 0<p^(b+1) := pow_pos hp.pos _
 have hsum : 0<p^(b+1)+v := by omega
 have hp1 : 0<p-1 := by have := hp.one_lt; omega
 have hc : 0<(p-1)*U := Nat.mul_pos hp1 hU
 have hca : 0<(p-1)*U*A := Nat.mul_pos hc hA
 have hrw := (Nat.le_of_dvd (rad_pos _) (rad_dvd_of_dvd hca.ne' hw)).trans
   ((rad_mul_le hc.ne' hA.ne').trans (Nat.mul_le_mul_right _ (rad_le hc)))
 have hruv := rad_mul_le hpw.ne' hv.ne'
 rw [rad_prime_pow hp (by omega)] at hruv
 have hr := (rad_mul_le (Nat.mul_pos hpw hv).ne' hsum.ne').trans
   (Nat.mul_le_mul (hruv.trans (Nat.mul_le_mul_left _ (rad_le hv))) hrw)
 calc
  p^t*radical (p^(b+1)*v*(p^(b+1)+v)) ≤ p^t*((p*v)*((p-1)*U*radical A)) :=
    Nat.mul_le_mul_left _ hr
  _ = (p^t*v)*(p*(p-1)*U*radical A) := by ring
  _ ≤ (p*d)*(p*(p-1)*U*radical A) := Nat.mul_le_mul_right _ hval
  _ = (p-1)*(p^2*d*U*radical A) := by ring
  _ ≤ p*(p^2*d*U*radical A) := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  _ = p^3*d*U*radical A := by ring

def ABC1001At (C : ℕ) : Prop :=
 ∀ a b : ℕ, 0<a → 0<b → a.Coprime b →
 (a+b)^1000 ≤ C*(radical (a*b*(a+b)))^1001

theorem multiplier_abc_radical (C p b t v U A d : ℕ)
 (habc : ABC1001At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hw : p^(b+1)+v ∣ (p-1)*U*A) (hval : p^t*v ≤ p*d)
 (hcop : (p^(b+1)).Coprime v) :
 (p^(b+1))^1000*(p^t)^1001 ≤ C*(p^3*d*U*radical A)^1001 := by
 have ha := habc _ _ (pow_pos hp.pos _) hv hcop
 have hu : (p^(b+1))^1000 ≤ (p^(b+1)+v)^1000 :=
   Nat.pow_le_pow_left (Nat.le_add_right _ _) _
 have hr := multiplier_radical_bound p b t v U A d hp hv hU hA hw hval
 calc
  (p^(b+1))^1000*(p^t)^1001 ≤
    (C*(radical (p^(b+1)*v*(p^(b+1)+v)))^1001)*(p^t)^1001 :=
      Nat.mul_le_mul_right _ (hu.trans ha)
  _ = C*(p^t*radical (p^(b+1)*v*(p^(b+1)+v)))^1001 := by
    rw [mul_pow]; ring
  _ ≤ C*(p^3*d*U*radical A)^1001 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
#print axioms multiplier_radical_bound
#print axioms multiplier_abc_radical
theorem radical_from_reduction (C p b t v U A d e : ℕ)
 (habc : ABC1001At C) (hp : p.Prime) (hv : 0<v) (hU : 0<U) (hA : 0<A)
 (hbalance : e*(p^(b+1)+v)=(p-1)*U*A)
 (hlocal : p^t*v+1=(p-1)*d)
 (hprimitive : ¬p∣p^(b+1)+v) :
 (p^(b+1))^1000*(p^t)^1001 ≤ C*(p^3*d*U*radical A)^1001 := by
 apply multiplier_abc_radical C p b t v U A d habc hp hv hU hA
 · exact ⟨e,by rw [←hbalance]; ring⟩
 · have hh := Nat.mul_le_mul_right d (Nat.sub_le p 1)
   omega
 · apply Nat.Coprime.pow_left
   apply hp.coprime_iff_not_dvd.mpr
   intro hd
   apply hprimitive
   exact Nat.dvd_add (dvd_pow_self p (by omega : b+1≠0)) hd

theorem square_radical_saving (L C B R Q A : ℕ)
 (h : L ≤ C*(B*R)^1001) (hA : R^2*Q^2=A) :
 L^2*Q^2002 ≤ C^2*B^2002*A^1001 := by
 have hs : R^2002*Q^2002=A^1001 := by
   calc
    R^2002*Q^2002=(R^2*Q^2)^1001 := by simp only [mul_pow,←pow_mul]
    _=A^1001 := by rw [hA]
 calc
  L^2*Q^2002 ≤ (C*(B*R)^1001)^2*Q^2002 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  _ = C^2*B^2002*(R^2002*Q^2002) := by simp only [mul_pow,←pow_mul]; ring
  _ = C^2*B^2002*A^1001 := by rw [hs]
#print axioms radical_from_reduction
#print axioms square_radical_saving
theorem second_carry_congruence (r j R D W : ℤ) (hr : r≠0)
 (hR : R=r*j) (hW : W=4*R-D) (hdiv : r^2∣R-r*D) : r∣j+W := by
 obtain ⟨k,hk⟩ := hdiv
 have he : j-D=r*k := by
   apply mul_left_cancel₀ hr
   rw [hR] at hk
   nlinarith [hk]
 use k+4*j
 rw [hW,hR]
 nlinarith [he]
theorem second_carry_dichotomy (r j W : ℕ) (hpos : 0<j+W)
 (hdiv : r∣j+W) : r^2≤2*r*j ∨ r≤2*W := by
 have hb := Nat.le_of_dvd hpos hdiv
 by_cases hj : r≤2*j
 · left
   nlinarith [Nat.mul_le_mul_left r hj]
 · right
   omega
#print axioms second_carry_congruence
#print axioms second_carry_dichotomy
end MultiplierTransferRadical


namespace MultiplierTransferRadical
theorem square_radical_factor (A : ℕ) (hA : 0<A) (hs : IsSquare A) :
 ∃Q : ℕ, 0<Q ∧ radical A^2*Q^2=A := by
 obtain ⟨a,rfl⟩ := hs
 have ha : a≠0 := by
  intro hz
  subst a
  simp at hA
 obtain ⟨Q,hQ⟩ := rad_dvd a ha
 have hrad : radical (a*a)=radical a := by
  rw [←pow_two]
  simp [radical,Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0)]
 refine ⟨Q,?_,?_⟩
 · by_contra hn
   have hz : Q=0 := by omega
   rw [hz,mul_zero] at hQ
   exact ha hQ
 · rw [hrad]
   calc
    radical a^2*Q^2=(radical a*Q)*(radical a*Q) := by ring
    _=a*a := by rw [←hQ]
#print axioms square_radical_factor

theorem constructed_square_radical_saving (A L C B : ℕ) (hA : 0<A) (hs : IsSquare A)
 (h : L≤C*(B*radical A)^1001) :
 ∃Q : ℕ, 0<Q ∧ radical A^2*Q^2=A ∧
 L^2*Q^2002≤C^2*B^2002*A^1001 := by
 obtain ⟨Q,hQ,hAQ⟩ := square_radical_factor A hA hs
 exact ⟨Q,hQ,hAQ,square_radical_saving L C B (radical A) Q A h hAQ⟩
#print axioms constructed_square_radical_saving
end MultiplierTransferRadical

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem geometric_nat_identity (p n : ℕ) (hp : 1≤p) :
 (p-1)*(Finset.range n).sum (fun i => p^i)+1=p^n := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ,pow_succ]
   have hh : p-1+1=p := Nat.sub_add_cancel hp
   nlinarith only [ih,congrArg (fun k : ℕ => k*p^n) hh]

theorem primitive_prime_triple (p a t d P U A e L : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hd : 0<d) (ht : t≤a)
 (hL : p.Coprime L) (hs : sigma 1 (p^a)=d*P)
 (hPL : P+1=p^t*L) (hb : U*A=e*d*L) :
 ∃v : ℕ, 0<v ∧
 e*(p^(a-t+1)+v)=(p-1)*U*A ∧
 p^t*v+1=(p-1)*d ∧ ¬p∣p^(a-t+1)+v := by
 have hsig : (p-1)*d*P+1=p^(a+1) := by
  have hh := geometric_nat_identity p (a+1) hp.one_le
  rw [←sigma_one_apply_prime_pow hp,hs] at hh
  nlinarith only [hh]
 have hpow : p^(a+1)=p^t*p^(a-t+1) := by
  rw [←pow_add]
  congr 1
  omega
 let w := (p-1)*d*L
 let u := p^(a-t+1)
 have heq : p^t*w+1=p^t*u+(p-1)*d := by
  have hh := congrArg (fun n : ℕ => (p-1)*d*n) hPL
  rw [hpow] at hsig
  dsimp [w,u]
  nlinarith only [hh,hsig]
 have hlarge : 2≤(p-1)*d := by
  have hpm : 2≤p-1 := by omega
  nlinarith
 have hwu : u<w := by
  by_contra hn
  have hm := Nat.mul_le_mul_left (p^t) (show w≤u by omega)
  omega
 let v := w-u
 have hv : 0<v := Nat.sub_pos_of_lt hwu
 have huv : u+v=w := Nat.add_sub_of_le hwu.le
 have hpd := supplier_cofactor_coprime p a d P hp hs
 have hpm : p.Coprime (p-1) := by
  apply hp.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
 have hprim : ¬p∣w := hp.coprime_iff_not_dvd.mp ((hpm.mul_right hpd).mul_right hL)
 refine ⟨v,hv,?_,?_,?_⟩
 · change e*(u+v)=(p-1)*U*A
   rw [huv]
   dsimp [w]
   nlinarith only [congrArg (fun n : ℕ => (p-1)*n) hb]
 · rw [←huv] at heq
   nlinarith only [heq]
 · change ¬p∣u+v
   rw [huv]
   exact hprim
#print axioms primitive_prime_triple

theorem prime_reduction_abc (C p a t d P U A e L : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hd : 0<d) (ht : t≤a)
 (hU : 0<U) (hA : 0<A)
 (hL : p.Coprime L) (hs : sigma 1 (p^a)=d*P)
 (hPL : P+1=p^t*L) (hb : U*A=e*d*L) :
 (p^(a-t+1))^1000*(p^t)^1001≤
 C*(p^3*d*U*MultiplierTransferRadical.radical A)^1001 := by
 obtain ⟨v,hv,hbalance,hlocal,hprimitive⟩ :=
  primitive_prime_triple p a t d P U A e L hp hp3 hd ht hL hs hPL hb
 exact MultiplierTransferRadical.radical_from_reduction C p (a-t) t v U A d e
   habc hp hv hU hA hbalance hlocal hprimitive
#print axioms prime_reduction_abc
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_prime_abc_with_square_saving (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A) (hAs : IsSquare A) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p≤a) :
 ∃Q : ℕ, 0<Q ∧ MultiplierTransferRadical.radical A^2*Q^2=A ∧
 ((p^(a-(P+1).factorization p+1))^1000*(p^((P+1).factorization p))^1001)^2*Q^2002≤
 C^2*(p^3*d*U)^2002*A^1001 := by
 let t := (P+1).factorization p
 let L := ordCompl[p] (P+1)
 obtain ⟨e,he,hbal⟩ :=
  canonical_reduction_from_original m P U D p a A 1 d P hp hP hc hm (by simp) hs hb (by simpa using ht)
 have hbal' : U*A=e*d*L := by simpa [L] using hbal
 have hPL : P+1=p^t*L := (Nat.ordProj_mul_ordCompl_eq_self (P+1) p).symm
 have hL : p.Coprime L := Nat.coprime_ordCompl hp (by omega)
 have hab := prime_reduction_abc C p a t d P U A e L habc hp hp3 hd ht hU hA hL hs hPL hbal'
 exact MultiplierTransferRadical.constructed_square_radical_saving A
  ((p^(a-t+1))^1000*(p^t)^1001) C (p^3*d*U) hA hAs hab
#print axioms original_prime_abc_with_square_saving
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem prime_multiplier_valuation_le (p a d P : ℕ) (hp : p.Prime) (hp3 : 3≤p)
 (hd : 0<d) (hs : sigma 1 (p^a)=d*P) : (P+1).factorization p≤a := by
 have hge := geometric_nat_identity p (a+1) hp.one_le
 rw [←sigma_one_apply_prime_pow hp] at hge
 have hsig := sigma_pos 1 (p^a) (pow_ne_zero _ hp.ne_zero)
 have hm := Nat.mul_le_mul_right (sigma 1 (p^a)) (show 2≤p-1 by omega)
 have hPsig : P≤sigma 1 (p^a) := by
  rw [hs]
  have hh := Nat.mul_le_mul_right P hd
  simpa using hh
 have hbound : P+1<p^(a+1) := by
  nlinarith only [hge,hsig,hm,hPsig]
 by_contra hn
 have hh : a+1≤(P+1).factorization p := by omega
 have hdiv : p^(a+1)∣P+1 :=
  (hp.pow_dvd_iff_le_factorization (by omega : P+1≠0)).mpr hh
 have hle := Nat.le_of_dvd (Nat.succ_pos P) hdiv
 omega
#print axioms prime_multiplier_valuation_le

theorem original_prime_abc (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A) (hAs : IsSquare A) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) :
 ∃Q : ℕ, 0<Q ∧ MultiplierTransferRadical.radical A^2*Q^2=A ∧
 ((p^(a-(P+1).factorization p+1))^1000*(p^((P+1).factorization p))^1001)^2*Q^2002≤
 C^2*(p^3*d*U)^2002*A^1001 := by
 exact original_prime_abc_with_square_saving C m P U D p a A d habc hp hp3 hP hU hA hAs hd
  hc hm hs hb (prime_multiplier_valuation_le p a d P hp hp3 hd hs)
#print axioms original_prime_abc
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_third_carry (m x U D p A z d P r : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hz : 0<z) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hr : r∈A.primeFactors)
 (hk : (sigma 1 (r^A.factorization r)).factorization p=1)
 (hnu : (D*sigma 1 A / p^4).factorization r+3≤A.factorization r) :
 r≤20*(z+d)*(ordCompl[p] (sigma 1 (r^A.factorization r)))^2 := by
 let e := D*sigma 1 A / p^4
 let h := ordCompl[p] (sigma 1 (r^A.factorization r))
 have hrp := Nat.prime_of_mem_primeFactors hr
 have hsigpos := sigma_pos 1 (r^A.factorization r) (pow_ne_zero _ hrp.ne_zero)
 have hhpos : 0<h := Nat.ordCompl_pos p hsigpos.ne'
 obtain ⟨e0,he0,hbal⟩ :=
  canonical_reduction_from_original m x U D p 4 A z d P hp hP hc hm hx hs hb (by omega)
 simp only [ht,Nat.sub_zero] at he0
 have heval : e0=e := by
  dsimp [e]
  rw [he0,Nat.mul_comm]
  exact (Nat.mul_div_cancel e0 (pow_pos hp.pos 4)).symm
 rw [heval] at he0 hbal
 have hen : e≠0 := by
  intro hez
  rw [hez,mul_zero] at he0
  have hh := Nat.mul_pos hD (sigma_pos 1 A hA.ne')
  omega
 change U*z*A=e*d*((z*P+1)/p^((z*P+1).factorization p)) at hbal
 rw [ht,pow_zero,Nat.div_one] at hbal
 have hscomp := Nat.ordProj_mul_ordCompl_eq_self (sigma 1 (r^A.factorization r)) p
 change p^((sigma 1 (r^A.factorization r)).factorization p)*h=sigma 1 (r^A.factorization r) at hscomp
 rw [hk,pow_one] at hscomp
 have hsumNat : h*p=(Finset.range (A.factorization r+1)).sum (fun i => r^i) := by
  rw [←sigma_one_apply_prime_pow hrp]
  nlinarith only [hscomp]
 have hsum : (h:ℤ)*(p:ℤ)=(Finset.range (A.factorization r+1)).sum (fun i => (r:ℤ)^i) := by
  exact_mod_cast hsumNat
 have hs4 : 1+(p:ℤ)+(p:ℤ)^2+(p:ℤ)^3+(p:ℤ)^4=(d:ℤ)*(P:ℤ) := by
  have hsNat := hs
  rw [sigma_one_apply_prime_pow hp] at hsNat
  norm_num [Finset.sum_range_succ] at hsNat
  exact_mod_cast hsNat
 have hdivNat : r^A.factorization r∣A :=
  (hrp.pow_dvd_iff_le_factorization hA.ne').mpr le_rfl
 have hbound := MultiplierTransferCertificates.balanced_supplier_third_carry
  r e (h:ℤ) (p:ℤ) (z:ℤ) (d:ℤ) (U:ℤ) (A:ℤ) (P:ℤ) (A.factorization r)
  hrp hen (by exact_mod_cast hhpos) (by exact_mod_cast hz) (by exact_mod_cast hd)
  hnu hsum hs4 (by exact_mod_cast hbal.symm) (by exact_mod_cast hdivNat)
 exact_mod_cast hbound
#print axioms original_third_carry
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_first_carry (m x U D p A z d P r : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hz : 0<z) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hr : r∈A.primeFactors)
 (hk : (sigma 1 (r^A.factorization r)).factorization p=1)
 (hnu : (D*sigma 1 A / p^4).factorization r<A.factorization r) :
 r≤5*(ordCompl[p] (sigma 1 (r^A.factorization r)))^4*(z+d) := by
 let e := D*sigma 1 A / p^4
 let h := ordCompl[p] (sigma 1 (r^A.factorization r))
 have hrp := Nat.prime_of_mem_primeFactors hr
 have hsigpos := sigma_pos 1 (r^A.factorization r) (pow_ne_zero _ hrp.ne_zero)
 have hhpos : 0<h := Nat.ordCompl_pos p hsigpos.ne'
 obtain ⟨e0,he0,hbal⟩ :=
  canonical_reduction_from_original m x U D p 4 A z d P hp hP hc hm hx hs hb (by omega)
 simp only [ht,Nat.sub_zero] at he0
 have heval : e0=e := by
  dsimp [e]
  rw [he0,Nat.mul_comm]
  exact (Nat.mul_div_cancel e0 (pow_pos hp.pos 4)).symm
 rw [heval] at he0 hbal
 have hen : e≠0 := by
  intro hez
  rw [hez,mul_zero] at he0
  have hh := Nat.mul_pos hD (sigma_pos 1 A hA.ne')
  omega
 change U*z*A=e*d*((z*P+1)/p^((z*P+1).factorization p)) at hbal
 rw [ht,pow_zero,Nat.div_one] at hbal
 have hscomp := Nat.ordProj_mul_ordCompl_eq_self (sigma 1 (r^A.factorization r)) p
 change p^((sigma 1 (r^A.factorization r)).factorization p)*h=sigma 1 (r^A.factorization r) at hscomp
 rw [hk,pow_one] at hscomp
 have hsumNat : h*p=(Finset.range (A.factorization r+1)).sum (fun i => r^i) := by
  rw [←sigma_one_apply_prime_pow hrp]
  nlinarith only [hscomp]
 have hsum : (h:ℤ)*(p:ℤ)=(Finset.range (A.factorization r+1)).sum (fun i => (r:ℤ)^i) := by
  exact_mod_cast hsumNat
 have hs4 : 1+(p:ℤ)+(p:ℤ)^2+(p:ℤ)^3+(p:ℤ)^4=(d:ℤ)*(P:ℤ) := by
  have hsNat := hs
  rw [sigma_one_apply_prime_pow hp] at hsNat
  norm_num [Finset.sum_range_succ] at hsNat
  exact_mod_cast hsNat
 have hdivNat : r^A.factorization r∣A :=
  (hrp.pow_dvd_iff_le_factorization hA.ne').mpr le_rfl
 have hbound := MultiplierTransferCertificates.balanced_supplier_first_carry
  r e (h:ℤ) (p:ℤ) (z:ℤ) (d:ℤ) (U:ℤ) (A:ℤ) (P:ℤ) (A.factorization r)
  hrp hen (by exact_mod_cast hhpos) (by exact_mod_cast hz) (by exact_mod_cast hd)
  hnu hsum hs4 (by exact_mod_cast hbal.symm) (by exact_mod_cast hdivNat)
 exact_mod_cast hbound
#print axioms original_first_carry
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem prime_power_sigma_upper (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
 2*sigma 1 (p^a)≤3*p^a := by
 have hge := geometric_nat_identity p (a+1) hp.one_le
 rw [←sigma_one_apply_prime_pow hp,pow_succ] at hge
 have hlast : p^a≤sigma 1 (p^a) := by
  rw [sigma_one_apply_prime_pow hp]
  apply Finset.single_le_sum (fun i hi => Nat.zero_le _)
  exact Finset.mem_range.mpr (by omega)
 have hsub : sigma 1 (p^a)=p^a+(sigma 1 (p^a)-p^a) := by omega
 have hpm : p-1+1=p := Nat.sub_add_cancel hp.one_le
 have hrel : (p-1)*(sigma 1 (p^a)-p^a)+1=p^a := by
  have hx := congrArg (fun n : ℕ => (p-1)*n) hsub
  have hy := congrArg (fun n : ℕ => n*p^a) hpm
  nlinarith only [hge,hx,hy]
 have hm := Nat.mul_le_mul_right (sigma 1 (p^a)-p^a) (show 2≤p-1 by omega)
 nlinarith only [hrel,hm,hsub]
#print axioms prime_power_sigma_upper

theorem reduction_size_bound (p a t U A e d P L : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (ht : t≤a) (hP : 0<P)
 (hs : sigma 1 (p^a)=d*P) (hPL : P+1=p^t*L) (hb : U*A=e*d*L) :
 U*A≤3*e*p^(a-t) := by
 have hsize := prime_power_sigma_upper p a hp hp3
 rw [hs] at hsize
 have hPx : P+1≤2*P := by omega
 have hm := Nat.mul_le_mul_left (e*d) hPx
 have hm2 := Nat.mul_le_mul_left e hsize
 have hpow : p^a=p^t*p^(a-t) := by rw [←pow_add,Nat.add_sub_of_le ht]
 have heq : p^t*(U*A)=e*d*(P+1) := by rw [hb,hPL]; ring
 have hscaled : p^t*(U*A)≤p^t*(3*e*p^(a-t)) := by
  rw [heq]
  calc
   e*d*(P+1)≤e*d*(2*P) := hm
   _≤3*e*p^a := by nlinarith only [hm2]
   _=p^t*(3*e*p^(a-t)) := by rw [hpow]; ring
 by_contra hn
 have hh := Nat.mul_lt_mul_of_pos_left (show 3*e*p^(a-t)<U*A by omega) (pow_pos hp.pos t)
 omega
#print axioms reduction_size_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem eliminate_square_size (p X T U A e d Q C : ℕ) (hp : 0<p) (hX : 0<X)
 (hsize : U*A≤3*e*X)
 (hab : (X*p)^2000*T^2002*Q^2002≤C^2*(p^3*d*U)^2002*A^1001) :
 X^999*T^2002*Q^2002≤C^2*3^1001*p^4006*(U*e*d^2)^1001 := by
 have hpow := Nat.pow_le_pow_left hsize 1001
 have hh :
 (p^2000*X^1001)*(X^999*T^2002*Q^2002)≤
 (p^2000*X^1001)*(C^2*3^1001*p^4006*(U*e*d^2)^1001) := by
  calc
   (p^2000*X^1001)*(X^999*T^2002*Q^2002)=(X*p)^2000*T^2002*Q^2002 := by ring
   _≤C^2*(p^3*d*U)^2002*A^1001 := hab
   _=C^2*p^6006*d^2002*U^1001*(U*A)^1001 := by ring
   _≤C^2*p^6006*d^2002*U^1001*(3*e*X)^1001 := Nat.mul_le_mul_left _ hpow
   _=(p^2000*X^1001)*(C^2*3^1001*p^4006*(U*e*d^2)^1001) := by ring
 by_contra hn
 have hpos : 0<p^2000*X^1001 := by positivity
 have hlt := Nat.mul_lt_mul_of_pos_left
  (show C^2*3^1001*p^4006*(U*e*d^2)^1001<X^999*T^2002*Q^2002 by omega) hpos
 omega
#print axioms eliminate_square_size
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_prime_abc_eliminated (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A) (hAs : IsSquare A) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) :
 ∃Q : ℕ, 0<Q ∧ MultiplierTransferRadical.radical A^2*Q^2=A ∧
 (p^(a-(P+1).factorization p))^999*(p^((P+1).factorization p))^2002*Q^2002≤
 C^2*3^1001*p^4006*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^1001 := by
 let t := (P+1).factorization p
 let L := ordCompl[p] (P+1)
 have ht : t≤a := prime_multiplier_valuation_le p a d P hp hp3 hd hs
 obtain ⟨e,he,hbal⟩ :=
  canonical_reduction_from_original m P U D p a A 1 d P hp hP hc hm (by simp) hs hb (by simpa [t] using ht)
 have he' : D*sigma 1 A=p^(a-t)*e := by simpa [t] using he
 have hbal' : U*A=e*d*L := by simpa [L] using hbal
 have hPL : P+1=p^t*L := (Nat.ordProj_mul_ordCompl_eq_self (P+1) p).symm
 have hL : p.Coprime L := Nat.coprime_ordCompl hp (by omega)
 have hab := prime_reduction_abc C p a t d P U A e L habc hp hp3 hd ht hU hA hL hs hPL hbal'
 obtain ⟨Q,hQ,hAQ,hbig⟩ := MultiplierTransferRadical.constructed_square_radical_saving A
  ((p^(a-t+1))^1000*(p^t)^1001) C (p^3*d*U) hA hAs hab
 have hsize := reduction_size_bound p a t U A e d P L hp hp3 ht (Nat.pos_of_ne_zero hP) hs hPL hbal'
 have hleft : ((p^(a-t+1))^1000*(p^t)^1001)^2 =
  ((p^(a-t))*p)^2000*(p^t)^2002 := by
  rw [pow_add,pow_one]
  simp only [mul_pow,←pow_mul,Nat.mul_assoc]
 rw [hleft] at hbig
 have hnew := eliminate_square_size p (p^(a-t)) (p^t) U A e d Q C
  hp.pos (pow_pos hp.pos _) hsize hbig
 have heval : e=D*sigma 1 A/p^(a-t) := by
  rw [he',Nat.mul_comm]
  exact (Nat.mul_div_cancel e (pow_pos hp.pos _)).symm
 rw [heval] at hnew
 exact ⟨Q,hQ,hAQ,hnew⟩
#print axioms original_prime_abc_eliminated
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open MultiplierTransferCertificates
theorem square_supplier_modulus (r h p : ℤ) (k : ℕ) (hs : h*p^k=r^2+r+1) :
 r^2∣((1-r)*h)*p^k-1 := by
 refine ⟨-r,?_⟩
 nlinarith only [congrArg (fun x : ℤ => (1-r)*x) hs]

theorem balanced_square_modulus (r e p z d P U A : ℤ)
 (hpoly : 1+p+p^2+p^3+p^4=d*P) (hb : e*d*(z*P+1)=U*z*A)
 (hrA : r^2∣A) : r^2∣e*(z*(1+p+p^2+p^3+p^4)+d) := by
 obtain ⟨a,ha⟩ := hrA
 refine ⟨U*z*a,?_⟩
 rw [hpoly]
 calc
  e*(z*(d*P)+d)=e*d*(z*P+1) := by ring
  _=U*z*A := hb
  _=r^2*(U*z*a) := by rw [ha]; ring

theorem local_square_coarse (r h e p z d P U A : ℤ) (k : ℕ)
 (hk : 1≤k) (hk4 : k≤4) (hr : 3≤r) (hh : 1≤h) (hz : 1≤z) (hd : 1≤d)
 (hc : IsCoprime r e) (hs : h*p^k=r^2+r+1)
 (hpoly : 1+p+p^2+p^3+p^4=d*P) (hb : e*d*(z*P+1)=U*z*A) (hrA : r^2∣A) :
 p^k≤600*h^5*(z+d)^(2*k) := by
 have hG := square_supplier_modulus r h p k hs
 have hF := balanced_square_modulus r e p z d P U A hpoly hb hrA
 have hcases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
 rcases hcases with rfl | rfl | rfl | rfl
 · have hw := weighted41 (r^2) e p ((1-r)*h) z d hG hF
   have hR : r^2∣RR41 ((1-r)*h) z d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact square_supplier41 r h z d p hr hh hz hd hs hR
 · have hw := weighted42 (r^2) e p ((1-r)*h) z d hG hF
   have hR : r^2∣RR42 ((1-r)*h) z d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact square_supplier42 r h z d p hr hh hz hd hs hR
 · have hw := weighted43 (r^2) e p ((1-r)*h) z d hG hF
   have hR : r^2∣RR43 ((1-r)*h) z d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact square_supplier43 r h z d p hr hh hz hd hs hR
 · have hw := weighted44 (r^2) e p ((1-r)*h) z d hG hF
   have hR : r^2∣RR44 ((1-r)*h) z d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact square_supplier44 r h z d p hr hh hz hd hs hR
#print axioms local_square_coarse
theorem local_square_refined (r h e p d P U A : ℤ) (k : ℕ)
 (hk : 1≤k) (hk3 : k≤3) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) (hp : 0≤p)
 (hc : IsCoprime r e) (hs : h*p^k=r^2+r+1)
 (hpoly : 1+p+p^2+p^3+p^4=d*P) (hb : e*d*(P+1)=U*A) (hrA : r^2∣A) :
 p^(3*k)≤29400^3*h^15*d^(4*k) := by
 have hG := square_supplier_modulus r h p k hs
 have hF := balanced_square_modulus r e p 1 d P U A hpoly (by simpa using hb) hrA
 have hcases : k=1 ∨ k=2 ∨ k=3 := by omega
 rcases hcases with rfl | rfl | rfl
 · have hw := weighted41 (r^2) e p ((1-r)*h) 1 d hG hF
   have hR : r^2∣RR41 ((1-r)*h) 1 d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact prime_square_power41 r h d p hr hh hd hp hs hR
 · have hw := weighted42 (r^2) e p ((1-r)*h) 1 d hG hF
   have hR : r^2∣RR42 ((1-r)*h) 1 d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact prime_square_power42 r h d p hr hh hd hp hs hR
 · have hw := weighted43 (r^2) e p ((1-r)*h) 1 d hG hF
   have hR : r^2∣RR43 ((1-r)*h) 1 d := hc.pow_left.dvd_of_dvd_mul_left hw
   exact prime_square_power43 r h d p hr hh hd hp hs hR
#print axioms local_square_refined
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem supplier_power_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ)
 (p d K α β γ : ℕ)
 (hloc : ∀i∈s, p^(α*k i)≤K*(h i)^β*d^(γ*k i)) :
 p^(α*s.sum k)≤K^s.card*(s.prod h)^β*d^(γ*s.sum k) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hiB := hloc i (Finset.mem_insert_self _ _)
   have hsB := ih (fun j hj => hloc j (Finset.mem_insert_of_mem hj))
   simp only [Finset.sum_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
   calc
    p^(α*(k i+s.sum k))=p^(α*k i)*p^(α*s.sum k) := by rw [Nat.mul_add,pow_add]
    _≤(K*(h i)^β*d^(γ*k i))*(K^s.card*(s.prod h)^β*d^(γ*s.sum k)) :=
      Nat.mul_le_mul hiB hsB
    _=K^(s.card+1)*(h i*s.prod h)^β*d^(γ*(k i+s.sum k)) := by
      rw [pow_succ,mul_pow,Nat.mul_add,pow_add]
      ring
#print axioms supplier_power_product

theorem natural_power_mono (K a b : ℕ) (hK : 1≤K) (hab : a≤b) : K^a≤K^b := by
 calc
  K^a=K^a*1 := by ring
  _≤K^a*K^(b-a) := Nat.mul_le_mul_left _ (one_le_pow₀ hK)
  _=K^b := by rw [←pow_add,Nat.add_sub_of_le hab]

theorem refined_supplier_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (p d : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=3)
 (hloc : ∀i∈s, p^(3*k i)≤29400^3*(h i)^15*d^(4*k i)) :
 p^9≤29400^9*(s.prod h)^15*d^12 := by
 have hn : s.card≤3 := by
  calc
   s.card=s.sum (fun _ => 1) := by simp
   _≤s.sum k := Finset.sum_le_sum hk
   _=3 := hJ
 have hprod := supplier_power_product s k h p d (29400^3) 3 15 4 hloc
 rw [hJ] at hprod
 have hK := natural_power_mono (29400^3) s.card 3 (by norm_num) hn
 have hK' : (29400^3)^s.card≤29400^9 := by simpa only [←pow_mul] using hK
 calc
  p^9≤(29400^3)^s.card*(s.prod h)^15*d^12 := hprod
  _≤29400^9*(s.prod h)^15*d^12 :=
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK')
#print axioms refined_supplier_product

theorem refined_global_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (r H C d p Y : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=3)
 (hloc : ∀i∈s, p^(3*k i)≤29400^3*(h i)^15*d^(4*k i))
 (hr : r≤12*C) (hY : Y=C*H*s.prod h*d^2) :
 (r*H)^15*d^18*p^9≤12^15*29400^9*Y^15 := by
 have hprod := refined_supplier_product s k h p d hk hJ hloc
 have hrpow := Nat.pow_le_pow_left hr 15
 have hm := Nat.mul_le_mul_right (H^15*(s.prod h)^15*d^30) hrpow
 calc
  (r*H)^15*d^18*p^9≤(r*H)^15*d^18*(29400^9*(s.prod h)^15*d^12) :=
   Nat.mul_le_mul_left _ hprod
  _=29400^9*(r^15*(H^15*(s.prod h)^15*d^30)) := by ring
  _≤29400^9*((12*C)^15*(H^15*(s.prod h)^15*d^30)) := Nat.mul_le_mul_left _ hm
  _=12^15*29400^9*Y^15 := by rw [hY]; ring
#print axioms refined_global_product
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem coarse_supplier_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (p z d : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=3)
 (hloc : ∀i∈s, p^(k i)≤600*(h i)^5*(z+d)^(2*k i)) :
 p^3≤600^3*(s.prod h)^5*(z+d)^6 := by
 have hn : s.card≤3 := by
  calc
   s.card=s.sum (fun _ => 1) := by simp
   _≤s.sum k := Finset.sum_le_sum hk
   _=3 := hJ
 have hprod := supplier_power_product s k h p (z+d) 600 1 5 2 (by simpa using hloc)
 rw [hJ] at hprod
 have hK := natural_power_mono 600 s.card 3 (by norm_num) hn
 calc
  p^3≤600^s.card*(s.prod h)^5*(z+d)^6 := hprod
  _≤600^3*(s.prod h)^5*(z+d)^6 :=
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
#print axioms coarse_supplier_product

theorem coarse_global_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (r H C z d p Y : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=3)
 (hloc : ∀i∈s, p^(k i)≤600*(h i)^5*(z+d)^(2*k i))
 (hM : 1≤s.prod h) (hz : 1≤z) (hd : 1≤d)
 (hr : r≤12*C) (hY : Y=C*H*s.prod h*z*d^2) :
 (r*H)^6*p^3*d^6≤12^6*2^6*600^3*Y^6 := by
 have hprod := coarse_supplier_product s k h p z d hk hJ hloc
 have hzle : z≤z*d := by simpa using Nat.mul_le_mul_left z hd
 have hdle : d≤z*d := by simpa using Nat.mul_le_mul_right d hz
 have hL : z+d≤2*z*d := by nlinarith only [hzle,hdle]
 have hLpow := Nat.pow_le_pow_left hL 6
 have hMpow := natural_power_mono (s.prod h) 5 6 hM (by omega)
 have hstep : p^3*d^6≤600^3*2^6*(s.prod h)^6*z^6*d^12 := by
  calc
   p^3*d^6≤(600^3*(s.prod h)^5*(z+d)^6)*d^6 := Nat.mul_le_mul_right _ hprod
   _≤(600^3*(s.prod h)^5*(2*z*d)^6)*d^6 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLpow)
   _=(600^3*(s.prod h)^5)*((2*z*d)^6*d^6) := by ring
   _≤(600^3*(s.prod h)^6)*((2*z*d)^6*d^6) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMpow)
   _=600^3*2^6*(s.prod h)^6*z^6*d^12 := by ring
 have hrpow := Nat.pow_le_pow_left hr 6
 have hm := Nat.mul_le_mul_right (H^6*(s.prod h)^6*z^6*d^12) hrpow
 calc
  (r*H)^6*p^3*d^6=(r*H)^6*(p^3*d^6) := by ring
  _≤(r*H)^6*(600^3*2^6*(s.prod h)^6*z^6*d^12) := Nat.mul_le_mul_left _ hstep
  _=(600^3*2^6)*(r^6*(H^6*(s.prod h)^6*z^6*d^12)) := by ring
  _≤(600^3*2^6)*((12*C)^6*(H^6*(s.prod h)^6*z^6*d^12)) := Nat.mul_le_mul_left _ hm
  _=12^6*2^6*600^3*Y^6 := by rw [hY]; ring
#print axioms coarse_global_product
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem sigma_square_formula (r : ℕ) (hr : r.Prime) :
 sigma 1 (r^2)=r^2+r+1 := by
 rw [sigma_one_apply_prime_pow hr]
 norm_num [Finset.sum_range_succ]
 ring
theorem supplier_cofactor_positive (r v p k h : ℕ) (hr : r.Prime)
 (hs : sigma 1 (r^v)=h*p^k) : 0<h := by
 have hh := sigma_pos 1 (r^v) (pow_ne_zero _ hr.ne_zero)
 rw [hs] at hh
 by_contra hn
 have hz : h=0 := by omega
 simp [hz] at hh
theorem quartic_supplier_int (p d P : ℕ) (hp : p.Prime) (hs : sigma 1 (p^4)=d*P) :
 1+(p:ℤ)+(p:ℤ)^2+(p:ℤ)^3+(p:ℤ)^4=(d:ℤ)*(P:ℤ) := by
 rw [sigma_one_apply_prime_pow hp] at hs
 norm_num [Finset.sum_range_succ] at hs
 exact_mod_cast hs
theorem natural_square_coarse (r h e p z d P U A k : ℕ)
 (hp : p.Prime) (hr : r.Prime) (hr3 : 3≤r) (hk : 1≤k) (hk4 : k≤4)
 (hz : 0<z) (hd : 0<d) (hc : ¬r∣e)
 (hs : sigma 1 (r^2)=h*p^k) (hpoly : sigma 1 (p^4)=d*P)
 (hb : e*d*(z*P+1)=U*z*A) (hrA : r^2∣A) :
 p^k≤600*h^5*(z+d)^(2*k) := by
 have hh := supplier_cofactor_positive r 2 p k h hr hs
 have hcomp : h*p^k=r^2+r+1 := hs.symm.trans (sigma_square_formula r hr)
 have hcop : IsCoprime (r:ℤ) (e:ℤ) := (hr.coprime_iff_not_dvd.mpr hc).isCoprime
 have hbound := local_square_coarse (r:ℤ) (h:ℤ) (e:ℤ) (p:ℤ) (z:ℤ) (d:ℤ) (P:ℤ) (U:ℤ) (A:ℤ) k
  hk hk4 (by exact_mod_cast hr3) (by exact_mod_cast hh) (by exact_mod_cast hz) (by exact_mod_cast hd)
  hcop (by exact_mod_cast hcomp) (quartic_supplier_int p d P hp hpoly)
  (by exact_mod_cast hb) (by exact_mod_cast hrA)
 exact_mod_cast hbound
#print axioms natural_square_coarse
theorem natural_square_refined (r h e p d P U A k : ℕ)
 (hp : p.Prime) (hr : r.Prime) (hr3 : 3≤r) (hk : 1≤k) (hk3 : k≤3)
 (hd : 0<d) (hc : ¬r∣e)
 (hs : sigma 1 (r^2)=h*p^k) (hpoly : sigma 1 (p^4)=d*P)
 (hb : e*d*(P+1)=U*A) (hrA : r^2∣A) :
 p^(3*k)≤29400^3*h^15*d^(4*k) := by
 have hh := supplier_cofactor_positive r 2 p k h hr hs
 have hcomp : h*p^k=r^2+r+1 := hs.symm.trans (sigma_square_formula r hr)
 have hcop : IsCoprime (r:ℤ) (e:ℤ) := (hr.coprime_iff_not_dvd.mpr hc).isCoprime
 have hbound := local_square_refined (r:ℤ) (h:ℤ) (e:ℤ) (p:ℤ) (d:ℤ) (P:ℤ) (U:ℤ) (A:ℤ) k
  hk hk3 (by exact_mod_cast hr3) (by exact_mod_cast hh) (by exact_mod_cast hd) (by positivity)
  hcop (by exact_mod_cast hcomp) (quartic_supplier_int p d P hp hpoly)
  (by exact_mod_cast hb) (by exact_mod_cast hrA)
 exact_mod_cast hbound
#print axioms natural_square_refined
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open ArithmeticFunction
theorem family_estimate_11 (s : Finset ℕ) (k h : ℕ → ℕ) (p e z d P U A R H C Y : ℕ)
 (hp : p.Prime) (hz : 0<z) (hd : 0<d)
 (hk : ∀q∈s, 1≤k q) (hJ : s.sum k=3)
 (hprime : ∀q∈s, q.Prime) (hthree : ∀q∈s, 3≤q)
 (hcof : ∀q∈s, sigma 1 (q^2)=h q*p^(k q))
 (hdiv : ∀q∈s, q^2∣A) (hnd : ∀q∈s, ¬q∣e)
 (hpoly : sigma 1 (p^4)=d*P) (hbal : e*d*(z*P+1)=U*z*A)
 (hR : R≤12*C) (hY : Y=C*H*s.prod h*z*d^2) :
 (R*H)^6*p^3*d^6≤12^6*2^6*600^3*Y^6 := by
 have hloc : ∀q∈s, p^(k q)≤600*(h q)^5*(z+d)^(2*k q) := by
  intro q hq
  have hle : k q≤s.sum k := Finset.single_le_sum (fun i hi => Nat.zero_le _) hq
  have hk4 : k q≤4 := by omega
  exact natural_square_coarse q (h q) e p z d P U A (k q) hp (hprime q hq)
   (hthree q hq) (hk q hq) hk4 hz hd (hnd q hq) (hcof q hq) hpoly hbal (hdiv q hq)
 have hM : 0<s.prod h := by
  apply Finset.prod_pos
  intro q hq
  exact supplier_cofactor_positive q 2 p (k q) (h q) (hprime q hq) (hcof q hq)
 exact coarse_global_product s k h R H C z d p Y hk hJ hloc hM hz hd hR hY
#print axioms family_estimate_11

theorem family_estimate_12 (s : Finset ℕ) (k h : ℕ → ℕ) (p e d P U A R H C Y : ℕ)
 (hp : p.Prime) (hd : 0<d)
 (hk : ∀q∈s, 1≤k q) (hJ : s.sum k=3)
 (hprime : ∀q∈s, q.Prime) (hthree : ∀q∈s, 3≤q)
 (hcof : ∀q∈s, sigma 1 (q^2)=h q*p^(k q))
 (hdiv : ∀q∈s, q^2∣A) (hnd : ∀q∈s, ¬q∣e)
 (hpoly : sigma 1 (p^4)=d*P) (hbal : e*d*(P+1)=U*A)
 (hR : R≤12*C) (hY : Y=C*H*s.prod h*d^2) :
 (R*H)^15*d^18*p^9≤12^15*29400^9*Y^15 := by
 have hloc : ∀q∈s, p^(3*k q)≤29400^3*(h q)^15*d^(4*k q) := by
  intro q hq
  have hle : k q≤s.sum k := Finset.single_le_sum (fun i hi => Nat.zero_le _) hq
  have hk3 : k q≤3 := by omega
  exact natural_square_refined q (h q) e p d P U A (k q) hp (hprime q hq)
   (hthree q hq) (hk q hq) hk3 hd (hnd q hq) (hcof q hq) hpoly hbal (hdiv q hq)
 exact refined_global_product s k h R H C d p Y hk hJ hloc hR hY
#print axioms family_estimate_12
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
def supVal (A p q : ℕ) : ℕ := (sigma 1 (q^A.factorization q)).factorization p
def supCof (A p q : ℕ) : ℕ := ordCompl[p] (sigma 1 (q^A.factorization q))
def squareSuppliers (A p R : ℕ) : Finset ℕ := (supplierSet A p).erase R

theorem supCof_identity (A p q : ℕ) :
 sigma 1 (q^A.factorization q)=supCof A p q*p^(supVal A p q) := by
 have hh := Nat.ordProj_mul_ordCompl_eq_self (sigma 1 (q^A.factorization q)) p
 change p^(supVal A p q)*supCof A p q=sigma 1 (q^A.factorization q) at hh
 exact hh.symm.trans (mul_comm _ _)

theorem supCof_positive (A p q : ℕ) (hq : q.Prime) : 0<supCof A p q :=
 Nat.ordCompl_pos p (sigma_pos 1 (q^A.factorization q) (pow_ne_zero _ hq.ne_zero)).ne'

theorem supVal_positive (A p q : ℕ) (hq : q∈supplierSet A p) : 1≤supVal A p q :=
 (Finset.mem_filter.mp hq).2

theorem supVal_sum (A p : ℕ) (hA : A≠0) :
 (supplierSet A p).sum (supVal A p)=(sigma 1 A).factorization p := by
 change (A.primeFactors.filter (fun q => 0<supVal A p q)).sum (supVal A p)=_
 rw [positive_filter_sum]
 exact (sigma_supplier_valuation A p hA).symm
#print axioms supVal_sum

theorem square_supplier_sum (A p R : ℕ) (hA : A≠0)
 (hR : R∈supplierSet A p) (hv : (sigma 1 A).factorization p=4) (hk : supVal A p R=1) :
 (squareSuppliers A p R).sum (supVal A p)=3 := by
 have hh := Finset.sum_erase_add (supplierSet A p) (supVal A p) hR
 rw [supVal_sum A p hA,hv,hk] at hh
 change (squareSuppliers A p R).sum (supVal A p)+1=4 at hh
 omega
#print axioms square_supplier_sum

theorem higher_supplier_product (A p D R : ℕ) (hA : A≠0) (hp : p≠0)
 (hR : R∈supplierSet A p) (hv : (sigma 1 A).factorization p=4) :
 D*sigma 1 A/p^4 =
 D*sigma 1 (residualPart A p)*supCof A p R*
 (squareSuppliers A p R).prod (supCof A p) := by
 have he := exact_supplier_product_with_B A p D 4 hA hv hp
 change D*sigma 1 A/p^4=D*sigma 1 (residualPart A p)*(supplierSet A p).prod (supCof A p) at he
 have hh := Finset.prod_erase_mul (supplierSet A p) (supCof A p) hR
 change (squareSuppliers A p R).prod (supCof A p)*supCof A p R=(supplierSet A p).prod (supCof A p) at hh
 rw [he,←hh]
 ring
#print axioms higher_supplier_product

theorem odd_component_three (A q : ℕ) (hodd : A%2=1) (hq : q∈A.primeFactors) : 3≤q := by
 have hp := Nat.prime_of_mem_primeFactors hq
 have hdiv := (Nat.mem_primeFactors.mp hq).2.1
 by_contra hn
 have heq : q=2 := by have hh := hp.two_le; omega
 subst q
 have hz := Nat.mod_eq_zero_of_dvd hdiv
 omega
#print axioms odd_component_three

theorem residual_weight_le (A p U D : ℕ) (hD : 0<D) :
 U*residualPart A p≤U*D*sigma 1 (residualPart A p) := by
 have hm := Nat.mul_le_mul_right (sigma 1 (residualPart A p)) hD
 have hB := (residual_le_sigma A p).trans (by simpa using hm)
 have hh := Nat.mul_le_mul_left U hB
 nlinarith only [hh]

theorem square_component_size (A p q : ℕ) (hp : p.Prime) (hodd : A%2=1)
 (hq : q∈supplierSet A p) (hv : A.factorization q=2) : 2*p≤3*q^2 := by
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hq3 := odd_component_three A q hodd (Finset.mem_filter.mp hq).1
 have hk := supVal_positive A p q hq
 have hH := supCof_positive A p q hqp
 have hs := supCof_identity A p q
 rw [hv] at hs
 have hpPow : p≤p^(supVal A p q) := by
  simpa using natural_power_mono p 1 (supVal A p q) hp.one_le hk
 have hm := Nat.mul_le_mul_right (p^(supVal A p q)) hH
 have hPsig : p≤sigma 1 (q^2) := by
  rw [hs]
  exact hpPow.trans (by simpa using hm)
 have hupper := prime_power_sigma_upper q 2 hqp hq3
 nlinarith only [hPsig,hupper]
#print axioms square_component_size

theorem higher_supplier_gap (A p U D R : ℕ) (hp : p.Prime) (hD : 0<D) (hodd : A%2=1)
 (hR : R∈supplierSet A p) (hR2 : R^2≤p)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hgap : p≤6*U*residualPart A p ∨ ∃q∈supplierSet A p, q≤6*U*residualPart A p) :
 R≤12*(U*D*sigma 1 (residualPart A p)) := by
 have hweight := residual_weight_le A p U D hD
 have hRp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR).1
 rcases hgap with hgap | ⟨q,hq,hqb⟩
 · have hself : R≤R^2 := by
    have hh := Nat.mul_le_mul_left R hRp.one_le
    simpa [pow_two] using hh
   nlinarith only [hself,hR2,hgap,hweight]
 · by_cases heq : q=R
   · subst q
     nlinarith only [hqb,hweight]
   · have hqS : q∈squareSuppliers A p R := Finset.mem_erase.mpr ⟨heq,hq⟩
     have hqsize := square_component_size A p q hp hodd hq (hsq q hqS)
     have hRq : R≤2*q := by
      by_contra hn
      have hh := Nat.pow_le_pow_left (show 2*q+1≤R by omega) 2
      nlinarith only [hh,hR2,hqsize,Nat.zero_le q,Nat.zero_le (q^2)]
     nlinarith only [hRq,hqb,hweight]
#print axioms higher_supplier_gap
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem t_zero_quotient_balance (m x U D p A z d P : ℕ)
 (hp : p.Prime) (hP : P≠0) (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) :
 (D*sigma 1 A/p^4)*d*(z*P+1)=U*z*A := by
 obtain ⟨e,he,hbal⟩ :=
  canonical_reduction_from_original m x U D p 4 A z d P hp hP hc hm hx hs hb (by omega)
 simp only [ht,Nat.sub_zero] at he
 have heval : e=D*sigma 1 A/p^4 := by
  rw [he,Nat.mul_comm]
  exact (Nat.mul_div_cancel e (pow_pos hp.pos 4)).symm
 rw [heval] at hbal
 change U*z*A=(D*sigma 1 A/p^4)*d*((z*P+1)/p^((z*P+1).factorization p)) at hbal
 rw [ht,pow_zero,Nat.div_one] at hbal
 exact hbal.symm
#print axioms t_zero_quotient_balance

theorem original_canonical_estimates (m x U D p A z d P R : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hz : 0<z) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z) (hodd : A%2=1) (hxp : p≤x)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hR2 : R^2≤p)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 (R*supCof A p R)^6*p^3*d^6≤12^6*2^6*600^3*(U*(D*sigma 1 A/p^4)*z*d^2)^6 ∧
 (z=1 → (R*supCof A p R)^15*d^18*p^9≤12^15*29400^9*(U*(D*sigma 1 A/p^4)*z*d^2)^15) := by
 let s := squareSuppliers A p R
 let e := D*sigma 1 A/p^4
 let H := supCof A p R
 let C := U*D*sigma 1 (residualPart A p)
 have hv := t_zero_valuation_from_branch p 4 U z A D d P hp hA.ne' hU.ne' hz.ne' hD.ne' hd.ne'
  hc hs ht hbranch (original_to_supplier_balance m x U D p 4 A z d P hP hc hm hx hs hb)
 have hJ : s.sum (supVal A p)=3 := square_supplier_sum A p R hA.ne' hR hv hkR
 have hsub : s⊆supplierSet A p := fun q hq => (Finset.mem_erase.mp hq).2
 have hk : ∀q∈s, 1≤supVal A p q := fun q hq => supVal_positive A p q (hsub hq)
 have hprime : ∀q∈s, q.Prime := fun q hq =>
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsub hq)).1
 have hthree : ∀q∈s, 3≤q := fun q hq =>
  odd_component_three A q hodd (Finset.mem_filter.mp (hsub hq)).1
 have hcof : ∀q∈s, sigma 1 (q^2)=supCof A p q*p^(supVal A p q) := by
  intro q hq
  have hh := supCof_identity A p q
  rw [hsq q hq] at hh
  exact hh
 have hdiv : ∀q∈s, q^2∣A := by
  intro q hq
  have hh : q^(A.factorization q)∣A := ((hprime q hq).pow_dvd_iff_le_factorization hA.ne').mpr le_rfl
  rwa [hsq q hq] at hh
 have hbal : e*d*(z*P+1)=U*z*A := t_zero_quotient_balance m x U D p A z d P hp hP hc hm hx hs hb ht
 have hcard : (supplierSet A p).card≤4 := supplier_count A p 4 hA.ne' hv
 have hgap := original_supplier_gap m x U D p 4 A hp hA.ne' hU hc hm hb hxp hcard
 have hRbound : R≤12*C := higher_supplier_gap A p U D R hp hD hodd hR hR2 hsq hgap
 have hY : U*e*z*d^2=C*H*s.prod (supCof A p)*z*d^2 := by
  dsimp [e,C,H,s]
  rw [higher_supplier_product A p D R hA.ne' hp.ne_zero hR hv]
  ring
 constructor
 · exact family_estimate_11 s (supVal A p) (supCof A p) p e z d P U A R H C (U*e*z*d^2)
    hp hz hd hk hJ hprime hthree hcof hdiv hnd hs hbal hRbound hY
 · intro hz1
   subst z
   exact family_estimate_12 s (supVal A p) (supCof A p) p e d P U A R H C (U*e*1*d^2)
    hp hd hk hJ hprime hthree hcof hdiv hnd hs (by simpa using hbal) hRbound (by simpa using hY)
#print axioms original_canonical_estimates
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem power_component_le_sigma (q v : ℕ) (hq : q.Prime) :
 q^v≤sigma 1 (q^v) := by
 rw [sigma_one_apply_prime_pow hq]
 apply Finset.single_le_sum (fun i hi => Nat.zero_le _)
 exact Finset.mem_range.mpr (by omega)

theorem higher_large_cofactor (A p R : ℕ)
 (hR : R∈supplierSet A p) (hk : supVal A p R=1)
 (hv : 4≤A.factorization R) (hlarge : p<R^2) : p<supCof A p R := by
 have hRp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR).1
 have hs := supCof_identity A p R
 rw [hk,pow_one] at hs
 have hpow := natural_power_mono R 4 (A.factorization R) hRp.one_le hv
 have hsig := power_component_le_sigma R (A.factorization R) hRp
 have hp2 : (p+1)^2≤R^4 := by
  simpa only [←pow_mul] using Nat.pow_le_pow_left (show p+1≤R^2 by omega) 2
 by_contra hn
 have hm := Nat.mul_le_mul_right p (show supCof A p R≤p by omega)
 nlinarith only [hs,hpow,hsig,hp2,hm,Nat.zero_le p]
#print axioms higher_large_cofactor

theorem original_large_supplier (m x U D p A z d P R : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hz : 0<z) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1)
 (hvR : 4≤A.factorization R) (hlarge : p<R^2) :
 p<U*(D*sigma 1 A/p^4)*z*d^2 ∧ p^4≤(U*(D*sigma 1 A/p^4)*z*d^2)^5 := by
 let e := D*sigma 1 A/p^4
 let H := supCof A p R
 let Y := U*e*z*d^2
 have hv := t_zero_valuation_from_branch p 4 U z A D d P hp hA.ne' hU.ne' hz.ne' hD.ne' hd.ne'
  hc hs ht hbranch (original_to_supplier_balance m x U D p 4 A z d P hP hc hm hx hs hb)
 have hbal : e*d*(z*P+1)=U*z*A := t_zero_quotient_balance m x U D p A z d P hp hP hc hm hx hs hb ht
 have hepos : 0<e := by
  by_contra hn
  have he_nonneg : 0≤e := Nat.zero_le e
  have he0 : e=0 := by omega
  rw [he0,zero_mul,zero_mul] at hbal
  have hh := Nat.mul_pos (Nat.mul_pos hU hz) hA
  omega
 have hHd : H∣e := by
  refine ⟨D*sigma 1 (residualPart A p)*(squareSuppliers A p R).prod (supCof A p),?_⟩
  dsimp [H,e]
  rw [higher_supplier_product A p D R hA.ne' hp.ne_zero hR hv]
  ring
 have hHe : H≤e := Nat.le_of_dvd hepos hHd
 have heY : e≤Y := by
  have h1 : e≤U*e := by simpa using Nat.mul_le_mul_right e hU
  have h2 : U*e≤U*e*z := by simpa using Nat.mul_le_mul_left (U*e) hz
  have h3 : U*e*z≤U*e*z*d^2 := by
   have hh := Nat.mul_le_mul_left (U*e*z) (show 1≤d^2 from one_le_pow₀ hd)
   simpa using hh
  exact (h1.trans h2).trans h3
 have hpH : p<H := higher_large_cofactor A p R hR hkR hvR hlarge
 have hpY : p<Y := lt_of_lt_of_le hpH (hHe.trans heY)
 have hYpos : 1≤Y := by omega
 exact ⟨hpY,(Nat.pow_le_pow_left hpY.le 4).trans (natural_power_mono Y 4 5 hYpos (by omega))⟩
#print axioms original_large_supplier
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
theorem strict_power_nat (a b n : ℕ) (hab : a<b) (hn : 0<n) : a^n<b^n := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
 rw [pow_succ,pow_succ]
 calc
  a^k*a≤b^k*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab.le k)
  _<b^k*b := Nat.mul_lt_mul_of_pos_left hab (pow_pos (by omega : 0<b) k)
theorem power_le_cancel_nat (a b n : ℕ) (hn : 0<n) (hh : a^n≤b^n) : a≤b := by
 by_contra hnot
 have hl := strict_power_nat b a n (by omega) hn
 omega
#print axioms power_le_cancel_nat

theorem all_square_product {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (p z d : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=4)
 (hloc : ∀i∈s, p^(k i)≤600*(h i)^5*(z+d)^(2*k i))
 (hM : 1≤s.prod h) (hz : 1≤z) (hd : 1≤d) :
 p^4≤600^4*2^8*(s.prod h*z*d^2)^8 := by
 have hn : s.card≤4 := by
  calc
   s.card=s.sum (fun _ => 1) := by simp
   _≤s.sum k := Finset.sum_le_sum hk
   _=4 := hJ
 have hprod := supplier_power_product s k h p (z+d) 600 1 5 2 (by simpa using hloc)
 rw [hJ] at hprod
 have hK := natural_power_mono 600 s.card 4 (by norm_num) hn
 have hbase : p^4≤600^4*(s.prod h)^5*(z+d)^8 :=
  hprod.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK))
 have hd2 : d≤d^2 := by simpa [pow_two] using Nat.mul_le_mul_left d hd
 have hz0 : z≤z*d^2 := by simpa using Nat.mul_le_mul_left z (show 1≤d^2 from one_le_pow₀ hd)
 have hd0 : d≤z*d^2 := hd2.trans (by simpa using Nat.mul_le_mul_right (d^2) hz)
 have hL : z+d≤2*z*d^2 := by nlinarith only [hz0,hd0]
 have hLp := Nat.pow_le_pow_left hL 8
 have hMp := natural_power_mono (s.prod h) 5 8 hM (by omega)
 calc
  p^4≤600^4*(s.prod h)^5*(z+d)^8 := hbase
  _≤600^4*(s.prod h)^8*(2*z*d^2)^8 :=
   Nat.mul_le_mul (Nat.mul_le_mul_left _ hMp) hLp
  _=600^4*2^8*(s.prod h*z*d^2)^8 := by ring
#print axioms all_square_product

theorem all_square_global {ι : Type*} (s : Finset ι) (k h : ι → ℕ) (p z d C Y : ℕ)
 (hk : ∀i∈s, 1≤k i) (hJ : s.sum k=4)
 (hloc : ∀i∈s, p^(k i)≤600*(h i)^5*(z+d)^(2*k i))
 (hM : 1≤s.prod h) (hz : 1≤z) (hd : 1≤d) (hYpos : 1≤Y)
 (hC : p≤54*C^2) (hY : Y=C*s.prod h*z*d^2) :
 p≤(54^4*600^4*2^8)*Y ∧ p^4≤(54^4*600^4*2^8)^4*Y^5 := by
 let K : ℕ := 54^4*600^4*2^8
 have hP := all_square_product s k h p z d hk hJ hloc hM hz hd
 have hCp := Nat.pow_le_pow_left hC 4
 have hbig : p^8≤K*Y^8 := by
  have hm := Nat.mul_le_mul hCp hP
  calc
   p^8=p^4*p^4 := by ring
   _≤(54*C^2)^4*(600^4*2^8*(s.prod h*z*d^2)^8) := hm
   _=K*Y^8 := by dsimp [K]; rw [hY]; ring
 have hK : 1≤K := by norm_num [K]
 have hKp : K≤K^8 := by simpa using natural_power_mono K 1 8 hK (by omega)
 have hpow : p^8≤(K*Y)^8 := by
  calc
   p^8≤K*Y^8 := hbig
   _≤K^8*Y^8 := Nat.mul_le_mul_right _ hKp
   _=(K*Y)^8 := by ring
 have hlin : p≤K*Y := power_le_cancel_nat p (K*Y) 8 (by omega) hpow
 have hfour := Nat.pow_le_pow_left hlin 4
 have hlast := Nat.mul_le_mul_left (K^4) (natural_power_mono Y 4 5 hYpos (by omega))
 refine ⟨hlin,?_⟩
 calc
  p^4≤K^4*Y^4 := by simpa only [mul_pow] using hfour
  _≤K^4*Y^5 := hlast
#print axioms all_square_global
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem all_square_gap (A p U D : ℕ) (hp : p.Prime) (hD : 0<D) (hU : 0<U)
 (hodd : A%2=1) (hsq : ∀q∈supplierSet A p, A.factorization q=2)
 (hgap : p≤6*U*residualPart A p ∨ ∃q∈supplierSet A p, q≤6*U*residualPart A p) :
 p≤54*(U*D*sigma 1 (residualPart A p))^2 := by
 let C := U*D*sigma 1 (residualPart A p)
 have hw : U*residualPart A p≤C := residual_weight_le A p U D hD
 have hC : 1≤C := by
  dsimp [C]
  exact Nat.mul_pos (Nat.mul_pos hU hD) (sigma_pos 1 _ (residual_positive A p).ne')
 change p≤54*C^2
 have hC2 : C≤C^2 := by simpa [pow_two] using Nat.mul_le_mul_left C hC
 rcases hgap with hg | ⟨q,hq,hqb⟩
 · nlinarith only [hg,hw,hC2]
 · have hsize := square_component_size A p q hp hodd hq (hsq q hq)
   have hqb' : q≤6*C := by nlinarith only [hqb,hw]
   have hpow := Nat.pow_le_pow_left hqb' 2
   nlinarith only [hsize,hpow]
#print axioms all_square_gap

theorem original_all_square_bound (m x U D p A z d P : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hz : 0<z) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A) (hx : x=z*P)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*x=D*(x+1)*sigma 1 m)
 (ht : (z*P+1).factorization p=0) (hbranch : ¬p∣U*D*z) (hodd : A%2=1) (hxp : p≤x)
 (hsq : ∀q∈supplierSet A p, A.factorization q=2)
 (hnd : ∀q∈supplierSet A p, ¬q∣D*sigma 1 A/p^4) :
 p≤(54^4*600^4*2^8)*(U*(D*sigma 1 A/p^4)*z*d^2) ∧
 p^4≤(54^4*600^4*2^8)^4*(U*(D*sigma 1 A/p^4)*z*d^2)^5 := by
 let s := supplierSet A p
 let e := D*sigma 1 A/p^4
 let C := U*D*sigma 1 (residualPart A p)
 have hv := t_zero_valuation_from_branch p 4 U z A D d P hp hA.ne' hU.ne' hz.ne' hD.ne' hd.ne'
  hc hs ht hbranch (original_to_supplier_balance m x U D p 4 A z d P hP hc hm hx hs hb)
 have hJ : s.sum (supVal A p)=4 := (supVal_sum A p hA.ne').trans hv
 have hk : ∀q∈s, 1≤supVal A p q := fun q hq => supVal_positive A p q hq
 have hprime : ∀q∈s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hcof : ∀q∈s, sigma 1 (q^2)=supCof A p q*p^(supVal A p q) := by
  intro q hq
  have hh := supCof_identity A p q
  rwa [hsq q hq] at hh
 have hbal : e*d*(z*P+1)=U*z*A := t_zero_quotient_balance m x U D p A z d P hp hP hc hm hx hs hb ht
 have hloc : ∀q∈s, p^(supVal A p q)≤600*(supCof A p q)^5*(z+d)^(2*supVal A p q) := by
  intro q hq
  have hk4 : supVal A p q≤4 := by
   have hh : supVal A p q≤s.sum (supVal A p) := Finset.single_le_sum (fun i hi => Nat.zero_le (supVal A p i)) hq
   rwa [hJ] at hh
  have hdiv : q^2∣A := by
   have hh := ((hprime q hq).pow_dvd_iff_le_factorization hA.ne').mpr (le_refl (A.factorization q))
   rwa [hsq q hq] at hh
  exact natural_square_coarse q (supCof A p q) e p z d P U A (supVal A p q)
   hp (hprime q hq) (odd_component_three A q hodd (Finset.mem_filter.mp hq).1)
   (hk q hq) hk4 hz hd (hnd q hq) (hcof q hq) hs hbal hdiv
 have hM : 1≤s.prod (supCof A p) := by
  exact Finset.prod_pos (fun q hq => supCof_positive A p q (hprime q hq))
 have hcard : s.card≤4 := supplier_count A p 4 hA.ne' hv
 have hgap := original_supplier_gap m x U D p 4 A hp hA.ne' hU hc hm hb hxp hcard
 have hCbound : p≤54*C^2 := all_square_gap A p U D hp hD hU hodd hsq hgap
 have he : e=D*sigma 1 (residualPart A p)*s.prod (supCof A p) :=
  exact_supplier_product_with_B A p D 4 hA.ne' hv hp.ne_zero
 have hY : U*e*z*d^2=C*s.prod (supCof A p)*z*d^2 := by rw [he]; dsimp [C]; ring
 have hCpos : 0<C := Nat.mul_pos (Nat.mul_pos hU hD) (sigma_pos 1 _ (residual_positive A p).ne')
 have hYpos : 1≤U*e*z*d^2 := by
  rw [hY]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hCpos hM) hz) (pow_pos hd 2)
 exact all_square_global s (supVal A p) (supCof A p) p z d C (U*e*z*d^2)
  hk hJ hloc hM hz hd hYpos hCbound hY
#print axioms original_all_square_bound
end MultiplierTransferGlobal

namespace MultiplierTransferRadical
open Nat Finset
theorem radical_factorization (A q : ℕ) (hq : q∈A.primeFactors) :
 (radical A).factorization q=1 := by
 unfold radical
 rw [Nat.factorization_prod_apply (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)]
 have heq : A.primeFactors.sum (fun r => r.factorization q)=
   A.primeFactors.sum (fun r => if r=q then 1 else 0) := by
  apply Finset.sum_congr rfl
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  by_cases h : r=q
  · subst r
    simp [hrp.factorization]
  · rw [if_neg h]
    exact Nat.factorization_eq_zero_of_not_dvd (by
     intro hd
     have hqp := Nat.prime_of_mem_primeFactors hq
     have hh := (Nat.dvd_prime hrp).mp hd
     rcases hh with hh | hh
     · exact hqp.ne_one hh
     · exact h hh.symm)
 rw [heq]
 simp [hq]
#print axioms radical_factorization

theorem excess_component_divides (A Q q : ℕ) (hA : A≠0) (hQ : 0<Q)
 (hAQ : radical A^2*Q^2=A) (hq : q∈A.primeFactors) :
 q^(A.factorization q-2)∣Q^2 := by
 have hqp := Nat.prime_of_mem_primeFactors hq
 have hh := congrArg (fun n : ℕ => n.factorization q) hAQ
 rw [Nat.factorization_mul (pow_ne_zero _ (rad_pos A).ne') (pow_ne_zero _ hQ.ne'),
   Nat.factorization_pow, Nat.factorization_pow] at hh
 simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
 rw [radical_factorization A q hq] at hh
 apply (hqp.pow_dvd_iff_le_factorization (pow_ne_zero _ hQ.ne')).mpr
 rw [Nat.factorization_pow]
 simp only [Finsupp.smul_apply,smul_eq_mul]
 omega
#print axioms excess_component_divides

theorem excess_component_le (A Q q : ℕ) (hA : A≠0) (hQ : 0<Q)
 (hAQ : radical A^2*Q^2=A) (hq : q∈A.primeFactors) :
 q^(A.factorization q-2)≤Q^2 :=
 Nat.le_of_dvd (pow_pos hQ 2) (excess_component_divides A Q q hA hQ hAQ hq)
#print axioms excess_component_le
end MultiplierTransferRadical

namespace MultiplierTransferGlobal
set_option maxRecDepth 10000 in
theorem cancel_positive_power (p n L R : ℕ) (hp : 0<p) (h : p^n*L≤p^n*R) : L≤R := by
 by_contra hn
 have hh := Nat.mul_lt_mul_of_pos_left (show R<L by omega) (pow_pos hp n)
 omega

theorem quartic_abc_reduced (p Q K Y : ℕ) (hp : 0<p)
 (h : p^3996*Q^2002≤K*p^4006*Y^1001) :
 Q^2002≤K*p^10*Y^1001 := by
 apply cancel_positive_power p 3996 _ _ hp
 calc
  p^3996*Q^2002≤K*p^4006*Y^1001 := h
  _=p^3996*(K*p^10*Y^1001) := by ring
#print axioms quartic_abc_reduced

theorem exponent_transfer_fifths (p Y K a b : ℕ) (hp : 1≤p) (hK : 1≤K)
 (hb : 1≤b) (hab : 4*b≤5*a) (h : p^a≤K*Y^b) :
 p^4≤K^5*Y^5 := by
 have hpow := Nat.pow_le_pow_left h 5
 have hleft : (p^4)^b≤(p^a)^5 := by
  simpa only [←pow_mul] using natural_power_mono p (4*b) (a*5) hp (by omega)
 have hKpow : K^5≤K^(5*b) := natural_power_mono K 5 (5*b) hK (by omega)
 have hh : (p^4)^b≤(K^5*Y^5)^b := by
  calc
   (p^4)^b≤(p^a)^5 := hleft
   _≤(K*Y^b)^5 := hpow
   _=K^5*Y^(5*b) := by simp only [mul_pow,←pow_mul,Nat.mul_comm]
   _≤K^(5*b)*Y^(5*b) := Nat.mul_le_mul_right _ hKpow
   _=(K^5*Y^5)^b := by simp only [mul_pow,←pow_mul]
 exact power_le_cancel_nat _ _ b hb hh
#print axioms exponent_transfer_fifths

theorem high_supplier_power (p R v Q : ℕ) (hR : 1≤R) (hv : 12≤v)
 (hsize : p≤2*R^v) (hexcess : R^(v-2)≤Q^2) :
 p^5≤32*Q^12 := by
 have hpow := Nat.pow_le_pow_left hsize 5
 have hvpow : (R^v)^5≤(R^(v-2))^6 := by
  simpa only [←pow_mul] using natural_power_mono R (v*5) ((v-2)*6) hR (by omega)
 have hQpow := Nat.pow_le_pow_left hexcess 6
 calc
  p^5≤(2*R^v)^5 := hpow
  _=32*(R^v)^5 := by ring
  _≤32*(R^(v-2))^6 := Nat.mul_le_mul_left _ hvpow
  _≤32*(Q^2)^6 := Nat.mul_le_mul_left _ hQpow
  _=32*Q^12 := by ring
#print axioms high_supplier_power

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem high_supplier_abc_bound (p R v Q K Y : ℕ)
 (hp : 1≤p) (hR : 1≤R) (hv : 12≤v) (hK : 1≤K)
 (hsize : p≤2*R^v) (hexcess : R^(v-2)≤Q^2)
 (habc : Q^2002≤K*p^10*Y^1001) :
 p^4≤(32^1001*K^6)^5*Y^5 := by
 have hfirst := high_supplier_power p R v Q hR hv hsize hexcess
 have hf := Nat.pow_le_pow_left hfirst 1001
 have ha := Nat.pow_le_pow_left habc 6
 have hboth : p^5005≤32^1001*K^6*p^60*Y^6006 := by
  calc
   p^5005=(p^5)^1001 := by simp only [←pow_mul]
   _≤(32*Q^12)^1001 := hf
   _=32^1001*(Q^2002)^6 := by ring
   _≤32^1001*(K*p^10*Y^1001)^6 := Nat.mul_le_mul_left _ ha
   _=32^1001*K^6*p^60*Y^6006 := by ring
 have hcan : p^4945≤(32^1001*K^6)*Y^6006 := by
  apply cancel_positive_power p 60 _ _ hp
  calc
   p^60*p^4945=p^5005 := by ring
   _≤32^1001*K^6*p^60*Y^6006 := hboth
   _=p^60*((32^1001*K^6)*Y^6006) := by ring
 exact exponent_transfer_fifths p Y (32^1001*K^6) 4945 6006 hp
  (Nat.mul_pos (pow_pos (by omega) _) (pow_pos hK _)) (by omega) (by omega) hcan
#print axioms high_supplier_abc_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_high_supplier_bound (C m P U D p A d R : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A)
 (hAs : IsSquare A) (hd : 0<d) (hc : p.Coprime A)
 (hm : m=p^4*A) (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hodd : A%2=1)
 (hR : R∈supplierSet A p) (hk : supVal A p R=1) (hv : 12≤A.factorization R) :
 p^4≤(32^1001*(C^2*3^1001)^6)^5*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let K := C^2*3^1001
 let Y := U*(D*sigma 1 A/p^4)*d^2
 obtain ⟨Q,hQ,hAQ,hh⟩ := original_prime_abc_eliminated C m P U D p 4 A d
  habc hp hp3 hP hU hA hAs hd hc hm hs hb
 simp only [ht,Nat.sub_zero,pow_zero,one_pow,mul_one,←pow_mul] at hh
 change p^3996*Q^2002≤K*p^4006*Y^1001 at hh
 have hK : 1≤K := by
  have hpos := Nat.mul_pos (pow_pos hp.pos 3996) (pow_pos hQ 2002)
  by_contra hn
  have hz : K=0 := by omega
  rw [hz,zero_mul,zero_mul] at hh
  omega
 have hsmall := quartic_abc_reduced p Q K Y hp.pos hh
 have hRm := (Finset.mem_filter.mp hR).1
 have hRp := Nat.prime_of_mem_primeFactors hRm
 have hR3 := odd_component_three A R hodd hRm
 have hexcess := MultiplierTransferRadical.excess_component_le A Q R hA.ne' hQ hAQ hRm
 have hlocal := supCof_identity A p R
 rw [hk,pow_one] at hlocal
 have hH := supCof_positive A p R hRp
 have hpσ : p≤sigma 1 (R^A.factorization R) := by
  rw [hlocal]
  simpa using Nat.mul_le_mul_right p hH
 have hupper := prime_power_sigma_upper R (A.factorization R) hRp hR3
 have hsize : p≤2*R^A.factorization R := by nlinarith only [hpσ,hupper]
 exact high_supplier_abc_bound p R (A.factorization R) Q K Y hp.one_le hRp.one_le hv hK hsize hexcess hsmall
#print axioms original_high_supplier_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem supplier_valuation_weight (A p D R : ℕ) (hA : 0<A) (hp : p.Prime) (hD : 0<D)
 (hR : R∈supplierSet A p) (hv : (sigma 1 A).factorization p=4) :
 R^((D*sigma 1 A/p^4).factorization R)*supCof A p R≤D*sigma 1 A/p^4 := by
 let e := D*sigma 1 A/p^4
 let H := supCof A p R
 have hRp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR).1
 have heprod := higher_supplier_product A p D R hA.ne' hp.ne_zero hR hv
 have hHdiv : H∣e := by
  dsimp [e]
  rw [heprod]
  exact ⟨D*sigma 1 (residualPart A p)*(squareSuppliers A p R).prod (supCof A p),by dsimp [H]; ring⟩
 have hepos : 0<e := by
  dsimp [e]
  rw [heprod]
  apply Nat.mul_pos
  · exact Nat.mul_pos (Nat.mul_pos hD (sigma_pos 1 _ (residual_positive A p).ne')) (supCof_positive A p R hRp)
  · apply Finset.prod_pos
    intro q hq
    exact supCof_positive A p q (Nat.prime_of_mem_primeFactors
     (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1)
 have hcop : R.Coprime H := supplier_cofactor_coprime R (A.factorization R) H
  (p^(supVal A p R)) hRp (supCof_identity A p R)
 have hpower : R^(e.factorization R)∣e :=
  (hRp.pow_dvd_iff_le_factorization hepos.ne').mpr le_rfl
 exact Nat.le_of_dvd hepos ((hcop.pow_left _).mul_dvd_of_dvd_of_dvd hpower hHdiv)
#print axioms supplier_valuation_weight

theorem refined_to_fifths (p R H d Y K L : ℕ) (hp : 1≤p) (hK : 1≤K) (hL : 1≤L)
 (hlocal : p≤L*(R*H)^5*d^6)
 (hglobal : (R*H)^15*d^18*p^9≤K*Y^15) :
 p^4≤(L^3*K)^5*Y^5 := by
 have hl := Nat.pow_le_pow_left hlocal 3
 have hcombined : p^12≤(L^3*K)*Y^15 := by
  calc
   p^12=p^3*p^9 := by ring
   _≤(L*(R*H)^5*d^6)^3*p^9 := Nat.mul_le_mul_right _ hl
   _=L^3*((R*H)^15*d^18*p^9) := by ring
   _≤L^3*(K*Y^15) := Nat.mul_le_mul_left _ hglobal
   _=(L^3*K)*Y^15 := by ring
 exact exponent_transfer_fifths p Y (L^3*K) 12 15 hp
  (Nat.mul_pos (pow_pos hL _) hK) (by omega) (by omega) hcombined
#print axioms refined_to_fifths

theorem supplier_size_for_fifths (p R H d v K : ℕ) (hH : 1≤H) (hv : 5≤v)
 (hsize : p*H≤2*R^v) (hgap : R^(v-5)≤K*H^6*d^6) :
 p≤(2*K)*(R*H)^5*d^6 := by
 have hg := Nat.mul_le_mul_left (R^5) hgap
 have he : R^5*R^(v-5)=R^v := by rw [←pow_add,Nat.add_sub_of_le hv]
 rw [he] at hg
 have hh : p*H≤((2*K)*(R*H)^5*d^6)*H := by
  calc
   p*H≤2*R^v := hsize
   _≤2*(R^5*(K*H^6*d^6)) := Nat.mul_le_mul_left _ hg
   _=((2*K)*(R*H)^5*d^6)*H := by ring
 by_contra hn
 have hl := Nat.mul_lt_mul_of_pos_right (show (2*K)*(R*H)^5*d^6<p by omega) hH
 omega
#print axioms supplier_size_for_fifths

theorem quartic_higher_local (p R H d : ℕ) (hR : 1≤R) (hH : 1≤H) (hd : 1≤d)
 (hsize : p≤2*R^4) : p≤2*(R*H)^5*d^6 := by
 have hr := natural_power_mono R 4 5 hR (by omega)
 have hH5 : 1≤H^5 := one_le_pow₀ hH
 have hd6 : 1≤d^6 := one_le_pow₀ hd
 calc
  p≤2*R^4 := hsize
  _≤2*R^5 := Nat.mul_le_mul_left _ hr
  _≤2*R^5*H^5 := by simpa using Nat.mul_le_mul_left (2*R^5) hH5
  _≤2*R^5*H^5*d^6 := by simpa using Nat.mul_le_mul_left (2*R^5*H^5) hd6
  _=2*(R*H)^5*d^6 := by ring
#print axioms quartic_higher_local

theorem sixth_higher_gap (R H d : ℕ) (hH : 1≤H) (hd : 1≤d)
 (hc : R≤10*H^4*d) : R^(6-5)≤10*H^6*d^6 := by
 have hHp := natural_power_mono H 4 6 hH (by omega)
 have hdp : d≤d^6 := by simpa using natural_power_mono d 1 6 hd (by omega)
 simpa using hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hHp) hdp)
#print axioms sixth_higher_gap

theorem eighth_higher_gap (R H d : ℕ) (hd : 1≤d)
 (hc : R≤40*H^2*d) : R^(8-5)≤40^3*H^6*d^6 := by
 have hh := Nat.pow_le_pow_left hc 3
 have hdp := natural_power_mono d 3 6 hd (by omega)
 calc
  R^(8-5)≤(40*H^2*d)^3 := hh
  _=40^3*H^6*d^3 := by ring
  _≤40^3*H^6*d^6 := Nat.mul_le_mul_left _ hdp
#print axioms eighth_higher_gap
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_quartic_higher_bound (m P U D p A d R : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hR2 : R^2≤p)
 (hvR : A.factorization R=4)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 p^4≤(2^3*(12^15*29400^9))^5*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let H := supCof A p R
 let Y := U*(D*sigma 1 A/p^4)*d^2
 have hest := (original_canonical_estimates m P U D p A 1 d P R hp hP hA hU hD
  (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
  hodd hxp hR hkR hR2 hsq hnd).2 rfl
 simp only [mul_one] at hest
 have hRp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR).1
 have hH : 1≤H := supCof_positive A p R hRp
 have hloc := supCof_identity A p R
 rw [hvR,hkR,pow_one] at hloc
 have hpσ : p≤sigma 1 (R^4) := by
  rw [hloc]
  simpa using Nat.mul_le_mul_right p hH
 have hu := prime_power_sigma_upper R 4 hRp (odd_component_three A R hodd (Finset.mem_filter.mp hR).1)
 have hsize : p≤2*R^4 := by nlinarith only [hpσ,hu]
 have hbound := quartic_higher_local p R H d hRp.one_le hH hd hsize
 exact refined_to_fifths p R H d Y (12^15*29400^9) 2 hp.one_le (by norm_num)
  (by omega) hbound hest
#print axioms original_quartic_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem linear_to_fifths (p Y L : ℕ) (hY : 1≤Y) (h : p≤L*Y) :
 p^4≤L^4*Y^5 := by
 calc
  p^4≤(L*Y)^4 := Nat.pow_le_pow_left h 4
  _=L^4*Y^4 := by ring
  _≤L^4*Y^5 := Nat.mul_le_mul_left _ (natural_power_mono Y 4 5 hY (by omega))

theorem cofactor_le_weight (e U d : ℕ) (hU : 1≤U) (hd : 1≤d) :
 e≤U*e*d^2 := by
 have he := Nat.mul_le_mul_right e hU
 have hh := Nat.mul_le_mul_left (U*e) (one_le_pow₀ hd : 1≤d^2)
 simp only [one_mul,mul_one] at he hh
 exact he.trans hh

theorem original_sixth_higher_bound (m P U D p A d R : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hR2 : R^2≤p)
 (hvR : A.factorization R=6)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 p^4≤((20^3*(12^15*29400^9))^5+16)*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let H := supCof A p R
 let e := D*sigma 1 A/p^4
 let Y := U*e*d^2
 let K := (20^3*(12^15*29400^9))^5
 have hRm := (Finset.mem_filter.mp hR).1
 have hRp := Nat.prime_of_mem_primeFactors hRm
 have hH : 1≤H := supCof_positive A p R hRp
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have heweight : R^(e.factorization R)*H≤e := supplier_valuation_weight A p D R hA hp hD hR hval
 have heY : e≤Y := cofactor_le_weight e U d hU hd
 have hepos : 1≤e := (show 1≤R^(e.factorization R)*H from Nat.mul_pos (pow_pos hRp.pos _) hH).trans heweight
 have hYpos : 1≤Y := hepos.trans heY
 have hloc := supCof_identity A p R
 rw [hvR,hkR,pow_one] at hloc
 have hu := prime_power_sigma_upper R 6 hRp (odd_component_three A R hodd hRm)
 have hsize : p*H≤2*R^6 := by
  change sigma 1 (R^6)=H*p at hloc
  nlinarith only [hu,hloc]
 by_cases hnu : e.factorization R<6
 · have hcarry := original_first_carry m P U D p A 1 d P R hp hP hA hD (by omega) hd
    hc hm (by simp) hs hb (by simpa using ht) hRm hkR (by simpa [hvR] using hnu)
   have hcarry' : R≤10*H^4*d := by
    change R≤5*H^4*(1+d) at hcarry
    have hm' := Nat.mul_le_mul_left (5*H^4) (show 1+d≤2*d by omega)
    nlinarith only [hcarry,hm']
   have hgap := sixth_higher_gap R H d hH hd hcarry'
   have hlocal := supplier_size_for_fifths p R H d 6 10 hH (by omega) hsize hgap
   have hest := (original_canonical_estimates m P U D p A 1 d P R hp hP hA hU hD
    (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
    hodd hxp hR hkR hR2 hsq hnd).2 rfl
   simp only [mul_one] at hest
   have hout : p^4≤K*Y^5 := refined_to_fifths p R H d Y (12^15*29400^9) 20 hp.one_le
    (by norm_num) (by omega) hlocal hest
   exact hout.trans (Nat.mul_le_mul_right _ (Nat.le_add_right K 16))
 · have hpow := natural_power_mono R 6 (e.factorization R) hRp.one_le (by omega)
   have hRH : R^(e.factorization R)≤R^(e.factorization R)*H := by
    simpa using Nat.mul_le_mul_left (R^(e.factorization R)) hH
   have hRe : R^6≤Y := hpow.trans (hRH.trans (heweight.trans heY))
   have hpH : p≤p*H := by simpa using Nat.mul_le_mul_left p hH
   have hpY : p≤2*Y := (hpH.trans hsize).trans (Nat.mul_le_mul_left 2 hRe)
   have hout := linear_to_fifths p Y 2 hYpos hpY
   exact hout.trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
#print axioms original_sixth_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem eighth_middle_bound (p R H d Y : ℕ) (hH : 1≤H) (hd : 1≤d)
 (hsize : p*H≤2*R^8) (hc : R≤10*H^4*d) (hY : R^6*H*d^2≤Y) :
 p^4≤1600*Y^5 := by
 have hr := Nat.pow_le_pow_left hc 2
 have hh := natural_power_mono H 8 9 hH (by omega)
 have hdd := natural_power_mono d 2 10 hd (by omega)
 have hgap : R^2≤100*H^9*d^10 := by
  calc
   R^2≤(10*H^4*d)^2 := hr
   _=100*H^8*d^2 := by ring
   _≤100*H^9*d^10 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hdd
 have hy := Nat.pow_le_pow_left hY 5
 have hp4 := Nat.pow_le_pow_left hsize 4
 have hbig : H^4*p^4≤H^4*(1600*Y^5) := by
  calc
   H^4*p^4=(p*H)^4 := by ring
   _≤(2*R^8)^4 := hp4
   _=16*(R^30*R^2) := by ring
   _≤16*(R^30*(100*H^9*d^10)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgap)
   _=1600*H^4*(R^6*H*d^2)^5 := by ring
   _≤1600*H^4*Y^5 := Nat.mul_le_mul_left _ hy
   _=H^4*(1600*Y^5) := by ring
 exact cancel_positive_power H 4 _ _ hH hbig
#print axioms eighth_middle_bound

theorem original_eighth_higher_bound (m P U D p A d R : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hR2 : R^2≤p)
 (hvR : A.factorization R=8)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 p^4≤(((2*40^3)^3*(12^15*29400^9))^5+1616)*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let H := supCof A p R
 let e := D*sigma 1 A/p^4
 let Y := U*e*d^2
 let K := ((2*40^3)^3*(12^15*29400^9))^5
 have hRm := (Finset.mem_filter.mp hR).1
 have hRp := Nat.prime_of_mem_primeFactors hRm
 have hH : 1≤H := supCof_positive A p R hRp
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have heweight : R^(e.factorization R)*H≤e := supplier_valuation_weight A p D R hA hp hD hR hval
 have heY : e≤Y := cofactor_le_weight e U d hU hd
 have hepos : 1≤e := (show 1≤R^(e.factorization R)*H from Nat.mul_pos (pow_pos hRp.pos _) hH).trans heweight
 have hYpos : 1≤Y := hepos.trans heY
 have hloc := supCof_identity A p R
 rw [hvR,hkR,pow_one] at hloc
 have hu := prime_power_sigma_upper R 8 hRp (odd_component_three A R hodd hRm)
 have hsize : p*H≤2*R^8 := by
  change sigma 1 (R^8)=H*p at hloc
  nlinarith only [hu,hloc]
 by_cases hnu : e.factorization R≤5
 · have hcarry := original_third_carry m P U D p A 1 d P R hp hP hA hD (by omega) hd
    hc hm (by simp) hs hb (by simpa using ht) hRm hkR (by simpa [hvR] using (show e.factorization R+3≤8 by omega))
   have hcarry' : R≤40*H^2*d := by
    change R≤20*(1+d)*H^2 at hcarry
    have hm' := Nat.mul_le_mul_right (20*H^2) (show 1+d≤2*d by omega)
    nlinarith only [hcarry,hm']
   have hgap := eighth_higher_gap R H d hd hcarry'
   have hlocal := supplier_size_for_fifths p R H d 8 (40^3) hH (by omega) hsize hgap
   have hest := (original_canonical_estimates m P U D p A 1 d P R hp hP hA hU hD
    (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
    hodd hxp hR hkR hR2 hsq hnd).2 rfl
   simp only [mul_one] at hest
   have hout : p^4≤K*Y^5 := refined_to_fifths p R H d Y (12^15*29400^9) (2*40^3) hp.one_le
    (by norm_num) (by norm_num) hlocal hest
   exact hout.trans (Nat.mul_le_mul_right _ (Nat.le_add_right K 1616))
 · by_cases hnu8 : 8≤e.factorization R
   · have hpow := natural_power_mono R 8 (e.factorization R) hRp.one_le hnu8
     have hRH : R^(e.factorization R)≤R^(e.factorization R)*H := by
      simpa using Nat.mul_le_mul_left (R^(e.factorization R)) hH
     have hRe : R^8≤Y := hpow.trans (hRH.trans (heweight.trans heY))
     have hpH : p≤p*H := by simpa using Nat.mul_le_mul_left p hH
     have hpY : p≤2*Y := (hpH.trans hsize).trans (Nat.mul_le_mul_left 2 hRe)
     have hout := linear_to_fifths p Y 2 hYpos hpY
     exact hout.trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
   · have hcarry := original_first_carry m P U D p A 1 d P R hp hP hA hD (by omega) hd
      hc hm (by simp) hs hb (by simpa using ht) hRm hkR (by simpa [hvR] using (show e.factorization R<8 by omega))
     have hcarry' : R≤10*H^4*d := by
      change R≤5*H^4*(1+d) at hcarry
      have hm' := Nat.mul_le_mul_left (5*H^4) (show 1+d≤2*d by omega)
      nlinarith only [hcarry,hm']
     have hpow := natural_power_mono R 6 (e.factorization R) hRp.one_le (by omega)
     have hlow : R^6*H≤e := (Nat.mul_le_mul_right H hpow).trans heweight
     have heYd : e*d^2≤Y := by
      have hh := Nat.mul_le_mul_right (e*d^2) hU
      dsimp [Y]
      nlinarith only [hh]
     have hYlow := (Nat.mul_le_mul_right (d^2) hlow).trans heYd
     have hout := eighth_middle_bound p R H d Y hH hd hsize hcarry' hYlow
     exact hout.trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
#print axioms original_eighth_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem tenth_small_cofactor_gap (R H d : ℕ) (hR : 1≤R)
 (hc : R≤40*H^2*d) (hH : H^6≤R) :
 R^5≤40^6*H^6*d^6 := by
 have hh := Nat.pow_le_pow_left hc 6
 have hHpow : H^12≤R*H^6 := by
  have hm := Nat.mul_le_mul_right (H^6) hH
  simpa only [←pow_add] using hm
 have hcan : R^1*R^5≤R^1*(40^6*H^6*d^6) := by
  calc
   R^1*R^5=R^6 := by ring
   _≤(40*H^2*d)^6 := hh
   _=40^6*H^12*d^6 := by ring
   _≤40^6*(R*H^6)*d^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHpow)
   _=R^1*(40^6*H^6*d^6) := by ring
 exact cancel_positive_power R 1 _ _ hR hcan
#print axioms tenth_small_cofactor_gap

theorem tenth_large_cofactor_size (p R H : ℕ) (hR : 1≤R)
 (hsize : p*H≤2*R^10) (hH : R≤H^6) :
 p^6≤64*R^59 := by
 have hh := Nat.pow_le_pow_left hsize 6
 apply cancel_positive_power R 1 _ _ hR
 calc
  R^1*p^6=p^6*R := by ring
  _≤p^6*H^6 := Nat.mul_le_mul_left _ hH
  _=(p*H)^6 := by ring
  _≤(2*R^10)^6 := hh
  _=R^1*(64*R^59) := by ring
#print axioms tenth_large_cofactor_size

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tenth_large_cofactor_abc (p R H Q K Y : ℕ)
 (hp : 1≤p) (hR : 1≤R) (hK : 1≤K)
 (hsize : p*H≤2*R^10) (hH : R≤H^6)
 (hexcess : R^8≤Q^2) (habc : Q^2002≤K*p^10*Y^1001) :
 p^4≤(64^8008*K^59)^5*Y^5 := by
 have hps := tenth_large_cofactor_size p R H hR hsize hH
 have he := Nat.pow_le_pow_left hexcess 1001
 have ha : R^8008≤K*p^10*Y^1001 := by
  have hh : R^8008≤Q^2002 := by simpa only [←pow_mul] using he
  exact hh.trans habc
 have hf := Nat.pow_le_pow_left hps 8008
 have hh := Nat.pow_le_pow_left ha 59
 have hbig : p^48048≤64^8008*K^59*p^590*Y^59059 := by
  calc
   p^48048=(p^6)^8008 := by simp only [←pow_mul]
   _≤(64*R^59)^8008 := hf
   _=64^8008*(R^8008)^59 := by ring
   _≤64^8008*(K*p^10*Y^1001)^59 := Nat.mul_le_mul_left _ hh
   _=64^8008*K^59*p^590*Y^59059 := by ring
 have hcan : p^47458≤(64^8008*K^59)*Y^59059 := by
  apply cancel_positive_power p 590 _ _ hp
  calc
   p^590*p^47458=p^48048 := by ring
   _≤64^8008*K^59*p^590*Y^59059 := hbig
   _=p^590*((64^8008*K^59)*Y^59059) := by ring
 exact exponent_transfer_fifths p Y (64^8008*K^59) 47458 59059 hp
  (Nat.mul_pos (pow_pos (by omega) _) (pow_pos hK _)) (by omega) (by omega) hcan
#print axioms tenth_large_cofactor_abc

theorem tenth_high_valuation (p R Y : ℕ) (hsize : p≤2*R^10) (hY : R^8≤Y) :
 p^4≤16*Y^5 := by
 have hp4 := Nat.pow_le_pow_left hsize 4
 have hY5 := Nat.pow_le_pow_left hY 5
 calc
  p^4≤(2*R^10)^4 := hp4
  _=16*(R^8)^5 := by ring
  _≤16*Y^5 := Nat.mul_le_mul_left _ hY5
#print axioms tenth_high_valuation

theorem original_quartic_abc_data (C m P U D p A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A)
 (hAs : IsSquare A) (hd : 0<d) (hc : p.Coprime A)
 (hm : m=p^4*A) (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) :
 ∃Q : ℕ, 0<Q ∧ MultiplierTransferRadical.radical A^2*Q^2=A ∧ 1≤C^2*3^1001 ∧
 Q^2002≤(C^2*3^1001)*p^10*(U*(D*sigma 1 A/p^4)*d^2)^1001 := by
 obtain ⟨Q,hQ,hAQ,hh⟩ := original_prime_abc_eliminated C m P U D p 4 A d
  habc hp hp3 hP hU hA hAs hd hc hm hs hb
 simp only [ht,Nat.sub_zero,pow_zero,one_pow,mul_one,←pow_mul] at hh
 change p^3996*Q^2002≤(C^2*3^1001)*p^4006*(U*(D*sigma 1 A/p^4)*d^2)^1001 at hh
 have hK : 1≤C^2*3^1001 := by
  have hpos := Nat.mul_pos (pow_pos hp.pos 3996) (pow_pos hQ 2002)
  by_contra hn
  have hz : C^2*3^1001=0 := by omega
  rw [hz,zero_mul,zero_mul] at hh
  omega
 exact ⟨Q,hQ,hAQ,hK,quartic_abc_reduced p Q (C^2*3^1001) _ hp.pos hh⟩
#print axioms original_quartic_abc_data
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
set_option maxRecDepth 20000 in
theorem original_tenth_higher_bound (C m P U D p A d R : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hR2 : R^2≤p)
 (hvR : A.factorization R=10)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 p^4≤((((2*40^6)^3*(12^15*29400^9))^5+16)+(64^8008*(C^2*3^1001)^59)^5)*
 (U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let H := supCof A p R
 let e := D*sigma 1 A/p^4
 let Y := U*e*d^2
 let Ksmall := ((2*40^6)^3*(12^15*29400^9))^5
 let Klarge := (64^8008*(C^2*3^1001)^59)^5
 have hRm := (Finset.mem_filter.mp hR).1
 have hRp := Nat.prime_of_mem_primeFactors hRm
 have hH : 1≤H := supCof_positive A p R hRp
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have heweight : R^(e.factorization R)*H≤e := supplier_valuation_weight A p D R hA hp hD hR hval
 have heY : e≤Y := cofactor_le_weight e U d hU hd
 have hloc := supCof_identity A p R
 rw [hvR,hkR,pow_one] at hloc
 have hu := prime_power_sigma_upper R 10 hRp (odd_component_three A R hodd hRm)
 have hsize : p*H≤2*R^10 := by
  change sigma 1 (R^10)=H*p at hloc
  nlinarith only [hu,hloc]
 by_cases hnu : 8≤e.factorization R
 · have hpow := natural_power_mono R 8 (e.factorization R) hRp.one_le hnu
   have hRH : R^(e.factorization R)≤R^(e.factorization R)*H := by
    simpa using Nat.mul_le_mul_left (R^(e.factorization R)) hH
   have hRe : R^8≤Y := hpow.trans (hRH.trans (heweight.trans heY))
   have hpH : p≤p*H := by simpa using Nat.mul_le_mul_left p hH
   have hout := tenth_high_valuation p R Y (hpH.trans hsize) hRe
   exact hout.trans (Nat.mul_le_mul_right _ (show 16≤Ksmall+16+Klarge by omega))
 · have hcarry := original_third_carry m P U D p A 1 d P R hp hP hA hD (by omega) hd
    hc hm (by simp) hs hb (by simpa using ht) hRm hkR (by simpa [hvR] using (show e.factorization R+3≤10 by omega))
   have hcarry' : R≤40*H^2*d := by
    change R≤20*(1+d)*H^2 at hcarry
    have hm' := Nat.mul_le_mul_right (20*H^2) (show 1+d≤2*d by omega)
    nlinarith only [hcarry,hm']
   by_cases hHsmall : H^6≤R
   · have hgap := tenth_small_cofactor_gap R H d hRp.one_le hcarry' hHsmall
     have hlocal := supplier_size_for_fifths p R H d 10 (40^6) hH (by omega) hsize hgap
     have hest := (original_canonical_estimates m P U D p A 1 d P R hp hP hA hU hD
      (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
      hodd hxp hR hkR hR2 hsq hnd).2 rfl
     simp only [mul_one] at hest
     have hout : p^4≤Ksmall*Y^5 := refined_to_fifths p R H d Y (12^15*29400^9) (2*40^6) hp.one_le
      (by norm_num) (by norm_num) hlocal hest
     exact hout.trans (Nat.mul_le_mul_right _ (show Ksmall≤Ksmall+16+Klarge by omega))
   · obtain ⟨Q,hQ,hAQ,hK,hqb⟩ := original_quartic_abc_data C m P U D p A d
      habc hp hp3 hP hU hA hAs hd hc hm hs hb ht
     have hexc := MultiplierTransferRadical.excess_component_le A Q R hA.ne' hQ hAQ hRm
     rw [hvR] at hexc
     have hout : p^4≤Klarge*Y^5 := tenth_large_cofactor_abc p R H Q (C^2*3^1001) Y
      hp.one_le hRp.one_le hK hsize (by omega) hexc hqb
     exact hout.trans (Nat.mul_le_mul_right _ (show Klarge≤Ksmall+16+Klarge by omega))
#print axioms original_tenth_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
def uniqueHigherConstant (C : ℕ) : ℕ :=
 (2^3*(12^15*29400^9))^5 +
 ((20^3*(12^15*29400^9))^5+16) +
 (((2*40^3)^3*(12^15*29400^9))^5+1616) +
 ((((2*40^6)^3*(12^15*29400^9))^5+16)+(64^8008*(C^2*3^1001)^59)^5) +
 (32^1001*(C^2*3^1001)^6)^5 + 1

theorem even_square_factorization (A R : ℕ) (hA : 0<A) (hs : IsSquare A) :
 Even (A.factorization R) := by
 obtain ⟨a,rfl⟩ := hs
 have ha : a≠0 := by intro hz; subst a; simp at hA
 rw [Nat.factorization_mul ha ha]
 simp only [Finsupp.add_apply]
 exact ⟨a.factorization R,rfl⟩
#print axioms even_square_factorization

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem original_unique_higher_bound (C m P U D p A d R : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hR : R∈supplierSet A p) (hkR : supVal A p R=1) (hvR : 4≤A.factorization R)
 (hsq : ∀q∈squareSuppliers A p R, A.factorization q=2)
 (hnd : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4) :
 p^4≤uniqueHigherConstant C*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let Y := U*(D*sigma 1 A/p^4)*d^2
 by_cases hlarge : p<R^2
 · have hh := (original_large_supplier m P U D p A 1 d P R hp hP hA hU hD
    (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
    hR hkR hvR hlarge).2
   simp only [mul_one] at hh
   have hk : 1≤uniqueHigherConstant C := by unfold uniqueHigherConstant; omega
   exact hh.trans (by simpa using Nat.mul_le_mul_right (Y^5) hk)
 · have hR2 : R^2≤p := by omega
   by_cases hv12 : 12≤A.factorization R
   · have hh := original_high_supplier_bound C m P U D p A d R habc hp hp3 hP hU hA hAs hd
      hc hm hs hb ht hodd hR hkR hv12
     exact hh.trans (Nat.mul_le_mul_right _ (show (32^1001*(C^2*3^1001)^6)^5≤uniqueHigherConstant C by
      unfold uniqueHigherConstant; omega))
   · have heven := even_square_factorization A R hA hAs
     obtain ⟨v,hv⟩ := heven
     have hcases : A.factorization R=4 ∨ A.factorization R=6 ∨ A.factorization R=8 ∨ A.factorization R=10 := by omega
     rcases hcases with h4 | h6 | h8 | h10
     · have hh := original_quartic_higher_bound m P U D p A d R hp hP hA hU hD hd hc hm hs hb
        ht hbranch hodd hxp hR hkR hR2 h4 hsq hnd
       exact hh.trans (Nat.mul_le_mul_right _ (show (2^3*(12^15*29400^9))^5≤uniqueHigherConstant C by
        unfold uniqueHigherConstant; omega))
     · have hh := original_sixth_higher_bound m P U D p A d R hp hP hA hU hD hd hc hm hs hb
        ht hbranch hodd hxp hR hkR hR2 h6 hsq hnd
       exact hh.trans (Nat.mul_le_mul_right _ (show (20^3*(12^15*29400^9))^5+16≤uniqueHigherConstant C by
        unfold uniqueHigherConstant; omega))
     · have hh := original_eighth_higher_bound m P U D p A d R hp hP hA hU hD hd hc hm hs hb
        ht hbranch hodd hxp hR hkR hR2 h8 hsq hnd
       exact hh.trans (Nat.mul_le_mul_right _ (show ((2*40^3)^3*(12^15*29400^9))^5+1616≤uniqueHigherConstant C by
        unfold uniqueHigherConstant; omega))
     · have hh := original_tenth_higher_bound C m P U D p A d R habc hp hp3 hP hA hAs hU hD hd
        hc hm hs hb ht hbranch hodd hxp hR hkR hR2 h10 hsq hnd
       exact hh.trans (Nat.mul_le_mul_right _ (show (((2*40^6)^3*(12^15*29400^9))^5+16)+(64^8008*(C^2*3^1001)^59)^5≤uniqueHigherConstant C by
        unfold uniqueHigherConstant; omega))
#print axioms original_unique_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem square_component_exponent_ge_two (A q : ℕ) (hA : 0<A) (hs : IsSquare A)
 (hq : q∈A.primeFactors) : 2≤A.factorization q := by
 have hqp := Nat.prime_of_mem_primeFactors hq
 have hpos := hqp.factorization_pos_of_dvd hA.ne' (Nat.mem_primeFactors.mp hq).2.1
 obtain ⟨k,hk⟩ := even_square_factorization A q hA hs
 omega

theorem radical_excess_product (A Q : ℕ) (hA : 0<A) (hs : IsSquare A)
 (hAQ : MultiplierTransferRadical.radical A^2*Q^2=A) :
 Q^2=A.primeFactors.prod (fun q => q^(A.factorization q-2)) := by
 have he : MultiplierTransferRadical.radical A^2*
   A.primeFactors.prod (fun q => q^(A.factorization q-2))=A := by
  calc
   MultiplierTransferRadical.radical A^2*A.primeFactors.prod (fun q => q^(A.factorization q-2))=
    (A.primeFactors.prod (fun q => q^2))*A.primeFactors.prod (fun q => q^(A.factorization q-2)) := by
     rw [Finset.prod_pow]
     rfl
   _=A.primeFactors.prod (fun q => q^2*q^(A.factorization q-2)) := by rw [Finset.prod_mul_distrib]
   _=A.primeFactors.prod (fun q => q^(A.factorization q)) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [←pow_add,Nat.add_sub_of_le (square_component_exponent_ge_two A q hA hs hq)]
   _=A := (Nat.prod_primeFactors_pow_factorization hA.ne').symm
 exact Nat.eq_of_mul_eq_mul_left (pow_pos (MultiplierTransferRadical.rad_pos A) 2) (hAQ.trans he.symm)
#print axioms radical_excess_product

theorem excess_subproduct_le (A Q : ℕ) (s : Finset ℕ) (hA : 0<A) (hs : IsSquare A)
 (hAQ : MultiplierTransferRadical.radical A^2*Q^2=A) (hsub : s⊆A.primeFactors) :
 s.prod (fun q => q^(A.factorization q-2))≤Q^2 := by
 rw [radical_excess_product A Q hA hs hAQ]
 apply Finset.prod_le_prod_of_subset_of_one_le hsub
 intro q hq _
 exact one_le_pow₀ (Nat.prime_of_mem_primeFactors hq).one_le
#print axioms excess_subproduct_le

def higherSuppliers (A p : ℕ) : Finset ℕ :=
 (supplierSet A p).filter (fun q => 4≤A.factorization q)

theorem higher_supplier_radical_bound (A p Q : ℕ) (hp : p.Prime)
 (hA : 0<A) (hs : IsSquare A) (hodd : A%2=1)
 (hAQ : MultiplierTransferRadical.radical A^2*Q^2=A)
 (hcard : (supplierSet A p).card≤4)
 (hsum : 2≤(higherSuppliers A p).sum (supVal A p)) :
 p^2≤16*Q^4 := by
 let s := higherSuppliers A p
 let f := fun q => q^(A.factorization q-2)
 have hsub : s⊆supplierSet A p := Finset.filter_subset _ _
 have hsubA : s⊆A.primeFactors := fun q hq => (Finset.mem_filter.mp (hsub hq)).1
 have hn : s.card≤4 := (Finset.card_le_card hsub).trans hcard
 have hloc : ∀q∈s, p^(supVal A p q)≤2*(f q)^2*1^(0*supVal A p q) := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (hsubA hq)
  have hv := (Finset.mem_filter.mp hq).2
  have hcof := supCof_identity A p q
  have hH := supCof_positive A p q hqp
  have hbound : p^(supVal A p q)≤sigma 1 (q^A.factorization q) := by
   rw [hcof]
   simpa using Nat.mul_le_mul_right (p^(supVal A p q)) hH
  have hu := prime_power_sigma_upper q (A.factorization q) hqp (odd_component_three A q hodd (hsubA hq))
  have he : q^A.factorization q≤(f q)^2 := by
   dsimp [f]
   simpa only [←pow_mul] using natural_power_mono q (A.factorization q) ((A.factorization q-2)*2) hqp.one_le (by omega)
  simp only [one_pow,mul_one]
  nlinarith only [hbound,hu,he]
 have hprod := supplier_power_product s (supVal A p) f p 1 2 1 2 0 (by simpa using hloc)
 simp only [one_mul,zero_mul,one_pow,mul_one] at hprod
 have hpow : p^2≤p^(s.sum (supVal A p)) := natural_power_mono p 2 _ hp.one_le hsum
 have hconst : 2^s.card≤16 := natural_power_mono 2 s.card 4 (by omega) hn
 have hQ := excess_subproduct_le A Q s hA hs hAQ hsubA
 calc
  p^2≤p^(s.sum (supVal A p)) := hpow
  _≤2^s.card*(s.prod f)^2 := hprod
  _≤16*(Q^2)^2 := Nat.mul_le_mul hconst (Nat.pow_le_pow_left hQ 2)
  _=16*Q^4 := by ring
#print axioms higher_supplier_radical_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem multiple_higher_abc_bound (p Q K Y : ℕ) (hp : 1≤p) (hK : 1≤K)
 (hprod : p^2≤16*Q^4) (habc : Q^2002≤K*p^10*Y^1001) :
 p^4≤(16^1001*K^2)^5*Y^5 := by
 have hf := Nat.pow_le_pow_left hprod 1001
 have ha := Nat.pow_le_pow_left habc 2
 have hbig : p^2002≤16^1001*K^2*p^20*Y^2002 := by
  calc
   p^2002=(p^2)^1001 := by simp only [←pow_mul]
   _≤(16*Q^4)^1001 := hf
   _=16^1001*(Q^2002)^2 := by ring
   _≤16^1001*(K*p^10*Y^1001)^2 := Nat.mul_le_mul_left _ ha
   _=16^1001*K^2*p^20*Y^2002 := by ring
 have hcan : p^1982≤(16^1001*K^2)*Y^2002 := by
  apply cancel_positive_power p 20 _ _ hp
  calc
   p^20*p^1982=p^2002 := by ring
   _≤16^1001*K^2*p^20*Y^2002 := hbig
   _=p^20*((16^1001*K^2)*Y^2002) := by ring
 exact exponent_transfer_fifths p Y (16^1001*K^2) 1982 2002 hp
  (Nat.mul_pos (pow_pos (by omega) _) (pow_pos hK _)) (by omega) (by omega) hcan
#print axioms multiple_higher_abc_bound

theorem original_multiple_higher_bound (C m P U D p A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1)
 (hsum : 2≤(higherSuppliers A p).sum (supVal A p)) :
 p^4≤(16^1001*(C^2*3^1001)^2)^5*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 obtain ⟨Q,hQ,hAQ,hK,hqb⟩ := original_quartic_abc_data C m P U D p A d
  habc hp hp3 hP hU hA hAs hd hc hm hs hb ht
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have hcard := supplier_count A p 4 hA.ne' hval
 have hprod := higher_supplier_radical_bound A p Q hp hA hAs hodd hAQ hcard hsum
 exact multiple_higher_abc_bound p Q (C^2*3^1001) _ hp.one_le hK hprod hqb
#print axioms original_multiple_higher_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem supplier_classification (A p : ℕ) (hA : 0<A) (hs : IsSquare A) :
 (∀q∈supplierSet A p, A.factorization q=2) ∨
 2≤(higherSuppliers A p).sum (supVal A p) ∨
 ∃R∈supplierSet A p, supVal A p R=1 ∧ 4≤A.factorization R ∧
   ∀q∈squareSuppliers A p R, A.factorization q=2 := by
 by_cases hall : ∀q∈supplierSet A p, A.factorization q=2
 · exact Or.inl hall
 right
 by_cases hsum : 2≤(higherSuppliers A p).sum (supVal A p)
 · exact Or.inl hsum
 right
 push_neg at hall
 obtain ⟨R,hR,hvR⟩ := hall
 have hvR2 := square_component_exponent_ge_two A R hA hs (Finset.mem_filter.mp hR).1
 obtain ⟨j,hj⟩ := even_square_factorization A R hA hs
 have hvR4 : 4≤A.factorization R := by omega
 have hRh : R∈higherSuppliers A p := Finset.mem_filter.mpr ⟨hR,hvR4⟩
 have hkpos := supVal_positive A p R hR
 have hkle : supVal A p R≤(higherSuppliers A p).sum (supVal A p) :=
  Finset.single_le_sum (fun i hi => Nat.zero_le _) hRh
 have hk : supVal A p R=1 := by omega
 have htotal : (higherSuppliers A p).sum (supVal A p)=1 := by omega
 have herase : ((higherSuppliers A p).erase R).sum (supVal A p)+supVal A p R=(higherSuppliers A p).sum (supVal A p) := Finset.sum_erase_add (higherSuppliers A p) (supVal A p) hRh
 rw [hk,htotal] at herase
 have hezero : ((higherSuppliers A p).erase R).sum (supVal A p)=0 := by omega
 refine ⟨R,hR,hk,hvR4,?_⟩
 intro q hq
 have hqR := (Finset.mem_erase.mp hq).1
 have hqS := (Finset.mem_erase.mp hq).2
 have hvq2 := square_component_exponent_ge_two A q hA hs (Finset.mem_filter.mp hqS).1
 obtain ⟨k,hkq⟩ := even_square_factorization A q hA hs
 by_contra hvq
 have hvq4 : 4≤A.factorization q := by omega
 have hqh : q∈higherSuppliers A p := Finset.mem_filter.mpr ⟨hqS,hvq4⟩
 have hqer : q∈(higherSuppliers A p).erase R := Finset.mem_erase.mpr ⟨hqR,hqh⟩
 have hqle : supVal A p q≤((higherSuppliers A p).erase R).sum (supVal A p) :=
  Finset.single_le_sum (fun i hi => Nat.zero_le _) hqer
 rw [hezero] at hqle
 have hqpos := supVal_positive A p q hqS
 omega
#print axioms supplier_classification

def noSquareDivisorConstant (C : ℕ) : ℕ :=
 (54^4*600^4*2^8)^4 + (16^1001*(C^2*3^1001)^2)^5 + uniqueHigherConstant C

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem original_no_square_divisor_bound (C m P U D p A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P)
 (hnd : ∀q∈supplierSet A p, A.factorization q=2 → ¬q∣D*sigma 1 A/p^4) :
 p^4≤noSquareDivisorConstant C*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 rcases supplier_classification A p hA hAs with hall | hsum | ⟨R,hR,hkR,hvR,hsq⟩
 · have hnone : ∀q∈supplierSet A p, ¬q∣D*sigma 1 A/p^4 := fun q hq => hnd q hq (hall q hq)
   have hh := (original_all_square_bound m P U D p A 1 d P hp hP hA hU hD
    (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
    hodd hxp hall hnone).2
   simp only [mul_one] at hh
   exact hh.trans (Nat.mul_le_mul_right _ (show (54^4*600^4*2^8)^4≤noSquareDivisorConstant C by
    unfold noSquareDivisorConstant; omega))
 · have hh := original_multiple_higher_bound C m P U D p A d habc hp hp3 hP hA hAs hU hD hd
    hc hm hs hb ht hbranch hodd hsum
   exact hh.trans (Nat.mul_le_mul_right _ (show (16^1001*(C^2*3^1001)^2)^5≤noSquareDivisorConstant C by
    unfold noSquareDivisorConstant; omega))
 · have hnone : ∀q∈squareSuppliers A p R, ¬q∣D*sigma 1 A/p^4 := by
    intro q hq
    exact hnd q (Finset.mem_erase.mp hq).2 (hsq q hq)
   have hh := original_unique_higher_bound C m P U D p A d R habc hp hp3 hP hA hAs hU hD hd
    hc hm hs hb ht hbranch hodd hxp hR hkR hvR hsq hnone
   exact hh.trans (Nat.mul_le_mul_right _ (show uniqueHigherConstant C≤noSquareDivisorConstant C by
    unfold noSquareDivisorConstant; omega))
#print axioms original_no_square_divisor_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
set_option maxRecDepth 10000 in
theorem square_dividing_product_local (p s h d : ℕ) (hh : 1≤h) (hd : 1≤d)
 (hsize : p*h≤2*s^2) (hcarry : s≤10*h^4*d) :
 p^10≤(128*200^3)*(s*h*d^2)^14 := by
 have hc2 := Nat.pow_le_pow_left hcarry 2
 have hsmall : p≤200*h^7*d^2 := by
  have hcan : h^1*p≤h^1*(200*h^7*d^2) := by
   calc
    h^1*p=p*h := by ring
    _≤2*s^2 := hsize
    _≤2*(10*h^4*d)^2 := Nat.mul_le_mul_left 2 hc2
    _=h^1*(200*h^7*d^2) := by ring
  exact cancel_positive_power h 1 _ _ hh hcan
 have hs7 := Nat.pow_le_pow_left hsize 7
 have hp3 := Nat.pow_le_pow_left hsmall 3
 have hcan : h^7*p^10≤h^7*((128*200^3)*s^14*h^14*d^6) := by
  calc
   h^7*p^10=(p*h)^7*p^3 := by ring
   _≤(2*s^2)^7*(200*h^7*d^2)^3 := Nat.mul_le_mul hs7 hp3
   _=h^7*((128*200^3)*s^14*h^14*d^6) := by ring
 have hout := cancel_positive_power h 7 _ _ hh hcan
 have hdp := natural_power_mono d 6 28 hd (by omega)
 calc
  p^10≤(128*200^3)*s^14*h^14*d^6 := hout
  _≤(128*200^3)*s^14*h^14*d^28 := Nat.mul_le_mul_left _ hdp
  _=(128*200^3)*(s*h*d^2)^14 := by ring
#print axioms square_dividing_product_local

theorem square_dividing_product_weight (p s h d M C Y : ℕ) (hh : 1≤h) (hd : 1≤d)
 (hsize : p*h≤2*s^2) (hcarry : s≤10*h^4*d) (hM : s*h≤M)
 (hY : Y=C*M*d^2) :
 C^14*p^10≤(128*200^3)*Y^14 := by
 have hl := square_dividing_product_local p s h d hh hd hsize hcarry
 have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_right (d^2) hM) 14
 calc
  C^14*p^10≤C^14*((128*200^3)*(s*h*d^2)^14) := Nat.mul_le_mul_left _ hl
  _=(128*200^3)*C^14*(s*h*d^2)^14 := by ring
  _≤(128*200^3)*C^14*(M*d^2)^14 := Nat.mul_le_mul_left _ hm
  _=(128*200^3)*Y^14 := by rw [hY]; ring
#print axioms square_dividing_product_weight

theorem product_case_fifths (p C Y B K : ℕ) (hp : 1≤p) (hC : 1≤C) (hB : 1≤B) (hK : 1≤K)
 (hsize : p≤B*C^10) (hweight : C^14*p^10≤K*Y^14) :
 p^4≤(B^7*K^5)^5*Y^5 := by
 have hs := Nat.pow_le_pow_left hsize 7
 have hw := Nat.pow_le_pow_left hweight 5
 have hcan : C^70*p^57≤C^70*((B^7*K^5)*Y^70) := by
  calc
   C^70*p^57=p^7*(C^14*p^10)^5 := by ring
   _≤(B*C^10)^7*(K*Y^14)^5 := Nat.mul_le_mul hs hw
   _=C^70*((B^7*K^5)*Y^70) := by ring
 have hh := cancel_positive_power C 70 _ _ hC hcan
 exact exponent_transfer_fifths p Y (B^7*K^5) 57 70 hp
  (Nat.mul_pos (pow_pos hB _) (pow_pos hK _)) (by omega) (by omega) hh
#print axioms product_case_fifths

theorem residual_case_fifths (p C W Y K : ℕ) (hp : 1≤p) (hK : 1≤K)
 (hsize : p≤2*C^2) (hweight : p^2≤K*W^5) (hY : Y=C*W) :
 p^4≤(32*K^2)^5*Y^5 := by
 have hs := Nat.pow_le_pow_left hsize 5
 have hw := Nat.pow_le_pow_left hweight 2
 have hh : p^9≤(32*K^2)*Y^10 := by
  calc
   p^9=p^5*(p^2)^2 := by ring
   _≤(2*C^2)^5*(K*W^5)^2 := Nat.mul_le_mul hs hw
   _=(32*K^2)*Y^10 := by rw [hY]; ring
 exact exponent_transfer_fifths p Y (32*K^2) 9 10 hp
  (Nat.mul_pos (by omega) (pow_pos hK _)) (by omega) (by omega) hh
#print axioms residual_case_fifths
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction

theorem canonical_e_positive (m P U D p A d : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U)
 (hc : p.Coprime A) (hm : m=p^4*A) (hs : sigma 1 (p^4)=d*P)
 (hb : U*m*P=D*(P+1)*sigma 1 m) (ht : (P+1).factorization p=0) :
 0<D*sigma 1 A/p^4 := by
 have hbal := t_zero_quotient_balance m P U D p A 1 d P hp hP hc hm (by simp) hs hb (by simpa using ht)
 simp only [one_mul,mul_one] at hbal
 by_contra hn
 have he_nonneg : 0≤D*sigma 1 A/p^4 := Nat.zero_le _
 have he0 : D*sigma 1 A/p^4=0 := by omega
 rw [he0,zero_mul,zero_mul] at hbal
 have hh := Nat.mul_pos hU hA
 omega
#print axioms canonical_e_positive

theorem square_supplier_power_size (A p q : ℕ) (hodd : A%2=1)
 (hq : q∈supplierSet A p) (hv : A.factorization q=2) :
 p^(supVal A p q)≤2*q^2 := by
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hcof := supCof_identity A p q
 rw [hv] at hcof
 have hH := supCof_positive A p q hqp
 have hlo : p^(supVal A p q)≤sigma 1 (q^2) := by
  rw [hcof]
  simpa using Nat.mul_le_mul_right (p^(supVal A p q)) hH
 have hu := prime_power_sigma_upper q 2 hqp (odd_component_three A q hodd (Finset.mem_filter.mp hq).1)
 nlinarith only [hlo,hu]
#print axioms square_supplier_power_size

theorem square_divisor_easy (A p e q : ℕ) (hp : p.Prime) (he : 0<e)
 (hodd : A%2=1) (hq : q∈supplierSet A p) (hv : A.factorization q=2)
 (hd : q∣e) (hcase : q^2∣e ∨ 2≤supVal A p q) : p≤2*e := by
 have hsize := square_supplier_power_size A p q hodd hq hv
 rcases hcase with hs | hk
 · have hpow : p≤p^(supVal A p q) := by
    simpa using natural_power_mono p 1 _ hp.one_le (supVal_positive A p q hq)
   exact (hpow.trans hsize).trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd he hs))
 · have hpow := natural_power_mono p 2 _ hp.one_le hk
   have hsq : p^2≤(2*q)^2 := by
    have hh := hpow.trans hsize
    nlinarith only [hh,Nat.zero_le (q^2)]
   have hpq := power_le_cancel_nat p (2*q) 2 (by omega) hsq
   exact hpq.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd he hd))
#print axioms square_divisor_easy

theorem two_square_divisors_easy (A p e q r : ℕ) (hp : p.Prime) (he : 0<e)
 (hodd : A%2=1) (hq : q∈supplierSet A p) (hr : r∈supplierSet A p)
 (hvq : A.factorization q=2) (hvr : A.factorization r=2)
 (hqd : q∣e) (hrd : r∣e) (hne : q≠r) : p≤2*e := by
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
 have hcop : q.Coprime r := (Nat.coprime_primes hqp hrp).mpr hne
 have hdiv := hcop.mul_dvd_of_dvd_of_dvd hqd hrd
 have hqe : q*r≤e := Nat.le_of_dvd he hdiv
 have hqsize := square_component_size A p q hp hodd hq hvq
 have hrsize := square_component_size A p r hp hodd hr hvr
 have hpq : p≤2*q^2 := by nlinarith only [hqsize]
 have hpr : p≤2*r^2 := by nlinarith only [hrsize]
 have hm := Nat.mul_le_mul hpq hpr
 have hsq : p^2≤(2*(q*r))^2 := by nlinarith only [hm]
 have hlin := power_le_cancel_nat p (2*(q*r)) 2 (by omega) hsq
 exact hlin.trans (Nat.mul_le_mul_left 2 hqe)
#print axioms two_square_divisors_easy

theorem unique_square_divisor_data (A p e : ℕ) (he : 0<e)
 (hnot : ¬p≤2*e) (hp : p.Prime) (hodd : A%2=1)
 (hex : ∃q∈supplierSet A p, A.factorization q=2 ∧ q∣e) :
 ∃q∈supplierSet A p, A.factorization q=2 ∧ q∣e ∧
 e.factorization q=1 ∧ supVal A p q=1 ∧
 ∀r∈supplierSet A p, A.factorization r=2 → r≠q → ¬r∣e := by
 obtain ⟨q,hq,hvq,hqd⟩ := hex
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hnq2 : ¬q^2∣e := by
  intro hh
  exact hnot (square_divisor_easy A p e q hp he hodd hq hvq hqd (Or.inl hh))
 have hnk : ¬2≤supVal A p q := by
  intro hh
  exact hnot (square_divisor_easy A p e q hp he hodd hq hvq hqd (Or.inr hh))
 have hkpos := supVal_positive A p q hq
 have hk : supVal A p q=1 := by omega
 have hνpos := hqp.factorization_pos_of_dvd he.ne' hqd
 have hν : e.factorization q=1 := by
  have hh : ¬2≤e.factorization q := by
   intro hh
   exact hnq2 ((hqp.pow_dvd_iff_le_factorization he.ne').mpr hh)
  omega
 refine ⟨q,hq,hvq,hqd,hν,hk,?_⟩
 intro r hr hvr hne hrd
 exact hnot (two_square_divisors_easy A p e r q hp he hodd hr hq hvr hvq hrd hqd hne)
#print axioms unique_square_divisor_data
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
def supplierProduct (A p : ℕ) : ℕ := (supplierSet A p).prod (supCof A p)
def squareSupplierSet (A p : ℕ) : Finset ℕ :=
 (supplierSet A p).filter (fun q => A.factorization q=2)

theorem supplier_product_positive (A p : ℕ) : 0<supplierProduct A p := by
 apply Finset.prod_pos
 intro q hq
 exact supCof_positive A p q (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)

theorem supplier_cofactor_dvd_product (A p q : ℕ) (hq : q∈supplierSet A p) :
 supCof A p q∣supplierProduct A p := by
 have hh := Finset.prod_erase_mul (supplierSet A p) (supCof A p) hq
 refine ⟨((supplierSet A p).erase q).prod (supCof A p),?_⟩
 change (supplierSet A p).prod (supCof A p)=_
 rw [←hh]
 ring

theorem supplier_base_coprime_cofactor (A p q : ℕ) (hq : q∈supplierSet A p) :
 q.Coprime (supCof A p q) :=
 supplier_cofactor_coprime q (A.factorization q) (supCof A p q) (p^(supVal A p q))
 (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) (supCof_identity A p q)

theorem canonical_supplier_product (A p D : ℕ) (hA : A≠0) (hp : p≠0)
 (hv : (sigma 1 A).factorization p=4) :
 D*sigma 1 A/p^4=D*sigma 1 (residualPart A p)*supplierProduct A p :=
 exact_supplier_product_with_B A p D 4 hA hv hp

theorem square_higher_valuation_partition (A p : ℕ) (hA : 0<A) (hs : IsSquare A) :
 (higherSuppliers A p).sum (supVal A p)+(squareSupplierSet A p).sum (supVal A p)=
 (sigma 1 A).factorization p := by
 have heq : squareSupplierSet A p=(supplierSet A p).filter (fun q => ¬4≤A.factorization q) := by
  apply Finset.filter_congr
  intro q hq
  have hv2 := square_component_exponent_ge_two A q hA hs (Finset.mem_filter.mp hq).1
  obtain ⟨k,hk⟩ := even_square_factorization A q hA hs
  omega
 rw [heq]
 change ((supplierSet A p).filter (fun q => 4≤A.factorization q)).sum (supVal A p)+_=_
 rw [Finset.sum_filter_add_sum_filter_not]
 exact supVal_sum A p hA.ne'
#print axioms square_higher_valuation_partition

theorem remaining_square_valuations (A p q : ℕ) (hA : 0<A) (hs : IsSquare A)
 (hv : (sigma 1 A).factorization p=4)
 (hhigher : (higherSuppliers A p).sum (supVal A p)≤1)
 (hq : q∈supplierSet A p) (hvq : A.factorization q=2) (hkq : supVal A p q=1) :
 2≤((squareSupplierSet A p).erase q).sum (supVal A p) ∧
 ((squareSupplierSet A p).erase q).sum (supVal A p)≤3 := by
 have hp := square_higher_valuation_partition A p hA hs
 rw [hv] at hp
 have hqS : q∈squareSupplierSet A p := Finset.mem_filter.mpr ⟨hq,hvq⟩
 have he : ((squareSupplierSet A p).erase q).sum (supVal A p)+supVal A p q=
  (squareSupplierSet A p).sum (supVal A p) :=
  Finset.sum_erase_add (squareSupplierSet A p) (supVal A p) hqS
 rw [hkq] at he
 omega
#print axioms remaining_square_valuations

theorem remaining_coarse_product {ι : Type*} (s : Finset ι) (k h : ι→ℕ) (p d M : ℕ)
 (hp : 1≤p) (hd : 1≤d) (hk : ∀i∈s,1≤k i)
 (hJlo : 2≤s.sum k) (hJhi : s.sum k≤3)
 (hloc : ∀i∈s,p^(k i)≤600*(h i)^5*(1+d)^(2*k i))
 (hM : s.prod h≤M) :
 p^2≤(600^3*2^6)*(M*d^2)^5 := by
 have hn : s.card≤3 := by
  have hh : s.card≤s.sum k := by
   calc
    s.card=s.sum (fun _ => 1) := by simp
    _≤s.sum k := Finset.sum_le_sum hk
  omega
 have hprod := supplier_power_product s k h p (1+d) 600 1 5 2 (by simpa using hloc)
 simp only [one_mul] at hprod
 have hpJ := natural_power_mono p 2 (s.sum k) hp hJlo
 have hK : 600^s.card≤600^3 := natural_power_mono 600 s.card 3 (by omega) hn
 have hL : (1+d)^(2*s.sum k)≤(2*d)^6 := by
  exact (natural_power_mono (1+d) _ 6 (by omega) (by omega)).trans
   (Nat.pow_le_pow_left (show 1+d≤2*d by omega) 6)
 have hMp := Nat.pow_le_pow_left hM 5
 have hdP := natural_power_mono d 6 10 hd (by omega)
 calc
  p^2≤p^(s.sum k) := hpJ
  _≤600^s.card*(s.prod h)^5*(1+d)^(2*s.sum k) := hprod
  _≤600^3*M^5*(2*d)^6 := Nat.mul_le_mul (Nat.mul_le_mul hK hMp) hL
  _=(600^3*2^6)*M^5*d^6 := by ring
  _≤(600^3*2^6)*M^5*d^10 := Nat.mul_le_mul_left _ hdP
  _=(600^3*2^6)*(M*d^2)^5 := by ring
#print axioms remaining_coarse_product
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem original_product_square_weight (m P U D p A d q : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1)
 (hq : q∈supplierSet A p) (hvq : A.factorization q=2) (hkq : supVal A p q=1)
 (hν : (D*sigma 1 A/p^4).factorization q=1) (hqM : q∣supplierProduct A p) :
 (U*D*sigma 1 (residualPart A p))^14*p^10≤
 (128*200^3)*(U*(D*sigma 1 A/p^4)*d^2)^14 := by
 let H := supCof A p q
 let M := supplierProduct A p
 let C := U*D*sigma 1 (residualPart A p)
 let Y := U*(D*sigma 1 A/p^4)*d^2
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hH : 1≤H := supCof_positive A p q hqp
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have hY : Y=C*M*d^2 := by
  dsimp [Y,C,M]
  rw [canonical_supplier_product A p D hA.ne' hp.ne_zero hval]
  ring
 have hcarry := original_first_carry m P U D p A 1 d P q hp hP hA hD (by omega) hd
  hc hm (by simp) hs hb (by simpa using ht) (Finset.mem_filter.mp hq).1 hkq (by rw [hν,hvq]; omega)
 have hcarry' : q≤10*H^4*d := by
  change q≤5*H^4*(1+d) at hcarry
  have hh := Nat.mul_le_mul_left (5*H^4) (show 1+d≤2*d by omega)
  nlinarith only [hcarry,hh]
 have hlocal := supCof_identity A p q
 rw [hvq,hkq,pow_one] at hlocal
 have hu := prime_power_sigma_upper q 2 hqp (odd_component_three A q hodd (Finset.mem_filter.mp hq).1)
 have hsize : p*H≤2*q^2 := by
  change sigma 1 (q^2)=H*p at hlocal
  nlinarith only [hlocal,hu]
 have hcop := supplier_base_coprime_cofactor A p q hq
 have hHdiv := supplier_cofactor_dvd_product A p q hq
 have hM : q*H≤M := Nat.le_of_dvd (supplier_product_positive A p)
  (hcop.mul_dvd_of_dvd_of_dvd hqM hHdiv)
 exact square_dividing_product_weight p q H d M C Y hH hd hsize hcarry' hM hY
#print axioms original_product_square_weight

theorem original_residual_square_bound (m P U D p A d q : ℕ)
 (hp : p.Prime) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A) (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1)
 (hhigher : (higherSuppliers A p).sum (supVal A p)≤1)
 (hq : q∈supplierSet A p) (hvq : A.factorization q=2) (hkq : supVal A p q=1)
 (hqd : q∣D*sigma 1 A/p^4) (hqnM : ¬q∣supplierProduct A p)
 (hunique : ∀r∈supplierSet A p, A.factorization r=2 → r≠q → ¬r∣D*sigma 1 A/p^4) :
 p^4≤(32*(600^3*2^6)^2)^5*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let e := D*sigma 1 A/p^4
 let M := supplierProduct A p
 let C := U*D*sigma 1 (residualPart A p)
 let Y := U*e*d^2
 let s := (squareSupplierSet A p).erase q
 have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
 have heprod := canonical_supplier_product A p D hA.ne' hp.ne_zero hval
 have hY : Y=C*(M*d^2) := by dsimp [Y,e,C,M]; rw [heprod]; ring
 have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
 have hqdB : q∣D*sigma 1 (residualPart A p) := by
  rw [heprod] at hqd
  exact (hqp.dvd_mul.mp hqd).resolve_right hqnM
 have hqC : q∣C := by
  have hh := dvd_mul_of_dvd_right hqdB U
  simpa [C,Nat.mul_assoc] using hh
 have hCpos : 0<C := Nat.mul_pos (Nat.mul_pos hU hD) (sigma_pos 1 _ (residual_positive A p).ne')
 have hqle : q≤C := Nat.le_of_dvd hCpos hqC
 have hqsize := square_component_size A p q hp hodd hq hvq
 have hsize : p≤2*C^2 := by
  have hpow := Nat.pow_le_pow_left hqle 2
  nlinarith only [hqsize,hpow]
 have hJ : 2≤s.sum (supVal A p) ∧ s.sum (supVal A p)≤3 := remaining_square_valuations A p q hA hAs hval hhigher hq hvq hkq
 have hsub : s⊆supplierSet A p := fun r hr => (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
 have hsq : ∀r∈s,A.factorization r=2 := fun r hr => (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
 have hk : ∀r∈s,1≤supVal A p r := fun r hr => supVal_positive A p r (hsub hr)
 have hbal := t_zero_quotient_balance m P U D p A 1 d P hp hP hc hm (by simp) hs hb (by simpa using ht)
 have hloc : ∀r∈s,p^(supVal A p r)≤600*(supCof A p r)^5*(1+d)^(2*supVal A p r) := by
  intro r hr
  have hrS := hsub hr
  have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
  have hrcof := supCof_identity A p r
  rw [hsq r hr] at hrcof
  have hkr : supVal A p r≤4 := by
   have hh : supVal A p r≤s.sum (supVal A p) := Finset.single_le_sum (fun i hi => Nat.zero_le _) hr
   omega
  have hrdiv : r^2∣A := by
   have hh := (hrp.pow_dvd_iff_le_factorization hA.ne').mpr (le_refl (A.factorization r))
   rwa [hsq r hr] at hh
  exact natural_square_coarse r (supCof A p r) e p 1 d P U A (supVal A p r)
   hp hrp (odd_component_three A r hodd (Finset.mem_filter.mp hrS).1) (hk r hr) hkr
   (by omega) hd (hunique r hrS (hsq r hr) (Finset.mem_erase.mp hr).1)
   hrcof hs hbal hrdiv
 have hM : s.prod (supCof A p)≤M := by
  apply Finset.prod_le_prod_of_subset_of_one_le hsub
  intro r hr _
  exact supCof_positive A p r (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
 have hweight := remaining_coarse_product s (supVal A p) (supCof A p) p d M hp.one_le hd hk hJ.1 hJ.2 hloc hM
 exact residual_case_fifths p C (M*d^2) Y (600^3*2^6) hp.one_le (by norm_num) hsize hweight hY
#print axioms original_residual_square_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem sum_seven_bounds (a b c d e f g : ℕ) :
 a≤a+b+c+d+e+f+g ∧ b≤a+b+c+d+e+f+g ∧ c≤a+b+c+d+e+f+g ∧ d≤a+b+c+d+e+f+g ∧ e≤a+b+c+d+e+f+g ∧ f≤a+b+c+d+e+f+g ∧ g≤a+b+c+d+e+f+g := by omega

def quarticSupplierConstant (C : ℕ) : ℕ :=
 noSquareDivisorConstant C +
 (16^1001*(C^2*3^1001)^2)^5 +
 (32^1001*(C^2*3^1001)^6)^5 +
 16 + 1 +
 (32*(600^3*2^6)^2)^5 +
 (((54+2*12^10)^7*(128*200^3)^5)^5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem original_quartic_supplier_bound (C m P U D p A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^4*A)
 (hs : sigma 1 (p^4)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P) :
 p^4≤quarticSupplierConstant C*(U*(D*sigma 1 A/p^4)*d^2)^5 := by
 let e := D*sigma 1 A/p^4
 let Y := U*e*d^2
 let W := U*D*sigma 1 (residualPart A p)
 let B : ℕ := 54+2*12^10
 obtain ⟨hKnone,hKmulti,hKhigh,hKeasy,hKone,hKres,hKprod⟩ := sum_seven_bounds (noSquareDivisorConstant C) ((16^1001*(C^2*3^1001)^2)^5) ((32^1001*(C^2*3^1001)^6)^5) 16 1 ((32*(600^3*2^6)^2)^5) ((B^7*(128*200^3)^5)^5)
 have he : 0<e := canonical_e_positive m P U D p A d hp hP hA hU hc hm hs hb ht
 have heY : e≤Y := cofactor_le_weight e U d hU hd
 have hYpos : 1≤Y := (show 1≤e from he).trans heY
 by_cases hmultiple : 2≤(higherSuppliers A p).sum (supVal A p)
 · have hh := original_multiple_higher_bound C m P U D p A d habc hp hp3 hP hA hAs hU hD hd
    hc hm hs hb ht hbranch hodd hmultiple
   exact hh.trans (Nat.mul_le_mul_right _ hKmulti)
 have hhigher : (higherSuppliers A p).sum (supVal A p)≤1 := by omega
 by_cases hnone : ∀q∈supplierSet A p, A.factorization q=2 → ¬q∣e
 · have hh := original_no_square_divisor_bound C m P U D p A d habc hp hp3 hP hA hAs hU hD hd
    hc hm hs hb ht hbranch hodd hxp hnone
   exact hh.trans (Nat.mul_le_mul_right _ hKnone)
 by_cases heasy : p≤2*e
 · have hh := linear_to_fifths p Y 2 hYpos (heasy.trans (Nat.mul_le_mul_left 2 heY))
   exact hh.trans (Nat.mul_le_mul_right _ hKeasy)
 have hex : ∃q∈supplierSet A p, A.factorization q=2 ∧ q∣e := by
  push_neg at hnone
  exact hnone
 obtain ⟨q,hq,hvq,hqd,hν,hkq,hunique⟩ := unique_square_divisor_data A p e he heasy hp hodd hex
 by_cases hqM : q∣supplierProduct A p
 · have hweight := original_product_square_weight m P U D p A d q hp hP hA hU hD hd
    hc hm hs hb ht hbranch hodd hq hvq hkq hν hqM
   have hWpos : 1≤W := Nat.mul_pos (Nat.mul_pos hU hD) (sigma_pos 1 _ (residual_positive A p).ne')
   have hval := t_zero_valuation_from_branch p 4 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
    hc hs (by simpa using ht) (by simpa using hbranch)
    (original_to_supplier_balance m P U D p 4 A 1 d P hP hc hm (by simp) hs hb)
   have hcard := supplier_count A p 4 hA.ne' hval
   have hgap := original_supplier_gap m P U D p 4 A hp hA.ne' hU hc hm hb hxp hcard
   have hfinish : p≤B*W^10 → p^4≤quarticSupplierConstant C*Y^5 := by
    intro hsize
    have hh := product_case_fifths p W Y B (128*200^3) hp.one_le hWpos (by norm_num [B])
     (by norm_num) hsize hweight
    exact hh.trans (Nat.mul_le_mul_right _ hKprod)
   rcases supplier_classification A p hA hAs with hall | hmult | ⟨R,hR,hkR,hvR,hsq⟩
   · have hsize := all_square_gap A p U D hp hD hU hodd hall hgap
     have hpow := natural_power_mono W 2 10 hWpos (by omega)
     apply hfinish
     calc
      p≤54*W^2 := hsize
      _≤54*W^10 := Nat.mul_le_mul_left _ hpow
      _≤B*W^10 := Nat.mul_le_mul_right _ (by dsimp [B]; omega)
   · omega
   · by_cases hlarge : p<R^2
     · have hh := (original_large_supplier m P U D p A 1 d P R hp hP hA hU hD
        (by omega) hd hc hm (by simp) hs hb (by simpa using ht) (by simpa using hbranch)
        hR hkR hvR hlarge).2
       simp only [mul_one] at hh
       exact hh.trans (by
        have hhK : 1≤quarticSupplierConstant C := hKone
        simpa using Nat.mul_le_mul_right (Y^5) hhK)
     have hR2 : R^2≤p := by omega
     by_cases hv12 : 12≤A.factorization R
     · have hh := original_high_supplier_bound C m P U D p A d R habc hp hp3 hP hU hA hAs hd
        hc hm hs hb ht hodd hR hkR hv12
       exact hh.trans (Nat.mul_le_mul_right _ hKhigh)
     have hv10 : A.factorization R≤10 := by
      obtain ⟨k,hk⟩ := even_square_factorization A R hA hAs
      omega
     have hRbound : R≤12*W := higher_supplier_gap A p U D R hp hD hodd hR hR2 hsq hgap
     have hRp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hR).1
     have hH := supCof_positive A p R hRp
     have hcof := supCof_identity A p R
     rw [hkR,pow_one] at hcof
     have hpσ : p≤sigma 1 (R^A.factorization R) := by
      rw [hcof]
      simpa using Nat.mul_le_mul_right p hH
     have hu := prime_power_sigma_upper R (A.factorization R) hRp (odd_component_three A R hodd (Finset.mem_filter.mp hR).1)
     have hsize : p≤2*R^A.factorization R := by nlinarith only [hpσ,hu]
     have hpow := natural_power_mono R (A.factorization R) 10 hRp.one_le hv10
     apply hfinish
     calc
      p≤2*R^A.factorization R := hsize
      _≤2*R^10 := Nat.mul_le_mul_left _ hpow
      _≤2*(12*W)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRbound 10)
      _=(2*12^10)*W^10 := by ring
      _≤B*W^10 := Nat.mul_le_mul_right _ (by dsimp [B]; omega)
 · have hh := original_residual_square_bound m P U D p A d q hp hP hA hAs hU hD hd
    hc hm hs hb ht hbranch hodd hhigher hq hvq hkq hqd hqM hunique
   exact hh.trans (Nat.mul_le_mul_right _ hKres)
#print axioms original_quartic_supplier_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem canonical_prime_reduction (m P U D p a A d : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) :
 let t := (P+1).factorization p
 let e := D*sigma 1 A/p^(a-t)
 let L := ordCompl[p] (P+1)
 t≤a ∧ 0<e ∧ U*A=e*d*L ∧ P+1=p^t*L := by
 let t := (P+1).factorization p
 let L := ordCompl[p] (P+1)
 have ht : t≤a := prime_multiplier_valuation_le p a d P hp hp3 hd hs
 obtain ⟨e,he,hbal⟩ := canonical_reduction_from_original m P U D p a A 1 d P
  hp hP hc hm (by simp) hs hb (by simpa using ht)
 have heval : e=D*sigma 1 A/p^(a-t) := by
  simp only [one_mul] at he
  rw [he,Nat.mul_comm]
  exact (Nat.mul_div_cancel e (pow_pos hp.pos _)).symm
 have hepos : 0<e := by
  have hh := Nat.mul_pos hD (sigma_pos 1 A hA.ne')
  rw [he] at hh
  by_contra hn
  have he0 : e=0 := by omega
  simp [he0] at hh
 have hPL : P+1=p^t*L := (Nat.ordProj_mul_ordCompl_eq_self (P+1) p).symm
 have hb' : U*A=e*d*L := by simpa [L] using hbal
 rw [heval] at hepos hb'
 exact ⟨ht,hepos,hb',hPL⟩
#print axioms canonical_prime_reduction

theorem reduced_cofactor_lower (p a t d P L : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hd : 0<d) (ht : t≤a)
 (hs : sigma 1 (p^a)=d*P) (hPL : P+1=p^t*L) :
 p^t≤2*d := by
 let S := (Finset.range t).sum (fun i => p^i)
 have hS : (p-1)*S+1=p^t := geometric_nat_identity p t hp.one_le
 have ha := geometric_nat_identity p (a+1) hp.one_le
 rw [←sigma_one_apply_prime_pow hp,hs] at ha
 have hpow : p^(a+1)=p^t*p^(a+1-t) := by
  rw [←pow_add]
  congr 1
  omega
 rw [hpow] at ha
 have ha' : (p-1)*d*P+1=p^t*p^(a+1-t) := by nlinarith only [ha]
 have haI : ((p-1:ℕ):ℤ)*(d:ℤ)*(P:ℤ)+1=(p:ℤ)^t*(p:ℤ)^(a+1-t) := by exact_mod_cast ha'
 have hSI : ((p-1:ℕ):ℤ)*(S:ℤ)+1=(p:ℤ)^t := by exact_mod_cast hS
 have hPLI : (P:ℤ)+1=(p:ℤ)^t*(L:ℤ) := by exact_mod_cast hPL
 have hdiv : (p:ℤ)^t∣((p-1:ℕ):ℤ)*((d:ℤ)+(S:ℤ)) := by
  refine ⟨((p-1:ℕ):ℤ)*(d:ℤ)*(L:ℤ)-(p:ℤ)^(a+1-t)+1,?_⟩
  have hmul := congrArg (fun x : ℤ => ((p-1:ℕ):ℤ)*(d:ℤ)*x) hPLI
  nlinarith only [haI,hSI,hmul]
 have hpc : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr
  (Nat.not_dvd_of_pos_of_lt (by have hh := hp.two_le; omega) (by omega))
 have hcop : IsCoprime ((p:ℤ)^t) ((p-1:ℕ):ℤ) := by
  exact_mod_cast (hpc.pow_left t).isCoprime
 have hdsI := hcop.dvd_of_dvd_mul_left hdiv
 have hds : p^t∣d+S := by exact_mod_cast hdsI
 have hle := Nat.le_of_dvd (show 0<d+S by omega) hds
 have hpm : 2≤p-1 := by omega
 have hm := Nat.mul_le_mul_right S hpm
 nlinarith only [hS,hle,hm]
#print axioms reduced_cofactor_lower

theorem positive_valuation_power_bound (p a t U e d : ℕ)
 (hp : 1≤p) (hU : 1≤U) (he : 1≤e) (ha : a≤4) (ht : 1≤t)
 (hdlower : p^t≤2*d) :
 p^a*(p^t)^5≤1024*(U*e*d^2)^5 := by
 have hexp : a+5*t≤10*t := by omega
 have hpow := natural_power_mono p (a+5*t) (10*t) hp hexp
 have hdp := Nat.pow_le_pow_left hdlower 10
 have hUe : 1≤U*e := Nat.mul_pos hU he
 have hweight : d^2≤U*e*d^2 := by simpa using Nat.mul_le_mul_right (d^2) hUe
 calc
  p^a*(p^t)^5=p^(a+5*t) := by rw [←pow_mul,←pow_add]; congr 1; omega
  _≤p^(10*t) := hpow
  _=(p^t)^10 := by rw [←pow_mul]; congr 1; omega
  _≤(2*d)^10 := hdp
  _=1024*(d^2)^5 := by ring
  _≤1024*(U*e*d^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hweight 5)
#print axioms positive_valuation_power_bound

theorem original_positive_valuation_bound (m P U D p a A d : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hU : 0<U) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ha : a≤4) (htpos : 1≤(P+1).factorization p) :
 p^a*(p^((P+1).factorization p))^5≤
 1024*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5 := by
 obtain ⟨ht,he,hbal,hPL⟩ := canonical_prime_reduction m P U D p a A d hp hp3 hP hA hD hd hc hm hs hb
 have hdlower := reduced_cofactor_lower p a ((P+1).factorization p) d P (ordCompl[p] (P+1))
  hp hp3 hd ht hs hPL
 exact positive_valuation_power_bound p a ((P+1).factorization p) U _ d hp.one_le hU he ha htpos hdlower
#print axioms original_positive_valuation_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem large_exponent_abc_bound (p a t Q K Y : ℕ)
 (hp : 1≤p) (hQ : 1≤Q) (hK : 1≤K) (ha : 6≤a) (ht : t≤a)
 (habc : (p^(a-t))^999*(p^t)^2002*Q^2002≤K*p^4006*Y^1001) :
 p^a*(p^t)^5≤K^5*Y^5 := by
 let E := (a-t)*999+t*2002
 let F := a+5*t
 have hdrop : p^E≤K*p^4006*Y^1001 := by
  have hQpow : 1≤Q^2002 := one_le_pow₀ hQ
  have hh := Nat.mul_le_mul_left ((p^(a-t))^999*(p^t)^2002) hQpow
  have hbase : p^E=(p^(a-t))^999*(p^t)^2002 := by
   dsimp [E]
   rw [pow_add,pow_mul,pow_mul]
  rw [hbase]
  have hh' : (p^(a-t))^999*(p^t)^2002≤(p^(a-t))^999*(p^t)^2002*Q^2002 := by simpa using hh
  exact hh'.trans habc
 have hpow := Nat.pow_le_pow_left hdrop 5
 have hexp : 20030+F*1001≤E*5 := by dsimp [E,F]; omega
 have hlower : p^20030*(p^F)^1001≤(p^E)^5 := by
  simpa only [←pow_mul,←pow_add] using natural_power_mono p _ _ hp hexp
 have hcan : (p^F)^1001≤K^5*(Y^5)^1001 := by
  apply cancel_positive_power p 20030 _ _ hp
  calc
   p^20030*(p^F)^1001≤(p^E)^5 := hlower
   _≤(K*p^4006*Y^1001)^5 := hpow
   _=p^20030*(K^5*(Y^5)^1001) := by ring
 have hKpow : K^5≤(K^5)^1001 := by
  simpa only [←pow_mul] using natural_power_mono K 5 (5*1001) hK (by omega)
 have hfinal : (p^F)^1001≤(K^5*Y^5)^1001 := by
  calc
   (p^F)^1001≤K^5*(Y^5)^1001 := hcan
   _≤(K^5)^1001*(Y^5)^1001 := Nat.mul_le_mul_right _ hKpow
   _=(K^5*Y^5)^1001 := by rw [mul_pow]
 have hout := power_le_cancel_nat (p^F) (K^5*Y^5) 1001 (by omega) hfinal
 have hleft : p^a*(p^t)^5=p^F := by
  dsimp [F]
  rw [←pow_mul,←pow_add]
  congr 1
  omega
 rw [hleft]
 exact hout
#print axioms large_exponent_abc_bound

open Nat Finset ArithmeticFunction
set_option maxRecDepth 10000 in
theorem original_large_exponent_bound (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hU : 0<U) (hA : 0<A)
 (hAs : IsSquare A) (hd : 0<d) (hc : p.Coprime A)
 (hm : m=p^a*A) (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ha : 6≤a) :
 p^a*(p^((P+1).factorization p))^5≤
 (C^2*3^1001)^5*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5 := by
 let t := (P+1).factorization p
 let K := C^2*3^1001
 let Y := U*(D*sigma 1 A/p^(a-t))*d^2
 obtain ⟨Q,hQ,hAQ,hh⟩ := original_prime_abc_eliminated C m P U D p a A d
  habc hp hp3 hP hU hA hAs hd hc hm hs hb
 have ht : t≤a := prime_multiplier_valuation_le p a d P hp hp3 hd hs
 change (p^(a-t))^999*(p^t)^2002*Q^2002≤K*p^4006*Y^1001 at hh
 have hK : 1≤K := by
  have hpos : 0<(p^(a-t))^999*(p^t)^2002*Q^2002 :=
   Nat.mul_pos (Nat.mul_pos (pow_pos (pow_pos hp.pos _) _) (pow_pos (pow_pos hp.pos _) _)) (pow_pos hQ _)
  by_contra hn
  have hz : K=0 := by omega
  rw [hz,zero_mul,zero_mul] at hh
  omega
 exact large_exponent_abc_bound p a t Q K Y hp.one_le hQ hK ha ht hh
#print axioms original_large_exponent_bound
end MultiplierTransferGlobal

namespace MultiplierTransferCertificates
theorem positive_quadratic_bounds (x R L B : ℤ)
 (hx : 1≤x) (hR : x≤R) (hL : 1≤L) (hB : 0≤B) (hBL : B≤L) :
 0<L*x^2-B*x+1 ∧ L*x^2-B*x+1≤2*L*R^2 := by
 have hx2 : x≤x^2 := by nlinarith only [hx]
 have hp1 := mul_nonneg (show 0≤L-B by omega) (show 0≤x by omega)
 have hp2 := mul_nonneg (show 0≤L by omega) (show 0≤x^2-x by omega)
 have hpos : 0<L*x^2-B*x+1 := by nlinarith only [hp1,hp2]
 have hRpos : 1≤R := hx.trans hR
 have hxsq : x^2≤R^2 := by nlinarith only [hx,hR]
 have hscale := mul_le_mul_of_nonneg_left hxsq (show 0≤L by omega)
 have hneg := mul_nonneg hB (show 0≤x by omega)
 have hR2 : 1≤R^2 := by nlinarith only [hRpos]
 have hLR : 1≤L*R^2 := by
  have hh := mul_le_mul hL hR2 (by omega : (0:ℤ)≤1) (by omega : 0≤L)
  simpa using hh
 exact ⟨hpos,by nlinarith only [hscale,hneg,hLR]⟩
#print axioms positive_quadratic_bounds

theorem quadratic21_bounds (r h d : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) :
 0<RR21 ((1-r)*h) 1 d ∧ RR21 ((1-r)*h) 1 d≤2*r^2*h^2*(1+d) := by
 have hx : 1≤(r-1)*h := by nlinarith
 have hR : (r-1)*h≤r*h := by nlinarith
 have hb := positive_quadratic_bounds ((r-1)*h) (r*h) (1+d) 1 hx hR (by omega) (by omega) (by omega)
 have he : RR21 ((1-r)*h) 1 d=(1+d)*((r-1)*h)^2-1*((r-1)*h)+1 := by unfold RR21; ring
 rw [he]
 constructor
 · exact hb.1
 · convert hb.2 using 1 <;> ring
#print axioms quadratic21_bounds

theorem quadratic22_bounds (r h d : ℤ) (hr : 3≤r) (hh : 1≤h) (hd : 1≤d) :
 0<RR22 ((1-r)*h) 1 d ∧ RR22 ((1-r)*h) 1 d≤2*r^2*h^2*(1+d)^2 := by
 have hx : 1≤(r-1)*h := by nlinarith
 have hR : (r-1)*h≤r*h := by nlinarith
 have hb := positive_quadratic_bounds ((r-1)*h) (r*h) ((1+d)^2) (1+2*d) hx hR
  (by nlinarith) (by omega) (by nlinarith [sq_nonneg d])
 have he : RR22 ((1-r)*h) 1 d=(1+d)^2*((r-1)*h)^2-(1+2*d)*((r-1)*h)+1 := by unfold RR22; ring
 rw [he]
 constructor
 · exact hb.1
 · convert hb.2 using 1 <;> ring
#print axioms quadratic22_bounds

theorem quadratic_weighted_bound (r h e E p d : ℤ) (v k : ℕ)
 (hr : 3≤r) (hh : 1≤h) (hE : 1≤E) (hd : 1≤d) (hk : 1≤k) (hk2 : k≤2)
 (hc : IsCoprime r h) (he : e=h*E)
 (hgeo : (1-r)*h*p^k=1-r^(v+1))
 (hbal : r^v∣e*(1+p+p^2+d))
 (hupper : 2*h*p^k≤3*r^v) :
 p^k≤3*e*r^2*(1+d)^k := by
 have hcases : k=1 ∨ k=2 := by omega
 have hbound : r^v≤2*e*h*r^2*(1+d)^k := by
  rcases hcases with hk1 | hk2'
  · subst k
    have hdiv := supplier_resultant21 r h e E p 1 d v hc he hgeo (by simpa using hbal)
    have hR := quadratic21_bounds r h d hr hh hd
    have hle := Int.le_of_dvd (mul_pos (show 0<E by omega) hR.1) hdiv
    have hscale := mul_le_mul_of_nonneg_left hR.2 (show 0≤E by omega)
    calc
     r^v≤E*RR21 ((1-r)*h) 1 d := hle
     _≤E*(2*r^2*h^2*(1+d)) := hscale
     _=2*e*h*r^2*(1+d)^1 := by rw [he]; ring
  · subst k
    have hdiv := supplier_resultant22 r h e E p 1 d v hc he hgeo (by simpa using hbal)
    have hR := quadratic22_bounds r h d hr hh hd
    have hle := Int.le_of_dvd (mul_pos (show 0<E by omega) hR.1) hdiv
    have hscale := mul_le_mul_of_nonneg_left hR.2 (show 0≤E by omega)
    calc
     r^v≤E*RR22 ((1-r)*h) 1 d := hle
     _≤E*(2*r^2*h^2*(1+d)^2) := hscale
     _=2*e*h*r^2*(1+d)^2 := by rw [he]; ring
 have hcan : h*p^k≤h*(3*e*r^2*(1+d)^k) := by nlinarith only [hupper,hbound]
 exact (mul_le_mul_iff_right₀ (show 0<h by omega)).mp (by simpa [mul_comm] using hcan)
#print axioms quadratic_weighted_bound
end MultiplierTransferCertificates

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem natural_quadratic_supplier_bound (r v h e E p d P U A k : ℕ)
 (hr : r.Prime) (hr3 : 3≤r) (hp : p.Prime) (hepos : 0<e) (hd : 0<d)
 (hk : 1≤k) (hk2 : k≤2) (hsr : sigma 1 (r^v)=h*p^k) (he : e=h*E)
 (hsp : sigma 1 (p^2)=d*P) (hb : e*d*(P+1)=U*A) (hrA : r^v∣A) :
 p^k≤3*e*r^2*(1+d)^k := by
 have hh := supplier_cofactor_positive r v p k h hr hsr
 have hE : 0<E := by
  by_contra hn
  have hE0 : E=0 := by omega
  rw [hE0,mul_zero] at he
  omega
 have hc : IsCoprime (r:ℤ) (h:ℤ) := (supplier_cofactor_coprime r v h (p^k) hr hsr).isCoprime
 have hge := geometric_nat_identity r (v+1) hr.one_le
 rw [←sigma_one_apply_prime_pow hr,hsr] at hge
 have hgeI : ((r-1:ℕ):ℤ)*(h:ℤ)*(p:ℤ)^k+1=(r:ℤ)^(v+1) := by
  exact_mod_cast (show (r-1)*h*p^k+1=r^(v+1) by nlinarith only [hge])
 have hrsub : ((r-1:ℕ):ℤ)=(r:ℤ)-1 := by
  have hr1 := hr.one_le
  omega
 have hgeo : (1-(r:ℤ))*(h:ℤ)*(p:ℤ)^k=1-(r:ℤ)^(v+1) := by
  rw [hrsub] at hgeI
  nlinarith only [hgeI]
 have hpoly : 1+p+p^2=d*P := by
  rw [sigma_square_formula p hp] at hsp
  nlinarith only [hsp]
 have hfe : e*(1+p+p^2+d)=U*A := by
  have hm := congrArg (fun n : ℕ => e*n) hpoly
  nlinarith only [hm,hb]
 have hdivNat : r^v∣e*(1+p+p^2+d) := by
  rw [hfe]
  exact dvd_mul_of_dvd_right hrA U
 have hu := prime_power_sigma_upper r v hr hr3
 rw [hsr] at hu
 have hout := MultiplierTransferCertificates.quadratic_weighted_bound
  (r:ℤ) (h:ℤ) (e:ℤ) (E:ℤ) (p:ℤ) (d:ℤ) v k
  (by exact_mod_cast hr3) (by exact_mod_cast hh) (by exact_mod_cast hE) (by exact_mod_cast hd) hk hk2
  hc (by exact_mod_cast he) hgeo (by exact_mod_cast hdivNat)
  (by exact_mod_cast (show 2*h*p^k≤3*r^v by nlinarith only [hu]))
 exact_mod_cast hout
#print axioms natural_quadratic_supplier_bound

set_option maxHeartbeats 4000000 in
theorem quadratic_gap_product_bound (p r U e d k : ℕ)
 (hp : 1≤p) (hU : 1≤U) (hd : 1≤d) (hk : 1≤k) (hk2 : k≤2)
 (hloc : p^k≤3*e*r^2*(1+d)^k) (hgap : r^5≤6*U*e*p^k) :
 p^3≤(3^5*36*2^10)*(U*e*d^2)^7 := by
 have hl := Nat.pow_le_pow_left hloc 5
 have hg := Nat.pow_le_pow_left hgap 2
 have hcan : (p^k)^2*(p^k)^3≤(p^k)^2*((3^5*36)*U^2*e^7*((1+d)^k)^5) := by
  calc
   (p^k)^2*(p^k)^3=(p^k)^5 := by ring
   _≤(3*e*r^2*(1+d)^k)^5 := hl
   _=(3^5*e^5*((1+d)^k)^5)*(r^5)^2 := by ring
   _≤(3^5*e^5*((1+d)^k)^5)*(6*U*e*p^k)^2 := Nat.mul_le_mul_left _ hg
   _=(p^k)^2*((3^5*36)*U^2*e^7*((1+d)^k)^5) := by ring
 have hout := cancel_positive_power (p^k) 2 _ _ (pow_pos hp k) hcan
 have hpbase : p≤p^k := by simpa using natural_power_mono p 1 k hp hk
 have hL : ((1+d)^k)^5≤(2*d)^10 := by
  have hh := natural_power_mono (1+d) (k*5) 10 (by omega) (by omega)
  have hh' : ((1+d)^k)^5≤(1+d)^10 := by simpa only [←pow_mul] using hh
  exact hh'.trans (Nat.pow_le_pow_left (show 1+d≤2*d by omega) 10)
 have hUp := natural_power_mono U 2 7 hU (by omega)
 have hdp := natural_power_mono d 10 14 hd (by omega)
 calc
  p^3≤(p^k)^3 := Nat.pow_le_pow_left hpbase 3
  _≤(3^5*36)*U^2*e^7*((1+d)^k)^5 := hout
  _≤(3^5*36)*U^7*e^7*(2*d)^10 :=
   Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUp)) hL
  _=(3^5*36*2^10)*U^7*e^7*d^10 := by ring
  _≤(3^5*36*2^10)*U^7*e^7*d^14 := Nat.mul_le_mul_left _ hdp
  _=(3^5*36*2^10)*(U*e*d^2)^7 := by ring
#print axioms quadratic_gap_product_bound

theorem exponent_transfer_two_fifths (p Y K : ℕ) (hp : 1≤p) (hK : 1≤K)
 (h : p^3≤K*Y^7) : p^2≤K^5*Y^5 := by
 have hh := Nat.pow_le_pow_left h 5
 have hp14 := natural_power_mono p 14 15 hp (by omega)
 have hK35 := natural_power_mono K 5 35 hK (by omega)
 have hpow : (p^2)^7≤(K^5*Y^5)^7 := by
  calc
   (p^2)^7=p^14 := by ring
   _≤p^15 := hp14
   _=(p^3)^5 := by ring
   _≤(K*Y^7)^5 := hh
   _=K^5*Y^35 := by ring
   _≤K^35*Y^35 := Nat.mul_le_mul_right _ hK35
   _=(K^5*Y^5)^7 := by ring
 exact power_le_cancel_nat _ _ 7 (by omega) hpow
#print axioms exponent_transfer_two_fifths
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
def quadraticSupplierConstant : ℕ := 36+72^2+(3^5*36*2^10)^5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_quadratic_supplier_bound (m P U D p A d : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^2*A)
 (hs : sigma 1 (p^2)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ht : (P+1).factorization p=0) (hbranch : ¬p∣U*D) (hodd : A%2=1) (hxp : p≤P) :
 p^2≤quadraticSupplierConstant*(U*(D*sigma 1 A/p^2)*d^2)^5 := by
 let e := D*sigma 1 A/p^2
 let C := U*D*sigma 1 (residualPart A p)
 let M := supplierProduct A p
 let Y := U*e*d^2
 obtain ⟨htle,he,hbal,hPL⟩ := canonical_prime_reduction m P U D p 2 A d hp hp3 hP hA hD hd hc hm hs hb
 simp only [ht,Nat.sub_zero] at he hbal
 have hbal' : e*d*(P+1)=U*A := by
  simpa [e] using hbal.symm
 have heY : e≤Y := cofactor_le_weight e U d hU hd
 have hYpos : 1≤Y := (show 1≤e from he).trans heY
 have hUeY : U*e≤Y := by
  simpa using Nat.mul_le_mul_left (U*e) (one_le_pow₀ hd : 1≤d^2)
 have hval := t_zero_valuation_from_branch p 2 U 1 A D d P hp hA.ne' hU.ne' (by omega) hD.ne' hd.ne'
  hc hs (by simpa using ht) (by simpa using hbranch)
  (original_to_supplier_balance m P U D p 2 A 1 d P hP hc hm (by simp) hs hb)
 have heprod : e=D*sigma 1 (residualPart A p)*M :=
  exact_supplier_product_with_B A p D 2 hA.ne' hval hp.ne_zero
 have hUe : U*e=C*M := by dsimp [C]; rw [heprod]; ring
 have hMpos : 1≤M := supplier_product_positive A p
 have hC : C≤U*e := by rw [hUe]; simpa using Nat.mul_le_mul_left C hMpos
 have hcard : (supplierSet A p).card≤4 := (supplier_count A p 2 hA.ne' hval).trans (by omega)
 have hgap := original_supplier_gap m P U D p 2 A hp hA.ne' hU hc hm hb hxp hcard
 have hweight : U*residualPart A p≤C := residual_weight_le A p U D hD
 rcases hgap with hg | ⟨r,hr,hgr⟩
 · have hpY : p≤6*Y := by nlinarith only [hg,hweight,hC,heY,hUeY]
   have hh := Nat.pow_le_pow_left hpY 2
   have hYp := natural_power_mono Y 2 5 hYpos (by omega)
   calc
    p^2≤36*Y^2 := by convert hh using 1 <;> ring
    _≤36*Y^5 := Nat.mul_le_mul_left _ hYp
    _≤quadraticSupplierConstant*Y^5 := Nat.mul_le_mul_right _ (by norm_num [quadraticSupplierConstant])
 · have hrC : r≤6*C := by nlinarith only [hgr,hweight]
   have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
   have hr3 := odd_component_three A r hodd (Finset.mem_filter.mp hr).1
   let v := A.factorization r
   let h := supCof A p r
   let k := supVal A p r
   have hv2 : 2≤v := square_component_exponent_ge_two A r hA hAs (Finset.mem_filter.mp hr).1
   have hh : 1≤h := supCof_positive A p r hrp
   have hk : 1≤k := supVal_positive A p r hr
   have hk2 : k≤2 := by
    have hle : k≤(supplierSet A p).sum (supVal A p) := by
     change supVal A p r≤(supplierSet A p).sum (supVal A p)
     exact Finset.single_le_sum (fun i hi => Nat.zero_le (supVal A p i)) hr
    rw [supVal_sum A p hA.ne',hval] at hle
    exact hle
   have hsr : sigma 1 (r^v)=h*p^k := supCof_identity A p r
   have hhM : h∣M := supplier_cofactor_dvd_product A p r hr
   have hhLe : h≤M := Nat.le_of_dvd (supplier_product_positive A p) hhM
   have hediv : h∣e := by rw [heprod]; exact dvd_mul_of_dvd_right hhM _
   have hrh : r*h≤6*U*e := by
    have h1 := Nat.mul_le_mul_right h hrC
    have h2 := Nat.mul_le_mul_left C hhLe
    rw [←hUe] at h2
    nlinarith only [h1,h2]
   by_cases hv : v=2
   · have hsize := square_component_size A p r hp hodd hr hv
     have hrY : r≤6*Y := by nlinarith only [hrC,hC,hUeY]
     have hrpow := Nat.pow_le_pow_left hrY 2
     have hpY : p≤72*Y^2 := by nlinarith only [hsize,hrpow]
     have hh := Nat.pow_le_pow_left hpY 2
     have hYp := natural_power_mono Y 4 5 hYpos (by omega)
     calc
      p^2≤72^2*Y^4 := by simpa only [mul_pow,←pow_mul] using hh
      _≤72^2*Y^5 := Nat.mul_le_mul_left _ hYp
      _≤quadraticSupplierConstant*Y^5 := Nat.mul_le_mul_right _ (by norm_num [quadraticSupplierConstant])
   · have hv4 : 4≤v := by
      obtain ⟨j,hj⟩ := even_square_factorization A r hA hAs
      change A.factorization r≠2 at hv
      dsimp [v]
      omega
     obtain ⟨E,hE⟩ := hediv
     have hrA : r^v∣A := (hrp.pow_dvd_iff_le_factorization hA.ne').mpr le_rfl
     have hloc := natural_quadratic_supplier_bound r v h e E p d P U A k
      hrp hr3 hp he hd hk hk2 hsr hE hs hbal' hrA
     have hr4 : r^4≤h*p^k := by
      have hvpow := natural_power_mono r 4 v hrp.one_le hv4
      exact hvpow.trans ((power_component_le_sigma r v hrp).trans hsr.le)
     have hrgap : r^5≤6*U*e*p^k := by
      calc
       r^5=r*r^4 := by ring
       _≤r*(h*p^k) := Nat.mul_le_mul_left _ hr4
       _=(r*h)*p^k := by ring
       _≤6*U*e*p^k := Nat.mul_le_mul_right _ hrh
     have hh := quadratic_gap_product_bound p r U e d k hp.one_le hU hd hk hk2 hloc hrgap
     have hout := exponent_transfer_two_fifths p Y (3^5*36*2^10) hp.one_le (by norm_num) hh
     exact hout.trans (Nat.mul_le_mul_right _ (by norm_num [quadraticSupplierConstant]))
#print axioms original_quadratic_supplier_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem positive_self_le_sigma (m : ℕ) (hm : 0<m) : m≤sigma 1 m := by
 rw [sigma_one_apply]
 apply Finset.single_le_sum (fun i hi => Nat.zero_le i)
 exact Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩

theorem original_numerator_gt_denominator (m P U D : ℕ) (hm : 0<m) (hD : 0<D)
 (hb : U*m*P=D*(P+1)*sigma 1 m) : D<U := by
 have hsig := positive_self_le_sigma m hm
 by_contra hn
 have hUD : U≤D := by omega
 have hmul := Nat.mul_le_mul_right (m*P) hUD
 have hs := Nat.mul_le_mul_left (D*(P+1)) hsig
 have hpos := Nat.mul_pos hD hm
 nlinarith only [hmul,hs,hb,hpos]
#print axioms original_numerator_gt_denominator

theorem small_exception_power_bound (p a U D e d P : ℕ)
 (hp : p.Prime) (ha2 : 2≤a) (ha4 : a≤4) (hDU : D<U)
 (hD : 0<D) (hU : 0<U) (he : 0<e) (hd : 0<d)
 (hsize : p^2≤d*P) (hcase : p∣U*D ∨ P<p) :
 p^a≤(U*e*d^2)^5 := by
 let Y := U*e*d^2
 have hY : 1≤Y := Nat.mul_pos (Nat.mul_pos hU he) (pow_pos hd 2)
 have hpa := natural_power_mono p a 4 hp.one_le ha4
 rcases hcase with hdiv | hsmall
 · have hpU : p≤U := by
    rcases hp.dvd_mul.mp hdiv with hu | hd'
    · exact Nat.le_of_dvd hU hu
    · exact (Nat.le_of_dvd hD hd').trans hDU.le
   have hUY : U≤Y := by
    have h1 : U≤U*e := by simpa using Nat.mul_le_mul_left U he
    have h2 : U*e≤Y := by simpa using Nat.mul_le_mul_left (U*e) (one_le_pow₀ hd : 1≤d^2)
    exact h1.trans h2
   exact hpa.trans ((Nat.pow_le_pow_left (hpU.trans hUY) 4).trans (natural_power_mono Y 4 5 hY (by omega)))
 · have hpd : p≤d := by
    by_contra hn
    have hdp : d≤p := by omega
    have hh := Nat.mul_le_mul_right P hdp
    have hs := Nat.mul_lt_mul_of_pos_left hsmall hp.pos
    nlinarith only [hsize,hh,hs]
   have hdY : d^2≤Y := by
    simpa using Nat.mul_le_mul_right (d^2) (Nat.mul_pos hU he)
   calc
    p^a≤p^4 := hpa
    _≤d^4 := Nat.pow_le_pow_left hpd 4
    _=(d^2)^2 := by ring
    _≤Y^2 := Nat.pow_le_pow_left hdY 2
    _≤Y^5 := natural_power_mono Y 2 5 hY (by omega)
#print axioms small_exception_power_bound

theorem original_small_exception_bound (m P U D p a A d : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hU : 0<U) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (ha2 : 2≤a) (ha4 : a≤4) (ht : (P+1).factorization p=0)
 (hcase : p∣U*D ∨ P<p) :
 p^a≤(U*(D*sigma 1 A/p^a)*d^2)^5 := by
 obtain ⟨htle,he,hbal,hPL⟩ := canonical_prime_reduction m P U D p a A d hp hp3 hP hA hD hd hc hm hs hb
 simp only [ht,Nat.sub_zero] at he
 have hmpos : 0<m := by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos a) hA
 have hDU := original_numerator_gt_denominator m P U D hmpos hD hb
 have hsize : p^2≤d*P := by
  have hpow := natural_power_mono p 2 a hp.one_le ha2
  exact hpow.trans ((power_component_le_sigma p a hp).trans hs.le)
 exact small_exception_power_bound p a U D _ d P hp ha2 ha4 hDU hD hU he hd hsize hcase
#print axioms original_small_exception_bound

theorem reduced_weight_comparison (m P U p a A e d T L : ℕ)
 (hm : m=p^a*A) (hbal : U*A=e*d*L) (hPL : P+1=T*L)
 (hsize : d*P≤2*p^a) :
 (U*e*d^2)*P^3≤2*(m*P*U^2)*T := by
 have hm1 := Nat.mul_le_mul_right (U*e*d*P^2) hsize
 have hm2 := Nat.mul_le_mul_left (p^a*P*U*e*d) (Nat.le_add_right P 1)
 have heq : (m*P*U^2)*T=p^a*P*U*e*d*(P+1) := by
  calc
   (m*P*U^2)*T=p^a*P*U*(U*A)*T := by rw [hm]; ring
   _=p^a*P*U*(e*d*L)*T := by rw [hbal]
   _=p^a*P*U*e*d*(T*L) := by ring
   _=p^a*P*U*e*d*(P+1) := by rw [←hPL]
 calc
  (U*e*d^2)*P^3=(d*P)*(U*e*d*P^2) := by ring
  _≤(2*p^a)*(U*e*d*P^2) := hm1
  _=2*(p^a*P*U*e*d*P) := by ring
  _≤2*(p^a*P*U*e*d*(P+1)) := Nat.mul_le_mul_left _ hm2
  _=2*(m*P*U^2)*T := by rw [←heq]; ring
#print axioms reduced_weight_comparison

theorem transfer_power_conversion (P T Y W K : ℕ) (hT : 0<T)
 (hloc : P*T^5≤K*Y^5) (hsize : Y*P^3≤2*W*T) :
 P^16≤32*K*W^5 := by
 have hs := Nat.pow_le_pow_left hsize 5
 have hcan : T^5*P^16≤T^5*(32*K*W^5) := by
  calc
   T^5*P^16=P^15*(P*T^5) := by ring
   _≤P^15*(K*Y^5) := Nat.mul_le_mul_left _ hloc
   _=K*(Y*P^3)^5 := by ring
   _≤K*(2*W*T)^5 := Nat.mul_le_mul_left _ hs
   _=T^5*(32*K*W^5) := by ring
 exact cancel_positive_power T 5 _ _ hT hcan
#print axioms transfer_power_conversion

theorem original_transfer_from_supplier_bound (m P U D p a A d K : ℕ)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m)
 (hbound : p^a*(p^((P+1).factorization p))^5≤
 K*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5) :
 P^16≤64*K*(m*P*U^2)^5 := by
 obtain ⟨ht,he,hbal,hPL⟩ := canonical_prime_reduction m P U D p a A d hp hp3 hP hA hD hd hc hm hs hb
 have hu := prime_power_sigma_upper p a hp hp3
 rw [hs] at hu
 have hsize : d*P≤2*p^a := by nlinarith only [hu]
 have hPle : P≤d*P := by simpa using Nat.mul_le_mul_right P hd
 have hloc : P*(p^((P+1).factorization p))^5≤
 (2*K)*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5 := by
  calc
   P*(p^((P+1).factorization p))^5≤(2*p^a)*(p^((P+1).factorization p))^5 :=
    Nat.mul_le_mul_right _ (hPle.trans hsize)
   _=2*(p^a*(p^((P+1).factorization p))^5) := by ring
   _≤2*(K*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5) := Nat.mul_le_mul_left _ hbound
   _=(2*K)*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5 := by ring
 have hcompare := reduced_weight_comparison m P U p a A _ d _ _ hm hbal hPL hsize
 have hout := transfer_power_conversion P (p^((P+1).factorization p)) _ (m*P*U^2) (2*K)
  (pow_pos hp.pos _) hloc hcompare
 convert hout using 1 <;> ring
#print axioms original_transfer_from_supplier_bound
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem sum_five_bounds (a b c d e : ℕ) :
 a≤a+b+c+d+e ∧ b≤a+b+c+d+e ∧ c≤a+b+c+d+e ∧ d≤a+b+c+d+e ∧ e≤a+b+c+d+e := by omega

def primeSupplierConstant (C : ℕ) : ℕ :=
 (C^2*3^1001)^5+1024+quadraticSupplierConstant+quarticSupplierConstant C+1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem complete_supplier_power_bound (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A) (ha : 0<a) (haEven : Even a)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) (hodd : A%2=1) :
 p^a*(p^((P+1).factorization p))^5≤
 primeSupplierConstant C*(U*(D*sigma 1 A/p^(a-(P+1).factorization p))*d^2)^5 := by
 obtain ⟨hKlarge,hKpositive,hKquadratic,hKquartic,hKone⟩ :=
  sum_five_bounds ((C^2*3^1001)^5) 1024 quadraticSupplierConstant (quarticSupplierConstant C) 1
 by_cases ha6 : 6≤a
 · have hh := original_large_exponent_bound C m P U D p a A d habc hp hp3 hP hU hA hAs hd hc hm hs hb ha6
   exact hh.trans (Nat.mul_le_mul_right _ hKlarge)
 have ha24 : a=2 ∨ a=4 := by
  obtain ⟨k,hk⟩ := haEven
  omega
 have ha2 : 2≤a := by omega
 have ha4 : a≤4 := by omega
 by_cases ht : 1≤(P+1).factorization p
 · have hh := original_positive_valuation_bound m P U D p a A d hp hp3 hP hA hD hU hd hc hm hs hb ha4 ht
   exact hh.trans (Nat.mul_le_mul_right _ hKpositive)
 have ht0 : (P+1).factorization p=0 := by omega
 simp only [ht0,Nat.sub_zero,pow_zero,one_pow,mul_one]
 by_cases hbad : p∣U*D ∨ P<p
 · have hh := original_small_exception_bound m P U D p a A d hp hp3 hP hA hD hU hd hc hm hs hb ha2 ha4 ht0 hbad
   exact hh.trans (by simpa only [one_mul,primeSupplierConstant] using Nat.mul_le_mul_right ((U*(D*sigma 1 A/p^a)*d^2)^5) hKone)
 have hbranch : ¬p∣U*D := fun hh => hbad (Or.inl hh)
 have hxp : p≤P := by omega
 rcases ha24 with h2 | h4
 · subst a
   have hh := original_quadratic_supplier_bound m P U D p A d hp hp3 hP hA hAs hU hD hd hc hm hs hb ht0 hbranch hodd hxp
   exact hh.trans (Nat.mul_le_mul_right _ hKquadratic)
 · subst a
   have hh := original_quartic_supplier_bound C m P U D p A d habc hp hp3 hP hA hAs hU hD hd hc hm hs hb ht0 hbranch hodd hxp
   exact hh.trans (Nat.mul_le_mul_right _ hKquartic)
#print axioms complete_supplier_power_bound

theorem complete_supplier_transfer (C m P U D p a A d : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hp : p.Prime) (hp3 : 3≤p) (hP : P≠0) (hA : 0<A) (hAs : IsSquare A)
 (hU : 0<U) (hD : 0<D) (hd : 0<d)
 (hc : p.Coprime A) (hm : m=p^a*A) (ha : 0<a) (haEven : Even a)
 (hs : sigma 1 (p^a)=d*P) (hb : U*m*P=D*(P+1)*sigma 1 m) (hodd : A%2=1) :
 P^16≤64*primeSupplierConstant C*(m*P*U^2)^5 := by
 have hbound := complete_supplier_power_bound C m P U D p a A d habc hp hp3 hP hA hAs hU hD hd
  hc hm ha haEven hs hb hodd
 exact original_transfer_from_supplier_bound m P U D p a A d (primeSupplierConstant C)
  hp hp3 hP hA hD hd hc hm hs hb hbound
#print axioms complete_supplier_transfer
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem odd_divisor_mod_two (m A : ℕ) (hm : m%2=1) (hA : A∣m) : A%2=1 := by
 by_contra hn
 have hz : A%2=0 := by omega
 have hd : 2∣m := (Nat.dvd_of_mod_eq_zero hz).trans hA
 have hm0 := Nat.mod_eq_zero_of_dvd hd
 omega
#print axioms odd_divisor_mod_two

def primeTransferConstant (C : ℕ) : ℕ := 64*primeSupplierConstant C

theorem prime_multiplier_transfer (C m P U D : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hm : 0<m) (hmOdd : m%2=1) (hmSquare : IsSquare m)
 (hP : P.Prime) (hU : 0<U) (hD : 0<D) (hUP : U<P)
 (hb : U*m*P=D*(P+1)*sigma 1 m) :
 P^16≤primeTransferConstant C*(m*P*U^2)^5 := by
 have he : U*(P*m)=D*((P+1)*sigma 1 m) := by nlinarith only [hb]
 obtain ⟨p,a,d,A,hp,ha,haEven,hd,hA,hAs,hc,hma,hs⟩ :=
  MultiplierTransferResultants.supplier_data m P U D P hm hD hmSquare hP dvd_rfl hUP he
 have hpd : p∣m := by
  rw [hma]
  exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') A
 have hp3 : 3≤p := by
  have hp2 := hp.two_le
  by_contra hn
  have hpEq : p=2 := by omega
  rw [hpEq] at hpd
  have hz := Nat.mod_eq_zero_of_dvd hpd
  omega
 have hAdvd : A∣m := by
  refine ⟨p^a,?_⟩
  rw [hma]
  ring
 have hAodd := odd_divisor_mod_two m A hmOdd hAdvd
 exact complete_supplier_transfer C m P U D p a A d habc hp hp3 hP.ne_zero hA hAs hU hD hd
  hc hma ha haEven hs hb hAodd
#print axioms prime_multiplier_transfer
end MultiplierTransferGlobal

namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem internal_component_fourth_bound (m x U D r j A : ℕ)
 (hr : r.Prime) (hA : 0<A) (hD : 0<D) (hj : 2≤j)
 (hc : r.Coprime A) (hm : m=r^j*A)
 (hb : U*m*x=D*(x+1)*sigma 1 m) : r^4≤U*m*x := by
 have hsigma : sigma 1 m=sigma 1 (r^j)*sigma 1 A := by
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left j)]
 have hcop := (sigma_prime_power_coprime r j hr).pow_left j
 have hdiv : r^j∣D*(x+1)*sigma 1 A := by
  apply hcop.dvd_of_dvd_mul_left
  have hdm : r^j∣m := by rw [hm]; exact dvd_mul_right _ _
  have hdl : r^j∣U*m*x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdm U) x
  rw [hb,hsigma] at hdl
  convert hdl using 1 <;> ring
 have hBpos : 0<D*(x+1)*sigma 1 A := Nat.mul_pos (Nat.mul_pos hD (by omega)) (sigma_pos 1 A hA.ne')
 have hle := Nat.le_of_dvd hBpos hdiv
 have hs := power_component_le_sigma r j hr
 have hpw : r^4≤(r^j)^2 := by
  simpa only [←pow_mul] using natural_power_mono r 4 (j*2) hr.one_le (by omega)
 calc
  r^4≤(r^j)^2 := hpw
  _≤sigma 1 (r^j)*(D*(x+1)*sigma 1 A) := by
   simpa only [pow_two] using Nat.mul_le_mul hs hle
  _=U*m*x := by rw [hb,hsigma]; ring
#print axioms internal_component_fourth_bound

theorem internal_square_prime_bound (m x U D r : ℕ)
 (hm : 0<m) (hsq : IsSquare m) (hx : 0<x) (hU : 0<U) (hD : 0<D)
 (hr : r.Prime) (hrm : r∣m) (hb : U*m*x=D*(x+1)*sigma 1 m) :
 r^16≤(m*x*U^2)^5 := by
 let j := m.factorization r
 let A := ordCompl[r] m
 have hjpos : 0<j := hr.factorization_pos_of_dvd hm.ne' hrm
 have hjEven : Even j := Nat.isSquare_iff_even_factorization.mp hsq r hr
 have hj : 2≤j := by obtain ⟨k,hk⟩ := hjEven; omega
 have hA : 0<A := Nat.ordCompl_pos r hm.ne'
 have hc : r.Coprime A := Nat.coprime_ordCompl hr hm.ne'
 have hma : m=r^j*A := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
 have hfour := internal_component_fourth_bound m x U D r j A hr hA hD hj hc hma hb
 have hraise := Nat.pow_le_pow_left hfour 4
 have hU2 : U≤U^2 := by simpa using natural_power_mono U 1 2 hU (by omega)
 have hweight : U*m*x≤m*x*U^2 := by
  have hh := Nat.mul_le_mul_left (m*x) hU2
  nlinarith only [hh]
 have hWpos : 1≤m*x*U^2 := Nat.mul_pos (Nat.mul_pos hm hx) (pow_pos hU 2)
 calc
  r^16=(r^4)^4 := by ring
  _≤(U*m*x)^4 := hraise
  _≤(m*x*U^2)^4 := Nat.pow_le_pow_left hweight 4
  _≤(m*x*U^2)^5 := natural_power_mono _ 4 5 hWpos (by omega)
#print axioms internal_square_prime_bound

theorem prime_transfer_constant_positive (C : ℕ) : 1≤primeTransferConstant C := by
 have hS : 1≤primeSupplierConstant C := by unfold primeSupplierConstant; omega
 change 1≤64*primeSupplierConstant C
 exact Nat.mul_pos (by omega) hS
#print axioms prime_transfer_constant_positive

theorem global_prime_multiplier_transfer (C m x U D P : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hm : 0<m) (hmOdd : m%2=1) (hmSquare : IsSquare m)
 (hx : x.Prime) (hP : P.Prime) (hU : 0<U) (hD : 0<D) (hUP : U<P)
 (hdiv : P∣m*x) (hb : U*m*x=D*(x+1)*sigma 1 m) :
 P^16≤primeTransferConstant C*(m*x*U^2)^5 := by
 rcases hP.dvd_mul.mp hdiv with hPm | hPx
 · have hh := internal_square_prime_bound m x U D P hm hmSquare hx.pos hU hD hP hPm hb
   exact hh.trans (by simpa using Nat.mul_le_mul_right ((m*x*U^2)^5) (prime_transfer_constant_positive C))
 · have hPeq : P=x := ((Nat.dvd_prime hx).mp hPx).resolve_left hP.ne_one
   subst P
   exact prime_multiplier_transfer C m x U D habc hm hmOdd hmSquare hx hU hD hUP hb
#print axioms global_prime_multiplier_transfer
end MultiplierTransferGlobal
namespace MultiplierTransferGlobal
open Nat Finset ArithmeticFunction
theorem odd_perfect_simple_prime_complement_square (N P : ℕ)
 (hN : 0<N) (hOdd : N%2=1) (hPerfect : Nat.Perfect N)
 (hP : P.Prime) (hPN : P∣N) (hval : N.factorization P=1) :
 IsSquare (ordCompl[P] N) := by
 obtain ⟨q,hq,hqmod,hqval,hothers⟩ := MultiplierTransfer.odd_perfect_euler_exponents N hN hOdd hPerfect
 have hPmem : P∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨hP,hPN,hN.ne'⟩
 have hPeq : P=q := by
  by_contra hne
  have hh := hothers P hPmem hne
  rw [hval] at hh
  omega
 subst q
 apply Nat.isSquare_iff_even_factorization.mpr
 intro r hr
 rw [Nat.factorization_ordCompl]
 by_cases heq : r=P
 · subst r
   simp
 · rw [Finsupp.erase_ne heq]
   by_cases hrmem : r∈N.primeFactors
   · have hh := hothers r hrmem heq
     exact ⟨N.factorization r/2,by omega⟩
   · have hnd : ¬r∣N := by
      intro hd
      exact hrmem (Nat.mem_primeFactors.mpr ⟨hr,hd,hN.ne'⟩)
     rw [Nat.factorization_eq_zero_of_not_dvd hnd]
     exact ⟨0,by omega⟩
#print axioms odd_perfect_simple_prime_complement_square

def oddPerfectTransferConstant (C : ℕ) : ℕ := 256+4^5*primeTransferConstant C

theorem odd_perfect_prime_sixteenth_bound (C N P : ℕ)
 (habc : MultiplierTransferRadical.ABC1001At C)
 (hN : 0<N) (hOdd : N%2=1) (hPerfect : Nat.Perfect N)
 (hP : P.Prime) (hPN : P∣N) :
 P^16≤oddPerfectTransferConstant C*N^5 := by
 let j := N.factorization P
 let A := ordCompl[P] N
 have hjpos : 0<j := hP.factorization_pos_of_dvd hN.ne' hPN
 have hA : 0<A := Nat.ordCompl_pos P hN.ne'
 have hc : P.Coprime A := Nat.coprime_ordCompl hP hN.ne'
 have hNA : N=P^j*A := (Nat.ordProj_mul_ordCompl_eq_self N P).symm
 have hsig := (MultiplierTransfer.perfect_sigma_iff N hN).mp hPerfect
 by_cases hj2 : 2≤j
 · have hb : 4*N*1=1*(1+1)*sigma 1 N := by rw [hsig]; ring
   have hfour := internal_component_fourth_bound N 1 4 1 P j A hP hA (by omega) hj2 hc hNA hb
   simp only [mul_one] at hfour
   have hh := Nat.pow_le_pow_left hfour 4
   have hNp := natural_power_mono N 4 5 hN (by omega)
   calc
    P^16=(P^4)^4 := by ring
    _≤(4*N)^4 := hh
    _=256*N^4 := by ring
    _≤256*N^5 := Nat.mul_le_mul_left _ hNp
    _≤oddPerfectTransferConstant C*N^5 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
 · have hj1 : j=1 := by omega
   have hNA' : N=P*A := by simpa only [hj1,pow_one] using hNA
   have hAs : IsSquare A := odd_perfect_simple_prime_complement_square N P hN hOdd hPerfect hP hPN hj1
   have hAdvd : A∣N := by refine ⟨P,?_⟩; rw [hNA']; ring
   have hAOdd := odd_divisor_mod_two N A hOdd hAdvd
   have hP3 : 3≤P := by
    have hp2 := hP.two_le
    by_contra hn
    have hP2 : P=2 := by omega
    rw [hP2] at hPN
    have hz := Nat.mod_eq_zero_of_dvd hPN
    omega
   have hsP : sigma 1 P=P+1 := by
    rw [←pow_one P,sigma_one_apply_prime_pow hP]
    simp [Finset.sum_range_succ,add_comm]
   have hsNA : sigma 1 N=(P+1)*sigma 1 A := by
    rw [hNA',isMultiplicative_sigma.map_mul_of_coprime hc,hsP]
   have hb : 2*A*P=1*(P+1)*sigma 1 A := by
    rw [hsNA,hNA'] at hsig
    nlinarith only [hsig]
   have hout := prime_multiplier_transfer C A P 2 1 habc hA hAOdd hAs hP (by omega) (by omega) (by omega) hb
   have hout' : P^16≤(4^5*primeTransferConstant C)*N^5 := by
    convert hout using 1 <;> rw [hNA'] <;> ring
   exact hout'.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
#print axioms odd_perfect_prime_sixteenth_bound

theorem abc1001_prime_multiplier_transfer
 (habc : MultiplierTransfer.ABC1001) : MultiplierTransfer.PrimeMultiplierTransferTarget := by
 obtain ⟨C,hC,hyp⟩ := habc
 have habcAt : MultiplierTransferRadical.ABC1001At C := by
  intro a b ha hb hc
  exact hyp a b (a+b) ha hb rfl hc
 refine ⟨primeTransferConstant C,prime_transfer_constant_positive C,?_⟩
 intro m x U D P hm hmOdd hmSquare hx hxOdd hU hD hcop hbal hP hdiv hUP
 have hb : U*m*x=D*(x+1)*sigma 1 m := by nlinarith only [hbal]
 exact global_prime_multiplier_transfer C m x U D P habcAt hm hmOdd hmSquare hx hP hU hD hUP hdiv hb
#print axioms abc1001_prime_multiplier_transfer

theorem conditional_odd_perfect_five_sixteenths (habc : MultiplierTransfer.ABC1001) :
 ∃K : ℕ, 0<K ∧ ∀N : ℕ, 0<N → N%2=1 → Nat.Perfect N →
 ∀P : ℕ, P.Prime → P∣N → P^16≤K*N^5 := by
 obtain ⟨C,hC,hyp⟩ := habc
 have habcAt : MultiplierTransferRadical.ABC1001At C := by
  intro a b ha hb hc
  exact hyp a b (a+b) ha hb rfl hc
 refine ⟨oddPerfectTransferConstant C,?_,?_⟩
 · unfold oddPerfectTransferConstant
   omega
 · intro N hN hOdd hPerfect P hP hPN
   exact odd_perfect_prime_sixteenth_bound C N P habcAt hN hOdd hPerfect hP hPN
#print axioms conditional_odd_perfect_five_sixteenths
end MultiplierTransferGlobal

end
