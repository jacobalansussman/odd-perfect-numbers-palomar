module

public import OddPerfectPalomar

@[expose] public section

open scoped BigOperators

namespace OddPerfect.Palomar

theorem odd_perfect_five_sixteenths_from_explicit_abc {cutoff : ℝ → ℕ}
    (hcut : ∀ δ : ℝ, 0 < δ → 0 < cutoff δ)
    (habc : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → N % 2 = 1 → Nat.Perfect N →
      ∀ P : ℕ, P.Prime → P ∣ N → P ^ 16 ≤ K * N ^ 5 :=
  OddPerfect.Paper.V79Bridge.odd_perfect_five_sixteenths_from_openai_abc ⟨hcut, habc⟩

theorem bsplit24_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h24 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4) :
    4 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card :=
  OddPerfect.Paper.BSplitAdapter.bsplit24_literal_nat_perfect hperf hodd h24

theorem bsplit246_literal_nat_perfect {N : ℕ} (hperf : Nat.Perfect N) (hodd : Odd N)
    (h246 : ∀ p ∈ N.primeFactors, Even (N.factorization p) →
      N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 6) :
    3 ≤ (N.primeFactors.filter fun p =>
      Even (N.factorization p) ∧
        ¬ Nat.Prime (∑ i ∈ Finset.range (N.factorization p + 1), p ^ i)).card :=
  OddPerfect.Paper.BSplitAdapter.bsplit246_literal_nat_perfect hperf hodd h246

theorem prime_graph_page6_j1_impossible {v z t b n_b r : ℕ}
    (hv : 5 ≤ v) (hz : 3 ≤ z) (htP : Nat.Prime t)
    (hGv : ∑ i ∈ Finset.range v, z ^ i = v * t)
    (hSt : (t ^ 2 : ℤ) ∣ (z : ℤ) * (b : ℤ) ^ r - (1 + (t : ℤ)))
    (hvb : v ∣ n_b)
    (hb : (t ^ 2 : ℤ) ∣ (b : ℤ) ^ n_b - 1)
    (hndvd : ¬ t ∣ n_b) : False :=
  OddPerfect.Paper.PrimeGraphPatch.prime_graph_page6_j1_impossible
    hv hz htP hGv hSt hvb hb hndvd

theorem lr_predecessor_obstruction {w n L b D : ℕ} {Z x C : ℤ}
    (hw : Nat.Prime w) (hn : ¬ w ∣ n)
    (hZ : (w : ℤ) ^ 2 ∣ Z ^ n - 1)
    (hx : x ^ L = 1 + C * (w : ℤ))
    (hS : (w : ℤ) ^ 2 ∣ Z * x ^ b - (1 + (w : ℤ)))
    (hD : (D : ℤ) = (b : ℤ) * C - (L : ℤ))
    (hpos : 0 < D) (hsmall : D < w) : False :=
  OddPerfect.Paper.PrimeGraphPatch.lr_predecessor_obstruction
    hw hn hZ hx hS hD hpos hsmall

theorem pade1_poly_dvd_cube (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 3 ∣
      (((d : Polynomial ℤ) + 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 2) * Polynomial.X - 2 * (d : Polynomial ℤ)) ^ d :=
  OddPerfect.Paper.PrimeGraphPatch.pade1_poly_dvd_cube d hd

theorem pade2_poly_dvd_fifth (d : ℕ) (hd : 1 ≤ d) :
    (Polynomial.X : Polynomial ℤ) ^ 5 ∣
      (((d : Polynomial ℤ) + 1) * ((d : Polynomial ℤ) + 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) + 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d -
      (1 - Polynomial.X) ^ 2 * (((d : Polynomial ℤ) - 1) * ((d : Polynomial ℤ) - 2) * Polynomial.X ^ 2
        - 6 * (d : Polynomial ℤ) * ((d : Polynomial ℤ) - 1) * Polynomial.X + 6 * (d : Polynomial ℤ) ^ 2) ^ d :=
  OddPerfect.Paper.PrimeGraphPatch.pade2_poly_dvd_fifth d hd

theorem independent_set_count {k c r s B L e x T X U : ℕ}
    (hEuler : k + c = s + r + 1)
    (hpartition : k = X + U)
    (hX : X = B + L + e + x + T)
    (hQ : e + x ≤ 1)
    (hbranches : B + 2 ≤ 2 * c + L + e)
    (hinc : L + T + e + L ≤ 2 * r)
    (hindependent : 2 * U ≤ s) :
    k + 3 ≤ 5 * c + 3 * r ∧ 6 * k ≤ 5 * s + 8 * r + 2 :=
  OddPerfect.Paper.Manuscript.independent_set_count
    hEuler hpartition hX hQ hbranches hinc hindependent

theorem contraction_count {k c e x z B L V M D : ℕ}
    (hQ : e + x ≤ 1) (hz : z ≤ 1)
    (hB : B + 2 ≤ 2 * c + e) (hL : L + 2 ≤ 2 * c + e)
    (hV : V = B + L + e + x + z)
    (hEuler : M + D + 1 = V + c)
    (hdirect : L + e + z ≤ D)
    (hinterior : k ≤ V + 10 * M) :
    V + 2 ≤ 4 * c + 2 * e ∧ M + 2 ≤ 3 * c ∧ k + 22 ≤ 34 * c + 2 * e :=
  OddPerfect.Paper.Manuscript.contraction_count
    hQ hz hB hL hV hEuler hdirect hinterior

end OddPerfect.Palomar

end
