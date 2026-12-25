module

public import OddPerfectPalomar.UniversalDigraphEngine

@[expose] public section

/-!
Finite deductions used in the manuscript. The hypotheses name the counting
and balance steps supplied by the arithmetic arguments in the text.
-/

namespace OddPerfect.Paper.Manuscript

/-- In the independent-set proof, every regular leaf also uses an endpoint
of a reciprocal edge at a branch. Count these L additional incidences. -/
theorem independent_set_count {k c r s B L e x T X U : ℕ}
    (hEuler : k + c = s + r + 1)
    (hpartition : k = X + U)
    (hX : X = B + L + e + x + T)
    (hQ : e + x ≤ 1)
    (hbranches : B + 2 ≤ 2*c + L + e)
    (hinc : L + T + e + L ≤ 2*r)
    (hindependent : 2*U ≤ s) :
    k + 3 ≤ 5*c + 3*r ∧ 6*k ≤ 5*s + 8*r + 2 := by
  omega

/-- The input is a bound on all suppressed interiors, including those
whose two ends coincide. Neither path classification is assumed by default. -/
theorem contraction_count {k c e x z B L V M D : ℕ}
    (hQ : e + x ≤ 1) (hz : z ≤ 1)
    (hB : B + 2 ≤ 2*c + e) (hL : L + 2 ≤ 2*c + e)
    (hV : V = B + L + e + x + z)
    (hEuler : M + D + 1 = V + c)
    (hdirect : L + e + z ≤ D)
    (hinterior : k ≤ V + 10*M) :
    V + 2 ≤ 4*c + 2*e ∧ M + 2 ≤ 3*c ∧ k + 22 ≤ 34*c + 2*e := by
  omega

/-- Integer comparison after the large-exponent radical estimate. -/
theorem supplier_exponent_margin {a t : ℕ} (ha : 6 ≤ a) :
    1001*(a + 5*t) + 5*4006 ≤ 5*(999*a + 1003*t) := by
  omega

/-- Iterate a lower bound only over the range where it is available. -/
theorem finite_growth {E : ℕ → ℚ} {rate b : ℚ} (n : ℕ)
    (hrate : 1 < rate)
    (hstep : ∀ j < n, rate * E j - b ≤ E (j+1)) :
    rate^n * ((rate - 1) * E 0 - b) ≤ (rate - 1) * E n - b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have h₁ := mul_le_mul_of_nonneg_left prev (show 0 ≤ rate by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (hstep n (Nat.lt_succ_self n))
      (show 0 ≤ rate - 1 by linarith)
    rw [pow_succ]
    linarith only [h₁, h₂]

open OddPerfect.Paper.Digraph

/-- A missing loop must not contribute the positive excess at vertex 1. -/
theorem absent_edge_regression :
    let e : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 2 else 0
    let h : Fin 2 → ℚ := fun u => if u = 0 then 3 else 4
    E_rec e h 2 1 = 1 ∧ E_rec_bdy e h (fun _ => 0) 2 1 = 1 := by
  norm_num [E_rec, E_rec_bdy, Fin.sum_univ_two, max_def]

end OddPerfect.Paper.Manuscript

end
