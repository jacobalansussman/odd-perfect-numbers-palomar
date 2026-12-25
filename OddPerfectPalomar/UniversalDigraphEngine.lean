module

public import Mathlib.Tactic

@[expose] public section

/-!
# Finite weighted digraphs

The cut lemma concerns the sign of the flux difference. The integer cut
argument in the paper is additionally needed for strong connectivity.
The growth lemmas require the stated bounds on the iterates. Both recurrences
sum over the support of the edge multiplicities.
-/

open scoped BigOperators

namespace OddPerfect.Paper.Digraph

/-! ## Elementary Self-Contained Helper -/

private lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (c x : ι → ℚ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * x i) ^ 2 ≤ (∑ i ∈ s, c i) * (∑ i ∈ s, c i * (x i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      have := hc i hi; have := hc j hj; positivity
  have hid : ∑ i ∈ s, ∑ j ∈ s, c i * c j * (x i - x j) ^ 2 =
      2 * ((∑ i ∈ s, c i) * (∑ i ∈ s, c i * (x i) ^ 2) - (∑ i ∈ s, c i * x i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, c i * c j * (x i - x j) ^ 2 =
        c i * (x i) ^ 2 * (∑ j ∈ s, c j) - 2 * (c i * x i) * (∑ j ∈ s, c j * x j) +
        c i * (∑ j ∈ s, c j * (x j) ^ 2) := fun i _ => by
      simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  linarith only [hnn, hid]

/-! ## 1. Theorem B-SCC: Universal Cut-Flux Positivity & Strong Connectivity -/

theorem opn_graph_cut_positive {V : Type*} [Fintype V] [DecidableEq V]
    (Q : V) (w : V → V → ℚ) (d : V → ℕ) (h ε : V → ℚ)
    (hout : ∀ u, u ≠ Q → ∑ v : V, w u v = (d u : ℚ) * h u + ε u)
    (hin : ∀ v, v ≠ Q → ∑ u : V, w u v = (d v : ℚ) * h v)
    (hε : ∀ u, u ≠ Q → 0 < ε u)
    (W : Finset V) (hWne : W.Nonempty) (hQ : Q ∉ W) :
    (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) - (∑ u ∈ Wᶜ, ∑ v ∈ W, w u v) = ∑ u ∈ W, ε u ∧
      0 < ∑ u ∈ W, ε u := by
  have h1 : ∑ u ∈ W, ∑ v : V, w u v = (∑ u ∈ W, (d u : ℚ) * h u) + ∑ u ∈ W, ε u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu => hout u (fun hEq => hQ (hEq ▸ hu))
  have h2 : ∑ v ∈ W, ∑ u : V, w u v = ∑ v ∈ W, (d v : ℚ) * h v :=
    Finset.sum_congr rfl fun v hv => hin v (fun hEq => hQ (hEq ▸ hv))
  have hsplit1 : ∑ u ∈ W, ∑ v : V, w u v =
      (∑ u ∈ W, ∑ v ∈ W, w u v) + ∑ u ∈ W, ∑ v ∈ Wᶜ, w u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl W (w u)).symm
  have hsplit2 : ∑ v ∈ W, ∑ u : V, w u v =
      (∑ u ∈ W, ∑ v ∈ W, w u v) + ∑ u ∈ Wᶜ, ∑ v ∈ W, w u v := by
    have hs : ∑ v ∈ W, ∑ u : V, w u v =
        (∑ v ∈ W, ∑ u ∈ W, w u v) + ∑ v ∈ W, ∑ u ∈ Wᶜ, w u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl W (fun u => w u v)).symm
    rw [hs, Finset.sum_comm (s := W) (t := W), Finset.sum_comm (s := W) (t := Wᶜ)]
  exact ⟨by linarith only [h1, h2, hsplit1, hsplit2],
    Finset.sum_pos (fun u hu => hε u (fun hEq => hQ (hEq ▸ hu))) hWne⟩

/-! ## 2. Theorem B-COLLAPSE: 3-Line Universal Tree-to-Subgraph Collapse Lemma -/

def F_plus {V : Type*} [DecidableEq V] (w : V → V → ℚ) (h q_out : V → ℚ) (S : Finset V) : ℚ :=
  (∑ u ∈ S, ∑ v ∈ S, w u v) + (∑ v ∈ S, q_out v) - ∑ v ∈ S, h v

def F_tree_plus {V : Type*} [Fintype V] (w : V → V → ℚ) (h q_out : V → ℚ)
    (m_v : V → ℕ) (m_e : V → V → ℕ) : ℚ :=
  (∑ u : V, ∑ v : V, (m_e u v : ℚ) * w u v) +
    (∑ v : V, (m_v v : ℚ) * q_out v) - ∑ v : V, (m_v v : ℚ) * h v

theorem tree_to_subgraph_collapse {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (h q_out : V → ℚ) (m_v : V → ℕ) (m_e : V → V → ℕ)
    (hw : ∀ u v, 0 ≤ w u v) (hh : ∀ v, 0 < h v)
    (hme : ∀ u v, m_e u v ≤ min (m_v u) (m_v v))
    (hpos : 0 < F_tree_plus w h q_out m_v m_e) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ ∑ v : V, m_v v ∧
      F_tree_plus w h q_out m_v m_e * (∑ v ∈ S, h v) ≤
        F_plus w h q_out S * ∑ v : V, (m_v v : ℚ) * h v := by
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : F_tree_plus w h q_out m_v m_e = 0 := by simp [F_tree_plus, hempty]
    linarith only [hpos, h0]
  obtain ⟨vM, _, hvM⟩ := Finset.exists_max_image Finset.univ m_v hneV
  set M := m_v vM
  set S : ℕ → Finset V := fun j => Finset.univ.filter (fun v => j < m_v v)
  have hm_le : ∀ v : V, m_v v ≤ M := fun v => hvM v (Finset.mem_univ v)
  have hcard_range : ∀ n ≤ M, ((Finset.range M).filter (fun j => j < n)).card = n := fun n hn => by
    have : (Finset.range M).filter (fun j => j < n) = Finset.range n := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have hsum_v : ∀ g : V → ℚ, ∑ j ∈ Finset.range M, ∑ v ∈ S j, g v = ∑ v : V, (m_v v : ℚ) * g v := by
    intro g
    have hs : ∀ j ∈ Finset.range M, ∑ v ∈ S j, g v = ∑ v : V, if j < m_v v then g v else 0 :=
      fun j _ => by simp [S, Finset.sum_filter]
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_range (m_v v) (hm_le v)]
  have hsum_e : ∑ j ∈ Finset.range M, ∑ u ∈ S j, ∑ v ∈ S j, w u v =
      ∑ u : V, ∑ v : V, ((min (m_v u) (m_v v) : ℕ) : ℚ) * w u v := by
    have hs : ∀ j ∈ Finset.range M, ∑ u ∈ S j, ∑ v ∈ S j, w u v =
        ∑ u : V, ∑ v : V, if j < min (m_v u) (m_v v) then w u v else 0 := fun j _ => by
      simp only [S, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by by_cases hu : j < m_v u <;> simp [hu, lt_min_iff]
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcard_range _ (le_trans (min_le_left _ _) (hm_le u))]
  have hsum_F : F_tree_plus w h q_out m_v m_e ≤ ∑ j ∈ Finset.range M, F_plus w h q_out (S j) := by
    simp only [F_plus, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_v, hsum_e, F_tree_plus]
    have hle : ∑ u : V, ∑ v : V, (m_e u v : ℚ) * w u v ≤
        ∑ u : V, ∑ v : V, ((min (m_v u) (m_v v) : ℕ) : ℚ) * w u v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hme u v)) (hw u v)
    linarith only [hle]
  have hMpos : 0 < M := by
    by_contra hM0
    have hm0 : ∀ v : V, m_v v = 0 := fun v => by have := hm_le v; omega
    have hme0 : ∀ u v : V, m_e u v = 0 := fun u v => by have := hme u v; rw [hm0 u] at this; omega
    have hF0 : F_tree_plus w h q_out m_v m_e = 0 := by simp [F_tree_plus, hm0, hme0]
    linarith only [hpos, hF0]
  have hhtree_pos : 0 < ∑ v : V, (m_v v : ℚ) * h v :=
    Finset.sum_pos' (fun v _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hh v)))
      ⟨vM, Finset.mem_univ vM, mul_pos (Nat.cast_pos.mpr hMpos) (hh vM)⟩
  set HT := ∑ v : V, (m_v v : ℚ) * h v
  set FT := F_tree_plus w h q_out m_v m_e
  change FT ≤ _ at hsum_F
  have hsum_diff : 0 ≤ ∑ j ∈ Finset.range M, (F_plus w h q_out (S j) * HT - FT * ∑ v ∈ S j, h v) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_v h]
    have hht : ∑ v : V, (m_v v : ℚ) * h v = HT := rfl
    rw [hht]
    linarith only [mul_le_mul_of_nonneg_right hsum_F (le_of_lt hhtree_pos)]
  have hrange_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hMpos⟩
  obtain ⟨j, hj, hj_ge⟩ : ∃ j ∈ Finset.range M, 0 ≤ F_plus w h q_out (S j) * HT - FT * ∑ v ∈ S j, h v := by
    by_contra hall; push_neg at hall
    have hneg : 0 < ∑ j ∈ Finset.range M, -(F_plus w h q_out (S j) * HT - FT * ∑ v ∈ S j, h v) :=
      Finset.sum_pos (fun j hj => by linarith only [hall j hj]) hrange_ne
    rw [Finset.sum_neg_distrib] at hneg; linarith only [hsum_diff, hneg]
  refine ⟨S j, ⟨vM, Finset.mem_filter.mpr ⟨Finset.mem_univ vM, Finset.mem_range.mp hj⟩⟩, ?_,
    by linarith only [hj_ge]⟩
  calc (S j).card = ∑ _v ∈ S j, 1 := by simp
    _ ≤ ∑ v ∈ S j, m_v v := Finset.sum_le_sum fun v hv => by
        have := (Finset.mem_filter.mp hv).2; omega
    _ ≤ ∑ v : V, m_v v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-! ## 3. Theorem B-DIR-CHEEGER: Purely Algebraic Directed-Cheeger Stationary Q-Harvesting -/

private lemma cut_level_bound {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (q_out f : V → ℚ) (hw : ∀ u v, 0 ≤ w u v)
    (hstat : ∀ v, ∑ u : V, w u v * f u = (∑ x : V, w v x) * f v)
    (hflux : ∀ W : Finset V, (∑ u ∈ Wᶜ, ∑ v ∈ W, w u v) - (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) ≤ ∑ u ∈ W, q_out u)
    {t : ℚ} (ht : 0 ≤ t) :
    let Wt := Finset.univ.filter (fun v => t < f v)
    ∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v * (f u - t) ≤ t * ∑ u ∈ Wt, q_out u := by
  intro Wt
  have hbal : ∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v * f u = ∑ u ∈ Wtᶜ, ∑ v ∈ Wt, w u v * f u := by
    have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Wt) => hstat v
    have hL : ∑ v ∈ Wt, ∑ u : V, w u v * f u =
        (∑ u ∈ Wt, ∑ v ∈ Wt, w u v * f u) + ∑ u ∈ Wtᶜ, ∑ v ∈ Wt, w u v * f u := by
      have hs : ∑ v ∈ Wt, ∑ u : V, w u v * f u =
          (∑ v ∈ Wt, ∑ u ∈ Wt, w u v * f u) + ∑ v ∈ Wt, ∑ u ∈ Wtᶜ, w u v * f u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl Wt (fun u => w u v * f u)).symm
      rw [hs, Finset.sum_comm (s := Wt) (t := Wt), Finset.sum_comm (s := Wt) (t := Wtᶜ)]
    have hR : ∑ v ∈ Wt, (∑ x : V, w v x) * f v =
        (∑ u ∈ Wt, ∑ v ∈ Wt, w u v * f u) + ∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v * f u := by
      simp_rw [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl Wt (fun x => w u x * f u)).symm
    linarith only [h1, hL, hR]
  have hsub : ∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v * (f u - t) =
      (∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v * f u) - t * ∑ u ∈ Wt, ∑ v ∈ Wtᶜ, w u v := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hle_in : ∑ u ∈ Wtᶜ, ∑ v ∈ Wt, w u v * f u ≤ t * ∑ u ∈ Wtᶜ, ∑ v ∈ Wt, w u v := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v _ => ?_
    simp only [Wt, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left hu (hw u v)
  have hfl := mul_le_mul_of_nonneg_left (hflux Wt) ht
  rw [mul_sub] at hfl
  linarith only [hbal, hsub, hle_in, hfl]

private lemma sum_level_diff {V : Type*} [Fintype V] [DecidableEq V]
    (f g : V → ℚ) {a b : ℚ} (hab : a < b) (hnb : ∀ u : V, a < f u → b ≤ f u) :
    (∑ u : V, if a < f u then g u * (f u - a) else 0) -
      (∑ u : V, if b < f u then g u * (f u - b) else 0) =
      (b - a) * ∑ u ∈ Finset.univ.filter (fun u : V => b ≤ f u), g u := by
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hbu : b ≤ f u
  · have hau : a < f u := lt_of_lt_of_le hab hbu
    by_cases hbt : b < f u
    · simp only [hau, hbt, hbu, ↓reduceIte]; ring
    · have hfb : f u = b := le_antisymm (le_of_not_gt hbt) hbu
      simp only [hfb, hab, lt_irrefl, le_refl, ↓reduceIte]; ring
  · have hna : ¬ a < f u := fun h => hbu (hnb u h)
    have hnb' : ¬ b < f u := fun h => hbu (le_of_lt h)
    simp [hna, hnb', hbu]

private lemma level_step_qv {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (f : V → ℚ) (hw : ∀ u v, 0 ≤ w u v)
    {a b : ℚ} (ha_pos : 0 < a) (hab : a < b) (hnb : ∀ u : V, a < f u → b ≤ f u) :
    let t := (a + b) / 2
    (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then w u v * (f u - max a (f v)) ^ 2 / (2 * f u) else 0) -
      (∑ u : V, ∑ v : V, if b < f u ∧ f v < f u then w u v * (f u - max b (f v)) ^ 2 / (2 * f u) else 0) ≤
      (b - a) / t * ∑ u ∈ Finset.univ.filter (fun u => b ≤ f u),
        ∑ v ∈ Finset.univ.filter (fun v => f v ≤ a), w u v * (f u - t) := by
  intro t
  have ht_eq : t = (a + b) / 2 := rfl
  have ht_pos : 0 < t := by linarith only [ha_pos, hab, ht_eq]
  rw [Finset.mul_sum]; simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hbu : b ≤ f u
  · have hau : a < f u := lt_of_lt_of_le hab hbu
    rw [if_pos hbu, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases hva : f v ≤ a
    · have hvu : f v < f u := lt_of_le_of_lt hva hau
      have hma : max a (f v) = a := max_eq_left hva
      have hmb : max b (f v) = b := max_eq_left (le_of_lt (lt_of_le_of_lt hva hab))
      have htfu : t ≤ f u := by linarith only [hbu, hab, ht_eq]
      have hle := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht_pos htfu)
        (mul_nonneg (by linarith only [hab] : 0 ≤ b - a)
          (mul_nonneg (hw u v) (by linarith only [htfu] : 0 ≤ f u - t)))
      have h2 : (b - a) / t * (w u v * (f u - t)) = (b - a) * (w u v * (f u - t)) * (1 / t) := by
        simp only [div_eq_mul_inv, one_div]; ring
      by_cases hbt : b < f u
      · simp only [hau, hbt, hva, hvu, and_self, hma, hmb, ↓reduceIte]
        have h1 : w u v * (f u - a) ^ 2 / (2 * f u) - w u v * (f u - b) ^ 2 / (2 * f u) =
            (b - a) * (w u v * (f u - t)) * (1 / f u) := by
          simp only [div_eq_mul_inv, mul_inv, one_div, ht_eq]; ring
        linarith only [hle, h1, h2]
      · have hfb : f u = b := le_antisymm (le_of_not_gt hbt) hbu
        simp only [hau, hbt, hva, hvu, and_self, false_and, hma, ↓reduceIte, sub_zero]
        have h1 : w u v * (f u - a) ^ 2 / (2 * f u) =
            (b - a) * (w u v * (f u - t)) * (1 / f u) := by
          rw [hfb]; simp only [div_eq_mul_inv, mul_inv, one_div, ht_eq]; ring
        linarith only [hle, h1, h2]
    · have hbv : b ≤ f v := hnb v (lt_of_not_ge hva)
      have hma : max a (f v) = f v := max_eq_right (le_trans (le_of_lt hab) hbv)
      have hmb : max b (f v) = f v := max_eq_right hbv
      rw [if_neg hva]
      by_cases hbt : b < f u
      · simp [hau, hbt, hma, hmb]
      · have hfb : f u = b := le_antisymm (le_of_not_gt hbt) hbu
        have hnvu : ¬ f v < f u := by linarith only [hbv, hfb]
        simp [hau, hbt, hnvu]
  · have hna : ¬ a < f u := fun h => hbu (hnb u h)
    have hnb' : ¬ b < f u := fun h => hbu (le_of_lt h)
    simp [hna, hnb', hbu]

private lemma level_step_cond {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (f : V → ℚ) {a b : ℚ} (hab : a < b) (hnb : ∀ u : V, a < f u → b ≤ f u) :
    (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then w u v * (f u - max a (f v)) else 0) -
      (∑ u : V, ∑ v : V, if b < f u ∧ f v < f u then w u v * (f u - max b (f v)) else 0) =
      (b - a) * ∑ u ∈ Finset.univ.filter (fun u => b ≤ f u),
        ∑ v ∈ Finset.univ.filter (fun v => f v ≤ a), w u v := by
  rw [Finset.mul_sum]; simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hbu : b ≤ f u
  · have hau : a < f u := lt_of_lt_of_le hab hbu
    rw [if_pos hbu, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hva : f v ≤ a
    · have hvu : f v < f u := lt_of_le_of_lt hva hau
      have hma : max a (f v) = a := max_eq_left hva
      have hmb : max b (f v) = b := max_eq_left (le_of_lt (lt_of_le_of_lt hva hab))
      by_cases hbt : b < f u
      · simp only [hau, hbt, hva, hvu, and_self, hma, hmb, ↓reduceIte]; ring
      · have hfb : f u = b := le_antisymm (le_of_not_gt hbt) hbu
        simp only [hau, hbt, hva, hvu, and_self, false_and, hma, ↓reduceIte, sub_zero]
        rw [hfb]; ring
    · have hbv : b ≤ f v := hnb v (lt_of_not_ge hva)
      have hma : max a (f v) = f v := max_eq_right (le_trans (le_of_lt hab) hbv)
      have hmb : max b (f v) = f v := max_eq_right hbv
      rw [if_neg hva]
      by_cases hbt : b < f u
      · simp [hau, hbt, hma, hmb]
      · have hfb : f u = b := le_antisymm (le_of_not_gt hbt) hbu
        have hnvu : ¬ f v < f u := by linarith only [hbv, hfb]
        simp [hau, hbt, hnvu]
  · have hna : ¬ a < f u := fun h => hbu (hnb u h)
    have hnb' : ¬ b < f u := fun h => hbu (le_of_lt h)
    simp [hna, hnb', hbu]

private lemma level_ind_both {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (q_out f : V → ℚ) (Φ_star : ℚ) (hw : ∀ u v, 0 ≤ w u v)
    (hstat : ∀ v, ∑ u : V, w u v * f u = (∑ x : V, w v x) * f v)
    (hflux : ∀ W : Finset V, (∑ u ∈ Wᶜ, ∑ v ∈ W, w u v) - (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) ≤ ∑ u ∈ W, q_out u)
    (hΦ : ∀ W : Finset V, W.Nonempty →
      Φ_star * (∑ u ∈ W, ((∑ x : V, w u x) + q_out u)) ≤ (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) + ∑ u ∈ W, q_out u) :
    ∀ (n : ℕ) (a : ℚ), (Finset.univ.filter (fun u : V => a < f u)).card = n → 0 < a →
      (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then
          w u v * (f u - max a (f v)) ^ 2 / (2 * f u) else 0) ≤
        (∑ u : V, if a < f u then q_out u * (f u - a) else 0) ∧
      Φ_star * (∑ u : V, if a < f u then ((∑ x : V, w u x) + q_out u) * (f u - a) else 0) ≤
        (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then w u v * (f u - max a (f v)) else 0) +
        (∑ u : V, if a < f u then q_out u * (f u - a) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hn ha_pos
    set S := Finset.univ.filter (fun u : V => a < f u)
    by_cases hS : S.Nonempty
    · obtain ⟨ub0, hub0_mem, hub0_min⟩ := Finset.exists_min_image S f hS
      set b := f ub0
      have hab : a < b := (Finset.mem_filter.mp hub0_mem).2
      have hnb : ∀ u : V, a < f u → b ≤ f u := fun u hu =>
        hub0_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      have hSb_lt : (Finset.univ.filter (fun u : V => b < f u)).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_trans hab (Finset.mem_filter.mp hu).2⟩).mpr
          ⟨ub0, hub0_mem, by simp [b]⟩)
      obtain ⟨ih_qv, ih_c⟩ := ih _ hSb_lt b rfl (lt_trans ha_pos hab)
      have hWb_ne : (Finset.univ.filter (fun u : V => b ≤ f u)).Nonempty :=
        ⟨ub0, Finset.mem_filter.mpr ⟨Finset.mem_univ ub0, le_rfl⟩⟩
      have hWbc : (Finset.univ.filter (fun u : V => b ≤ f u))ᶜ =
          Finset.univ.filter (fun v : V => f v ≤ a) := by
        ext v; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact ⟨fun hlt => not_lt.mp fun hgt => not_le.mpr hlt (hnb v hgt), fun hva => lt_of_le_of_lt hva hab⟩
      have hq_diff := sum_level_diff f q_out hab hnb
      constructor
      · set t := (a + b) / 2
        have ht_eq : t = (a + b) / 2 := rfl
        have ht_pos : 0 < t := by linarith only [ha_pos, hab, ht_eq]
        have hWb : Finset.univ.filter (fun u : V => t < f u) = Finset.univ.filter (fun u : V => b ≤ f u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun htu => hnb u (by linarith only [htu, hab, ht_eq]), fun hbu => by linarith only [hbu, hab, ht_eq]⟩
        have hcb := cut_level_bound w q_out f hw hstat hflux (le_of_lt ht_pos)
        dsimp only at hcb; rw [hWb, hWbc] at hcb
        have hmul := mul_le_mul_of_nonneg_left hcb (le_of_lt (div_pos (by linarith only [hab] : 0 < b - a) ht_pos))
        have hrhs : (b - a) / t * (t * ∑ u ∈ Finset.univ.filter (fun u => b ≤ f u), q_out u) =
            (b - a) * ∑ u ∈ Finset.univ.filter (fun u => b ≤ f u), q_out u := by
          rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt ht_pos)]
        have hlhs := level_step_qv w f hw ha_pos hab hnb
        dsimp only at hlhs
        rw [ht_eq] at hmul hrhs
        linarith only [ih_qv, hq_diff, hmul, hrhs, hlhs]
      · have hφ := mul_le_mul_of_nonneg_left (hΦ _ hWb_ne) (by linarith only [hab] : 0 ≤ b - a)
        rw [hWbc, mul_add] at hφ
        have hπ_φ : Φ_star * (∑ u : V, if a < f u then ((∑ x : V, w u x) + q_out u) * (f u - a) else 0) -
            Φ_star * (∑ u : V, if b < f u then ((∑ x : V, w u x) + q_out u) * (f u - b) else 0) =
            (b - a) * (Φ_star * ∑ u ∈ Finset.univ.filter (fun u => b ≤ f u), ((∑ x : V, w u x) + q_out u)) := by
          rw [← mul_sub, sum_level_diff f (fun u => (∑ x : V, w u x) + q_out u) hab hnb]; ring
        have he_diff := level_step_cond w f hab hnb
        linarith only [ih_c, hφ, hπ_φ, he_diff, hq_diff]
    · have hna : ∀ u : V, ¬ a < f u := fun u hu => hS ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      simp [hna]

private lemma cs_to_cheeger {Φ_star PF E_var QF : ℚ}
    (hΦ0 : 0 ≤ Φ_star) (hΦ1 : Φ_star ≤ 1) (hπ_pos : 0 < PF)
    (hcond : Φ_star * PF ≤ E_var + QF) (hEsq : E_var ^ 2 ≤ PF * (2 * QF)) :
    (1 / 4 : ℚ) * Φ_star ^ 2 ≤ QF / PF := by
  by_contra hlt; push_neg at hlt
  have hQF_lt : QF < (1 / 4 : ℚ) * (Φ_star ^ 2 * PF) := by
    have h1 := mul_lt_mul_of_pos_right hlt hπ_pos
    rw [div_mul_cancel₀ QF (ne_of_gt hπ_pos)] at h1
    have h2 : (1 / 4 : ℚ) * Φ_star ^ 2 * PF = (1 / 4 : ℚ) * (Φ_star ^ 2 * PF) := by ring
    linarith only [h1, h2]
  have hsq : Φ_star ^ 2 * PF ≤ Φ_star * PF :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hΦ0, hΦ1]) (le_of_lt hπ_pos)
  have hgap : (3 / 4 : ℚ) * (Φ_star * PF) < E_var := by linarith only [hcond, hQF_lt, hsq]
  have hnn : 0 ≤ (3 / 4 : ℚ) * (Φ_star * PF) := by positivity
  have hE_gt : (9 / 16 : ℚ) * (Φ_star * PF) ^ 2 < E_var ^ 2 := by nlinarith only [hgap, hnn]
  have h2QF_lt : PF * (2 * QF) < (1 / 2 : ℚ) * (Φ_star * PF) ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hQF_lt hπ_pos
    have h1 : PF * (2 * QF) = 2 * (PF * QF) := by ring
    have h2 : PF * ((1 / 4 : ℚ) * (Φ_star ^ 2 * PF)) = (1 / 4 : ℚ) * (Φ_star * PF) ^ 2 := by ring
    linarith only [hm, h1, h2]
  have hsq_nn : 0 ≤ (Φ_star * PF) ^ 2 := sq_nonneg _
  linarith only [hEsq, hE_gt, h2QF_lt, hsq_nn]

theorem directed_cheeger_q_harvesting {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (q_out f : V → ℚ) (Φ_star : ℚ)
    (hw : ∀ u v, 0 ≤ w u v) (hq : ∀ u, 0 ≤ q_out u) (hf : ∀ u, 0 < f u)
    (hstat : ∀ v, ∑ u : V, w u v * f u = (∑ x : V, w v x) * f v)
    (hflux : ∀ W : Finset V, (∑ u ∈ Wᶜ, ∑ v ∈ W, w u v) - (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) ≤ ∑ u ∈ W, q_out u)
    (hΦ : ∀ W : Finset V, W.Nonempty →
      Φ_star * (∑ u ∈ W, ((∑ x : V, w u x) + q_out u)) ≤ (∑ u ∈ W, ∑ v ∈ Wᶜ, w u v) + ∑ u ∈ W, q_out u)
    (hΦ0 : 0 ≤ Φ_star) (hΦ1 : Φ_star ≤ 1)
    (hπ_pos : 0 < ∑ u : V, ((∑ x : V, w u x) + q_out u) * f u) :
    let R_nu := (∑ u : V, q_out u * f u) / (∑ u : V, ((∑ x : V, w u x) + q_out u) * f u)
    (∑ u : V, ∑ v : V, if f v < f u then w u v * (f u - f v) ^ 2 / (2 * f u) else 0) ≤
      ∑ u : V, q_out u * f u ∧ (1 / 4 : ℚ) * Φ_star ^ 2 ≤ R_nu := by
  intro R_nu
  set π_tilde : V → ℚ := fun u => (∑ x : V, w u x) + q_out u
  set E_var := ∑ u : V, ∑ v : V, if f v < f u then w u v * (f u - f v) else 0
  set QF := ∑ u : V, q_out u * f u
  set PF := ∑ u : V, π_tilde u * f u
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : PF = 0 := by simp [PF, hempty]
    linarith only [hπ_pos, h0]
  obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image Finset.univ f hneV
  set a := f u0
  have ha_pos : 0 < a := hf u0
  have ha_le : ∀ u : V, a ≤ f u := fun u => hu0_min u (Finset.mem_univ u)
  obtain ⟨hqv_a, hc_a⟩ := level_ind_both w q_out f Φ_star hw hstat hflux hΦ _ a rfl ha_pos
  have hqv : (∑ u : V, ∑ v : V, if f v < f u then w u v * (f u - f v) ^ 2 / (2 * f u) else 0) ≤ QF := by
    have h1 : (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then w u v * (f u - max a (f v)) ^ 2 / (2 * f u) else 0) =
        ∑ u : V, ∑ v : V, if f v < f u then w u v * (f u - f v) ^ 2 / (2 * f u) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        have hmv : max a (f v) = f v := max_eq_right (ha_le v)
        by_cases hvu : f v < f u
        · simp [lt_of_le_of_lt (ha_le v) hvu, hvu, hmv]
        · simp [hvu]
    have h2 : (∑ u : V, if a < f u then q_out u * (f u - a) else 0) ≤ QF :=
      Finset.sum_le_sum fun u _ => by
        have hqu := hq u; have hfu := hf u
        by_cases hau : a < f u <;> simp only [hau, ↓reduceIte] <;> nlinarith only [hqu, ha_pos, hfu]
    linarith only [hqv_a, h1, h2]
  have hcond : Φ_star * PF ≤ E_var + QF := by
    have hbase := mul_le_mul_of_nonneg_left (hΦ Finset.univ hneV) (le_of_lt ha_pos)
    simp only [Finset.compl_univ, Finset.sum_empty, Finset.sum_const_zero, zero_add] at hbase
    change a * (Φ_star * ∑ u : V, π_tilde u) ≤ a * ∑ u : V, q_out u at hbase
    change Φ_star * (∑ u : V, if a < f u then π_tilde u * (f u - a) else 0) ≤ _ at hc_a
    have hE_eq : (∑ u : V, ∑ v : V, if a < f u ∧ f v < f u then w u v * (f u - max a (f v)) else 0) = E_var :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        have hmv : max a (f v) = f v := max_eq_right (ha_le v)
        by_cases hvu : f v < f u
        · simp [lt_of_le_of_lt (ha_le v) hvu, hvu, hmv]
        · simp [hvu]
    have hshift : ∀ g : V → ℚ, a * (∑ u : V, g u) + (∑ u : V, if a < f u then g u * (f u - a) else 0) =
        ∑ u : V, g u * f u := fun g => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hau : a < f u
      · rw [if_pos hau]; ring
      · have hfa : f u = a := le_antisymm (le_of_not_gt hau) (ha_le u); rw [if_neg hau, hfa]; ring
    have hL3 : Φ_star * PF = a * (Φ_star * ∑ u : V, π_tilde u) +
        Φ_star * (∑ u : V, if a < f u then π_tilde u * (f u - a) else 0) := by
      dsimp only [PF]; rw [← hshift π_tilde]; ring
    linarith only [hbase, hc_a, hE_eq, hshift q_out, hL3]
  set P2 := (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)
  have hcs := weighted_cauchy_schwarz P2
    (fun p => if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0)
    (fun p => (f p.1 - f p.2) / f p.1)
    (fun p _ => by split_ifs; exact mul_nonneg (hw _ _) (le_of_lt (hf _)); exact le_rfl)
  have hcs_lhs : ∑ p ∈ P2, (if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0) * ((f p.1 - f p.2) / f p.1) = E_var := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hf u))]
    · simp
  have hcs_c : ∑ p ∈ P2, (if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0) ≤ PF := by
    rw [Finset.sum_product]; refine Finset.sum_le_sum fun u _ => ?_
    have h1 : ∑ v : V, (if f v < f u then w u v * f u else 0) ≤ ∑ v : V, w u v * f u :=
      Finset.sum_le_sum fun v _ => by split_ifs; exact le_rfl; exact mul_nonneg (hw u v) (le_of_lt (hf u))
    have h2 : ∑ v : V, w u v * f u = (∑ v : V, w u v) * f u := by rw [Finset.sum_mul]
    have h3 : 0 ≤ q_out u * f u := mul_nonneg (hq u) (le_of_lt (hf u))
    dsimp only [π_tilde]; linarith only [h1, h2, h3]
  have hcs_x2 : ∑ p ∈ P2, (if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0) * ((f p.1 - f p.2) / f p.1) ^ 2 ≤ 2 * QF := by
    have heq : ∑ p ∈ P2, (if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0) * ((f p.1 - f p.2) / f p.1) ^ 2 =
        2 * ∑ u : V, ∑ v : V, if f v < f u then w u v * (f u - f v) ^ 2 / (2 * f u) else 0 := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        have hfu := ne_of_gt (hf u)
        split_ifs
        · calc (w u v * f u) * ((f u - f v) / f u) ^ 2
              = w u v * (f u - f v) ^ 2 / f u := by
                rw [div_pow, sq (f u), mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hfu, ← mul_div_assoc]
            _ = 2 * (w u v * (f u - f v) ^ 2 / (2 * f u)) := by
                rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
        · simp
    rw [heq]; linarith only [hqv]
  have hcs_x2_nn : 0 ≤ ∑ p ∈ P2, (if f p.2 < f p.1 then w p.1 p.2 * f p.1 else 0) * ((f p.1 - f p.2) / f p.1) ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by split_ifs; exact mul_nonneg (hw _ _) (le_of_lt (hf _)); exact le_rfl) (sq_nonneg _)
  have hEsq : E_var ^ 2 ≤ PF * (2 * QF) := by
    rw [hcs_lhs] at hcs
    calc E_var ^ 2 ≤ _ := hcs
      _ ≤ PF * _ := mul_le_mul_of_nonneg_right hcs_c hcs_x2_nn
      _ ≤ PF * (2 * QF) := mul_le_mul_of_nonneg_left hcs_x2 (le_of_lt hπ_pos)
  exact ⟨hqv, cs_to_cheeger hΦ0 hΦ1 hπ_pos hcond hEsq⟩

/-! ## 4. Theorem B-UNIV-M: Universal All-`M`-Bounded-Exponent Recursive Growth -/

def E_rec {V : Type*} [Fintype V] (e : V → V → ℕ) (h : V → ℚ) : ℕ → V → ℚ
  | 0, v => -h v
  | k + 1, v => -h v + ∑ u : V, if 0 < e u v then max 0 ((e u v : ℚ) * h v + E_rec e h k u) else 0

def g_rec {V : Type*} [Fintype V] (e : V → V → ℕ) (h : V → ℚ) (k : ℕ) (v : V) : ℚ :=
  h v + E_rec e h k v

private lemma coarea_zero {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h : V → ℚ)
    (hout : ∀ u, ∑ v : V, (e u v : ℚ) * h v = (d u : ℚ) * h u)
    (hin : ∀ v, ∑ u : V, (e u v : ℚ) = (d v : ℚ)) :
    ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) = 0 := by
  have h1 : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * h v = ∑ v : V, (d v : ℚ) * (h v) ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    have : ∑ u : V, (e u v : ℚ) * h v * h v = (∑ u : V, (e u v : ℚ)) * (h v) ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, hin v]
  have h2 : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * h u = ∑ u : V, (d u : ℚ) * (h u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hout u]; ring
  simp only [mul_sub, Finset.sum_sub_distrib]; linarith only [h1, h2]

theorem universal_M_bounded_depth1_identity {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h : V → ℚ) (hh : ∀ v, 0 < h v)
    (hout : ∀ u, ∑ v : V, (e u v : ℚ) * h v = (d u : ℚ) * h u)
    (hin : ∀ v, ∑ u : V, (e u v : ℚ) = (d v : ℚ)) :
    ∑ v : V, h v * g_rec e h 1 v =
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * |(e u v : ℚ) * h v - h u| else 0) +
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u else 0) := by
  have hco := coarea_zero e d h hout hin
  have hmax : ∀ x : ℚ, max 0 x = (1 / 2 : ℚ) * |x| + (1 / 2 : ℚ) * x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx, abs_of_nonpos hx]; ring
  have hL : ∑ v : V, h v * g_rec e h 1 v =
      ∑ u : V, ∑ v : V, if 0 < e u v then h v * max 0 ((e u v : ℚ) * h v - h u) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g_rec, E_rec, add_neg_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases he : 0 < e u v <;> simp [he, sub_eq_add_neg]
  rw [hL]
  have hexp : (∑ u : V, ∑ v : V, if 0 < e u v then h v * max 0 ((e u v : ℚ) * h v - h u) else 0) =
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * |(e u v : ℚ) * h v - h u| else 0) +
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * ((e u v : ℚ) * h v - h u) else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_congr rfl fun v _ => by
      by_cases he : 0 < e u v
      · simp only [he, ↓reduceIte, hmax]; ring
      · simp [he]
  have hlin : (∑ u : V, ∑ v : V, if 0 < e u v then h v * ((e u v : ℚ) * h v - h u) else 0) =
      (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u)) +
      ∑ u : V, ∑ v : V, if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by
      by_cases he : 0 < e u v
      · rw [if_pos he, if_pos he]; ring
      · have hz : e u v = 0 := by omega
        rw [if_neg he, if_neg he, hz]; simp
  linarith only [hexp, hlin, hco]

theorem universal_M_bounded_exp_growth {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h : V → ℚ) (d_min j : ℕ)
    (hh : ∀ v, 0 < h v) (hd : ∀ v, d_min ≤ d v)
    (hout : ∀ u, ∑ v : V, (e u v : ℚ) * h v = (d u : ℚ) * h u)
    (hin : ∀ v, ∑ u : V, (e u v : ℚ) = (d v : ℚ))
    (hcap : ∀ u, E_rec e h j u ≤ (1 / 4 : ℚ) * h u) :
    ((4 * (d_min : ℚ)) / 5) * (∑ u : V, h u * g_rec e h j u) ≤
      ∑ v : V, h v * g_rec e h (j + 1) v := by
  have hg_nn : ∀ u, 0 ≤ g_rec e h j u := fun u => by
    cases j with
    | zero => simp [g_rec, E_rec]
    | succ k =>
      simp only [g_rec, E_rec, add_neg_cancel_left]
      refine Finset.sum_nonneg fun w _ => ?_
      split
      · exact le_max_left 0 _
      · exact le_rfl
  have hg_le : ∀ u, g_rec e h j u ≤ (5 / 4 : ℚ) * h u := fun u => by
    have := hcap u; dsimp only [g_rec]; linarith only [this]
  have hstep : ∑ u : V, ∑ v : V, (if 0 < e u v then h v * ((e u v : ℚ) * h v + g_rec e h j u - h u) else 0) ≤
      ∑ v : V, h v * g_rec e h (j + 1) v := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun v _ => ?_
    simp only [g_rec, E_rec, add_neg_cancel_left, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases he0 : 0 < e u v
    · simp only [if_pos he0]
      exact mul_le_mul_of_nonneg_left (by
        have hEq : (e u v : ℚ) * h v + (h u + E_rec e h j u) - h u = (e u v : ℚ) * h v + E_rec e h j u := by ring
        rw [hEq]; exact le_max_right 0 _) (le_of_lt (hh v))
    · simp [he0]
  have hco := coarea_zero e d h hout hin
  have hdiff : ∑ u : V, ∑ v : V, (if 0 < e u v then h v * ((e u v : ℚ) * h v + g_rec e h j u - h u) else 0) -
      ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) =
      ∑ u : V, ∑ v : V, (if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u + h v * g_rec e h j u else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by
      by_cases he0 : 0 < e u v
      · rw [if_pos he0, if_pos he0]; ring
      · have hz : e u v = 0 := by omega
        rw [if_neg he0, if_neg he0, hz]; simp
  have hterm : (4 / 5 : ℚ) * (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec e h j u) ≤
      ∑ u : V, ∑ v : V, (if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u + h v * g_rec e h j u else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases he0 : 0 < e u v
    · rw [if_pos he0]
      have he1 : (1 : ℚ) ≤ (e u v : ℚ) := by exact_mod_cast (by omega : 1 ≤ e u v)
      have hgn := hg_nn u; have hgl := hg_le u
      have hinner : (4 / 5 : ℚ) * ((e u v : ℚ) * g_rec e h j u) ≤
          ((e u v : ℚ) - 1) * h u + g_rec e h j u := by
        nlinarith only [he1, hgn, hgl]
      calc (4 / 5 : ℚ) * ((e u v : ℚ) * h v * g_rec e h j u)
          = h v * ((4 / 5 : ℚ) * ((e u v : ℚ) * g_rec e h j u)) := by ring
        _ ≤ h v * (((e u v : ℚ) - 1) * h u + g_rec e h j u) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt (hh v))
        _ = ((e u v : ℚ) - 1) * h v * h u + h v * g_rec e h j u := by ring
    · have hz : e u v = 0 := by omega
      rw [if_neg he0, hz]; simp
  have hdeg : ((4 * (d_min : ℚ)) / 5) * (∑ u : V, h u * g_rec e h j u) ≤
      (4 / 5 : ℚ) * (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec e h j u) := by
    have hso : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec e h j u =
        ∑ u : V, (d u : ℚ) * (h u * g_rec e h j u) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hout u]; ring
    rw [hso, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    have hdu : (d_min : ℚ) ≤ (d u : ℚ) := Nat.cast_le.mpr (hd u)
    have hnn : 0 ≤ h u * g_rec e h j u := mul_nonneg (le_of_lt (hh u)) (hg_nn u)
    have hmul := mul_le_mul_of_nonneg_right hdu hnn
    have h1 : ((4 * (d_min : ℚ)) / 5) * (h u * g_rec e h j u) =
        (4 / 5 : ℚ) * ((d_min : ℚ) * (h u * g_rec e h j u)) := by ring
    linarith only [hmul, h1]
  linarith only [hdeg, hterm, hdiff, hco, hstep]

/-! ## Section 5: Exact Open-Subcore Boundary-Term Repair (`q_out`, `q_in`, `s_in`, `ε_u`)

Addresses the exact open-subcore boundary generalization of Section 4 (`B-UNIV-M`):
on any finite induced subcore `B` of an OPN prime-supply digraph, outgoing boundary mass
`q_out u ≥ 0`, incoming boundary mass `q_in v`, incoming excess supply `s_in v ≥ 0`, and
row-abundancy slack `ε u ≥ 0` enter the balance equations
- `hout_bdy : (∑ v, (e u v : ℚ) * h v) + q_out u = (d u : ℚ) * h u + ε u`,
- `hin_bdy  : (∑ u, (e u v : ℚ) * h v) + q_in v = (d v : ℚ) * h v`.

Miraculously, for EVERY cap parameter `η > 0` (`E_j u ≤ η * h u`), the outgoing leakage
`∑ u, h u * q_out u` cancels with nonnegative net coefficient `(h u - g_j u / (1 + η)) * q_out u ≥ 0`
in `universal_M_bounded_bdy_exp_growth`, yielding the exact open-subcore growth inequality! -/

/-- Exact open-subcore co-area identity with boundary masses `q_out`, `q_in` and abundancy slack `ε`. -/
lemma coarea_bdy {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h q_out q_in ε : V → ℚ)
    (hout : ∀ u, (∑ v : V, (e u v : ℚ) * h v) + q_out u = (d u : ℚ) * h u + ε u)
    (hin : ∀ v, (∑ u : V, (e u v : ℚ) * h v) + q_in v = (d v : ℚ) * h v) :
    ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) =
      (∑ u : V, h u * q_out u) - (∑ v : V, h v * q_in v) - (∑ u : V, h u * ε u) := by
  have h1 : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) =
      (∑ v : V, h v * (∑ u : V, (e u v : ℚ) * h v)) -
      (∑ u : V, h u * (∑ v : V, (e u v : ℚ) * h v)) := by
    have hsplit : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) =
        (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * h v) -
        (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * h u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]; congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    · exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have hL : ∑ v : V, h v * (∑ u : V, (e u v : ℚ) * h v) =
      (∑ v : V, (d v : ℚ) * h v * h v) - (∑ v : V, h v * q_in v) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by linear_combination h v * hin v
  have hR : ∑ u : V, h u * (∑ v : V, (e u v : ℚ) * h v) =
      (∑ u : V, (d u : ℚ) * h u * h u) + (∑ u : V, h u * ε u) - (∑ u : V, h u * q_out u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by linear_combination h u * hout u
  linarith only [h1, hL, hR]

/-- Recursive excess potential with open-subcore incoming boundary supply `s_in v ≥ 0`. -/
def E_rec_bdy {V : Type*} [Fintype V] (e : V → V → ℕ) (h s_in : V → ℚ) : ℕ → V → ℚ
  | 0, v => -h v
  | k + 1, v => -h v + s_in v + ∑ u : V, if 0 < e u v then max 0 ((e u v : ℚ) * h v + E_rec_bdy e h s_in k u) else 0

/-- Shifted non-negative potential `g_rec_bdy = h + E_rec_bdy` for an open subcore. -/
def g_rec_bdy {V : Type*} [Fintype V] (e : V → V → ℕ) (h s_in : V → ℚ) (k : ℕ) (v : V) : ℚ :=
  h v + E_rec_bdy e h s_in k v

/-- Exact depth-1 open-subcore energy identity with explicit boundary terms `q_out`, `q_in`, `s_in`, `ε`. -/
theorem universal_M_bounded_bdy_depth1_identity {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h q_out q_in s_in ε : V → ℚ)
    (hh : ∀ v, 0 < h v)
    (hout : ∀ u, (∑ v : V, (e u v : ℚ) * h v) + q_out u = (d u : ℚ) * h u + ε u)
    (hin : ∀ v, (∑ u : V, (e u v : ℚ) * h v) + q_in v = (d v : ℚ) * h v) :
    ∑ v : V, h v * g_rec_bdy e h s_in 1 v =
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * |(e u v : ℚ) * h v - h u| else 0) +
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u else 0) +
      (∑ v : V, h v * s_in v) +
      (1 / 2 : ℚ) * ((∑ u : V, h u * q_out u) - (∑ v : V, h v * q_in v) - (∑ u : V, h u * ε u)) := by
  have hco := coarea_bdy e d h q_out q_in ε hout hin
  have hmax : ∀ x : ℚ, max 0 x = (1 / 2 : ℚ) * |x| + (1 / 2 : ℚ) * x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx, abs_of_nonpos hx]; ring
  have hL : ∑ v : V, h v * g_rec_bdy e h s_in 1 v =
      (∑ v : V, h v * s_in v) +
      ∑ u : V, ∑ v : V, if 0 < e u v then h v * max 0 ((e u v : ℚ) * h v - h u) else 0 := by
    have hsplit : ∑ v : V, h v * g_rec_bdy e h s_in 1 v =
        (∑ v : V, h v * s_in v) +
        ∑ v : V, h v * (∑ u : V, if 0 < e u v then max 0 ((e u v : ℚ) * h v - h u) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g_rec_bdy, E_rec_bdy, sub_eq_add_neg]; ring
    rw [hsplit]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases he : 0 < e u v <;> simp [he]
  rw [hL]
  have hexp : (∑ u : V, ∑ v : V, if 0 < e u v then h v * max 0 ((e u v : ℚ) * h v - h u) else 0) =
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * |(e u v : ℚ) * h v - h u| else 0) +
      (1 / 2 : ℚ) * (∑ u : V, ∑ v : V, if 0 < e u v then h v * ((e u v : ℚ) * h v - h u) else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_congr rfl fun v _ => by
      by_cases he : 0 < e u v
      · simp only [he, ↓reduceIte, hmax]; ring
      · simp [he]
  have hlin : (∑ u : V, ∑ v : V, if 0 < e u v then h v * ((e u v : ℚ) * h v - h u) else 0) =
      (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u)) +
      ∑ u : V, ∑ v : V, if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by
      by_cases he : 0 < e u v
      · rw [if_pos he, if_pos he]; ring
      · have hz : e u v = 0 := by omega
        rw [if_neg he, if_neg he, hz]; simp
  linarith only [hexp, hlin, hco]

/-- **Repaired Open-Subcore Exponential Growth Theorem (`B-UNIV-M` Boundary Repair)**:
For ANY `η > 0`, non-negative incoming supply `s_in`, non-negative outgoing boundary mass `q_out`,
and non-negative abundancy slack `ε`, whenever `E_rec_bdy j u ≤ η * h u`:
the outgoing leakage `∑ u, h u * q_out u` cancels with nonnegative net coefficient, giving
```
((d_min : ℚ) / (1 + η)) * ∑ u, h u * g_j u + ∑ v, h v * (s_in v - q_in v) - ∑ u, h u * ε u
  ≤ ∑ v, h v * g_{j+1} v.
```
Specializes directly to closed `B-UNIV-M` (`q_out = q_in = s_in = ε = 0`, `η = 1/4`) AND to
anchored subcore thresholds `θ < (d_min - 1) / d_min` as `η → 0⁺`. -/
theorem universal_M_bounded_bdy_exp_growth {V : Type*} [Fintype V]
    (e : V → V → ℕ) (d : V → ℕ) (h q_out q_in s_in ε : V → ℚ)
    (d_min j : ℕ) (η : ℚ)
    (hη : 0 < η) (hh : ∀ v, 0 < h v) (hd : ∀ v, d_min ≤ d v)
    (hs_in : ∀ v, 0 ≤ s_in v) (hq_out : ∀ u, 0 ≤ q_out u) (hε : ∀ u, 0 ≤ ε u)
    (hout : ∀ u, (∑ v : V, (e u v : ℚ) * h v) + q_out u = (d u : ℚ) * h u + ε u)
    (hin : ∀ v, (∑ u : V, (e u v : ℚ) * h v) + q_in v = (d v : ℚ) * h v)
    (hcap : ∀ u, E_rec_bdy e h s_in j u ≤ η * h u) :
    ((d_min : ℚ) / (1 + η)) * (∑ u : V, h u * g_rec_bdy e h s_in j u) +
        (∑ v : V, h v * (s_in v - q_in v)) - (∑ u : V, h u * ε u) ≤
      ∑ v : V, h v * g_rec_bdy e h s_in (j + 1) v := by
  have h1η_pos : (0 : ℚ) < 1 + η := by linarith
  have h1η_ne : (1 + η : ℚ) ≠ 0 := ne_of_gt h1η_pos
  have hg_nn : ∀ u, 0 ≤ g_rec_bdy e h s_in j u := fun u => by
    cases j with
    | zero => simp [g_rec_bdy, E_rec_bdy]
    | succ k =>
      have hsum : 0 ≤ ∑ w : V, if 0 < e w u then
          max 0 ((e w u : ℚ) * h u + E_rec_bdy e h s_in k w) else 0 := by
        refine Finset.sum_nonneg fun w _ => ?_
        split
        · exact le_max_left 0 _
        · exact le_rfl
      have hsi := hs_in u
      dsimp only [g_rec_bdy, E_rec_bdy]; linarith
  have hg_le : ∀ u, g_rec_bdy e h s_in j u ≤ (1 + η) * h u := fun u => by
    have := hcap u; dsimp only [g_rec_bdy]; linarith
  have hstep : (∑ v : V, h v * s_in v) +
      ∑ u : V, ∑ v : V, (if 0 < e u v then h v * ((e u v : ℚ) * h v + g_rec_bdy e h s_in j u - h u) else 0) ≤
      ∑ v : V, h v * g_rec_bdy e h s_in (j + 1) v := by
    have hrhs : ∑ v : V, h v * g_rec_bdy e h s_in (j + 1) v =
        (∑ v : V, h v * s_in v) +
        ∑ v : V, h v * (∑ u : V, if 0 < e u v then max 0 ((e u v : ℚ) * h v + E_rec_bdy e h s_in j u) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [g_rec_bdy, E_rec_bdy]; ring
    rw [hrhs]; refine add_le_add le_rfl ?_
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    by_cases he0 : 0 < e u v
    · simp only [if_pos he0]
      exact mul_le_mul_of_nonneg_left (by
        have hEq : (e u v : ℚ) * h v + (h u + E_rec_bdy e h s_in j u) - h u =
            (e u v : ℚ) * h v + E_rec_bdy e h s_in j u := by ring
        dsimp only [g_rec_bdy]; rw [hEq]; exact le_max_right 0 _) (le_of_lt (hh v))
    · simp [he0]
  have hco := coarea_bdy e d h q_out q_in ε hout hin
  have hdiff : ∑ u : V, ∑ v : V, (if 0 < e u v then h v * ((e u v : ℚ) * h v + g_rec_bdy e h s_in j u - h u) else 0) -
      ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * (h v - h u) =
      ∑ u : V, ∑ v : V, (if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u + h v * g_rec_bdy e h s_in j u else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by
      by_cases he0 : 0 < e u v
      · rw [if_pos he0, if_pos he0]; ring
      · have hz : e u v = 0 := by omega
        rw [if_neg he0, if_neg he0, hz]; simp
  have hterm : (1 / (1 + η)) * (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec_bdy e h s_in j u) ≤
      ∑ u : V, ∑ v : V, (if 0 < e u v then ((e u v : ℚ) - 1) * h v * h u + h v * g_rec_bdy e h s_in j u else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    by_cases he0 : 0 < e u v
    · rw [if_pos he0]
      have he1 : (1 : ℚ) ≤ (e u v : ℚ) := by exact_mod_cast (by omega : 1 ≤ e u v)
      have hgn := hg_nn u; have hgl := hg_le u
      have hinner : (1 / (1 + η)) * ((e u v : ℚ) * g_rec_bdy e h s_in j u) ≤
          ((e u v : ℚ) - 1) * h u + g_rec_bdy e h s_in j u := by
        rw [one_div, inv_mul_le_iff₀ h1η_pos]
        nlinarith only [he1, hgn, hgl, hη]
      calc (1 / (1 + η)) * ((e u v : ℚ) * h v * g_rec_bdy e h s_in j u)
          = h v * ((1 / (1 + η)) * ((e u v : ℚ) * g_rec_bdy e h s_in j u)) := by ring
        _ ≤ h v * (((e u v : ℚ) - 1) * h u + g_rec_bdy e h s_in j u) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt (hh v))
        _ = ((e u v : ℚ) - 1) * h v * h u + h v * g_rec_bdy e h s_in j u := by ring
    · have hz : e u v = 0 := by omega
      rw [if_neg he0, hz]; simp
  have hcancel : ((d_min : ℚ) / (1 + η)) * (∑ u : V, h u * g_rec_bdy e h s_in j u) -
        (∑ u : V, h u * q_out u) ≤
      (1 / (1 + η)) * (∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec_bdy e h s_in j u) := by
    have hso : ∑ u : V, ∑ v : V, (e u v : ℚ) * h v * g_rec_bdy e h s_in j u =
        ∑ u : V, ((d u : ℚ) * h u + ε u - q_out u) * g_rec_bdy e h s_in j u :=
      Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_mul]; linear_combination g_rec_bdy e h s_in j u * hout u
    rw [hso, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hdu : (d_min : ℚ) ≤ (d u : ℚ) := Nat.cast_le.mpr (hd u)
    have hgn := hg_nn u; have hgl := hg_le u; have hhu := hh u
    have hqo := hq_out u; have heu := hε u
    have hkey : (d_min : ℚ) * (h u * g_rec_bdy e h s_in j u) - (1 + η) * (h u * q_out u) ≤
        ((d u : ℚ) * h u + ε u - q_out u) * g_rec_bdy e h s_in j u := by
      have h1 : (d_min : ℚ) * (h u * g_rec_bdy e h s_in j u) ≤ (d u : ℚ) * h u * g_rec_bdy e h s_in j u := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hdu (mul_nonneg (le_of_lt hhu) hgn)
      have h2 : 0 ≤ ε u * g_rec_bdy e h s_in j u := mul_nonneg heu hgn
      have h3 : g_rec_bdy e h s_in j u * q_out u ≤ (1 + η) * (h u * q_out u) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgl hqo
      have hexp : ((d u : ℚ) * h u + ε u - q_out u) * g_rec_bdy e h s_in j u =
          (d u : ℚ) * h u * g_rec_bdy e h s_in j u + ε u * g_rec_bdy e h s_in j u -
          g_rec_bdy e h s_in j u * q_out u := by ring
      linarith only [h1, h2, h3, hexp]
    have hdiv := div_le_div_of_nonneg_right hkey (le_of_lt h1η_pos)
    have hL_eq : ((d_min : ℚ) * (h u * g_rec_bdy e h s_in j u) - (1 + η) * (h u * q_out u)) / (1 + η) =
        (d_min : ℚ) / (1 + η) * (h u * g_rec_bdy e h s_in j u) - h u * q_out u := by
      field_simp [h1η_ne]
    have hR_eq : (((d u : ℚ) * h u + ε u - q_out u) * g_rec_bdy e h s_in j u) / (1 + η) =
        1 / (1 + η) * (((d u : ℚ) * h u + ε u - q_out u) * g_rec_bdy e h s_in j u) := by ring
    linarith only [hdiv, hL_eq, hR_eq]
  have hsq : ∑ v : V, h v * (s_in v - q_in v) =
      (∑ v : V, h v * s_in v) - (∑ v : V, h v * q_in v) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith only [hstep, hco, hdiff, hterm, hcancel, hsq]

end OddPerfect.Paper.Digraph

end
