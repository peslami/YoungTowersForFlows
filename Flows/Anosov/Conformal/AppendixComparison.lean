module

public import Flows.Anosov.Conformal.AppendixInteger

/-! # Comparing continuous and integer-time covering costs -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D : LeafDistance A X a} {L δ τ J : ℝ} {V : X → Set X} {d' : M → M → ℝ}

/-- Upper plaque comparison. The smaller discrete balls
have the same cost as the terminal balls of integer duration. -/
theorem Plaques.upper (h : D.Plaques V τ δ L) (hl : 0 < L) (hd : ComparableMetric d' J)
    (hr : 0 < r) (hs : r < δ) (hφ : Continuous φ) (P : ℝ) (p : X) :
    (D.family φ P r).value (V p) ≤
      (D.discrete V d' φ P (r/(4*L)/J) p).value (V p) := by
  have hh := (D.discrete V d' φ P (r/(4*L)/J) p).image_le (D.family φ P r) id (V p) 0
  simp only [image_id,exp_zero,ENNReal.ofReal_one,one_mul] at hh
  apply hh
  intro T
  refine ⟨max 1 T,?_⟩
  rintro ⟨q,n⟩ hn _
  change max 1 T ≤ (n:ℝ) at hn
  obtain ⟨hn',ht⟩ := max_le_iff.mp hn
  have hn₁ : 1 ≤ n := by exact_mod_cast hn'
  refine ⟨(q.val,n),ht,?_,?_⟩
  · exact inter_subset_left.trans (h.discrete_subset hl hd hr hs φ P p q n hn₁)
  · simp [family,discrete,logCost,A.integer_integral hφ]

/-- Earlier ambient distance. At every earlier time the
ambient distance is less than the terminal radius. -/
theorem earlier (D : LeafDistance A X a) (ha : 0 < a) {p y : X}
    (hy : D.d t p y < r) {b : ℝ} (hb : b ≤ t) :
    dist (A.act b (D.point p)) (A.act b (D.point y)) < r := by
  refine (D.ambient b p y).trans_lt ((D.contract b t hb p y).trans_lt
    (lt_of_le_of_lt ?_ hy))
  exact mul_le_of_le_one_left (dist_nonneg.trans (D.ambient t p y))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hb)))

/-- Recentering. Choose a point in the intersection with
the initial plaque. Every point of the original terminal ball lies in the
new discrete ball once the initial diameter is small. -/
theorem Plaques.recenter (h : D.Plaques V τ δ L) (ha : 0 < a)
    (hd : ComparableMetric d' J) (hτ : 0 < τ) (φ : M → ℝ) (P r : ℝ) (p : X) :
    ∃ H : ℝ, ∀ z t, H ≤ t → ∀ q : V p, D.d t z q.val < r →
      (D.family φ P r).ball (z,t) ⊆ (D.discrete V d' φ P (J*(2*r)) p).ball (q,⌊t⌋₊) := by
  obtain ⟨T,hT⟩ := D.shrinking ha φ P r τ hτ
  refine ⟨max 0 T,fun z t ht q hq y hy => ?_⟩
  obtain ⟨h0,hT'⟩ := max_le_iff.mp ht
  refine ⟨h.inner _ _ (hT (z,t) hT' _ hq _ hy),?_⟩
  intro k hk
  have hk' := (Nat.cast_le.mpr (Nat.le_of_lt hk)).trans (Nat.floor_le h0)
  have h₁ := D.earlier ha hq hk'
  have h₂ := D.earlier ha (show D.d t z y < r from hy) hk'
  apply lt_of_le_of_lt (hd.upper _ _) (mul_lt_mul_of_pos_left _ hd.pos)
  linarith only [h₁,h₂,dist_comm (A.act k (D.point z)) (A.act k (D.point q.val)),
    dist_triangle (A.act k (D.point q.val)) (A.act k (D.point z)) (A.act k (D.point y))]

/-- Cost of the new center. Charge the final fraction of
a unit interval and the distortion across the original terminal ball. -/
theorem floor_cost (D : LeafDistance A X a)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (P : ℝ)
    {p q : X} (ht : 0 ≤ t) (hq : D.d t p q < r) :
    A.logCost φ P ⌊t⌋₊ (D.point q) ≤ K + |P| + K / (a*α) * r^α +
      A.logCost φ P t (D.point p) := by
  have hb := A.logCost_change hφ hα (D.point q) P ⌊t⌋₊ t
  have hc := (abs_le.mp (D.cost_distortion (P := P) hφ hα ha ht hq.le)).1
  have hh : |(⌊t⌋₊:ℝ)-t| ≤ 1 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  have h₁ := (abs_le.mp (hb.trans (mul_le_of_le_one_right
    (add_nonneg hφ.nonneg (abs_nonneg P)) hh))).2
  linarith only [h₁,hc]

/-- Lower plaque comparison. Discard centers missing the
plaque and recenter every remaining long terminal ball inside it. -/
theorem Plaques.lower (h : D.Plaques V τ δ L) (ha : 0 < a) (hd : ComparableMetric d' J)
    (hτ : 0 < τ) (hφ : HolderControl φ α K) (hα : 0 < α) (P r : ℝ) (p : X) :
    (D.discrete V d' φ P (J*(2*r)) p).value (V p) ≤
      ENNReal.ofReal (exp (K + |P| + K / (a*α) * r^α)) * (D.family φ P r).value (V p) := by
  obtain ⟨H,hH⟩ := h.recenter ha hd hτ φ P r p
  have hh := (D.family φ P r).image_le (D.discrete V d' φ P (J*(2*r)) p)
    id (V p) (K + |P| + K / (a*α) * r^α)
  rw [image_id] at hh
  apply hh
  intro T
  refine ⟨max H (max 0 (T+1)),?_⟩
  rintro ⟨z,t⟩ ht ⟨q,hq,hp⟩
  change max H (max 0 (T+1)) ≤ t at ht
  rw [max_le_iff,max_le_iff] at ht
  let q' : V p := ⟨q,hp⟩
  refine ⟨(q',⌊t⌋₊),?_,?_,?_⟩
  · change T ≤ (⌊t⌋₊:ℝ)
    linarith only [ht.2.2,Nat.lt_floor_add_one t]
  · rw [image_id]
    exact inter_subset_left.trans (hH z t ht.1 q' hq)
  · simpa only [discrete,family,A.integer_integral (hφ.continuous hα),logCost] using
      D.floor_cost hφ hα ha P ht.2.1 (show D.d t z q'.val < r from hq)

end LeafDistance
end Flows.Anosov.Flow
