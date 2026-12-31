module

public import Flows.Anosov.Sections.SectionTwoLifts

/-! # Strong lifts from the disk center -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Strong lift from the disk center.
For a disk point with second coordinate zero this lift lies on
the strong unstable plaque of the center. -/
def fromCenter (A : Flow M) (b : Chart M) (u : ℝ × ℝ) :=
  b.symm (u,A.advance b 0 u 0)

/-- A shifted return lies near the center.
Use the flow-box identity at the return point to absorb the shift.
The shift can have either sign. -/
theorem shifted_return (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    {D : ℝ} (hD : 0 < D) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ p ∈ diskSquare b r, ∀ t : ℝ, |t| ≤ D*r →
        dist (A.act t p) (disk b 0) ≤ C*r := by
  obtain ⟨K,d,hK,hd,h⟩ := Heights.chart_bound hb h₀
  obtain ⟨e,he,h'⟩ := Metric.mem_nhds_iff.mp (b.open_target.mem_nhds h₀)
  let E := max 2 D
  have hE : 0 < E := lt_max_of_lt_right hD
  have hp := lt_min hd he
  refine ⟨K*E,min d e / E / 2,mul_pos hK hE,half_pos (div_pos hp hE),?_⟩
  rintro r hr ha _ ⟨w,hw,rfl⟩ t ht
  have hm : dist (w,t) (0:Coordinates) ≤ E*r := by
    rw [Prod.dist_eq]
    exact max_le ((mem_closedBall.mp hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
      ((show dist t 0 ≤ D*r by simpa [Real.dist_eq] using ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
  have hn : E*r < min d e := by
    rw [mul_comm]
    exact (lt_div_iff₀ hE).mp (ha.trans_lt (half_lt_self (div_pos hp hE)))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp (hm.trans_lt hn)
  unfold disk
  rw [← hb.2.2.2.1 _ _ (h' hv),mul_assoc]
  exact (h _ hu _ (mem_ball_self hd)).trans (mul_le_mul_of_nonneg_left hm hK.le)

/-- Reduction to a strong unstable arc in Lemma 16.1.
The enclosing ball has one radius coefficient for every positive time.
Only the first coordinate is held fixed on a returning side. -/
theorem return_to_ball (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ v ∈ closedBall (0:ℝ × ℝ) (2*r), ∀ s : ℝ, 0 ≤ s →
        A.act s (disk b v) ∈ diskSquare b r →
          A.act s (A.fromCenter b (v.1,0)) ∈ closedBall (disk b 0) (B*r) := by
  obtain ⟨D,d,hD,hd,hl⟩ := two_lifts hb h₀
  obtain ⟨C,a,hC,ha,h⟩ := shifted_return hb h₀ (show 0 < 6*D by positivity)
  obtain ⟨K,c,hK,hc,hk⟩ := Plante.rates A
  refine ⟨K*(4*D)+C,min (d/4) a,by positivity,lt_min (by positivity) ha,?_⟩
  intro r hr hr' v hv s hs hret
  let u := (v.1,(0:ℝ))
  have hn : ‖v‖ ≤ 2*r := by simpa [mem_closedBall] using hv
  have hu : ‖u‖ ≤ 2*r := by
    rw [Prod.norm_def] at hn ⊢
    exact max_le (le_trans (le_max_left _ _) hn) (by simp [u]; positivity)
  have hd' : 2*r < d := by linarith [(le_min_iff.mp hr').1]
  obtain ⟨_,hi,ht,he,hv'⟩ := hl u (by rw [mem_ball,dist_zero_right]; exact hu.trans_lt hd')
    v (by rw [mem_ball,dist_zero_right]; exact hn.trans_lt hd')
  let t := A.advance b 0 u 0
  let z := A.advance b u v t
  have hx : D * ‖v-u‖ ≤ 4*D*r := by
    have := mul_le_mul_of_nonneg_left ((norm_sub_le v u).trans (add_le_add hn hu)) hD.le
    linarith
  have hz : |z| ≤ 6*D*r := by
    have ht' : |t| ≤ D*(2*r) := ht.trans (mul_le_mul_of_nonneg_left hu hD.le)
    have he' : |z-t| ≤ 4*D*r := he.trans hx
    have := abs_add_le (z-t) t
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨γ,hγ,h₁,h₂,hg⟩ := Relative.speed_arc hb hi hv' (show v.1 = u.1 from rfl)
  have hh := hγ.distance (hk s hs).1 (by positivity) hg
  rw [h₁,h₂,hb.2.2.2.1 _ _ hi.last,A.add,add_comm s,← A.add] at hh
  have hs' : K * exp (-c*s) ≤ K :=
    mul_le_of_le_one_right hK.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs))
  have hl' := hh.trans (mul_le_mul hs' hx (by positivity) hK.le)
  have hm := h r hr (le_min_iff.mp hr').2 _ hret z hz
  rw [mem_closedBall,add_mul,mul_assoc K]
  exact (dist_triangle _ (A.act z (A.act s (disk b v))) _).trans (add_le_add hl' hm)

end Flows.Anosov.Flow
