module

public import Flows.Anosov.RelativeMotion.RelativeReadSign
public import Flows.Anosov.RelativeMotion.RelativeEqualCells

/-! # A local representative with the disk orientation -/

@[expose] public section
open Set Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U W : Passage.Box A} {V : Volume M}
    {P : Parameters A} {ε L u v w z : ℝ}

/-- Signed disk.
Represent oriented circuit time on closed subrectangles. -/
structure SignedDisk (V : Volume M) (B : MeasuredBox μ U) where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  left : u < v
  low : w < z
  hor : Icc u v ⊆ ball (0:ℝ) U.r
  ver : Icc w z ⊆ ball (0:ℝ) U.r
  f : ℝ × ℝ → ℝ
  measurable : Measurable f
  integrable : Integrable f B.m
  time : ∀ a b c d : ℝ, a < b → c < d → Icc a b ⊆ Icc u v → Icc c d ⊆ Icc w z →
    diskSign V U * (A.coefficients U.b).time a b c d =
      ∫ p in Icc a b ×ˢ Icc c d, f p ∂B.m

/-- Signed density.
Multiply the local density by the orientation sign. -/
theorem Dominated.signed (V : Volume M) {B : ∀ U ∈ P.s, MeasuredBox μ U}
    (h : Dominated P (fun U hU => (B U hU).m) ε L) (hL : 0 ≤ L)
    (hU : U ∈ P.s) (hu : u < v) (hw : w < z)
    (hI : Icc u v ⊆ ball (0:ℝ) U.r) (hJ : Icc w z ⊆ ball (0:ℝ) U.r)
    (hu' : v-u < ε) (hw' : z-w < ε) :
    ∃ D : SignedDisk V (B U hU), D.u = u ∧ D.v = v ∧ D.w = w ∧ D.z = z := by
  obtain ⟨f,hf,hi,_,ht⟩ := h.local_density hL hU hI hJ hu' hw'
  refine ⟨⟨u,v,w,z,hu,hw,hI,hJ,fun p => diskSign V U * f p,
    measurable_const.mul hf,hi.const_mul _,?_⟩,rfl,rfl,rfl,rfl⟩
  intro a b c d hab hcd hi hj
  rw [ht a b c d hab hcd hi hj,integral_const_mul]

/-- Interval around a label.
Keep both endpoints inside the open interval. -/
theorem around_label {x : ℝ} {s : Set ℝ} (he : 0 < ε) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ Icc a b ⊆ s ∧ b-a < ε := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let δ := min (ε/3) (r/2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨x-δ,x+δ,⟨by linarith,by linarith⟩,?_,by linarith [min_le_left (ε/3) (r/2)]⟩
  intro y hy
  apply h
  rw [mem_ball,Real.dist_eq,abs_lt]
  have : δ ≤ r/2 := min_le_right _ _
  constructor <;> linarith [hy.1,hy.2]

/-- Local existence.
Choose a signed disk around each interior point. -/
theorem Dominated.around (V : Volume M) {B : ∀ U ∈ P.s, MeasuredBox μ U}
    (h : Dominated P (fun U hU => (B U hU).m) ε L) (hL : 0 ≤ L) (he : 0 < ε)
    (hU : U ∈ P.s) {x y : ℝ} (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    ∃ D : SignedDisk V (B U hU), x ∈ Ioo D.u D.v ∧ y ∈ Ioo D.w D.z := by
  obtain ⟨a,b,ha,hb,hx'⟩ := around_label he isOpen_ball hx
  obtain ⟨c,d,hc,hd,hy'⟩ := around_label he isOpen_ball hy
  obtain ⟨D,rfl,rfl,rfl,rfl⟩ := h.signed V hL hU (ha.1.trans ha.2) (hc.1.trans hc.2)
    hb hd hx' hy'
  exact ⟨D,ha,hc⟩

end Flows.Anosov.Relative
