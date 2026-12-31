module

public import Flows.Framework.Sections.SectionCubePast

/-! # Endpoint measures on the supported section product -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionCube
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {I : Set X} {J : Set Y} {C c b ρ δ w D l : ℝ} {n : ℕ}
    {F : X → EuclideanSpace ℝ (Fin n)} {G : Y → EuclideanSpace ℝ (Fin n)}
    {u v : Fin n → ℝ} {s : X → Y → ℝ} {d : X → X → Y → ℝ}
open Boxes

/-- Cube endpoint measures. Normalize the restriction
to directed steps at each anchor. The lower mass bound and the reverse
image estimate refer to the same unnormalized measure on the future
set. -/
theorem endpoints [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : Fin n)
    (hf : Tests (μ.restrict I) F u b δ c D) (hg : Tests (ν.restrict J) G v b δ c D)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hw : 0 < w) (hs : 4*w ≤ b) (hd : δ ≤ w) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c*(1/10)^n)^2) (hl' : l ≤ 1/2)
    (hC : (400*n:ℝ)^n*D/c ≤ C)
    (hn : ∀ z ∈ I, ∀ x ∈ I, (z,x) ∈ steps F i u b w →
      ∀ y ∈ J, b*d z x y ≤ C*ρ)
    (he : ∀ z ∈ I, ∀ x ∈ I, ∀ y ∈ J, ∀ t ∈ J,
      |displacement s z x y t + inner ℝ (F x-F z) (G t-G y)| ≤ ρ/10) :
    ∃ σ, Contact.Endpoints s μ ν d C l b ρ (I,J) σ := by
  let σ := endpoint (μ.restrict I) (steps F i u b w)
  have hm := steps_borel hf.measurable i u b w
  have hb : 0 < b := by linarith only [hw,hs]
  have ht (z : X) : ∀ᵐ x ∂σ z, x ∈ I ∧ (z,x) ∈ steps F i u b w :=
    (Measure.ae_smul_measure (ae_restrict_of_ae (ae_restrict_mem hi)) _).and (endpoint_mem hm z)
  have hp : ∀ᵐ z ∂μ.restrict I, σ z univ = 1 := by
    have hdim : 0 < n := Nat.zero_lt_of_lt i.isLt
    filter_upwards [(hf.masses i hw hs hd hc).1] with z hz
    apply endpoint_mass
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' hf.positive.ne') hz
  refine ⟨σ,fun E hE => ((Measure.measurable_coe hE).comp
    (endpoint_measurable (μ := μ.restrict I) hm)).comp measurable_subtype_coe,hp,
    ae_of_all _ fun z => (ht z).mono fun _ h => h.1,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem hi] with z hz
    intro y hy
    exact (ht z).mono fun x hx => hn z hz x hx.1 hx.2 y hy
  · filter_upwards [ae_restrict_mem hi,hp] with z hz hσ
    exact large_mass i hg hj hw hb (by linarith only [hd,hw,hs]) hr hc hl hl'
      hz hσ (ht z) he
  intro E hE
  have hh := hf.second i hw hs hd hc (g := E.indicator fun _ => 1)
    (measurable_const.indicator hE)
  simp only [lintegral_indicator hE,setLIntegral_one] at hh
  exact hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) (Measure.restrict_le_self E))

end Flows.Framework.SectionCube
