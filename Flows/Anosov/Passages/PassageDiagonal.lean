module

public import Flows.Anosov.Passages.PassageCoordinate
public import Flows.Anosov.Plante.PlanteDiagonal

/-! # Diagonal structure of the projected derivative -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {T : ℝ} {z : Coordinates}

/-- Domain of a fixed-time passage.
Require membership in the initial chart target and arrival in the terminal chart. -/
def domain (A : Flow M) (b c : Chart M) (T : ℝ) :=
  b.target ∩ (A.act T ∘ b.symm) ⁻¹' c.source

/-- Open domain.
Use continuity of the time map on the initial chart. -/
theorem open_domain (A : Flow M) (b c : Chart M) (T : ℝ) :
    IsOpen (domain A b c T) := by
  have hc : Continuous (A.act T) := (A.spatial T).continuous
  exact b.symm.isOpen_inter_preimage (c.open_source.preimage hc)

/-- Differentiability of the passage.
Compose the inverse chart with the time map and final chart. -/
theorem flight_diff (hb : A.Adapted b) (hc : A.Adapted c) (hz : z ∈ domain A b c T) :
    DifferentiableAt ℝ (flight A b c T) z := by
  have hq : A.act T (b.symm z) ∈ c.source := hz.2
  have hs := ((A.spatial T).mdifferentiable (by decide) (b.symm z))
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((hc.forward hq).comp _ hs).comp _ (hb.back hz.1))

/-- Diagonal horizontal derivative.
Project the two invariant strong directions in the adapted coordinates. -/
theorem diagonal (hb : A.Adapted b) (hc : A.Adapted c)
    (hz : z ∈ domain A b c T) (v : Coordinates) :
    (v.1.1 = 0 → (fderiv ℝ (flight A b c T) z v).1.1 = 0) ∧
    (v.1.2 = 0 → (fderiv ℝ (flight A b c T) z v).1.2 = 0) := by
  let p := b.symm z
  have hp : p ∈ b.source := b.map_target hz.1
  have hq : A.act T p ∈ c.source := hz.2
  have hs := (A.spatial T).mdifferentiable (by decide) p
  have ht := (hc.forward hq).comp p hs
  have hh := mfderiv_comp_apply_of_eq z ht (hb.back hz.1) (rfl : b.symm z = p) v
  rw [mfderiv_comp_apply p (hc.forward hq) hs,mfderiv_eq_fderiv] at hh
  obtain ⟨w,hw,he,hg⟩ := Plante.ClockAtlas.Integral.project_vector hb hp
    (mfderiv Iᶜ I₃ b.symm z v) T
  have h₀ := he.trans (congrArg Prod.fst (hb.right hz.1 v))
  have h₁ : (chartVector c (A.act T p) (mfderiv I₃ I₃ (A.act T) p w)).1 =
      (fderiv ℝ (flight A b c T) z v).1 :=
    (hg c hc hq).trans (congrArg Prod.fst hh.symm)
  rw [← h₁]
  constructor
  · intro h
    have hv := (hb.stable (v := w) hp).mpr ⟨hw,by rw [h₀,h]⟩
    exact ((hc.stable hq).mp ((A.invariant T p w).1.mp hv)).2
  intro h
  have hv := (hb.unstable (v := w) hp).mpr ⟨hw,by rw [h₀,h]⟩
  exact ((hc.unstable hq).mp ((A.invariant T p w).2.mp hv)).2

end Flows.Anosov.Passage
