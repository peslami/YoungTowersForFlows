module

public import Flows.Anosov.Plante.PlanteObstruction

/-! # Coordinates adapted to the integer level -/

@[expose] public section
open Manifold Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} (G : F.Integral) {b : Chart M} {i : ι} {p : M}

/-- Vertical change of coordinate.
Replace height by the corrected reading and retain the disk coordinates. -/
def change (b : Chart M) (i : ι) (z : Coordinates) := (z.1,G.f i (b.symm z))

/-- Clock in adapted coordinates.
Use the differentiability of the original inverse chart. -/
theorem clock_regular (hb : A.Adapted b) (hp : p ∈ b.source) (hi : p ∈ F.U i) :
    ContDiffAt ℝ 1 (G.f i ∘ b.symm) (b p) := by
  have h : b.symm (b p) ∈ F.U i := by rwa [b.left_inv hp]
  exact ((G.smooth i _ h).comp _ (hb.2.2.1.contMDiffAt
    (b.open_target.mem_nhds (b.map_source hp)))).contDiffAt

/-- Vertical derivative.
Evaluate the derivative along a short flow segment. -/
theorem clock_vertical (hb : A.Adapted b) (hp : p ∈ b.source) (hi : p ∈ F.U i) :
    fderiv ℝ (G.f i ∘ b.symm) (b p) (0,1) = G.speed p := by
  have h : b.symm (b p) ∈ F.U i := by rwa [b.left_inv hp]
  have hz := b.map_source hp
  have he := mfderiv_comp_apply (b p) ((G.smooth i _ h).mdifferentiableAt one_ne_zero)
    (hb.back hz) (0,1)
  rw [mfderiv_eq_fderiv,hb.vertical (u := (b p).1) (t := (b p).2) hz] at he
  refine he.trans ?_
  change rate A (G.f i) (b.symm (b p)) = _
  rw [b.left_inv hp,G.speed_eq hi]

/-- Surjective derivative.
Use the positive vertical derivative to choose the remaining component. -/
theorem change_onto (hb : A.Adapted b) (hp : p ∈ b.source) (hi : p ∈ F.U i) :
    Function.Surjective (fderiv ℝ (G.change b i) (b p)) := by
  let L := fderiv ℝ (G.f i ∘ b.symm) (b p)
  have hs := zero_lt_one.trans_le (G.bounds p).1
  have h : fderiv ℝ (G.change b i) (b p) =
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod L :=
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.prodMk
      ((G.clock_regular hb hp hi).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rintro ⟨u,t⟩
  let r := (t-L (u,0))/G.speed p
  refine ⟨(u,0)+r • ((0,1) : Coordinates),?_⟩
  rw [h]
  apply Prod.ext
  · simp
  change L ((u,0) + r • ((0,1) : Coordinates)) = t
  rw [map_add,map_smul,show L (0,1) = G.speed p from G.clock_vertical hb hp hi,smul_eq_mul]
  unfold r
  rw [div_mul_cancel₀ _ hs.ne',add_sub_cancel]

/-- Local ambient chart.
Invert the change of coordinate in a neighborhood of the point. -/
theorem ambient (hb : A.Adapted b) (hp : p ∈ b.source) (hi : p ∈ F.U i) :
    ∃ e : Chart M, p ∈ e.source ∧
      (∀ q ∈ e.source, q ∈ b.source ∧ e q = ((b q).1,G.f i q)) ∧
      ∀ᶠ z in 𝓝 (e p), ContMDiffAt Iᶜ I₃ 1 e.symm z := by
  let f := G.change b i
  have h : ContDiffAt ℝ 1 f (b p) :=
    contDiffAt_fst.prodMk (G.clock_regular hb hp hi)
  let L := (fderiv ℝ f (b p)).toLinearMap
  have hs : Function.Surjective L := G.change_onto hb hp hi
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hs
  let E := (LinearEquiv.ofBijective L ⟨hinj,hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f E.toContinuousLinearMap (b p) :=
    (h.differentiableAt one_ne_zero).hasFDerivAt
  let e := h.toOpenPartialHomeomorph f hd one_ne_zero
  refine ⟨b.trans e,⟨hp,h.mem_toOpenPartialHomeomorph_source hd one_ne_zero⟩,
    fun q hq => ⟨hq.1,?_⟩,?_⟩
  · change ((b q).1,G.f i (b.symm (b q))) = _
    rw [b.left_inv hq.1]
  have he : ContMDiffAt Iᶜ Iᶜ 1 e.symm (f (b p)) := (h.to_localInverse hd one_ne_zero).contMDiffAt
  have h₂ : e.symm (f (b p)) = b p := h.localInverse_apply_image hd one_ne_zero
  have ht : e.symm (f (b p)) ∈ b.target := h₂.symm ▸ b.map_source hp
  change ∀ᶠ z in 𝓝 (f (b p)), ContMDiffAt Iᶜ I₃ 1 (b.symm ∘ e.symm) z
  filter_upwards [he.continuousAt (b.open_target.mem_nhds ht),
    (h.to_localInverse hd one_ne_zero).eventually (by decide)] with z hz hz'
  exact (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hz)).comp _ hz'.contMDiffAt

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
