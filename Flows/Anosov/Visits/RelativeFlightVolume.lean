module

public import Flows.Anosov.Visits.PassageCocycle
public import Flows.Anosov.Passages.PassageInverseFlight

/-! # Spatial determinant in a chart -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {b c : Chart M} {T : ℝ} {z : Coordinates}

/-- Alternating forms of top degree.
Scale the value on a frame by the determinant of the linear map. -/
theorem triple (G : Coordinates [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (L : Coordinates →ₗ[ℝ] Coordinates) (v : Fin 3 → Coordinates) :
    G (L ∘ v) = L.det * G v := by
  let e := Module.finBasisOfFinrankEq (R := ℝ) (M := Coordinates)
    (show Module.finrank ℝ Coordinates = 3 by simp [Coordinates,Module.finrank_prod])
  have h (w : Fin 3 → Coordinates) : G w = G e * e.det w :=
    congrArg (fun K : Coordinates [⋀^Fin 3]→ₗ[ℝ] ℝ => K w) (G.eq_smul_basis_det e)
  rw [h,h v,e.det_comp,mul_left_comm]

/-- Jacobian in chart coordinates.
Compare the reference densities at the two ends of the flight. -/
theorem flight_volume (h : Reference A V) (hb : A.Adapted b) (hc : A.Adapted c)
    (hz : z ∈ domain A b c T) :
    h.jac T (b.symm z) * chartDensity V b z =
      |(fderiv ℝ (flight A b c T) z).det| * chartDensity V c (flight A b c T z) := by
  let p := b.symm z
  let q := A.act T p
  have hq : q ∈ c.source := hz.2
  let v : Fin 3 → Coordinates := ![(0,1),((1,0),0),((0,1),0)]
  let L := (fderiv ℝ (flight A b c T) z).toLinearMap
  let K : TangentSpace I₃ q →ₗ[ℝ] Coordinates := (mfderiv I₃ Iᶜ c q).toLinearMap
  let D := LinearEquiv.ofBijective K ⟨hc.injective hq,onto hc hq⟩
  let G := (V q).compLinearMap D.symm.toLinearMap
  have hd : chartDensity V c (flight A b c T z) = |G v| := by
    change chartDensity V c (c q) = _
    rw [← density_eq V hc hq]
    have he : ![A.X q,axis hc hq (1,0),axis hc hq (0,1)] = D.symm ∘ v := by
      funext i
      apply D.injective
      rw [Function.comp_apply,D.apply_symm_apply]
      fin_cases i
      · exact generator hc hq
      · exact axis_eq hc hq _
      · exact axis_eq hc hq _
    unfold density area
    rw [he]
    rfl
  have hh : (fun i => mfderiv I₃ I₃ (A.act T) p (frame b z i)) = D.symm ∘ L ∘ v := by
    funext i
    apply D.injective
    rw [Function.comp_apply,D.apply_symm_apply]
    have hs := (A.spatial T).mdifferentiable (by decide) p
    have ht := (hc.forward hq).comp p hs
    have he := mfderiv_comp_apply_of_eq z ht (hb.back hz.1) (rfl : b.symm z = p) (v i)
    rw [mfderiv_comp_apply p (hc.forward hq) hs,mfderiv_eq_fderiv] at he
    exact he.symm
  rw [hd]
  change h.jac T p * |V p (frame b z)| = |L.det| * |G v|
  rw [← h.jac_spec T p (frame b z),hh,← abs_mul,← triple]
  rfl

end Flows.Anosov.Relative
