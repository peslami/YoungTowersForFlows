import Flows.Billiards3D.Transport.TransportSigned

/-! # Plane, tilt and time integrals on the initial labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "Label" => E2 × ℝ
local notation "Y" => (E2 × ℝ) × ℝ
local notation "I" => Icc (0:ℝ) 1
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {H : J → ℝ}

/-- Interior label normalization and order of integration.
The change from the open to the closed interval of tilts occurs after
the two endpoint copies have been separated. -/
theorem interior_box {R : Set ℝ} {f : E2 → ℝ → ℝ → ℝ} {A : Y → ℝ}
    (hδ : 0 < δ) (hm : Continuous m) (hD : tsupport m ⊆ ball z δ)
    (hr : IsCompact R) (hf : OnBox (tsupport m) R f)
    (he : ∀ u ∈ ball z δ, ∀ l ∈ Ioo (0:ℝ) 1, ∀ s,
      A ((u,l),s) = δ^2 * (m u * f u l s))
    (hz : ∀ u l s, s ∉ R → f u l s = 0) :
    (∫ x, A x ∂(interiorLabels z δ).prod volume) =
      ∫ l in I, ∫ s in R, ∫ u in tsupport m, m u * f u l s := by
  have hK := (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport m)
    (hD.trans ball_subset_closedBall)
  have hμ : IsFiniteMeasure (interiorLabels z δ) :=
    ⟨(interior_mass z hδ).1.trans_lt ENNReal.ofReal_lt_top⟩
  have ha : A =ᵐ[(interiorLabels z δ).prod volume]
      fun x => δ^2 * (m x.1.1 * f x.1.1 x.1.2 x.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (interior_mass z hδ).2] with x hx
    exact he _ hx.1 _ hx.2 _
  have hi := hf.int hK hr hm
  have ht : MeasurableSet ((ball z δ ×ˢ I) ×ˢ (univ : Set ℝ)) :=
    (measurableSet_ball.prod measurableSet_Icc).prod MeasurableSet.univ
  have hs : ((tsupport m ×ˢ I) ×ˢ R) ⊆ ((ball z δ ×ˢ I) ×ˢ univ) :=
    fun _ hx => ⟨⟨hD hx.1.1,hx.1.2⟩,mem_univ _⟩
  rw [integral_congr_ae ha,interiorLabels,planeLabels,Measure.prod_smul_left,
    Measure.prod_smul_left,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,integral_const_mul,inv_mul_cancel_left₀ (by positivity),
    restrict_Ioo_eq_restrict_Icc,Measure.prod_restrict,
    ← hf.exchange hK hr hm]
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ hi.integral_prod_left,← integral_prod _ hi,
    Measure.prod_restrict,Measure.prod_restrict]
  have hu : ((volume.prod volume).restrict (ball z δ ×ˢ I)).prod (volume : Measure ℝ) =
      ((volume.prod volume).prod volume).restrict ((ball z δ ×ˢ I) ×ˢ univ) := by
    conv_rhs => rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hu]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hs
  rintro ⟨⟨u,l⟩,s⟩ ⟨hx,hout⟩
  by_cases hh : u ∈ tsupport m
  · exact mul_eq_zero_of_right _ (hz _ _ _ (fun h => hout ⟨⟨hh,hx.1.2⟩,h⟩))
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hh) _

/-- Lift at index zero on admissible labels. -/
theorem lift_zero {u : E2} {l : ℝ} (hu : u ∈ ball z δ) (hl : l ∈ I) (s : ℝ) :
    liftLabel T P F τ g z a δ 0 (u,l) s = start F τ g z a u l s := by
  have he : diskCoord z δ (u,l) = (u,l) :=
    ite_eq_left (show (u,l) ∈ ball z δ ×ˢ I from ⟨hu,hl⟩)
  simp only [liftLabel,Guard.point,he,state,↓reduceIte,arrivalAt_zero,start]

end Flows.Billiards3D.Front.Rotation.Transport
