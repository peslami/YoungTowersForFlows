import Flows.Billiards3D.Rotation.RotationOrbitInitialRead

/-! # Angular identity at the initial plane -/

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

/-- Scaling an angular vector. -/
theorem angular_smul (H : J → ℝ) (x : J) (r : ℝ) (v : E3) :
    angularTest H x (r • v) = r * angularTest H x v := by
  rw [angularTest,angularTest,show (((0:E3),r • v),(0:ℝ)) = r • (((0:E3),v),(0:ℝ)) by simp,
    map_smul,smul_eq_mul]

set_option maxHeartbeats 650000 in
/-- Initial identity on the common labels.
The interior part of the signed density cancels the time correction
in the endpoint difference. The angular density absorbs the area factor. -/
theorem seed_identity (h : Kernels z δ e C m ψ κ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (he : e ≤ 1) (ha : ‖a‖ ≤ e) (ha' : ‖a‖ ≤ 1/4) (hd : δ ≤ d)
    (hs : Regular (ball z d) τ g L) (hk : ContDiff ℝ 1 κ) (hm : ContDiff ℝ 1 m)
    (hD : tsupport m ⊆ ball z δ) (hh : ContDiff ℝ 1 H) (hc : HasCompactSupport H) :
    Identity z δ κ (Function.uncurry (liftLabel T P F τ g z a δ 0))
      (Function.uncurry (seed δ z a m κ))
      (fun p => (δ^2*m p.1) • vertical F g a p.2 p.1) H := by
  let j := Function.uncurry (liftLabel T P F τ g z a δ 0)
  let G := fun (p : Label) s => H (j (p,s))
  let A := fun x : Y => κ x.2 * angularTest H (j x) ((δ^2*m x.1.1) • vertical F g a x.1.2 x.1.1)
  let D := fun x : Y => Function.uncurry (seed δ z a m κ) x * H (j x)
  have hj : Measurable j := liftLabel_meas hd hs 0
  have hi : Integrable D ((diskLabels z δ).prod volume) :=
    compact_test (seed_bounds h hδ hC ha he hk).1 hj hh hc
  have hμ := label_finite z hδ
  have hν : IsFiniteMeasure (interiorLabels z δ) :=
    ⟨(interior_mass z hδ).1.trans_lt ENNReal.ofReal_lt_top⟩
  have hi' : Integrable D ((interiorLabels z δ).prod volume) :=
    hi.mono_measure (Measure.prod_mono (Measure.le_add_left le_rfl) le_rfl)
  have hK := (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport m)
    (hD.trans ball_subset_closedBall)
  have hκ : HasCompactSupport κ :=
    (isCompact_Icc (a := -δ) (b := δ)).of_isClosed_subset (isClosed_tsupport κ)
      (closure_minimal (fun s hs => abs_le.mp (h.interval s hs)) isClosed_Icc)
  have hg : ContinuousOn g (tsupport m) := fun u hu =>
    (hs.smooth u (ball_subset_ball hd (hD hu))).1.continuousAt.continuousWithinAt
  have ht : ContinuousOn τ (tsupport m) := fun u hu =>
    (hs.smooth u (ball_subset_ball hd (hD hu))).2.continuousAt.continuousWithinAt
  have hb (u) (hu : u ∈ tsupport m) := hs.small u (ball_subset_ball hd (hD hu))
  obtain ⟨hf,hb'⟩ := start_box (F := F) (z := z) (R := tsupport κ) hg ht hb ha' hh hk
  have h₁ := interior_box (A := A) hδ hm.continuous hD hκ hf (by
    intro u hu l hl s
    change κ s * angularTest H (liftLabel T P F τ g z a δ 0 (u,l) s)
      ((δ^2*m u) • vertical F g a l u) = _
    rw [lift_zero hu (Ioo_subset_Icc_self hl),angular_smul]
    ring) (by
      intro u l s h₁
      rw [image_eq_zero_of_notMem_tsupport h₁,zero_mul])
  have h₂ := interior_box (A := fun x => -D x) hδ hm.continuous hD hκ hb' (by
    intro u hu l hl s
    change -(seed δ z a m κ (u,l) s * H (liftLabel T P F τ g z a δ 0 (u,l) s)) = _
    rw [lift_zero hu (Ioo_subset_Icc_self hl)]
    simp only [seed,ite_eq_right hl.2.ne,ite_eq_right hl.1.ne']
    ring) (by
      intro u l s h₁
      have hz := image_eq_zero_of_notMem_tsupport (show s ∉ tsupport (deriv κ) from
        fun h => h₁ (tsupport_deriv_subset h))
      rw [hz,mul_zero,zero_mul])
  rw [integral_neg] at h₂
  have h₃ := initial_endpoints (G := G) (F := F) (τ := τ) (g := g) (a := a) h hh hc
    (hh.continuous.measurable.comp hj) (fun _ _ => ⟨_,rfl⟩)
    (fun _ hu _ hl s => congrArg H (lift_zero hu hl s))
  rw [start_disk hg ht hb ha' hh hk hκ hK hm.continuous,← h₁,← h₂] at h₃
  refine ⟨hi,?_⟩
  change (∫ x, D x ∂(diskLabels z δ).prod volume) = ∫ x, A x ∂(interiorLabels z δ).prod volume
  rw [integral_prod _ hi]
  change read (diskLabels z δ) (seed δ z a m κ) G = _
  rw [seed_read h hδ hi.integral_prod_left,h₃,integral_prod _ hi']
  change _ + -read (interiorLabels z δ) (seed δ z a m κ) G +
    read (interiorLabels z δ) (seed δ z a m κ) G = _
  ring

end Flows.Billiards3D.Front.Rotation.Transport
