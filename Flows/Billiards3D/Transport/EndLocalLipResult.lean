import Flows.Billiards3D.Transport.EndLocalLipMeasure

/-! # Measurable densities at every impact -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

/-- Reading the weighted cutoff on the extended label space. -/
theorem jet_eq (hs : tsupport D.m ⊆ ball D.z D.δ) (k : ℕ) (p : Label) :
    D.Z k p = cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k)
      (Guard.point D.T D.P D.F D.τ D.g D.z D.a D.δ k p) (D.v k p) := by
  have hz (x : X) : cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k) x 0 = 0 := by
    simpa using scale_jet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k) x 0 0
  by_cases hl : p.2 ∈ Ioo (0:ℝ) 1
  · rw [Z,v,ite_eq_left hl,ite_eq_left hl,scale_jet]
    by_cases hu : p.1 ∈ ball D.z D.δ
    · rw [point_eq (u := p.1) (l := p.2) hu (Ioo_subset_Icc_self hl)]
      rfl
    rw [weight,image_eq_zero_of_notMem_tsupport (mt (@hs p.1) hu),mul_zero,
      zero_mul,zero_mul,zero_mul]
  simp [Z,v,hl,hz]

/-- Measurability and local Lipschitz regularity.
The original label measure allows all tilts. The spatial derivative in
the tangent term is taken at each fixed interior tilt. -/
theorem Ready.measurable (h : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hs : tsupport D.m ⊆ ball D.z D.δ) (k : ℕ) :
    Measurable (D.v k) ∧ Measurable (D.Y k) ∧ Measurable (D.Z k) ∧
    ∀ b ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => D.Y k (u,b)) := by
  have hv : Measurable (D.v k) :=
    measurable_tilts (fun _ hl => (h.lip_vectors hm hs k hl).1)
      (fun _ hl => by simp [v,hl])
  refine ⟨hv,measurable_tilts (fun _ hl => (h.lip_vectors hm hs k hl).2)
    (fun _ hl => by simp [Y,hl]),?_,?_⟩
  · rw [show D.Z k = _ from funext (jet_eq hs k)]
    exact measurable_jet _ _ _ _ (point_meas le_rfl h.regular k) hv
  intro b hl u
  have he : LocalLip (fun v => D.Y k (v,b)) u :=
    LocalLip.comp (f := fun v => (v,b)) (h.lip_vectors hm hs k (p := (u,b)) hl).2
      (of_c1 (contDiffAt_id.prodMk contDiffAt_const))
  obtain ⟨S,hS,C,hC⟩ := he
  exact ⟨C,S,hS,hC⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
