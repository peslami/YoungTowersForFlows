import Flows.Billiards3D.Transport.AngularCoefficients
import Billiard3D.Steps.DensityInvariance

/-! # The regular part of the log inverse Jacobian -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {x : E2} {W : StdGraph}

/-- Polynomial dependence of the spatial determinant. -/
theorem determinant : ContDiff ℝ ∞ (fun A : End3 => A.det) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h (a b : Fin 3) : ContDiff ℝ ∞ (fun A : End3 =>
      LinearMap.toMatrix e e A.toLinearMap a b) := by
    simp only [LinearMap.toMatrix_apply]
    exact (e.coord a).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply (contDiff_const (c := e b)))
  change ContDiff ℝ ∞ (fun A : End3 => LinearMap.det A.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix e,Matrix.det_fin_three]
  repeat' first | apply ContDiff.add | apply ContDiff.mul | apply ContDiff.neg | exact h _ _

/-- Smooth log absolute determinant on units. -/
theorem smooth_logdet {A : End3} (h : IsUnit A) :
    ContDiffAt ℝ ∞ (fun B : End3 => Real.log B.det) A := by
  have hu : IsUnit (A : Mat) := h.map liftMat.symm
  exact determinant.contDiffAt.log ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- Logarithm of the regular transverse Jacobian. -/
def logCore (κ : ℝ) (y : State) :=
  Real.log (1 + y.1.2.2.1 • y.2 : End3).det +
  Real.log (1 + y.1.2.2.2 • regular κ y : End3).det +
  Real.log (denominator κ y)

/-- Smooth extension through tangency. -/
theorem core_smooth (hk : 0 < κ) {a : State} (ha : a ∈ domain P) :
    ContDiffAt ℝ ∞ (logCore κ) a := by
  obtain ⟨h₁,h₂,h₃⟩ := units hk ha
  obtain ⟨hd,he,_⟩ := smooth hk ha
  have hj := (smooth_logdet h₁).comp a (f := fun x : State => 1 + x.1.2.2.1 • x.2)
    (by fun_prop)
  have hq := (smooth_logdet h₂).comp a (f := fun x : State => 1 + x.1.2.2.2 • regular κ x)
    (contDiffAt_const.add ((show ContDiffAt ℝ ∞ (fun x : State => x.1.2.2.2) a
      by fun_prop).smul hd))
  exact (hj.add hq).add (he.log h₃.ne')

/-- Collision data with two graph normals. -/
abbrev Frame := State × E3 × E3
/-- Incoming frame cosine. -/
def axes (a : Frame) := ⟪a.2.1,a.1.1.2.1⟫
/-- Outgoing frame cosine. -/
def exitAxis (a : Frame) := ⟪a.2.2,vel a.1⟫
/-- Admissible collision frames. -/
def frames (P : Params) : Set Frame :=
  ((domain P ×ˢ sphere 0 1 ×ˢ sphere 0 1) ∩ {a | 1/2 ≤ axes a}) ∩
    {a | 1/2 ≤ exitAxis a}

/-- Regular part of the inverse log Jacobian. -/
def regLog (κ : ℝ) (a : Frame) :=
  Real.log (axes a) - Real.log (exitAxis a) - logCore κ a.1

/-- Smooth incoming frame cosine. -/
theorem axis_smooth : ContDiff ℝ ∞ axes := by
  exact (show ContDiff ℝ ∞ (fun a : Frame => a.2.1) by fun_prop).inner ℝ
    (by fun_prop : ContDiff ℝ ∞ (fun a : Frame => a.1.1.2.1))

/-- Smooth outgoing frame cosine. -/
theorem exit_smooth : ContDiff ℝ ∞ exitAxis := by
  have h1 : ContDiff ℝ ∞ (fun a : Frame => reflect a.1.1.1) :=
    contDiff_iff_contDiffAt.mpr fun x => (ref_smooth _).comp x
      (f := fun a : Frame => a.1.1.1) (by fun_prop)
  exact (show ContDiff ℝ ∞ (fun a : Frame => a.2.2) by fun_prop).inner ℝ
    (h1.clm_apply (by fun_prop : ContDiff ℝ ∞ (fun a : Frame => a.1.1.2.1)))

/-- Compactness of the frame domain. -/
theorem frames_compact (P : Params) : IsCompact (frames P) :=
  (((compact P).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))).inter_right
    (isClosed_le continuous_const axis_smooth.continuous)).inter_right
      (isClosed_le continuous_const exit_smooth.continuous)

/-- Smooth regular factor through grazing. -/
theorem regular_smooth (hk : 0 < κ) {a : Frame} (ha : a ∈ frames P) :
    ContDiffAt ℝ ∞ (regLog κ) a := by
  have h : (0:ℝ) < 1/2 := by norm_num
  exact ((axis_smooth.contDiffAt.log (h.trans_le ha.1.2).ne').sub
    (exit_smooth.contDiffAt.log (h.trans_le ha.2).ne')).sub
    ((core_smooth hk ha.1.1.1).comp a contDiffAt_fst)

end Flows.Billiards3D.Front.Angular.Jacobian
