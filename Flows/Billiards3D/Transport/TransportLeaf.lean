import Flows.Billiards3D.Transport.TransportAtlas
import Flows.Billiards3D.Rotation.RotationOrbitDescendantBend

/-! # Inverting the spatial derivative in the original disk coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {l K M C : ℝ} {m : StdPair} {ψ : E2 → E2} {u : E2}

/-- Uniform derivative bound for the inverse chart. -/
theorem Leaf.deriv (h : D.Leaf l k K M C m ψ) (hM : 0 ≤ M) (hu : u ∈ m.D) :
    ‖fderiv ℝ ψ u‖ ≤ M * D.P.νs D.P.a ^ k := by
  have hp := D.P.νs_pos D.P.a_pos
  have hd : LipschitzOnWith ⟨M * D.P.νs D.P.a ^ k,by positivity⟩ ψ m.D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [dist_eq_norm] using! h.contraction v hv w hw
  exact norm_fderiv_le_of_lipschitzOn ℝ (h.change.domain.mem_nhds hu) hd

/-- Transverse frame in disk coordinates. -/
theorem Leaf.recovery (h : D.Leaf l k K M C m ψ) (ha : D.T.Adm D.P)
    (hu : u ∈ m.D) (hf : DifferentiableAt ℝ (D.sectionMap k l) (ψ u)) :
    let A := spatial (D.sectionMap k l) (ψ u)
    let R := Chart.shift (Chart.readout m.toStdGraph,height D.T D.P m u,sectionK D.T D.P m u)
    Function.Injective A ∧ (∀ v, ⟪A v,m.vel u⟫ = 0) ∧
      (∀ y : E3, ⟪y,m.vel u⟫ = 0 →
        A (fderiv ℝ ψ u (R y)) = y ∧ recover A y = fderiv ℝ ψ u (R y)) ∧
      D.K k (ψ u,l) = sectionK D.T D.P m u := by
  obtain ⟨t,he⟩ := h.time
  have hi : Function.Surjective (fderiv ℝ ψ u) :=
    ((fderiv ℝ ψ u).toContinuousLinearEquivOfDetNeZero (h.change.regular u hu)).surjective
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := timed_recovery (t := t) ha h.pair hu hf
    ((h.change.smooth u hu).differentiableAt one_ne_zero) hi
    ((h.change.domain.eventually_mem hu).mono he)
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- Lower bound for the spatial derivative.
The chart displacement is evaluated at the fixed physical time of the descendant. -/
theorem Leaf.lower (h : D.Leaf l k K M C m ψ) (ha : D.T.Adm D.P)
    (hM : 0 ≤ M) (hu : u ∈ m.D) (hf : DifferentiableAt ℝ (D.sectionMap k l) (ψ u))
    (v : E2) : ‖v‖ ≤ (M * D.P.νs D.P.a ^ k) *
      ((1+D.P.τmax*D.P.sf⁻¹)*‖spatial (D.sectionMap k l) (ψ u) v‖) := by
  let A := spatial (D.sectionMap k l) (ψ u)
  let B := sectionK D.T D.P m u
  let t := height D.T D.P m u
  let R := Chart.shift (Chart.readout m.toStdGraph,t,B)
  obtain ⟨hi,hp,hr,_⟩ := h.recovery ha hu hf
  have he : fderiv ℝ ψ u (R (A v)) = v := hi (hr _ (hp v)).1
  have ht := height_bounds ha h.pair hu
  have hn : ‖R (A v)‖ ≤ (1+D.P.τmax*D.P.sf⁻¹)*‖A v‖ := by
    refine ((Chart.readout m.toStdGraph).le_opNorm (A v+t • B (A v))).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (Chart.readout_norm _)).trans ?_
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,add_mul,one_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul ht.2 (sectionK_flights ha h.pair hu (A v)).1
      (norm_nonneg _) D.P.τmax_pos.le)
  exact (congrArg norm he).ge.trans (((fderiv ℝ ψ u).le_opNorm _).trans
    (mul_le_mul (h.deriv hM hu) hn (norm_nonneg _) ((norm_nonneg _).trans (h.deriv hM hu))))

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
