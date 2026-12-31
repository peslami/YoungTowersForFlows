import Flows.Billiards3D.Rotation.RotationOrbitDescendantCover

/-! # Descendant charts after removal of exceptional sets -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Angular.Jacobian

/-- Full area after removal of exceptional sets.
Each inverse chart sends its own null set to a null set. Thus the
cutoffs and derivatives can be estimated on the chart before the
estimate is returned to the original disk. -/
theorem plane_cover_ae {T : Table} {P : Params} {G : Coll} {σ A : G.ι → ℝ}
    {ψ : G.ι → E2 → E2} {w : G.ι → E2 → ℝ} {Q : G.ι → E2 → Prop}
    {q p : E2 → E3} {z : E2} {r d L : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3}
    (ha : T.Adm P) (a : Surface P q p z d L) (ho : O e3 = p z)
    (hr : 0 < r) (hd : r < d) (h : T.IsPre P (patch O q z d r))
    (hg : P.IsGenFamily G) (hs : Spread T (patch O q z d r) G σ) (ht : ∀ i, 0 ≤ σ i)
    (hψ : ∀ i, Distorted T P (patch O q z d r) (G.pair i) (σ i) (A i) (ψ i) (w i))
    (hQ : ∀ i, ∀ᵐ v ∂volume, v ∈ (G.pair i).D → Q i v) :
    ∀ᵐ y ∂volume.restrict (ball z r), ∃ i, ∃ v ∈ (G.pair i).D,
      backCoord O q z d (ψ i v) = y ∧ Q i v := by
  let bad (i : G.ι) := {v | ¬ (v ∈ (G.pair i).D → Q i v)}
  let Y (i : G.ι) := backCoord O q z d ∘ ψ i
  have hn (i) : volume (Y i '' bad i) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ (ae_iff.mp (hQ i))
    intro v hv
    have hx : v ∈ (G.pair i).D := (not_imp.mp hv).1
    have hy : ψ i v ∈ coord O q z '' ball z d :=
      image_mono (ball_subset_ball hd.le) ((hψ i).mem v hx)
    exact ((((a.inverse ho).2.2 _ hy).comp v ((hψ i).smooth v hx)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hu := ae_all_iff.mpr (fun i => measure_eq_zero_iff_ae_notMem.mp (hn i))
  filter_upwards [plane_cover ha a ho hr hd h hg hs ht hψ,ae_restrict_of_ae hu]
    with y hy he
  obtain ⟨i,v,hv,rfl⟩ := hy
  exact ⟨i,v,hv,rfl,Classical.byContradiction fun hbad => he i ⟨v,fun hq => hbad (hq hv),rfl⟩⟩

end Flows.Billiards3D.Front.Rotation
