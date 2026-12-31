module

public import Flows.Anosov.Equilibrium.AppendixSpliceCurve
public import Flows.Anosov.Passages.PassageDiskAtlas

/-! # Extending a unit speed curve through either endpoint -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x y : ℝ}

/-- Unit unstable germ.
Require regularity on a neighborhood of the parameter and a unit unstable velocity. -/
structure UnitAt (A : Flow M) (γ : ℝ → M) (x : ℝ) : Prop where
  smooth : ContMDiffAt I₁ I₃ 1 γ x
  tangent : curveVelocity γ x ∈ A.unstable (γ x)
  unit : A.len (γ x) (curveVelocity γ x) = 1

/-- Local equality.
Transfer the velocity condition along equal germs. -/
theorem UnitAt.congr (h : A.UnitAt γ x) (he : σ =ᶠ[𝓝 x] γ) : A.UnitAt σ x := by
  have hv : curveVelocity σ x = curveVelocity γ x := by
    unfold curveVelocity
    rw [he.mfderiv_eq]
    rfl
  refine ⟨h.smooth.congr_of_eventuallyEq he,?_,?_⟩
  · rw [hv,he.eq_of_nhds]
    exact h.tangent
  rw [hv,he.eq_of_nhds]
  exact h.unit

/-- Unit speed at the join.
Use any adapted chart containing the joining point. -/
theorem UnitAt.join (h : A.UnitAt γ x) (g : A.UnitAt σ x)
    (he : γ x = σ x) (hv : curveVelocity γ x = curveVelocity σ x) :
    A.UnitAt (splice x γ σ) x := by
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := Passage.disk_atlas A
  obtain ⟨U,_,hp⟩ := hc (γ x)
  obtain ⟨hs,hd⟩ := U.adapted.splice_curve hp.1 h.smooth g.smooth he hv
  have hx : splice x γ σ x = γ x := ite_eq_left le_rfl
  refine ⟨hs,?_,?_⟩
  · rw [hx,hd]
    exact h.tangent
  rw [hx,hd]
  exact h.unit

/-- Gluing on adjacent intervals.
The joining parameter remains an interior regular point. -/
theorem join_intervals {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h : ∀ t ∈ Icc a x, A.UnitAt γ t) (g : ∀ t ∈ Icc x b, A.UnitAt σ t)
    (he : γ x = σ x) (hv : curveVelocity γ x = curveVelocity σ x) :
    ∀ t ∈ Icc a b, A.UnitAt (splice x γ σ) t := by
  intro t ht
  rcases lt_trichotomy t x with htx|rfl|htx
  · exact (h t ⟨ht.1,htx.le⟩).congr ((gt_mem_nhds htx).mono fun _ hz => ite_eq_left hz.le)
  · exact (h _ (right_mem_Icc.mpr ha)).join (g _ (left_mem_Icc.mpr hb)) he hv
  exact (g t ⟨htx.le,ht.2⟩).congr ((lt_mem_nhds htx).mono fun _ hz => ite_eq_right hz.not_ge)

end Flows.Anosov.Flow
