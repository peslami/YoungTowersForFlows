import Flows.Billiards3D.LocalErgodicity.ConullClasses
/-! # Unshifted collision measure and arbitrary prescribed vertices -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)
open Passage
variable {x : Positions} {a : ℕ → Orbit T} {w : Word T} {p : X}

open Table
def Link (T : Table) (p q : X) :=
  Edge T (flow0 (offset T) p) (flow0 (offset T) q)

def Allowed (T : Table) (Y : Set (X)) (p q : X) :=
  p ∈ Y ∧ q ∈ Y ∧ Link T p q

theorem unshift {p q : X}
    (h : Chain T (flow0 (offset T) '' Y) p q) :
    ∃ x y, flow0 (offset T) x = p ∧ flow0 (offset T) y = q ∧
      Relation.TransGen (Allowed T Y) x y := by
  induction h with
  | single h₁ h₂ h =>
    obtain ⟨x,hx,rfl⟩ := h₁
    obtain ⟨y,hy,rfl⟩ := h₂
    exact ⟨x,y,rfl,rfl,.single ⟨hx,hy,h⟩⟩
  | trans _ _ ih ig =>
    obtain ⟨x,y,hx,hy,ha⟩ := ih
    obtain ⟨v,w,hv,hw,hb⟩ := ig
    have he := (shift_emb _).injective (hy.trans hv.symm)
    subst v
    exact ⟨x,w,hx,hw,ha.trans hb⟩

def CollisionClass (T : Table) (Y Q : Set (X)) :=
  ∃ S ⊆ Q, MeasurableSet S ∧ S ⊆ Y ∧
    (∀ p ∈ S, ∃ w : Orbit T, w.col 0 = p) ∧
    (∀ᵐ p ∂T.mu, p ∈ Q → p ∈ S) ∧
    ∀ p ∈ S, ∀ q ∈ S, Relation.TransGen (Allowed T Y) p q

theorem pull_class (hT : T.FiniteHorizon) {Q : Set (X)}
    (h : ClassOn T (flow0 (offset T) '' Y) (flow0 (offset T) '' Q)) :
    CollisionClass T Y Q := by
  obtain ⟨S,hs,hS,hy,ha,hc⟩ := h
  have hi := (shift_emb (offset T)).injective
  refine ⟨flow0 (offset T) ⁻¹' S,fun p hp => hi.mem_set_image.mp (hs hp),
    hS.preimage (continuous_flow0 _).measurable,fun p hp => hi.mem_set_image.mp (hy hp).1,?_,?_,?_⟩
  · intro p hp
    obtain ⟨w,hw⟩ := (hy hp).2
    rw [w.shifted hT] at hw
    exact ⟨w,hi hw⟩
  · rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff] at ha
    filter_upwards [ha] with p hp hq
    exact hp (mem_image_of_mem _ hq)
  intro p hp q hq
  obtain ⟨x,y,hx,hy,hxy⟩ := unshift (hc _ hp _ hq)
  rwa [hi hx,hi hy] at hxy

theorem collision_chains (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂T.mu, x ∈ Y) :
    (∀ (m : Fin T.k) (p : X), p ∈ T.MPos → p ∈ T.onO (m,0) →
      (∃ b : Bool, ∀ j : ℕ, T.NoTang (T.F^[j] (turn T b p))) →
      ∃ U : Set (X), IsOpen U ∧ p ∈ U ∧ 0 < T.mu U ∧ CollisionClass T Y U) ∧
    ∀ m : Fin T.k, CollisionClass T Y (T.onO (m,0)) := by
  have hf : ∀ᵐ x ∂sectionMass, x ∈ flow0 (offset T) '' Y := by
    rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff]
    exact hy.mono fun _ h => mem_image_of_mem _ h
  obtain ⟨hl,hc⟩ := local_and_component_classes hT ((shift_emb _).measurableSet_image' hm) hf
  refine ⟨?_,fun m => pull_class hT (hc m)⟩
  intro m p hp ho hs
  obtain ⟨U,hU,hu,hpos,hc'⟩ := hl m p hp ho hs
  refine ⟨U,hU,hu,?_,pull_class hT hc'⟩
  rw [measureReal_def,muFlat_eq (offset_separation hT) (offset_lt hT),
    (shift_emb _).map_apply,preimage_image_eq _ (shift_emb _).injective] at hpos
  exact pos_of_ne_zero (by intro h; rw [h,ENNReal.toReal_zero] at hpos;exact hpos.false)

theorem link_names (hT : T.FiniteHorizon) {v u : Orbit T} (h : Link T (v.col 0) (u.col 0)) :
    ∃ (back : Bool) (d : Fin 3 → ℤ) (D r : ℝ), 0 < D ∧ 0 < r ∧
      (∀ n : ℕ, dist (v.col (signedIndex back n)) ((u.translate d).col (signedIndex back n)) ≤
        D * exp (-r*n)) ∧
      ∀ᶠ n in atTop, v.ball (signedIndex back n) = (u.translate d).ball (signedIndex back n) ∧
        latticeIncrement v (signedIndex back n) = latticeIncrement u (signedIndex back n) := by
  apply Edge.names hT
  rw [v.shifted hT,u.shifted hT]
  exact h

end Patch
end Flows.Billiards3D.Section.Polygon
end
