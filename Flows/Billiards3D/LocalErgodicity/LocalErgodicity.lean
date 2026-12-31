import Flows.Billiards3D.LocalErgodicity.CollisionChains
import Flows.Billiards3D.LocalErgodicity.HopfArgument
/-! # Local constancy of invariant indicators on the outgoing collision section -/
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

theorem along_links {Q : Set (X)} (h : CollisionClass T Y Q)
    {A : Type*} {f : (X) → A}
    (hf : ∀ x ∈ Y, ∀ y ∈ Y, Link T x y → f x = f y) :
    ∃ c, ∀ᵐ x ∂T.mu, x ∈ Q → f x = c := by
  obtain ⟨S,_,_,_,_,hs,hc⟩ := h
  have he {p q} (g : Relation.TransGen (Allowed T Y) p q) : f p = f q := by
    induction g with
    | single h => exact hf _ h.1 _ h.2.1 h.2.2
    | tail _ h ih => exact ih.trans (hf _ h.1 _ h.2.1 h.2.2)
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha⟩ := hn
    exact ⟨f a,hs.mono fun x hx hq => he (hc x (hx hq) a ha)⟩
  exact ⟨f 0,hs.mono fun x hx hq => (hn ⟨x,hx hq⟩).elim⟩

theorem indicator_core (hT : T.FiniteHorizon) {A : Set (X)} (hm : MeasurableSet A)
    (hp : IsPeriodic A) (hi : ∀ᵐ x ∂T.mu, T.F x ∈ A ↔ x ∈ A) :
    ∃ Y : Set (X), MeasurableSet Y ∧ (∀ᵐ x ∂T.mu, x ∈ Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, Link T x y → (x ∈ A ↔ y ∈ A) := by
  let B := flow0 (-offset T) ⁻¹' A
  have hb : MeasurableSet B := hm.preimage (continuous_flow0 _).measurable
  have hper : IsPeriodic B := by
    intro d x
    rw [mem_preimage,flow0_tshift,hp]
    rfl
  have hiff (x : X) : flow0 (offset T) x ∈ B ↔ x ∈ A := by
    simp only [B,mem_preimage,flow0_flow0,add_neg_cancel,flow0_zero']
  have he : ∀ᵐ x ∂sectionMass, sectionIterate T 1 x ∈ B ↔ x ∈ B := by
    rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff]
    filter_upwards [hi] with x hx
    change flow0 (offset T) (T.F^[1] (flow0 (-offset T) (flow0 (offset T) x))) ∈ B ↔ _
    rw [hiff,hiff,flow0_flow0,add_neg_cancel,flow0_zero']
    exact hx
  obtain ⟨Z',hz,_,ha,hc⟩ := hopf hT hb hper he
  rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff] at ha
  refine ⟨flow0 (offset T) ⁻¹' Z',hz.preimage (continuous_flow0 _).measurable,ha,?_⟩
  intro x hx y hy h
  exact (hiff x).symm.trans ((hc _ _ (.single hx hy h)).trans (hiff y))

def Decided (T : Table) (A Q : Set (X)) :=
  (∀ᵐ x ∂T.mu, x ∈ Q → x ∈ A) ∨ (∀ᵐ x ∂T.mu, x ∈ Q → x ∉ A)

theorem local_ergodicity (hT : T.FiniteHorizon) {A : Set (X)} (hm : MeasurableSet A)
    (hp : IsPeriodic A) (hi : ∀ᵐ x ∂T.mu, T.F x ∈ A ↔ x ∈ A) :
    (∀ (m : Fin T.k) (p : X), p ∈ T.MPos → p ∈ T.onO (m,0) →
      (∃ b : Bool, ∀ j : ℕ, T.NoTang (T.F^[j] (turn T b p))) →
      ∃ U : Set (X), IsOpen U ∧ p ∈ U ∧ 0 < T.mu U ∧ Decided T A U) ∧
    ∀ m : Fin T.k, Decided T A (T.onO (m,0)) := by
  obtain ⟨Y',hy,hf,hg⟩ := indicator_core hT hm hp hi
  have hdec {Q : Set (X)} (h : CollisionClass T Y' Q) : Decided T A Q := by
    obtain ⟨c,hc⟩ := along_links h (f:=fun x => x ∈ A)
      (fun _ h₁ _ h₂ e => propext (hg _ h₁ _ h₂ e))
    by_cases h : c
    · exact Or.inl (hc.mono fun _ g hq => (g hq).mpr h)
    exact Or.inr (hc.mono fun _ g hq ha => h ((g hq).mp ha))
  obtain ⟨hl,hc⟩ := collision_chains hT hy hf
  refine ⟨?_,fun m => hdec (hc m)⟩
  intro m p h₁ h₂ h
  obtain ⟨U,ho,hu,hp',hg'⟩ := hl m p h₁ h₂ h
  exact ⟨U,ho,hu,hp',hdec hg'⟩

end Patch
end Flows.Billiards3D.Section.Polygon
end
