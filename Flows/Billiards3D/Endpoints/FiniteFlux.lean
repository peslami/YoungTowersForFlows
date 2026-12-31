import Flows.Billiards3D.Endpoints.FiniteWindow
import Flows.Billiards3D.Endpoints.Coordinates

/-! # Endpoint coordinates on the whole finite itinerary -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature

variable {T : Table} {z : Word T} {n m : ℕ} {u w : Orbit T}

/-- Labels. -/
theorem Matches.labels (hu : Matches z m u) :
    Matches z m w ↔ MatchWindow u m w := by
  constructor
  · intro hw i hi
    exact (hu i (inside_iff.mpr hi)).trans (hw i (inside_iff.mpr hi)).symm
  intro hw i hi
  exact (hw i (inside_iff.mp hi)).symm.trans (hu i hi)

/-- Periodic. -/
theorem Matches.periodic (hw : Matches z m w) :
    periodic z (w.col 0) = cellState w := by
  rw [cellState,cellAt,Nat.cast_zero,hw 0 (inside_zero m)]
  rfl

/-- Surface. -/
theorem Matches.surface (hu : Matches z m u) : endArea z m = surfacePair u m := by
  simp only [surfacePair,Orbit.radius,Curvature.center,hu _ (inside_left m),hu _ (inside_right m)]
  rfl

/-- End range. -/
theorem Matches.endRange (hT : T.FiniteHorizon) (hn : 0 < m)
    (hm : MeasurableSet (realized T)) (h : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (hu : Matches z m u) : endRange z m =ᵐ[endArea z m] endpointSet u m := by
  refine (endRange_ae hT hn hm h z).trans ?_
  simp only [endpointSet,positionPair,hu.labels]
  exact Filter.Eventually.of_forall fun _ => Iff.rfl

/-- Window. -/
theorem Matches.window (hT : T.FiniteHorizon) (h : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (hu : Matches z m u) : finiteWindow z m =ᵐ[T.muFlat (offset T)] Curvature.window u m := by
  refine (finiteWindow_ae hT h z m).trans (Filter.Eventually.of_forall fun x => ?_)
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hu.labels.mp hw,hw.periodic.symm⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,hu.labels.mpr hw,(hu.labels.mpr hw).periodic⟩

/-- Endpoint area formula for a finite itinerary.
The inverse agrees on every finite segment. The formula for the
density holds on every bilateral extension, which supplies almost
every pair by Lemma 262. -/
def FiniteCoordinates (z : Word T) (n : ℕ) (W : E3 × E3 → E3 × E3) (D : E3 × E3 → ℝ) :=
  Measurable W ∧ Measurable D ∧ ContinuousOn W (endRange z (n+1)) ∧
  (∀ p, Segment (some (n+1)) T z p →
    W ((p (-(↑n+1))).1,(p (↑n+1)).1) = periodic z (p 0)) ∧
  (∀ w, Matches z (n+1) w →
    D (positionPair w (n+1)) = w.cosine (-(↑n+1)) * w.cosine (↑n+1) / jac w (-(↑n+1)) (n+1+n)) ∧
  ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
    (∫⁻ x in finiteWindow z (n+1), f x ∂T.muFlat (offset T)) =
      (T.cellMeasure univ)⁻¹ * ∫⁻ y in endRange z (n+1),
        ENNReal.ofReal (D y) * f (W y) ∂endArea z (n+1)

/-- Finite flux of realized. -/
theorem finite_flux_of_realized (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (z : Word T) (n : ℕ) :
    ∃ W D, FiniteCoordinates z n W D := by
  obtain ⟨W,hW,hc,hi⟩ := finite_inverse hT z (Nat.succ_pos n)
  simp only [Nat.cast_succ] at hi
  by_cases hz : ∃ u, Matches z (n+1) u
  · obtain ⟨u,hu⟩ := hz
    obtain ⟨V,D,_,hD,_,hs,hv,hf⟩ := coordinates_of_realized hT hm u n
    refine ⟨W,D,hW,hD,hc,hi,fun w hw => (hv w (hu.labels.mp hw)).2,?_⟩
    intro f hfm
    rw [setLIntegral_congr (hu.window hT h),setLIntegral_congr
      (hu.endRange hT (Nat.succ_pos n) hm h),hu.surface,hf _ hfm]
    congr 1
    apply setLIntegral_congr_fun hs
    rintro _ ⟨w,hw,rfl⟩
    have he := hi _ (hu.labels.mpr hw).segment
    dsimp only
    rw [(hv _ hw).1,← (hu.labels.mpr hw).periodic,← he]
    simp only [positionPair,Orbit.q,Nat.cast_succ]
  have he : finiteWindow z (n+1) =ᵐ[T.muFlat (offset T)] ∅ := by
    refine (finiteWindow_ae hT h z (n+1)).trans (Filter.Eventually.of_forall fun x => ?_)
    exact ⟨fun ⟨w,hw,_⟩ => (hz ⟨w,hw⟩).elim,fun h => h.elim⟩
  refine ⟨W,fun _ => 0,hW,measurable_const,hc,hi,
    fun w hw => (hz ⟨w,hw⟩).elim,?_⟩
  intro f _
  rw [setLIntegral_congr he]
  simp

/-- Flux density on the full finite itinerary.
A finite itinerary may be empty. No bilateral extension of
either endpoint is required as a hypothesis. -/
theorem finite_flux (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    ∃ W D, FiniteCoordinates z n W D :=
  finite_flux_of_realized hT (realized_measurable hT) (ae_orbit hT) z n

/-- Almost every segment. -/
theorem almost_every_segment (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    ∀ᵐ y ∂endArea z n, ∀ p, Segment (some n) T z p →
      ((p (-(n:ℤ))).1,(p n).1) = y →
      ∃ w : Orbit T, Matches z n w ∧ EqOn w.col p (Icc (-(n:ℤ)) n) :=
  segment_lift_ae hT hn (realized_measurable hT) (ae_orbit hT) z

end Flows.Billiards3D.Section.Polygon
