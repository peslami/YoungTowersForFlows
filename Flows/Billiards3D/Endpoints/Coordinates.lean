import Flows.Billiards3D.Endpoints.EndpointIntegral
import Flows.Billiards3D.Endpoints.SectionFlux

/-! # Symmetric endpoint coordinates with the origin at the intermediate collision -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w : Orbit T} {n : ℕ}

/-- Route shift. -/
theorem route_shift (w : Orbit T) (a : ℤ) (n : ℕ) :
    route (w.shift a) 0 n = route w a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [route,route,ih,zero_add]
    have he : arrival (w.shift a) n = arrival w (a+n) := by
      change (fun x => (colPoint (center w (a+(n+1))) (w.radius (a+(n+1))) x,
        colVel (center w (a+(n+1))) (w.radius (a+(n+1))) x)) = _
      rw [← add_assoc]
      rfl
    rw [he]

/-- Jac shift. -/
theorem jac_shift (w : Orbit T) (a : ℤ) (n : ℕ) :
    jac (w.shift a) 0 n = jac w a n := by
  have h := terminal_area (w.shift a) 0 n
  have ht : terminal (w.shift a) 0 n = terminal w a n := by
    funext v
    rw [terminal,route_shift]
    change (route w a (n+1) (w.q (a+0),v)).1 = _
    rw [add_zero]
    rfl
  rw [ht] at h
  change area (w.v (a+0)) (w.normal (a+(0+n+1))) (fderiv ℝ (terminal w a n) (w.v (a+0))) =
    jac (w.shift a) 0 n / w.cosine (a+(0+n+1)) at h
  rw [add_zero,zero_add,← add_assoc,terminal_area] at h
  exact (div_left_inj₀ (w.cosine_pos _).ne').mp h.symm

/-- Agreement from −n to n with a common choice of lift. -/
def MatchWindow (z : Orbit T) (n : ℕ) (w : Orbit T) :=
  ∀ j ∈ Icc (-(n:ℤ)) (n:ℤ), z.ball j = w.ball j

/-- Shift ball. -/
theorem shift_ball (w : Orbit T) (a j : ℤ) : (w.shift a).ball j = w.ball (a+j) := rfl
/-- Shift col. -/
theorem shift_col (w : Orbit T) (a j : ℤ) : (w.shift a).col j = w.col (a+j) := rfl
/-- Shift q. -/
theorem shift_q (w : Orbit T) (a j : ℤ) : (w.shift a).q j = w.q (a+j) := rfl
/-- Shift cosine. -/
theorem shift_cosine (w : Orbit T) (a j : ℤ) : (w.shift a).cosine j = w.cosine (a+j) := rfl

/-- Shifted chain. -/
theorem shifted_chain (a : ℤ) (k : ℕ) :
    SameChain (z.shift a) k (w.shift a) ↔
      ∀ j ∈ Icc a (a+k+1), z.ball j = w.ball j := by
  unfold SameChain
  simp only [shift_ball]
  constructor
  · intro h j hj
    rw [mem_Icc] at hj
    have hk := h (j-a) ⟨by omega,by omega⟩
    rw [show a+(j-a)=j by omega] at hk
    exact hk
  rintro h j ⟨hj,hk⟩
  exact h (a+j) ⟨by omega,by omega⟩

/-- Chain iff. -/
theorem MatchWindow.chain_iff :
    SameChain (z.shift (-(↑n+1))) (n+1+n) (w.shift (-(↑n+1))) ↔ MatchWindow z (n+1) w := by
  rw [shifted_chain,MatchWindow,Nat.cast_succ,
    show -(↑n+1)+↑(n+1+n)+1 = ↑n+1 by omega]

/-- Endpoints. -/
theorem MatchWindow.endpoints (h : MatchWindow z (n+1) w) :
    endpointMap (z.shift (-(↑n+1))) (n+1+n) (w.col (-(↑n+1))) =
      (w.q (-(↑n+1)),w.q (↑n+1)) := by
  have he := (chain_iff.mpr h).endpoint
  rw [shift_col,shift_q,shift_q] at he
  rwa [add_zero,show -(↑n+1)+(↑(n+1+n)+1) = ↑n+1 by omega] at he

/-- Density. -/
theorem MatchWindow.density (h : MatchWindow z (n+1) w) :
    pairDensity (z.shift (-(↑n+1))) (n+1+n) (w.col (-(↑n+1))) =
      w.cosine (-(↑n+1)) * w.cosine (↑n+1) / jac w (-(↑n+1)) (n+1+n) := by
  have he := (chain_iff.mpr h).density
  rw [jac_shift] at he
  rw [shift_col,shift_cosine,shift_cosine] at he
  rwa [add_zero,show -(↑n+1)+(↑(n+1+n)+1) = ↑n+1 by omega] at he


/-- Lift at cell at. -/
theorem liftAt_cellAt (z : Orbit T) (m : ℕ) (x : E3 × E3) :
    liftAt z m (cellAt z m x) = x := by
  have he (a : Fin 3 → ℤ) (y : E3 × E3) : tshift a (tshift (-a) y) = y := by
    have h := lattice_sub 0 a
    simp only [zero_sub,lattice_zero] at h
    simp [tshift,h]
  rw [liftAt,cellAt,flow0_flow0,add_neg_cancel,flow0_zero',he]

/-- Shifted chain eq. -/
theorem shifted_chain_eq (z : Orbit T) (a : ℤ) (k : ℕ) :
    chain (z.shift a) k =
      {x | ∃ w : Orbit T, SameChain (z.shift a) k (w.shift a) ∧ w.col a = x} := by
  ext x
  constructor
  · rintro ⟨w,h,rfl⟩
    refine ⟨w.shift (-a),?_,by rw [shift_col,neg_add_cancel]⟩
    rw [w.shift_shift,neg_add_cancel,w.shift_zero]
    exact h
  rintro ⟨w,h,rfl⟩
  exact ⟨w.shift a,h,by rw [shift_col,add_zero]⟩

/-- Chain eq. -/
theorem MatchWindow.chain_eq (z : Orbit T) (n : ℕ) :
    chain (z.shift (-(↑n+1))) (n+1+n) =
      {x | ∃ w, MatchWindow z (n+1) w ∧ w.col (-(↑n+1)) = x} := by
  rw [shifted_chain_eq]
  simp only [chain_iff]

/-- Centered eq. -/
theorem MatchWindow.centered_eq (z : Orbit T) (n : ℕ) :
    let u := z.shift (-(↑n+1))
    centeredChain u (n+1+n) (n+1) =
      {x | ∃ w, MatchWindow z (n+1) w ∧ cellAt u (n+1) (w.col 0) = x} := by
  intro u
  have he (w : Orbit T) : T.F^[n+1] (w.col (-(↑n+1))) = w.col 0 := by
    rw [w.iterate,Nat.cast_succ,neg_add_cancel]
  ext x
  rw [centeredChain,chain_eq]
  constructor
  · rintro ⟨_,⟨w,h,rfl⟩,hh⟩
    rw [he] at hh
    exact ⟨w,h,by rw [hh,cellAt_liftAt]⟩
  rintro ⟨w,h,rfl⟩
  exact ⟨_,⟨w,h,rfl⟩,by rw [he,liftAt_cellAt]⟩

/-- Pairs eq. -/
theorem MatchWindow.pairs_eq (z : Orbit T) (n : ℕ) :
    pairs (z.shift (-(↑n+1))) (n+1+n) =
      {x | ∃ w, MatchWindow z (n+1) w ∧ (w.q (-(↑n+1)),w.q (↑n+1)) = x} := by
  ext x
  rw [pairs,chain_eq]
  constructor
  · rintro ⟨_,⟨w,h,rfl⟩,rfl⟩
    exact ⟨w,h,h.endpoints.symm⟩
  rintro ⟨w,h,rfl⟩
  exact ⟨_,⟨w,h,rfl⟩,h.endpoints⟩

/-- The section and the two endpoint spheres.
The section point is translated to the canonical cell after the
collision at zero. The endpoint coordinates keep the prescribed lift. -/
def cellState (w : Orbit T) := cellAt w 0 (w.col 0)
/-- Position pair. -/
def positionPair (w : Orbit T) (m : ℕ) := (w.q (-(m:ℤ)),w.q m)
/-- Window. -/
def window (z : Orbit T) (m : ℕ) := {x | ∃ w, MatchWindow z m w ∧ cellState w = x}
/-- Endpoint set. -/
def endpointSet (z : Orbit T) (m : ℕ) := {x | ∃ w, MatchWindow z m w ∧ positionPair w m = x}
/-- Surface pair. -/
def surfacePair (z : Orbit T) (m : ℕ) :=
  (sphereArea (center z (-(m:ℤ))) (z.radius (-(m:ℤ)))).prod
    (sphereArea (center z m) (z.radius m))

/-- Cell. -/
theorem MatchWindow.cell (h : MatchWindow z (n+1) w) :
    cellAt (z.shift (-(↑n+1))) (n+1) (w.col 0) = cellState w := by
  rw [cellState,cellAt,cellAt,shift_ball,Nat.cast_zero,Nat.cast_succ,neg_add_cancel,h 0 ⟨by omega,by omega⟩]

/-- Window eq. -/
theorem window_eq (z : Orbit T) (n : ℕ) :
    centeredChain (z.shift (-(↑n+1))) (n+1+n) (n+1) = window z (n+1) := by
  rw [MatchWindow.centered_eq]
  ext x
  exact ⟨fun ⟨w,h,he⟩ => ⟨w,h,h.cell.symm.trans he⟩,fun ⟨w,h,he⟩ => ⟨w,h,h.cell.trans he⟩⟩

/-- Endpoint set eq. -/
theorem endpointSet_eq (z : Orbit T) (n : ℕ) :
    pairs (z.shift (-(↑n+1))) (n+1+n) = endpointSet z (n+1) := by
  rw [MatchWindow.pairs_eq,endpointSet]
  simp only [positionPair,Nat.cast_succ]

/-- Surface pair eq. -/
theorem surfacePair_eq (z : Orbit T) (n : ℕ) :
    pairArea (z.shift (-(↑n+1))) (n+1+n) = surfacePair z (n+1) := by
  simp only [pairArea,surfacePair,center,Orbit.radius,shift_ball,add_zero,
    show -(↑n+1)+(↑(n+1+n)+1) = ↑n+1 by omega,Nat.cast_succ]

/-- Flux in the two endpoint coordinates.
There are n+1 flights from the midpoint to each endpoint. -/
def Coordinates (z : Orbit T) (n : ℕ) (W : E3 × E3 → E3 × E3) (D : E3 × E3 → ℝ) :=
  Measurable W ∧ Measurable D ∧ MeasurableSet (window z (n+1)) ∧
  MeasurableSet (endpointSet z (n+1)) ∧
  (∀ w, MatchWindow z (n+1) w → W (positionPair w (n+1)) = cellState w ∧
    D (positionPair w (n+1)) = w.cosine (-(↑n+1)) * w.cosine (↑n+1) / jac w (-(↑n+1)) (n+1+n)) ∧
  ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
    (∫⁻ x in window z (n+1), f x ∂T.muFlat (offset T)) =
      (T.cellMeasure univ)⁻¹ * ∫⁻ y in endpointSet z (n+1),
        ENNReal.ofReal (D y) * f (W y) ∂surfacePair z (n+1)

/-- Coordinates of realized. -/
theorem coordinates_of_realized (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (n : ℕ) : ∃ W D, Coordinates z n W D := by
  let u := z.shift (-(↑n+1))
  obtain ⟨V,hV,hi⟩ := endpointMap_inverse hm u (n+1+n)
  refine ⟨fun x => cellAt u (n+1) (T.F^[n+1] (V x)),pairDensity u (n+1+n) ∘ V,
    (cellAt_measurable u (n+1)).comp ((Table.measurable_F.iterate _).comp hV),
    (pairDensity_measurable hm u _).comp hV,?_,?_,?_,?_⟩
  · rw [← window_eq]
    exact centeredChain_measurable hT hm _ _ _
  · rw [← endpointSet_eq]
    exact pairs_measurable hm _ _
  · intro w h
    have hw : w.col (-(↑n+1)) ∈ chain u (n+1+n) := by
      rw [MatchWindow.chain_eq]
      exact ⟨w,h,rfl⟩
    have hinv := hi _ hw
    rw [h.endpoints] at hinv
    dsimp only [Function.comp_apply,positionPair]
    rw [Nat.cast_succ,hinv,w.iterate,Nat.cast_succ,neg_add_cancel]
    exact ⟨h.cell,h.density⟩
  intro f hf
  rw [← window_eq,← endpointSet_eq,← surfacePair_eq]
  exact section_flux hT hm (by omega) hV hi hf

/-- Flux density for the symmetric window.
The orbit extends in both directions. The coordinates use two
distinct positions in the itinerary, at indices −(n+1) and n+1. -/
theorem coordinates (hT : T.FiniteHorizon) (z : Orbit T) (n : ℕ) :
    ∃ W D, Coordinates z n W D :=
  coordinates_of_realized hT (realized_measurable hT) z n

end Flows.Billiards3D.Section.Curvature
