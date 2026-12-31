import Flows.Billiards3D.Endpoints.EndNull

/-! # Finite itineraries measured at the center section -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature

variable {T : Table} {z : Word T} {n m k : ℕ} {i : ℤ} {x : E3 × E3} {p : States}

/-- Finite itineraries centered on the periodic section.
Labels refer to the prescribed lift, while the state at zero is
translated to the canonical cell. -/
def periodic (z : Word T) (x : E3 × E3) := flow0 (offset T) (tshift (-(z 0).2) x)
/-- Unroll. -/
def unroll (z : Word T) (x : E3 × E3) := tshift (z 0).2 (flow0 (-offset T) x)
/-- Finite window. -/
def finiteWindow (z : Word T) (m : ℕ) := {x | ∃ p, Segment (some m) T z p ∧ periodic z (p 0) = x}
/-- Mid. -/
def mid (z : Word T) (m : ℕ) (x : E3 × E3) := periodic z (T.F^[m] x)

/-- Unroll periodic. -/
theorem unroll_periodic (z : Word T) (x : E3 × E3) : unroll z (periodic z x) = x := by
  have h := lattice_sub 0 (z 0).2
  simp only [zero_sub,lattice_zero] at h
  rw [unroll,periodic,flow0_flow0,add_neg_cancel,flow0_zero']
  simp [tshift,h]

/-- Periodic continuous. -/
theorem periodic_continuous (z : Word T) : Continuous (periodic z) :=
  (continuous_flow0 _).comp (by unfold tshift; fun_prop)

/-- Mid measurable. -/
theorem mid_measurable (z : Word T) (n : ℕ) : Measurable (mid z n) :=
  (periodic_continuous z).measurable.comp (Table.measurable_F.iterate _)

/-- Passage shorten. -/
theorem passage_shorten (hx : x ∈ passage z i k) (hm : m ≤ k) : x ∈ passage z i m := by
  induction m generalizing x i k with
  | zero => exact passage_start hx
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [passage,mem_ofPred_eq] at hx
      exact ⟨hx.1,hx.2.1,hx.2.2.1,ih hx.2.2.2 (by omega)⟩

/-- Mid continuous. -/
theorem mid_continuous (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    ContinuousOn (mid z n) (passage z (-(n:ℤ)) (n+n)) := by
  intro x hx
  have hh := passage_shorten hx (Nat.le_add_right n n)
  exact (periodic_continuous z).continuousAt.comp_continuousWithinAt
    ((passage_open hT hh).2.mono (fun _ h => (passage_start h).1))

/-- Mid injective. -/
theorem mid_injective (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    InjOn (mid z n) (passage z (-(n:ℤ)) (n+n)) := by
  intro x hx y hy he
  exact strict_iterate_inj hT n (passage_start hx).1 (passage_start hy).1
    (Function.LeftInverse.injective (unroll_periodic z) he)

/-- Record middle. -/
theorem record_middle (n : ℕ) (x : E3 × E3) : record T n x 0 = T.F^[n] x := by
  simp [record]

/-- Inside zero. -/
theorem inside_zero (n : ℕ) : Inside (some n) 0 := inside_iff.mpr ⟨by omega,by omega⟩

/-- Middle. -/
theorem Segment.middle (hT : T.FiniteHorizon) (h : Segment (some n) T z p) :
    T.F^[n] (p (-(n:ℤ))) = p 0 := by
  simpa only [record_middle] using h.record_eq hT (inside_zero n)

/-- Finite window eq. -/
theorem finiteWindow_eq (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    finiteWindow z n = mid z n '' passage z (-(n:ℤ)) (n+n) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,hp.passage_mem,congrArg (periodic z) (hp.middle hT)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,record_segment hT hx,congrArg (periodic z) (record_middle n x)⟩

/-- Finite window measurable. -/
theorem finiteWindow_measurable (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    MeasurableSet (finiteWindow z n) := by
  rw [finiteWindow_eq hT]
  exact (passage_measurable hT _ _ _).image_of_continuousOn_injOn
    (mid_continuous hT z n) (mid_injective hT z n)

/-- Lift middle. -/
theorem Segment.lift_middle (hT : T.FiniteHorizon) (hp : Segment (some n) T z p)
    (h : p 0 ∈ realized T) :
    ∃ w : Orbit T, Matches z n w ∧ EqOn w.col p (Icc (-(n:ℤ)) n) := by
  apply hp.lift
  obtain ⟨w,hw⟩ := h
  refine ⟨w.shift (-(n:ℤ)),?_⟩
  change w.col (-(n:ℤ)+0) = _
  rw [add_zero]
  apply strict_iterate_inj hT n (w.outgoing _) (hp.outgoing _ (inside_left n))
  rw [w.iterate,neg_add_cancel,hp.middle hT,hw]

/-- Unroll realized. -/
theorem unroll_realized (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (hT : T.FiniteHorizon)
    (z : Word T) : ∀ᵐ x ∂T.muFlat (offset T), unroll z x ∈ realized T := by
  rw [Table.muFlat_eq (offset_separation hT) (offset_lt hT)]
  have he : ∀ᵐ x ∂T.mu, unroll z (flow0 (offset T) x) ∈ realized T := by
    filter_upwards [h] with x hx
    obtain ⟨w,rfl⟩ := hx
    rw [unroll,flow0_flow0,add_neg_cancel,flow0_zero']
    exact ⟨w.translate (z 0).2,rfl⟩
  have hi : Function.Injective (flow0 (offset T) : E3 × E3 → E3 × E3) := by
    intro x y he
    have hh := congrArg (flow0 (-offset T)) he
    rwa [flow0_flow0,flow0_flow0,add_neg_cancel,flow0_zero',flow0_zero'] at hh
  exact ((continuous_flow0 _).measurableEmbedding hi).ae_map_iff.mpr he

/-- Finite window ae. -/
theorem finiteWindow_ae (hT : T.FiniteHorizon) (h : ∀ᵐ x ∂T.mu, x ∈ realized T)
    (z : Word T) (n : ℕ) :
    finiteWindow z n =ᵐ[T.muFlat (offset T)]
      {x | ∃ w, Matches z n w ∧ periodic z (w.col 0) = x} := by
  filter_upwards [unroll_realized h hT z] with x hx
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [unroll_periodic] at hx
    obtain ⟨w,hw,he⟩ := hp.lift_middle hT hx
    exact ⟨w,hw,congrArg (periodic z) (he (inside_iff.mp (inside_zero n)))⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨_,hw.segment,rfl⟩

/-- The centered inverse at all finite endpoint pairs.
The inverse is continuous on the whole range, including the pairs
whose finite segment has an exterior tangency. -/
theorem finite_inverse (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    ∃ W : E3 × E3 → E3 × E3, Measurable W ∧ ContinuousOn W (endRange z n) ∧
      ∀ p, Segment (some n) T z p → W ((p (-(n:ℤ))).1,(p n).1) = periodic z (p 0) := by
  obtain ⟨V,hV,hc,he⟩ := ends_inverse hT z hn
  refine ⟨mid z n ∘ V,(mid_measurable z n).comp hV,
    (mid_continuous hT z n).comp hc ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he _ hx]
    exact hx
  intro p hp
  have ht := hp.record_eq hT (inside_right n)
  rw [record_end] at ht
  have hh := he _ hp.passage_mem
  rw [ends,ht] at hh
  rw [Function.comp_apply,hh,mid,hp.middle hT]

/-- End range ae. -/
theorem endRange_ae (hT : T.FiniteHorizon) (hn : 0 < n)
    (hm : MeasurableSet (realized T)) (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (z : Word T) :
    endRange z n =ᵐ[endArea z n]
      {y | ∃ w, Matches z n w ∧ (w.q (-(n:ℤ)),w.q n) = y} := by
  rw [endRange_eq hT]
  filter_upwards [segment_lift_ae hT hn hm h z] with y hy
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨w,hw,hh⟩ := hy p hp he
    refine ⟨w,hw,?_⟩
    rw [Orbit.q,Orbit.q,hh (inside_iff.mp (inside_left n)),hh (inside_iff.mp (inside_right n))]
    exact he
  rintro ⟨w,hw,rfl⟩
  exact ⟨_,hw.segment,rfl⟩
end Flows.Billiards3D.Section.Polygon
