import Flows.Billiards3D.Endpoints.Shots
import Flows.Billiards3D.Exchange.Splice

/-! # the endpoint estimate and Passing between finite and bilateral itineraries in area -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature

variable {T : Table} {z : Word T} {n : ℕ} {s : Set (E3 × E3)}

/-- Product area for the initial and terminal labels.
No continuation of the prescribed word is assumed. -/
def obstacleArea (a : Label T) := sphereArea (T.ctr a.1 a.2) (T.radius a.1)
/-- End area. -/
def endArea (z : Word T) (n : ℕ) :=
  (obstacleArea (z (-(n:ℤ)))).prod (obstacleArea (z n))

/-- Fiber null. -/
theorem fiber_null {a : Label T} (ha : s ⊆ T.onO a) (hp : s ⊆ T.MPos)
    (h₀ : T.outO a s = 0) :
    ∀ᵐ q ∂obstacleArea a, Billiard3D.area (Prod.mk q ⁻¹' s) = 0 := by
  rw [Table.outO,outMeasure,withDensity_apply_eq_zero measurable_outDensity] at h₀
  have he : ((obstacleArea a).prod Billiard3D.area) s = 0 := by
    refine measure_mono_null ?_ h₀
    intro x hx
    refine ⟨?_,hx⟩
    have h := (Table.mem_MPos_iff.mp (hp hx)).2
    have hu : ‖x.1 - T.ctr a.1 a.2‖ = T.radius a.1 := ha hx
    rw [Table.nrm_eq hu] at h
    exact (ENNReal.ofReal_pos.mpr h).ne'
  exact Measure.measure_ae_null_of_prod_null he

/-- Ends fiber. -/
theorem ends_fiber (hT : T.FiniteHorizon) (h : s ⊆ passage z (-(n:ℤ)) (n+n)) (q : E3) :
    Prod.mk q ⁻¹' (ends T n '' s) = target z n q '' (Prod.mk q ⁻¹' s) := by
  ext y
  constructor
  · rintro ⟨⟨q',v⟩,hv,he⟩
    rw [target_ends hT (h hv)] at he
    obtain ⟨rfl,hq⟩ := Prod.mk.inj he
    exact ⟨v,hv,hq⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,hv,target_ends hT (h hv)⟩

/-- The endpoint map preserves null sets in the forward direction.
Integrate direction first at each fixed initial point. -/
theorem ends_null (hT : T.FiniteHorizon) (hn : 0 < n)
    (hs : MeasurableSet s) (h : s ⊆ passage z (-(n:ℤ)) (n+n))
    (h₀ : T.outO (z (-(n:ℤ))) s = 0) :
    endArea z n (ends T n '' s) = 0 := by
  have ht := hs.image_of_continuousOn_injOn ((ends_continuous hT z n).mono h)
    ((ends_injective hT z hn).mono h)
  have h₁ := fiber_null (fun _ hx => (passage_start (h hx)).2)
    (fun _ hx => (passage_start (h hx)).1) h₀
  unfold endArea obstacleArea
  rw [Measure.prod_apply ht]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h₁] with q hq
  rw [ends_fiber hT h q]
  exact target_null hT hn (hs.preimage measurable_prodMk_left) (fun _ hv => h hv) hq

/-- Lifted null. -/
theorem lifted_null (hm : MeasurableSet (realized T))
    (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (a : Label T) :
    T.outO a (T.onO a ∩ (realized T)ᶜ) = 0 := by
  let s := T.onO a ∩ (realized T)ᶜ
  have hs : MeasurableSet s := (Table.measurableSet_onO a).inter hm.compl
  have hh := lifted_cell a hs inter_subset_left (f := fun _ => 1) measurable_const
  have he : (∫⁻ x, s.indicator (fun _ => 1) (tshift a.2 x) ∂T.mu) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with x hx
    obtain ⟨w,rfl⟩ := hx
    exact indicator_of_notMem (fun hu : tshift a.2 (w.col 0) ∈ s =>
      hu.2 ⟨w.translate a.2,rfl⟩) _
  rw [he,setLIntegral_one] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (ENNReal.inv_ne_zero.mpr Table.cell_lt_top.ne)

/-- Almost every endpoint pair of a finite segment is attained on a bilateral orbit.
Both the past and the future extension avoid all intervening tangencies. -/
theorem ends_realized (hT : T.FiniteHorizon) (hn : 0 < n)
    (hm : MeasurableSet (realized T)) (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (z : Word T) :
    ∀ᵐ y ∂endArea z n, y ∈ endRange z n →
      ∃ x ∈ passage z (-(n:ℤ)) (n+n), x ∈ realized T ∧ ends T n x = y := by
  let s := passage z (-(n:ℤ)) (n+n) ∩ (realized T)ᶜ
  have hs : MeasurableSet s := (passage_measurable hT z _ _).inter hm.compl
  have h₀ : T.outO (z (-(n:ℤ))) s = 0 :=
    measure_mono_null (show s ⊆ T.onO (z (-(n:ℤ))) ∩ (realized T)ᶜ from
      fun _ hx => ⟨(passage_start hx.1).2,hx.2⟩) (lifted_null hm h (z (-(n:ℤ))))
  have h₁ := ends_null hT hn hs (show s ⊆ passage z (-(n:ℤ)) (n+n) from inter_subset_left) h₀
  filter_upwards [show ∀ᵐ y ∂endArea z n, y ∉ ends T n '' s from ae_iff.mpr (by simp only [not_not]; exact h₁)] with y hy
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,Classical.byContradiction fun h' => hy ⟨x,⟨hx,h'⟩,rfl⟩,rfl⟩

/-- Inside iff. -/
theorem inside_iff {i : ℤ} : Inside (some n) i ↔ -(n:ℤ) ≤ i ∧ i ≤ n := by
  refine ⟨fun h => h _ rfl,?_⟩
  rintro h _ he
  cases he
  exact h

/-- A bilateral regular orbit with a prescribed finite word.
The labels include both endpoints in one common lift. -/
def Matches (z : Word T) (n : ℕ) (w : Orbit T) :=
  ∀ j, Inside (some n) j → w.ball j = z j

/-- Segment. -/
theorem Matches.segment {w : Orbit T} (h : Matches z n w) :
    Segment (some n) T z w.col := by
  exact ⟨fun i hi => by rw [← h i hi]; exact w.sphere _,fun i _ => w.outgoing i,
    fun i _ => w.hit i,fun i _ => w.clear i,fun i _ => w.step i⟩

/-- Lift. -/
theorem Segment.lift {p : States} (hp : Segment (some n) T z p)
    (h : p (-(n:ℤ)) ∈ realized T) :
    ∃ w : Orbit T, Matches z n w ∧ EqOn w.col p (Icc (-(n:ℤ)) n) := by
  obtain ⟨u,hu⟩ := h
  let w := u.shift n
  have he (i) (hi : Inside (some n) i) : w.col i = p i := by
    have h₀ := inside_iff.mp hi
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = -(n:ℤ)+k := ⟨(i+n).toNat,by omega⟩
    change u.col ((n:ℤ)+(-(n:ℤ)+k)) = _
    rw [show (n:ℤ)+(-(n:ℤ)+k) = 0+k by omega,← u.iterate,hu]
    clear h₀
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc] at hi ⊢
      have hj : Inside (some n) (-(n:ℤ)+k) := inside_iff.mpr (by
        have := inside_iff.mp hi
        omega)
      rw [Function.iterate_succ_apply',ih hj,hp.step _ ⟨hj,hi⟩]
  refine ⟨w,?_,fun i hi => he i (inside_iff.mpr hi)⟩
  intro i hi
  exact Table.onO_unique (show w.col i ∈ T.onO (w.ball i) from w.sphere _)
    (by rw [he i hi]; exact hp.sphere _ hi)

/-- Every finite segment over almost every pair extends.
This formulation also applies to the two finite segments used for exchange. -/
theorem segment_lift_ae (hT : T.FiniteHorizon) (hn : 0 < n)
    (hm : MeasurableSet (realized T)) (h : ∀ᵐ x ∂T.mu, x ∈ realized T) (z : Word T) :
    ∀ᵐ y ∂endArea z n, ∀ p, Segment (some n) T z p →
      ((p (-(n:ℤ))).1,(p n).1) = y →
      ∃ w : Orbit T, Matches z n w ∧ EqOn w.col p (Icc (-(n:ℤ)) n) := by
  filter_upwards [ends_realized hT hn hm h z] with y hy
  intro p hp he
  apply hp.lift
  have he' : ends T n (p (-(n:ℤ))) = y := by
    have ht := hp.record_eq hT (inside_right n)
    rw [record_end] at ht
    rw [ends,ht,he]
  obtain ⟨x,hx,hx',he''⟩ := hy ⟨_,hp.passage_mem,he'⟩
  rwa [ends_injective hT z hn hp.passage_mem hx (he'.trans he''.symm)]
end Flows.Billiards3D.Section.Polygon
