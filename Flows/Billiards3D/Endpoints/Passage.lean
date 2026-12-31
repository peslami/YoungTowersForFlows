import Flows.Billiards3D.Endpoints.SectionFlux
import Flows.Billiards3D.Exchange.Segment
import Flows.Billiards3D.Endpoints.Bilateral

/-! # Open finite itineraries on the section of strictly outgoing states -/

open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {z : Word T} {n k : ℕ} {i : ℤ} {x : E3 × E3}

/-- Strict hit. -/
theorem strict_hit (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) : T.HasCol x :=
  Table.hasCol_of_finiteHorizon hT (Table.M_subset_Omega (Table.MPos_subset_M hx))

/-- Strict step. -/
theorem strict_step (hT : T.FiniteHorizon) : MapsTo T.F T.MPos T.MPos :=
  fun _ hx => Table.F_mem_MPos (Table.MPos_subset_M hx) (strict_hit hT hx)

/-- Openness of one clear flight at the starting collision.
Flow a fixed distance before applying the off-boundary result. -/
theorem strict_open (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) (hn : T.NoTang x) :
    (∀ᶠ y in 𝓝[T.MPos] x, T.NoTang y) ∧ ContinuousWithinAt T.F T.MPos x := by
  have hg := offset_separation hT
  have hs := offset_lt hT
  have hp := offset_pos hT
  have hb (y) (hy : y ∈ T.MPos) :=
    hg.flow0_mem_sigma hs (Table.MPos_subset_M hy)
  have hv (y) (hy : y ∈ T.MPos) := (Table.sigma_subset_Omega hp.le (hb y hy)).2.1
  have hc := Table.hasCol_of_finiteHorizon hT (Table.sigma_subset_Omega hp.le (hb x hx))
  have he (y) (hy : y ∈ T.MPos) :=
    hg.noTang_flow0 hp hs (Table.MPos_subset_M hy) (strict_hit hT hy)
  obtain ⟨h₁,h₂⟩ := Table.continuousWithinAt_F (hv x hx)
    (hg.sigma_out hp hs (hb x hx)) hc ((he x hx).mpr hn)
  have ht := (continuous_flow0 (offset T)).continuousWithinAt (x := x) (s := T.MPos)
  have hm : MapsTo (flow0 (offset T)) T.MPos {y | ‖y.2‖ = 1} := fun _ hy => hv _ hy
  have hh (y) (hy : y ∈ T.MPos) :=
    hg.F_flow0 hp.le hs (Table.MPos_subset_M hy) (strict_hit hT hy)
  constructor
  · filter_upwards [(ht.tendsto_nhdsWithin hm).eventually h₁,self_mem_nhdsWithin]
      with y hy hy'
    exact (he y hy').mp hy.2
  exact (h₂.comp ht hm).congr (fun y hy => (hh y hy).symm) (hh x hx).symm

/-- A lifted finite itinerary starting at index i.
No flight outside the given interval is tested. -/
def passage (z : Word T) (i : ℤ) : ℕ → Set (E3 × E3)
  | 0 => {x | x ∈ T.MPos ∧ x ∈ T.onO (z i)}
  | k+1 => {x | x ∈ T.MPos ∧ x ∈ T.onO (z i) ∧ T.NoTang x ∧ T.F x ∈ passage z (i+1) k}

/-- Passage start. -/
theorem passage_start (hx : x ∈ passage z i k) : x ∈ T.MPos ∧ x ∈ T.onO (z i) := by
  cases k
  · exact hx
  exact ⟨hx.1,hx.2.1⟩

/-- Passage open. -/
theorem passage_open (hT : T.FiniteHorizon) (hx : x ∈ passage z i k) :
    (∀ᶠ y in 𝓝[T.MPos] x, y ∈ passage z i k) ∧ ContinuousWithinAt T.F^[k] T.MPos x := by
  induction k generalizing i x with
  | zero =>
    have h := (offset_separation hT).eventually_obs (x := x) (i := (z i).1) (w := (z i).2)
      (passage_start hx).2
    refine ⟨?_,continuousWithinAt_id⟩
    filter_upwards [self_mem_nhdsWithin,h.filter_mono (nhdsWithin_mono _ Table.MPos_subset_M)]
      with y hy ht
    exact ⟨hy,ht⟩
  | succ k ih =>
    have h := (offset_separation hT).eventually_obs (x := x) (i := (z i).1) (w := (z i).2)
      (passage_start hx).2
    rw [passage,mem_ofPred_eq] at hx
    obtain ⟨h₁,h₂⟩ := strict_open hT hx.1 hx.2.2.1
    obtain ⟨h₃,h₄⟩ := ih hx.2.2.2
    have ht := (h₂.tendsto_nhdsWithin (strict_step hT)).eventually h₃
    rw [Function.iterate_succ]
    refine ⟨?_,h₄.comp h₂ (strict_step hT)⟩
    filter_upwards [self_mem_nhdsWithin,h.filter_mono (nhdsWithin_mono _ Table.MPos_subset_M),
      h₁,ht] with y hy hy₁ hy₂ hy₃
    exact ⟨hy,hy₁,hy₂,hy₃⟩

/-- Passage measurable. -/
theorem passage_measurable (hT : T.FiniteHorizon) (z : Word T) (i : ℤ) (k : ℕ) :
    MeasurableSet (passage z i k) := by
  have h : passage z i k = T.MPos ∩ interior (T.MPosᶜ ∪ passage z i k) := by
    ext x
    constructor
    · intro hx
      refine ⟨(passage_start hx).1,mem_interior_iff_mem_nhds.mpr ?_⟩
      obtain ⟨u,hu,hu',hs⟩ := mem_nhdsWithin.mp (passage_open hT hx).1
      exact mem_of_superset (hu.mem_nhds hu') fun y hy => by
        by_cases he : y ∈ T.MPos
        · exact Or.inr (hs ⟨hy,he⟩)
        exact Or.inl he
    rintro ⟨hx,hx'⟩
    exact (interior_subset hx').resolve_left (not_not.mpr hx)
  rw [h]
  exact (section_meas T).inter isOpen_interior.measurableSet


/-- Passage tail. -/
theorem passage_tail (hx : x ∈ passage z i k) {m : ℕ} (hm : m ≤ k) :
    T.F^[m] x ∈ passage z (i+m) (k-m) := by
  induction m generalizing i k x with
  | zero => simpa using hx
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply,Nat.cast_succ,
        show i+((m:ℤ)+1) = i+1+m by omega,Nat.succ_sub_succ_eq_sub]
      exact ih (show T.F x ∈ passage z (i+1) k from hx.2.2.2) (by omega)

/-- Positions and velocities indexed from the middle.
Only indices in the closed interval from −n to n are used. -/
def record (T : Table) (n : ℕ) (x : E3 × E3) (j : ℤ) :=
  T.F^[(j+n).toNat] x

/-- Record start. -/
theorem record_start (n : ℕ) (x : E3 × E3) : record T n x (-(n:ℤ)) = x := by
  simp [record]

/-- Record end. -/
theorem record_end (n : ℕ) (x : E3 × E3) : record T n x n = T.F^[n+n] x := by
  rw [record,show ((n:ℤ)+n).toNat = n+n by omega]

/-- Record step. -/
theorem record_step (hi : Inside (some n) i) (x : E3 × E3) :
    T.F (record T n x i) = record T n x (i+1) := by
  have h := hi _ rfl
  rw [record,record,show (i+1+n).toNat = (i+n).toNat+1 by omega,Function.iterate_succ_apply']

/-- Record tail. -/
theorem record_tail (hx : x ∈ passage z (-(n:ℤ)) (n+n)) (hi : Inside (some n) i) :
    record T n x i ∈ passage z i (n+n-(i+n).toNat) := by
  have h := hi _ rfl
  have he := passage_tail hx (m := (i+n).toNat) (by omega)
  rwa [show -(n:ℤ)+↑(i+n).toNat = i by omega] at he

/-- Record segment. -/
theorem record_segment (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    Segment (some n) T z (record T n x) := by
  have hh (j) (hj : Inside (some n) j) := passage_start (record_tail hx hj)
  refine ⟨fun _ hj => (hh _ hj).2,fun _ hj => (hh _ hj).1,
    fun _ hj => strict_hit hT (hh _ hj.1).1,?_,fun _ hj => record_step hj.1 x⟩
  intro j hj
  have h := record_tail hx hj.1
  have h₁ := hj.1 _ rfl
  have h₂ := hj.2 _ rfl
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n+n-(j+n).toNat = k+1 := ⟨n+n-(j+n).toNat-1,by omega⟩
  rw [hk,passage,mem_ofPred_eq] at h
  exact h.2.2.1

/-- Passage on. -/
theorem Segment.passage_on {p : States} (hp : Segment (some n) T z p)
    (hi : -(n:ℤ) ≤ i) (hk : i+k ≤ n) : p i ∈ passage z i k := by
  have ha : Inside (some n) i := by
    rintro _ h
    cases h
    omega
  induction k generalizing i with
  | zero => exact ⟨hp.outgoing _ ha,hp.sphere _ ha⟩
  | succ k ih =>
    have hb : Inside (some n) (i+1) := by
      rintro _ h
      cases h
      omega
    refine ⟨hp.outgoing _ ha,hp.sphere _ ha,hp.clear _ ⟨ha,hb⟩,?_⟩
    rw [hp.step _ ⟨ha,hb⟩]
    exact ih (by omega) (by omega) hb

/-- Passage mem. -/
theorem Segment.passage_mem {p : States} (hp : Segment (some n) T z p) :
    p (-(n:ℤ)) ∈ passage z (-(n:ℤ)) (n+n) := hp.passage_on le_rfl (by omega)

/-- Record eq. -/
theorem Segment.record_eq (hT : T.FiniteHorizon) {p : States} (hp : Segment (some n) T z p)
    (hi : Inside (some n) i) : record T n (p (-(n:ℤ))) i = p i := by
  have h₀ : Inside (some n) (-(n:ℤ)) := by
    rintro _ h
    cases h
    omega
  exact (record_segment hT hp.passage_mem).propagate hp h₀ hi (hi _ rfl).1 (record_start _ _)

/-- The two endpoint positions on the finite itinerary. -/
def ends (T : Table) (n : ℕ) (x : E3 × E3) := (x.1,(T.F^[n+n] x).1)
/-- End range. -/
def endRange (z : Word T) (n : ℕ) := ends T n '' passage z (-(n:ℤ)) (n+n)

/-- Ends continuous. -/
theorem ends_continuous (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    ContinuousOn (ends T n) (passage z (-(n:ℤ)) (n+n)) := by
  intro x hx
  have ht := (passage_open hT hx).2.mono (show passage z (-(n:ℤ)) (n+n) ⊆ T.MPos from
    fun _ hy => (passage_start hy).1)
  exact continuousWithinAt_fst.prodMk ht.fst

/-- Inside left. -/
theorem inside_left (n : ℕ) : Inside (some n) (-(n:ℤ)) := by
  rintro _ h
  cases h
  omega

/-- Inside right. -/
theorem inside_right (n : ℕ) : Inside (some n) n := by
  rintro _ h
  cases h
  omega

/-- Injectivity on the whole finite itinerary.
The two indices are distinct. There is no requirement on the
trajectory after the terminal collision or before the initial one. -/
theorem ends_injective (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    InjOn (ends T n) (passage z (-(n:ℤ)) (n+n)) := by
  intro x hx y hy he
  have h₁ : (record T n x (-(n:ℤ))).1 = (record T n y (-(n:ℤ))).1 := by
    rw [record_start,record_start]
    exact (Prod.mk.inj he).1
  have h₂ : (record T n x n).1 = (record T n y n).1 := by
    rw [record_end,record_end]
    exact congrArg Prod.snd he
  have h := (record_segment hT hx).unique (record_segment hT hy) (inside_left n)
    (inside_right n) (by omega) h₁ h₂
  simpa only [record_start] using h (show -(n:ℤ) ∈ Icc (-(n:ℤ)) n from ⟨le_rfl,by omega⟩)

/-- End range measurable. -/
theorem endRange_measurable (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    MeasurableSet (endRange z n) :=
  (passage_measurable hT _ _ _).image_of_continuousOn_injOn (ends_continuous hT z n)
    (ends_injective hT z hn)

/-- End range eq. -/
theorem endRange_eq (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    endRange z n = {y | ∃ p, Segment (some n) T z p ∧ ((p (-(n:ℤ))).1,(p n).1) = y} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,record_segment hT hx,by rw [record_start,record_end]; rfl⟩
  rintro ⟨p,hp,rfl⟩
  have he := hp.record_eq hT (inside_right n)
  rw [record_end] at he
  exact ⟨_,hp.passage_mem,Prod.ext rfl (congrArg Prod.fst he)⟩
end Flows.Billiards3D.Section.Polygon
