module

public import Flows.Framework.ReturnMaps.StripLengths

/-! # Section times on overlapping strips -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.ReturnChart
open Tower
variable {X Y S ι : Type*} [MeasurableSpace X] [Countable ι]
    {A : ι → Set X} {k : ι → ℕ} {f : S → S} {τ : S → ℝ}

/-- Strictly increasing section times.
Pointwise positivity of the roof suffices. -/
theorem section_strict (hτ : ∀ z, 0 < τ z) (z : S) :
    StrictMono fun n => elapsed f τ n z := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [elapsed_eq,Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (hτ _)

/-- A single elapsed time. The section time on
the reference past already detects compatibility on intersections.
No lower bound uniform in the section point is required. -/
theorem time_iff_index (ha : ∀ i, MeasurableSet (A i))
    (p : X × Y → S) (y : Y) (hτ : ∀ z, 0 < τ z) :
    (∃ t : X → ℝ, ∀ i x, x ∈ A i → t x = elapsed f τ (k i) (p (x,y))) ↔
      (∃ n : X → ℕ, Measurable n ∧ ∀ i x, x ∈ A i → n x = k i) := by
  constructor
  · rintro ⟨t,ht⟩
    apply (index_iff ha).mpr
    intro i j x hi hj
    exact (section_strict (f := f) hτ (p (x,y))).injective
      ((ht i x hi).symm.trans (ht j x hj))
  rintro ⟨n,_,hn⟩
  exact ⟨fun x => elapsed f τ (n x) (p (x,y)),fun i x hx => by simp only [hn i x hx]⟩

/-- For Lemma 2.8. Chart from strip times. The section time is
given on the strips, without any prescribed measurable extension.
The resulting chart has the same elapsed time for every past. -/
theorem of_strip_times {M : Type*} [MeasurableSpace M] [MeasurableSpace S]
    [MeasurableSpace Y] {ψ : BorelFlow M} (P : SectionMap ψ S)
    (ha : ∀ i, MeasurableSet (A i)) (hτ : ∀ z, 0 < P.τ z)
    (p : X × Y → S) (c : S → X × Y) (hc : LeftInverse c p)
    (hm : Measurable p) (hm' : Measurable c) (F : X → X) (e : ι → Y → Y)
    (hk : ∀ i, 0 < k i) (y : Y) (t : X × Y → ℝ)
    (ht : ∀ i x, x ∈ A i → ∀ v, t (x,v) = elapsed P.f P.τ (k i) (p (x,v)))
    (hb : ∀ i x, x ∈ A i → ∀ v, P.f^[k i] (p (x,v)) = p (F x,e i v)) :
    ∃ D : ReturnChart P X Y ι, D.point = p ∧ D.coords = c ∧ D.strip = A ∧
      D.F = F ∧ D.e = e ∧ D.length = k ∧ ∀ i x, x ∈ A i → ∀ v, D.time (x,v) = t (x,v) := by
  obtain ⟨n,hmn,hn⟩ := (time_iff_index (k := k) (f := P.f) ha p y hτ).mp
    ⟨fun x => t (x,y),fun i x hx => ht i x hx y⟩
  refine ⟨⟨p,c,hc,hm,hm',A,F,e,n,k,hmn,hk,hn,hb⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i x hx v
  change elapsed P.f P.τ (n x) (p (x,v)) = _
  rw [hn i x hx,ht i x hx]

end Flows.Framework.ReturnChart
