import Flows.Billiards3D.Coding.BilateralModel
import Billiard3D.Equidistribution.Mixing
import Billiard3D.Equidistribution.PeriodicTools
/-! # Transfer from the two-sided code to periodic collision sets and the shifted section

The only inputs from the periodic mixing modules are the target predicate
and the direct conjugation of the section by a short free flight. -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

abbrev advance {D : Type*} (s : ℤ → D) (i : ℤ) := s (i+1)

theorem advance_iter {D : Type*} (s : ℤ → D) (n : ℕ) :
    advance^[n] s = fun i => s (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    simp only [advance,Nat.cast_succ]
    congr 1
    omega

/-- The agreement set must be periodic to transport its conullity. -/
theorem recover_iter (hT : T.FiniteHorizon) {A : Set (X)} (hm : MeasurableSet A)
    (hp : IsPeriodic A) {S : Set (ℤ → Alphabet T)} (hs : MeasurableSet S)
    (he : code hT ⁻¹' S =ᵐ[T.mu] A) (n : ℕ) :
    code hT ⁻¹' (advance^[n] ⁻¹' S) =ᵐ[T.mu] T.F^[n] ⁻¹' A := by
  let U := {x | code hT x ∈ S ↔ x ∈ A}
  have hu : MeasurableSet U := by
    have e : U = (code hT ⁻¹' S ∩ A) ∪ (code hT ⁻¹' Sᶜ ∩ Aᶜ) := by
      ext
      simp only [U,mem_ofPred_eq,mem_inter_iff,mem_union,mem_preimage,mem_compl_iff]
      tauto
    rw [e]
    exact ((hs.preimage (code_meas hT)).inter hm).union
      ((hs.compl.preimage (code_meas hT)).inter hm.compl)
  have hper : IsPeriodic U := fun d x => by
    simp only [U,mem_ofPred_eq,code_translate,hp d x]
  filter_upwards [Visibility.iter_full hT hu hper he n, code_ae hT n] with x hx h
  change code hT (T.F^[n] x) ∈ S ↔ T.F^[n] x ∈ A at hx
  rw [h] at hx
  simpa only [mem_preimage,advance_iter] using hx

theorem transfer (hT : T.FiniteHorizon)
    (hmix : ∀ S U : Set (ℤ → Alphabet T), MeasurableSet S → MeasurableSet U →
      Tendsto (fun n : ℕ => mass hT (S ∩ advance^[n] ⁻¹' U)) atTop (𝓝 (mass hT S * mass hT U))) :
    T.Mixing := by
  intro A B ha hb _ hbp
  obtain ⟨S,hs,he⟩ := recover hT ha
  obtain ⟨U,hu,hf⟩ := recover hT hb
  have h := hmix S U hs hu
  rw [mass,Measure.map_apply (code_meas hT) hs,Measure.map_apply (code_meas hT) hu,
    measure_congr he,measure_congr hf] at h
  refine h.congr fun n => ?_
  have hm : Measurable (@advance (Alphabet T)) := (preserving hT).measurable
  rw [Measure.map_apply (code_meas hT) (hs.inter (hu.preimage (hm.iterate n))),preimage_inter]
  apply measure_congr
  filter_upwards [he,recover_iter hT hb hbp hu hf n] with x hx hy
  exact and_congr hx hy

theorem shifted (hT : T.FiniteHorizon) (hmix : T.Mixing)
    {A B : Set (X)} (ha : MeasurableSet A) (hb : MeasurableSet B) (hap : IsPeriodic A)
    (hbp : IsPeriodic B) :
    Tendsto (fun n : ℕ => T.muFlat (offset T) (A ∩ (T.Fbs (offset T))^[n] ⁻¹' B))
      atTop (𝓝 (T.muFlat (offset T) A * T.muFlat (offset T) B)) :=
  Table.mixing_flat hT (offset_separation hT) (offset_pos hT) (offset_lt hT)
    hmix ha hb hap hbp

end Flows.Billiards3D.Section.Polygon.Coding
end
