import ErgodicTheory.Entropy.Saturation
import Flows.Billiards3D.Coding.GlobalConstancy

/-! # Saturation of binary events along collision chains -/
open Set Billiard3D MeasureTheory Filter FlowEntropy
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
variable {T : Table}
local notation "X" => E3 × E3

/-- Both signs use the same conull set, chosen before the endpoints. -/
theorem signed_names (hT : T.FiniteHorizon) {A : Set (ℤ → Alphabet T)} (ha : MeasurableSet A)
    (hz : FlowEntropy.rate (mass hT) advance (binary A) = 0) :
    ∃ S : Set (ℤ → Alphabet T), MeasurableSet S ∧ (∀ᵐ w ∂mass hT, w ∈ S) ∧
      ∀ w ∈ S, ∀ u ∈ S, (∃ back, ∀ᶠ n in atTop, w (signedIndex back n) = u (signedIndex back n)) →
      (w ∈ A ↔ u ∈ A) := by
  let _ := finite hT
  let _ := Fintype.ofFinite (Alphabet T)
  let D := Alphabet T
  have he : MeasurePreserving (shift D) (mass hT) (mass hT) := preserving hT
  have ho : Measurable (origin : (ℤ → D) → D) := measurable_pi_apply _
  obtain ⟨S,hs,hf,h⟩ := FlowEntropy.bilateral he ho ha hz (shift_gen D) (shift_symm_gen D)
  refine ⟨S,hs,hf,?_⟩
  rintro w hw u hu ⟨back,hb⟩
  apply h w hw u hu
  cases back
  · left
    simpa only [origin,shift_iter,zero_add,signedIndex,Bool.false_eq_true,ite_false] using hb
  · right
    simpa only [origin,shift_symm_iter,zero_sub,signedIndex,ite_true] using hb

/-- Saturation on collision representatives, allowing an arbitrary version
of the given measurable event. -/
theorem link_saturation (hT : T.FiniteHorizon) {A : Set (ℤ → Alphabet T)} (ha : MeasurableSet A)
    (hz : FlowEntropy.rate (mass hT) advance (binary A) = 0) {B : Set (X)}
    (he : code hT ⁻¹' A =ᵐ[T.mu] B) :
    ∃ Y : Set (X), MeasurableSet Y ∧ (∀ᵐ x ∂T.mu, x ∈ Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, Link T x y → (x ∈ B ↔ y ∈ B) := by
  obtain ⟨S,hs,hf,h⟩ := signed_names hT ha hz
  obtain ⟨N,hn,hm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hg : ∀ᵐ x ∂T.mu, x ∈ Nᶜ := ae_iff.mpr (by simpa using hzero)
  refine ⟨(base T ∩ code hT ⁻¹' S) ∩ Nᶜ,
    ((base_meas hT).inter (hs.preimage (code_meas hT))).inter hm.compl,
    ((base_ae hT).and ((ae_map_iff (code_meas hT).aemeasurable hs).mp hf)).and hg,?_⟩
  have good : ∀ x ∈ Nᶜ, code hT x ∈ A ↔ x ∈ B :=
    fun _ hx => Classical.byContradiction fun hn' => hx (hn hn')
  intro x hx y hy hxy
  obtain ⟨w,rfl⟩ := (clear_iff hT x).mp hx.1.1.1
  obtain ⟨u,rfl⟩ := (clear_iff hT y).mp hy.1.1.1
  exact (good _ hx.2).symm.trans ((h _ hx.1.2 _ hy.1.2 (link_agree hT hxy)).trans (good _ hy.2))

end Flows.Billiards3D.Section.Polygon.Coding
end
