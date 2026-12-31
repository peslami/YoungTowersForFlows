module

public import Flows.Anosov.Sections.SectionPlaqueLimits

/-! # Constancy on a transverse product -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow
open Transverse

/-- Two complementary labels.
Fix one first label with a full slice. Almost every second label
admits a point of this slice at some height. -/
theorem constant_slice (ν σ τ : Measure ℝ) [SFinite σ] [SFinite τ]
    {P : Coordinates → Prop} {f : Coordinates → ℝ}
    (h : ∀ᵐ z ∂(ν.prod σ).prod τ, P z)
    (hs : ∀ x y : Coordinates, P x → P y → x.1.1 = y.1.1 ∨ x.1.2 = y.1.2 → f x = f y) :
    ∃ c, ∀ᵐ z ∂(ν.prod σ).prod τ, f z = c := by
  by_cases hn : ν = 0 ∨ σ = 0 ∨ τ = 0
  · rcases hn with h|h|h <;> simp [h]
  push Not at hn
  have : NeZero ν := ⟨hn.1⟩
  have : NeZero σ := ⟨hn.2.1⟩
  have : NeZero τ := ⟨hn.2.2⟩
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h)).exists
  have hh : ∀ᵐ y ∂σ, ∃ t, P ((x,y),t) := hx.mono fun _ ht => ht.exists
  obtain ⟨y,t,hp⟩ := hh.exists
  have hk : ∀ᵐ z ∂ν.prod σ, ∃ t, P ((x,z.2),t) := Measure.quasiMeasurePreserving_snd.ae hh
  refine ⟨f ((x,y),t),?_⟩
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hk] with z hz h'
  obtain ⟨s,hs'⟩ := h'
  exact (hs _ _ hz hs' (.inr rfl)).trans (hs _ _ hs' hp (.inl rfl))
