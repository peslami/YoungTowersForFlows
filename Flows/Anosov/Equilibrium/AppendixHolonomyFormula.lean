module

public import Flows.Anosov.Equilibrium.AppendixTrackedHolonomy

/-! # Transport of the covering measure by weak stable holonomy -/

@[expose] public section
open Set Real Metric Filter MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a R r L : ℝ}

/-- Inverse tracking.
Bound the initial part of a shifted orbit by the ambient diameter. -/
theorem inverse_tracking (A : Flow M) (ha : 0 < a) (hR : 0 ≤ R) (L : ℝ) :
    ∃ S ≥ 0, ∀ p q s, s ≤ L → A.Tracks p q s a R → A.Tracks q p (-s) a S := by
  let := A.compact
  let := A.connected
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := M)).isBounded
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hb := dist_nonneg.trans (hB (mem_univ x) (mem_univ x))
  refine ⟨(R+B)*exp (a*L),by positivity,?_⟩
  intro p q s hs h t _
  rw [← sub_eq_add_neg,mul_assoc,← exp_add]
  by_cases ht : s ≤ t
  · have hh := h (t-s) (sub_nonneg.mpr ht)
    rw [sub_add_cancel,dist_comm] at hh
    refine hh.trans (mul_le_mul (le_add_of_nonneg_right hb)
      (exp_le_exp.mpr ?_) (exp_pos _).le (add_nonneg hR hb))
    linarith [mul_le_mul_of_nonneg_left hs ha.le]
  exact (hB (mem_univ _) (mem_univ _)).trans
    ((le_add_of_nonneg_left hR).trans (le_mul_of_one_le_right (add_nonneg hR hb)
      (Real.one_le_exp_iff.mpr (by nlinarith [lt_of_not_ge ht]))))

namespace LeafDistance
variable {C : Set (LeafDistance A ℝ a)} {D E : LeafDistance A ℝ a}
    {f g s : ℝ → ℝ} {W V Z : Set ℝ}

/-- Transport from tracking.
The terminal length condition follows from uniform sharp chords on the family. -/
theorem Chords.transport (h : Chords C) (hc : Translated C) (hr : 0 < r) (ha : 0 < a)
    (hD : D ∈ C) (hE : E ∈ C) (hw : IsOpen W)
    (hf : ContinuousOn f W) (hs : ContinuousOn s W) (hR : 0 ≤ R)
    (ht : ∀ p ∈ W, A.Tracks (D.point p) (E.point (f p)) (s p) a R) :
    ∀ p ∈ W, D.TransportAt E r f s W p := by
  intro p hp
  refine ⟨⟨W,hw.mem_nhds hp,R,hR,hf,hs,ht⟩,?_⟩
  intro η hη
  obtain ⟨ε,he,k⟩ := h.terminal hc hr hη
  obtain ⟨U,hu,b,hb⟩ := terminal_close ha (hw.mem_nhds hp) hR hs ht r he
  refine ⟨U,hu,b,?_⟩
  intro x hx t h' y _ hd
  obtain ⟨hi,hj⟩ := hb x hx t h' y hd
  exact k D hD E hE f t (t-s x) x y (hf.mono hi) hd hj

/-- Conformality on open arcs with optional endpoints.
Use the negative of the forward shift along the inverse. The Borel set may also
contain a countable set outside the open arc. -/
theorem MassBounds.holonomy {φ : M → ℝ} {α K P δ τ : ℝ} {c B : ℝ≥0∞}
    {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hh : Chords C) (hD : D ∈ C) (hE : E ∈ C)
    (hw : IsOpen W) (hv : IsOpen V) (hf : MapsTo f W V) (hg : MapsTo g V W)
    (hi : InvOn g f W V) (h₁ : ContinuousOn f W) (h₂ : ContinuousOn g V)
    (hs : ContinuousOn s W) (hl : ∀ p ∈ W, s p ≤ L) (hR : 0 ≤ R)
    (ht : ∀ p ∈ W, A.Tracks (D.point p) (E.point (f p)) (s p) a R)
    (hz : MeasurableSet Z) (he : (Z \ W).Countable) :
    E.leafMeasure ha φ P r (f '' Z) =
      ∫⁻ p in Z, ENNReal.ofReal (exp (D.density E φ P f s p)) ∂D.leafMeasure ha φ P r := by
  obtain ⟨S,hS,k⟩ := inverse_tracking A ha hR L
  refine h.conformal (u := fun z => -s (g z)) hφ hα hr hc hτ hD hE hv.measurableSet hf hi h₂
    (fun p hp => by rw [hi.1 hp]) (hh.transport hc hr ha hD hE hw h₁ hs hR ht)
    (hh.transport hc hr ha hE hD hv h₂ (hs.comp h₂ hg).neg hS ?_) hz he
  intro z hz'
  have hm := k _ _ _ (hl _ (hg hz')) (ht _ (hg hz'))
  rwa [hi.2 hz'] at hm

end LeafDistance
end Flows.Anosov.Flow
