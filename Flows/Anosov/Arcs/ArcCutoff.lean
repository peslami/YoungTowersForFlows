module

public import Flows.Anosov.Sections.SectionEquilibriumReduction

/-! # Interval cutoffs on an individual arc -/

@[expose] public section
open Flows.Framework
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
variable {a b δ η H : ℝ} {D I : Set ℝ} {ν : Measure ℝ}

/-- Every bounded interval with nonempty interior lies
between open and closed intervals with the same endpoints. -/
theorem endpoints (hi : IsCompact I) (ho : OrdConnected D)
    (hs : D ⊆ I) (hd : (interior D).Nonempty) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ D ∧ D ⊆ Icc a b ∧ Icc a b ⊆ I := by
  have hc : IsConnected D := ⟨hd.mono interior_subset,ho.isPreconnected⟩
  have hl := hi.bddBelow.mono hs
  have hu := hi.bddAbove.mono hs
  have h := hc.Ioo_csInf_csSup_subset hl hu
  have h' := subset_Icc_csInf_csSup hl hu
  have hn := hd.mono (interior_mono h')
  rw [interior_Icc] at hn
  have he := nonempty_Ioo.mp hn
  refine ⟨_,_,he,h,h',?_⟩
  rw [← closure_Ioo he.ne]
  exact closure_minimal (h.trans hs) hi.isClosed

/-- A linear cutoff from each endpoint, truncated
at one. This works also when the two transition intervals overlap. -/
def taper (a b δ x : ℝ) : ℝ :=
  min (max (δ⁻¹ * min (x-a) (b-x)) 0) 1

/-- The cutoff vanishes at and beyond the endpoints.
Its Lipschitz constant is bounded by the reciprocal transition width. -/
theorem taper_bounds (hδ : 0 < δ) (a b : ℝ) :
    Function.support (taper a b δ) ⊆ Ioo a b ∧
    (∀ x, taper a b δ x ∈ Icc (0:ℝ) 1) ∧
    HolderControl (taper a b δ) 1 (1+δ⁻¹) := by
  have hb (x) : taper a b δ x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  refine ⟨?_,hb,by positivity,
    fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
      exact (hb x).2.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  · intro x hx
    have h : 0 < min (x-a) (b-x) := by
      by_contra! h'
      have hl := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hδ).le h'
      exact hx (by rw [taper,max_eq_right hl,min_eq_left zero_le_one])
    exact ⟨sub_pos.mp (lt_min_iff.mp h).1,sub_pos.mp (lt_min_iff.mp h).2⟩
  intro x y
  rw [Real.norm_eq_abs,Real.rpow_one,Real.dist_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
  unfold taper
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ((abs_max_sub_max_le_max _ _ _ _).trans ?_) (by simp; positivity)
  refine max_le ?_ (by simp; positivity)
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hδ).le
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm y x,max_self]

/-- The cutoff equals one whenever both endpoints
are at least the transition width away. -/
theorem taper_eq (hδ : 0 < δ) {x : ℝ} (hx : a+δ ≤ x) (hy : x ≤ b-δ) :
    taper a b δ x = 1 := by
  have h : δ ≤ min (x-a) (b-x) := le_min (by linarith) (by linarith)
  have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hδ).le
  rw [inv_mul_cancel₀ hδ.ne'] at h'
  exact min_eq_right (h'.trans (le_max_left _ _))

end Flows.Anosov.Arcs
