module

public import Flows.Anosov.Equilibrium.GibbsEntropyLift
public import Flows.Anosov.Equilibrium.GibbsUniqueSeparation

/-! # A lower mass bound on the unstable center arc -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable {F : PlaqueFamily A φ P} {r : ℝ}

/-- Lower mass of terminal balls.
Use the upper bound on the conformal factor and the lower mass
bound on a fixed interval of the translated arclength line. -/
theorem PlaqueFamily.terminal_lower (F : PlaqueFamily A φ P)
    (hφ : HolderControl φ α K) (ha : 0 < α) (hr : 0 < r) :
    ∃ C > 0, ∀ D ∈ F.C, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, ∃ Z : Set ℝ,
      MeasurableSet Z ∧ (∀ y ∈ Z, D.d t x y < r) ∧
      ENNReal.ofReal (C * exp (A.logCost φ P t (D.point x))) ≤ D.leafMeasure F.ha φ P F.r Z := by
  obtain ⟨H,hH,hb⟩ := F.mass.lower hφ ha F.hr F.translated hr
  let m := min H 1
  have hm : 0 < m := lt_min hH one_pos
  have hm' : m ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hm₀ := ENNReal.toReal_pos hm.ne' hm'
  let L := K / (F.a*α) * r^α
  refine ⟨exp (-L) * m.toReal,by positivity,?_⟩
  intro D hD t ht x
  obtain ⟨E,hE,e,hp,hd⟩ := F.translated D hD t
  let Z := e ⁻¹' ball (e x) r
  have hz : MeasurableSet Z := e.continuous.measurable isOpen_ball.measurableSet
  have he (y) (hy : y ∈ Z) : D.d t x y < r := by
    change dist (e y) (e x) < r at hy
    rwa [dist_comm,← E.initial,hd,zero_add] at hy
  refine ⟨Z,hz,he,?_⟩
  let u := A.logCost φ P t (D.point x)
  let w := ENNReal.ofReal (exp (L-u))
  have hw : m ≤ w * D.leafMeasure F.ha φ P F.r Z := by
    have hs : e '' Z = ball (e x) r := image_preimage_eq _ e.surjective
    refine ((min_le_left _ _).trans (hb E hE (e x))).trans ?_
    rw [← hs,translate_measure hφ ha F.ha F.hr P t e hp hd hz,← setLIntegral_const]
    apply setLIntegral_mono' hz
    intro y hy
    have hh := (abs_le.mp (D.cost_distortion (P := P) hφ ha F.ha ht (he y hy).le)).2
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    unfold u L
    unfold logCost at *
    linarith only [hh]
  have h₁ : ENNReal.ofReal (exp (-L+u)) * w = 1 := by
    unfold w
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show -L+u+(L-u) = 0 by ring,
      exp_zero,ENNReal.ofReal_one]
  have hn := mul_le_mul_right hw (ENNReal.ofReal (exp (-L+u)))
  rw [← mul_assoc,h₁,one_mul] at hn
  rw [mul_right_comm,← exp_add,ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_toReal hm']
  exact hn

/-- Interior of an arclength projection.
The two endpoint values differ from the central value by injectivity. -/
theorem arclength_neighborhood {I : Set ℝ} {l L d : ℝ} {f : ℝ → ℝ}
    (h : LabelArc f I l L) (hd : 0 < d) (hs : Icc (-d) d ⊆ I) :
    f '' Ioo (-d) d ∈ 𝓝 (f 0) := by
  have ha := neg_lt_zero.mpr hd
  have he := ha.trans hd
  have h₁ := hs (left_mem_Icc.mpr he.le)
  have h₂ := hs (right_mem_Icc.mpr he.le)
  have h₃ := hs (show (0:ℝ) ∈ Icc (-d) d from ⟨ha.le,hd.le⟩)
  have hin : InjOn f I := by
    intro x hx y hy hxy
    have hh := (h.bounds x hx y hy).1
    rw [hxy,dist_self] at hh
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh h.lower) dist_nonneg)
  have hn : f 0 ∈ uIoo (f (-d)) (f d) := by
    have hx : f (-d) ≠ f 0 := fun h' => ha.ne (hin h₁ h₃ h')
    have hy : f 0 ≠ f d := fun h' => hd.ne (hin h₃ h₂ h')
    have h₄ : f (-d) ≠ f d := fun h' => he.ne (hin h₁ h₂ h')
    have hleft : f d ∉ uIcc (f (-d)) (f 0) := by
      intro hu
      obtain ⟨x,hx,hx'⟩ := (h.image h₁ h₃ ha.le).2 hu
      have heq := hin (h.interval.out h₁ h₃ hx) h₂ hx'
      exact hd.not_ge (heq ▸ hx.2)
    have hright : f (-d) ∉ uIcc (f 0) (f d) := by
      intro hu
      obtain ⟨x,hx,hx'⟩ := (h.image h₃ h₂ hd.le).2 hu
      have heq := hin (h.interval.out h₃ h₂ hx) h₁ hx'
      exact ha.not_ge (heq ▸ hx.1)
    rw [mem_uIcc] at hleft hright
    change min (f (-d)) (f d) < f 0 ∧ f 0 < max (f (-d)) (f d)
    rcases hx.lt_or_gt with h₅|h₅ <;> rcases hy.lt_or_gt with h₆|h₆ <;>
      rcases h₄.lt_or_gt with h₇|h₇ <;> grind
  exact mem_of_superset (isOpen_Ioo.mem_nhds hn) (h.open_image h₁ h₂ he.le)

end Flows.Anosov.Equilibrium
