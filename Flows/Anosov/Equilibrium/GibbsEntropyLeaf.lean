module

public import Flows.Anosov.Equilibrium.GibbsEntropyLocal
public import Flows.Anosov.Equilibrium.AppendixLiftFormula

/-! # The mass of a set with bounded terminal length -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}

/-- Mass of a terminal ball.
Translate to the terminal arc and use its uniform mass bound.
Bound the conformal factor from below by distortion on this arc. -/
theorem PlaqueFamily.terminal (F : PlaqueFamily A φ P)
    (hφ : HolderControl φ α K) (ha : 0 < α) :
    ∃ C > 0, ∀ D ∈ F.C, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      ∃ Z : Set ℝ, MeasurableSet Z ∧ (∀ y, D.d t x y < 1 → y ∈ Z) ∧
      D.leafMeasure F.ha φ P F.r Z ≤ ENNReal.ofReal (C * exp (A.logCost φ P t (D.point x))) := by
  obtain ⟨H,hH,hb⟩ := F.mass.upper hφ ha F.hr F.translated F.hτ 1
  let L := K / (F.a*α) * (1:ℝ)^α
  refine ⟨exp L * (H.toReal+1),by positivity,?_⟩
  intro D hD t ht x
  obtain ⟨E,hE,e,hp,hd⟩ := F.translated D hD t
  let Z := e ⁻¹' ball (e x) 1
  have hz : MeasurableSet Z := e.continuous.measurable isOpen_ball.measurableSet
  have he (y) : y ∈ Z ↔ D.d t x y < 1 := by
    change dist (e y) (e x) < 1 ↔ _
    rw [dist_comm,← E.initial,hd,zero_add]
  refine ⟨Z,hz,fun y => (he y).mpr,?_⟩
  let u := A.logCost φ P t (D.point x)
  let w := ENNReal.ofReal (exp (-L-u))
  have hw : w * D.leafMeasure F.ha φ P F.r Z ≤ H := by
    have hs : e '' Z ⊆ ball (e x) 1 := image_preimage_subset _ _
    refine le_trans ?_ ((measure_mono hs).trans (hb E hE (e x)))
    rw [translate_measure hφ ha F.ha F.hr P t e hp hd hz,← setLIntegral_const]
    apply setLIntegral_mono' hz
    intro y hy
    have hh := (abs_le.mp (D.cost_distortion (P := P) hφ ha F.ha ht ((he y).mp hy).le)).1
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    unfold u L
    unfold logCost at *
    linarith only [hh]
  have h₁ : ENNReal.ofReal (exp (L+u)) * w = 1 := by
    unfold w
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show L+u+(-L-u) = 0 by ring,
      exp_zero,ENNReal.ofReal_one]
  have h₂ : H ≤ ENNReal.ofReal (H.toReal + 1) :=
    (ENNReal.ofReal_toReal hH).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hn := mul_le_mul_right (hw.trans h₂) (ENNReal.ofReal (exp (L+u)))
  rw [← mul_assoc,h₁,one_mul,← ENNReal.ofReal_mul (exp_pos _).le,exp_add,mul_right_comm] at hn
  exact hn

/-- From ambient separation to terminal length.
Use the short chord estimate before each step and the expansion
bound to remain within its domain. -/
theorem terminal_scale (A : Flow M) (a : ℝ) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ D : LeafDistance A ℝ a, D.UnitLine →
      ∀ n : ℕ, 0 < n → ∀ x y, dist x y < δ →
      (∀ t ∈ Icc (0:ℝ) n, dist (A.act t (D.point x)) (A.act t (D.point y)) < r) →
      D.d n x y < 1 := by
  obtain ⟨δ,hδ,hc⟩ := line_chord (a := a) A
  obtain ⟨L,hL,hs⟩ := line_step (a := a) A
  let r := min δ 1 / (4*L)
  have hr : 0 < r := by unfold r; positivity
  have hg : 2*L*r < min δ 1 := by
    have he : 2*L*r = min δ 1 / 2 := by unfold r; field_simp; ring
    exact he.trans_lt (half_lt_self (lt_min hδ one_pos))
  refine ⟨δ,r,hδ,hr,?_⟩
  intro D hD n hn x y hh ht
  have hp : D.Plaques (fun z => {w | dist z w < δ}) δ δ L :=
    ⟨fun _ _ h => h,fun _ _ h => h,fun k => hs D hD k,fun k => hc D hD k⟩
  exact (hp.intrinsic hL (hg.trans_le (min_le_left _ _)) hh hn
    (fun k hk => ht k ⟨by positivity,by exact_mod_cast hk.le⟩)).2.trans (hg.trans_le (min_le_right _ _))

end Flows.Anosov.Equilibrium
