module

public import Flows.Anosov.Equilibrium.AppendixLineReparam
public import Flows.Anosov.Conformal.AppendixPlaques

/-! # Translation of the family of all complete arclength parametrizations -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D E : LeafDistance A ℝ a}

/-- Distances in the new parameter.
Transport and the increasing reparametrization commute on all subarcs. -/
theorem UnitLine.distances (h : D.UnitLine) (g : E.UnitLine) (t : ℝ)
    {e : ℝ ≃ₜ ℝ} (he : StrictMono e.symm) (hd : ContDiff ℝ 1 e.symm)
    (hp : E.point = (A.act t ∘ D.point) ∘ e.symm) (s x y : ℝ) :
    E.d s (e x) (e y) = D.d (s+t) x y := by
  let f := A.act (s+t) ∘ D.point
  have hh : A.RegularCurve f := RegularCurve.translate h.regular _
  have hi : A.act s ∘ E.point = f ∘ e.symm := by
    ext z
    simp only [hp,f,Function.comp_apply,A.add]
  have hg : A.RegularCurve (f ∘ e.symm) := hi ▸ RegularCurve.translate g.regular s
  have hu (u v : ℝ) (huv : u < v) :
      dist (A.arcCoord (f ∘ e.symm) 0 (e u)) (A.arcCoord (f ∘ e.symm) 0 (e v)) =
        dist (A.arcCoord f 0 u) (A.arcCoord f 0 v) := by
    have hw : e.symm (e u) < e.symm (e v) := by simpa
    have hl := he.lt_iff_lt.mp hw
    rw [(hg.length_eq hl).1,(hh.length_eq huv).1,
      hh.reparam_length hg he.monotone (hd.differentiable one_ne_zero) hl hw,
      e.symm_apply_apply,e.symm_apply_apply]
  rw [g.length,h.length,hi]
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · exact hu x y hxy
  · simp
  rw [dist_comm,dist_comm (A.arcCoord (A.act (s+t) ∘ D.point) 0 x)]
  exact hu y x hxy

/-- Translated family of complete lines.
Use a new unit speed parametrization at each real time in the adapted metric. -/
theorem translated_lines (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) :
    Translated {D : LeafDistance A ℝ a | D.UnitLine} := by
  intro D h t
  change D.UnitLine at h
  obtain ⟨e,he,hd,_,hf⟩ := h.change t
  have hg : A.RegularCurve (A.act t ∘ D.point) := RegularCurve.translate h.regular t
  have hs (x : ℝ) : A.arcSpeed (A.act t ∘ D.point) x = A.un t (D.point x) := by
    rw [(h.regular x _ (lt_add_one x)).speed_act t (left_mem_Icc.mpr (lt_add_one x).le),
      h.speed,mul_one]
    rfl
  obtain ⟨g,hu⟩ := hg.reparam hd (fun y => by rw [hs]; exact hf y)
  let E := g.intrinsic hu ha
  have hE : E.UnitLine := ⟨g,hu,fun _ _ _ => rfl⟩
  refine ⟨E,hE,e,?_,h.distances hE t he hd rfl⟩
  intro p
  change A.act t (D.point (e.symm (e p))) = _
  rw [e.symm_apply_apply]

end Flows.Anosov.Flow.LeafDistance
