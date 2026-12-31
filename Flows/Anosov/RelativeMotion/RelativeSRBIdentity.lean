module

public import Flows.Anosov.RelativeMotion.RelativeInnerNonzero

/-! # Proportionality of circuit time and transverse measure -/

@[expose] public section
open Set Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {V : Volume M}
    {P : Parameters A} {B : ∀ U ∈ P.s, MeasuredBox μ U} {ε L : ℝ}

/-- Proportionality.
Use the same positive constant for every closed rectangle in every inner disk. -/
def SRBIdentity (P : Parameters A) (B : ∀ U ∈ P.s, MeasuredBox μ U) :=
  ∃ k > 0, ∀ U, ∀ hU : U ∈ P.s, ∀ a b z t : ℝ, a < b → z < t →
    Icc a b ⊆ ball (0:ℝ) U.r → Icc z t ⊆ ball (0:ℝ) U.r →
    |(A.coefficients U.b).time a b z t| = k * (B U hU).m.real (Icc a b ×ˢ Icc z t)

omit [MeasurableSpace M] in
/-- Vanishing on ordered rectangles.
Recover the other orientations and degenerate cases. -/
theorem closed_of_ordered (h : ∀ a b z t : ℝ, a < b → z < t →
    Icc a b ⊆ ball (0:ℝ) U.r → Icc z t ⊆ ball (0:ℝ) U.r →
    (A.coefficients U.b).time a b z t = 0) :
    (A.coefficients U.b).Closed (ball (0:ℝ) U.r) (ball (0:ℝ) U.r) := by
  have hi : OrdConnected (ball (0:ℝ) U.r) := convex_iff_ordConnected.mp (convex_ball _ _)
  intro a ha b hb z hz t ht
  have hx (x) (hx : x ∈ ball (0:ℝ) U.r) (y) (hy : y ∈ ball (0:ℝ) U.r) (hxy : x < y) :
      (A.coefficients U.b).time x y z t = 0 := by
    rcases lt_trichotomy z t with he|rfl|he
    · exact h x y z t hxy he (hi.out hx hy) (hi.out hz ht)
    · have e := Circulation.Form.reverse_y (A.coefficients U.b) x y z z
      linarith only [e]
    rw [Circulation.Form.reverse_y,h _ _ _ _ hxy he (hi.out hx hy) (hi.out ht hz),neg_zero]
  rcases lt_trichotomy a b with he|rfl|he
  · exact hx a ha b hb he
  · have e := Circulation.Form.reverse_x (A.coefficients U.b) a a z t
    linarith only [e]
  rw [Circulation.Form.reverse_x,hx b hb a ha he,neg_zero]

variable [BorelSpace M]

/-- From domination to proportionality.
Use the common density and exclude zero by a nonzero circuit. -/
theorem Dominated.srb_identity (h : Dominated P (fun U hU => (B U hU).m) ε L)
    (hL : 0 ≤ L) (hε : 0 < ε) (hv : Reference A V)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hn : ¬ A.JointlyIntegrable) : SRBIdentity P B := by
  have hc (p : M) : ∃ U : Passage.Box A, ∃ F : MeasuredBox μ U, ∃ D : SignedDisk V F,
      p ∈ D.region := by
    obtain ⟨U,hU,hu⟩ := P.cover p
    have ht : U.b p ∈ ball (0:Flow.Coordinates) U.r := hu.2
    simp only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] at ht
    obtain ⟨D,hx,hy⟩ := h.around V hL hε hU ht.1.1 ht.1.2
    exact ⟨U,B U hU,D,hu,hx,hy⟩
  obtain ⟨k,hk⟩ := signed_constant hv hp he hc
  have ha (U) (hU : U ∈ P.s) (a b z t : ℝ) (hab : a < b) (hzt : z < t)
      (hi : Icc a b ⊆ ball (0:ℝ) U.r) (hj : Icc z t ⊆ ball (0:ℝ) U.r) :
      |(A.coefficients U.b).time a b z t| = |k| * (B U hU).m.real (Icc a b ×ˢ Icc z t) := by
    have hs : diskSign V U * (A.coefficients U.b).time a b z t =
        k * (B U hU).m.real (Icc a b ×ˢ Icc z t) := by
      refine extend_identity hε ?_ hab hzt hi hj
      intro a b z t hab hzt hi hj hx hy
      obtain ⟨D,rfl,rfl,rfl,rfl⟩ := h.signed V hL hU hab hzt hi hj hx hy
      exact D.time_constant (hk U (B U hU) D)
    have heq := congrArg abs hs
    rwa [abs_mul,diskSign_abs hv,one_mul,abs_mul,abs_of_nonneg measureReal_nonneg] at heq
  refine ⟨|k|,abs_pos.mpr ?_,ha⟩
  intro hz
  obtain ⟨U,hU,hn'⟩ := P.inner_nonzero hn
  apply hn'
  apply closed_of_ordered
  intro a b z t hab hzt hi hj
  exact abs_eq_zero.mp (by simpa only [hz,abs_zero,zero_mul] using ha U hU a b z t hab hzt hi hj)

end Flows.Anosov.Relative
