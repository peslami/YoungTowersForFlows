module

public import Flows.Anosov.Equilibrium.AppendixProductWeight

/-! # Strong origins and the weak stable shift on the full label square -/

@[expose] public section
open Set MeasureTheory Real Metric
noncomputable section
namespace Flows.Anosov.Transverse
open Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x y : ℝ}

/-- Both sides stay over the disk.
Use the label square of the outer chart, including its boundary. -/
theorem label_square (hx : x ∈ labels U) (hy : y ∈ labels U) :
    (x,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le hx hy

/-- Uniform bounds on the two heights.
Each coordinate side takes less than one unit of time. -/
theorem outer_times (hx : x ∈ labels U) (hy : y ∈ labels U) :
    |(outer_origin U).u x y| ≤ 2 ∧ |(outer_origin U).D x y| ≤ 4 := by
  let R := outer_origin U
  have ha := R.ha
  have hd := R.hd
  have h₀ := label_square (U := U) ha hd
  have h₁ := label_square (U := U) ha hy
  have h₂ := label_square (U := U) hx hd
  have h₃ := label_square (U := U) hx hy
  have hu : R.u x y = A.advance U.b (R.a,R.d) (R.a,y) 0 +
      A.advance U.b (R.a,y) (x,y) 0 := by
    simp only [Heights.u,Circulation.Form.unstableOrigin,advance,height,integral_x,integral_y,
      show R.h = 0 from rfl]
    ring
  change |R.u x y| ≤ 2 ∧ |R.D x y| ≤ 4
  rw [hu,R.signed]
  have a := abs_lt.mp (U.short _ h₀ _ h₁).2
  have b := abs_lt.mp (U.short _ h₁ _ h₃).2
  have c := abs_lt.mp (U.short _ h₀ _ h₂).2
  have d := abs_lt.mp (U.short _ h₂ _ h₃).2
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b,c,d]

/-- Fixed rate of tracking along the two strong plaques.
For the unstable origin over the pair of labels the forward shift is the negative circuit time. -/
theorem outer_tracking_rate (U : Passage.Box A) {K a : ℝ} (hK : 0 < K)
    (hk : ∀ t : ℝ, 0 ≤ t → Plante.Contracts A A.stable t (K*exp (-a*t)) ∧
      Plante.Contracts A A.unstable (-t) (K*exp (-a*t))) :
    let H := outer_origin U
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ labels U, ∀ y ∈ labels U,
      A.Tracks (H.oU x 0) (H.oU x y) (-H.D x y) a D ∧
      A.backward.Tracks (H.oU 0 y) (H.oU x y) 0 a D := by
  intro H
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A 2
  refine ⟨L*K,by positivity,?_⟩
  intro x hx y hy
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  have hu : |H.u x y| ≤ 2 := (outer_times hx hy).1
  have hp := label_square hx hy
  constructor
  · intro t ht
    have hh := (U.short _ hp _ (label_square hx hz)).1
    have he := hh.stable U.adapted (hk t ht).1 rfl
    have hv := H.regular.stable (a := H.a) (h := H.h) H.hd hx hy hz
    have hf : A.advance U.b (x,y) (x,0) 0 = H.s x 0 - H.s x y := by
      simpa only [advance,Flow.height,integral_y,zero_sub,Heights.s] using hv.symm
    have hs : H.s x 0 = H.u x 0 := by
      simp [Heights.s,Heights.u,Circulation.Form.stableOrigin,Circulation.Form.unstableOrigin,
        show H.d = 0 from rfl]
    have hd : H.s x y = H.u x y + H.D x y := by
      unfold Heights.s Heights.u Heights.D
      rw [Circulation.Form.difference]
    rw [U.adapted.2.2.2.1 _ _ hh.1.last,hf,hs,hd,
      show H.u x 0 - (H.u x y + H.D x y) = (-H.D x y + H.u x 0) - H.u x y by ring] at he
    rw [mul_assoc,← A.add]
    unfold Heights.oU
    rw [A.add (-H.D x y)]
    exact Records.ReturnCell.shift_bound hu hL.le hl he
  · intro t ht
    have hh := (U.short _ hp _ (label_square hz hy)).1
    have he := hh.unstable U.adapted (hk t ht).2 rfl
    have hv := H.regular.unstable (b := H.d) (h := H.h) H.ha hx hz hy
    have hf : A.advance U.b (x,y) (0,y) 0 = H.u 0 y - H.u x y := by
      simpa only [advance,Flow.height,integral_x,zero_sub,Heights.u] using hv.symm
    rw [U.adapted.2.2.2.1 _ _ hh.1.last,hf] at he
    rw [add_zero,mul_assoc,backward_act]
    exact Records.ReturnCell.shift_bound hu hL.le hl he

/-- Tracking along the two strong plaques.
For the unstable origin over the pair of labels the forward shift is the negative circuit time. -/
theorem outer_tracking (U : Passage.Box A) :
    let H := outer_origin U
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ x ∈ labels U, ∀ y ∈ labels U,
      A.Tracks (H.oU x 0) (H.oU x y) (-H.D x y) a D ∧
      A.backward.Tracks (H.oU 0 y) (H.oU x y) 0 a D := by
  obtain ⟨K,a,hK,ha,hk⟩ := Plante.rates A
  obtain ⟨D,hD,h⟩ := outer_tracking_rate U hK hk
  exact ⟨a,D,ha,hD,h⟩

end Flows.Anosov.Transverse
