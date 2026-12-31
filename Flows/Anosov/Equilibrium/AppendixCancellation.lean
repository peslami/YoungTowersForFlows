module

public import Flows.Anosov.Equilibrium.AppendixCoordinates
public import Flows.Anosov.Conformal.AppendixLimits

/-! # Cancellation of the two time translations in the product density -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p q z : M} {φ : M → ℝ} {α K a R : ℝ}

/-- Translation of tracked points.
A fixed common translation preserves the rate in either direction of time. -/
theorem Tracks.translated {σ : ℝ} (h : A.Tracks p q σ a R) (hR : 0 ≤ R) (t : ℝ) :
    ∃ D ≥ 0, A.Tracks (A.act t p) (A.act t q) σ a D := by
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A |t|
  refine ⟨L*R,mul_nonneg hL.le hR,?_⟩
  intro b hb
  have g := (hl t le_rfl _ _).trans (mul_le_mul_of_nonneg_left (h b hb) hL.le)
  simp only [A.add] at g ⊢
  rw [add_comm b t,add_comm (b+σ) t,mul_assoc]
  exact g

/-- A point and its own translate.
The signed shift accounts for the entire displacement along the orbit. -/
theorem tracks_act (A : Flow M) (x : M) (t a : ℝ) : A.Tracks x (A.act t x) t a 0 := by
  intro b _
  rw [A.add,dist_self,zero_mul]

/-- Independence of height.
Cancel the two costs along the orbit of the bracket point before using the stable holonomy. -/
theorem product_cancellation (h : A.backward.Tracks q z 0 a R)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R)
    (p : M) (P s t : ℝ) :
    A.omegaMinus φ P q (A.act t q) t +
      A.omegaMinus φ P (A.act t q) (A.act t z) 0 +
      A.omegaPlus φ P z (A.act t z) t + A.omegaPlus φ P p z s =
    A.omegaMinus φ P q z 0 + A.omegaPlus φ P p z s := by
  obtain ⟨D,hD,hd⟩ := h.translated hR (-t)
  simp only [backward_act,neg_neg] at hd
  have hv (x : M) : A.backward.Tracks x (A.act t x) (-t) a 0 := by
    simpa only [backward_act,neg_neg] using tracks_act A.backward x (-t) a
  have he := Tracks.minus_cocycle (σ := t) (τ := 0) (hv q)
    (by rw [neg_zero]; exact hd : A.backward.Tracks (A.act t q) (A.act t z) (-0) a D)
    hφ hα ha le_rfl hD P
  have he' := Tracks.minus_cocycle (σ := 0) (τ := t)
    (by rw [neg_zero]; exact h : A.backward.Tracks q z (-0) a R)
    (hv z) hφ hα ha hR le_rfl P
  rw [zero_add] at he'
  rw [← he,add_zero,he',(A.omega_flow φ P z t).1,
    (A.omega_flow φ P z t).2]
  ring

end Flows.Anosov.Flow
