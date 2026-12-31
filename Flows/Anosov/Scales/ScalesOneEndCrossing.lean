module

public import Flows.Anosov.Scales.ScalesSquareLower

/-! # A crossing at every small scale -/

@[expose] public section
open Set Metric Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {I Z : Set ℝ} {c d p q η : ℝ} {σ : Measure ℝ}

/-- One-sided crossing.
Keep the initial label fixed and vary the second one over the translated interval. -/
theorem one_end_crossing (h : OneEnd U I Z c d p q η)
    (he : 0 < η) (he' : η ≤ 1) (hi : I ⊆ ball (0:ℝ) U.r)
    (hI : OrdConnected I) (hz : Z ⊆ I) (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q)
    (hσ : σ univ = 1) (hn : σ (Icc p q) = 1) (hb : IntervalBounds σ (Icc p q)) :
    ∃ s₀ > 0, ∃ K > 0, ∃ m > 0, ∀ s ∈ Ioc (0:ℝ) s₀, ∀ u ∈ Z,
      ∀ S : Measure (ℝ × ℝ × ℝ), S univ = 1 →
      (∀ᵐ x ∂S, x.1 = u ∧ x.2.1 ∈ Icc (u+s) (u+2*s) ∧ x.2.1 ∈ I ∧ x.2.2 = 1) →
      (∀ᵐ x ∂S, Movement (A.coefficients U.b).time (Icc c d) η K s u x.1 x.2.2 ∧
        Movement (A.coefficients U.b).time (Icc c d) η K s x.1 x.2.1 1) ∧
      let R := S.prod (σ.prod σ)
      let f := fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
        (A.coefficients U.b).time x.1.1 x.1.2.1 x.2.1 x.2.2
      (∀ᵐ x ∂R, |f x| ≤ K*s) ∧ m*s^2 ≤ ∫ x, f x ^ 2 ∂R := by
  obtain ⟨L,hL,C,hC,ε,hε,H⟩ := h
  obtain ⟨r,hr,hr',hs⟩ := stable_length hpq he hL C
  obtain ⟨b,hb',hm⟩ := stable_mass hpq hr hn hb
  let K := max 2 (max (2*C) (2*C*(q-p)^η))
  have hk : 2 ≤ K := le_max_left _ _
  have hk' : 2*C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk'' : 2*C*(q-p)^η ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min 1 (ε/3),by positivity,K,by linarith,(L/2)^2*(b*b),by positivity,?_⟩
  intro s h₀ u hu S hS hx
  have hs₀ := h₀.1
  have hs₁ := h₀.2.trans (min_le_left _ _)
  have hs₂ := h₀.2.trans (min_le_right _ _)
  let : IsFiniteMeasure S := ⟨by rw [hS]; simp⟩
  let : IsFiniteMeasure σ := ⟨by rw [hσ]; simp⟩
  have ha : ∀ᵐ y ∂σ, y ∈ Icc p q := by
    rw [ae_iff]
    change σ (Icc p q)ᶜ = 0
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _),hσ,hn,tsub_self]
  have ha' : ∀ᵐ y ∂σ.prod σ, y.1 ∈ Icc p q ∧ y.2 ∈ Icc p q :=
    (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae ha)
  have h₁ (v : ℝ) (hv : v ∈ Icc (u+s) (u+2*s)) (hv' : v ∈ I) :=
    H u v (by linarith [hv.1]) (hI.out (hz hu) hv')
      ⟨u,left_mem_Icc.mpr (by linarith [hv.1]),hu⟩ (by linarith [hv.2])
  have h₂ (v : ℝ) (hv : v ∈ Icc (u+s) (u+2*s)) (hv' : v ∈ I) :=
    movements he he' hs₀ hs₁ hv hC.le hk hk' hk'' hJ (h₁ v hv hv').2
  constructor
  · filter_upwards [hx] with x h
    rw [h.1,h.2.2.2]
    exact ⟨(h₂ _ h.2.1 h.2.2.1).1,(h₂ _ h.2.1 h.2.2.1).2.1⟩
  intro R f
  constructor
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae ha'] with x h h'
    unfold f
    rw [h.1]
    exact (h₂ _ h.2.1 h.2.2.1).2.2 _ h'.1 _ h'.2
  have hint : Integrable (fun x => f x ^ 2) R := by
    apply integrable_square U
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae ha'] with x h h'
    have hJ' := (hJ.trans hj).trans (inner_labels U)
    rw [h.1]
    exact ⟨inner_labels U (hi (hz hu)),inner_labels U (hi h.2.2.1),hJ' h'.1,hJ' h'.2⟩
  rw [show (L/2)^2*(b*b)*s^2 = (L*s/2)^2*(b*b) by ring]
  refine square_lower (f := f) hS hb'.le (by positivity) hm hint ?_
  filter_upwards [hx] with x h
  have h₃ := h₁ _ h.2.1 h.2.2.1
  obtain ⟨i,j,hi',hj',hh⟩ := stable_pair (hi (hz hu)) (hi h.2.2.1) (hJ.trans hj)
    (by linarith [h.2.1.1]) he.le hC.le hr hr' hs h₃.1
    (fun y hy z hz => h₃.2 y (hJ hy) z (hJ hz))
  refine ⟨i,j,hi',hj',?_⟩
  intro y hy z hz
  unfold f
  simp only [h.1]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show s ≤ x.2.1-u by linarith [h.2.1.1]) hL.le) (by norm_num : (0:ℝ) ≤ 2)).trans
      (hh _ hy _ hz)

end Flows.Anosov.Scales
