module

public import Flows.Anosov.RelativeMotion.ScalesReverseLabels
public import Flows.Anosov.RelativeMotion.RelativeArcTime
public import Flows.Anosov.Passages.TransversePassageTransfer

/-! # Transport of the lower transverse estimate -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {n : ℕ} {l L C p q u v x y z t : ℝ}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {m : ∀ U, U ∈ P.s → Measure (ℝ × ℝ)}

/-- Transverse lower estimate.
Control stable length on strips above a specified minimum width. -/
def SRBLower (P : Parameters A) (m : ∀ U, U ∈ P.s → Measure (ℝ × ℝ)) :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ U, ∀ hU : U ∈ P.s, ∀ p q u v : ℝ,
    d ≤ q-p → u < v → Icc p q ⊆ ball (0:ℝ) U.r → Icc u v ⊆ ball (0:ℝ) U.r →
    v-u ≤ C * (m U hU).real (Icc p q ×ˢ Icc u v)

/-- Endpoint orders.
Allow both signs on each side of the rectangle. -/
theorem time_orders (ω : Circulation.Form) {I : Set ℝ}
    (h : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ c ∈ I, ∀ d ∈ I, c < d →
      |ω.time a b c d| ≤ L * (d-c))
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (ht : t ∈ I) :
    |ω.time x y z t| ≤ L * |t-z| := by
  have hv (a) (ha : a ∈ I) (b) (hb : b ∈ I) (hab : a ≤ b) :
      |ω.time a b z t| ≤ L * |t-z| := by
    rcases lt_trichotomy z t with hzt|hzt|hzt
    · rw [abs_of_pos (sub_pos.mpr hzt)]
      exact h _ ha _ hb hab _ hz _ ht hzt
    · rw [hzt]; simp [Circulation.Form.time]
    have eq : ω.time a b z t = -ω.time a b t z := by
      unfold Circulation.Form.time
      rw [intervalIntegral.integral_symm z t,intervalIntegral.integral_symm z t]
      ring
    rw [eq,abs_neg,abs_sub_comm,abs_of_pos (sub_pos.mpr hzt)]
    exact h _ ha _ hb hab _ ht _ hz hzt
  rcases le_total x y with hxy|hxy
  · exact hv _ hx _ hy hxy
  have eq : ω.time x y z t = -ω.time y x z t := by
    unfold Circulation.Form.time
    rw [intervalIntegral.integral_symm x y,intervalIntegral.integral_symm x y]
    ring
  rw [eq,abs_neg]
  exact hv _ hy _ hx hxy

/-- Circuit on a stopped band.
Transport the circuit and transverse measure to the terminal disk. -/
theorem stopped_time (Q : Band P n l) (hj : OrdConnected Q.R.J)
    (h₁ : coord Q.S.f n '' Icc Q.a Q.b ⊆ ball (0:ℝ) (Q.S.W n).r)
    (h₂ : coord Q.S.g n '' Icc Q.c Q.d ⊆ ball (0:ℝ) (Q.S.W n).r)
    (hm : ∀ U, ∀ hU : U ∈ P.s, InBox μ U.b (m U hU))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hL : 0 ≤ L)
    (hf : ∀ U ∈ P.s, ∀ a ∈ ball (0:ℝ) U.r, ∀ b ∈ ball (0:ℝ) U.r, a ≤ b →
      ∀ c ∈ ball (0:ℝ) U.r, ∀ d ∈ ball (0:ℝ) U.r, c < d →
      |(A.coefficients U.b).time a b c d| ≤ L * (d-c))
    (hc : ∀ U, ∀ hU : U ∈ P.s, ∀ p q u v : ℝ,
      l ≤ q-p → u < v → Icc p q ⊆ ball (0:ℝ) U.r → Icc u v ⊆ ball (0:ℝ) U.r →
      v-u ≤ C * (m U hU).real (Icc p q ×ˢ Icc u v)) :
    |(A.coefficients Q.U.b).time Q.a Q.b Q.c Q.d| ≤
      L*C * (m Q.U Q.member).real (Icc Q.a Q.b ×ˢ Icc Q.c Q.d) := by
  have hi : OrdConnected Q.R.I := Q.first.symm ▸ ordConnected_Icc
  have hw := Q.track.2.1 n le_rfl
  obtain ⟨hr,hs⟩ := P.regular Q.track
  obtain ⟨_,_,he⟩ := passage_transfer Q.track hi hj hr hs le_rfl
    (hm _ Q.member) (hm _ hw) (hp n) Q.first.ge Q.second measurableSet_Icc measurableSet_Icc
  obtain ⟨p,q,_,hf'⟩ := terminal_interval hr Q.hor Q.first.ge
  obtain ⟨u,v,huv,hg'⟩ := terminal_interval hs Q.ver Q.second
  have ha := left_mem_Icc.mpr Q.hor.le
  have hb := right_mem_Icc.mpr Q.hor.le
  have hu := left_mem_Icc.mpr Q.ver.le
  have hv := right_mem_Icc.mpr Q.ver.le
  have hs' {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |y-x| ≤ b-a :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hh := Q.reached.trans (hs' (hf'.le (mem_image_of_mem _ ha))
    (hf'.le (mem_image_of_mem _ hb)))
  have hg := hs' (hg'.le (mem_image_of_mem _ hu)) (hg'.le (mem_image_of_mem _ hv))
  rw [Q.transport_time ha hb hu hv,mul_assoc,Measure.real,he,hf',hg']
  have ht := time_orders _ (hf _ hw) (h₁ (mem_image_of_mem _ ha)) (h₁ (mem_image_of_mem _ hb))
    (h₂ (mem_image_of_mem _ hu)) (h₂ (mem_image_of_mem _ hv))
  exact ht.trans (mul_le_mul_of_nonneg_left (hg.trans
    (hc _ hw p q u v hh huv (hf'.ge.trans h₁) (hg'.ge.trans h₂))) hL)

end Flows.Anosov.Relative
