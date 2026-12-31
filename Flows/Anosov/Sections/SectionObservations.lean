module

public import Flows.Anosov.Sections.SectionSpeed
public import Flows.Anosov.Equilibrium.Variational
public import Flows.Framework.Profiles.AveragedContraction

/-! # Unit-time observations along strong plaques -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov.Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}

/-- Unit observation. Bound one factor in
the squared difference by two and the other by the distance. -/
theorem unit_observation {g : M → ℝ} (hg : UnitLip g) {p q : M} {a b K : ℝ}
    (h : ∀ s ∈ Ico (0:ℝ) 1, dist (A.act (s+a) p) (A.act (s+b) q) ≤ K) :
    orbitDifference A.borelFlow g p q a b ≤ 2*K := by
  unfold orbitDifference
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2*K)
    (by simp) ?_).trans_eq (by simp [Measure.real])
  intro s hs
  let x := A.act (s+a) p
  let y := A.act (s+b) q
  have he : |g x - g y| ≤ K := by
    have hh := hg.control.variation x y
    rw [Real.norm_eq_abs,rpow_one,one_mul] at hh
    exact hh.trans (h s hs)
  have hd : |g x - g y| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add (hg.control.bound x)
      (hg.control.bound y)).trans_eq (by norm_num))
  change ‖|g x - g y| ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul hd he (abs_nonneg _) (by norm_num)

/-- Count comparison. A partial return
with lower bound d uses at least nd time for n returns. -/
theorem count_rate {X : Type*} (D : PartialReturn X) {c t ρ : ℝ}
    (hc : 0 < c) (hr : exp (-c*D.c) ≤ ρ) (ht : 0 ≤ t) (x : X) :
    exp (-c*t) ≤ ρ ^ D.count x t := by
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hr _)
  rw [← exp_nat_mul,exp_le_exp]
  have he := (le_div_iff₀ D.positive).mp (D.bound x ht)
  exact (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hc.le)).trans_eq (by ring)

namespace PlaqueDomain
variable (Q : PlaqueDomain U)

/-- The three elapsed-time estimates.
The constants are fixed before choosing the partial return.
Any contraction factor above the indicated threshold works. -/
theorem time_estimates {L : ℝ} (hb : ∀ w ∈ Q.origins.I ×ˢ Q.origins.J,
    |Q.origins.s w.1 w.2| ≤ L ∧ |Q.origins.u w.1 w.2| ≤ L)
    (hi : ∀ x z : Q.origins.I, dist x z ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ D : PartialReturn Q.origins.I,
      ∀ ρ ζ : ℝ, exp (-c*D.c) ≤ ρ → 0 < ζ → ζ ≤ 1 →
        TimeEstimates A.borelFlow
          (fun p : Q.origins.I × Q.origins.J => Q.origins.oS p.1 p.2)
          (fun p : Q.origins.I × Q.origins.J => Q.origins.oU p.1 p.2)
          D ρ ζ C := by
  obtain ⟨H,K,c,hH,hK,hc,h⟩ := Q.contraction hb
  obtain ⟨B,hB,hs⟩ := A.orbit_speed
  let W := max H (max K B)
  have hw : 0 < W := hH.trans_le (le_max_left _ _)
  have pow_bound {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
      r ≤ r ^ z := by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp hr hu hz'
      (fun _ he => by linarith)
  refine ⟨2*W,c,by positivity,hc,fun D ρ ζ hr hz hz' => ⟨?_,?_,?_⟩⟩
  · intro g hg x y v t ht
    rw [mul_assoc]
    apply unit_observation hg
    intro s hs'
    refine ((h _ (add_nonneg hs'.1 ht) x x.property y y.property).1 v v.property).trans ?_
    refine mul_le_mul (le_max_left _ _) (le_trans ?_ (count_rate D hc hr ht x)) (exp_pos _).le hw.le
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hs'.1) (by linarith))
  · intro g hg x z y t ht
    rw [mul_assoc]
    apply unit_observation hg
    intro s hs'
    have ht' : 0 ≤ t-s := sub_nonneg.mpr (hs'.2.le.trans ht)
    rw [show s + -t = -(t-s) by ring]
    refine ((h _ ht' x x.property y y.property).2 z z.property).trans ?_
    have he : exp (-c*(t-s)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) ht')
    have hk : K * exp (-c*(t-s)) ≤ W :=
      (mul_le_of_le_one_right hK.le he).trans ((le_max_left _ _).trans (le_max_right _ _))
    apply mul_le_mul hk _ (abs_nonneg _) hw.le
    change |x.val - z.val| ≤ (dist x.val z.val) ^ ζ
    rw [← Real.dist_eq]
    exact pow_bound dist_nonneg (hi x z) hz hz'
  intro g hg x y s a ha
  rw [mul_assoc]
  apply unit_observation hg
  intro u _
  refine (hs _ _ _).trans ?_
  rw [add_zero,add_sub_cancel_left]
  exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
    (pow_bound (abs_nonneg _) ha hz hz') (abs_nonneg _) hw.le

end PlaqueDomain
end Flows.Anosov.Records
