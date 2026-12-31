module

public import Flows.Anosov.Equilibrium.AppendixScaleTime

/-! # Cancelling the conformal factor on two nested subsets -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}
variable {φ : M → ℝ} {α K P δ τ : ℝ} {C : Set (LeafDistance A ℝ a)}
    {c B : ℝ≥0∞}

/-- Relative mass from two translated integrals.
Allow an arbitrary common additive term in the logarithms. -/
theorem relative_mass {μ : Measure ℝ} {Z W : Set ℝ} {f : ℝ → ℝ} {u b m H : ℝ}
    (hm : 0 < m) (hH : 0 < H) (hz : MeasurableSet Z) (hw : MeasurableSet W)
    (hf : μ W ≠ ⊤) (hs : W ⊆ Z)
    (hd : ∀ x ∈ Z, |f x - u| ≤ b)
    (hu : (∫⁻ x in Z, ENNReal.ofReal (exp (f x)) ∂μ) ≤ ENNReal.ofReal H)
    (hl : ENNReal.ofReal m ≤ ∫⁻ x in W, ENNReal.ofReal (exp (f x)) ∂μ) :
    0 < μ.real W ∧ m / (exp (2*b) * H) * μ.real Z ≤ μ.real W := by
  have hp : ENNReal.ofReal (exp (u-b)) * μ Z ≤ ENNReal.ofReal H := by
    rw [← setLIntegral_const]
    refine le_trans ?_ hu
    apply setLIntegral_mono' hz
    intro x hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [(abs_le.mp (hd x hx)).1]))
  have hq : ENNReal.ofReal m ≤ ENNReal.ofReal (exp (u+b)) * μ W := by
    rw [← setLIntegral_const]
    refine hl.trans ?_
    apply setLIntegral_mono' hw
    intro x hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [(abs_le.mp (hd x (hs hx))).2]))
  have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have hq' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal hH.le] at hp'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal hm.le] at hq'
  change exp _ * μ.real Z ≤ _ at hp'
  change _ ≤ exp _ * μ.real W at hq'
  have hy := pos_of_mul_pos_right (hm.trans_le hq') (exp_pos _).le
  refine ⟨hy,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < exp (2*b)*H)]
  calc
    _ ≤ exp (u+b) * μ.real W * μ.real Z := mul_le_mul_of_nonneg_right hq' measureReal_nonneg
    _ = μ.real W * (exp (2*b) * (exp (u-b) * μ.real Z)) := by
      rw [show u+b = 2*b+(u-b) by ring,exp_add]
      ring
    _ ≤ _ := by gcongr

/-- Uniform comparison at a fixed relative size.
Apply the same translation to both subsets. The smaller set contains the
inner ball and the larger set stays inside the outer ball. -/
theorem MassBounds.nested {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) {κ : ℝ} (hk : 0 < κ) :
    ∃ l k : ℝ, 0 < l ∧ 0 < k ∧ ∀ D ∈ C, D.ArcTranslation →
      ∀ x d : ℝ, 0 < d → d ≤ l → ∀ Z W : Set ℝ, MeasurableSet Z → MeasurableSet W →
        W ⊆ Z → ball x (κ*d) ⊆ W → Z ⊆ closedBall x d →
        let μ := D.leafMeasure ha φ P r
        0 < μ.real W ∧ k * μ.real Z ≤ μ.real W := by
  obtain ⟨l,e,hl,he,_,hg⟩ := common_scale A ha hk
  obtain ⟨m,hm,g⟩ := h.lower hφ hα hr hc he
  obtain ⟨H,hH,f⟩ := h.upper hφ hα hr hc hτ 1
  let m' := min m 1
  have hm' : 0 < m' := lt_min hm one_pos
  have hmt : m' ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hm₀ := ENNReal.toReal_pos hm'.ne' hmt
  let b := K / (a*α) * (1:ℝ)^α
  have hH₀ : 0 < H.toReal+1 := by positivity
  refine ⟨l,m'.toReal/(exp (2*b)*(H.toReal+1)),hl,by positivity,?_⟩
  intro D hD hA x d hd hd' Z W hz hw hs hi ho μ
  obtain ⟨t,ht,h₁,h₂⟩ := hg D hA x d hd hd'
  obtain ⟨E,hE,u,hp,hu⟩ := hc D hD t
  have h₃ (y : ℝ) : dist (u y) (u x) = D.d t x y := by
    rw [dist_comm,← E.initial,hu,zero_add]
  have h₄ : u '' Z ⊆ ball (u x) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    rw [mem_ball,h₃]
    exact h₁ y ((dist_comm x y).trans_le (ho hy))
  have h₅ : ball (u x) e ⊆ u '' W := by
    intro y hy
    refine ⟨u.symm y,hi ?_,u.apply_symm_apply _⟩
    rw [mem_ball,dist_comm]
    exact h₂ _ (by rwa [← h₃,u.apply_symm_apply])
  obtain ⟨J,hJ,hj⟩ := h.upper hφ hα hr hc hτ (d+1)
  have hf : μ W ≠ ⊤ := ne_of_lt ((measure_mono
    ((hs.trans ho).trans (closedBall_subset_ball (lt_add_one d)))).trans_lt
    ((hj D hD x).trans_lt (lt_top_iff_ne_top.mpr hJ)))
  refine relative_mass (u := -A.logCost φ P t (D.point x)) (b := b)
    (f := fun y => t*P - Visits.total A φ t (D.point y)) hm₀ hH₀ hz hw hf hs ?_ ?_ ?_
  · intro y hy
    have hh := D.cost_distortion (P := P) hφ hα ha ht (h₁ y ((dist_comm x y).trans_le (ho hy))).le
    unfold logCost at hh ⊢
    convert hh using 2
    ring
  · rw [← translate_measure hφ hα ha hr P t u hp hu hz]
    refine (measure_mono h₄).trans ((f E hE _).trans ?_)
    exact (ENNReal.ofReal_toReal hH).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  rw [← translate_measure hφ hα ha hr P t u hp hu hw,ENNReal.ofReal_toReal hmt]
  exact (min_le_left _ _).trans ((g E hE _).trans (measure_mono h₅))

end Flows.Anosov.Flow.LeafDistance
