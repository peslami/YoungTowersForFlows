module

public import Flows.Framework.Decay.RecoverySum

/-! # Recovery estimates for a family of product profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
namespace Recovery
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Recovered family.
At each depth and past, record the product form and the two
height estimates. The only norm integrated over the past is the
height norm. The normalized past measure may live on symbolic pasts. -/
structure Family (μ : Measure Z) (P : ℕ → ℕ → Z → Profile X Y)
    (v : ℕ → ℕ → Z → ℝ) (γ K C c q : ℝ) : Prop where
  integrable : ∀ k e, e ≤ k → Integrable (v k e) μ
  decay : ∀ k, level μ v k ≤ C*Real.exp (-c*(q+k))
  product : ∀ k e, e ≤ k → ∀ y, ∃ (H : X → ℝ) (f : ℝ → ℝ) (hf : SobolevLine f),
    (P k e y).ProductBounds H f γ K C (q+k) ∧
    hf.normH1 ≤ C*Real.exp (C*(q+k)) ∧ v k e y = ‖hf.finite.toLp f‖

/-- Uniform estimate after recovery.
The prefactor is chosen before the depth, the initial scale and
the recovered family. The past integral and the depth sum for
the constant test supply the cancellation hypothesis. -/
theorem family_bound (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (hμ : μ univ = 1) (γ : ℝ) (hK : 0 < K)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ q : ℝ, 1 ≤ q →
      ∀ P v, Family μ P v γ K C c q → ∀ g, UnitLip g → ∀ t x : ℝ,
      let F := fun k e y => (P k e y).observe ψ o ν t g
      let m := fun k e y => (P k e y).mass ν
      (∀ k e, e ≤ k → Integrable (F k e) μ) → (∀ k e, e ≤ k → Integrable (m k e) μ) →
      HasSum (level μ F) x → HasSum (level μ m) 0 →
      |x| ≤ A * ∑' p : ℕ × ℕ, Real.exp (-a*(q+p.1+p.2)) *
        w.localWindow ψ o ν γ Q g p.2 t ((C+2)*(q+p.1)) := by
  obtain ⟨A,hA,he⟩ := hw.product_observation ψ ho hn γ
  obtain ⟨a,ha,ha',ha''⟩ := rate hC hc
  obtain ⟨B,_,hb⟩ := w.local_bounds ψ ho hn
  refine ⟨A*K*(C+2)^2*((12/c)^3*C),a,by positivity,ha,?_⟩
  intro Q hQ q hq P v h g hg t x F m hF hm hf hz
  let W (k i : ℕ) := w.localWindow ψ o ν γ Q g i t ((C+2)*(q+k))
  have hl (k i) : 0 ≤ W k i := Profile.local_nonneg _ _ _ _ _ _ _ _ _ _
  have hu (k i) : W k i ≤ B := (hb Q hQ γ g hg i t _).1
  have hv (k e) (hk : e ≤ k) (y) : 0 ≤ v k e y := by
    obtain ⟨_,_,_,_,_,eq⟩ := h.product k e hk y
    rw [eq]
    exact norm_nonneg _
  refine total_bound hμ hC hc ha ha' ha'' hq h.integrable hv h.decay hl hu hF hm hf hz
    ((w.output Q 0).observe ψ o ν t g) (by positivity) ?_
  intro k e hk y
  obtain ⟨H,f,hf',hp,hs,eq⟩ := h.product k e hk y
  rw [eq]
  have hq' : 1 ≤ q+k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : C*(q+k)+2 ≤ (C+2)*(q+k) := by linarith
  have hr' : 1 ≤ (C+2)*(q+k) := by nlinarith
  exact (he Q hQ C K (q+k) _ hC hK.le hr' hr _ H f hf' hp hs g hg t).trans_eq
    (by unfold W; ring)
end Recovery
end
end Flows.Framework
