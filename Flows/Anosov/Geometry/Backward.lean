module

public import Flows.Anosov.Geometry.FrameBound

/-! # Inverse differential and graph contraction -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter Real
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Triangle inequality for length.
Estimate components in the same tangent space. -/
theorem len_add (x : M) (u v : TangentSpace I₃ x) :
    A.len x (u+v) ≤ A.len x u + A.len x v := by
  let := A.metric
  exact norm_add_le _ _

/-- Uniform speed bounds.
The generator never vanishes on the compact manifold. -/
theorem speeds :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ x, k ≤ A.len x (A.X x) ∧ A.len x (A.X x) ≤ K := by
  let := A.compact
  let := A.connected
  let := A.smooth
  have hc : Continuous (fun x => A.len x (A.X x)) :=
    continuous_iff_continuousAt.mpr fun x => A.len_continuous (A.generator x).continuousAt
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨_,_,A.len_pos p (A.nonzero p),A.len_pos q (A.nonzero q),
    fun x => ⟨hp (mem_univ x),hq (mem_univ x)⟩⟩

/-- Transport in the full tangent space.
Bound all three components before using the projection estimate. -/
theorem push_bound {D B s : ℝ} (t : ℝ) (x : M) (v : TangentSpace I₃ x)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hb : A.BoundedFrame B x)
    (hst : s * A.st t x ≤ D) (hun : s * A.un t x ≤ D)
    (hX : s * A.len (A.act t x) (A.X (A.act t x)) ≤ D * A.len x (A.X x)) :
    s * A.len (A.act t x) (A.push t x v) ≤ D * B * A.len x v := by
  have h : v ∈ A.stable x ⊔ A.unstable x ⊔ Submodule.span ℝ {A.X x} := by
    rw [sup_right_comm,A.splitting]
    exact Submodule.mem_top
  obtain ⟨d,hd,e,he,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,ha,b,hb',rfl⟩ := Submodule.mem_sup.mp hd
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp he
  have h₁ := A.factor_spec A.stable_line t x a ha
  have h₂ := A.factor_spec A.unstable_line t x b hb'
  have h₃ : A.push t x (A.X x) = A.X (A.act t x) := A.generator_invariant t x
  rw [map_add,map_add,map_smul,h₃]
  refine (mul_le_mul_of_nonneg_left ((A.len_add _ _ _).trans
    (add_le_add_left (A.len_add _ _ _) _)) hs).trans ?_
  rw [h₁,h₂,A.len_smul,mul_add,mul_add,← mul_assoc s,← mul_assoc s,mul_left_comm s |r|,
    mul_assoc D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb a ha b hb' r) hD)
  rw [A.len_smul,mul_add D,mul_add D,mul_left_comm D |r|]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hst (A.len_nonneg x a))
    (mul_le_mul_of_nonneg_right hun (A.len_nonneg x b)))
    (mul_le_mul_of_nonneg_left hX (abs_nonneg _))

/-- Inverse differential estimate.
Control inverse transport by the reciprocal length factor
on the contracting line, in either time direction. -/
theorem inverse_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ x,
      (∀ v : TangentSpace I₃ (A.act n x),
        A.len (A.act (-n) (A.act n x)) (A.push (-n) (A.act n x) v) ≤
          K / A.st n x * A.len (A.act n x) v) ∧
      (∀ v : TangentSpace I₃ (A.act (-n) x),
        A.len (A.act n (A.act (-n) x)) (A.push n (A.act (-n) x) v) ≤
          K / A.un (-n) x * A.len (A.act (-n) x) v) := by
  obtain ⟨B,hB,hb⟩ := A.projections
  obtain ⟨k,K,hk,hK,hv⟩ := A.speeds
  obtain ⟨C,c,a,b,hC,_,ha,_,h⟩ := A.strong_rates
  let D := max 1 (max (C*C) (C*K/k))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have h₁ : C*C ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : C*K ≤ D*k :=
    (div_le_iff₀ hk).mp (le_max_of_le_right (le_max_right _ _))
  refine ⟨D*B,mul_pos hD (zero_lt_one.trans_le hB),fun n x => ?_⟩
  have h₃ : C*exp (-a*n) ≤ C :=
    mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg _)))
  have hs (z) : A.st n z ≤ C := (h n z).2.2.1.trans h₃
  have hu (z) : A.un (-n) z ≤ C := (h n z).2.2.2.2.2.trans h₃
  have h₄ {s} (hs : s ≤ C) (y z : M) :
      s * A.len y (A.X y) ≤ D * A.len z (A.X z) :=
    (mul_le_mul hs (hv y).2 (A.len_nonneg _ _) hC.le).trans
      (h₂.trans (mul_le_mul_of_nonneg_left (hv z).1 hD.le))
  constructor
  · intro v
    have h₅ : A.st n x * A.st (-n) (A.act n x) = 1 := by
      rw [mul_comm]
      exact A.factor_reciprocal A.stable_line (fun s y v => (A.invariant s y v).1.mp) n x
    have hp : 0 < A.st n x := A.factor_pos A.stable_line n _
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (A.st n x)]
    exact A.push_bound _ _ _ hD.le hp.le (hb _) (h₅.trans_le (le_max_left _ _))
      ((mul_le_mul (hs _) (hu _) (A.factor_pos A.unstable_line _ _).le hC.le).trans h₁)
      (h₄ (hs x) _ _)
  · intro v
    have h₅ : A.un (-n) x * A.un n (A.act (-n) x) = 1 := by
      rw [mul_comm]
      simpa [un] using A.factor_reciprocal A.unstable_line
        (fun s y v => (A.invariant s y v).2.mp) (-n) x
    have hp : 0 < A.un (-n) x := A.factor_pos A.unstable_line _ _
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (A.un (-n) x)]
    exact A.push_bound _ _ _ hD.le hp.le (hb _)
      ((mul_le_mul (hu _) (hs _) (A.factor_pos A.stable_line _ _).le hC.le).trans h₁)
      (h₅.trans_le (le_max_left _ _)) (h₄ (hu x) _ _)

/-- Inverse differential norm.
Measure inverse transport at the image in the Riemannian metric. -/
def backNorm (t : ℝ) (x : M) :=
  let := A.metric
  ‖A.push (-t) (A.act t x)‖

/-- Nonnegative inverse norm.
Use the operator norm of the inverse differential. -/
theorem backNorm_nonneg (t : ℝ) (x : M) : 0 ≤ A.backNorm t x := by
  let := A.metric
  exact norm_nonneg (A.push (-t) (A.act t x))

/-- Operator bound for the inverse.
Pass from the vector estimate to the operator norm. -/
theorem backNorm_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ x,
      A.backNorm n x ≤ K / A.st n x ∧ A.backNorm (-n) x ≤ K / A.un (-n) x := by
  let := A.metric
  obtain ⟨K,hK,h⟩ := A.inverse_bound
  refine ⟨K,hK,fun n x => ⟨?_,?_⟩⟩
  · exact (A.push (-n) (A.act n x)).opNorm_le_bound
      (div_nonneg hK.le (A.factor_pos A.stable_line n x).le) (h n x).1
  · rw [backNorm,neg_neg]
    exact (A.push n (A.act (-n) x)).opNorm_le_bound
      (div_nonneg hK.le (A.factor_pos A.unstable_line (-n) x).le) (h n x).2

/-- Contraction inequalities.
The second inequality accounts for the Hölder variation of the old derivative. -/
def Contracts (η L D : ℝ) : Prop := L*D < 1/4 ∧ L*D*D^η < 1/4

/-- Simultaneous contraction.
Fix the exponent before choosing the time. The same time works
for all base points and both directions. -/
theorem contracted_coefficients :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ C : ℝ, 0 < C →
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ x,
        Contracts η (C * A.st n x / A.un n x) (A.backNorm n x) ∧
        Contracts η (C * A.un (-n) x / A.st (-n) x) (A.backNorm (-n) x) := by
  obtain ⟨_,c,a,b,_,hc,ha,hb,h⟩ := A.strong_rates
  obtain ⟨K,hK,h'⟩ := A.backNorm_bound
  obtain ⟨η,he,he',_,ht⟩ := Charts.contraction ha hb hc
  refine ⟨η,he,he',fun C hC => ?_⟩
  have h₁ := tendsto_natCast_atTop_atTop.eventually (ht (max C K) (lt_max_of_lt_left hC))
  filter_upwards [h₁] with n hn
  refine ⟨by exact_mod_cast hn.1,fun x => ?_⟩
  have h₂ {u s D} (hu : c * exp (a*n) ≤ u) (hs : c * exp (-b*n) ≤ s)
      (hd : 0 ≤ D) (hd' : D ≤ K/s) : Contracts η (C*s/u) D := by
    have hu₀ : 0 < u := (mul_pos hc (exp_pos _)).trans_le hu
    have hs₀ : 0 < s := (mul_pos hc (exp_pos _)).trans_le hs
    exact hn.2 u s _ D hu hs (by positivity) hd
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀.le) hu₀.le)
      (hd'.trans (div_le_div_of_nonneg_right (le_max_right _ _) hs₀.le))
  obtain ⟨hu,hs,_,hs',hu',_⟩ := h n x
  exact ⟨h₂ hu hs (A.backNorm_nonneg _ _) (h' n x).1,
    h₂ hs' hu' (A.backNorm_nonneg _ _) (h' n x).2⟩

end Flows.Anosov.Flow
