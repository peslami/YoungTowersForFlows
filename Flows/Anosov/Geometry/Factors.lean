module

public import Flows.Anosov.Geometry.Expansion
public import Flows.Anosov.Geometry.ChartRates

/-! # Growth in the two strong directions at integer times -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter Real
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
  {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Multiplier at zero.
The differential of the identity preserves length. -/
theorem factor_zero (hl : letI := A.smooth; LineField L) (x : M) :
    A.factor L hl 0 x = 1 := by
  apply A.multiplier_unique hl (A.factor_spec hl _ x)
  intro v _
  have he : A.act 0 = id := funext A.zero
  rw [push,he,mfderiv_id,one_mul]
  rfl

/-- Multiplicative identity.
Apply the two differentials successively along the invariant line. -/
theorem factor_add (hl : letI := A.smooth; LineField L)
    (hi : ∀ s x v, v ∈ L x → A.push s x v ∈ L (A.act s x))
    (t s : ℝ) (x : M) :
    A.factor L hl (t+s) x = A.factor L hl t (A.act s x) * A.factor L hl s x := by
  apply A.multiplier_unique hl (A.factor_spec hl _ x)
  intro v hv
  calc
    _ = A.len (A.act t (A.act s x)) (A.push t (A.act s x) (A.push s x v)) :=
      congrArg₂ (fun p : M => fun w : Space => A.len p w)
        (A.add t s x).symm (A.push_comp t s x v).symm
    _ = _ := by rw [mul_assoc,A.factor_spec hl _ _ _ (hi s x v hv),A.factor_spec hl _ _ _ hv]

/-- Lower bound for iterated multipliers.
Iterate the positive minimum for a fixed time on the compact manifold. -/
theorem factor_lower (hl : letI := A.smooth; LineField L)
    (hi : ∀ s x v, v ∈ L x → A.push s x v ∈ L (A.act s x)) (t : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, ∀ x, exp (-b*n) ≤ A.factor L hl ((n:ℝ)*t) x := by
  let := A.compact
  let := A.connected
  obtain ⟨x₀,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty (A.factor_continuous hl t).continuousOn
  let b := max 1 (-log (A.factor L hl t x₀))
  have h₁ (x) : exp (-b) ≤ A.factor L hl t x := by
    refine le_trans ?_ (h (mem_univ x))
    rw [← Real.le_log_iff_exp_le (A.factor_pos hl t x₀)]
    exact neg_le.mpr (le_max_right _ _)
  refine ⟨b,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n x
  induction n with
  | zero => simp [A.factor_zero hl]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*t),A.factor_add hl hi,
      mul_add,mul_one,add_comm,exp_add]
    exact mul_le_mul (h₁ _) ih (exp_pos _).le (A.factor_pos hl _ _).le

/-- Upper bound on a line.
Evaluate the length estimate on a nonzero spanning vector. -/
theorem factor_upper (hl : letI := A.smooth; LineField L) (t : ℝ) (x : M)
    (a : ℝ) (ha : ∀ v ∈ L x, A.len (A.act t x) (A.push t x v) ≤ a * A.len x v) :
    A.factor L hl t x ≤ a := by
  obtain ⟨U,v,_,hx,_,h⟩ := hl x
  obtain ⟨hv,hL⟩ := h x hx
  have hv' : v x ∈ L x := by rw [hL]; exact Submodule.mem_span_singleton_self _
  exact le_of_mul_le_mul_right ((A.factor_spec hl t x _ hv').ge.trans (ha _ hv')) (A.len_pos _ hv)

/-- Reciprocal multipliers.
Follow each vector by the inverse transport. -/
theorem factor_reciprocal (hl : letI := A.smooth; LineField L)
    (hi : ∀ s x v, v ∈ L x → A.push s x v ∈ L (A.act s x))
    (t : ℝ) (x : M) :
    A.factor L hl (-t) (A.act t x) * A.factor L hl t x = 1 := by
  rw [← A.factor_add hl hi,neg_add_cancel,A.factor_zero hl]

/-- Expansion from inverse contraction.
Pass from an exponential upper bound in reversed time to a lower bound. -/
theorem expansion_lower (hl : letI := A.smooth; LineField L)
    (hi : ∀ s x v, v ∈ L x → A.push s x v ∈ L (A.act s x))
    (t : ℝ) (x : M) {C a : ℝ} (hC : 0 < C)
    (h : A.factor L hl (-t) (A.act t x) ≤ C * exp (-a*t)) :
    C⁻¹ * exp (a*t) ≤ A.factor L hl t x := by
  have h₀ := A.factor_pos hl t x
  have hh := mul_le_mul_of_nonneg_right h h₀.le
  rw [A.factor_reciprocal hl hi,neg_mul,exp_neg] at hh
  apply le_of_mul_le_mul_left _ (mul_pos hC (inv_pos.mpr (exp_pos (a*t))))
  convert hh using 1
  field_simp

/-- Stable multiplier.
Measure length change along the stable line. -/
def st (t : ℝ) (x : M) := A.factor A.stable A.stable_line t x
/-- Unstable multiplier.
Measure length change along the unstable line. -/
def un (t : ℝ) (x : M) := A.factor A.unstable A.unstable_line t x

/-- Uniform growth estimates.
Choose common constants for the stable and unstable directions
at all nonnegative integer times and their negatives. -/
theorem strong_rates :
    ∃ C c a b : ℝ, 0 < C ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧
      ∀ n : ℕ, ∀ x : M, c * exp (a*n) ≤ A.un n x ∧
        c * exp (-b*n) ≤ A.st n x ∧ A.st n x ≤ C * exp (-a*n) ∧
        c * exp (a*n) ≤ A.st (-n) x ∧ c * exp (-b*n) ≤ A.un (-n) x ∧
        A.un (-n) x ≤ C * exp (-a*n) := by
  have hs : ∀ s x v, v ∈ A.stable x → A.push s x v ∈ A.stable (A.act s x) :=
    fun s x v => (A.invariant s x v).1.mp
  have hu : ∀ s x v, v ∈ A.unstable x → A.push s x v ∈ A.unstable (A.act s x) :=
    fun s x v => (A.invariant s x v).2.mp
  obtain ⟨bs,hbs,hs'⟩ := A.factor_lower A.stable_line hs 1
  obtain ⟨bu,hbu,hu'⟩ := A.factor_lower A.unstable_line hu (-1)
  obtain ⟨C,a,hC,ha,h⟩ := A.hyperbolic
  let c := min 1 C⁻¹
  let b := max bs bu
  have hc : 0 < c := lt_min zero_lt_one (inv_pos.mpr hC)
  refine ⟨C,c,a,b,hC,hc,ha,hbs.trans_le (le_max_left _ _),fun n x => ?_⟩
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h₁ (y) : A.st n y ≤ C * exp (-a*n) :=
    A.factor_upper A.stable_line n y _ (h n hn y).1
  have h₂ (y) : A.un (-n) y ≤ C * exp (-a*n) :=
    A.factor_upper A.unstable_line (-n) y _ (h n hn y).2
  have h₃ := A.expansion_lower A.unstable_line hu n x hC (h₂ (A.act n x))
  have h₄ : C⁻¹ * exp (a*n) ≤ A.st (-n) x := by
    have h' := A.expansion_lower A.stable_line hs (-n) x (a := -a) hC
    simpa [st] using h' (by simpa [st] using h₁ (A.act (-n) x))
  have h₅ (b' : ℝ) (hb : b' ≤ b) : c * exp (-b*n) ≤ exp (-b'*n) :=
    (mul_le_of_le_one_left (exp_pos _).le (min_le_left _ _)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) hn))
  have h₆ := mul_le_mul_of_nonneg_right (show c ≤ C⁻¹ from min_le_right _ _) (exp_pos (a*n)).le
  refine ⟨h₆.trans h₃,(h₅ bs (le_max_left _ _)).trans ?_,h₁ x,h₆.trans h₄,
    (h₅ bu (le_max_right _ _)).trans ?_,h₂ x⟩
  · simpa [st] using hs' n x
  · simpa [un] using hu' n x

end Flows.Anosov.Flow
