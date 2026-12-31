module

public import Flows.Framework.Obstructions.ObstructionSeries
public import Flows.Framework.Criteria.WordComparison

/-! # The scalar renewal identity -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

variable (x₀ : X) (u : ι → ℂ)

variable {T u}

/-- Summing under the transfer.
A product of two summable majorants controls the double series. -/
theorem Size.exchange {ε : ℝ} (hu : Size T u ε) {g : ℕ → X → ℂ} {b : ℕ → ℝ}
    (hb : Summable b) (hg : ∀ n x, ‖g n x‖ ≤ b n) (x : X) :
    Summable (fun n => transfer T u (g n) x) ∧
    (∑' n, transfer T u (g n) x) = transfer T u (fun y => ∑' n, g n y) x := by
  obtain ⟨_,_,hs⟩ := hu x
  let a := fun n i => u i * ((T.q i x : ℂ)*g n (T.B.inverse i x))
  have hh : Summable (uncurry a) := by
    have ha := hb.mul_of_nonneg hs.summable (fun n => (norm_nonneg _).trans (hg n x))
      (fun i => mul_nonneg (norm_nonneg _) (T.strips.positive _ _).le)
    refine Summable.of_norm_bounded ha ?_
    rintro ⟨n,i⟩
    simp only [uncurry,a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (T.strips.positive i x)]
    rw [← mul_assoc,mul_comm (b n)]
    exact mul_le_mul_of_nonneg_left (hg n _) (mul_nonneg (norm_nonneg _) (T.strips.positive _ _).le)
  refine ⟨hh.prod,hh.tsum_comm.symm.trans ?_⟩
  unfold transfer
  apply tsum_congr
  intro i
  simp only [a,tsum_mul_left]

/-- Renewal up to a constant.
The transferred series differs from the original one by
the initial function and a single scalar. -/
theorem Control.renew (h : Control T f D) (ht : Long T) (hu : Close T u) (x : X) :
    series T x₀ u f x - transfer T u (series T x₀ u f) x = f x - scalar T x₀ u f := by
  have hr := factor_range T
  have he := hu.size.exchange
    ((summable_geometric_of_lt_one (by linarith [hr.1] : 0 ≤ factor T) hr.2).mul_right D)
    (g := fun n => (centered T x₀ u)^[n] f) (fun n => (h.iterate x₀ ht hu n).bound)
  have hs : series T x₀ u f x = f x +
      (transfer T u (series T x₀ u f) x - transfer T u (series T x₀ u f) x₀) := by
    unfold series
    rw [(h.summable x₀ ht hu x).tsum_eq_zero_add,← (he x).2,← (he x₀).2,
      ← (he x).1.tsum_sub (he x₀).1]
    congr 1
    apply tsum_congr
    intro n
    rw [iterate_succ_apply']
    rfl
  rw [hs,scalar]
  ring

/-- Unit input. -/
theorem unit_control (T : YoungStructure ψ X Y ι) : Control T (fun _ => 1) 1 := by
  have hc := T.constant
  exact ⟨one_pos.le,fun _ => by simp,fun _ _ => by simp,fun x z => by
    rw [sub_self,norm_zero]; positivity⟩

/-- Numerator of the renewal sum.
The combination cancels the constants in the two renewal identities. -/
def numerator (T : YoungStructure ψ X Y ι) (x₀ : X) (u : ι → ℂ) (f : X → ℂ) (x : X) :=
  denominator T x₀ u * series T x₀ u f x +
    scalar T x₀ u f * series T x₀ u (fun _ => 1) x

/-- Linearity under summable bounds.
Move both coefficients through the branch sum. -/
theorem Size.combine {ε : ℝ} {g : X → ℂ} (hu : Size T u ε)
    (hf : ∀ x, ‖f x‖ ≤ D) (hg : ∀ x, ‖g x‖ ≤ H) (a b : ℂ) (x : X) :
    transfer T u (fun z => a*f z + b*g z) x =
      a*transfer T u f x + b*transfer T u g x := by
  unfold transfer
  rw [← tsum_mul_left,← tsum_mul_left,
    ← ((hu.bound hf x).1.mul_left a).tsum_add ((hu.bound hg x).1.mul_left b)]
  apply tsum_congr
  intro i
  ring

/-- Scalar renewal equation.
Keep the identity in product form even at a zero of the denominator. -/
theorem Control.identity (h : Control T f D) (ht : Long T) (hu : Close T u) (x : X) :
    numerator T x₀ u f x - transfer T u (numerator T x₀ u f) x =
      denominator T x₀ u * f x := by
  have hv := unit_control T
  unfold numerator
  rw [hu.size.combine (h.bound_series x₀ ht hu) (hv.bound_series x₀ ht hu)]
  have he := h.renew x₀ ht hu x
  have hh := hv.renew x₀ ht hu x
  rw [sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hh,denominator]
  ring

end
end Flows.Framework.YoungStructure.Obstruction
