module

public import Flows.Framework.Profiles.Recenter
public import Flows.Framework.Profiles.AveragedContraction
public import Flows.Framework.Plaques.ScaleAmplitude

/-! # Extending the centered estimate to signed times -/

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

/-- Centered estimate for unit tests.
Fix the reference and dyadic scale before varying the index,
plaque, unit amplitude, test and nonnegative time. -/
structure CenteredEstimate (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (γ ξ Q C c : ℝ) : Prop where
  scale : 0 ≤ Q
  constant : 0 < C
  rate : 0 < c
  bound : ∀ (i : ℕ) (u : Profile X Y), u.Amplitude γ 1 → ∀ g, UnitLip g →
    ∀ t : ℝ, 0 ≤ t → |u.centered w ψ o ν Q i t g| ≤ C*2^(ξ*i)*Real.exp (-c*t)

namespace CenteredEstimate

/-- Signed times. On the negative half-line the
exponential and index factors are both at least one. -/
theorem signed (h : CenteredEstimate w ψ o ν γ ξ Q C c) (hx : 0 ≤ ξ)
    (ho : Measurable o) (hn : ν univ = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (i : ℕ) (u : Profile X Y), u.Amplitude γ 1 → ∀ g, UnitLip g →
      ∀ t : ℝ, |u.centered w ψ o ν Q i t g| ≤ D*2^(ξ*i)*Real.exp (-c*t) := by
  obtain ⟨B,hb,hu⟩ := w.centered_bound ψ ho hn
  refine ⟨max B C,hb.trans_le (le_max_left _ _),fun i u ha g hg t => ?_⟩
  rcases le_total 0 t with ht|ht
  · exact (h.bound i u ha g hg t ht).trans (by gcongr; exact le_max_right _ _)
  have hm := (hg.control.continuous one_pos).measurable
  have he := hu Q h.scale i u γ ha t 1 g hm (fun p => by
    simpa only [Real.norm_eq_abs] using hg.control.bound p)
  rw [abs_one,mul_one] at he
  have hi : 1 ≤ (2:ℝ)^(ξ*i) := Real.one_le_rpow (by norm_num) (by positivity)
  have ht' : 1 ≤ Real.exp (-c*t) := Real.one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.rate.le) ht)
  exact he.trans ((le_max_left B C).trans ((le_mul_of_one_le_right
    (hb.le.trans (le_max_left _ _)) hi).trans (le_mul_of_one_le_right (by positivity) ht')))

/-- Bounded time offsets.
For a fixed radius the cost of a time offset is absorbed in
the constant, uniformly over both indices of the finite sum. -/
theorem radius (h : CenteredEstimate w ψ o ν γ ξ Q C c) (hw : w.Reference) (hx : 0 ≤ ξ)
    (ho : Measurable o) (hn : ν univ = 1) (hr : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ (i : ℕ) (u : Profile X Y), u.Amplitude γ R → ∀ g, UnitLip g →
      ∀ t : ℝ, |u.centered w ψ o ν Q i t g| ≤ D*2^(ξ*i)*Real.exp (-c*t) := by
  obtain ⟨B,hb,hs⟩ := h.signed hx ho hn
  obtain ⟨A,ha,he⟩ := hw.recenter ψ ho hn γ
  have hp : 0 < R := by linarith
  refine ⟨A*R^2*B*Real.exp (c*R),by positivity,fun i u hu g hg t => ?_⟩
  obtain ⟨n,m,a,d,v,hu',hd,eq⟩ := he R hr u hu i
  rw [eq Q t g 1 (hg.control.continuous one_pos).measurable
    (fun p => by simpa only [Real.norm_eq_abs] using hg.control.bound p)]
  let E := B*2^(ξ*i)*Real.exp (-c*t+c*R)
  have hE : 0 < E := by unfold E; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (b := (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m k), |d k j|)*E) ?_ ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    obtain ⟨_,ham,hv⟩ := hu' k (Finset.mem_range.mp hk) j (Finset.mem_range.mp hj)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hs i _ ham g hg _).trans ?_) (abs_nonneg _)
    unfold E
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hv).1 h.rate.le]
  · refine (mul_le_mul_of_nonneg_right hd hE.le).trans_eq ?_
    unfold E
    rw [Real.exp_add]
    ring

end CenteredEstimate
end
end Flows.Framework
