module

public import Flows.Anosov.RelativeMotion.RelativeChain

/-! # First expansion to a fixed scale -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {r ρ h : ℝ} {D : Set M}

/-- One-step growth.
Bound expansion over one additional step. -/
theorem one_step (A : Flow M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ p, A.un (n+1:ℕ) p ≤ C * A.un n p := by
  let := A.compact
  let := A.connected
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (A.factor_continuous A.unstable_line 1).continuousOn
  refine ⟨max 1 (A.un 1 x),le_max_left _ _,fun n p => ?_⟩
  rw [un,Nat.cast_succ,add_comm,A.factor_add A.unstable_line
    (fun t y v => (A.invariant t y v).2.mp)]
  exact mul_le_mul_of_nonneg_right ((hx (mem_univ _)).trans (le_max_right _ _))
    (A.factor_pos A.unstable_line _ _).le

/-- Expansion threshold.
Test all points of the set at the given time. -/
def Reaches (A : Flow M) (D : Set M) (h ρ : ℝ) (n : ℕ) :=
  ∃ p ∈ D, ρ ≤ |h| * A.un n p

/-- Eventual crossing.
Use uniform expansion for a nonzero width. -/
theorem unstable_crossing (A : Flow M) (hD : D.Nonempty) (hh : h ≠ 0) (ρ : ℝ) :
    ∃ n : ℕ, Reaches A D h ρ n := by
  obtain ⟨p,hp⟩ := hD
  obtain ⟨_,c,a,_,_,hc,ha,_,hb⟩ := A.strong_rates
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  obtain ⟨n,hn⟩ := ((((tendsto_exp_atTop.comp ht).const_mul_atTop hc).const_mul_atTop
    (abs_pos.mpr hh)).eventually (eventually_ge_atTop ρ)).exists
  exact ⟨n,p,hp,hn.trans (mul_le_mul_of_nonneg_left (hb n p).1 (abs_nonneg _))⟩

/-- Bounded depth.
Exclude early crossings for all sufficiently small widths. -/
theorem early (A : Flow M) (hρ : 0 < ρ) (m : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ n ≤ m, ∀ p, |h| * A.un n p < ρ := by
  let := A.compact
  let := A.connected
  apply (eventually_all_finite (finite_Iic m)).2
  intro n _
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (A.factor_continuous A.unstable_line n).continuousOn
  have hh : ContinuousAt (fun h : ℝ => |h| * A.un n x) 0 := by fun_prop
  filter_upwards [hh.eventually (gt_mem_nhds (by simpa using hρ))] with h ht
  exact fun p => (mul_le_mul_of_nonneg_left (hx (mem_univ p)) (abs_nonneg h)).trans_lt ht

/-- Stopping time.
Force the crossing after an arbitrary fixed horizon while retaining the terminal upper bound. -/
theorem stopping (A : Flow M) (hr : 0 < r) :
    ∃ ρ > 0, ∀ m : ℕ, ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ D : Set M, D.Nonempty →
      ∃ n > m, Reaches A D h ρ n ∧
        (∀ i < n, ¬ Reaches A D h ρ i) ∧ ∀ p ∈ D, |h| * A.un n p ≤ r := by
  classical
  obtain ⟨C,hC,h⟩ := one_step A
  have hc := zero_lt_one.trans_le hC
  let ρ := r/C
  have hp : 0 < ρ := div_pos hr hc
  refine ⟨ρ,hp,fun m => ?_⟩
  filter_upwards [(early A hp m).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw'
  intro D hD
  have he := unstable_crossing A hD (show w ≠ 0 from hw') ρ
  have hg : m < Nat.find he := by
    by_contra! hl
    obtain ⟨p,_,ht⟩ := Nat.find_spec he
    exact (hw _ hl p).not_ge ht
  refine ⟨Nat.find he,hg,Nat.find_spec he,fun _ => Nat.find_min he,?_⟩
  intro p hp'
  let i := Nat.find he - 1
  have hi : i < Nat.find he := by unfold i; omega
  have hh : |w| * A.un i p < ρ :=
    lt_of_not_ge (fun hn => Nat.find_min he hi ⟨p,hp',hn⟩)
  rw [show Nat.find he = i + 1 by omega]
  refine (mul_le_mul_of_nonneg_left (h i p) (abs_nonneg w)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh.le hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

end Flows.Anosov.Relative
