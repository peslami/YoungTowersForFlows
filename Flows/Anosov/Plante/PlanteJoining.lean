module

public import Flows.Anosov.Plante.PassageTimes
public import Flows.Anosov.Plante.PlanteCover

/-! # Joining long passages with controlled endpoint errors -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {K c ρ δ ε t s : ℝ} {p q : M} {U V : Set M}

/-- Joining estimate.
Allow a small change in total duration with exponentially small endpoint errors. -/
def Joins (A : Flow M) (δ K c ρ : ℝ) : Prop :=
  ∀ x y : M, ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → dist (A.act r x) y < ρ →
    ∃ z : M, ∃ w : ℝ, |w-(r+t)| ≤ δ ∧
      dist z x ≤ K*exp (-c*r) ∧ dist (A.act w z) (A.act t y) ≤ K*exp (-c*t)

/-- Local product condition.
Obtain a uniform joining estimate at each positive tolerance. -/
def LocalProduct (A : Flow M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K c ρ : ℝ, 0 < K ∧ 0 < c ∧ 0 < ρ ∧ Joins A δ K c ρ

/-- Passage between two sets.
Require an orbit segment between the two sets at a specified time. -/
def Hit (A : Flow M) (U V : Set M) (t : ℝ) :=
  ∃ x ∈ U, A.act t x ∈ V

/-- Two returns.
Choose the gap bounds before prescribing the open set and minimum time. -/
def TwoReturns (A : Flow M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ U : Set M, IsOpen U → U.Nonempty → ∀ T : ℝ, ∃ r s : ℝ,
      T ≤ r ∧ δ ≤ s-r ∧ s-r ≤ ε ∧ Hit A U U r ∧ Hit A U U s

/-- Arbitrarily late passages.
Translate the target set back in time before applying transitivity. -/
theorem late (ht : A.Transitive) (hu : IsOpen U) (hp : U.Nonempty)
    (hv : IsOpen V) (hq : V.Nonempty) (T : ℝ) :
    ∃ t, T ≤ t ∧ Hit A U V t := by
  obtain ⟨q,hq⟩ := hq
  have ho : IsOpen (A.act T ⁻¹' V) := hv.preimage (A.spatial T).continuous
  have hm : (A.act T ⁻¹' V).Nonempty := ⟨A.act (-T) q,by
    rw [mem_preimage,A.add,add_neg_cancel,A.zero]; exact hq⟩
  obtain ⟨r,hr,x,hx,hy⟩ := ht U _ hu hp ho hm
  rw [mem_preimage,A.add] at hy
  exact ⟨T+r,by linarith,x,hx,hy⟩

/-- Decay of an endpoint error.
Use a positive contraction exponent. -/
theorem decay (K : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => K*exp (-c*t)) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hc))
  simpa [mul_comm] using h.const_mul K

/-- Passage with endpoint margin.
Reserve space at the terminal point for all subsequent joins. -/
def Buffered (A : Flow M) (p q : M) (ρ ε K c t : ℝ) : Prop :=
  ∃ y : M, dist y p < ρ/2 ∧ dist (A.act t y) q + 2*(K*exp (-c*t)) < ε

/-- Reduction of the remaining error.
An additional interval of length at least the inverse decay rate halves the error. -/
theorem doubling (hc : 0 < c) (hK : 0 < K) (hw : 1/c ≤ s-t) :
    2*(K*exp (-c*s)) ≤ K*exp (-c*t) := by
  have h : 1 ≤ (s-t)*c := (div_le_iff₀ hc).mp hw
  have h₀ : 2 ≤ exp ((s-t)*c) := by linarith [add_one_le_exp ((s-t)*c)]
  rw [← mul_assoc,mul_comm _ K,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₀
    (exp_pos _).le).trans ?_) hK.le
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- Prepending a return.
Use the joining estimate and the terminal margin to preserve the passage conditions. -/
theorem Joins.prepend (hj : Joins A δ K c ρ) (hc : 0 < c) (hK : 0 < K)
    (ht : 0 ≤ t) (hb : Buffered A p q ρ ε K c t)
    (hs : 0 ≤ s) (hm : 1/c + δ ≤ s) (hk : K*exp (-c*s) < ρ/4)
    (h : Hit A (ball p (ρ/4)) (ball p (ρ/4)) s) :
    ∃ w, Buffered A p q ρ ε K c w ∧ t+(s-δ) ≤ w ∧ w ≤ t+(s+δ) := by
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨y,hy,hy'⟩ := hb
  rw [mem_ball] at hx hx'
  have hd : dist (A.act s x) y < ρ := by
    linarith [dist_triangle_right (A.act s x) y p,show 0 ≤ dist y p from dist_nonneg]
  obtain ⟨z,w,hw,hz,hz'⟩ := hj x y s t hs ht hd
  rw [abs_le] at hw
  have h₀ := doubling hc hK (show 1/c ≤ w-t by linarith)
  refine ⟨w,⟨z,?_,?_⟩,by linarith,by linarith⟩
  · linarith [dist_triangle z x p]
  · linarith [dist_triangle (A.act w z) (A.act t y) q]

end Flows.Anosov.Flow.Plante
