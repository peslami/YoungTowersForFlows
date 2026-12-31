module

public import Flows.Framework.Profiles.OutputBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The common reference for centering -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile

/-- Smooth reference. The same normalized
height function is used at every future of the chosen plaque. -/
def Reference (w : Profile X Y) : Prop :=
  ∃ f : ℝ → ℝ, (∀ x, w.value x = f) ∧ (∀ n : ℕ, ContDiff ℝ n f) ∧
    (∀ s, 0 ≤ f s) ∧ (∫ s, f s) = 1 ∧ ∀ s, 1/4 < |s| → f s = 0

/-- For Lemma 5.3. Choice at any past. Normalize a smooth bump
of outer radius one quarter by its height integral. -/
theorem exists_reference (y : Y) : ∃ w : Profile X Y, w.past = y ∧ w.Reference := by
  let d : ContDiffBump (0 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let f := d.normed volume
  have hc : Continuous f := d.continuous_normed
  have hs (s : ℝ) (h : 1/4 < |s|) : f s = 0 := by
    by_contra he
    have hm : s ∈ Function.support (d.normed volume) := he
    rw [d.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hm
    exact h.not_ge hm.le
  let a := ∫ s, f s ^ 2
  have hi : Integrable (fun s => f s ^ 2) := by
    simp only [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport
        ((show HasCompactSupport f from d.hasCompactSupport_normed).mul_right)
  have hb : HeightBound f (Real.sqrt a + 1) := by
    refine ⟨by positivity,hi,?_⟩
    change a ≤ _
    nlinarith [Real.sq_sqrt (show 0 ≤ a from integral_nonneg fun _ => sq_nonneg _), Real.sqrt_nonneg a]
  let w : Profile X Y := ⟨y,fun _ => f,hc.measurable.comp measurable_snd,
    1,Real.sqrt a + 1,le_rfl,by positivity,fun _ s h => hs s (by linarith),fun _ => hb⟩
  exact ⟨w,rfl,f,fun _ => rfl,fun _ => d.contDiff_normed,d.nonneg_normed,
    d.integral_normed,hs⟩

/-- Reference mass. Integrate the unit height
integral against the normalized measure on futures. -/
theorem Reference.mass (h : u.Reference) {ν : Measure X} (hn : ν univ = 1) :
    u.mass ν = 1 := by
  obtain ⟨f,e,_,_,hi,_⟩ := h
  simp [Profile.mass,e,hi,Measure.real,hn]

/-- Short reference translations. One positive
normalization works for every translation of size at most one half
and every exponent since the future difference vanishes. -/
theorem Reference.units [MetricSpace X] (h : u.Reference) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, |v| ≤ 1/2 → ∀ γ : ℝ,
      ((u.shift v).scale K⁻¹).Amplitude γ 1 := by
  obtain ⟨_,K,_,hk,_,hb⟩ := u.bounded
  obtain ⟨f,e,_,_,_,hs⟩ := h
  refine ⟨K,hk,fun v hv γ => ⟨?_,1,0,zero_le_one,le_rfl,by simp,?_,?_⟩⟩
  · intro x s hs'
    have ht := abs_add_le (s-v) v
    rw [sub_add_cancel] at ht
    simp [scale,shift,e,hs (s-v) (by linarith)]
  · intro x
    have ht : HeightBound ((u.shift v).value x) K :=
      (hb x).translated (a := v) (Eventually.of_forall fun _ => rfl)
    exact ht.scale (by rw [abs_of_pos (inv_pos.mpr hk),inv_mul_cancel₀ hk.ne'])
  · intro x z
    simp [HeightBound,scale,shift,e]

end Profile
end
end Flows.Framework
