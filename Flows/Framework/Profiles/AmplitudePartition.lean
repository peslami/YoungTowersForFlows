module

public import Flows.Framework.Profiles.HeightCut

/-! # Unit pieces of a large amplitude -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile

variable [MetricSpace X]

/-- Reconstruction by consecutive cuts.
A telescoping sum of half-line restrictions counts every interior
endpoint once. The omitted right endpoint carries value zero. -/
theorem Amplitude.recover (h : u.Amplitude γ R) (n : ℕ) (a : ℕ → ℝ)
    (hl : a 0 = -R) (hr : a n = R) (hm : Monotone a) (x : X) (s : ℝ) :
    ∑ k ∈ Finset.range n, (u.cut (a k) (a (k+1))).value x s = u.value x s := by
  let F (k : ℕ) := if s < a k then u.value x s else 0
  have e (k : ℕ) : (u.cut (a k) (a (k+1))).value x s = F (k+1) - F k := by
    have hk := hm (Nat.le_succ k)
    by_cases hs : s < a k
    · simp [cut,indicator,F,hs,hs.trans_le hk,hs.not_ge]
    simp [cut,indicator,F,hs,le_of_not_gt hs]
  simp only [e]
  rw [Finset.sum_range_sub]
  simp only [F,hr,hl]
  by_cases hs : s < -R
  · simp [h.1 x s (by linarith [neg_le_abs s])]
  by_cases ht : s < R
  · simp [hs,ht]
  simp [h.1 x s (by linarith [le_abs_self s])]

/-- Partition into unit pieces.
Divide the support interval into equally long half-open intervals.
The original pieces sum pointwise and each becomes a unit amplitude
after translation by the negative of its midpoint. -/
theorem Amplitude.partition (h : u.Amplitude γ R) (hr : 1 ≤ R) :
    ∃ (n : ℕ) (p : ℕ → Profile X Y) (v : ℕ → ℝ), (n : ℝ) ≤ 3*R ∧
      (∀ k < n, (p k).past = u.past ∧ |v k| ≤ R ∧ ((p k).shift (-v k)).Amplitude γ 1) ∧
      ∀ x s, ∑ k ∈ Finset.range n, (p k).value x s = u.value x s := by
  let n := ⌈2*R⌉₊
  have hn : 2*R ≤ (n : ℝ) := Nat.le_ceil _
  have hp : 0 < (n : ℝ) := by linarith
  let d := 2*R / n
  have hd : 0 ≤ d := div_nonneg (by linarith) hp.le
  have hu : d ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  let a (k : ℕ) := -R + k*d
  have h₀ : a 0 = -R := by simp [a]
  have h₁ : a n = R := by
    simp only [a,d,mul_div_cancel₀ _ hp.ne']
    ring
  have hm : Monotone a := by
    intro i j hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd) _
  refine ⟨n,fun k => u.cut (a k) (a (k+1)),fun k => (a k+a (k+1))/2,?_,?_,
    h.recover n a h₀ h₁ hm⟩
  · have he : (n : ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  intro k hk
  refine ⟨rfl,?_,h.piece ?_⟩
  · have hl := hm (Nat.zero_le k)
    have he := hm (Nat.le_succ k)
    have ht := hm (show k+1 ≤ n from hk)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [a,Nat.cast_add,Nat.cast_one]
    linarith

end Profile
end
end Flows.Framework
