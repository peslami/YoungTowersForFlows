module

public import Flows.Anosov.Equilibrium.AppendixUnitGerm

/-! # Extending intervals by a common positive length -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x y r : ℝ}

/-- Uniform local parametrizations.
Prescribe any unit unstable velocity at the middle of a fixed length interval. -/
def UnitIntervals (A : Flow M) (r : ℝ) :=
  ∀ (x : ℝ) (p : M) (v : TangentSpace I₃ p), v ∈ A.unstable p → A.len p v = 1 →
    ∃ σ : ℝ → M, σ x = p ∧ curveVelocity σ x = v ∧
      ∀ z ∈ Icc (x-r) (x+r), A.UnitAt σ z

/-- One extension.
Join at both endpoints, preserving the curve throughout the given interval. -/
theorem UnitIntervals.extend (h : A.UnitIntervals r) (hr : 0 < r) (hxy : x ≤ y)
    (hg : ∀ t ∈ Icc x y, A.UnitAt γ t) :
    ∃ σ : ℝ → M, EqOn σ γ (Icc x y) ∧ ∀ z ∈ Icc (x-r) (y+r), A.UnitAt σ z := by
  have hx := hg x (left_mem_Icc.mpr hxy)
  obtain ⟨α,ha,ha',hα⟩ := h x (γ x) _ hx.tangent hx.unit
  have hl : ∀ z ∈ Icc (x-r) y, A.UnitAt (splice x α γ) z :=
    join_intervals (sub_le_self x hr.le) hxy
      (fun _ hz => hα _ ⟨hz.1,hz.2.trans (le_add_of_nonneg_right hr.le)⟩) hg ha ha'
  have hp := (sub_le_self x hr.le).trans hxy
  have hy := hl y (right_mem_Icc.mpr hp)
  obtain ⟨β,hb,hb',hβ⟩ := h y _ _ hy.tangent hy.unit
  refine ⟨splice y (splice x α γ) β,?_,join_intervals hp (le_add_of_nonneg_right hr.le)
    hl (fun _ hz => hβ _ ⟨(sub_le_self y hr.le).trans hz.1,hz.2⟩) hb.symm hb'.symm⟩
  intro z hz
  simp only [splice,ite_eq_left hz.2]
  split
  · next he => exact (le_antisymm he hz.1).symm ▸ ha
  · rfl

/-- Compatible extensions.
At each step retain the values on all previous intervals. -/
theorem UnitIntervals.sequence (h : A.UnitIntervals r) (hr : 0 < r) (hxy : x ≤ y)
    (hg : ∀ t ∈ Icc x y, A.UnitAt γ t) :
    ∃ u : ℕ → ℝ → M, u 0 = γ ∧
      (∀ n : ℕ, ∀ t ∈ Icc (x-n*r) (y+n*r), A.UnitAt (u n) t) ∧
      ∀ m n : ℕ, m ≤ n → EqOn (u n) (u m) (Icc (x-m*r) (y+m*r)) := by
  let I := fun n : ℕ => Icc (x-n*r) (y+n*r)
  let X (n : ℕ) := {σ : ℝ → M // ∀ t ∈ I n, A.UnitAt σ t}
  have hi (n : ℕ) : x-n*r ≤ y+n*r := by
    have hn : 0 ≤ (n:ℝ)*r := by positivity
    linarith
  have hn (n : ℕ) (v : X n) : ∃ w : X (n+1), EqOn w.val v.val (I n) := by
    obtain ⟨w,he,hw⟩ := h.extend hr (hi n) v.property
    refine ⟨⟨w,?_⟩,he⟩
    simpa [I,Nat.cast_succ,add_mul,← sub_sub,add_assoc] using hw
  choose nextCurve he using hn
  let u : ∀ n, X n := Nat.rec (motive := X) ⟨γ,by simpa [I] using hg⟩ nextCurve
  refine ⟨fun n => (u n).val,rfl,fun n => (u n).property,?_⟩
  intro m n hmn z hz
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hr.le
    exact (he n (u n) (Icc_subset_Icc (sub_le_sub_left hk x) (by gcongr) hz)).trans ih

end Flows.Anosov.Flow
