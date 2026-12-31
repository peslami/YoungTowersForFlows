module

public import Flows.Framework.Decay.WindowRate

/-! # The local supremum for one step of the iteration -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
open WindowIteration

namespace Profile

/-- Local supremum.
Keep the test fixed and vary the unit amplitude, plaque and time.
Include zero to specify the value for an empty family. -/
def localWindow (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℝ) (i : ℕ) (t r : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {x | ∃ (u : Profile X Y) (s : ℝ), u.Amplitude γ 1 ∧
    |s-t| ≤ r ∧ x = |u.centered w ψ o ν Q i s g|})

/-- One-step estimate at a fixed scale.
The two indices of the sum are the delay level and the new window
index. The value of the delay at index zero is fixed in advance. -/
def WindowStep (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q C a b D : ℝ) : Prop :=
  ∀ (j : ℕ) (u : Profile X Y), u.Amplitude γ 1 → ∀ g, UnitLip g →
    let q := Q + j*Real.log 2
    let d := if j = 0 then D else 0
    ∀ t : ℝ, d ≤ t →
      |u.centered w ψ o ν Q j t g| ≤ C * (∑' p : ℕ × ℕ,
        Real.exp (-a*(q+p.1+p.2)) * w.localWindow ψ o ν γ Q g p.2 (t-d) (C*(q+p.1))) +
        C * Real.exp (C*q-b*(t-d))

/-- Admissible data.
Both the profile and the test are included in the uniform estimate. -/
def WindowData (X Y M : Type*) [MeasurableSpace X] [MetricSpace X] [MetricSpace M]
    (γ : ℝ) := {p : Profile X Y × (M → ℝ) // p.1.Amplitude γ 1 ∧ UnitLip p.2}

/-- Observation family.
Keep the time and the index free in the iteration. -/
def windows (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (j : ℕ) (t : ℝ) (z : WindowData X Y M γ) : ℝ :=
  z.val.1.centered w ψ o ν Q j t z.val.2

omit [MeasurableSpace Y] in
/-- Comparison with the local supremum.
A summable upper bound for all weighted terms also controls
the series of suprema with the original test fixed. -/
theorem WindowStep.recurrence {a b D : ℝ} (h : w.WindowStep ψ o ν γ Q C a b D)
    (hp : 0 < C) (hd : 0 ≤ D) :
    Recurrence (w.windows ψ o ν γ Q) C a b Q Q D := by
  intro j
  let q := Q + j*Real.log 2
  let d := if j = 0 then D else 0
  refine ⟨q,d,le_add_of_nonneg_right (by positivity),le_rfl,by unfold d; split <;> simp [hd],
    by unfold d; split <;> simp [hd],?_⟩
  intro t ht z U hu hn he
  let g := z.val.2
  let F (p : ℕ × ℕ) := Real.exp (-a*(q+p.1+p.2)) *
    w.localWindow ψ o ν γ Q g p.2 (t-d) (C*(q+p.1))
  have hl (p : ℕ × ℕ) : F p ≤ U p := by
    unfold F localWindow
    rw [mul_comm,← le_div_iff₀ (Real.exp_pos _)]
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro x (rfl|⟨u,s,ha,hs,rfl⟩)
    · exact div_nonneg (hn _) (Real.exp_pos _).le
    rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact he p s hs ⟨(u,g),ha,z.property.2⟩
  have hf (p) : 0 ≤ F p := by
    apply mul_nonneg (Real.exp_pos _).le
    exact Real.sSup_nonneg (by rintro x (rfl|⟨u,s,_,_,rfl⟩); exact le_rfl; exact abs_nonneg _)
  have hs := Summable.of_nonneg_of_le hf hl hu
  exact (h j _ z.property.1 _ z.property.2 t ht).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hl hu) hp.le) _)

end Profile
end
end Flows.Framework
