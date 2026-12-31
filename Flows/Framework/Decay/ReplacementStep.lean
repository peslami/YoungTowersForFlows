module

public import Flows.Framework.Decay.RecoveryIdentity
public import Flows.Framework.Decay.WindowDecay

/-! # The one-step inequality from replacement and recovery -/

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
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {a b q d : ℝ}
namespace Recovery
variable {Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop}

/-- Replacement input.
Allow every zero-index scale above the initial scale.
The predicate on observations can retain the full stable
profile as an existential witness. -/
def Replacement (Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop)
    (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X) (γ : ℝ) : Prop :=
  ∃ E b Q₀ : ℝ, 0 < E ∧ 0 < b ∧ ∀ Q ≥ Q₀, AdmissibleScale Q → ∀ S ≥ Q,
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : ℕ) (u : Profile X Y), u.Amplitude γ 1 →
      let q := if j = 0 then S else Q + j*Real.log 2
      let d := if j = 0 then D else 0
      ∃ I, Ready q I ∧ (∀ t, I t (fun _ => 1) = 0) ∧
        ∀ g, UnitLip g → ∀ t : ℝ, d ≤ t →
          |u.centered w ψ o ν Q j t g - I (t-d) g| ≤ E*Real.exp (E*q-b*(t-d))

/-- Recovery input.
The constants for the density, the height estimates and the
tail are common to all ready observations and scales. -/
def Expansion (Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop) (μ : Measure Z)
    (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X) (γ : ℝ) : Prop :=
  ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧
    ∀ q : ℝ, 1 ≤ q → ∀ I, Ready q I →
      ∃ P v, Family μ P v γ K C c q ∧ Identity μ P ψ o ν I

/-- For Lemma 9.2. One step from replacement and recovery.
Increase the common coefficient to cover the recovered sum,
the time radius and the replacement error simultaneously.
This choice precedes the initial scale and the delay. -/
theorem two_scales (hw : w.Reference) (ho : Measurable o)
    (hn : ν univ = 1) (hμ : μ univ = 1)
    (hr : Replacement Ready w ψ o ν γ) (hs : Expansion Ready μ ψ o ν γ) :
    ∃ L a b Q₀ : ℝ, 0 < L ∧ 0 < a ∧ 0 < b ∧
      ∀ Q ≥ Q₀, AdmissibleScale Q → ∀ S ≥ Q,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : ℕ) (u : Profile X Y), u.Amplitude γ 1 →
        ∀ g, UnitLip g →
          let q := if j = 0 then S else Q + j*Real.log 2
          let d := if j = 0 then D else 0
          ∀ t : ℝ, d ≤ t → |u.centered w ψ o ν Q j t g| ≤
            L*w.windowSum ψ o ν γ Q g (t-d) q a L + L*Real.exp (L*q-b*(t-d)) := by
  obtain ⟨E,b,Q₀,hE,hb,hr⟩ := hr
  obtain ⟨K,C,c,hK,hC,hc,hs⟩ := hs
  obtain ⟨A,a,hA,ha,he⟩ := stable_bound hw ψ ho hn hμ γ hK hC hc
  let L := max A (max (C+2) E)
  have h₁ : A ≤ L := le_max_left _ _
  have h₂ : C+2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : E ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL := hA.trans_le h₁
  refine ⟨L,a,b,Q₀,hL,ha,hb,fun Q hQ had S hS => ?_⟩
  obtain ⟨D,hd,hu⟩ := hr Q hQ had S hS
  refine ⟨D,hd,fun j u ham g hg => ?_⟩
  let q := if j = 0 then S else Q+j*Real.log 2
  let d := if j = 0 then D else 0
  have hQ' : 0 ≤ Q := by linarith [had.1]
  have hq : 1 ≤ q := (show 1 ≤ Q by linarith [had.1]).trans
    (by unfold q; split; exact hS; exact le_add_of_nonneg_right (by positivity))
  have hp := zero_le_one.trans hq
  obtain ⟨I,hi,hz,herr⟩ := hu j u ham
  obtain ⟨P,v,hf,hr'⟩ := hs q hq I hi
  intro _ _ t ht
  have hI := he Q hQ' q hq P v I hf hr' g hg (t-d) (hz _)
  have hm := w.windowSum_mono ψ ho hn hQ' hg γ (t-d) hp ha h₂
  have hw' := w.windowSum_nonneg ψ o ν γ Q g (t-d) q a (C+2)
  have hsum := hI.trans (mul_le_mul h₁ hm hw' hL.le)
  have hrem : |u.centered w ψ o ν Q j t g - I (t-d) g| ≤ L*Real.exp (L*q-b*(t-d)) := by
    refine (herr g hg t ht).trans (mul_le_mul h₃ ?_ (Real.exp_pos _).le hL.le)
    exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right h₃ hp) le_rfl)
  have ht' := abs_sub_le (u.centered w ψ o ν Q j t g) (I (t-d) g) 0
  rw [sub_zero,sub_zero,add_comm] at ht'
  exact ht'.trans (add_le_add hsum hrem)

/-- Equal scales for iteration.
Specialize the zero-index scale to the initial scale. -/
theorem one_step (hw : w.Reference) (ho : Measurable o)
    (hn : ν univ = 1) (hμ : μ univ = 1)
    (hr : Replacement Ready w ψ o ν γ) (hs : Expansion Ready μ ψ o ν γ) :
    w.UniformStep ψ o ν γ := by
  obtain ⟨L,a,b,Q₀,hL,ha,hb,he⟩ := two_scales hw ho hn hμ hr hs
  refine ⟨L,a,b,Q₀,hL,ha,hb,fun Q hQ had => ?_⟩
  obtain ⟨D,hD,hd⟩ := he Q hQ had Q le_rfl
  refine ⟨D,hD,fun j u hu g hg => ?_⟩
  have h := hd j u hu g hg
  have eq : (if j = 0 then Q else Q+j*Real.log 2) = Q+j*Real.log 2 := by
    split
    · subst j; simp
    rfl
  simpa only [eq,Profile.windowSum] using h

end Recovery
end
end Flows.Framework
