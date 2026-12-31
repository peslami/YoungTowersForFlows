module

public import Flows.Framework.Profiles.OutputIdentities

/-! # Centering with a common reference profile -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}

/-- Centered observation.
Use the same reference profile at every plaque. Only the zeroth
output needs a correction for its mass. -/
def centered (u w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (Q : ℝ) (i : ℕ) (t : ℝ) (g : M → ℝ) :=
  (u.output Q i).observe ψ o ν t g -
    if i = 0 then u.mass ν * (w.output Q 0).observe ψ o ν t g else 0

omit [MeasurableSpace Y] in
/-- Constant test. A reference profile of mass one
makes every centered observation vanish on the constant one. -/
theorem centered_one (u w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (hw : w.mass ν = 1) (Q : ℝ) (i : ℕ) (t : ℝ) :
    u.centered w ψ o ν Q i t (fun _ => 1) = 0 := by
  have he (v : Profile X Y) : v.observe ψ o ν t (fun _ => 1) = v.mass ν := by
    simp [observe,mass]
  simp only [centered,he,output_mass,ite_true,hw,mul_one,sub_self]

omit [MeasurableSpace Y] in
/-- Linearity under scaling.
The reference correction scales through the input mass. -/
theorem centered_scale (u w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (Q : ℝ) (i : ℕ) (t a : ℝ) (g : M → ℝ) :
    (u.scale a).centered w ψ o ν Q i t g = a * u.centered w ψ o ν Q i t g := by
  simp only [centered,observe,output_scale,output_past]
  simp only [mass,scale,mul_assoc,integral_const_mul]
  split <;> ring

/-- Centered series.
The limit is the difference between the original observation and
the mass times the common reference observation. -/
theorem centered_series (u w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hq : 0 ≤ Q) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1),
      (u.scaleInput Q i).centered w ψ o ν Q i t g)
      atTop (𝓝 (u.observe ψ o ν t g - u.mass ν * (w.output Q 0).observe ψ o ν t g)) := by
  have he := (tendsto_add_atTop_iff_nat 1).mpr (u.observation_series ψ ho hn t hg hb hq)
  refine (he.sub_const (u.mass ν * (w.output Q 0).observe ψ o ν t g)).congr'
    (Eventually.of_forall fun n => ?_)
  simp [centered,Finset.sum_sub_distrib,scaleInput]

end Profile
end
end Flows.Framework
