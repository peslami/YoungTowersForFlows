module

public import Flows.Anosov.RelativeMotion.RelativeDirectionUniform

/-! # Hölder control of both signed coefficients -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {e : ℝ × ℝ} {B η α : ℝ}

/-- Uniform modulus in one direction.
Iterate the comparison using the common bound on the atlas. -/
theorem direction_holder (hn : s.Nonempty) (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hd : ∀ V ∈ s, ∀ p ∈ V.outerBox, DiskAt A η V.b p)
    (hη : 0 < η) (hη' : η ≤ 1) (he : Direction e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ U ∈ s, ∀ x ∈ full U, ∀ y ∈ full U,
      |A.pull U.b x e - A.pull U.b y e| ≤ C * ‖x-y‖^α := by
  obtain ⟨B,hB,hb⟩ := direction_bound hn he
  choose C hC h using fun U : s => direction_disk hc hd hη hη' U.property he hB hb
  let := Fintype.ofFinite s
  have hne : (Finset.univ : Finset s).Nonempty := by
    obtain ⟨V,hV⟩ := hn
    exact ⟨⟨V,hV⟩,Finset.mem_univ _⟩
  obtain ⟨V,_,hv⟩ := Finset.exists_max_image Finset.univ C hne
  have hv' := zero_lt_one.trans_le (hC V)
  refine ⟨2*C V,by positivity,?_⟩
  filter_upwards [eventually_all.mpr h] with α h
  apply direction_halve hv'.le hB hb
  intro U hU x hx y hy
  exact (h ⟨U,hU⟩ x hx y hy).mono (hv _ (Finset.mem_univ _))

/-- Coefficient bounds.
Use one constant for the two signs and every disk. -/
def Coefficients (s : Finset (Box A)) (α C : ℝ) :=
  ∀ U ∈ s, ∀ x ∈ full U, ∀ y ∈ full U,
    |horizontal U x.1 x.2 - horizontal U y.1 y.2| ≤ C * dist x y ^ α ∧
    |vertical U x.1 x.2 - vertical U y.1 y.2| ≤ C * dist x y ^ α

/-- Joint modulus.
Allow every sufficiently small positive exponent. -/
theorem coefficients (hn : s.Nonempty) (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hd : ∀ V ∈ s, ∀ p ∈ V.outerBox, DiskAt A η V.b p) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ α in 𝓝[>] (0:ℝ), Coefficients s α C := by
  obtain ⟨K,hK,h⟩ := direction_holder hn hc hd hη hη' (Or.inl rfl : Direction (1,0))
  obtain ⟨L,hL,g⟩ := direction_holder hn hc hd hη hη' (Or.inr rfl : Direction (0,1))
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,g] with α hh hg U hU x hx y hy
  unfold horizontal vertical
  rw [neg_sub_neg,neg_sub_neg,dist_comm,dist_eq_norm]
  exact ⟨(hh U hU y hy x hx).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)),
    (hg U hU y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Flows.Anosov.Relative
