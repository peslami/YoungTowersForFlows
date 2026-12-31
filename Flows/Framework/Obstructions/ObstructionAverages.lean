module

public import Flows.Framework.Mixing.Main
public import Flows.Framework.Criteria.WordComparison

/-! # A common part of two transfer sums -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower

variable {ι : Type*} {p q : ι → ℝ} {f g : ι → ℂ} {D L a : ℝ}

/-- Bounded weighted sum.
Only the sum of the nonnegative weights enters the bound. -/
theorem average (hp : ∀ i, 0 ≤ p i) (ht : HasSum p a)
    (hf : ∀ i, ‖f i‖ ≤ L) :
    Summable (fun i => (p i : ℂ)*f i) ∧ ‖∑' i, (p i : ℂ)*f i‖ ≤ a*L := by
  have he (i : ι) : ‖(p i : ℂ)*f i‖ ≤ p i*L := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hf i) (hp i)
  have hs := Summable.of_norm_bounded (ht.mul_right L).summable he
  exact ⟨hs,(norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum he (ht.mul_right L).summable).trans_eq (ht.mul_right L).tsum_eq)⟩

/-- Distance from a fixed value.
Pull the constant through the sum before taking norms. -/
theorem from_constant (hp : ∀ i, 0 ≤ p i) (ht : HasSum p a)
    (hf : Summable fun i => (p i : ℂ)*f i) (z : ℂ) (hd : ∀ i, ‖f i - z‖ ≤ D) :
    ‖(∑' i, (p i : ℂ)*f i) - a*z‖ ≤ a*D := by
  have hh := (average hp ht hd).2
  simp_rw [mul_sub] at hh
  rwa [hf.tsum_sub ((Complex.hasSum_ofReal.mpr ht).mul_right z).summable,
    ((Complex.hasSum_ofReal.mpr ht).mul_right z).tsum_eq] at hh

/-- Diameter of two averages.
The two coefficient families have the same total mass.
No order on the target space is required. -/
theorem diameter (hp : ∀ i, 0 ≤ p i) (ht : HasSum p a)
    (hq : ∀ i, 0 ≤ q i) (hu : HasSum q a)
    (hf : Summable fun i => (p i : ℂ)*f i)
    (hg : Summable fun i => (q i : ℂ)*g i) (hd : ∀ i j, ‖f i - g j‖ ≤ D) :
    ‖(∑' i, (p i : ℂ)*f i) - ∑' i, (q i : ℂ)*g i‖ ≤ a*D := by
  have ha : 0 ≤ a := ht.nonneg hp
  rcases ha.eq_or_lt with he|he
  · subst a
    have hz (i : ι) := (hp i).antisymm ((ht.summable.le_tsum i (fun j _ => hp j)).trans_eq ht.tsum_eq)
    have hw (i : ι) : q i ≤ 0 := (hu.summable.le_tsum i (fun j _ => hq j)).trans_eq hu.tsum_eq
    simp [fun i => (hz i).symm,fun i => (hw i).antisymm (hq i)]
  have hh := from_constant hq hu (f := fun i => (a : ℂ)*g i)
    (by simpa only [mul_left_comm (q _ : ℂ) (a : ℂ)] using hg.mul_left (a : ℂ))
    (∑' i, (p i : ℂ)*f i) (fun j => by rw [norm_sub_rev]; exact from_constant hp ht hf _ (fun i => hd i j))
  simp_rw [mul_left_comm (q _ : ℂ) (a : ℂ),tsum_mul_left,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hh
  rw [norm_sub_rev]
  exact (mul_le_mul_iff_right₀ he).mp hh

/-- Common weight.
Retain a fixed fraction of the second family in the first.
The matched terms only pay for the change of the argument. -/
theorem overlap {δ E : ℝ} (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (hq : ∀ i, 0 ≤ q i) (hu : HasSum q 1) (hδ : 0 ≤ δ)
    (he : ∀ i, δ*q i ≤ p i) (hf : ∀ i, ‖f i‖ ≤ L) (hg : ∀ i, ‖g i‖ ≤ L)
    (hd : ∀ i j, ‖f i - g j‖ ≤ D) (hs : ∀ i, ‖f i - g i‖ ≤ E) :
    ‖(∑' i, (p i : ℂ)*f i) - ∑' i, (q i : ℂ)*g i‖ ≤ (1-δ)*D + δ*E := by
  let r := fun i => δ*q i
  have hr : HasSum r δ := by simpa only [mul_one] using hu.mul_left δ
  have hr' : ∀ i, 0 ≤ r i := fun i => mul_nonneg hδ (hq i)
  have hi : δ ≤ 1 := hasSum_le he hr ht
  have ap : ∀ i, 0 ≤ p i - r i := fun i => sub_nonneg.mpr (he i)
  have aq : ∀ i, 0 ≤ q i - r i := fun i =>
    sub_nonneg.mpr (mul_le_of_le_one_left (hq i) hi)
  have hx := (average ap (ht.sub hr) hf).1
  have hy := (average aq (hu.sub hr) hg).1
  have hm := diameter ap (ht.sub hr) aq (hu.sub hr) hx hy hd
  have hn := (average hr' hr hs).2
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add hm hn))
  congr 1
  rw [← (average hp ht hf).1.tsum_sub (average hq hu hg).1,← hx.tsum_sub hy,
    ← (hx.sub hy).tsum_add (average hr' hr hs).1]
  apply tsum_congr
  intro i
  simp only [Complex.ofReal_sub]
  ring

end
end Flows.Framework.YoungStructure.Obstruction
