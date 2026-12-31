module

public import Flows.Framework.Profiles.AmplitudeBounds

/-! # Differences at positive indices of the height decomposition -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

/-- Quarter of a difference.
Two functions with the same height bound give a quarter difference
with that bound. -/
theorem HeightBound.pair_quarter {v w : ℝ → ℝ} (hv : HeightBound v K)
    (hw : HeightBound w K) (hm : Measurable v) (hn : Measurable w) :
    HeightBound (fun s => (1/4)*(v s - w s)) K := by
  have h := hw.scale (a := -1) (L := K) (by simp)
  have ht := hv.add_bound h hm (measurable_const.mul hn) le_rfl
  have he := ht.scale (a := 1/4) (L := K) (by rw [abs_of_pos (by norm_num)]; linarith)
  simpa only [neg_one_mul,sub_eq_add_neg] using he

/-- Difference bound. Translation preserves the
height norm. The quarter factor absorbs the two terms. -/
theorem HeightBound.quarter {v : ℝ → ℝ} (h : HeightBound v K)
    (hm : Measurable v) (r : ℝ) :
    HeightBound (fun s => (1/4)*(v s - v (s+r))) K := by
  have ht : HeightBound (fun s => v (s+r)) K :=
    h.translated (a := -r) (Eventually.of_forall fun s => by simp)
  exact h.pair_quarter ht hm (hm.comp (measurable_id.add measurable_const))

/-- Support of the difference.
Use the same enlarged interval for both terms. -/
theorem Profile.quarter_support (h : ∀ x s, R ≤ |s| → u.value x s = 0)
    (r : ℝ) (x : X) (s : ℝ) (hs : R+|r| ≤ |s|) :
    (1/4)*(u.value x s - u.value x (s+r)) = 0 := by
  have he := Profile.shift_support h (-r) x s (by simpa using hs)
  rw [sub_neg_eq_add] at he
  rw [he,h x s (by linarith [abs_nonneg r]),sub_zero,mul_zero]

/-- Quarter difference.
The translated term uses the negative shift, hence the argument s+r. -/
def Profile.quarter (u : Profile X Y) (r : ℝ) : Profile X Y where
  past := u.past
  value x s := (1/4)*(u.value x s - u.value x (s+r))
  measurable := by
    have hm : Measurable (fun p : X × ℝ => (p.1,p.2+r)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (measurable_const (a := (1:ℝ)/4)).mul (u.measurable.sub (u.measurable.comp hm))
  bounded := by
    obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
    exact ⟨R+|r|,K,hr.trans (le_add_of_nonneg_right (abs_nonneg _)),hk,
      Profile.quarter_support hs r,fun x => (hu x).quarter (u.slice x) r⟩

/-- For Lemma 5.2. Dyadic width.
The initial smoothing width is multiplied by a dyadic factor. -/
def dyadicWidth (Q : ℝ) (i : ℕ) := (2:ℝ)⁻¹ ^ i * Real.exp (-Q)

/-- Input at one scale.
The zeroth input retains the original profile. -/
def Profile.scaleInput (u : Profile X Y) (Q : ℝ) (i : ℕ) :=
  if i = 0 then u else u.quarter (dyadicWidth Q i)

end
end Flows.Framework
