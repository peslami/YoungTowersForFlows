module

public import Flows.Framework.Cancellation.SmallPairGap

/-! # Dyadic witnesses and covariance on shared boxes -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

/-- Dyadic approximation from below.
The first power below the prescribed positive scale is
at least half that scale. -/
theorem dyadic_below (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ n : ℕ, (1/2 : ℝ)^n ∈ Icc (t/2) t := by
  classical
  have h := exists_pow_lt_of_lt_one ht (show (1/2 : ℝ) < 1 by norm_num)
  refine ⟨Nat.find h,?_,(Nat.find_spec h).le⟩
  have hp : Nat.find h ≠ 0 := by
    intro he
    have hu := Nat.find_spec h
    rw [he,pow_zero] at hu
    exact not_lt_of_ge ht' hu
  have hl := le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  calc
    _ ≤ (1/2:ℝ)^(Nat.find h-1)/2 := by gcongr
    _ = _ := by rw [div_eq_mul_one_div,← pow_succ,Nat.sub_add_cancel (by omega)]

/-- Choice of a witness scale.
The positive gap between the lower exponents permits a
fixed reduction of every relevant increment. -/
theorem witness_scale (hβ : 0 < β) (hβ' : β < 1/4) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (r^(1+β/2)) (r^(1-β/2)),
      ∃ ρ : ℝ, (∃ n : ℕ, ρ = (1/2:ℝ)^n) ∧ ρ ∈ Icc (r^(1+β)) (r^(1-β)) ∧
        ρ ∈ Icc (a*t/2) (a*t) ∧ ρ ≤ t := by
  filter_upwards [power_gap (1/a) (by linarith : 1+β/2 < 1+β),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr₀ hr₁
  have h₀ : 0 < r := hr₀
  have h₁ := (show r < 1 from hr₁).le
  intro t ht
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hu := mul_le_of_le_one_left hp.le ha'
  obtain ⟨n,hl,hh⟩ := dyadic_below (mul_pos ha hp)
    (hu.trans (ht.2.trans (Real.rpow_le_one h₀.le h₁ (by linarith))))
  refine ⟨_,⟨n,rfl⟩,⟨?_,(hh.trans hu).trans (ht.2.trans
    (Real.rpow_le_rpow_of_exponent_ge h₀ h₁ (by linarith)))⟩,⟨hl,hh⟩,hh.trans hu⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ ha] at hr
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right ht.1 ha.le]) hl

variable {P : Set X × Set (ℕ → ι)} {x z : X} {y y' : ℕ → ι}

/-- Covariance of the partial average.
For fixed future, both pasts use the same section mean
at the same stable height. -/
theorem partial_covariance (h : Geometry ν μ Z weights D α r B)
    (hp : P ∈ B.boxes) (hx : x ∈ P.1) (hy : y ∈ P.2) (hy' : y' ∈ P.2)
    (U : X × (ℕ → ι) → ℝ → ℝ) (s : ℝ) :
    V.partialAverage B U (x,y) s = V.partialAverage B U (x,y')
      (s + (T.B.shift x (V.π y') - T.B.shift x (V.π y))) := by
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  let f := fun u => V.stableCoordinates U (x,u) (s-T.B.shift x (V.π y))
  have he := (h.sectionMean (V.E.K x) x f).inside ⟨P,hp⟩
  simp only [partialAverage,stableBox]
  rw [show s + (T.B.shift x (V.π y') - T.B.shift x (V.π y)) - T.B.shift x (V.π y') =
    s-T.B.shift x (V.π y) by ring]
  exact (he (show y ∈ B.slice x ⟨P,hp⟩ from ⟨hx,hy⟩)).trans
    (he (show y' ∈ B.slice x ⟨P,hp⟩ from ⟨hx,hy'⟩)).symm

/-- Covariance of a normalized difference.
A positive index supplies the last partial average.
The fixed increment commutes with the height translation. -/
theorem entry_covariance (h : Geometry ν μ Z weights D α r B)
    (hp : P ∈ B.boxes) (hx : x ∈ P.1) (hy : y ∈ P.2) (hy' : y' ∈ P.2)
    (v : X → ℝ → ℝ) (n : ℕ) {i : ℕ} (hi : 0 < i) (η t s : ℝ) :
    let W := V.entryDifference B v n i η t
    W (x,y) s = W (x,y') (s + (T.B.shift x (V.π y') - T.B.shift x (V.π y))) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [entryDifference,entryIterate,iterate_succ_apply']
  rw [V.partial_covariance h hp hx hy hy',V.partial_covariance h hp hx hy hy' _ (s+t),
    add_right_comm s t]

/-- Rectangle identity.
Use the second future to translate the second gap. The
remaining increment at the first future is the displacement. -/
theorem rectangle_gap (h : Geometry ν μ Z weights D α r B)
    (hp : P ∈ B.boxes) (hx : x ∈ P.1) (hz : z ∈ P.1) (hy : y ∈ P.2) (hy' : y' ∈ P.2)
    (v : X → ℝ → ℝ) (n : ℕ) {i : ℕ} (hi : 0 < i) (η t s : ℝ) :
    let W := V.entryDifference B v n i η t
    W (x,y) s - W (x,y) (s + displacement T.B.shift x z (V.π y) (V.π y')) =
      pairGap W ((x,z),y) s - pairGap W ((x,z),y')
        (s + (T.B.shift z (V.π y') - T.B.shift z (V.π y))) := by
  intro W
  let d := displacement T.B.shift x z (V.π y) (V.π y')
  let a := T.B.shift x (V.π y') - T.B.shift x (V.π y)
  let b := T.B.shift z (V.π y') - T.B.shift z (V.π y)
  have he : W (x,y) (s+d) = W (x,y') (s+b) := by
    have hu : s+d+a = s+b := by unfold d a b displacement; ring
    rw [← hu]
    exact V.entry_covariance h hp hx hy hy' v n hi η t (s+d)
  have hf : W (z,y) s = W (z,y') (s+b) :=
    V.entry_covariance h hp hz hy hy' v n hi η t s
  change W (x,y) s - W (x,y) (s+d) =
    W (x,y) s - W (z,y) s - (W (x,y') (s+b) - W (z,y') (s+b))
  rw [he,hf]
  ring

/-- Constant shift energy in a past section.
For a fixed increment the height integral is unchanged by
the translation between the two stable origins. -/
theorem section_shiftEnergy (h : Geometry ν μ Z weights D α r B)
    (hp : P ∈ B.boxes) (hx : x ∈ P.1) (hy : y ∈ P.2) (hy' : y' ∈ P.2)
    (v : X → ℝ → ℝ) (n : ℕ) {i : ℕ} (hi : 0 < i) (η t u : ℝ) :
    let W := V.entryDifference B v n i η t
    shiftEnergy (W (x,y)) u = shiftEnergy (W (x,y')) u := by
  intro W
  let a := T.B.shift x (V.π y') - T.B.shift x (V.π y)
  unfold shiftEnergy
  rw [← integral_add_right_eq_self (fun s => (W (x,y') s - W (x,y') (s+u))^2) a]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he (z) : W (x,y) z = W (x,y') (z+a) := V.entry_covariance h hp hx hy hy' v n hi η t z
  simp only [he,add_right_comm s u a]

end
end Flows.Framework.YoungStructure.Realization
