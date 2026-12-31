import Flows.Billiards3D.ExchangeDensity.Realize
import Flows.Billiards3D.ExchangeDensity.CosineFloors
import Flows.Billiards3D.ExchangeDensity.FiniteCost

/-! # Comparison on the closed interval of a supplying word

The final endpoint of a half uses the incoming angle. No outgoing velocity
from the other reference enters the comparison of that angle. -/
open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {x : Positions} {i : ℤ} {n : ℕ} {α k : ℝ}

variable {p : States} {z : Word T} {l r : ℤ} {c D s : ℝ}

/-- Specular symmetry on each regular finite flight. -/
theorem incoming_angle (hp : Segment (some n) T z p) (hi : Leg (some n) i) :
    FiniteSource.cosine T p (i+1) = -⟪(p i).2,T.nrm (p (i+1)).1⟫ := by
  have hm := hp.step i hi
  rw [Table.F_eq (hp.hit i hi),← hp.position hi] at hm
  have hv := congrArg Prod.snd hm.symm
  simp only at hv
  rw [FiniteSource.cosine,hv,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,Table.norm_nrm (hp.sphere _ hi.2)]
  ring

/-- The final reflection occurs at the same position on the same sphere.
The factor three from the triangle inequality suffices. -/
theorem reflected_error (hp : Segment (some n) T z p) (hi : Leg (some n) i)
    (he : (p (i+1)).1 = w.q (i+1)) :
    ‖(p (i+1)).2 - w.v (i+1)‖ ≤ 3 * ‖(p i).2 - w.v i‖ := by
  have hm := hp.step i hi
  rw [Table.F_eq (hp.hit i hi),← hp.position hi] at hm
  have hv := congrArg Prod.snd hm.symm
  simp only [he,contact_normal] at hv
  let a := (p i).2 - w.v i
  let v := w.normal (i+1)
  have heq : (p (i+1)).2 - w.v (i+1) = a - (2*⟪a,v⟫) • v := by
    rw [hv,w.incoming]
    unfold a v
    rw [inner_sub_left,mul_sub,sub_smul]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have h := abs_real_inner_le_norm a v
  have h1 : ‖v‖ = 1 := w.normal_unit _
  rw [h1,mul_one] at h
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),h1,mul_one]
  change _ ≤ 3 * ‖a‖
  linarith only [h]

/-- The coefficient common to the two supplies, including a one-index change. -/
def FloorRule (d : Control T) (k α c : ℝ) : Prop :=
  ∀ (i j : ℤ) (r a b : ℝ), (j=i ∨ j=i+1) → 0<r → r ≤ d.R → 0<a → 0<b →
    k*scale α i ≤ r^2*a^2 → k*scale α i/(4*exp α) ≤ r^2*b^2 →
    c*scale (α/2) j ≤ min a b

theorem closed_data (d : Control T) (hf : FloorRule d k α c)
    (hp : Segment (some n) T z p) (hl : -(n:ℤ) ≤ l) (hr : r ≤ n) (hlt : l < r)
    (hlabel : EqOn w.ball z (Icc l r))
    (hq : ∀ j ∈ Icc l r, (p j).1 = x j)
    (hv : ∀ j ∈ Ico l r, (p j).2 = velocity x j)
    (hw : Weighted w x l r s D) (hg : Guarded w l r α k)
    (ha : ∀ j ∈ Ico l r, SafeLeg w x j (k*scale α j/(4*exp α)))
    (hs : 0 < s) (hD : 0 < D)
    (hend : ‖(p r).2 - w.v r‖ ≤ 3*exp s*D*scale s r) :
    ∀ j ∈ Icc l r, FiniteInput w z p c (3*exp s*D) s α j := by
  intro j hj
  obtain ⟨hjl,hjr⟩ := hj
  have hu : Inside (some n) j := inside_iff.mpr ⟨by omega,by omega⟩
  have hcos : 0 < FiniteSource.cosine T p j :=
    (Table.mem_MPos_iff.mp (hp.outgoing _ hu)).2
  have he : 1 ≤ exp s := one_le_exp_iff.mpr hs.le
  have hm : D * scale s j ≤ 3*exp s*D*scale s j :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD.le (by linarith only [he]))
      (scale_pos _ _).le
  refine ⟨hlabel ⟨hjl,hjr⟩,?_,?_,?_⟩
  · rcases hjr.eq_or_lt with hj|hj
    · subst j
      obtain ⟨i,hi⟩ : ∃ i : ℤ, r = i+1 := ⟨r-1,by omega⟩
      subst r
      have hi : i ∈ Ico l (i+1) := ⟨by omega,by omega⟩
      have hleg : Leg (some n) i := ⟨inside_iff.mpr ⟨by omega,by omega⟩,hu⟩
      apply hf i (i+1) (w.radius (i+1)) _ _ (.inr rfl) (w.radius_pos _)
        (d.radius _) (w.cosine_pos _) hcos (hg i hi).finish
      rw [incoming_angle hp hleg,hv _ hi,hq _ ⟨hjl,le_rfl⟩,neg_sq]
      exact (ha _ hi).finish
    have hi : j ∈ Ico l r := ⟨hjl,hj⟩
    apply hf j j (w.radius j) _ _ (.inl rfl) (w.radius_pos _)
      (d.radius _) (w.cosine_pos _) hcos (hg j hi).start
    rw [FiniteSource.cosine,hv _ hi,hq _ ⟨hjl,hjr⟩]
    exact (ha _ hi).start
  · rw [hq _ ⟨hjl,hjr⟩]
    exact (hw.pos _ ⟨hjl,hjr⟩).trans (pow_le_pow_left₀
      (mul_nonneg hD.le (scale_pos _ _).le) hm 2)
  rcases hjr.eq_or_lt with hj|hj
  · subst j; exact hend
  rw [hv _ ⟨hjl,hj⟩]
  exact (hw.vel _ ⟨hjl,hj⟩).trans hm

end Flows.Billiards3D.Section.Polygon
end
