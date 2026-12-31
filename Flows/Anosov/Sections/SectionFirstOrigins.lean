module

public import Flows.Anosov.Sections.SectionOriginClocks

/-! # Comparing shifted section origins -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {T t s L : ℝ} {X : Type} {P : Set X} {d : X → M} {f : X → ℝ} {p q : X}

/-- Bound the separation after shifting both section origins. -/
theorem Excludes.ordered (h : A.Excludes (d '' P) T)
    (hf : ∀ i ∈ P, ∀ j ∈ P, f i - f j ≤ L)
    (hp : p ∈ P) (hq : q ∈ P) {z : M}
    (hs : A.act s z = d p) (ht : A.act t z = d q) (hst : s < t) :
    T - L < t + f q - (s + f p) := by
  have h₁ : A.act s z ∈ d '' P := ⟨p,hp,hs.symm⟩
  have h₂ : A.act t z ∈ d '' P := ⟨q,hq,ht.symm⟩
  linarith only [h.gap h₁ h₂ hst,hf p hp q hq]

/-- A first return gives a first return at the new origins.
The lower bound is uniform in the starting label. -/
theorem FirstPositive.shift (h : A.Excludes (d '' P) T)
    (hi : InjOn d P) (hf : ∀ i ∈ P, ∀ j ∈ P, f i - f j ≤ L) (hL : L ≤ T)
    (hp : p ∈ P) (hq : q ∈ P) (ht : A.FirstPositive (d '' P) (d p) t)
    (he : A.act t (d p) = d q) :
    T - L < t + f q - f p ∧
    A.FirstPositive ((fun i => A.act (f i) (d i)) '' P)
      (A.act (f p) (d p)) (t + f q - f p) := by
  have hg := h.ordered hf hp hq (A.zero (d p)) he ht.1
  rw [zero_add] at hg
  refine ⟨hg,(sub_nonneg.mpr hL).trans_lt hg,⟨q,hq,?_⟩,?_⟩
  · rw [A.add,sub_add_cancel,add_comm t,← A.add,he]
  rintro s ⟨hs,hs'⟩ ⟨i,hi',hi''⟩
  let a := s + f p - f i
  have ha : A.act a (d p) = d i := by
    rw [show a = -f i + (s + f p) by unfold a; ring,← A.add,← A.add,← hi'',A.add,
      neg_add_cancel,A.zero]
  have ha₀ : 0 < a := by
    rcases lt_trichotomy a 0 with h₁|h₁|h₁
    · have hh := h.ordered hf hi' hp ha (A.zero (d p)) h₁
      unfold a at hh
      linarith
    · rw [h₁,A.zero] at ha
      have hh := hi hp hi' ha
      subst i
      unfold a at h₁
      linarith
    exact h₁
  rcases lt_trichotomy a t with h₁|h₁|h₁
  · exact ht.2.2 a ⟨ha₀,h₁⟩ ⟨i,hi',ha.symm⟩
  · rw [h₁,he] at ha
    have hh := hi hq hi' ha
    subst i
    unfold a at h₁
    linarith
  have hh := h.ordered hf hq hi' he ha h₁
  unfold a at hh
  linarith


/-- The two choices of origin in a centered rectangle cost
at most a constant times the radius, uniformly in the rectangle. -/
theorem origin_bound (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ R : Heights A b, R.a = 0 → R.d = 0 → R.h = 0 →
        ∀ x ∈ Icc (-2*r) (2*r), ∀ y ∈ Icc (-2*r) (2*r),
          R.accessible x y ∧ |R.s x y| ≤ C*r ∧ |R.u x y| ≤ C*r := by
  obtain ⟨D,a,hD,ha,H⟩ := two_lifts hb h₀
  refine ⟨6*D,a/3,by positivity,by positivity,?_⟩
  intro r hr hr' R h₁ h₂ h₃ x hx y hy
  have h₄ : (0:ℝ) ∈ Icc (-2*r) (2*r) := ⟨by linarith,by linarith⟩
  have pair (z : ℝ × ℝ) (hz : z ∈ closedBall 0 (2*r)) :
      A.Inside b 0 z 0 ∧
      A.Inside b z (x,y) (A.advance b 0 z 0) ∧
      |A.advance b z (x,y) (A.advance b 0 z 0)| ≤ 6*D*r := by
    have hv := in_outer hx hy
    have hlt : 2*r < a := by linarith
    obtain ⟨h₅,h₆,h₇,h₈,_⟩ := H z (closedBall_subset_ball hlt hz)
      (x,y) (closedBall_subset_ball hlt hv)
    rw [mem_closedBall,dist_zero_right] at hz hv
    have hd := (norm_sub_le (x,y) z).trans (add_le_add hv hz)
    refine ⟨h₅,h₆,?_⟩
    have hh := abs_sub_abs_le_abs_sub (A.advance b z (x,y) (A.advance b 0 z 0))
      (A.advance b 0 z 0)
    linarith only [hh,h₇,h₈,mul_le_mul_of_nonneg_left hd hD.le,
      mul_le_mul_of_nonneg_left hz hD.le]
  obtain ⟨hs,hs',hs''⟩ := pair _ (in_outer hx h₄)
  obtain ⟨hu,hu',hu''⟩ := pair _ (in_outer h₄ hy)
  unfold Heights.accessible Heights.s Heights.u
  rw [h₁,h₂,h₃]
  refine ⟨⟨hu,hu',hs,hs'⟩,?_,?_⟩
  · change |A.advance b (x,0) (x,y) (A.advance b (0,0) (x,0) 0)| ≤ _ at hs''
    simp only [advance,height,integral_x,integral_y] at hs''
    exact hs''
  change |A.advance b (0,y) (x,y) (A.advance b (0,0) (0,y) 0)| ≤ _ at hu''
  simp only [advance,height,integral_x,integral_y] at hu''
  exact hu''


/-- Both strong origins give first returns with the same
uniform lower bound. The original segment is a first disk return. -/
theorem Heights.first_origins (R : Heights A b) {x y u w : ℝ}
    (h : A.Excludes (disk b '' (R.I ×ˢ R.J)) T)
    (hb : ∀ z ∈ R.I ×ˢ R.J, |R.s z.1 z.2| ≤ L ∧ |R.u z.1 z.2| ≤ L)
    (hl : 2*L ≤ T) (hp : (x,y) ∈ R.I ×ˢ R.J) (hq : (u,w) ∈ R.I ×ˢ R.J)
    (ht : A.FirstPositive (disk b '' (R.I ×ˢ R.J)) (disk b (x,y)) t)
    (he : A.act t (disk b (x,y)) = disk b (u,w)) :
    T - 2*L < R.stableTime x y u w t ∧
    A.FirstPositive ((fun z => R.oS z.1 z.2) '' (R.I ×ˢ R.J))
      (R.oS x y) (R.stableTime x y u w t) ∧
    T - 2*L < R.unstableTime x y u w t ∧
    A.FirstPositive ((fun z => R.oU z.1 z.2) '' (R.I ×ˢ R.J))
      (R.oU x y) (R.unstableTime x y u w t) := by
  have hi : InjOn (disk b) (R.I ×ˢ R.J) := by
    intro z hz v hv he
    exact congrArg Prod.fst (b.symm.injOn (R.target z hz) (R.target v hv) he)
  have hs := FirstPositive.shift (f := fun z => R.s z.1 z.2) h hi
    (fun i hi j hj => by linarith [(abs_le.mp (hb i hi).1).2,(abs_le.mp (hb j hj).1).1])
    hl hp hq ht he
  have hu := FirstPositive.shift (f := fun z => R.u z.1 z.2) h hi
    (fun i hi j hj => by linarith [(abs_le.mp (hb i hi).2).2,(abs_le.mp (hb j hj).2).1])
    hl hp hq ht he
  exact ⟨hs.1,hs.2,hu⟩


end Flows.Anosov.Flow
