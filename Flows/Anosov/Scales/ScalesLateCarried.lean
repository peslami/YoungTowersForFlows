module

public import Flows.Anosov.Scales.ScalesCarriedGrowth
public import Flows.Anosov.Scales.ScalesAcrossVisit

/-! # Carrying a passage after a late visit -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {w τ : ℝ} {V : Volume M}

/-- Phase translation.
Translate the starting point along the same orbit. -/
theorem Late.shift {p : M} (h : Late A (A.act τ p)) : Late A p := by
  intro U hu hn T
  obtain ⟨t,ht,hh⟩ := h U hu hn (T-τ)
  exact ⟨t+τ,by linarith,by rwa [A.add] at hh⟩

/-- Remaining time.
Correct the fractional part by the height of the terminal disk. -/
theorem Band.remaining (D : Band P m l)
    (hx : x ∈ Icc D.a D.b) (hy : y ∈ Icc D.c D.d)
    {t : ℝ} (ht : (m:ℝ) ≤ t) (ht' : t < (m:ℝ)+1) :
    ∃ T : ℝ, |T| ≤ 3 ∧
      A.act T (disk (D.S.W m).b (coord D.S.f m x,coord D.S.g m y)) =
      A.act t (disk D.U.b (x,y)) := by
  obtain ⟨hd,he⟩ := D.end_disk hx hy
  refine ⟨t-m+D.height x y,?_,?_⟩
  · rw [abs_le] at hd ⊢
    constructor <;> linarith
  rw [he,A.add,A.add,show t-m+D.height x y + -D.height x y + m = t by ring]

/-- Uniform transport from late visits.
Use one finite time window and one tolerance for all target centers. -/
theorem late_carried (P : Parameters A) :
    ∃ σ l : ℝ, 0 < σ ∧ 0 < l ∧ ∀ l' w : ℝ, 0 < w → ∃ K > 0, ∃ d > 0,
      ∀ U ∈ P.s, ∀ x ∈ ball (0:ℝ) U.r, ∀ y c e : ℝ, c < e → y ∈ Icc c e →
      Icc c e ⊆ ball (0:ℝ) U.r → Icc c e ⊆ ball y σ → Late A (disk U.b (x,y)) →
      ∀ ε > 0, ∃ F : ℝ, ∀ n (Q : Band P n l') (i j f g : ℝ),
        i < j → Icc i j ⊆ Icc Q.a Q.b → j-i < d → Icc f g ⊆ Icc Q.c Q.d → w ≤ g-f →
        ∃ m, ∃ D : Band P m l, (m:ℝ) ≤ F ∧ D.U = U ∧ D.c = c ∧ D.d = e ∧
          x ∈ Icc D.a D.b ∧ Icc D.a D.b ⊆ ball x ε ∧
          ∃ a b, Carried D Q 7 K i j (Icc f g) a b := by
  obtain ⟨σ,l,hσ,hl,h⟩ := centered_passage P
  refine ⟨σ,l,hσ,hl,?_⟩
  intro l' w hw
  obtain ⟨K,hK,hk⟩ := carried_of_projection (l := l) (l' := l') P 3
  obtain ⟨d,hd,ht⟩ := across_visit (l' := l') P 3 hl hw
  refine ⟨K,hK,d,hd,?_⟩
  intro U hu x hx y c e he hy hi hj hr ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.and (h U hu x hx y c e he hy hi hj ε hε))
  obtain ⟨F,_,hF⟩ := hr.window hd N
  refine ⟨F,?_⟩
  intro n Q i j f g hij hI hlen hJ hfg
  obtain ⟨t,ht',hh⟩ := hF (disk Q.U.b (i,(f+g)/2))
  let m := ⌊t⌋₊
  have hm : (m:ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg N).trans ht'.1)
  obtain ⟨hp,D,hU,hc,he',hmid,hs⟩ := hN m (Nat.le_floor ht'.1)
  have hx' : x ∈ Icc D.a D.b := ⟨by linarith [D.hor],by linarith [D.hor]⟩
  have hy' : y ∈ Icc D.c D.d := by rw [hc,he']; exact hy
  obtain ⟨T,hT,hT'⟩ := D.remaining hx' hy' hm (Nat.lt_floor_add_one t)
  rw [hU] at hT'
  rw [← hT'] at hh
  obtain ⟨r,hr⟩ := hp D x hx' hmid y hy' n Q i j f g hij hI hlen hJ hfg T hT hh
  refine ⟨m,D,hm.trans ht'.2,hU,hc,he',hx',hs,?_⟩
  convert hk m n D Q T hT _ r i j _ hr hij hI using 1
  norm_num

end Flows.Anosov.Scales
