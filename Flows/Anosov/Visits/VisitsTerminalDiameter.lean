module

public import Flows.Anosov.Visits.VisitsInitialArc
public import Flows.Anosov.Visits.VisitsTerminalPowers

/-! # Diameter at the terminal disk -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l r x y t : ℝ}

/-- Terminal radius.
Control distances from a common reference label. -/
theorem terminal_diameter (P : Parameters A) :
    ∃ C > 0, ∀ n l (Q : Band P n l), ∀ y ∈ Icc Q.c Q.d, ∀ r : ℝ, 0 ≤ r →
      TerminalArc A (fun u => Q.R.point u y) (Icc Q.a Q.b) n r →
        ∀ u ∈ Icc Q.a Q.b, ∀ v ∈ Icc Q.a Q.b,
          dist (coord Q.S.f n u) (coord Q.S.f n v) ≤ C*r := by
  obtain ⟨K,ν,hK,_,h⟩ := shifted_arcs A
  obtain ⟨L,hL,hl⟩ := Passage.Box.horizontal P.s P.nonempty
  refine ⟨L*K+1,by positivity,?_⟩
  intro n l Q y hy r hr ha u hu v hv
  obtain ⟨hs,hw,t,h₂,hp⟩ := Q.track
  let f := fun x => A.act n (A.act t (Q.R.point x y))
  have he (x) (hx : x ∈ Icc Q.a Q.b) :
      f x ∈ (Q.S.W n).outerBox ∧ ((Q.S.W n).b (f x)).1.1 = coord Q.S.f n x := by
    obtain ⟨hh,hx',_⟩ := hp x (Q.first.ge hx) y (Q.second hy)
    refine ⟨hh.1 n le_rfl,?_⟩
    unfold f
    rw [Q.S.read hh le_rfl,hs,hx']
  obtain ⟨γ,hg,ha',hb',hγ⟩ := ha u hu v hv
  have hd := (h t h₂ 0 le_rfl r hr γ hγ).2 hg
  rw [ha',hb',neg_zero,zero_add,mul_zero,Real.exp_zero,mul_one,A.add,A.add,add_comm t] at hd
  have hd' : dist (f u) (f v) ≤ K*r := by
    unfold f
    rw [A.add,A.add]
    exact hd
  have hb := (hl _ (hw n le_rfl) _ (he u hu).1 _ (he v hv).1).1
  rw [(he u hu).2,(he v hv).2] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hd' hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr

/-- Interior interval.
Find an open interval inside the terminal image of the assigned labels. -/
theorem terminal_interval (Q : Band P n l) {D : Set ℝ}
    (hi : Ioo Q.a Q.b ⊆ D) (hd : D ⊆ Icc Q.a Q.b) (hm : MeasurableSet D) :
    MeasurableSet (coord Q.S.f n '' D) ∧
    ∃ a b, Ioo a b ⊆ coord Q.S.f n '' D ∧ l ≤ b-a := by
  have ho : OrdConnected Q.R.I := Q.first.symm ▸ ordConnected_Icc
  obtain ⟨hc,hj⟩ := one_to_one (P.regular Q.track).1 ho le_rfl
  rw [Q.first] at hc hj
  refine ⟨hm.image_of_continuousOn_injOn (hc.mono hd) (hj.mono hd),?_⟩
  rcases le_total (coord Q.S.f n Q.a) (coord Q.S.f n Q.b) with hz|hz
  · refine ⟨_,_,(intermediate_value_Ioo Q.hor.le hc).trans (image_mono hi),?_⟩
    simpa only [abs_of_nonneg (sub_nonneg.mpr hz)] using Q.reached
  refine ⟨_,_,(intermediate_value_Ioo' Q.hor.le hc).trans (image_mono hi),?_⟩
  simpa only [abs_sub_comm (coord Q.S.f n Q.b),abs_of_nonneg (sub_nonneg.mpr hz)] using Q.reached

end Flows.Anosov.Visits
