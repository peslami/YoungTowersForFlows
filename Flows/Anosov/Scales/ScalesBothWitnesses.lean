module

public import Flows.Anosov.Scales.ScalesForwardBounds
public import Flows.Anosov.Scales.ScalesCarries

/-! # Transport of both tests -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y : ℝ}
    {Q : Band P n l} {R : Band P' n l'} {V : Volume M} {h : Reference A V} {B δ T : ℝ}

/-- Two growth estimates.
Read one bound in each direction with its own time shift. -/
theorem Paired.forward_bounds (hp : Paired Q R) (hg : Q.bothEnds h B δ T) :
    Q.forward h B δ T ∧ R.forward (reverse_reference h) B δ (2+T) := by
  obtain ⟨u,hu,v,hv,τ,hτ,ha,hb⟩ := hg
  obtain ⟨s,hs,hh⟩ := terminal_growth h Q.track (Q.first.ge hu) (Q.second hv) hτ hb
  refine ⟨⟨u,hu,v,hv,τ,hτ,ha⟩,_,hp.terminal hv,_,hp.forward hu,s,hs,?_⟩
  rw [hp.chart]
  exact hh

/-- Opposite side length.
Use the terminal lower width. -/
theorem Paired.terminal_length (hp : Paired Q R) : l ≤ R.d-R.c := by
  have ha := hp.forward (left_mem_Icc.mpr Q.hor.le)
  have hb := hp.forward (right_mem_Icc.mpr Q.hor.le)
  exact Q.reached.trans (abs_sub_le_iff.mpr ⟨sub_le_sub hb.2 ha.1,sub_le_sub ha.2 hb.1⟩)

/-- Detection in either order.
Allow both orders of the chosen endpoints. -/
theorem Carries.unordered (hf : Carries P h δ) (l B T : ℝ)
    {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    ∃ α > 0, ∃ d > 0, ∀ n (Q : Band P n l), Q.forward h B δ T →
      ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.a Q.b, |y-x| < d → w ≤ Q.d-Q.c →
      r ≤ |coord Q.S.f n y - coord Q.S.f n x| → Q.detects α x y (Icc Q.c Q.d) := by
  obtain ⟨α,hα,d,hd,h⟩ := hf l B T r hr w hw
  refine ⟨α,hα,d,hd,?_⟩
  intro n Q hg x hx y hy hs hlen ht
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact h n Q hg x y Q.c Q.d hxy (Icc_subset_Icc hx.1 hy.2)
      ((le_abs_self _).trans_lt hs) Subset.rfl hlen ht
  · rw [hxy,sub_self,abs_zero] at ht
    exact (hr.not_ge ht).elim
  rw [abs_sub_comm] at ht hs
  obtain ⟨u,hu,v,hv,hv'⟩ := h n Q hg y x Q.c Q.d hxy (Icc_subset_Icc hy.1 hx.2)
    ((le_abs_self _).trans_lt hs) Subset.rfl hlen ht
  refine ⟨u,hu,v,hv,?_⟩
  rw [abs_sub_comm,Circulation.Form.reverse_x,abs_neg]
  exact hv'

/-- For Lemma 14.5. Large circuits by transport.
Use both tests and persistence on four intervals. -/
theorem large_of_carries (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V) (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1)
    (hf : Carries P h δ) (hr : Carries P' (reverse_reference h) δ)
    {m : ℝ} (hm : 0 < m) :
    ∃ c > 0, ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (Q : Band P n l) (R : Band P' n l'), Paired Q R → Q.bothEnds h B δ T →
      ∀ p ∈ Icc Q.c Q.d, ∀ q ∈ Icc Q.c Q.d, m ≤ q-p →
      ∃ i j k t : ℝ,
        Icc i (i+r) ⊆ Icc R.c R.d ∧ Icc j (j+r) ⊆ Icc R.c R.d ∧
        Icc k (k+r) ⊆ Icc p q ∧ Icc t (t+r) ⊆ Icc p q ∧
        ∀ v ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ y ∈ Icc k (k+r), ∀ u ∈ Icc t (t+r),
          c*scale (Q.b-Q.a) (R.b-R.a) Q.whole ≤ |circuit Q R v w y u| := by
  obtain ⟨a,ha,ε,hε,h₁⟩ := hf l B T l hl m hm
  obtain ⟨b,hb,e,he'',h₂⟩ := hr.unordered l' B (2+T) hm hl
  obtain ⟨c,hc,r,hr',h₃⟩ := large P P' h T hl hl' hB he he' ha hb hm hε he''
  refine ⟨c,hc,r,hr',?_⟩
  filter_upwards [h₃] with n hn
  intro Q R hp hg p hp' q hq hpq
  obtain ⟨hu,hv⟩ := hp.forward_bounds hg
  refine hn Q R hp hg p hp' q hq hpq ?_ ?_
  · exact fun hd => h₁ n Q hu Q.a Q.b p q Q.hor Subset.rfl hd
      (Icc_subset_Icc hp'.1 hq.2) hpq Q.reached
  intro hs
  refine h₂ n R hv _ (hp.terminal hp') _ (hp.terminal hq) hs hp.terminal_length ?_
  rw [hp.second.eq hq,hp.second.eq hp']
  exact hpq.trans (le_abs_self _)

end Flows.Anosov.Scales
