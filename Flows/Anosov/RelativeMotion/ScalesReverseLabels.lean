module

public import Flows.Anosov.RelativeMotion.ScalesPaired
public import Flows.Anosov.RelativeMotion.ScalesReverseBox

/-! # Terminal labels and bounded shifts -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {η : ℝ}

/-- Terminal interval.
Use the nonvanishing derivative to obtain distinct endpoints. -/
theorem terminal_interval {f : ℕ → ℝ → ℝ} {I : Set ℝ} {d D a b : ℝ}
    (h : Passage.Regular f I n d D η) (ha : a < b) (hi : Icc a b ⊆ I) :
    ∃ c e : ℝ, c < e ∧ coord f n '' Icc a b = Icc c e := by
  have hc : DifferentiableOn ℝ (coord f n) (Icc a b) :=
    fun _ hx => (h.derivative le_rfl (hi hx)).1.differentiableWithinAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope (coord f n) ha hc.continuousOn
    (hc.mono Ioo_subset_Icc_self)
  have hh := (h.derivative le_rfl (hi (Ioo_subset_Icc_self hu))).2.1
  have hne : coord f n b ≠ coord f n a := by
    intro hz
    rw [he,hz,sub_self,zero_div] at hh
    exact hh rfl
  have hm := hc.continuousOn.image_Icc ha.le
  refine ⟨_,_,?_,hm⟩
  have hs := mem_image_of_mem (coord f n) (left_mem_Icc.mpr ha.le)
  have ht := mem_image_of_mem (coord f n) (right_mem_Icc.mpr ha.le)
  rw [hm] at hs ht
  exact lt_of_not_ge fun hle => hne (le_antisymm
    (ht.2.trans (hle.trans hs.1)) (hs.2.trans (hle.trans ht.1)))

/-- Terminal point.
Read both coordinates on the exchanged disk. -/
def Band.terminal (Q : Band P n l) (x y : ℝ) :=
  disk (exchange (Q.S.W n)).b (coord Q.S.g n y,coord Q.S.f n x)

/-- Time to the terminal disk.
Subtract the terminal height from the common time. -/
theorem Band.terminal_shift (Q : Band P n l) (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    Q.terminal x y = A.act (-Q.height x y) (A.act n (disk Q.U.b (x,y))) := by
  let W := Q.S.W n
  let p := A.act n (disk Q.U.b (x,y))
  obtain ⟨hd,he⟩ := Q.realized hx hy
  have hp : p ∈ W.b.source := hd.2
  have hv : (W.b p).1 = (coord Q.S.f n x,coord Q.S.g n y) := he.self_of_nhds
  have ht := W.at_height hp (W.adapted.base (W.b.map_source hp))
  rw [zero_sub,hv] at ht
  exact (reverse_disk W.b _).trans ht.symm

/-- Return to the exchanged core.
Use the margins to control the return height. -/
theorem Margins.returned (h : Margins Q η) (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    let p := A.backward.act n (Q.terminal x y)
    p ∈ (exchange Q.U).core ∧ ((exchange Q.U).b p).1 = (y,x) := by
  have hu : ((x,y),-Q.height x y) ∈ ball (0:Coordinates) Q.U.r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    refine max_lt (max_lt (Q.inner hx) (Q.stable hy)) ?_
    change dist (-Q.height x y) (0:ℝ) < _
    rw [Real.dist_eq,sub_zero,abs_neg]
    exact (h.height x hx y hy).2
  have ht := Q.U.outer (ball_subset_closedBall
    (ball_subset_ball (show Q.U.r ≤ 2*Q.U.r by linarith [Q.U.pos]) hu))
  have hh : A.backward.act n (Q.terminal x y) = Q.U.b.symm ((x,y),-Q.height x y) := by
    rw [backward_act,Q.terminal_shift hx hy,A.add,A.add,
      show -(n:ℝ)+ -Q.height x y+n = -Q.height x y by ring]
    exact (Q.U.adapted.2.2.2.1 _ _ ht).symm
  rw [hh,(exchange_regions Q.U).1]
  refine ⟨⟨Q.U.b.map_target ht,?_⟩,?_⟩
  · exact show Q.U.b (Q.U.b.symm ((x,y),-Q.height x y)) ∈ ball 0 Q.U.r
      by rwa [Q.U.b.right_inv ht]
  change (Q.U.b (Q.U.b.symm ((x,y),-Q.height x y))).1.swap = _
  rw [Q.U.b.right_inv ht]
  rfl

end Flows.Anosov.Scales
