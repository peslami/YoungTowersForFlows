module

public import Flows.Anosov.RelativeMotion.RelativeStopped

/-! # Continuity of finite sums of mixed derivatives -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {n i m : ℕ} {R : Slice U n P.r}
    {S : Itinerary A n} {J : Set ℝ} {y : ℝ} {w : ℝ → ℝ}

/-- Joint continuity.
Control both initial labels on a tracked rectangle. -/
theorem term_joint (hS : R.Tracks P.s S) (hi : i < n) :
    ContinuousOn (fun p : ℝ × ℝ => term S i p.1 p.2) (R.I ×ˢ R.J) := by
  obtain ⟨hf,hg⟩ := P.regular hS
  have ht := P.times n S hS.2.1 i hi
  have hh : ContinuousOn (rate (S.a i)) (S.realized i) := by
    intro p hp
    have hd : Tendsto (fun q => P.H * dist q p ^ P.η) (𝓝[S.realized i] p) (𝓝 0) := by
      have hh := tendsto_const_nhds (x := P.H) |>.mul
        ((Real.continuous_rpow_const P.exponent.le).continuousAt.tendsto.comp
          ((show Tendsto id (𝓝 p) (𝓝 p) from tendsto_id).dist (tendsto_const_nhds (x := p))))
      simpa [Real.zero_rpow P.exponent.ne',Function.comp_def] using hh.mono_left
        (nhdsWithin_le_nhds (s := S.realized i) (a := p))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.dist_eq,dist_eq_norm]
    exact (ht q hq).2.2 p hp
  have ha : ContinuousOn (coord S.f i) R.I := fun _ hu =>
    (hf.derivative hi.le hu).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn (coord S.g i) R.J := fun _ hu =>
    (hg.derivative hi.le hu).1.continuousAt.continuousWithinAt
  have h₁ : MapsTo Prod.fst (R.I ×ˢ R.J) R.I := fun _ hu => hu.1
  have h₂ : MapsTo Prod.snd (R.I ×ˢ R.J) R.J := fun _ hu => hu.2
  exact (((continuous_derivative hf hi.le).comp continuousOn_fst h₁).mul
    ((continuous_derivative hg hi.le).comp continuousOn_snd h₂)).mul
    (hh.comp ((ha.comp continuousOn_fst h₁).prodMk (hb.comp continuousOn_snd h₂))
      (fun _ hu => hS.realized hi.le hu.1 hu.2))

/-- Adjusted summand.
Subtract the limiting ratio times the value at the reference stable label. -/
def Chain.adjusted (T : Chain A) (w : ℝ → ℝ) (y : ℝ) (i : ℕ) (u z : ℝ) :=
  term (T.cut 0) i u z - w z * term (T.cut 0) i u y

/-- Finite block.
Sum the adjusted terms up to the given depth. -/
def Chain.block (T : Chain A) (w : ℝ → ℝ) (y : ℝ) (m : ℕ) (p : ℝ × ℝ) :=
  ∑ i ∈ Finset.range m, T.adjusted w y i p.1 p.2

/-- Continuity after subtraction.
Use continuity of the limiting ratio. -/
theorem subtract_joint {I : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (I ×ˢ J))
    (hw : ContinuousOn w J) (hy : y ∈ J) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 - w p.2 * F p.1 y) (I ×ˢ J) := by
  have h₂ : MapsTo Prod.snd (I ×ˢ J) J := fun _ hu => hu.2
  have h₃ : MapsTo (fun p : ℝ × ℝ => (p.1,y)) (I ×ˢ J) (I ×ˢ J) :=
    fun _ hu => ⟨hu.1,hy⟩
  exact hc.sub ((hw.comp continuousOn_snd h₂).mul
    (hc.comp (continuousOn_fst.prodMk continuousOn_const) h₃))

/-- Continuity of the block.
Work on any longer tracked passage. -/
theorem block_joint {T : Chain A} (hS : R.Tracks P.s (T.cut n)) (hm : m ≤ n)
    (hw : ContinuousOn w R.J) (hy : y ∈ R.J) :
    ContinuousOn (T.block w y m) (R.I ×ˢ R.J) := by
  unfold Chain.block
  apply continuousOn_finsetSum
  intro i hi
  have hc := term_joint (P := P) hS ((Finset.mem_range.mp hi).trans_le hm)
  rw [T.prefix n 0 i] at hc
  exact subtract_joint (F := term (T.cut 0) i) hc hw hy

end Flows.Anosov.Relative
