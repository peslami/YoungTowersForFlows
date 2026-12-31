module

public import Flows.Anosov.RelativeMotion.RelativeStableIntegral

/-! # First order expansion of the circuit time -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {a b x y l G D η : ℝ} {T : Chain A}
    {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Linear term.
Add the horizontal difference to the integral of the adjusted series. -/
def Chain.linearPart (T : Chain A) (U : Box A) (w : ℝ → ℝ) (x y z t : ℝ) :=
  horizontal U x z - horizontal U x t + ∫ u in z..t, T.series w x y u

/-- Circuit expansion.
Keep the unprojected relative length multiple separate in the interval norm. -/
theorem ChainData.expansion (h : ChainData P U T x y (Icc a b) w j G l)
    (hs : Summable (fun i => P.q^i * j i)) (hu : U ∈ P.s) (hx : x ∈ ball (0:ℝ) U.r)
    (hj : Icc a b ⊆ labels U) (hw : Weight (Icc a b) P.D w) :
    PowerLimit (Icc a b) P.α
      (fun v z t => ((A.coefficients U.b).time x (x+v) z t -
        ell w z t * (vertical U (x+v) y - vertical U x y)) / v)
      (T.linearPart U w x y) := by
  intro ε he
  have hv : Tendsto (fun v : ℝ => x+v) (𝓝[≠] 0) (𝓝 x) := by
    have hn : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hn.const_add x
  filter_upwards [horizontal_limit hu P.double P.constant.le P.interval hx hj _ (half_pos he),
    h.stable_integral hs hx hj ordConnected_Icc _ (half_pos he),
    hv (isOpen_ball.mem_nhds hx)] with v hh hi hv' z hz t ht
  dsimp only
  rw [normalized_sides (u := x+v) (inner_labels U hx) (inner_labels U hv') hj hz ht hw y,
    add_div,Chain.linearPart,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hh z hz t ht) (hi z hz t ht)).trans_eq
    (by ring))

/-- Projection of the expansion.
Remove the relative length multiple before taking the limit. -/
theorem PowerLimit.projected {F : ℝ → ℝ → ℝ → ℝ} {c : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (h : PowerLimit (Icc a b) η (fun v z t => (F v z t - ell w z t * c v) / v) L)
    (hw : Weight (Icc a b) D w) (hab : a < b) (he : 0 < η) (he' : η ≤ 1) :
    PowerLimit (Icc a b) η (fun v z t => project w a b (F v) z t / v)
      (project w a b L) := by
  have hl := hw.positive (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  intro ε hε
  have hd : 0 < 1+exp D/exp (-D) := by positivity
  filter_upwards [h _ (div_pos hε hd)] with v hv z hz t ht
  have hp := hv.projected hw hab he he' (by positivity) z hz t ht
  rw [mul_div_cancel₀ _ hd.ne'] at hp
  dsimp only
  rw [← project_sub hl.ne' (c v)]
  refine le_trans (le_of_eq (congrArg abs ?_)) hp
  unfold project
  ring

end Flows.Anosov.Relative
