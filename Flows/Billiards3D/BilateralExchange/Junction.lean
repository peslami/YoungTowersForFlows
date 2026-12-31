import Flows.Billiards3D.BilateralExchange.BridgeLimit

/-! # Identification, convergence and estimates for a single junction -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

/-- All coordinates use the original lift. The linear bound at zero
retains the chart buffer independently of the distortion constant. -/
structure Junction (w u v : Orbit T) (t B r : ℝ) : Prop where
  crossed : Crossed none w u v.col
  word : v.ball = splice w u
  close : Near v.col w t
  links : Links w u v.col B r

def Junctions (T : Table) (e t α k b B r : ℝ) : Prop :=
  ∀ w u : Orbit T, (∀ n : ℕ, 0 < n → PairGuards n w u e t α k) →
    ∃ v : Orbit T, Junction w u v b B r ∧
      ∃ p : ℕ → States, (∀ j, Crossed (some (j+1)) w u (p j)) ∧
        Tendsto p atTop (𝓝 v.col)

/-- The constants for the geometric estimates are chosen independently of
the finite integration step. -/
theorem uniform_junctions (hT : T.FiniteHorizon) {C₀ : ℝ} (he : 0 < e) (hc : 0 < C₀) :
    ∃ s H : ℝ, 0 < s ∧ 0 < H ∧ ∀ α : ℝ, 0 < α → 7*α/4 < s →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L : ℝ, 0 < L ∧ Junctions T e (C₀*h) α (K*h) (H*h) L (s-α/4) := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨B,hB,hstart⟩ := joined_estimates d he
  obtain ⟨_,_,hjoin⟩ := uniform_join d he hc
  have hBp := zero_lt_one.trans_le hB
  refine ⟨speedRate d,B*C₀,speedRate_pos d,mul_pos hBp hc,fun α ha hs => ?_⟩
  obtain ⟨K,hK,h₀,h₀p,hphys⟩ := hjoin α ha (by linarith only [hs,ha])
  refine ⟨K,hK,h₀,h₀p,fun h hh hsmall => ?_⟩
  have hk := mul_pos (zero_lt_one.trans_le hK) hh
  have hb := mul_pos hBp (mul_pos hc hh)
  obtain ⟨c,hcp,hfloor⟩ := incidence_floor d hk ha
  let D := 3*exp (speedRate d)*(B*(C₀*h))
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (exp_pos _)) hb
  refine ⟨D / √c + D,by positivity,fun w u g => ?_⟩
  have G (j : ℕ) := g (j+1) (Nat.succ_pos _)
  choose a hmin using fun j : ℕ => minimizer_exists (Nat.succ_pos j) (G j).common
  have hj (j : ℕ) := (hmin j).join (Nat.succ_pos j) (G j).common
  have hp (j : ℕ) := (hphys h hh hsmall (j+1) w u (a j) (hj j) (G j).first
    (G j).position (G j).direction (G j).past (G j).otherFuture).1
  have hs' (j : ℕ) := hstart _ _ _ _ _ (hj j) (G j).first (G j).position (G j).direction
  have hm (j : ℕ) := matched_data d hfloor (hj j) (hp j) hk (G j).past (G j).otherFuture
    (speedRate_pos d) hb (hs' j).1 (hs' j).2.1 (hs' j).2.2
  obtain ⟨v,hv,hw,ht⟩ := bridge_limit hT d hk (tendsto_add_atTop_nat 1) hj hp
  refine ⟨v,⟨hv,hw,?_,links_limit hcp hD ha (tendsto_add_atTop_nat 1) ht
    (fun j => (hm j).2)⟩,_,fun j => (hm j).1,ht⟩
  rw [mul_assoc]
  have hn (j : ℕ) := (hs' j).1.near (hj j).middle
  have h0 := tendsto_pi_nhds.mp ht 0
  exact ⟨le_of_tendsto (h0.fst_nhds.sub (tendsto_const_nhds (x := w.q 0))).norm
    (Eventually.of_forall fun j => (hn j).1),
    le_of_tendsto (h0.snd_nhds.sub (tendsto_const_nhds (x := w.v 0))).norm
    (Eventually.of_forall fun j => (hn j).2)⟩

end Flows.Billiards3D.Section.Polygon
end
