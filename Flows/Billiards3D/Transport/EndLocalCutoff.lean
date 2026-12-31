import Flows.Billiards3D.Transport.EndLocalFactor

/-! # The terminal cutoff on a fixed chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Variation of a finite cutoff. -/
theorem finite_gap (S : Finset (Guard.BallId T)) {d : ℝ}
    (h : ∀ b ∈ S, |Guard.factor T P σ b x-Guard.factor T P σ b y| ≤ d) :
    |Guard.cut P σ S x-Guard.cut P σ S y| ≤ S.card*d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Guard.cut]
  | @insert b S hb ih =>
    have hn {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |u| ≤ 1 := by
      rw [abs_of_nonneg hu.1]; exact hu.2
    unfold Guard.cut
    rw [Finset.prod_insert hb,Finset.prod_insert hb,Finset.card_insert_of_notMem hb,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*d)]
    exact (mul_gap (hn (Guard.factor_range _ _ _ _ _)) (hn (Guard.cut_range _ _ _ _))).trans
      (add_le_add (h _ (Finset.mem_insert_self _ _))
        (ih fun _ hw => h _ (Finset.mem_insert_of_mem hw)))

/-- Local bound for the entire cutoff.
Only a uniformly bounded number of lifted centers enter. -/
theorem cutoff (ha : T.Adm P) :
    ∃ C ≥ 0, ∀ {K : Set J} {initial : Bool} {t σ : ℝ}, Slice T P initial t σ K →
      σ ∈ Ioc (0:ℝ) (1/2) → ∀ a ∈ K, ∃ U ∈ 𝓝 a,
      ∀ b ∈ K ∩ U, ∀ c ∈ K ∩ U,
        |Guard.globalCut T P σ b.1-Guard.globalCut T P σ c.1| ≤
          C * dist (Smoothing.chart a.2 b) (Smoothing.chart a.2 c) / σ := by
  obtain ⟨N,hN⟩ := Guard.bounded_list ha
  obtain ⟨B,hB,hb⟩ := factor_gap T P
  let R := Guard.reach P + 2
  have hR : 0 ≤ R := by unfold R; linarith [Guard.reach_pos P]
  have hD : 0 ≤ duration T P := by linarith [duration_le T P]
  let V := B*heightCost R+B*(1+R+duration T P)
  have hV : 0 ≤ V := by unfold V heightCost; positivity
  refine ⟨N*V,by positivity,?_⟩
  intro K initial t σ h hs a hx
  obtain ⟨S,hS,hc,he⟩ := hN a.1 (regular ha h hx).1.2.1
  obtain ⟨U,hU,hu⟩ := h.time ha hs hx
  have he' : ∀ᶠ b : J in 𝓝 a, Guard.globalCut T P σ b.1 = Guard.cut P σ S b.1 :=
    continuous_fst.continuousAt.eventually (he σ hs)
  refine ⟨U ∩ (ball a 1 ∩ _),inter_mem hU (inter_mem
    (ball_mem_nhds a zero_lt_one) he'),?_⟩
  intro b hy c hz
  rw [hy.2.2.2,hz.2.2.2]
  let d := dist (Smoothing.chart a.2 b) (Smoothing.chart a.2 c)
  have hd : 0 ≤ d := dist_nonneg
  have hp (y : J) (hy : y ∈ K) := (regular ha h hy).1.2.1
  have hh (w) (hw : w ∈ S) (y : J) (hy : y ∈ K) (hy' : y ∈ ball a 1) :
      ‖(Smoothing.chart a.2 y).1-T.ctr w.1 w.2‖ ≤ R := by
    have ht := (mem_ball.mp hy').le
    rw [dist_eq_norm] at ht
    have h₁ : ‖y.1.1-a.1.1‖ ≤ 1 := (norm_fst_le (y.1-a.1)).trans ((norm_fst_le (y-a)).trans ht)
    rw [show R = (Guard.reach P + 1)+1 by unfold R; ring]
    exact reach (hp _ hy) ((norm_sub_le_norm_sub_add_norm_sub _ a.1.1 _).trans
      (by linarith [hc w hw])) ((norm_snd_le (y-a)).trans ht)
  have hv := hu b ⟨hy.1,hy.2.1⟩ c ⟨hz.1,hz.2.1⟩
  refine (finite_gap S (d := V*d/σ) ?_).trans ?_
  · intro w hw
    refine (hb hs.1 (hp _ hy.1) (hp _ hz.1) w.1 w.2
      (hh w hw _ hy.1 hy.2.2.1) (hh w hw _ hz.1 hz.2.2.1)).trans ?_
    have hl := le_div_self (show 0 ≤ (1+R)*d by positivity) hs.1 (by linarith [hs.2])
    change |b.2-c.2| ≤ duration T P*d/σ at hv
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hl hv) hB)).trans_eq ?_
    unfold V d
    ring
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS)
    (div_nonneg (mul_nonneg hV hd) hs.1.le)).trans_eq ?_
  unfold d; ring

end Flows.Billiards3D.Front.EndLocal
