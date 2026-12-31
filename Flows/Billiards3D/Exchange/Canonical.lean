import Flows.Billiards3D.Exchange.Margin

/-! # Distinct lifts and the inverse of the shifted projection -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {i : ℤ} {δ : ℝ} {S : Projection T M}

/-- Equality of labels below the separation scale. -/
theorem ball_of_near (hd : T.SepBound δ) (h : ‖u.q i - w.q i‖ < δ) :
    u.ball i = w.ball i := by
  by_contra he
  have hy := hd.far (w.sphere i) (show ((w.ball i).1,(w.ball i).2) ≠
      ((u.ball i).1,(u.ball i).2) from Ne.symm he)
  have hz := norm_sub_le (u.q i - T.ctr (u.ball i).1 (u.ball i).2) (u.q i - w.q i)
  rw [sub_sub_sub_cancel_left] at hz
  have hu : ‖u.q i - T.ctr (u.ball i).1 (u.ball i).2‖ = T.radius (u.ball i).1 := u.sphere i
  change T.radius (u.ball i).1 + δ ≤ ‖w.q i - T.ctr (u.ball i).1 (u.ball i).2‖ at hy
  linarith only [hy,hz,hu,h]

/-- Previous. -/
theorem previous (w : Orbit T) (i : ℤ) :
    T.star (T.F (T.star (w.col (i+1)))) = w.col i := by
  rw [← w.step,(Table.F_star_F (w.outgoing i) (w.hit i)).2.2,
    Table.star_star (Table.MPos_subset_M (w.outgoing i))]

/-- Agreement of two bilateral lifts at a single collision. -/
theorem col_unique (h : w.col 0 = u.col 0) : w.col = u.col := by
  funext i
  induction i using Int.induction_on with
  | zero => exact h
  | succ n ih => rw [← w.step,← u.step,ih]
  | pred n ih =>
    rw [← w.previous,← u.previous]
    simp only [sub_add_cancel,ih]

/-- Equal projected points determine the same orbit up to translation. -/
theorem lift_unique (hT : T.FiniteHorizon) (he : w.point S 0 = u.point S 0) :
    ∃ a : Fin 3 → ℤ, (w.translate a).col = u.col := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  obtain ⟨K,_,hk⟩ := Polygon.size_bound hT S
  have hs := hk w u
  rw [he,dist_self,mul_zero] at hs
  have hv := norm_le_zero_iff.mp ((Polygon.size_v w u).trans hs)
  have hm : dist (u.point S 0) (w.point S 0) < δ := by rw [he,dist_self]; exact hd.1
  rw [point,point,S.metric _ (u.in_model hT 0) _ (w.in_model hT 0)] at hm
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt hm
  have hv' : dv w u 0 = 0 := by rw [dv,← sub_eq_zero.mp hv,sub_self]
  rw [shifted_distance hT,hv',smul_zero,add_zero] at ha
  have hx : ‖u.q 0 - (w.translate a).q 0‖ < δ := (le_max_left _ _).trans_lt ha
  have hz := ball_of_near hd hx
  rw [← Polygon.size_translate w u a] at hs
  have hq := norm_le_zero_iff.mp ((Polygon.size_q hz.symm).trans hs)
  exact ⟨a,col_unique (Prod.ext (sub_eq_zero.mp hq) (sub_eq_zero.mp hv))⟩

end Flows.Billiards3D.Section.Orbit
end

/- Lift all itineraries to the prescribed central cylinder. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u z : Orbit T} {S : Projection T M} {β : ℝ} {n₀ N : ℕ}

/-- Good of agree. -/
theorem good_of_agree (h : w.Good β n₀) (ha : Agree w u univ) : u.Good β n₀ := by
  intro n hn i hi v hv
  exact h n hn i hi v ((ha.shift i (fun _ _ => mem_univ _)).trans hv)

/-- Agree of point. -/
theorem agree_of_point (hT : T.FiniteHorizon) (he : w.point S 0 = u.point S 0) :
    Agree w u univ := by
  obtain ⟨a,ha⟩ := lift_unique hT he
  have hh : w.translate a = u := by
    cases u
    cases w
    simp only [translate] at ha ⊢
    cases ha
    rfl
  rw [← hh]
  exact w.translate_agree _ _

/-- Of point. -/
theorem InQ.of_point (hw : w.InQ z β n₀ N) (hT : T.FiniteHorizon)
    (he : w.point S 0 = u.point S 0) : u.InQ z β n₀ N := by
  have ha := agree_of_point hT he
  exact ⟨(ha.symm.mono (subset_univ _)).trans hw.1,good_of_agree hw.2 ha⟩

/-- Canonical representatives of the tested cylinder.
The labels agree exactly on the prescribed central interval. -/
def Canonical (z : Orbit T) (β : ℝ) (n₀ N : ℕ) (w : Orbit T) : Prop :=
  (∀ i ∈ Icc (-(N:ℤ)) (N:ℤ), w.ball i = z.ball i) ∧ w.Good β n₀

/-- Cylinder. -/
def cylinder (S : Projection T M) (z : Orbit T) (β : ℝ) (n₀ N : ℕ) : Set M :=
  {p | ∃ w : Orbit T, w.InQ z β n₀ N ∧ w.point S 0 = p}

/-- In q. -/
theorem Canonical.inQ (h : Canonical z β n₀ N w) : w.InQ z β n₀ N :=
  ⟨Polygon.literal_agreement h.1,h.2⟩

/-- Ball. -/
theorem Canonical.ball (h : Canonical z β n₀ N w) : w.ball 0 = z.ball 0 :=
  h.1 0 (by simp)

/-- A canonical lift exists over every point of the cylinder. -/
theorem canonical_iff (hT : T.FiniteHorizon) {p : M} :
    p ∈ cylinder S z β n₀ N ↔ ∃ w : Orbit T, Canonical z β n₀ N w ∧ w.point S 0 = p := by
  refine ⟨?_,fun ⟨w,hw,h⟩ => ⟨w,hw.inQ,h⟩⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨a,ha⟩ := translated hw.1
  exact ⟨w.translate a,⟨ha,good_of_agree hw.2 (w.translate_agree a univ)⟩,
    w.translate_point hT S a 0⟩

/-- Cylinder in q. -/
theorem cylinder_inQ (hT : T.FiniteHorizon) :
    w.point S 0 ∈ cylinder S z β n₀ N ↔ w.InQ z β n₀ N :=
  ⟨fun ⟨_,hw,h⟩ => hw.of_point hT h,fun h => ⟨w,h,rfl⟩⟩

/-- Uniqueness of the chosen lift. -/
theorem Canonical.unique (hw : Canonical z β n₀ N w) (hu : Canonical z β n₀ N u)
    (hT : T.FiniteHorizon) (he : w.point S 0 = u.point S 0) : w.col = u.col := by
  obtain ⟨K,_,hK⟩ := Polygon.size_bound hT S
  have h := hK w u
  rw [he,dist_self,mul_zero] at h
  have hq := norm_le_zero_iff.mp ((Polygon.size_q (hw.ball.trans hu.ball.symm)).trans h)
  have hv := norm_le_zero_iff.mp ((Polygon.size_v w u).trans h)
  exact col_unique (Prod.ext (sub_eq_zero.mp hq) (sub_eq_zero.mp hv))

end Flows.Billiards3D.Section.Orbit
end

/- Extract a single subsequence of lifted positions. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {w z : Orbit T} {β : ℝ} {n₀ N : ℕ}

/-- Speed bound. -/
theorem speed_bound (hT : T.FiniteHorizon) :
    ∃ L : ℝ, ∀ w : Orbit T, ∀ i : ℤ, dist (w.q (i+1)) (w.q i) ≤ L := by
  obtain ⟨L,hL⟩ := Table.exists_tau1_le hT
  refine ⟨L,fun w i => ?_⟩
  rw [dist_eq_norm,w.flight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,w.v_unit,
    mul_one,abs_of_pos (w.length_pos i)]
  exact (hL (w.col i) (Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i)))).2

/-- Bounded positions at each fixed collision index. -/
theorem canonical_bound (hT : T.FiniteHorizon) (z : Orbit T) :
    ∃ f : ℤ → ℝ, ∀ β n₀ N w, Canonical z β n₀ N w →
      ∀ i : ℤ, dist (w.q i) (T.ctr (z.ball 0).1 (z.ball 0).2) ≤ f i := by
  obtain ⟨L,hL⟩ := speed_bound hT
  let c := T.ctr (z.ball 0).1 (z.ball 0).2
  refine ⟨fun i => z.radius 0 + i.natAbs*L,fun β n₀ N w h i => ?_⟩
  induction i using Int.induction_on with
  | zero =>
    simp only [Int.natAbs_zero,Nat.cast_zero,zero_mul,add_zero,dist_eq_norm,radius,← h.ball]
    exact (w.sphere 0).le
  | succ n ih =>
    refine (dist_triangle _ (w.q n) c).trans ((add_le_add (hL w n) ih).trans_eq ?_)
    dsimp only
    rw [show ((n:ℤ)+1).natAbs = (n:ℤ).natAbs + 1 by omega]
    push_cast
    ring
  | pred n ih =>
    have hv := hL w (-(n:ℤ)-1)
    rw [sub_add_cancel,dist_comm] at hv
    refine (dist_triangle _ (w.q (-(n:ℤ))) c).trans ((add_le_add hv ih).trans_eq ?_)
    dsimp only
    rw [show (-(n:ℤ)-1).natAbs = (-(n:ℤ)).natAbs + 1 by omega]
    push_cast
    ring

/-- A single subsequence converges at every lifted collision. -/
theorem canonical_subseq (hT : T.FiniteHorizon) {a : ℕ → Orbit T}
    (ha : ∀ n, Canonical z β n₀ N (a n)) :
    ∃ (x : Polygon.Positions) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i : ℤ, Tendsto (fun n => (a (φ n)).q i) atTop (𝓝 (x i)) := by
  obtain ⟨f,hf⟩ := canonical_bound hT z
  let c := T.ctr (z.ball 0).1 (z.ball 0).2
  have hc := isCompact_pi_infinite (fun i => isCompact_closedBall c (f i))
  obtain ⟨x,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun n => (a n).q)
    (fun n i => Metric.mem_closedBall.mpr (hf _ _ _ _ (ha n) i))
  exact ⟨x,φ,hφ,tendsto_pi_nhds.mp ht⟩

/-- Converging lifted collision positions have eventually constant labels. -/
theorem labels {a : ℕ → Orbit T} {x : Polygon.Positions}
    (ha : ∀ i : ℤ, Tendsto (fun n => (a n).q i) atTop (𝓝 (x i))) :
    ∃ b : Polygon.Word T, ∀ i, ∀ᶠ n in atTop, (a n).ball i = b i := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  have he (i : ℤ) : ∃ k, ∀ᶠ n in atTop, (a n).ball i = k := by
    obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp (ha i).cauchySeq δ hd.1
    refine ⟨(a m).ball i,?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ball_of_near hd (by rw [← dist_eq_norm]; exact hm n hn m le_rfl)
  choose b hb using he
  exact ⟨b,hb⟩

end Flows.Billiards3D.Section.Orbit
end
