module

public import Flows.Anosov.Records.RecordsPairedCells
public import Flows.Anosov.Records.RecordsInitialSlice

/-! # Reference arcs and their partitions -/

@[expose] public section
open Set Real Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Flows.Anosov.Flow.Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {x y z : ℝ}

/-- Regularity of the time correction.
Differentiate the primitive of the horizontal coefficient. -/
theorem arc_time_regular (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    ContDiffOn ℝ 1 (arcTime U x y) (ball 0 U.r) ∧
      ∀ z ∈ ball (0:ℝ) U.r,
        HasDerivAt (arcTime U x y) (-(A.coefficients U.b).P z y) z := by
  let I := ball (0:ℝ) U.r
  have hc := U.adapted.continuous_coefficients (I := I) (J := I)
    (fun _ h => U.toWindow.disk_target ⟨subset_closure h.1,subset_closure h.2⟩)
  have hw : ContinuousOn (fun z : ℝ => (z,y)) I := continuousOn_id.prodMk continuousOn_const
  have hp : ContinuousOn (fun z => (A.coefficients U.b).P z y) I :=
    by simpa only [Function.comp_def,Function.uncurry_apply_pair] using
      hc.first.comp hw (fun _ h => ⟨h,hy⟩)
  have ht (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (arcTime U x y) (-(A.coefficients U.b).P z y) z := by
    have h := hp.continuousAt (isOpen_ball.mem_nhds hz)
    rw [show arcTime U x y = fun u => 0 - ∫ a in x..u, (A.coefficients U.b).P a y by
      funext u
      simp only [arcTime,advance,height,integral_x]]
    exact HasDerivAt.const_sub 0 (intervalIntegral.integral_hasDerivAt_right
      (U.toWindow.heights.regular.horizontal x hx z hz y hy)
      (hp.stronglyMeasurableAtFilter isOpen_ball z hz) h)
  refine ⟨?_,ht⟩
  have hu : UniqueDiffOn ℝ I := isOpen_ball.uniqueDiffOn
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun z hz => (ht z hz).differentiableAt.differentiableWithinAt,?_⟩
  exact hp.neg.congr fun z hz => (ht z hz).hasDerivWithinAt.derivWithin (hu z hz)

/-- Unstable reference arc.
Verify the tangent condition along the corrected coordinate segment. -/
theorem reference_segment {a b r : ℝ} {J : Set ℝ}
    (h : Lifted U x y a b J r) (hab : a < b) :
    A.UnstableSegment (arc U x y) a b := by
  let u := ((0:ℝ),y)
  let v := ((1:ℝ),y)
  have hs (z : ℝ) : side u v z = (z,y) := by ext <;> simp [side,u,v]; ring
  have he : v-u = ((1:ℝ),0) := by ext <;> simp [u,v]
  let T := arcTime U x y
  let γ := fun z => U.b.symm (side u v z,T z)
  have eg : γ = arc U x y := by funext z; simp only [γ,hs,T,arc]
  have hh (z) (hz : z ∈ Icc a b) : (side u v z,T z) ∈ U.b.target := by
    rw [hs]
    exact U.outer (h.fits z hz z hz _ h.second _ h.second).1.1
  obtain ⟨hc,hd⟩ := arc_time_regular (h.horizontal h.first) (h.vertical h.second)
  have hu := U.adapted
  have hv (z) (hz : z ∈ Icc a b) :
      mfderiv I₁ I₃ γ z 1 ∈ A.unstable (γ z) ∧
      (chartVector U.b (γ z) (mfderiv I₁ I₃ γ z 1)).1.1 = 1 := by
    have hp := hh z hz
    have ht : HasDerivAt T (-A.along U.b u v z) z := by
      rw [along,hs,he]
      exact hd _ (h.horizontal hz)
    have ew := congrArg Prod.fst (hu.velocity ht hp)
    rw [he] at ew
    refine ⟨(hu.unstable (U.b.map_target hp)).mpr ⟨?_,?_⟩,congrArg Prod.fst ew⟩
    · exact (hu.segment (γ := γ) ht hp EventuallyEq.rfl).trans (add_neg_cancel _)
    exact congrArg Prod.snd ew
  rw [← eg]
  refine ⟨hab,?_,fun z hz => (hv z hz).1,?_⟩
  · intro z hz
    have hf : ContDiff ℝ 1 (side u v) := by unfold side; fun_prop
    have ht := hc.contDiffAt (isOpen_ball.mem_nhds (h.horizontal hz))
    exact (hu.2.2.1.contMDiffAt (U.b.open_target.mem_nhds (hh _ hz))).comp z
      (hf.contDiffAt.prodMk ht).contMDiffAt
  intro z hz
  apply A.len_pos
  intro hn
  have hf := (hv z hz).2
  rw [hn,chartVector,map_zero] at hf
  exact zero_ne_one hf

end Flows.Anosov.Records
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Initial width.
Bound the length by a multiple of the coordinate width. -/
theorem initial_width {U : Passage.Box A} {a b r x y C : ℝ} {J : Set ℝ}
    (h : Lifted U x y a b J r) (hab : a < b)
    (hc : ∀ p ∈ U.outerBox, Compares A U.b C p) :
    let γ := arc U x y
    0 < A.arcCoord γ a b - A.arcCoord γ a a ∧
      A.arcCoord γ a b - A.arcCoord γ a a ≤ C*(b-a) := by
  have hg := reference_segment h hab
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have he (z) (hz : z ∈ Icc a b) : (U.b (arc U x y z)).1.1 = z :=
    congrArg (fun t : Coordinates => t.1.1)
      (U.b.right_inv (U.outer (h.fits _ hz _ hz _ h.second _ h.second).1.1))
  have hh := hg.horizontal_bound U.adapted (fun z hz => (h.outer hz).1)
    (fun z hz => hc _ (h.outer hz)) ha hb hab
  rw [he b hb,he a ha,abs_of_pos (sub_pos.mpr hab)] at hh
  exact ⟨sub_pos.mpr (hg.coord_strict ha hb hab),hh⟩

/-- Phased partitions.
Choose partitions with paired passages and a common time allowance. -/
theorem phased_partitions (T : ℝ) (P : Parameters A) (P' : Parameters A.backward) {L ε : ℝ}
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L) (he : 0 < ε) :
    ∃ (K : ℕ) (δ H : ℝ), 0 < K ∧ (∀ p, 2 < A.un K p) ∧ 0 < δ ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T → ∀ (I : ArcCell) (x y c d : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ →
      let γ := A.act t ∘ arc U x y
      let l := I.width (A.arcCoord γ I.left)
      A.UnstableSegment γ I.left I.right ∧ 0 < l ∧
      ∃ (F : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l)
        (R : CellPairs F P P' U c d (l/H) (d-c) K),
        ∀ n Q (hq : Q ∈ (F.atBlock n).cells), Margins (R.get n Q hq).forward ε := by
  obtain ⟨K,hK,hk,hF⟩ := flow_partitions A
  obtain ⟨D,r,H,hD,hr,hH,h⟩ := phased_pairs T P P' hs hn he
  obtain ⟨e,he',ht⟩ := short_rectangles P.s P.nonempty hr
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hp := zero_lt_one.trans_le hC
  obtain ⟨E,hE,he₁⟩ := phase_lower A T
  let δ := min D (min e ((E*r)/(4*C)))
  have hd : 0 < δ := lt_min hD (lt_min he' (by positivity))
  have hd₁ : δ ≤ D := min_le_left _ _
  have hd₂ : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δ ≤ (E*r)/(4*C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K,δ,H,hK,hk,hd,hH,?_⟩
  intro U hu hL t hτ I x y c d hcd hx hy hi hj hi' hj' γ l
  have h₀ := ht U hu x y I.left I.right (Icc c d) hx hy hi hj
    (hi'.trans (ball_subset_ball hd₂)) (hj'.trans (ball_subset_ball hd₂))
  have hg := reference_segment h₀ I.lt
  have hγ : A.UnstableSegment γ I.left I.right := hg.transport t
  obtain ⟨_,hb⟩ := initial_width h₀ I.lt (hc U hu)
  have hm : 2*l ≤ r := by
    have h₁ := hi' (left_mem_Icc.mpr I.lt.le)
    have h₂ := hi' (right_mem_Icc.mpr I.lt.le)
    rw [mem_ball,Real.dist_eq,abs_lt] at h₁ h₂
    have hs' : I.right-I.left ≤ 2*δ := by linarith
    have hv : E*l ≤ C*(I.right-I.left) := by
      have hw := unphase_width (I := I) (Q := I) (t := t) hg Subset.rfl
        (he₁ _ (by rwa [abs_neg])) 0
      have hzero (φ : ℝ → M) : A.act 0 ∘ φ = φ := funext fun z => A.zero _
      simp only [travelled,Nat.cast_zero,hzero] at hw
      exact hw.trans hb
    apply le_of_mul_le_mul_left _ hE
    linarith only [hv,mul_le_mul_of_nonneg_left hs' hp.le,
      (le_div_iff₀ (by positivity : 0 < 4*C)).mp hd₃]
  have hv : 0 < l := sub_pos.mpr
    (hγ.coord_strict (left_mem_Icc.mpr I.lt.le) (right_mem_Icc.mpr I.lt.le) I.lt)
  obtain ⟨F⟩ := hF I γ hγ l hv ⟨le_rfl,by linarith⟩
  obtain ⟨R,hR⟩ := h U hu hL t hτ I x y c d l hcd hx hy hi hj
    (hi'.trans (ball_subset_ball hd₁)) (hj'.trans (ball_subset_ball hd₁)) hm hg K F
  exact ⟨hγ,hv,F,R,hR⟩

/-- Reference partitions.
Specialize the construction to unshifted arcs. -/
theorem partition_passages (P : Parameters A) (P' : Parameters A.backward) {L ε : ℝ}
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L) (he : 0 < ε) :
    ∃ (K : ℕ) (δ H : ℝ), 0 < K ∧ (∀ p, 2 < A.un K p) ∧ 0 < δ ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ (I : ArcCell) (x y c d : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ →
      let γ := arc U x y
      let l := I.width (A.arcCoord γ I.left)
      A.UnstableSegment γ I.left I.right ∧ 0 < l ∧
      ∃ (F : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l)
        (R : CellPairs F P P' U c d (l/H) (d-c) K),
        ∀ n Q (hq : Q ∈ (F.atBlock n).cells), Margins (R.get n Q hq).forward ε := by
  obtain ⟨K,δ,H,hK,hk,hδ,hH,h⟩ := phased_partitions 0 P P' hs hn he
  refine ⟨K,δ,H,hK,hk,hδ,hH,?_⟩
  intro U hu hL I x y c d hcd hx hy hi hj hi' hj'
  have ht := h U hu hL 0 (by simp) I x y c d hcd hx hy hi hj hi' hj'
  rw [show A.act 0 ∘ arc U x y = arc U x y from funext fun z => A.zero _] at ht
  exact ht

end Flows.Anosov.Records
