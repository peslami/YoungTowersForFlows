module

public import Flows.Anosov.Sections.SectionLongTime
public import Flows.Anosov.Sections.SectionWindowHit
public import Flows.Anosov.Sections.SectionArcRates

/-! # Length removed by one time window -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {U : Chart M}

/-- Length lost to a single window.
The segment at the left endpoint has small total length. A single hit
puts the entire segment inside the region of horizontal comparison.
The two hits can occur at different times. -/
theorem window_length (hb : A.Adapted U) (hp : p ∈ U.source) :
    ∃ h d C : ℝ, 0 < h ∧ 0 < d ∧ 0 < C ∧
      ∀ (γ : ℝ → M) (a b : ℝ), A.UnstableSegment γ a b →
      ∀ s : ℝ, A.arcCoord (A.act s ∘ γ) a b ≤ d →
      ∀ r : ℝ, r ≤ h → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      ∀ t ∈ Icc s (s+h), ∀ v ∈ Icc s (s+h),
        A.act t (γ x) ∈ closedBall p r → A.act v (γ y) ∈ closedBall p r →
        A.arcCoord (A.act s ∘ γ) a y - A.arcCoord (A.act s ∘ γ) a x ≤ C*r := by
  obtain ⟨K,hk⟩ := Relative.local_scale hb p hp
  obtain ⟨e,he,hw⟩ := Metric.mem_nhds_iff.mp ((eventually_mem_set.mpr (U.open_source.mem_nhds hp)).and hk)
  obtain ⟨h,D,hh,hD,hit⟩ := Heights.hit_near hb hp (half_pos he)
  let L := max 1 K
  have hl : 0 < L := lt_max_of_lt_left zero_lt_one
  refine ⟨h,e/2,L*(2*D),hh,half_pos he,by positivity,?_⟩
  intro γ a b hγ s hs r hr x hx y hy hxy t ht v hv hx' hy'
  obtain ⟨hd,h₁⟩ := hit _ _ _ ht r hr hx'
  have h₂ := (hit _ _ _ hv r hr hy').2
  have g := hγ.transport s
  have hi (z) (hz : z ∈ Icc a b) : (A.act s ∘ γ) z ∈ ball p e := by
    apply lt_of_le_of_lt (dist_triangle _ ((A.act s ∘ γ) x) _)
    have hj := (g.diameter_le hz hx).trans hs
    simp only [Function.comp_apply] at hj ⊢
    linarith
  have hm := g.horizontal_bound hb (fun z hz => (hw (hi z hz)).1)
    (C := L) (fun z hz => (hw (hi z hz)).2.mono (le_max_right _ _)) hx hy hxy
  refine hm.trans ?_
  rw [mul_assoc,← Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hl.le
  refine (dist_triangle _ (Heights.firstLabel U p) _).trans ?_
  rw [dist_comm (Heights.firstLabel U p)]
  rw [mul_assoc,two_mul]
  exact add_le_add h₂ h₁


/-- Comparison before a window.
The coefficient is uniform over all nonnegative starting times. -/
theorem UnstableSegment.before {γ : ℝ → M} {a b x y s K c : ℝ}
    (g : A.UnstableSegment γ a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hs : 0 ≤ s) (hK : 0 < K) (hc : 0 < c)
    (he : ∀ p, K * exp (c*s) ≤ A.un s p) :
    K * (A.arcCoord γ a y - A.arcCoord γ a x) ≤
      A.arcCoord (A.act s ∘ γ) a y - A.arcCoord (A.act s ∘ γ) a x := by
  obtain ⟨z,_,hz⟩ := g.coord_ratio s hx hy hxy
  rw [hz]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (g.coord_strict hx hy hxy).le)
  exact (le_mul_of_one_le_right hK.le (Real.one_le_exp_iff.mpr (mul_nonneg hc.le hs))).trans
    (he (γ z))

/-- Late avoidance on an arbitrary unstable segment.
Fix the ball coefficient and desired length coefficient before choosing
the step. Only the radius threshold depends on the number of windows. -/
theorem segment_avoidance (hb : A.Adapted U) (hp : p ∈ U.source)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ T > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ S, A.hasArcLength (δ*r) S →
        ∃ q ∈ S, ∀ t, T ≤ t → A.act t q ∉ closedBall p (B*r) := by
  obtain ⟨K,c,hK,hc,he⟩ := A.forward_rate
  obtain ⟨h,d,C,hh,hd,hC,hw⟩ := window_length hb hp
  apply A.uniform_avoidance hh hc hδ (show 0 ≤ C*B/K by positivity) hK
    (fun r => A.hasArcLength (δ*r)) (fun r => closedBall p (B*r))
    (fun _ _ _ hs => hs.compact)
  intro n hn
  obtain ⟨D,hD,hu⟩ := A.window_upper h n
  refine ⟨min (h/B) (d/(D*(D*δ))),by positivity,?_⟩
  rintro r hr hr' S ⟨γ,a,b,g,rfl,hg⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  have hbr := (le_div_iff₀' hB).mp h₁
  have hdr := (le_div_iff₀' (by positivity : 0 < D*(D*δ))).mp h₂
  let T := (n:ℝ)*h
  have ht : 0 ≤ T := by unfold T; positivity
  have f := g.transport T
  obtain ⟨z,_,hz⟩ := g.total T
  rw [hg] at hz
  obtain ⟨u,hup⟩ := f.parameters
  refine ⟨(A.act T ∘ γ) ∘ u, A.arcCoord (A.act T ∘ γ) a b,?_,?_,?_,?_⟩
  · rw [hz]
    exact mul_le_mul_of_nonneg_right (he T ht _) (mul_pos hδ hr).le
  · intro w h
    exact mem_image_of_mem _ (mem_image_of_mem _ (hup w h).1)
  · intro w ha hb
    have hsub := f.subarc hup ha hb (lt_add_of_pos_right _ (mul_pos hδ hr))
    rwa [add_sub_cancel_left] at hsub
  intro j x hx y hy t ht' v hv htx hvy
  rcases le_or_gt y x with hle|hlt
  · exact (sub_nonpos.mpr hle).trans (by positivity)
  obtain ⟨hx',ex⟩ := hup x hx
  obtain ⟨hy',ey⟩ := hup y hy
  have hlt' := (f.coord_strict.lt_iff_lt hx' hy').mp (by rwa [ex,ey])
  let s := (j.val:ℝ)*h
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨w,_,hf⟩ := f.total s
  have hsmall : A.arcCoord (A.act s ∘ (A.act T ∘ γ)) a b ≤ d := by
    rw [hf,hz]
    have htop : A.un T (γ z) ≤ D := hu (Fin.last n) _
    refine le_trans (mul_le_mul (hu j _) (mul_le_mul_of_nonneg_right htop (mul_pos hδ hr).le)
      (mul_pos (A.factor_pos A.unstable_line T _) (mul_pos hδ hr)).le hD.le) ?_
    simpa only [mul_assoc] using hdr
  have hlen := hw _ _ _ f s hsmall _ hbr _ hx' _ hy' hlt' _ ht' _ hv htx hvy
  have hl := (f.before hx' hy' hlt' hs hK hc (he s hs)).trans hlen
  rw [ex,ey] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀' hK,mul_assoc]
  exact hl

end Flows.Anosov.Flow
