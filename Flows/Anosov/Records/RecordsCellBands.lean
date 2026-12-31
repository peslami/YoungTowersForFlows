module

public import Flows.Anosov.Records.RecordsInCores
public import Flows.Anosov.RelativeMotion.ScalesMargins

/-! # Tracked bands for all partition cells -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l L η : ℝ}

/-- Terminal core.
Compare the arrival height with the initial radius. -/
theorem terminal_core (B : Band P n l) (hL : L ≤ B.U.r) (hc : InCores A L n B.S)
    {x y : ℝ} (hx : x ∈ Icc B.a B.b) (hy : y ∈ Icc B.c B.d) :
    A.act n (disk B.U.b (x,y)) ∈ (B.S.W n).core ∧
      |((B.S.W n).b (A.act n (disk B.U.b (x,y)))).2| < B.U.r := by
  obtain ⟨hU,_,_,_,hf⟩ := B.track
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    rw [Nat.cast_zero,A.zero,hU]
    obtain ⟨hp,ht⟩ := core_disk (B.inner hx) (B.stable hy)
    rw [ht,abs_zero]
    exact ⟨hp,B.U.pos⟩
  have h := hc _ (hf x (B.first.ge hx) y (B.second hy)).2.2.1 n hn le_rfl
  exact ⟨h.1,h.2.trans_le hL⟩

/-- Terminal coordinates.
Keep both labels inside the terminal disk. -/
theorem band_terminal_labels (B : Band P n l) (hL : L ≤ B.U.r) (hc : InCores A L n B.S)
    {x y : ℝ} (hx : x ∈ Icc B.a B.b) (hy : y ∈ Icc B.c B.d) :
    coord B.S.f n x ∈ ball 0 (B.S.W n).r ∧ coord B.S.g n y ∈ ball 0 (B.S.W n).r := by
  have hp := (terminal_core B hL hc hx hy).1
  obtain ⟨hU,_,_,_,hf⟩ := B.track
  obtain ⟨hd,he⟩ := (hf x (B.first.ge hx) y (B.second hy)).2.2
  have hh := B.S.read hd le_rfl
  rw [hU,he] at hh
  have ha : (B.S.W n).b (A.act n (disk B.U.b (x,y))) ∈ ball 0 (B.S.W n).r := hp.2
  rw [mem_ball,Prod.dist_eq,hh,Prod.dist_eq] at ha
  exact max_lt_iff.mp (max_lt_iff.mp ha).1

/-- Tracking narrow slices.
Control both coordinate diameters on the prescribed itinerary. -/
theorem short_track (P : Parameters A) (he : 0 < η) (hn : Narrow P.s L) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, (widen R hr).Tracks P.s S ∧ InCores A L n S ∧
        (∀ x ∈ R.I, ∀ z ∈ R.I, dist (coord S.f n x) (coord S.f n z) < η) ∧
        (∀ y ∈ R.J, ∀ v ∈ R.J, dist y v < η) := by
  obtain ⟨r,hr,ht⟩ := Slice.simultaneous_with P.s P.nonempty (covered_core P.nonempty hn)
  obtain ⟨C,ν,hC,_,hw⟩ := Slice.tracked_widths P.s P.nonempty
  let a := min (η/(C+1)) (min r P.r)
  have ha : 0 < a := lt_min (by positivity) (lt_min hr P.radius)
  have hv : C*a < η := by
    have h : a ≤ η/(C+1) := min_le_left _ _
    have h' := (le_div_iff₀' (by positivity : 0 < C+1)).mp h
    linarith
  have ham : a ≤ min r P.r := min_le_right _ _
  refine ⟨a,ha,ham.trans (min_le_right _ _),?_⟩
  intro U hu n R
  obtain ⟨S,t,ht',hU,hW,hg,hf⟩ := ht U hu n (widen R (ham.trans (min_le_left _ _)))
  have hh : R.Tracks P.s S := ⟨hU,hW,t,ht',hf⟩
  have hb := hw a ha U n R S hh
  refine ⟨S,hh,hg,?_,?_⟩
  · intro x hx z hz
    have h := (hb n le_rfl).1 x hx z hz
    simp only [tsub_self,Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
    exact h.trans_lt hv
  intro y hy v hv'
  have h := (hb 0 (Nat.zero_le _)).2 y hy v hv'
  simp only [coord,Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
  exact h.trans_lt hv

/-- Band on a cell.
Identify the starting disk and the three interval data. -/
structure OnCell (U : Passage.Box A) (Q : ArcCell) (c d : ℝ) (B : Band P n l) : Prop where
  chart : B.U = U
  left : B.a = Q.left
  right : B.b = Q.right
  bottom : B.c = c
  top : B.d = d
  stable : B.R.J = Icc c d

/-- Bands with shifted origin.
Use the same margins for every block and each allowed phase. -/
theorem phased_bands (P : Parameters A) (T₀ : ℝ) {η L : ℝ} (he : 0 < η) (hn : Narrow P.s L) :
    ∃ δ r H : ℝ, 0 < δ ∧ 0 < r ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T₀ → ∀ (I : ArcCell) (x y c d l : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ → 2*l ≤ r →
      A.UnstableSegment (arc U x y) I.left I.right → ∀ (K : ℕ)
      (F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l),
      ∀ n : ℕ, ∀ Q ∈ (F.atBlock n).cells,
        ∃ B : Band P (K*n) (l/H), OnCell U Q c d B ∧ Margins B η := by
  obtain ⟨a,ha,ha',ht⟩ := short_track P he hn
  obtain ⟨δ,hδ,hs⟩ := initial_slice P ha
  obtain ⟨H,hH,hw⟩ := cell_width P
  obtain ⟨D,hD,hd⟩ := phase_lower A T₀
  refine ⟨δ,D*a,H/D,hδ,mul_pos hD ha,div_pos hH hD,?_⟩
  intro U hu hL t hτ I x y c d l hcd hx hy hi hj hi' hj' hl hγ K F n Q hq
  obtain ⟨R,hI,hJ,hp,hc⟩ := hs U hu I x y _ hx hy hi hj hi' hj'
  have hsub := ArcCell.closed_subset ((F.atBlock n).sub _ hq)
  have he (z) : R.point z y = arc U x y z := by rw [hp,lifted_arc]
  have hl' := left_mem_Icc.mpr Q.lt.le
  have h₀ : R.point Q.left y ∈ U.core := (he _).symm ▸ hc _ (hsub hl')
  let T : Slice U (K*n) a :=
    ⟨Q.closed,Icc c d,R.point,Q.left,y,hl',hy,h₀,
      fun z hz w hv => R.labels z (hI.ge (hsub hz)) w (hJ.ge hv),by
        intro z hz w hv
        rw [he,he]
        exact phase_cell_arc hγ F hq hD (hd t hτ) hl hz hv,
      fun z hz w hw v hv => R.stable z (hI.ge (hsub hz)) w (hJ.ge hw) v (hJ.ge hv)⟩
  obtain ⟨S,hS',hC,hf,hg⟩ := ht U hu (K*n) T
  have hb := hw I Q _ hγ hsub _ U _ S hS' rfl y hy (fun z _ => he z)
  have hm := unphase_width (t := t) hγ hsub (hd _ (by rwa [abs_neg])) (K*n)
  have hl'' : l/(H/D) ≤ |coord S.f (K*n) Q.right - coord S.f (K*n) Q.left| := by
    rw [div_div_eq_mul_div,div_le_iff₀' hH,mul_comm l]
    exact (mul_le_mul_of_nonneg_left (F.sized n _ hq).1 hD.le).trans (hm.trans hb)
  let B : Band P (K*n) (l/(H/D)) :=
    ⟨U,_,S,hS',Q.left,Q.right,c,d,Q.lt,hcd,rfl,Subset.rfl,hsub.trans hi,hj,hl''⟩
  refine ⟨B,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,hf,hg,fun _ hx _ hy => terminal_core B hL hC hx hy⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (band_terminal_labels B hL hC hu hy).1
  rintro _ ⟨v,hv,rfl⟩
  exact (band_terminal_labels B hL hC hl' hv).2

/-- Bands from the disk.
Put the common phase equal to zero. -/
theorem cell_bands (P : Parameters A) {η L : ℝ} (he : 0 < η) (hn : Narrow P.s L) :
    ∃ δ r H : ℝ, 0 < δ ∧ 0 < r ∧ 0 < H ∧
    ∀ U ∈ P.s, L ≤ U.r → ∀ (I : ArcCell) (x y c d l : ℝ), c < d → x ∈ I.closed → y ∈ Icc c d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x δ → Icc c d ⊆ ball y δ → 2*l ≤ r →
      A.UnstableSegment (arc U x y) I.left I.right → ∀ (K : ℕ)
      (F : ArcPartitions I (fun i => travelled A (arc U x y) I.left (K*i)) l),
      ∀ n : ℕ, ∀ Q ∈ (F.atBlock n).cells,
        ∃ B : Band P (K*n) (l/H), OnCell U Q c d B ∧ Margins B η := by
  obtain ⟨δ,r,H,hδ,hr,hH,h⟩ := phased_bands P 0 he hn
  refine ⟨δ,r,H,hδ,hr,hH,?_⟩
  intro U hu hL I x y c d l hcd hx hy hi hj hi' hj' hl hγ K F
  have ht := h U hu hL 0 (by simp) I x y c d l hcd hx hy hi hj hi' hj' hl hγ K
  rw [show A.act 0 ∘ arc U x y = arc U x y from funext fun z => A.zero _] at ht
  exact ht F

end Flows.Anosov.Records
