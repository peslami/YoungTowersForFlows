module

public import Flows.Framework.Sections.SectionGridSelection

/-! # Total area lost at the faces -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}
    {w a : ℝ} {H : A.I × A.J → ℝ} {C : ℝ}

namespace Region.Selection
variable (B : A.Selection U κ e L δ b ε)

/-- Outer and inner boundary strips in the section. -/
def outside := ⋃ i, U.onSection (rim (B.p i) e 0 (border d K b))

/-- Internal boundary strips. -/
def seam (w : ℝ) := ⋃ k : B.Key, U.onSection ((B.readings k.val.1).f.coord ⁻¹'
  rim (originAt b k.val.2) b (2*K*e^(1+κ)) (K^2*w+2*K*e^(1+κ)))

/-- Covering inside the retained outer cubes.
Only the null sets from choosing the two measurable projections
need to be removed. -/
theorem covered (hS : admissible S ⊆ carrier S) (hK : 1 ≤ K)
    (hb : 0 < b) (ha : 2*K*e^(1+κ) ≤ b/2) :
    ∀ᵐ z ∂A.mass, z ∉ ⋃ k : B.Key, B.product k →
      (∀ i, U.coord (A.point z) ∉ frame (B.p i) e) ∨ A.point z ∈ B.outside := by
  have hall := ae_all_iff.mpr fun i : B.ι => (B.readings i).valid.inside
  filter_upwards [hall] with z hz
  intro hout
  by_cases hh : ∀ i, U.coord (A.point z) ∉ frame (B.p i) e
  · exact .inl hh
  obtain ⟨i,hi⟩ := not_forall.mp hh
  have hmem := not_not.mp hi
  obtain ⟨hx,hy⟩ := hz i (frame_subset _ _ hmem)
  let R := B.readings i
  obtain ⟨hu,he⟩ := R.valid.coordinates _ hx _ hy
  refine .inr (mem_iUnion.mpr ⟨i,⟨hu,hS (A.point_regular z)⟩,?_,?_⟩)
  · simpa using hmem
  intro ht
  obtain ⟨j,hj⟩ := frame_exists hb (R.X z.1,R.Y z.2)
  have hfit := fits_of_trim (zero_lt_one.trans_le hK) hb ht hj (he.trans ha)
  let k : B.Key := ⟨(i,j),hfit⟩
  exact hout (mem_iUnion.mpr ⟨k,⟨hx,hj.1⟩,⟨hy,hj.2⟩⟩)

/-- Proximity to a distinct product.
Different outer frames are separated. In a common outer frame
a coordinate lies near a face of its affine cube. -/
theorem near (hS : admissible S ⊆ carrier S) (hK : 1 ≤ K)
    (hb : 0 < b) (ha : 2*K*e^(1+κ) ≤ b/2) (hw : K*w ≤ b)
    (i j : B.Key) (hne : i ≠ j) (x : A.I × A.J) (hx : x ∈ B.product i)
    (y : A.I × A.J) (hy : y ∈ B.product j) (hd : dist (A.point x) (A.point y) ≤ w) :
    A.point x ∈ B.seam w := by
  have hk := zero_le_one.trans hK
  obtain ⟨hs,h₁,h₂⟩ := B.reading i hx
  obtain ⟨ht,h₃,h₄⟩ := B.reading j hy
  have hpx := And.intro h₁ (hS (A.point_regular x))
  have hpy := And.intro h₃ (hS (A.point_regular y))
  have hh : dist (U.coord (A.point x)) (U.coord (A.point y)) ≤ b :=
    (U.bound _ hpx _ hpy).1.trans ((mul_le_mul_of_nonneg_left hd hk).trans hw)
  have hj : j.val.1 = i.val.1 := by
    by_contra hneq
    have h₁' := trim_mono hb.le (B.inside ha j hy)
    have h₂' := trim_transfer (B.inside ha i hx) (t := 0) (by rwa [sub_zero])
    rw [trim_zero] at h₁' h₂'
    exact disjoint_left.mp (B.disjoint hneq) h₁' h₂'
  rw [hj] at ht h₄
  have hu : i.val.2 ≠ j.val.2 := fun h => hne (Subtype.ext (Prod.ext hj.symm h))
  have hnot := disjoint_left.mp (frame_disjoint hb hu.symm) ht
  have hv := (U.compare hK (B.readings i.val.1).f hpx hpy).1.trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  exact mem_iUnion.mpr ⟨i,hpx,near_rim hs hnot h₂ h₄ hv⟩

end Region.Selection
end Flows.Framework.SectionGrid
end

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {L b s t : ℝ}

/-- Fixed chart estimate on measurable sets.
The chart need only cover those coordinates being measured. -/
theorem CoordinatesMap.Density.upper {W : Set (Space d)} (h : U.Density L)
    [IsFiniteMeasure (area S)] (hl : 0 ≤ L) (hw : MeasurableSet W)
    (hf : volume W ≠ ∞) :
    (area S).real (U.onSection W) ≤ L * volume.real W := by
  have hh := (h (W ∩ U.target) inter_subset_right (hw.inter U.target_open.measurableSet)).2
  have hsub : U.onSection W ⊆ U.onSection (W ∩ U.target) :=
    fun _ hx => ⟨hx.1,hx.2,U.bijection.mapsTo hx.1⟩
  exact (measureReal_mono hsub).trans (hh.trans
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hf) hl))

/-- The affine boundary strips in the section measure. -/
theorem CoordinatesMap.Density.affine_rim (h : U.Density L) [IsFiniteMeasure (area S)]
    (hk : 0 < K) (hl : 0 < L) (f : Affine d K) (p : Space d)
    (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 2*s ≤ b) (ht' : 2*t ≤ b) :
    (area S).real (U.onSection (f.coord ⁻¹' rim p b s t)) ≤
      L * K^(2*d) * (4*d*2^(2*d)) * ((s+t)/b) * b^(2*d) := by
  have hc : Continuous f.coord :=
    f.linear.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  have hu := (f.volume_bounds hk (rim p b s t)).1
  have hf := rim_finite p b s t
  have hm := (rim_measurable p b s t).preimage hc.measurable
  have ht₁ := ENNReal.toReal_mono (by finiteness) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ht₁
  calc
    _ ≤ L * volume.real (f.coord ⁻¹' rim p b s t) :=
      h.upper hl.le hm (ne_top_of_le_ne_top (by finiteness) hu)
    _ ≤ L * (K^(2*d) * volume.real (rim p b s t)) := mul_le_mul_of_nonneg_left ht₁ hl.le
    _ ≤ L * (K^(2*d) * ((4*d*2^(2*d))*((s+t)/b)*b^(2*d))) := by
      gcongr
      exact rim_volume p hb hs ht hs' ht'
    _ = _ := by ring

/-- The boundary of a larger cube relative to the whole frame. -/
theorem CoordinatesMap.Density.rim_fraction (h : U.Density L) [IsFiniteMeasure (area S)]
    (hl : 0 < L) (p : Space d) (hb : 0 < b) (ht : 0 ≤ t) (ht' : 2*t ≤ b)
    (hu : frame p b ⊆ U.target) :
    (area S).real (U.onSection (rim p b 0 t)) ≤
      L^2 * (4*d*2^(2*d)) * (t/b) * (area S).real (U.onSection (frame p b)) := by
  have hv := (h _ hu (frame_measurable _ _)).1
  rw [frame_volume p hb.le] at hv
  have hr := rim_volume p hb (le_refl (0:ℝ)) ht (by linarith) ht'
  rw [zero_add] at hr
  refine (h.upper hl.le (rim_measurable p b 0 t) (rim_finite p b 0 t)).trans
    ((mul_le_mul_of_nonneg_left hr hl.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
  exact le_of_eq (by field_simp)

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K e L : ℝ} {U : CoordinatesMap d S K} {p : Space d}

/-- Diameter of a closed chart cube. -/
theorem cube_dist (he : 0 ≤ e) {x y : Space d} (hx : x ∈ cube p e)
    (hy : y ∈ cube p e) : dist x y ≤ d*e := by
  rw [Prod.dist_eq,max_le_iff]
  constructor <;> apply diameter_of_coordinates he <;> intro i <;> rw [abs_sub_le_iff]
  · constructor <;> linarith only [(hx i).1.1,(hx i).1.2,(hy i).1.1,(hy i).1.2]
  · constructor <;> linarith only [(hx i).2.1,(hx i).2.2,(hy i).2.1,(hy i).2.2]

/-- Measurability of closed cubes. -/
theorem cube_measurable (p : Space d) (e : ℝ) : MeasurableSet (cube p e) := by
  unfold cube
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst |>.measurable measurableSet_Icc).inter
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd |>.measurable measurableSet_Icc)

/-- Discarding the upper faces costs no volume. -/
theorem cube_faces (p : Space d) (e : ℝ) : volume (cube p e \ frame p e) = 0 := by
  let B (x : Axis d) := {y : Axis d | ∀ i, y i ∈ Icc (x i) (x i + e)}
  have h (x : Axis d) : volume (B x) = ENNReal.ofReal e ^ d := by
    unfold B
    rw [label_volume _ fun _ => measurableSet_Icc]
    simp [Real.volume_Icc]
  have he : cube p e = B p.1 ×ˢ B p.2 := by
    ext x
    exact forall_and
  have hf : volume (frame p e) ≠ ∞ := by
    rw [frame,Measure.volume_eq_prod,Measure.prod_prod,cell_volume,cell_volume]
    finiteness
  rw [measure_sdiff (frame_subset p e) (frame_measurable p e).nullMeasurableSet hf,
    he,frame,Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,h,h,cell_volume,
    cell_volume,tsub_self]

namespace CoordinatesMap

/-- Borel domain of a section chart.
The inverse maps the open Euclidean target onto this domain. -/
theorem domain_measurable [BorelSpace M] (hk : 1 ≤ K) :
    MeasurableSet (U.domain ∩ carrier S) := by
  let f := U.bijection.equiv U.coord
  let g := fun y : U.target => (f.symm y).val
  have hg : LipschitzWith ⟨K,zero_le_one.trans hk⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have h (x : U.target) : U.coord (g x) = x := congrArg Subtype.val (f.apply_symm_apply x)
    have hb := (U.bound _ (f.symm y).property _ (f.symm z).property).2
    change dist (g y) (g z) ≤ K*dist (U.coord (g y)) (U.coord (g z)) at hb
    rw [h y,h z] at hb
    exact hb
  have he : Set.range g = U.domain ∩ carrier S := by
    ext x
    refine ⟨?_,fun hx => ⟨f ⟨x,hx⟩,congrArg Subtype.val (f.symm_apply_apply _)⟩⟩
    rintro ⟨y,rfl⟩
    exact (f.symm y).property
  let := U.target_open.locallyCompactSpace
  obtain ⟨V,hV,h⟩ := isSigmaCompact_range hg.continuous
  rw [← he,← h]
  exact MeasurableSet.iUnion fun i => (hV i).measurableSet

/-- Measurable chart readings on the section. -/
theorem readable [BorelSpace M] (hk : 1 ≤ K)
    {B : Set (Space d)} (hb : MeasurableSet B) : MeasurableSet (U.onSection B) := by
  let D := U.domain ∩ carrier S
  let g := fun x : D => U.coord x.val
  have hg : LipschitzWith ⟨K,zero_le_one.trans hk⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => (U.bound x x.property y y.property).1
  have hD : MeasurableSet D := domain_measurable hk
  have ht : U.onSection B = Subtype.val '' (g ⁻¹' B) := by
    ext x
    exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  rw [ht]
  exact (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr (hg.continuous.measurable hb)

/-- Measurable section preimage. -/
theorem onSection_measurable [BorelSpace M] (hk : 1 ≤ K) (_hs : MeasurableSet (carrier S))
    {B : Set (Space d)} (hb : MeasurableSet B) : MeasurableSet (U.onSection B) :=
  readable hk hb

/-- The exceptional measure agrees on half-open and closed cubes. -/
theorem Density.faces [IsFiniteMeasure (area S)] (hu : U.Density L)
    (ht : cube p e ⊆ U.target) (E : Set M) :
    area S (U.onSection (cube p e) ∩ E) = area S (U.onSection (frame p e) ∩ E) := by
  have hh := (hu _ (sdiff_subset.trans ht)
    ((cube_measurable p e).diff (frame_measurable p e))).2
  rw [measureReal_def,measureReal_def,cube_faces,ENNReal.toReal_zero,mul_zero] at hh
  have hz : area S (U.onSection (cube p e \ frame p e)) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hh ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top _ _)
  apply measure_congr
  filter_upwards [show ∀ᵐ x ∂area S, x ∉ U.onSection (cube p e \ frame p e) by
    simpa [ae_iff] using hz] with x hx
  exact ⟨fun h => ⟨⟨h.1.1,Classical.byContradiction fun hn => hx ⟨h.1.1,h.1.2,hn⟩⟩,h.2⟩,
    fun h => ⟨⟨h.1.1,frame_subset p e h.1.2⟩,h.2⟩⟩

end CoordinatesMap

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}
    {w a : ℝ} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Summation over disjoint reference sets.
Only the reference sets need to be disjoint. -/
theorem relative_sum {Z ι : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] [Countable ι] {D : ℝ} {V W : ι → Set Z}
    (hμ : μ univ = 1) (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hm : ∀ i, MeasurableSet (V i)) (hv : ∀ i, μ.real (W i) ≤ D * μ.real (V i)) :
    μ (⋃ i, W i) ≤ ENNReal.ofReal D := by
  have he (i : ι) : μ (W i) ≤ ENNReal.ofReal D * μ (V i) := by
    have h := ENNReal.ofReal_le_ofReal (hv i)
    rwa [ENNReal.ofReal_mul' measureReal_nonneg,ofReal_measureReal,ofReal_measureReal] at h
  refine (measure_iUnion_le W).trans ((tsum_le_tsum he).trans ?_)
  rw [ENNReal.tsum_mul_left,← measure_iUnion hd hm]
  exact mul_le_of_le_one_right' ((measure_mono (subset_univ _)).trans hμ.le)

/-- Coefficients of the two boundary losses. -/
def outerCost (d : ℕ) (K L : ℝ) := L^2 * (4*d*2^(2*d)) * (2*K*d+1)
/-- Coefficient for the interior loss. -/
def innerCost (d : ℕ) (K L : ℝ) :=
  L*K^(2*d) * (4*d*2^(2*d)) * (K^2+2) / massLower d L K

namespace Region.Selection
variable (B : A.Selection U κ e L δ b ε) [IsFiniteMeasure (area S)]

/-- All strips on the outer grid. -/
theorem outside_mass [BorelSpace M] (hμ : area S univ = 1)
    (hK : 1 ≤ K) (hv : U.Density L)
    (hL : 0 < L) (hb : 0 < b) (he : 0 < e) (ht : 2*border d K b ≤ e) :
    area S B.outside ≤ ENNReal.ofReal (outerCost d K L * (b/e)) := by
  let V := fun i => U.onSection (frame (B.p i) e)
  have hdis : Pairwise (fun i j => Disjoint (V i) (V j)) :=
    fun _ _ h => disjoint_left.mpr fun _ hi hj => disjoint_left.mp (B.disjoint h) hi.2 hj.2
  apply relative_sum hμ hdis (fun i => CoordinatesMap.readable hK (frame_measurable _ _))
  intro i
  have hk := zero_lt_one.trans_le hK
  exact (hv.rim_fraction hL (B.p i) he (by unfold border; positivity) ht
    ((frame_subset _ _).trans (B.target i))).trans_eq (by unfold V outerCost border; ring)

/-- All strips on the inner grids.
Use the absolute lower bound for the actual product in each
affine cube to sum the upper bounds for the nearby strips. -/
theorem seam_mass (hμ : area S univ = 1) (hK : 1 ≤ K) (hv : U.Density L)
    (hL : 0 < L) (hb : 0 < b) (he : 0 < e) (hw : 0 < w)
    (ha : 2*K*e^(1+κ) ≤ w) (hs : 2*(K^2+1)*w ≤ b)
    (hl : ∀ k : B.Key, massLower d L K*b^(2*d) ≤ (area S).real (A.point '' B.product k)) :
    area S (B.seam w) ≤ ENNReal.ofReal (innerCost d K L * (w/b)) := by
  have hk := zero_lt_one.trans_le hK
  have h₀ : 0 < massLower d L K := by unfold massLower; positivity
  have h₁ : 2*(K^2*w+2*K*e^(1+κ)) ≤ b := by linarith only [ha,hs]
  have h₂ : 2*(2*K*e^(1+κ)) ≤ b := by linarith only [h₁,show 0 ≤ K^2*w by positivity]
  have hd := B.disjoint_products hb (by linarith only [h₂])
  have hdis : Pairwise (fun i j : B.Key =>
      Disjoint (A.point '' B.product i) (A.point '' B.product j)) := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact disjoint_left.mp (hd h) hx (A.embedded.injective hyx ▸ hy)
  apply relative_sum hμ hdis (fun i => A.embedded.measurableSet_image' (B.measurable_product i))
  intro i
  have hi := hv.affine_rim hk hL (B.readings i.val.1).f (originAt b i.val.2)
    hb (by positivity) (by positivity) h₂ h₁
  refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hl i)
    (show 0 ≤ innerCost d K L * (w/b) by unfold innerCost; positivity)))
  calc
    _ ≤ L*K^(2*d) * (4*d*2^(2*d)) * ((w+(K^2*w+w))/b) * b^(2*d) := by gcongr
    _ = _ := by unfold innerCost; field_simp; ring

end Region.Selection
end Flows.Framework.SectionGrid
end

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}

/-- A disjoint family of retained products.
The exceptional set contains the uncovered part and every point
within the prescribed distance of another product. -/
structure Region.Division (A : Region S) (U : CoordinatesMap d S K) (κ e b δ c D w ε : ℝ) where
  ι : Type
  [count : Countable ι]
  I : ι → Set A.I
  J : ι → Set A.J
  X : ι → A.I → Axis d
  Y : ι → A.J → Axis d
  u : ι → Fin d → ℝ
  v : ι → Fin d → ℝ
  ready : ∀ i, A.ProductCell U κ e b δ c D (X i) (Y i) (u i) (v i) (I i) (J i)
  disjoint : Pairwise (fun i j => Disjoint (I i ×ˢ J i) (I j ×ˢ J j))
  exceptional : Set (A.I × A.J)
  measurable : MeasurableSet exceptional
  cover : ∀ x, x ∉ ⋃ i, I i ×ˢ J i → x ∈ exceptional
  close : ∀ i j, i ≠ j → ∀ x ∈ I i ×ˢ J i, ∀ y ∈ I j ×ˢ J j,
    dist (A.point x) (A.point y) ≤ w → x ∈ exceptional
  mass : A.mass exceptional ≤ ENNReal.ofReal ε

attribute [instance] Region.Division.count

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}
    {w a : ℝ} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Exceptional mass including the two families of strips.
The missed outer frames have already been measured on the normalized block. -/
def Region.loss (A : Region S) (d : ℕ) (K L ε b e w : ℝ) :=
  ε + ((area S).real A.Q)⁻¹ * (outerCost d K L * (b/e) + innerCost d K L * (w/b))

namespace Region.Selection
variable (B : A.Selection U κ e L δ b ε) [IsFiniteMeasure (area S)]

/-- The normalized exceptional mass.
The complement of the retained products includes every point
lost in the choice of measurable projections. -/
theorem exception_bound (hS : admissible S ⊆ carrier S) (hK : 1 ≤ K) (hL : 0 < L)
    (hε : 0 ≤ ε) (hb : 0 < b) (he : 0 < e) (hw : 0 < w)
    (ha : 2*K*e^(1+κ) ≤ b/2)
    (ho : area S B.outside ≤ ENNReal.ofReal (outerCost d K L * (b/e)))
    (hi : area S (B.seam w) ≤ ENNReal.ofReal (innerCost d K L * (w/b))) :
    A.mass ((⋃ k : B.Key, B.product k)ᶜ ∪ A.point ⁻¹' B.seam w) ≤
      ENNReal.ofReal (A.loss d K L ε b e w) := by
  have hk := zero_lt_one.trans_le hK
  have hp : 0 < (area S).real A.Q := ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  have h₁ : 0 ≤ outerCost d K L * (b/e) := by unfold outerCost; positivity
  have h₂ : 0 ≤ innerCost d K L * (w/b) := by unfold innerCost massLower; positivity
  have hh : A.mass (A.point ⁻¹' (B.outside ∪ B.seam w)) ≤
      (area S A.Q)⁻¹ * (ENNReal.ofReal (outerCost d K L * (b/e)) +
        ENNReal.ofReal (innerCost d K L * (w/b))) := by
    rw [A.area_image]
    exact mul_le_mul_right ((measure_mono (image_preimage_subset _ _)).trans
      ((measure_union_le _ _).trans (add_le_add ho hi))) _
  rw [Region.loss,ENNReal.ofReal_add hε (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hp,ofReal_measureReal,ENNReal.ofReal_add h₁ h₂]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add B.missed hh))
  filter_upwards [B.covered hS hK hb ha] with z hz
  rintro (h|h)
  · exact (hz h).imp_right Or.inl
  exact Or.inr (Or.inr h)

include B in
/-- One tiling for both hypotheses at a fixed scale. -/
theorem tiling [BorelSpace M]
    (hμ : area S univ = 1) (hr : ∀ᵐ x ∂area S, x ∈ admissible S)
    (hS : admissible S ⊆ carrier S)
    (hK : 1 ≤ K) (hv : U.Density L) (hL : 0 < L) (hq : A.Density H C) (hC : 1 ≤ C)
    (hd : 0 < d) (hε : 0 ≤ ε) (he : 0 < e) (hb : 0 < b) (hw : 0 < w) (hδ : 0 < δ)
    (h₁ : δ/(200*d) ≤ b) (h₂ : d*b ≤ e) (h₃ : 2*K*e^(1+κ) ≤ δ/(800*d))
    (h₄ : 2*border d K b ≤ e) (h₅ : 2*K*e^(1+κ) ≤ w)
    (h₆ : 2*(K^2+1)*w ≤ b) :
    let c := massLower d L K
    let D := massUpper d L K
    Nonempty (A.Division U κ e b δ (c/D/C^2) (D/c*C^2) w (A.loss d K L ε b e w)) := by
  have ha : 2*K*e^(1+κ) ≤ b/2 := by
    linarith only [h₅,h₆,mul_nonneg (sq_nonneg K) hw.le]
  have hkw : K*w ≤ b := (mul_le_mul_of_nonneg_right
    (show K ≤ 2*(K^2+1) by nlinarith [sq_nonneg (K-1)]) hw.le).trans h₆
  have hh := B.retained hS hd hv hL hq hC hδ h₁ h₂ h₃ hr
  have ho := B.outside_mass hμ hK hv hL hb he h₄
  have hi := B.seam_mass hμ hK hv hL hb he hw h₅ h₆ (fun k => (hh k).1.1)
  let E := (⋃ k : B.Key, B.product k)ᶜ ∪ A.point ⁻¹' B.seam w
  refine ⟨⟨B.Key,B.first,B.second,(fun k => (B.readings k.val.1).X),
    (fun k => (B.readings k.val.1).Y),(fun k => (originAt b k.val.2).1),
    (fun k => (originAt b k.val.2).2),fun k => (hh k).2,B.disjoint_products hb ha,
    toMeasurable A.mass E,measurableSet_toMeasurable _ _,?_,?_,?_⟩⟩
  · exact fun _ h => subset_toMeasurable _ _ (Or.inl h)
  · exact fun i j h x hx y hy hxy =>
      subset_toMeasurable _ _ (Or.inr (B.near hS hK hb ha hkw i j h x hx y hy hxy))
  rw [measure_toMeasurable]
  exact B.exception_bound hS hK hL hε hb he hw ha ho hi

end Region.Selection
end Flows.Framework.SectionGrid
end
