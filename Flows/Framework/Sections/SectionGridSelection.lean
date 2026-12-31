module

public import Flows.Framework.Sections.SectionGridProducts

/-! # Interior cells and the two boundary margins -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set Real MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {e K : ℝ}

/-- The half-open outer grid. -/
def frame (p : Space d) (e : ℝ) := cell p.1 e ×ˢ cell p.2 e

/-- Indices for the outer grid. -/
abbrev Mesh (d : ℕ) := (Fin d → ℤ) × (Fin d → ℤ)

/-- Lower corner of a grid cell. -/
def originAt (e : ℝ) (k : Mesh d) : Space d :=
  (WithLp.toLp 2 (fun i => k.1 i * e), WithLp.toLp 2 (fun i => k.2 i * e))

/-- Measurability, volume and closure bound. -/
theorem frame_measurable (p : Space d) (e : ℝ) : MeasurableSet (frame p e) :=
  (cell_borel p.1 e).prod (cell_borel p.2 e)

/-- Volume of a grid cell. -/
theorem frame_volume (p : Space d) (he : 0 ≤ e) :
    volume.real (frame p e) = e^(2*d) := by
  rw [frame,cells_volume _ _ he he,two_mul,pow_add]

/-- Inclusion in the closed cube. -/
theorem frame_subset (p : Space d) (e : ℝ) : frame p e ⊆ cube p e := by
  intro x hx i
  exact ⟨⟨(hx.1 i).1,(hx.1 i).2.le⟩,⟨(hx.2 i).1,(hx.2 i).2.le⟩⟩

/-- The index is determined by every point, including face points. -/
private theorem index_iff (he : 0 < e) (x : Axis d) (k : Fin d → ℤ) :
    x ∈ cell (fun i => k i * e) e ↔ (fun i => ⌊x i / e⌋) = k := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  change x j ∈ Ico ((k j : ℝ)*e) ((k j : ℝ)*e+e) ↔ ⌊x j / e⌋ = k j
  rw [Int.floor_eq_iff,le_div_iff₀ he,div_lt_iff₀ he,add_mul,one_mul]
  rfl

/-- Characterization of the grid index. -/
private theorem frame_iff (he : 0 < e) (x : Space d) (k : Mesh d) :
    x ∈ frame (originAt e k) e ↔ ((fun i => ⌊x.1 i / e⌋),(fun i => ⌊x.2 i / e⌋)) = k := by
  rw [Prod.ext_iff,← index_iff he x.1,← index_iff he x.2]
  rfl

/-- Coverage of the coordinate space. -/
theorem frame_exists (he : 0 < e) (x : Space d) :
    ∃ k : Mesh d, x ∈ frame (originAt e k) e :=
  ⟨_,(frame_iff he x _).mpr rfl⟩

/-- Disjointness of distinct cells. -/
theorem frame_disjoint (he : 0 < e) :
    Pairwise (fun i j : Mesh d => Disjoint (frame (originAt e i) e) (frame (originAt e j) e)) :=
  fun _ _ hij => disjoint_left.mpr fun _ hx hy =>
    hij (((frame_iff he _ _).mp hx).symm.trans ((frame_iff he _ _).mp hy))

/-- Selected outer cells.
The loss in each cube refers to section measure before normalization.
The total missed measure refers to the normalized block. -/
structure Region.Selection (A : Region S) (U : CoordinatesMap d S K)
    (κ e L δ b ε : ℝ) where
  ι : Type
  [count : Countable ι]
  p : ι → Space d
  disjoint : Pairwise (fun i j => Disjoint (frame (p i) e) (frame (p j) e))
  target : ∀ i, cube (p i) e ⊆ U.target
  small : ∀ i, ∃ f X Y I J, A.Patch U (p i) κ e f X Y I J
  E : Set M
  measurable : MeasurableSet E
  fill : ∀ i, ∀ x ∈ admissible S ∩ U.domain, x ∉ E → U.coord x ∈ cube (p i) e → x ∈ A.Q
  loss : ∀ i, (area S).real (U.onSection (cube (p i) e) ∩ E) ≤ allowance d L K * (δ^d*b^d)
  missed : A.mass {z | ∀ i, U.coord (A.point z) ∉ frame (p i) e} ≤ ENNReal.ofReal ε

attribute [instance] Region.Selection.count

end Flows.Framework.SectionGrid
end

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {d : ℕ} {p x y : Space d} {b s t : ℝ}

/-- Removing a margin at each face.
A negative margin enlarges the frame. -/
def trim (p : Space d) (b t : ℝ) :=
  frame (WithLp.toLp 2 (fun i => p.1 i+t),WithLp.toLp 2 (fun i => p.2 i+t)) (b-2*t)

/-- Strips near all faces.
The first thickness is outside and the second is inside. -/
def rim (p : Space d) (b s t : ℝ) := trim p b (-s) \ trim p b t

/-- Transfer between margins. -/
theorem mem_trim : x ∈ trim p b t ↔ ∀ i,
    x.1 i ∈ Ico (p.1 i+t) (p.1 i+b-t) ∧ x.2 i ∈ Ico (p.2 i+t) (p.2 i+b-t) := by
  change ((∀ i, x.1 i ∈ Ico (p.1 i+t) (p.1 i+t+(b-2*t))) ∧
    (∀ i, x.2 i ∈ Ico (p.2 i+t) (p.2 i+t+(b-2*t)))) ↔ _
  rw [← forall_and]
  exact forall_congr' fun i => by
    rw [show p.1 i+t+(b-2*t) = p.1 i+b-t by ring,
        show p.2 i+t+(b-2*t) = p.2 i+b-t by ring]

/-- Zero margin. -/
@[simp] theorem trim_zero (p : Space d) (b : ℝ) : trim p b 0 = frame p b := by
  ext x
  rw [mem_trim]
  simp only [add_zero,sub_zero,forall_and]
  rfl

/-- Effect of a small displacement. -/
theorem trim_transfer (hx : x ∈ trim p b s) (h : dist x y ≤ s-t) : y ∈ trim p b t := by
  rw [Prod.dist_eq,max_le_iff] at h
  apply mem_trim.mpr
  intro i
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_trim.mp hx i
  have hu := (PiLp.dist_apply_le x.1 y.1 i).trans h.1
  have hv := (PiLp.dist_apply_le x.2 y.2 i).trans h.2
  rw [Real.dist_eq,abs_le] at hu hv
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Nested margins. -/
theorem trim_mono (h : t ≤ s) : trim p b s ⊆ trim p b t :=
  fun x hx => trim_transfer hx ((dist_self x).trans_le (sub_nonneg.mpr h))

/-- Finite volume of a cell. -/
theorem frame_finite (p : Space d) (b : ℝ) : volume (frame p b) ≠ ∞ := by
  rw [frame,Measure.volume_eq_prod,Measure.prod_prod,cell_volume,cell_volume]
  finiteness

/-- Measurability of the face strips. -/
theorem rim_measurable (p : Space d) (b s t : ℝ) : MeasurableSet (rim p b s t) :=
  MeasurableSet.diff (frame_measurable _ _) (frame_measurable _ _)

/-- Finite volume of the strips. -/
theorem rim_finite (p : Space d) (b s t : ℝ) : volume (rim p b s t) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset (frame_finite _ _)

/-- Power loss in the side length. -/
theorem rim_power {x y : ℝ} (n : ℕ) (hb : 0 < b) (hx : b ≤ x) (hu : x ≤ 2*b)
    (hy : 0 ≤ y) (hl : y ≤ x) :
    x^n - y^n ≤ n * 2^n * ((x-y)/b) * b^n := by
  have hp := hb.trans_le hx
  have he : -2 ≤ (y-x)/x := (le_div_iff₀ hp).mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_right (one_add_mul_le_pow he n) (pow_nonneg hp.le n)
  rw [show 1+(y-x)/x = y/x by field_simp; ring,div_pow,
    div_mul_cancel₀ _ (by positivity)] at hh
  rw [show (y-x)/x = -((x-y)/x) by ring] at hh
  calc
    x^n - y^n ≤ n * ((x-y)/x) * x^n := by linarith
    _ ≤ n * ((x-y)/b) * (2*b)^n := by
      have := sub_nonneg.mpr hl
      gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Uniform relative volume of the boundary strips. -/
theorem rim_volume (p : Space d) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 2*s ≤ b) (ht' : 2*t ≤ b) :
    volume.real (rim p b s t) ≤
      (4*d*2^(2*d)) * ((s+t)/b) * b^(2*d) := by
  rw [rim,measureReal_sdiff (trim_mono (by linarith : -s ≤ t)) (frame_measurable _ _)
      (frame_finite _ _),trim,trim,frame_volume _ (by linarith),frame_volume _ (by linarith)]
  refine (rim_power (2*d) hb (by linarith) (by linarith) (by linarith) (by linarith)).trans_eq ?_
  push_cast
  ring

end Flows.Framework.SectionGrid
end

open Set
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {f : Affine d K} {p q x y : Space d} {e b w a : ℝ}

/-- A product kept inside one outer cube.
In affine coordinates the doubled product still leaves the
width of one product at every face of the original cube. -/
def Fits (f : Affine d K) (p : Space d) (e b : ℝ) (q : Space d) :=
  f.coord ⁻¹' trim q b (-(b/2)) ⊆ trim p e b

/-- Width removed from the outer cube. -/
def border (d : ℕ) (K b : ℝ) := (2*K*d+1)*b

/-- The doubled frame in the two coordinate spaces. -/
theorem doubled (q : Space d) (b : ℝ) :
    trim q b (-(b/2)) = doubleCell q.1 b ×ˢ doubleCell q.2 b := by
  unfold trim frame doubleCell
  rw [show b - 2 * (-(b/2)) = 2*b by ring]
  simp only [sub_eq_add_neg]

/-- Containment in the outer cube. -/
theorem Fits.cube_subset (h : Fits f p e b q) (hb : 0 ≤ b) :
    f.coord ⁻¹' (doubleCell q.1 b ×ˢ doubleCell q.2 b) ⊆ cube p e := by
  rw [← doubled]
  refine (Subset.trans h ?_)
  exact (trim_mono (p := p) (b := e) hb).trans (by rw [trim_zero]; exact frame_subset _ _)

/-- The approximate coordinate of a retained point.
Its original coordinate belongs to the outer frame with margin b. -/
theorem Fits.inside (h : Fits f p e b q) (hy : y ∈ frame q b)
    (hxy : dist (f.coord x) y ≤ b/2) : x ∈ trim p e b := by
  apply h
  rw [← trim_zero] at hy
  exact trim_transfer hy (by rw [dist_comm,zero_sub,neg_neg]; exact hxy)

/-- Every point away from the outer faces is covered.
Only the affine linear bound and the error at that point enter. -/
theorem fits_of_trim (hk : 0 < K) (hb : 0 < b) (hx : x ∈ trim p e (border d K b))
    (hy : y ∈ frame q b) (hxy : dist (f.coord x) y ≤ b/2) : Fits f p e b q := by
  have hmem : f.coord x ∈ trim q b (-(b/2)) := by
    rw [← trim_zero] at hy
    exact trim_transfer hy (by rw [dist_comm,zero_sub,neg_neg]; exact hxy)
  intro z hz
  rw [mem_preimage,doubled] at hz
  rw [doubled] at hmem
  have hd : dist (f.coord x) (f.coord z) ≤ d*(2*b) := by
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨cell_diameter (by positivity) hmem.1 hz.1,cell_diameter (by positivity) hmem.2 hz.2⟩
  have hi : dist x z ≤ K * dist (f.coord x) (f.coord z) := by
    rw [dist_eq_norm,dist_eq_norm,Affine.coord,Affine.coord,← map_sub,sub_sub_sub_cancel_right]
    exact f.lower _
  refine trim_transfer hx (hi.trans ?_)
  exact (mul_le_mul_of_nonneg_left hd hk.le).trans_eq (by unfold border; ring)

/-- Detection of a boundary strip.
Compare two approximate readings with the corresponding exact
coordinates in one affine chart. -/
theorem near_rim {u v : Space d} (hx : x ∈ frame q b)
    (hy : y ∉ frame q b) (hu : dist u x ≤ a) (hv : dist v y ≤ a)
    (huv : dist u v ≤ w) : u ∈ rim q b a (w+a) := by
  rw [← trim_zero] at hx hy
  refine ⟨trim_transfer hx (by rw [dist_comm,zero_sub,neg_neg]; exact hu),fun ht => ?_⟩
  exact hy (trim_transfer ht ((dist_triangle _ v _).trans
    (by rw [sub_zero]; exact add_le_add huv hv)))

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d} {κ e L δ b ε : ℝ}

/-- One choice of measurable readings per outer cube. -/
structure Region.Readings (A : Region S) (U : CoordinatesMap d S K) (p : Space d) (κ e : ℝ) where
  f : Affine d K
  X : A.I → Axis d
  Y : A.J → Axis d
  I : Set A.I
  J : Set A.J
  valid : A.Patch U p κ e f X Y I J

namespace Region.Selection

variable (B : A.Selection U κ e L δ b ε)

/-- Choice of readings on a selected cell. -/
def readings (i : B.ι) : A.Readings U (B.p i) κ e := Classical.choice (by
  obtain ⟨f,X,Y,I,J,h⟩ := B.small i
  exact ⟨⟨f,X,Y,I,J,h⟩⟩)

/-- Indices and the two restrictions.
Each outer cube uses one fixed choice on its whole lattice. -/
abbrev Key := {k : B.ι × Mesh d //
  Fits (B.readings k.1).f (B.p k.1) e b (originAt b k.2)}

/-- Retained future labels. -/
def first (k : B.Key) := portion (B.readings k.val.1).I (B.readings k.val.1).X (originAt b k.val.2).1 b
/-- Retained past labels. -/
def second (k : B.Key) := portion (B.readings k.val.1).J (B.readings k.val.1).Y (originAt b k.val.2).2 b
/-- The retained product. -/
def product (k : B.Key) := B.first k ×ˢ B.second k

/-- Measurability and coordinate error. -/
theorem measurable_product (k : B.Key) : MeasurableSet (B.product k) := by
  have h := (B.readings k.val.1).valid
  exact (h.fst.inter (h.future (cell_borel _ _))).prod
    (h.snd.inter (h.past (cell_borel _ _)))

/-- Coordinate estimates for a retained pair. -/
theorem reading (k : B.Key) {z : A.I × A.J} (hz : z ∈ B.product k) :
    let R := B.readings k.val.1
    (R.X z.1,R.Y z.2) ∈ frame (originAt b k.val.2) b ∧
    A.point z ∈ U.domain ∧ dist (R.f.coord (U.coord (A.point z))) (R.X z.1,R.Y z.2) ≤
      2*K*e^(1+κ) := by
  exact ⟨⟨hz.1.2,hz.2.2⟩,(B.readings k.val.1).valid.coordinates _ hz.1.1 _ hz.2.1⟩

/-- Containment in the selected cell. -/
theorem inside (ha : 2*K*e^(1+κ) ≤ b/2) (k : B.Key)
    {z : A.I × A.J} (hz : z ∈ B.product k) :
    U.coord (A.point z) ∈ trim (B.p k.val.1) e b := by
  obtain ⟨hs,_,ht⟩ := B.reading k hz
  exact k.property.inside hs (ht.trans ha)

/-- Different retained products are disjoint. -/
theorem disjoint_products (hb : 0 < b) (ha : 2*K*e^(1+κ) ≤ b/2) :
    Pairwise (fun k k' : B.Key => Disjoint (B.product k) (B.product k')) := by
  intro k k' hne
  apply disjoint_left.mpr
  intro x hx hx'
  have hm (i : B.Key) (hi : x ∈ B.product i) :
      U.coord (A.point x) ∈ frame (B.p i.val.1) e := by
    rw [← trim_zero]
    exact trim_mono hb.le (B.inside ha i hi)
  have he : k.val.1 = k'.val.1 := by
    by_contra h
    exact disjoint_left.mp (B.disjoint h) (hm k hx) (hm k' hx')
  have ht := (B.reading k hx).1
  rw [he] at ht
  have hu : k.val.2 = k'.val.2 := by
    by_contra h
    exact disjoint_left.mp (frame_disjoint hb h) ht (B.reading k' hx').1
  exact hne (Subtype.ext (Prod.ext he hu))

/-- Estimates on every retained product. -/
theorem retained [IsFiniteMeasure (area S)] {H : A.I × A.J → ℝ} {C : ℝ}
    (hS : admissible S ⊆ carrier S) (hd : 0 < d) (hv : U.Density L) (hL : 0 < L)
    (hq : A.Density H C) (hC : 1 ≤ C) (hδ : 0 < δ) (hb : δ/(200*d) ≤ b)
    (he : d*b ≤ e) (hε : 2*K*e^(1+κ) ≤ δ/(800*d)) (hr : ∀ᵐ x ∂area S, x ∈ admissible S)
    (k : B.Key) :
    let l := massLower d L K
    let r := massUpper d L K
    let R := B.readings k.val.1
    let q := originAt b k.val.2
    (area S).real (A.point '' B.product k) ∈ Icc (l*b^(2*d)) (r*b^(2*d)) ∧
      A.ProductCell U κ e b δ (l/r/C^2) (r/l*C^2) R.X R.Y q.1 q.2 (B.first k) (B.second k) := by
  have hb' : 0 ≤ b := le_trans (by positivity) hb
  exact (B.readings k.val.1).valid.retained hS hd hv hL hq hC hδ hb he hε (B.loss _)
    (k.property.cube_subset hb') (B.target _) hr (B.fill _)

end Region.Selection
end Flows.Framework.SectionGrid
end
