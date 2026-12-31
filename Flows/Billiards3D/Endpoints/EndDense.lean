import Flows.Billiards3D.Endpoints.RayFlux

/-! # Approximation of every finite itinerary by regular trajectories -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Positive area of every relative neighborhood. -/
theorem sphere_patch {c : E3} {r : ℝ} {s : Set E3}
    (hr : 0 < r) (hq : q ∈ Metric.sphere c r) (hs : s ∈ 𝓝[Metric.sphere c r] q) :
    0 < sphereArea c r s := by
  obtain ⟨U,hU,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨V,hV,ho,hq'⟩ := mem_nhds_iff.mp hU
  have hb : atWall c r '' (Metric.sphere 0 1 ∩ atWall c r ⁻¹' V) ⊆ s := by
    rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩
    refine h ⟨hV hv',?_⟩
    rw [Metric.mem_sphere,dist_eq_norm,atWall,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp hv,mul_one]
  have hw : wallNormal c r q ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,wallNormal,norm_smul,← dist_eq_norm,Metric.mem_sphere.mp hq,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have ha : Continuous (atWall c r) := by unfold atWall; fun_prop
  let A := Metric.sphere 0 1 ∩ atWall c r ⁻¹' V
  have hm : MeasurableSet A := Metric.isClosed_sphere.measurableSet.inter
    (ho.measurableSet.preimage ha.measurable)
  have hi : Function.Injective (atWall c r) := Function.LeftInverse.injective (normal_atWall hr)
  apply lt_of_lt_of_le _ (measure_mono hb)
  rw [sphereArea,smul_apply,smul_eq_mul]
  change 0 < ENNReal.ofReal (r^2) * (Billiard3D.area.map (atWall c r)) (atWall c r '' A)
  rw [Measure.map_apply ha.measurable
    (hm.image_of_continuousOn_injOn ha.continuousOn hi.injOn),Set.preimage_image_eq _ hi,
    Billiard3D.area,Measure.map_apply measurable_subtype_coe hm]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' (ne_of_gt ?_)
  have he : (Subtype.val : Metric.sphere (0:E3) 1 → E3) ⁻¹' A =
      (atWall c r ∘ Subtype.val) ⁻¹' V := by
    ext y
    exact ⟨fun h => h.2,fun h => ⟨y.property,h⟩⟩
  rw [he]
  exact (ho.preimage (ha.comp continuous_subtype_val)).measure_pos _
    ⟨⟨_,hw⟩,by rw [mem_preimage,Function.comp_apply,Subtype.coe_mk,atWall_normal hr]; exact hq'⟩

/-- Bilateral approximation in the same prescribed lift.
Each neighborhood in the full finite chart contains a point of
a regular trajectory. The finite itinerary is unchanged. -/
theorem passage_dense (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    x ∈ closure {u | ∃ w, Matches z n w ∧ w.col (-(n:ℤ)) = u} := by
  obtain ⟨V,_,hc,hv⟩ := ends_inverse hT z hn
  have hy : ends T n x ∈ endRange z n := ⟨x,hx,rfl⟩
  have hs := ends_walls hT hx
  refine mem_closure_iff_nhds.mpr ?_
  intro U hU
  have hV : V ⁻¹' U ∈ 𝓝[endRange z n] (ends T n x) :=
    (hc _ hy).preimage_mem_nhdsWithin (by rw [hv _ hx]; exact hU)
  have hh : V ⁻¹' U ∩ endRange z n ∈ 𝓝[walls z n] (ends T n x) := by
    obtain ⟨A,hA,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hA) (endRange_open hT hn hy))
      (fun _ hy => ⟨h hy,hy.2⟩)
  obtain ⟨s,hs',t,ht',h⟩ := mem_nhdsWithin_prod_iff.mp hh
  have hp : 0 < endArea z n (s ×ˢ t) := by
    unfold endArea obstacleArea
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (sphere_patch (T.radius_pos _) hs.1 hs').ne'
      (sphere_patch (T.radius_pos _) hs.2 ht').ne'
  obtain ⟨y,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (endRange_ae hT hn (realized_measurable hT) (ae_orbit hT) z))
  obtain ⟨hu,hr⟩ := h h₁
  obtain ⟨w,hw,rfl⟩ := h₂.mp hr
  have ht := hw.segment.record_eq hT (inside_right n)
  rw [record_end] at ht
  have he := hv _ hw.segment.passage_mem
  rw [ends,ht] at he
  exact ⟨_,hu,w,hw,he.symm⟩
variable {a : ℕ → Orbit T} {p : States} {i : ℤ}

/-- Approximation along a fixed finite itinerary.
The trajectory at every stage uses the same prescribed lifted
labels. The limiting states on the interval are strictly outgoing. -/
structure Approx (a : ℕ → Orbit T) (z : Word T) (n : ℕ) (p : States) : Prop where
  same : ∀ j, Matches z n (a j)
  state : ∀ i, Inside (some n) i → Tendsto (fun j => (a j).col i) atTop (𝓝 (p i))
  outgoing : ∀ i, Inside (some n) i → p i ∈ T.MPos

/-- Approximation at each prescribed collision. -/
theorem Segment.approx (hT : T.FiniteHorizon) (hn : 0 < n) (hp : Segment (some n) T z p) :
    ∃ a, Approx a z n p := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (passage_dense hT hn hp.passage_mem)
  choose a ha he using (show ∀ j, ∃ w, Matches z n w ∧ w.col (-(n:ℤ)) = f j from hf)
  refine ⟨a,ha,?_,hp.outgoing⟩
  intro i hi
  have h := inside_iff.mp hi
  have hx := passage_shorten hp.passage_mem (by omega : (i+n).toNat ≤ n+n)
  have hs := (passage_open hT hx).2
  have hm : Tendsto f atTop (𝓝[T.MPos] (p (-(n:ℤ)))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun j => ?_⟩
    rw [← he j]
    exact (a j).outgoing _
  have hk : Tendsto (fun j => record T n (f j) i) atTop (𝓝 (record T n (p (-(n:ℤ))) i)) :=
    hs.tendsto.comp hm
  rw [hp.record_eq hT hi] at hk
  exact hk.congr (fun j => by rw [← he j,(ha j).segment.record_eq hT hi])

/-- One sequence for both time directions. -/
theorem Approx.rev (hT : T.FiniteHorizon) (h : Approx a z n p) :
    Approx (fun j => (a j).rev) (fun i => z (-i)) n (fun i => T.star (p (-i))) := by
  have hr {i : ℤ} (hi : Inside (some n) i) : Inside (some n) (-i) := by
    have := inside_iff.mp hi
    exact inside_iff.mpr ⟨by omega,by omega⟩
  refine ⟨?_,?_,fun i hi => Table.star_mem_MPos (h.outgoing _ (hr hi))⟩
  · intro j i hi
    exact ((a j).ball_rev i).trans (h.same j _ (hr hi))
  intro i hi
  have ht := (offset_separation hT).continuousOn_star _
    (Table.MPos_subset_M (h.outgoing _ (hr hi)))
  exact ht.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h.state _ (hr hi),Eventually.of_forall
    fun j => Table.MPos_subset_M ((a j).outgoing _)⟩)

end Flows.Billiards3D.Section.Polygon
