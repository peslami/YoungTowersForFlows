import Flows.Billiards3D.Endpoints.FiniteWindow

/-! # The finite chart centered on the section at the prescribed offset -/

open Set Billiard3D Real MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {z : Word T} {n m k : ℕ} {i : ℤ} {x : E3 × E3}

/-- Recover the initial collision from the centered section.
The velocity is reversed by the collision involution at both ends. -/
def backwards (T : Table) (x : E3 × E3) := T.star (T.F (T.star x))
/-- Start of. -/
def startOf (z : Word T) (n : ℕ) (x : E3 × E3) := (backwards T)^[n] (unroll z x)
/-- Endpoint chart. -/
def endpointChart (z : Word T) (n : ℕ) := ends T n ∘ startOf z n

/-- Back maps. -/
theorem back_maps (hT : T.FiniteHorizon) : MapsTo (backwards T) T.MPos T.MPos :=
  fun _ hx => Table.star_mem_MPos (strict_step hT (Table.star_mem_MPos hx))

/-- Back f. -/
theorem back_F (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) : backwards T (T.F x) = x := by
  rw [backwards,(Table.F_star_F hx (strict_hit hT hx)).2.2,
    Table.star_star (Table.MPos_subset_M hx)]

/-- F back. -/
theorem F_back (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) : T.F (backwards T x) = x := by
  have hs := Table.star_mem_MPos hx
  rw [backwards,(Table.F_star_F hs (strict_hit hT hs)).2.2,Table.star_star (Table.MPos_subset_M hx)]

/-- Continuous back. -/
theorem continuous_back (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) (hc : T.NoTang x) :
    ContinuousWithinAt (backwards T) T.MPos (T.F x) := by
  have hs : ContinuousOn T.star T.MPos :=
    (offset_separation hT).continuousOn_star.mono Table.MPos_subset_M
  have hm : MapsTo T.star T.MPos T.MPos := fun _ hy => Table.star_mem_MPos hy
  have hy := strict_step hT hx
  have he := (strict_open hT (hm hy) (Table.noTang_star_F hx (strict_hit hT hx) hc)).2
  have h₁ : ContinuousWithinAt (T.F ∘ T.star) T.MPos (T.F x) := he.comp (hs _ hy) hm
  have h₂ : MapsTo (T.F ∘ T.star) T.MPos T.MPos := (strict_step hT).comp hm
  exact (hs _ (h₂ hy)).comp h₁ h₂

/-- Back cont iterate. -/
theorem back_cont_iterate (hT : T.FiniteHorizon) (hx : x ∈ passage z i n) :
    (backwards T)^[n] (T.F^[n] x) = x ∧
    ContinuousWithinAt ((backwards T)^[n]) T.MPos (T.F^[n] x) := by
  induction n generalizing i x with
  | zero => exact ⟨rfl,continuousWithinAt_id⟩
  | succ n ih =>
    rw [passage,mem_ofPred_eq] at hx
    obtain ⟨he,hc⟩ := ih hx.2.2.2
    rw [Function.iterate_succ_apply T.F,Function.iterate_succ' (backwards T)]
    refine ⟨by rw [Function.comp_apply,he,back_F hT hx.1],?_⟩
    exact ContinuousWithinAt.comp (by rw [he]; exact continuous_back hT hx.1 hx.2.2.1) hc
      ((back_maps hT).iterate n)

/-- Iterate back. -/
theorem iterate_back (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) (n : ℕ) :
    T.F^[n] ((backwards T)^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',
      F_back hT ((back_maps hT).iterate n hx),ih]

/-- Periodic unroll. -/
theorem periodic_unroll (z : Word T) (x : E3 × E3) : periodic z (unroll z x) = x := by
  have h := lattice_sub 0 (z 0).2
  simp only [zero_sub,lattice_zero] at h
  have he (y : E3 × E3) : tshift (-(z 0).2) (tshift (z 0).2 y) = y := by simp [tshift,h]
  rw [periodic,unroll,he,flow0_flow0,neg_add_cancel,flow0_zero']

/-- Mid sigma. -/
theorem mid_sigma (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) (z : Word T) (n : ℕ) :
    mid z n x ∈ T.Sigma (offset T) :=
  (offset_separation hT).flow0_mem_sigma (offset_lt hT) (Table.MPos_subset_M
    (Table.mem_MPos_tshift.mpr ((strict_step hT).iterate n hx)))

/-- Start mid. -/
theorem start_mid (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    startOf z n (mid z n x) = x := by
  rw [startOf,mid,unroll_periodic]
  exact (back_cont_iterate hT (passage_shorten hx (Nat.le_add_right n n))).1

/-- Strict around. -/
theorem strict_around (hT : T.FiniteHorizon) (hx : x ∈ T.MPos) :
    T.MPos ∈ 𝓝[T.M] x := by
  obtain ⟨_,i,a,hs,hc⟩ := hx
  have h : Continuous (fun y : E3 × E3 => ⟪y.2,y.1-T.ctr i a⟫) := by fun_prop
  have ho := (offset_separation hT).eventually_obs (x := x) hs
  have he := (h.continuousAt (x := x)).eventually_const_lt hc
  filter_upwards [self_mem_nhdsWithin,ho,he.filter_mono nhdsWithin_le_nhds]
    with y hy hs' hc'
  exact ⟨hy.1,i,a,hs',hc'⟩

/-- Unroll tendsto. -/
theorem unroll_tendsto (hT : T.FiniteHorizon) (z : Word T) (hx : unroll z x ∈ T.MPos) :
    Tendsto (unroll z) (𝓝[T.Sigma (offset T)] x) (𝓝[T.MPos] (unroll z x)) := by
  have hc : Continuous (unroll z) := by unfold unroll tshift flow0; fun_prop
  have hm : MapsTo (unroll z) (T.Sigma (offset T)) T.M :=
    fun _ hy => Table.mem_M_tshift.mpr
      (((offset_separation hT).mem_sigma_iff (offset_lt hT)).mp hy)
  exact (hc.continuousWithinAt.tendsto_nhdsWithin hm).mono_right
    (nhdsWithin_le_of_mem (strict_around hT hx))

/-- Mid unroll. -/
theorem mid_unroll (hx : x ∈ T.MPos) (z : Word T) (hT : T.FiniteHorizon) (n : ℕ) :
    unroll z (mid z n x) ∈ T.MPos := by
  rw [mid,unroll_periodic]
  exact (strict_step hT).iterate n hx

/-- Start tendsto. -/
theorem start_tendsto (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    Tendsto (startOf z n) (𝓝[T.Sigma (offset T)] (mid z n x)) (𝓝[T.MPos] x) := by
  have he := unroll_tendsto hT z (mid_unroll (passage_start hx).1 z hT n)
  have hb := back_cont_iterate hT (passage_shorten hx (Nat.le_add_right n n))
  have hh := hb.2.tendsto_nhdsWithin ((back_maps hT).iterate n)
  rw [hb.1] at hh
  have hf : unroll z (mid z n x) = T.F^[n] x := unroll_periodic z _
  rw [hf] at he
  exact hh.comp he

/-- Relative openness on the section at the prescribed offset.
The neighborhood is taken in the entire section, including the
possible grazing states of the ambient section. -/
theorem finiteWindow_open (hT : T.FiniteHorizon) (hx : x ∈ finiteWindow z n) :
    x ∈ T.Sigma (offset T) ∧ finiteWindow z n ∈ 𝓝[T.Sigma (offset T)] x := by
  rw [finiteWindow_eq hT] at hx ⊢
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨mid_sigma hT (passage_start hy).1 z n,?_⟩
  have he := (start_tendsto hT hy).eventually (passage_open hT hy).1
  have hf := unroll_tendsto hT z (mid_unroll (passage_start hy).1 z hT n)
  filter_upwards [he,eventually_mem_of_tendsto_nhdsWithin hf] with v hv hh
  exact ⟨_,hv,by rw [mid,startOf,iterate_back hT hh,periodic_unroll]⟩

/-- Chart mid. -/
theorem chart_mid (hT : T.FiniteHorizon) (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    endpointChart z n (mid z n x) = ends T n x := by
  rw [endpointChart,Function.comp_apply,start_mid hT hx]

/-- Chart continuous. -/
theorem chart_continuous (hT : T.FiniteHorizon) (z : Word T) (n : ℕ) :
    ContinuousOn (endpointChart z n) (finiteWindow z n) := by
  intro x hx
  have hm : finiteWindow z n ⊆ T.Sigma (offset T) := fun _ h => (finiteWindow_open hT h).1
  rw [finiteWindow_eq hT] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  apply ContinuousWithinAt.mono _ hm
  have he : ContinuousWithinAt (ends T n) T.MPos y :=
    continuousWithinAt_fst.prodMk (passage_open hT hy).2.fst
  rw [ContinuousWithinAt,endpointChart,Function.comp_apply,start_mid hT hy]
  exact he.tendsto.comp (start_tendsto hT hy)

/-- The endpoint chart is a continuous bijection. -/
theorem chart_bijective (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    BijOn (endpointChart z n) (finiteWindow z n) (endRange z n) := by
  rw [finiteWindow_eq hT]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(chart_mid hT hx).symm⟩
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [chart_mid hT hx,chart_mid hT hy] at he
    rw [ends_injective hT z hn hx hy he]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,chart_mid hT hx⟩

/-- Chart segment. -/
theorem chart_segment (hT : T.FiniteHorizon) {p : States} (hp : Segment (some n) T z p) :
    endpointChart z n (periodic z (p 0)) = ((p (-(n:ℤ))).1,(p n).1) := by
  have he := chart_mid hT hp.passage_mem
  have hj := hp.record_eq hT (inside_right n)
  rw [record_end] at hj
  rwa [mid,hp.middle hT,ends,hj] at he

/-- Two-sided inverse on each finite window.
Any inverse with the pointwise property of Lemma 263 suffices. -/
theorem chart_inverse (hT : T.FiniteHorizon) (hn : 0 < n)
    {W : E3 × E3 → E3 × E3}
    (hw : ∀ p, Segment (some n) T z p →
      W ((p (-(n:ℤ))).1,(p n).1) = periodic z (p 0)) :
    InvOn W (endpointChart z n) (finiteWindow z n) (endRange z n) := by
  have hi : LeftInvOn W (endpointChart z n) (finiteWindow z n) := by
    rintro _ ⟨p,hp,rfl⟩
    rw [chart_segment hT hp,hw _ hp]
  refine ⟨hi,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (chart_bijective hT z hn).surjOn hy
  rw [hi hx]
end Flows.Billiards3D.Section.Polygon
