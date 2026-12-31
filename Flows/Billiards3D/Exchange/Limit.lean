import Flows.Billiards3D.Exchange.Canonical

/-! # The limiting positions retain the collision law and clearance -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}

/-- A converging sequence of lifted trajectories. -/
structure Converges (a : ℕ → Orbit T) (x : Positions) (z : Word T) : Prop where
  position : ∀ i : ℤ, Tendsto (fun n => (a n).q i) atTop (𝓝 (x i))
  label : ∀ i : ℤ, ∀ᶠ n in atTop, (a n).ball i = z i

/-- Orbit length. -/
theorem orbit_length (w : Orbit T) (i : ℤ) : length w.q i = w.length i := by
  rw [length,w.flight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (w.length_pos _),w.v_unit,mul_one]

/-- Orbit velocity. -/
theorem orbit_velocity (w : Orbit T) (i : ℤ) : velocity w.q i = w.v i := by
  change (length w.q i)⁻¹ • (w.q (i+1)-w.q i) = w.v i
  rw [orbit_length,w.flight,add_sub_cancel_left,inv_smul_smul₀ (w.length_pos _).ne']

namespace Converges

/-- Sphere. -/
theorem sphere (h : Converges a x z) (i : ℤ) :
    ‖x i - T.ctr (z i).1 (z i).2‖ = T.radius (z i).1 := by
  have ht := ((h.position i).sub (tendsto_const_nhds
    (x := T.ctr (z i).1 (z i).2))).norm
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [h.label i] with n hn
  change T.radius (z i).1 = ‖(a n).q i - T.ctr (z i).1 (z i).2‖
  rw [← hn]
  exact ((a n).sphere i).symm

/-- Time. -/
theorem time (h : Converges a x z) (i : ℤ) :
    Tendsto (fun n => (a n).length i) atTop (𝓝 (length x i)) := by
  have ht := ((h.position (i+1)).sub (h.position i)).norm
  exact ht.congr (fun n => orbit_length (a n) i)

/-- Positive. -/
theorem positive (h : Converges a x z) (i : ℤ) : 0 < length x i := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  refine hd.1.trans_le (ge_of_tendsto' (h.time i) (fun n => ?_))
  exact hd.le_tau1 (Table.MPos_subset_M ((a n).outgoing i)) ((a n).hit i)

/-- Direction. -/
theorem direction (h : Converges a x z) (i : ℤ) :
    Tendsto (fun n => (a n).v i) atTop (𝓝 (velocity x i)) := by
  have ht := (h.position (i+1)).sub (h.position i)
  exact ((ht.norm.inv₀ (h.positive i).ne').smul ht).congr (fun n => orbit_velocity (a n) i)

/-- Normal. -/
theorem normal (h : Converges a x z) (i : ℤ) :
    Tendsto (fun n => (a n).normal i) atTop (𝓝 (T.nrm (x i))) := by
  rw [Table.nrm_eq (h.sphere i)]
  refine (tendsto_const_nhds.smul ((h.position i).sub tendsto_const_nhds)).congr' ?_
  filter_upwards [h.label i] with n hn
  rw [Orbit.normal,Orbit.radius,Orbit.radial,hn]

/-- Cosine. -/
theorem cosine (h : Converges a x z) (i : ℤ) :
    Tendsto (fun n => (a n).cosine i) atTop (𝓝 ⟪velocity x i,T.nrm (x i)⟫) :=
  (h.direction i).inner (h.normal i)

/-- The specular identity passes to the limit at each fixed index. -/
theorem reflection (h : Converges a x z) (i : ℤ) :
    velocity x (i+1) = velocity x i -
      (2*⟪velocity x i,T.nrm (x (i+1))⟫) • T.nrm (x (i+1)) := by
  have ht := (h.direction i).inner (𝕜 := ℝ) (h.normal (i+1))
  apply tendsto_nhds_unique (h.direction (i+1))
  exact ((h.direction i).sub ((ht.const_mul 2).smul (h.normal (i+1)))).congr
    (fun n => ((a n).incoming i).symm)

end Converges
end Flows.Billiards3D.Section.Polygon
end

/- The singular sets stay away from the limiting orbit. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Converges

variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
    {β e r : ℝ} {i : ℤ}

/-- Closed clearance bound at equal fractions of one flight. -/
theorem far (h : Converges a x z) (hf : ∀ n, (a n).Far i r) : Far T z x i r := by
  intro k h₁ h₂ s hs
  let f := s / length x i
  have hp : f ∈ Icc 0 1 :=
    ⟨div_nonneg hs.1 (h.positive i).le,(div_le_one (h.positive i)).mpr hs.2⟩
  have hv := ((h.position i).add (((h.time i).const_mul f).smul (h.direction i)))
  rw [show f*length x i = s by exact div_mul_cancel₀ _ (h.positive i).ne'] at hv
  apply ge_of_tendsto ((hv.sub (tendsto_const_nhds (x := T.ctr k.1 k.2))).norm)
  filter_upwards [h.label i,h.label (i+1)] with n hn hm
  rw [← hn] at h₁
  rw [← hm] at h₂
  exact hf n k h₁ h₂ _ ⟨mul_nonneg hp.1 ((a n).length_pos _).le,
    mul_le_of_le_one_left ((a n).length_pos _).le hp.2⟩

/-- Out. -/
theorem out (h : Converges a x z) (hc : ∀ n, Protected (a n) β e) (i : ℤ) :
    e*scale β i ≤ ⟪velocity x i,T.nrm (x i)⟫ :=
  ge_of_tendsto' (h.cosine i) (fun n => (hc n).cosine i)

/-- Incoming. -/
theorem incoming (h : Converges a x z) (hc : ∀ n, Protected (a n) β e) (i : ℤ) :
    ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ -(e*scale β (i+1)) := by
  refine le_of_tendsto' ((h.direction i).inner (h.normal (i+1))) (fun n => ?_)
  rw [(a n).incoming_cosine]
  exact neg_le_neg ((hc n).cosine _)

/-- Bounce. -/
theorem bounce (h : Converges a x z) (hc : ∀ n, Protected (a n) β e) (i : ℤ) :
    Bounce T z x i (e*scale β i) := by
  refine ⟨h.sphere i,h.out hc i,?_,?_⟩
  · simpa only [sub_add_cancel] using h.incoming hc (i-1)
  simpa only [sub_add_cancel] using h.reflection (i-1)

/-- Each limiting flight is transverse with no intervening contact. -/
theorem transverse (h : Converges a x z) (he : 0 < e)
    (hc : ∀ n, Protected (a n) β e) (i : ℤ) : Transverse T z x i := by
  have hp := mul_pos he (scale_pos β i)
  refine ⟨h.positive i,h.sphere i,?_,h.sphere _,?_,_,hp,h.far (fun n => (hc n).outgoing i)⟩
  · rw [Table.inner_eq_nrm (h.sphere i)]
    exact mul_pos (T.radius_pos _) (hp.trans_le (h.out hc i))
  rw [Table.inner_eq_nrm (h.sphere (i+1))]
  exact mul_neg_of_pos_of_neg (T.radius_pos _) ((h.incoming hc i).trans_lt
    (neg_neg_of_pos (mul_pos he (scale_pos β _))))

/-- Bilateral regularity of the limit, including its lifted word. -/
theorem orbit (h : Converges a x z) (he : 0 < e) (hc : ∀ n, Protected (a n) β e) :
    ∃ w : Orbit T, w.ball = z ∧ w.q = x ∧ w.v = velocity x := by
  have hm : Interior none 0 := fun _ hn => by cases hn
  have hs := segment hm (fun j _ => h.transverse he hc j)
    (fun j _ => ⟨_,h.bounce hc j⟩)
  obtain ⟨w,hw⟩ := hs.bilateral
  rw [← hw] at hs
  have hq (i : ℤ) : w.col i = state x i := by
    rw [hw,states_eq T x (show Leg none i by simp [Leg,Inside])]
  exact ⟨w,hs.word,funext (fun i => congrArg Prod.fst (hq i)),
    funext (fun i => congrArg Prod.snd (hq i))⟩

end Flows.Billiards3D.Section.Polygon.Converges
end

/- Closure of the canonical words in the product topology. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {a : ℕ → Orbit T} {z w : Orbit T}
    {β : ℝ} {n₀ N : ℕ}

/-- Every finite test passes to a regular orbit of the limiting word. -/
theorem Canonical.of_labels (ha : ∀ n, Canonical z β n₀ N (a n))
    (h : ∀ i, ∀ᶠ n in atTop, (a n).ball i = w.ball i) :
    Canonical z β n₀ N w := by
  constructor
  · intro i hi
    obtain ⟨n,hn⟩ := (h i).exists
    exact hn.symm.trans ((ha n).1 i hi)
  intro m hm i hi u hu
  have he : ∀ᶠ n in atTop, ∀ j ∈ Icc (-(m:ℤ)) (m:ℤ), (a n).ball (i+j) = w.ball (i+j) :=
    (eventually_all_finite (finite_Icc _ _)).mpr (fun j _ => h (i+j))
  obtain ⟨n,hn⟩ := he.exists
  have hf : Agree ((a n).shift i) (w.shift i) (Icc (-(m:ℤ)) m) :=
    Polygon.literal_agreement hn
  exact (ha n).2 m hm i hi u (hf.trans hu)

/-- Subsequence convergence in the itinerary and the lifted positions. -/
theorem canonical_limit (hT : T.FiniteHorizon) (hb : 0 ≤ β)
    (ha : ∀ n, Canonical z β n₀ N (a n)) :
    ∃ (w : Orbit T) (φ : ℕ → ℕ), Canonical z β n₀ N w ∧ StrictMono φ ∧
      (∀ i, ∀ᶠ n in atTop, (a (φ n)).ball i = w.ball i) ∧
      ∀ i, Tendsto (fun n => (a (φ n)).q i) atTop (𝓝 (w.q i)) := by
  obtain ⟨x,φ,hφ,hx⟩ := canonical_subseq hT ha
  obtain ⟨b,hb'⟩ := labels (a := a ∘ φ) hx
  have ht : Polygon.Converges (a ∘ φ) x b := ⟨hx,hb'⟩
  obtain ⟨w,hw,hq,_⟩ := ht.orbit (exp_pos (-β*(n₀+1)))
    (fun n => (ha (φ n)).2.clearance hb)
  have hl : ∀ i, ∀ᶠ n in atTop, (a (φ n)).ball i = w.ball i := by rw [hw]; exact hb'
  exact ⟨w,φ,Canonical.of_labels (a := a ∘ φ) (fun n => ha (φ n)) hl,hφ,hl,by rw [hq]; exact hx⟩

/-- The canonical bilateral itineraries of the tested cylinder. -/
def words (z : Orbit T) (β : ℝ) (n₀ N : ℕ) : Set (Polygon.Word T) :=
  {b | ∃ w : Orbit T, Canonical z β n₀ N w ∧ w.ball = b}

/-- Compactness of the canonical bilateral itineraries. -/
theorem compact_words (hT : T.FiniteHorizon) (z : Orbit T) (hb : 0 ≤ β) (n₀ N : ℕ) :
    IsCompact (words z β n₀ N) := by
  rw [isCompact_iff_isSeqCompact]
  intro b h
  choose a ha he using (show ∀ n, ∃ w : Orbit T,
    Canonical z β n₀ N w ∧ w.ball = b n from h)
  obtain ⟨w,φ,hw,hφ,hl,_⟩ := canonical_limit hT hb ha
  refine ⟨w.ball,⟨w,hw,rfl⟩,φ,hφ,tendsto_pi_nhds.mpr ?_⟩
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl i] with n hn
  change w.ball i = b (φ n) i
  rw [← he,hn]

end Flows.Billiards3D.Section.Orbit
end
