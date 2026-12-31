module

public import Flows.Anosov.Arcs.ArcLocalBounds

/-! # Extension of Hölder functions on label rectangles -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {I J : Set ℝ} {α K : ℝ} {f : ℝ × ℝ → ℝ}

/-- Projection onto a compact interval. -/
theorem retract (hc : IsCompact I) (ho : OrdConnected I) (hi : I.Nonempty) :
    ∃ p : ℝ → ℝ, (∀ x, p x ∈ I) ∧ (∀ x ∈ I, p x = x) ∧
      ∀ x y, dist (p x) (p y) ≤ dist x y := by
  have he := eq_Icc_of_connected_compact (show IsConnected I from ⟨hi,ho.isPreconnected⟩) hc
  have hab : sInf I ≤ sSup I := csInf_le_csSup hi hc.bddBelow hc.bddAbove
  refine ⟨fun x => projIcc _ _ hab x,fun x => he.ge (projIcc _ _ hab x).property,?_,?_⟩
  · intro x hx
    exact congrArg Subtype.val (projIcc_of_mem hab (he ▸ hx))
  intro x y
  simpa only [NNReal.coe_one,one_mul] using! (LipschitzWith.projIcc hab).dist_le_mul x y

/-- Extension from the closed disk.
Decrease the exponent to at most one for the framework convention. -/
theorem extend_labels (hi : IsCompact I) (hj : IsCompact J) (hoi : OrdConnected I)
    (hoj : OrdConnected J) (hi' : I.Nonempty) (hj' : J.Nonempty)
    (ha : 0 < α) (hk : 0 ≤ K)
    (hf : ∀ x ∈ I ×ˢ J, ∀ y ∈ I ×ˢ J, |f x - f y| ≤ K * dist x y ^ α) :
    ∃ g L, HolderControl g (min α 1) L ∧ EqOn g f (I ×ˢ J) := by
  obtain ⟨p,hp,hp',hl⟩ := retract hi hoi hi'
  obtain ⟨q,hq,hq',hr⟩ := retract hj hoj hj'
  let u := fun z : ℝ × ℝ => (p z.1,q z.2)
  have hz (z) : u z ∈ I ×ˢ J := ⟨hp _,hq _⟩
  have hd (x y) : dist (u x) (u y) ≤ dist x y := max_le_max (hl _ _) (hr _ _)
  have hb : 0 < min α 1 := lt_min ha zero_lt_one
  obtain ⟨R,hR⟩ := (hi.prod hj).isBounded.exists_pos_norm_le
  have h₁ (x y : ℝ × ℝ) : |f (u x) - f (u y)| ≤ K * dist x y ^ α :=
    (hf _ (hz x) _ (hz y)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hd x y) ha.le) hk)
  let B := |f (u 0)| + K * (R+R)^α + K
  have hR' := hR.1
  have hB : 0 ≤ B := by unfold B; positivity
  have hk' : K ≤ B := le_add_of_nonneg_left (by positivity)
  have h : Bound univ (min α 1) B (f ∘ u) := by
    refine ⟨hB,?_,?_⟩
    · intro x _
      have hs : dist (u x) (u 0) ≤ R+R := (dist_le_norm_add_norm _ _).trans
        (add_le_add (hR.2 _ (hz x)) (hR.2 _ (hz 0)))
      have hh := (hf _ (hz x) _ (hz 0)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hs ha.le) hk)
      simp only [Function.comp_apply]
      unfold B
      linarith only [hh,hk,abs_sub_abs_le_abs_sub (f (u x)) (f (u 0))]
    intro x _ y _ hs
    exact (h₁ x y).trans (mul_le_mul hk'
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hs hb.le (min_le_left _ _))
      (by positivity) hB)
  refine ⟨f ∘ u,2*B,⟨by positivity,?_,?_⟩,?_⟩
  · intro x
    rw [Real.norm_eq_abs]
    exact (h.size x (mem_univ _)).trans (by linarith)
  · intro x y
    rw [Real.norm_eq_abs]
    exact h.global_bound hb x (mem_univ _) y (mem_univ _)
  intro z hz'
  simp [Function.comp_apply,u,hp' _ hz'.1,hq' _ hz'.2]

end Flows.Anosov.Arcs
