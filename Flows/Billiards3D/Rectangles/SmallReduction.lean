import Flows.Billiards3D.Rectangles.SmallComplete

/-! # SmallReduction -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- Retain the chosen chart in Q7. -/
def Q7In (A : Block S) (H : A.I × A.J → ℝ) (κ a₀ : ℝ) {K : ℝ} (U : Chart S K) (C : ℝ) : Prop :=
  A.Q ⊆ U.domain ∧ ∀ b ≥ C, ∃ e₀ > (0:ℝ), ∀ e : ℝ, 0 < e → e < e₀ →
    ∃ E : Set M, MeasurableSet E ∧ flat S E ≤ ENNReal.ofReal (C * e^a₀) ∧
      (∀ z ∈ regular S ∩ U.domain, ∀ z' ∈ regular S ∩ U.domain, z ∉ E → z' ∉ E →
        dist z z' ≤ b*e → (z ∈ A.Q ↔ z' ∈ A.Q)) ∧
      ∀ p, (∃ z ∈ A.Q \ E, U.coord z ∈ cube p e) →
        A.SmallCube H U κ e p

/-- Forget. -/
theorem Q7In.forget {U : Chart S K} (h : A.Q7In H κ a U C) : A.Q7 H κ a K C :=
  ⟨U,h⟩

/-- Reduce Q7 to the local coordinate and
displacement estimates. The measure bound has constant two for every
fixed membership radius coefficient at least two. The Q5 and Q6 prefactor affects only
the threshold for the side length. -/
theorem from_geometry_in {U : Chart S K} {c : ℝ}
    (hU : A.Q ⊆ U.domain) (hK : 1 ≤ K)
    (h₁ : A.Q1 H C) (h₅ : A.Q5 γ c D) (h₆ : A.Q6 H γ D)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hK' : C*C ≤ K)
    (hc : 0 < c) (hγ : 0 < γ) (ha : a < γ/2) (ha' : a < γ*c/2)
    (hκ : κ < γ*c/2) {R : ℝ} (hR : 2*K ≤ R)
    (hg : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p,
      ∀ z ∈ A.patch U p e,
      (∀ w : regular S, dist (A.point z) w.val ≤ R*e →
        Agree (A.orbitAt z) (orbit S w) (Icc (-(shorter c e:ℤ)) (shorter c e))) →
      A.geometry U κ e p) : A.Q7In H κ a U 2 := by
  refine ⟨hU,?_⟩
  intro b _
  obtain ⟨e₀,h₀,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hg.and ((exceptions h₅ hc hγ hD ha ha' (max b R)).and
      (second_error hc hγ hκ D (zero_le_one.trans hD))))
  refine ⟨e₀,h₀,fun e he hs => ?_⟩
  obtain ⟨hgeo,⟨E,hE,hm,ht,hv⟩,hs'⟩ := h (show e ∈ Ioo 0 e₀ from ⟨he,hs⟩)
  refine ⟨E,hE,hm,?_,?_⟩
  · intro z hz u hu h₁' h₂' hd
    exact hv ⟨z,hz.1⟩ ⟨u,hu.1⟩ h₁' h₂' (hd.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le))
  rintro p ⟨w,⟨hw,hwe⟩,hp⟩
  let z := A.chart.symm ⟨w,hw⟩
  have hz : A.point z = w := congrArg Subtype.val (A.chart.apply_symm_apply _)
  have hz' : z ∈ A.patch U p e := by
    change U.coord (A.point z) ∈ cube p e
    rwa [hz]
  have hn : A.point z ∉ E := hz ▸ hwe
  have ht' := ht ⟨A.point z,A.point_regular z⟩
  have hx (u : regular S) (hd : dist (A.point z) u.val ≤ R*e) :=
    ht' u hn (hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le))
  refine complete_cube hU hK he h₁ h₆ hC hK' hz' (m := shorter c e)
    (fun u hd => hx u (hd.trans (mul_le_mul_of_nonneg_right hR he.le)))
    (hs'.trans (le_mul_of_one_le_left (by positivity) hK)) ?_
  exact hgeo p z hz' hx

/-- Reduce Q7 to the local coordinate and
displacement estimates. The measure bound has constant two for every
fixed membership radius coefficient at least two. The Q5 and Q6 prefactor affects only
the threshold for the side length. -/
theorem from_geometry {U : Chart S K} {c : ℝ}
    (hU : A.Q ⊆ U.domain) (hK : 1 ≤ K)
    (h₁ : A.Q1 H C) (h₅ : A.Q5 γ c D) (h₆ : A.Q6 H γ D)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hK' : C*C ≤ K)
    (hc : 0 < c) (hγ : 0 < γ) (ha : a < γ/2) (ha' : a < γ*c/2)
    (hκ : κ < γ*c/2) {R : ℝ} (hR : 2*K ≤ R)
    (hg : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p,
      ∀ z ∈ A.patch U p e,
      (∀ w : regular S, dist (A.point z) w.val ≤ R*e →
        Agree (A.orbitAt z) (orbit S w) (Icc (-(shorter c e:ℤ)) (shorter c e))) →
      A.geometry U κ e p) : A.Q7 H κ a K 2 :=
  (from_geometry_in hU hK h₁ h₅ h₆ hC hD hK' hc hγ ha ha' hκ hR hg).forget

end Flows.Billiards3D.Section.Block
