import Flows.Billiards3D.Rectangles.SmallReduction

/-! # TileFilled -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K κ a : ℝ}

/-- Lemma 21.4. Use Q7 at the side length for the affine
estimates and at the larger scale for membership in the block.
Both exceptional sets are measured in the original section. -/
theorem Q7In.filled {U : Chart S K} (h : A.Q7In H κ a U 2) (hk : 1 ≤ K) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      ∃ E : Set M, MeasurableSet E ∧
        flat S E ≤ ENNReal.ofReal ((2 + 2*K^a)*e^a) ∧
        ∀ p, cube p e ⊆ U.target → (∃ z ∈ A.Q \ E, U.coord z ∈ cube p e) →
          A.SmallCube H U κ e p ∧
            ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p e → w ∈ A.Q := by
  obtain ⟨hU,h⟩ := h
  obtain ⟨r,hr,h⟩ := h 2 le_rfl
  have hp : 0 < K := zero_lt_one.trans_le hk
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hp))] with e he hs
  change 0 < e at he
  have hke : K*e < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp hs
  have her : e < r := (le_mul_of_one_le_left he.le hk).trans_lt hke
  obtain ⟨E,hE,hm,_,hg⟩ := h e he her
  obtain ⟨F,hF,hn,hb,_⟩ := h (K*e) (mul_pos hp he) hke
  refine ⟨E ∪ F,hE.union hF,?_,?_⟩
  · refine (measure_union_le E F).trans ((add_le_add hm hn).trans ?_)
    rw [Real.mul_rpow hp.le he.le,add_mul,mul_assoc,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rintro p ht ⟨z,⟨hz,hz'⟩,hc⟩
  refine ⟨hg p ⟨z,⟨hz,fun h' => hz' (.inl h')⟩,hc⟩,?_⟩
  intro w hw hw' hwc
  have hz₀ := A.inside hz
  have hzw := (U.bound _ ⟨hU hz,regular_subset S hz₀⟩ _
    ⟨hw.2,regular_subset S hw.1⟩).2
  apply (hb z ⟨hz₀,hU hz⟩ w hw (fun h' => hz' (.inr h')) (fun h' => hw' (.inr h')) ?_).mp hz
  exact hzw.trans ((mul_le_mul_of_nonneg_left (cube_bound he.le hc hwc) hp.le).trans
    (le_of_eq (by ring)))

/-- Lemma 21.4. Use Q7 at the side length for the affine
estimates and at the larger scale for membership in the block.
Both exceptional sets are measured in the original section. -/
theorem Q7.filled (h : A.Q7 H κ a K 2) (hk : 1 ≤ K) :
    ∃ U : Chart S K, A.Q ⊆ U.domain ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      ∃ E : Set M, MeasurableSet E ∧
        flat S E ≤ ENNReal.ofReal ((2 + 2*K^a)*e^a) ∧
        ∀ p, cube p e ⊆ U.target → (∃ z ∈ A.Q \ E, U.coord z ∈ cube p e) →
          A.SmallCube H U κ e p ∧
            ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p e → w ∈ A.Q := by
  obtain ⟨U,h⟩ := h
  exact ⟨U,h.1,Q7In.filled (U := U) h hk⟩

end Flows.Billiards3D.Section.Block
