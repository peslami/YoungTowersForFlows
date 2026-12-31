import Flows.Billiards3D.Rotation.RotationOrbitAtlasInterior

/-! # A common neighborhood for the earlier sections -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

variable {D : Disk} {U : Bounds} {l : ℝ} {k i : ℕ} {m : StdPair}
    {ψ : E2 → E2} {x y : E2}

/-- Uniform variation at the initial plane.
The margin controls the height throughout the disk, including every tilt. -/
theorem initial_variation (U : Bounds) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
      ∀ {x y : E2}, x ∈ ball D.z D.δ → y ∈ ball D.z D.δ →
      ‖D.pos 0 (x,l)-D.pos 0 (y,l)‖ ≤ B*‖x-y‖ ∧
      ‖D.K 0 (x,l)-D.K 0 (y,l)‖ ≤ B*‖x-y‖ := by
  obtain ⟨C,hC,hb⟩ := Transverse.plane_bounds U.P.sf U.L
  refine ⟨max (1+3*U.L) C,hC.trans (le_max_right _ _),?_⟩
  intro D h l hl x y hx hy
  have ha : ‖l • D.a‖ ≤ D.e := (h.inside (p := (x,l)) hl).le
  have hs := ha.trans (h.aperture.2.trans h.radius.2)
  obtain ⟨_,_,hm⟩ := h.margin
  have ht (u) (hu : u ∈ ball D.z D.δ) : |time D.τ D.z (l • D.a) u| ≤ U.P.sf := by
    rw [← h.params]
    exact (hm u hu _ ha).2.1
  refine ⟨(h.plane_gap hl hx hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  rw [(at_plane (p := (x,l)) h.regular hx hs).2.2.1,
    (at_plane (p := (y,l)) h.regular hy hs).2.2.1]
  exact ((hb D.F h.regular hs ht x hx).2 y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Common regular neighborhoods in terminal coordinates.
At positive depth the exceptional set is null in each fixed terminal chart.
The bound and contraction rate are uniform over all depths and tilts. -/
theorem intermediate_chart (U : Bounds) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
      (∀ x, (x,l) ∈ D.live 1 →
        ∃ V, D.Block U L l 0 id V ∧ x ∈ V ∧ V ⊆ ball D.z D.δ) ∧
      ∀ {k : ℕ} {m : StdPair} {ψ : E2 → E2}, D.Leaf l k U.K U.M U.C m ψ →
      ∀ᵐ x ∂volume, x ∈ m.D → (ψ x,l) ∈ D.live (k+1) →
        ∃ V, D.Block U L l k ψ V ∧ x ∈ V ∧ V ⊆ m.D := by
  obtain ⟨B,hB,hb⟩ := initial_variation U
  obtain ⟨C,hC,hc⟩ := intermediate_bounds U.adm U.nonneg.1
  let L := max B (max (B*U.M) C)
  have hl₀ : B ≤ L := le_max_left _ _
  have hl₁ : B*U.M ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hl₂ : C ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hB.trans hl₀,?_⟩
  intro D h l hl
  have hν := D.P.νs_pos D.P.a_pos
  constructor
  · intro x hx
    obtain ⟨j,z,hz⟩ := h.nearby (k := 0) hl (continuousAt_id (x := x)) hx
    obtain ⟨V,hV,ho,hx'⟩ := _root_.mem_nhds_iff.mp hz
    have hs : V ⊆ ball D.z D.δ := fun _ hv => (hV hv).1.1
    refine ⟨V,⟨ho,fun _ _ => .inl ⟨rfl,rfl⟩,fun _ hv => (hV hv).1,?_,?_⟩,hx',hs⟩
    · intro i hi
      exact ⟨j ⟨i,Nat.lt_succ_of_le hi⟩,z ⟨i,Nat.lt_succ_of_le hi⟩,
        fun _ hv => (hV hv).2 ⟨i,Nat.lt_succ_of_le hi⟩⟩
    intro i hi y hy w hw
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [Nat.sub_self,pow_zero,one_mul]
    have ht := mul_le_mul_of_nonneg_right hl₀ (norm_nonneg (y-w))
    have hg := hb h hl (hs hy) (hs hw)
    exact ⟨hg.1.trans ht,hg.2.trans ht⟩
  intro k m ψ g
  filter_upwards [h.predecessors hl g] with x he
  intro hx ha
  have hf := (g.change.smooth x hx).continuousAt
  obtain ⟨j,z,hz⟩ := h.nearby hl hf ha
  choose m' φ hφ him using he hx
  have hp : ∀ᶠ y in 𝓝 x, ∀ i : Icc 1 k, ψ y ∈ φ i i.property.1 '' (m' i i.property.1).D := by
    apply eventually_all.mpr
    intro i
    exact hf.eventually ((hφ i i.property.1).change.image_open.mem_nhds (him i i.property.1))
  obtain ⟨V,hV,ho,hx'⟩ := _root_.mem_nhds_iff.mp ((g.change.domain.eventually_mem hx).and (hz.and hp))
  have hs : V ⊆ m.D := fun _ hv => (hV hv).1
  have ht (y) (hy : y ∈ V) : (ψ y,l) ∈ D.live (k+1) := (hV hy).2.1.1
  refine ⟨V,⟨ho,fun _ hv => .inr ⟨m,g,hs hv⟩,ht,?_,?_⟩,hx',hs⟩
  · intro i hi
    exact ⟨j ⟨i,Nat.lt_succ_of_le hi⟩,z ⟨i,Nat.lt_succ_of_le hi⟩,
      fun _ hv => (hV hv).2.1.2 ⟨i,Nat.lt_succ_of_le hi⟩⟩
  intro i hi y hy w hw
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · rw [Nat.sub_zero]
    have he := hb h hl (g.mem _ (hs hy)) (g.mem _ (hs hw))
    have hm := mul_le_mul_of_nonneg_left (g.contraction y (hs hy) w (hs hw)) hB
    rw [mul_assoc U.M,← mul_assoc B] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_right hl₁ (by positivity))
    exact ⟨he.1.trans hh,he.2.trans hh⟩
  have hh : ψ '' V ⊆ φ i hi' '' (m' i hi').D := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hV hu).2.2 ⟨i,hi',hi⟩
  have hg := hc h.table h.params g hi' hi (hφ i hi') hs hh
    (fun u hu => h.slice_deriv hl (ht u hu) hi) y hy w hw
  have hm := mul_le_mul_of_nonneg_right hl₂
    (by positivity : 0 ≤ D.P.νs D.P.a^(k-i)*‖y-w‖)
  exact ⟨hg.1.trans hm,hg.2.trans hm⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
