module

public import Flows.Anosov.RelativeMotion.RelativeDirectionLocal

/-! # Uniformity of the coefficient comparison -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {e : ℝ × ℝ} {B η α : ℝ}

/-- Uniform pair estimate.
Use compactness of the product of the two label disks. -/
theorem direction_disk (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hd : ∀ V ∈ s, ∀ p ∈ V.outerBox, DiskAt A η V.b p) (hη : 0 < η) (hη' : η ≤ 1)
    (hU : U ∈ s) (he : Direction e)
    (hB : 0 ≤ B) (hb : ∀ V ∈ s, ∀ z ∈ full V, |A.pull V.b z e| ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ x ∈ full U, ∀ y ∈ full U,
      DirectionStep s U e C α x y := by
  let P := fun C α : ℝ => fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 ∈ full U → p.2 ∈ full U →
    DirectionStep s U e C α p.1 p.2
  have h : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ p ∈ full U ×ˢ full U, P C α p := by
    apply Charts.uniform ((full_compact U).prod (full_compact U))
    · exact fun _ _ h _ _ hf hx hy => (hf hx hy).mono h
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy : x = y
    · subst y
      obtain ⟨C,hC⟩ := close_directions hc hd hη hη' hU hx he hB hb
      exact ⟨C,hC.mono (fun _ h _ _ => h)⟩
    exact ⟨_,separated hU hxy hB (hb _ hU)⟩
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono (fun _ ha x hx y hy => ha (x,y) ⟨hx,hy⟩ hx hy)⟩

/-- Iteration of the comparison.
Halve the remaining error at each step. -/
theorem direction_halve {C : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ V ∈ s, ∀ z ∈ full V, |A.pull V.b z e| ≤ B)
    (hc : ∀ U ∈ s, ∀ x ∈ full U, ∀ y ∈ full U, DirectionStep s U e C α x y) :
    ∀ U ∈ s, ∀ x ∈ full U, ∀ y ∈ full U,
      |A.pull U.b x e - A.pull U.b y e| ≤ 2*C*‖x-y‖^α := by
  have h := Charts.halve (U := fun i : s => full i.val)
    (f := fun i x y => |A.pull i.val.b x e - A.pull i.val.b y e|)
    (g := fun _ x y => 2*C*‖x-y‖^α) (C := 2*B) (by positivity)
  suffices hh : ∀ U : s, ∀ x ∈ full U.val, ∀ y ∈ full U.val,
      |A.pull U.val.b x e - A.pull U.val.b y e| ≤ 2*C*‖x-y‖^α from
    fun U hU => hh ⟨U,hU⟩
  apply h
  · intro U x hx y hy
    exact (abs_sub _ _).trans ((add_le_add (hb _ U.property _ hx) (hb _ U.property _ hy)).trans
      (by rw [← two_mul]; exact le_add_of_nonneg_left (by positivity)))
  intro δ hδ hh U x hx y hy
  obtain ⟨V,hV,u,hu,v,hv,hd,ht⟩ := hc _ U.property _ hx _ hy
  have hk := hh ⟨V,hV⟩ u hu v hv
  exact ht.trans (by linarith only [hk,mul_le_mul_of_nonneg_left hd hC,hδ])

end Flows.Anosov.Relative
