module

public import Flows.Anosov.Sections.SectionNoReturn
public import Flows.Anosov.Geometry.HeightsWindow

/-! # The transverse disk and its outer square -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Outer square in the transverse disk.
The product distance is the maximum of the two coordinate distances. -/
def diskSquare (b : Chart M) (r : ℝ) : Set M :=
  disk b '' closedBall 0 (2*r)

/-- Initial exclusion in either time direction.
Both chart points are in the domain of the inverse chart. -/
theorem disk_exclusion (hb : A.Adapted b) {a : ℝ}
    (ha : closedBall 0 (2*a) ⊆ b.target) :
    ∀ x ∈ diskSquare b a, ∀ t : ℝ, t ≠ 0 → |t| ≤ 2*a → A.act t x ∉ diskSquare b a := by
  rintro _ ⟨u,hu,rfl⟩ t ht hl ⟨v,hv,he⟩
  have h₁ : (u,t) ∈ b.target := by
    apply ha
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hu (by change dist t 0 ≤ _; simpa [Real.dist_eq] using hl)
  have h₂ : (v,(0:ℝ)) ∈ b.target := by
    apply ha
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hv (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; exact (abs_nonneg _).trans hl)
  unfold disk at he
  rw [← hb.2.2.2.1 _ _ h₁] at he
  exact ht (congrArg Prod.snd (b.symm.injOn h₁ h₂ he.symm))

/-- Short times in Lemma 16.1.
For each fixed upper time the same threshold works for all smaller squares. -/
theorem square_exclusion (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) (T : ℝ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ diskSquare b r,
      ∀ t ∈ Ioc 0 T, A.act t x ∉ diskSquare b r := by
  obtain ⟨a,ha,hs⟩ := nhds_basis_closedBall.mem_iff.mp (b.open_target.mem_nhds h₀)
  have he : ∀ x ∈ diskSquare b (a/2), ∀ t ∈ Ioc 0 a, A.act t x ∉ diskSquare b (a/2) := by
    intro x hx t ht
    exact disk_exclusion hb (a := a/2) (by rw [show 2*(a/2) = a by ring]; exact hs)
      x hx t ht.1.ne' (by rw [abs_of_pos ht.1]; linarith [ht.2])
  obtain ⟨d,hd,hd'⟩ := A.no_return_disk ha hp T he
  have hc : ContinuousAt (disk b) 0 :=
    by
      have hg : ContinuousAt (fun u : ℝ × ℝ => (u,(0:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun u : ℝ × ℝ => (u,(0:ℝ))) (g := b.symm)
        (b.symm.continuousAt h₀) hg
  obtain ⟨s,hs',hs''⟩ := nhds_basis_closedBall.mem_iff.mp (hc (closedBall_mem_nhds _ hd))
  refine ⟨min a s / 2,half_pos (lt_min ha hs'),?_⟩
  intro r _ hr
  apply hd'
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨⟨u,closedBall_subset_closedBall (by linarith [min_le_left a s]) hu,rfl⟩,
    hs'' (closedBall_subset_closedBall (by linarith [min_le_right a s]) hu)⟩

end Flows.Anosov.Flow
