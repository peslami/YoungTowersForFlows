module

public import Flows.Anosov.Geometry.HeightsLocal

/-! # Side estimates on compact parts of the disk -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {S : Set (ℝ × ℝ)} {α : ℝ}

/-- Estimate for bounded side lengths.
Compare parallel sides using a common bound on corresponding endpoint distances. -/
def SideEstimate (A : Flow M) (b : Chart M) (S : Set (ℝ × ℝ)) (α R C : ℝ) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ u' ∈ S, ∀ v' ∈ S, Parallel u v u' v' →
    dist u v ≤ R → dist u' v' ≤ R → ∀ d : ℝ, dist u u' ≤ d → dist v v' ≤ d →
      |A.advance b u v 0 - A.advance b u' v' 0| ≤ C * d ^ α

/-- Uniform short sides on a compact set.
Combine local estimates on a finite cover with a bound for distant pairs. -/
theorem compact_sides (A : Flow M) :
    ∃ α : ℝ, 0 < α ∧ ∀ b : Chart M, A.Adapted b →
      ∀ S : Set (ℝ × ℝ), IsCompact S → S.Nonempty → (∀ z ∈ S, (z,(0:ℝ)) ∈ b.target) →
      ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ SideEstimate A b S α R C := by
  obtain ⟨α,ha,h⟩ := local_sides A
  refine ⟨α,ha,?_⟩
  intro b hb S hS hn ht
  choose ρ C hρ hC he using fun z : S => h b hb z.val (ht _ z.property)
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover (fun z : S => ball z.val (ρ z/4))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr
      ⟨⟨z,hz⟩,mem_ball_self (by have := hρ ⟨z,hz⟩; positivity)⟩)
  obtain ⟨p,hp⟩ := hn
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hs hp)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image s ρ ⟨z,hz⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image s C ⟨z,hz⟩
  let R := ρ i/4
  have hR : 0 < R := by unfold R; have := hρ i; positivity
  have h₀ := hC j
  have close {u v u' v' : ℝ × ℝ} (hu : u ∈ S) (h₁ : dist u v ≤ R)
      (h₂ : dist u' v' ≤ R) (hp : Parallel u v u' v')
      {d : ℝ} (hd : d ≤ R) (hu' : dist u u' ≤ d) (hv' : dist v v' ≤ d) :
      |A.advance b u v 0 - A.advance b u' v' 0| ≤ C j * d ^ α := by
    obtain ⟨k,hk,huk⟩ := mem_iUnion₂.mp (hs hu)
    have hm : 4*R ≤ ρ k := by unfold R; linarith only [hi k hk]
    have hx : dist u k.val < ρ k/4 := huk
    have hy : dist v k.val < ρ k := by
      linarith only [hm,hx,hR,h₁,dist_triangle_left v k.val u,dist_comm u v,dist_comm u k.val]
    have ht' : dist u' k.val < ρ k := by
      linarith only [hm,hx,hR,hd,hu',dist_triangle u' u k.val,dist_comm u u']
    have hw : dist v' k.val < ρ k := by
      linarith only [hm,hx,hR,h₂,hd,hu',dist_triangle u' u k.val,dist_comm u u',
        dist_triangle v' u' k.val,dist_comm v' u']
    refine (he k u (by rw [mem_ball]; linarith) v hy u' ht' v' hw hp).trans ?_
    exact mul_le_mul (hj k hk) (rpow_le_rpow dist_nonneg
      (by rw [Prod.dist_eq]; exact max_le hu' hv') ha.le) (by positivity) h₀.le
  have single {u v : ℝ × ℝ} (hu : u ∈ S) (h₁ : dist u v ≤ R)
      (hp : v.1 = u.1 ∨ v.2 = u.2) : |A.advance b u v 0| ≤ C j * R ^ α := by
    have h₂ := close hu h₁ (show dist u u ≤ R by simpa using hR.le)
      (hp.imp (fun e => ⟨e,rfl⟩) (fun e => ⟨e,rfl⟩)) le_rfl
      (by simpa using hR.le) ((dist_comm _ _).trans_le h₁)
    simpa [advance,height,along] using h₂
  refine ⟨R,2*C j,hR,by positivity,?_⟩
  intro u hu v hv u' hu' v' hv' hp h₁ h₂ d hx hy
  rcases le_total d R with hd|hd
  · exact (close hu h₁ h₂ hp hd hx hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg (dist_nonneg.trans hx) _))
  have hf := single hu h₁ (hp.imp And.left And.left)
  have hg := single hu' h₂ (hp.imp And.right And.right)
  refine (abs_sub _ _).trans ((add_le_add hf hg).trans ?_)
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hR.le hd ha.le) (by positivity)

end Flows.Anosov.Flow.Heights
