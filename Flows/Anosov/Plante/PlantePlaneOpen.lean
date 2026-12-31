module

public import Flows.Anosov.Plante.PlantePlaneAction

/-! # Openness and global coincidence -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X] (D : Centered X)
    {p q : Frame X} {u v : E}

/-- Openness of development.
Use the local expression in open charts. -/
theorem dev_open (p : Frame X) : IsOpenMap (D.develop p) := by
  intro U ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  let V := ball (0:E) D.r ∩ (fun t => u+t) ⁻¹' U
  have hv : IsOpen V := isOpen_ball.inter (ho.preimage (continuous_const.add continuous_id))
  have he : (0:E) ∈ V := ⟨mem_ball_self D.pos,show u+0 ∈ U by rwa [add_zero]⟩
  have ht := (D.tile (D.move u p)).isOpen_image_of_subset_source hv
    (inter_subset_left.trans (D.inside _))
  have h₀ : D.develop p u ∈ D.tile (D.move u p) '' V := ⟨0,he,D.tile_zero _⟩
  apply mem_of_superset (ht.mem_nhds h₀)
  rintro _ ⟨v,⟨h₁,h₂⟩,rfl⟩
  exact ⟨u+v,h₂,by rw [D.dev_shift,D.dev_short _ h₁]⟩

/-- Preservation of a ball.
Apply preservation of the norm. -/
theorem flip_ball (s : Sign) {r : ℝ} (h : u ∈ ball 0 r) : flip s u ∈ ball 0 r := by
  rwa [mem_ball,dist_zero_right,norm_flip,← dist_zero_right,← mem_ball]

/-- Injectivity of a reflection.
Use its involution identity. -/
theorem flip_inj (s : Sign) : Function.Injective (flip s) :=
  Function.LeftInverse.injective (flip_flip s)

/-- Local comparison at coincident points.
Apply the signed overlap identity. -/
theorem dev_overlap (he : D.develop p u = D.develop q v) :
    ∃ s : Sign, ∀ᶠ t in 𝓝 (0:E), D.develop p (u+t) = D.develop q (v+flip s t) := by
  have h : D.tile (D.move u p) 0 = D.tile (D.move v q) 0 := by
    rw [tile_zero,tile_zero]
    exact he
  obtain ⟨s,hs⟩ := D.tile_change (D.zero_mem _) (D.zero_mem _) h
  refine ⟨s,?_⟩
  filter_upwards [hs,D.dev_mem (D.move u p),
    (tendsto_flip s).eventually (D.dev_mem (D.move v q))] with t ht h₁ h₂
  rw [dev_shift,dev_shift,h₁,h₂]
  simpa only [zero_add] using ht

/-- Continuation with a fixed sign.
Extend the local equality through the plane. -/
theorem dev_sign (s : Sign) (h : ∀ᶠ t in 𝓝 (0:E), D.develop p t = D.develop q (flip s t)) :
    ∀ t, D.develop p t = D.develop q (flip s t) := by
  have hg : Continuous (D.develop q ∘ flip s) := (D.dev_continuous q).comp (flip_continuous s)
  have hi (x : E) : ∃ U ∈ 𝓝 x, InjOn (D.develop q ∘ flip s) U :=
    ⟨_,(flip_continuous s).continuousAt (ball_mem_nhds _ D.pos),
      (D.dev_injective q _).comp (flip_inj s).injOn (fun _ h => h)⟩
  have ht := Plane.extend (f := D.develop p) (g := D.develop q ∘ flip s)
    isPreconnected_univ (fun _ _ => (D.dev_continuous p).continuousAt)
    (fun _ _ => hg.continuousAt) (fun x _ => hi x)
  have hk (x : E) (he : D.develop p x = D.develop q (flip s x)) :
      ∃ b, ∀ᶠ t in 𝓝 (0:E),
        D.develop p (x+t) = D.develop q (flip s (x+flip b t)) := by
    obtain ⟨b,hb⟩ := D.dev_overlap he
    refine ⟨times s b,?_⟩
    filter_upwards [hb] with t hh
    rwa [flip_add,flip_times,flip_flip]
  exact fun t => (ht (fun x _ => hk x) ⟨0,mem_univ _,h⟩ t (mem_univ _)).eq_of_nhds

/-- Global comparison at coincident points.
Apply continuation to the translated frames. -/
theorem coincidence (he : D.develop p u = D.develop q v) :
    ∃ s : Sign, ∀ t, D.develop p (u+t) = D.develop q (v+flip s t) := by
  obtain ⟨s,hs⟩ := D.dev_overlap he
  simp only [dev_shift] at hs
  exact ⟨s,fun t => by rw [dev_shift,dev_shift]; exact D.dev_sign s hs t⟩

end Flows.Anosov.Plane.Centered
