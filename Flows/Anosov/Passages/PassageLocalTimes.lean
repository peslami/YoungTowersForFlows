module

public import Flows.Anosov.Passages.PassagePassages

/-! # Local expressions of the mixed derivative -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts Mixed
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {w z : Coordinates} {y : ℝ × ℝ} {r η C : ℝ}
    {f g k : ℝ × ℝ → ℝ}

/-- Mixed derivative of the flight time.
Differentiate the vertical partial in the first coordinate. -/
def rate (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) := deriv (fun x => dy f (x,y.2)) y.1

/-- Local identification.
Use local equality to identify the derivative with the prescribed common value. -/
theorem rate_eq (h : Both f k y) (hg : g =ᶠ[𝓝 y] f) :
    rate g y = k y ∧ Both g (rate g) y := by
  have hb := both_congr h hg
  refine ⟨hb.self_of_nhds.1.deriv,?_⟩
  filter_upwards [hb] with z hz
  rw [show rate g z = k z from hz.1.deriv]
  exact hz

/-- Transfer of the bound.
Apply local identification at every point of the smaller ball. -/
theorem MixedBound.restrict {a : ℝ × ℝ} {s : ℝ} (h : MixedBound η C f a r)
    (hs : ball y s ⊆ ball a r) (hh : EqOn g f (ball y s)) :
    MixedBound η C g y s := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro v hv
  have hb : Both f k v := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    exact ⟨(hk _ (hs hu)).1,(hk _ (hs hu)).2.1⟩
  have hg : g =ᶠ[𝓝 v] f := (isOpen_ball.eventually_mem hv).mono fun _ h => hh h
  have ht := (both_congr hb hg).self_of_nhds
  exact ⟨ht.1,ht.2,(hk _ (hs hv)).2.2.1,fun u hu => (hk _ (hs hv)).2.2.2 u (hs hu)⟩

/-- Change of reference height.
Compare the two expressions at fixed labels using the height correction identity. -/
theorem travel_height (hb : A.Adapted b) (hc : A.Adapted c)
    (hd : ball w r ⊆ domain A b c 1) (hz : z ∈ ball w r) :
    EqOn (travel A b c (1+z.2)) (travel A b c (1+w.2)) (ball w.1 r) := by
  intro y hy
  have hu : (y,z.2) ∈ ball w r := by
    have ht := mem_ball.mp hz
    rw [Prod.dist_eq] at ht
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp hy) (max_lt_iff.mp ht).2
  have hv : (y,w.2) ∈ ball w r := by
    rw [mem_ball,Prod.dist_eq,dist_self]
    exact max_lt (mem_ball.mp hy) (dist_nonneg.trans_lt (mem_ball.mp hy))
  have he := height_change hb hc (convex_ball _ _) hd hu hv rfl
  simp only [flight,Function.comp_apply,hb.2.2.2.1 _ _ (hd hu).1,
    hb.2.2.2.1 _ _ (hd hv).1,A.add] at he
  exact (add_sub_assoc _ _ _).trans ((congrArg (1+·) he).trans (add_sub_assoc _ _ _).symm)

end Flows.Anosov.Passage
