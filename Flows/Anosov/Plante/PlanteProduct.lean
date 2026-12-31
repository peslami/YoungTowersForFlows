module

public import Flows.Anosov.Plante.PlanteLift

/-! # Joining orbit segments by strong lifts -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Plante
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    {s t K c : ℝ} {b : Chart M} {x : Coordinates}
variable {δ : ℝ} {p q : M} {u v : ℝ × ℝ}

/-- Endpoint in the chart.
Evaluate the lift at the terminal parameter. -/
theorem endpoint (h : ShortLift A b u v t) : (v,A.advance b u v t) ∈ b.target := by
  have h' := h.stays 1 ⟨zero_le_one,le_rfl⟩
  simpa only [side,sub_self,zero_smul,one_smul,zero_add] using! h'

/-- Translation at fixed disk coordinates.
Change the height by flowing for the difference of times. -/
theorem translate (hb : A.Adapted b) (hu : (u,t) ∈ b.target) (hv : (u,s) ∈ b.target) :
    A.act (s-t) (b.symm (u,t)) = b.symm (u,s) := by
  rw [hb.2.2.2.1 u t hu,hb.2.2.2.1 u s hv,A.add,sub_add_cancel]

/-- Local product point.
Join the past of the first point to the future of the second with a short time shift. -/
def Junction (A : Flow M) (δ K c : ℝ) (p q : M) : Prop :=
  ∃ z : M, ∃ w : ℝ, |w| ≤ δ ∧ ∀ t : ℝ, 0 ≤ t →
    dist (A.act (-t) p) (A.act (-t) z) ≤ K*exp (-c*t) ∧
    dist (A.act t q) (A.act t (A.act w z)) ≤ K*exp (-c*t)

/-- Local construction.
Intersect a projected unstable plaque from the first point and a projected stable plaque from the second. -/
theorem near (hb : A.Adapted b) (hp : p ∈ b.source) (hz : b p = 0) (hδ : 0 < δ)
    (hr : ∀ t : ℝ, 0 ≤ t → Contracts A A.stable t (K*exp (-c*t)) ∧
      Contracts A A.unstable (-t) (K*exp (-c*t))) :
    ∀ᶠ y in 𝓝 (p,p), Junction A δ K c y.1 y.2 := by
  let X : M × M → Coordinates := fun y => b y.1
  let Y : M × M → Coordinates := fun y => b y.2
  let Z := fun y => ((Y y).1.1,(X y).1.2)
  have h₀ : ((0:ℝ × ℝ),(0:ℝ)) ∈ b.target :=
    show (0:Coordinates) ∈ b.target from hz ▸ b.map_source hp
  have hc := b.continuousAt hp
  have hx : Tendsto X (𝓝 (p,p)) (𝓝 0) := by
    rw [← hz]
    exact hc.comp continuousAt_fst
  have hy : Tendsto Y (𝓝 (p,p)) (𝓝 0) := by
    rw [← hz]
    exact hc.comp continuousAt_snd
  have hm : Tendsto Z (𝓝 (p,p)) (𝓝 0) := hy.fst_nhds.fst_nhds.prodMk_nhds hx.fst_nhds.snd_nhds
  have h₁ := hb.advance_limit h₀ hx.fst_nhds hm hx.snd_nhds
  have h₂ := hb.advance_limit h₀ hy.fst_nhds hm hy.snd_nhds
  have hw := (h₂.sub h₁).abs.eventually (ge_mem_nhds (by simpa using hδ))
  filter_upwards [small hb h₀ hx.fst_nhds hm hx.snd_nhds,small hb h₀ hy.fst_nhds hm hy.snd_nhds,
    hw,continuousAt_fst (b.open_source.mem_nhds hp),continuousAt_snd (b.open_source.mem_nhds hp)]
    with y hu hv hw hx hy
  refine ⟨b.symm (Z y,A.advance b (X y).1 (Z y) (X y).2),_,hw,fun t ht => ?_⟩
  have ha := hu.unstable hb (hr _ ht).2 rfl
  have hb' := hv.stable hb (hr _ ht).1 rfl
  rw [show b.symm ((X y).1,(X y).2) = y.1 from b.left_inv hx] at ha
  rw [show b.symm ((Y y).1,(Y y).2) = y.2 from b.left_inv hy] at hb'
  exact ⟨ha,by rw [translate hb (endpoint hu) (endpoint hv)]; exact hb'⟩

/-- Uniform joining radius.
Use compactness after constructing a centered box around each point. -/
theorem junctions (A : Flow M) (hδ : 0 < δ)
    (hr : ∀ t : ℝ, 0 ≤ t → Contracts A A.stable t (K*exp (-c*t)) ∧
      Contracts A A.unstable (-t) (K*exp (-c*t))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p q, dist p q < ρ → Junction A δ K c p q := by
  let := A.compact
  have h (p : M) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p r, ∀ y ∈ ball p r, Junction A δ K c x y := by
    obtain ⟨_,_,_,_,_,hb₀⟩ := A.regular_boxes
    obtain ⟨_,b,hd,hp,hb'⟩ := hb₀ p
    have hb := hd.adapted
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (near hb hp hb' hδ hr)
    refine ⟨r,hr,fun x hx y hy => @hs (x,y) ?_⟩
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hx hy
  choose r h₁ h₂ using h
  obtain ⟨ρ,hρ,h⟩ := lebesgue_number_lemma_of_metric
    (c := fun p => ball p (r p)) isCompact_univ (fun _ => isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p,mem_ball_self (h₁ p)⟩)
  refine ⟨ρ,hρ,fun p q hp => ?_⟩
  obtain ⟨u,hu⟩ := h q (mem_univ q)
  exact h₂ u p (hu hp) q (hu (mem_ball_self hρ))

/-- Exponential joining.
Return to the start of the initial segment and account for the height difference. -/
theorem local_product (A : Flow M) : LocalProduct A := by
  obtain ⟨K,c,hK,hc,hr⟩ := rates A
  intro δ hδ
  obtain ⟨ρ,hρ,h⟩ := junctions A hδ hr
  refine ⟨K,c,ρ,hK,hc,hρ,?_⟩
  intro x y r t hr ht hd
  obtain ⟨z,w,hw,hz⟩ := h _ _ hd
  refine ⟨A.act (-r) z,t+w+r,?_,?_,?_⟩
  · rwa [show t+w+r-(r+t) = w by ring]
  · have hx := (hz _ hr).1
    rw [A.add,neg_add_cancel,A.zero,dist_comm] at hx
    exact hx
  rw [A.add,add_neg_cancel_right,dist_comm,← A.add]
  exact (hz _ ht).2

end Flows.Anosov.Flow.Plante
