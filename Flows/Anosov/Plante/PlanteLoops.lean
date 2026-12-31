module

public import Flows.Anosov.Plante.PlanteProduct

/-! # Small asymptotic loops from a nonzero circuit -/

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
variable {u v : ℝ × ℝ} {a a' y y' : ℝ}
open Circulation

/-- Stable asymptotic pair.
The forward distance of the two endpoints tends to zero. -/
theorem stable_limit (h : ShortLift A b u v s) (hb : A.Adapted b) (he : v.1 = u.1) :
    Tendsto (fun t => dist (A.act t (b.symm (u,s)))
      (A.act t (b.symm (v,A.advance b u v s)))) atTop (𝓝 0) := by
  obtain ⟨K,c,hK,hc,hr⟩ := rates A
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (decay K hc)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact h.stable hb (hr _ ht).1 he

/-- Unstable asymptotic pair.
The backward distance of the two endpoints tends to zero. -/
theorem unstable_limit (h : ShortLift A b u v s) (hb : A.Adapted b) (he : v.2 = u.2) :
    Tendsto (fun t => dist (A.act (-t) (b.symm (u,s)))
      (A.act (-t) (b.symm (v,A.advance b u v s)))) atTop (𝓝 0) := by
  obtain ⟨K,c,hK,hc,hr⟩ := rates A
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (decay K hc)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact h.unstable hb (hr _ ht).2 he

/-- Local vanishing from a gap in loop times.
Use the four lifted endpoints to build an asymptotic loop. -/
theorem zero_near (hb : A.Adapted b) {ε : ℝ} (he : 0 < ε)
    (hn : ∀ r : ℝ, 0 < |r| → |r| ≤ ε → ¬ Loop A r)
    (hz : ((a,y),(0:ℝ)) ∈ b.target) :
    ∀ᶠ w in 𝓝 (a,y), (A.coefficients b).time a w.1 y w.2 = 0 := by
  let z := (a,y)
  let U := fun w : ℝ × ℝ => (w.1,y)
  let V := fun w : ℝ × ℝ => (a,w.2)
  have hU : Tendsto U (𝓝 z) (𝓝 z) := (continuousAt_fst (p := z)).tendsto.prodMk_nhds tendsto_const_nhds
  have hV : Tendsto V (𝓝 z) (𝓝 z) := tendsto_const_nhds.prodMk_nhds (continuousAt_snd (p := z)).tendsto
  have hZ : Tendsto (fun _ => z) (𝓝 z) (𝓝 z) := tendsto_const_nhds
  have hW : Tendsto id (𝓝 z) (𝓝 z) := tendsto_id
  have hA : Tendsto (fun _ => (0:ℝ)) (𝓝 z) (𝓝 0) := tendsto_const_nhds
  have hB := hb.advance_limit hz hZ hU hA
  have hC := hb.advance_limit hz hU hW hB
  have hD := hb.advance_limit hz hW hV hC
  have hE := hb.advance_limit hz hV hZ hD
  filter_upwards [small hb hz hZ hU hA,small hb hz hU hW hB,
    small hb hz hW hV hC,small hb hz hV hZ hD,
    hE.abs.eventually (ge_mem_nhds (by simpa using he))] with w h₁ h₂ h₃ h₄ h
  have ht := hb.circulation (h₁.toInside.unstable hb rfl) (h₂.toInside.stable hb rfl)
    (h₃.toInside.unstable hb rfl) (h₄.toInside.stable hb rfl)
  rw [b.right_inv (endpoint h₄),b.right_inv hz,sub_zero] at ht
  rw [← ht]
  by_contra hne
  apply hn _ (abs_pos.mpr hne) h
  refine ⟨_,_,_,_,unstable_limit h₁ hb rfl,stable_limit h₂ hb rfl,
    unstable_limit h₃ hb rfl,?_⟩
  rw [← hb.2.2.2.1 z _ (endpoint h₄)]
  exact stable_limit h₄ hb rfl

/-- Arbitrarily small loop times.
Propagate local vanishing to the whole disk to exclude a gap around zero. -/
theorem small_loops (h : A.SmallCircuit) : SmallLoops A := by
  intro ε he
  by_contra! hn
  obtain ⟨b,x,x',y,y',p,q,r,s,p',hb,hx,hy,h₁,h₂,h₃,h₄,heq,hne⟩ := h
  obtain ⟨d,e,l,hd,hd',hl,ht⟩ := hb.1
  let I := Ioo (-d) d
  let J := Ioo (-e) e
  have hI : OrdConnected I := ordConnected_Ioo
  have hJ : OrdConnected J := ordConnected_Ioo
  have hm : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target :=
    fun u hu => by rw [ht]; exact ⟨hu,neg_neg_of_pos hl,hl⟩
  have hr := (hb.continuous_coefficients hm).regular hI hJ
  have hc : (A.coefficients b).Closed I J := by
    apply hr.closed_of_local hI.isPreconnected hJ.isPreconnected
    intro u hu v hv
    have hz := zero_near hb he hn (a := u) (y := v) (hm (u,v) ⟨hu,hv⟩)
    rw [nhds_prod_eq] at hz
    exact (hz.curry.mono (fun _ h => h.filter_mono nhdsWithin_le_nhds)).filter_mono
      nhdsWithin_le_nhds
  have hs {L} {a b' u v} (hs : StrongSide b L a b' u v) : u ∈ I ×ˢ J := by
    obtain ⟨γ,_,_,_,hg,_⟩ := hs
    obtain ⟨h₀,hp⟩ := hg 0 ⟨le_rfl,zero_le_one⟩
    simp only [sub_zero,one_smul,zero_smul,add_zero] at hp
    have hz := b.map_source h₀
    rw [ht] at hz
    rw [← hp]
    exact hz.1
  have ha := hs h₁
  have hb' := hs h₃
  rw [hb.circulation h₁ h₂ h₃ h₄,hc x ha.1 x' hb'.1 y ha.2 y' hb'.2,A.zero] at heq
  exact hne heq

end Flows.Anosov.Flow.Plante
