module

public import Flows.Anosov.Plante.CircuitNear
public import Flows.Anosov.Geometry.CircuitFundamental

/-! # Vanishing circulation from the absence of nontrivial circuits -/

@[expose] public section
open Manifold Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Circulation
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
  {x x' y y' : ℝ}

/-- Return to the initial height.
Use the absence of nontrivial small circuits for distinct endpoints in both directions. -/
theorem Adapted.return_zero (hb : A.Adapted b) (hn : ¬A.SmallCircuit)
    {p q r s p' : M}
    (h₁ : StrongSide b A.unstable p q (x,y) (x',y))
    (h₂ : StrongSide b A.stable q r (x',y) (x',y'))
    (h₃ : StrongSide b A.unstable r s (x',y') (x,y'))
    (h₄ : StrongSide b A.stable s p' (x,y') (x,y))
    (he : p' = A.act ((b p').2 - (b p).2) p) :
    (A.coefficients b).time x x' y y' = 0 := by
  by_cases hx : x = x'
  · subst x'
    simp [Form.time]
  by_cases hy : y = y'
  · subst y'
    simp [Form.time]
  have hp : p' = p := by
    by_contra h
    exact hn ⟨b,x,x',y,y',p,q,r,s,p',hb,hx,hy,h₁,h₂,h₃,h₄,he,h⟩
  rw [← hb.circulation h₁ h₂ h₃ h₄,hp,sub_self]

/-- Return along one orbit.
Read the time displacement directly from the adapted chart. -/
theorem Adapted.from_zero (hb : A.Adapted b) {z : ℝ × ℝ} {t : ℝ}
    (h : (z,t) ∈ b.target) :
    b.symm (z,t) = A.act ((b (b.symm (z,t))).2 - (b (b.symm (z,0))).2) (b.symm (z,0)) := by
  rw [b.right_inv h,b.right_inv (hb.base h)]
  simpa only [sub_zero] using hb.2.2.2.1 z t h

/-- Local vanishing.
Lift the four sides successively, starting at zero height. -/
theorem Adapted.local_zero (hb : A.Adapted b) (hn : ¬ A.SmallCircuit)
    (hz : ((x,y),(0:ℝ)) ∈ b.target) :
    ∀ᶠ w in 𝓝 (x,y), (A.coefficients b).time x w.1 y w.2 = 0 := by
  let z := (x,y)
  let U := fun w : ℝ × ℝ => (w.1,y)
  let V := fun w : ℝ × ℝ => (x,w.2)
  have hU : Tendsto U (𝓝 z) (𝓝 z) := (continuousAt_fst (p := z)).tendsto.prodMk_nhds tendsto_const_nhds
  have hV : Tendsto V (𝓝 z) (𝓝 z) := tendsto_const_nhds.prodMk_nhds (continuousAt_snd (p := z)).tendsto
  have hZ : Tendsto (fun _ => z) (𝓝 z) (𝓝 z) := tendsto_const_nhds
  have hW : Tendsto id (𝓝 z) (𝓝 z) := tendsto_id
  have hA : Tendsto (fun _ => (0:ℝ)) (𝓝 z) (𝓝 0) := tendsto_const_nhds
  have hB := hb.advance_limit hz hZ hU hA
  have hC := hb.advance_limit hz hU hW hB
  have hD := hb.advance_limit hz hW hV hC
  filter_upwards [hb.inside hz hZ hU hA,hb.inside hz hU hW hB,
    hb.inside hz hW hV hC,hb.inside hz hV hZ hD] with w h₁ h₂ h₃ h₄
  refine hb.return_zero hn (h₁.unstable hb rfl) (h₂.stable hb rfl)
    (h₃.unstable hb rfl) (h₄.stable hb rfl) (hb.from_zero ?_)
  have hh := h₄.stays 1 ⟨zero_le_one,le_rfl⟩
  simpa only [side,sub_self,zero_smul,one_smul,zero_add] using! hh

/-- Vanishing on a rectangle.
Propagate the local identity along both coordinate intervals. -/
theorem Adapted.closed (hb : A.Adapted b) (hn : ¬ A.SmallCircuit)
    {I J : Set ℝ} (hI : OrdConnected I) (hJ : OrdConnected J)
    (hd : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target) :
    (A.coefficients b).Closed I J := by
  have hr := (hb.continuous_coefficients hd).regular hI hJ
  apply hr.closed_of_local hI.isPreconnected hJ.isPreconnected
  intro x hx y hy
  have hz := hb.local_zero hn (x := x) (y := y) (hd (x,y) ⟨hx,hy⟩)
  rw [nhds_prod_eq] at hz
  exact (hz.curry.mono (fun _ h => h.filter_mono nhdsWithin_le_nhds)).filter_mono
    nhdsWithin_le_nhds

end Flows.Anosov.Flow
