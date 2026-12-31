module

public import Flows.Anosov.Scales.ScalesCarriedDetects
public import Flows.Anosov.Scales.ScalesNearLabels

/-! # Transporting the witness test -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {V : Volume M} {δ : ℝ} {h : Reference A V}

/-- Transport property.
Require uniform detection on all qualifying target intervals. -/
def Carries (P : Parameters A) (h : Reference A V) (δ : ℝ) :=
  ∀ (l B T : ℝ), ∀ r > 0, ∀ w > 0, ∃ α > 0, ∃ d > 0,
    ∀ n (Q : Band P n l), Q.forward h B δ T →
    ∀ i j f g, i < j → Icc i j ⊆ Icc Q.a Q.b → j-i < d →
    Icc f g ⊆ Icc Q.c Q.d → w ≤ g-f →
    r ≤ |coord Q.S.f n j - coord Q.S.f n i| →
    Q.detects α i j (Icc f g)

/-- Increasing the allowed shift.
Keep the same initial point and phase. -/
theorem Band.forward.mono {T B : ℝ} (hQ : Q.forward h B δ T) (ht : T ≤ H) :
    Q.forward h B δ H := by
  obtain ⟨u,hu,v,hv,s,hs,hg⟩ := hQ
  exact ⟨u,hu,v,hv,s,hs.trans ht,hg⟩

/-- Transport from nearby labels.
Choose a recurrent point after fixing the required neighborhood. -/
theorem carries_of_labels (P : Parameters A) :
    ∃ σ > 0, ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
      ∀ x C H : ℝ, 0 < C → NearLabels R h δ x C H →
      ∀ z ∈ R.J, ∀ t ∈ R.J, ∀ p ∈ R.J, ∀ q ∈ R.J,
      ∀ c > 0, WitnessCircuit R h δ x z t p q c → Carries P h δ := by
  obtain ⟨σ,l,hσ,hl,hL⟩ := late_carried P
  refine ⟨σ/2,half_pos hσ,?_⟩
  intro R hs x C H hC hn z hz t ht p hp q hq c hc hw l' B T r hr w hW
  obtain ⟨K,hK,d,hd,hD⟩ := hL l' w hW
  obtain ⟨ε,hε,hE⟩ := carried_detects (l := l) (l' := l') hK 7 (max H T) B hC hr hc
    hz ht hp hq hw
  obtain ⟨u,hu,hu',v,hv,hv',s,hs',hg⟩ := hn (ε/2) (half_pos hε)
  have hi : Icc R.a R.b ⊆ ball v σ := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle _ R.y _).trans_lt
      ((add_lt_add (mem_ball.mp (hs hy))
        ((dist_comm _ _).trans_lt (mem_ball.mp (hs hv)))).trans_eq (add_halves σ)))
  obtain ⟨F,hF⟩ := hD R.U R.chart u hu' v R.a R.b R.length hv R.full hi hv' _ (half_pos hε)
  obtain ⟨α,hα,hA⟩ := hE F
  refine ⟨α,hα,d,hd,?_⟩
  intro n Q hQ i j f g hij hI hlen hJ hfg hsize
  obtain ⟨m,D,hm,hU,ha,hb,hx,hb',a,b,hab⟩ := hF n Q i j f g hij hI hlen hJ hfg
  have hsub : Icc D.a D.b ⊆ ball x ε := fun y hy =>
    mem_ball.mpr ((dist_triangle _ u _).trans_lt
      ((add_lt_add (mem_ball.mp (hb' hy)) (mem_ball.mp hu)).trans_eq (add_halves ε)))
  have hG : D.forward h C δ (max H T) := by
    refine ⟨u,hx,v,by rw [ha,hb]; exact hv,s,hs'.trans (le_max_left _ _),?_⟩
    rw [hU]
    exact fun k _ => hg k
  exact hA m n D Q hm hU ha hb hsub hG (hQ.mono (le_max_right _ _))
    i j (Icc f g) a b hab hij hI hsize

end Flows.Anosov.Scales
