module

public import Flows.Anosov.RelativeMotion.RelativeReference

/-! # Uniform bounds for a single flight -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- One-flight estimate.
Choose a common rate for both projected errors and all tracked passages. -/
theorem one_flight (A : Flow M) :
    ∃ (s : Finset (Box A)) (r δ D B q : ℝ), s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      0 < r ∧ 0 < δ ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ (V : Volume M) (h : Reference A V) (T : ℝ),
      ∃ K > 0, ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J, ∃ l, Limit s U I J y r D B q l ∧
      (J ⊆ ball y δ → ∀ x ∈ I, ∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n),
        R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J) ∧
      ∀ x ∈ I, ∀ n (R : Slice U n r) (S : Itinerary A n), R.Tracks s S →
        x ∈ R.I → J ⊆ R.J → ∀ t : ℝ, |t| ≤ T → ∀ i < n, ∀ z ∈ J,
        OneFlight S i x y z (l x z) K q (h.jac i (A.act t (disk U.b (x,y)))) := by
  obtain ⟨η,he,he',hu,hs,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨m,H,hm,hH,h⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨r,δ,D,B,θ,hr,hδ,hD',hB,hθ,hθ',hl⟩ := relative_derivatives_for s hn hc hm hH he h
  obtain ⟨C,ν,hC,hν,hw⟩ := Slice.tracked_widths s hn
  obtain ⟨F,hF,hf⟩ := all_times s hn hD hu hs he he'.le
  let q := max θ (exp (-ν*η))
  have hq : 0 < q := hθ.trans_le (le_max_left _ _)
  have hq' : q < 1 := max_lt hθ'
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) he))
  refine ⟨s,r,δ,D,B,q,hn,hc,hr,hδ,hD',hB,hq,hq',?_⟩
  intro V hV T
  obtain ⟨L,hL,hj⟩ := shifted_product s hn hV T
  let K := productBound D F B L (F*(C*r)^η)
  refine ⟨max K 1,one_pos.trans_le (le_max_right _ _),?_⟩
  intro U hU I hI J hJ ho y hy
  obtain ⟨⟨l,hl'⟩,hex⟩ := hl U hU I hI J hJ ho y hy
  have hg : Limit s U I J y r D B q l := hl'.slower hB hθ.le (le_max_left _ _)
  refine ⟨l,hg,hex,?_⟩
  intro x hx n R S hS hx' hJ' t ht i hi z hz
  let j := hV.jac i (A.act t (disk U.b (x,y)))
  have hp : 0 < j := hV.jac_pos _ _
  have hd := hj r U n R S hS x hx' y (hJ' hy) t ht i hi.le
  have hd' := (hw r hr U n R S hS i hi.le).2 z (hJ' hz) y (hJ' hy)
  have hb := hf n S hS.2.1 i hi
  have hh (a : ℝ) (ha : dist a (l x z) ≤ B*q^i) :
      |term S i x z| ≤ K*j ∧ |term S i x z - a*term S i x y| ≤ K*q^i*j :=
    hg.step hS hi hx hx' hJ' hy hz hF (mul_nonneg hC hr.le) he hB hL.le hp.le
      hq le_rfl (le_max_right _ _) hb hd' hd ha
  have hn' := (hg.finite x hx n R S hS hx' hJ' n le_rfl z hz).2
  obtain ⟨h₁,h₂⟩ := hh _ (hn'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le hi.le) hB))
  have h₃ := (hh (l x z) (by rw [dist_self]; positivity)).2
  have h₄ : K*q^i*j ≤ max K 1*q^i*j :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq.le _)) hp.le
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),h₂.trans h₄,h₃.trans h₄⟩

end Flows.Anosov.Relative
