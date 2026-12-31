module

public import Flows.Anosov.RelativeMotion.RelativeFamily

/-! # Relative derivatives for families of stable arcs -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {m H η : ℝ}

/-- Limit over the initial disk.
Choose the scale and comparison constants before fixing the initial labels. -/
theorem disks (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core)
    (hm : 0 < m) (hH : 0 ≤ H) (he : 0 < η)
    (h : ∀ U ∈ s, ∀ V ∈ s, ∀ a, Estimate η m H U V a) :
    ∃ r D B q : ℝ, 0 < r ∧ 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
      ∀ U ∈ s, ∀ I J : Set ℝ, OrdConnected J →
      (∃ a ∈ J, ∀ x ∈ I, StableArc U J r x a) → ∀ y ∈ J,
      ∃ l : ℝ → ℝ → ℝ, UniformOn I J l ∧ ∀ x ∈ I,
        ContinuousOn (l x) J ∧ (∀ z ∈ J, l x z ∈ Icc (exp (-D)) (exp D)) ∧
        (∀ n : ℕ, ∃ (R : Slice U n r) (S : Itinerary A n), R.Tracks s S ∧ x ∈ R.I ∧ J ⊆ R.J) ∧
        ∀ n (R : Slice U n r) (S : Itinerary A n), R.Tracks s S → x ∈ R.I → J ⊆ R.J →
          ∀ i ≤ n, ∀ z ∈ J, rho S.g i y z ∈ Icc (exp (-D)) (exp D) ∧
            dist (rho S.g i y z) (l x z) ≤ B*q^i := by
  obtain ⟨r,hr,hg⟩ := nearby s hn hc
  obtain ⟨K,hK,hk⟩ := comparison s hn hH he (fun U hu W hw => h U hu W hw false)
  obtain ⟨C,ν,hC,hν,hd⟩ := tracked s hn hm hH he h
  let q := exp (-ν*η)
  let B := switchBound m H η ν (C*r) K
  have hq : q < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hν) he)
  have hb : 0 ≤ B := by unfold B switchBound; positivity
  refine ⟨r,distortionBound m H η ν (C*r),B/(1-q),q,hr,
    div_nonneg hb (sub_nonneg.mpr hq.le),exp_pos _,hq,?_⟩
  rintro U hu I J ho ⟨a,ha,hs⟩ y hy
  let p := fun x => disk U.b (x,a)
  have hz (x) (hx : x ∈ I) : (U.b (p x)).2 = 0 := by
    unfold p disk
    rw [U.b.right_inv (hs x hx).1]
  have hg' (x) (hx : x ∈ I) (n : ℕ) :
      ∃ S : Itinerary A n, ∀ᶠ w in 𝓝[I] x,
        ∃ R : Slice U n r, R.Tracks s S ∧ w ∈ R.I ∧ J ⊆ R.J := by
    obtain ⟨S,hS⟩ := hg U hu (p x) (hs x hx).2.1 n
    have hp : ContinuousAt p x :=
      (U.b.symm.continuousAt (hs x hx).1).comp (f := fun w : ℝ => ((w,a),(0:ℝ)))
        (continuousAt_id.prodMk continuousAt_const |>.prodMk continuousAt_const)
    refine ⟨S,?_⟩
    filter_upwards [hp.continuousWithinAt.eventually hS,self_mem_nhdsWithin] with w hw hw'
    obtain ⟨R,hR,hw'',hJ⟩ := (hs w hw').slice ha n
    exact ⟨R,hw R hR (hz w hw'),hw'',hJ.subset⟩
  have hg'' (x) (hx : x ∈ I) (n : ℕ) :
      ∃ S : Itinerary A n, ∀ᶠ w in 𝓝[I] x,
        Eligible s U J (fun z => disk U.b (w,z)) m H η ν (C*r) S := by
    obtain ⟨S,hS⟩ := hg' x hx n
    refine ⟨S,?_⟩
    filter_upwards [hS] with w hw
    obtain ⟨R,hR,hx',hJ⟩ := hw
    exact hd r hr U n R S hR w hx' J hJ ⟨_,hy⟩
  obtain ⟨l,hl,hl'⟩ := profiles ho hy hk hν he (mul_nonneg hC hr.le) hK hg''
  refine ⟨l,hl,?_⟩
  intro x hx
  refine ⟨(hl' x hx).1,(hl' x hx).2.1,?_,?_⟩
  · intro n
    obtain ⟨S,hS⟩ := hg' x hx n
    obtain ⟨R,hR⟩ := hS.self_of_nhdsWithin hx
    exact ⟨R,S,hR⟩
  intro n R S hS hx' hJ i hi z hz
  have hh := hd r hr U n R S hS x hx' J hJ ⟨_,hy⟩
  refine ⟨bounds hh.regular ho hν (mul_nonneg hC hr.le) hi hy hz
    (fun j hj => hh.widths j hj.le z hz y hy),?_⟩
  rw [div_mul_eq_mul_div]
  exact (hl' x hx).2.2 n S hh i hi z hz

end Flows.Anosov.Relative
