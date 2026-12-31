import Flows.Billiards3D.Exchange.Limit

/-! # Coding the tested set by its canonical itineraries -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {z w u : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- Eq of col. -/
theorem eq_of_col (h : w.col = u.col) : w = u := by
  cases w
  cases u
  cases h
  rfl

/-- Point of ball. -/
theorem point_of_ball (hT : T.FiniteHorizon) (S : Projection T M) (h : w.ball = u.ball) (i : ℤ) :
    w.point S i = u.point S i := by
  have he : ∀ i ∈ (univ : Set ℤ), u.ball i = w.ball i := fun j _ => congrFun h.symm j
  have hp := Polygon.literal_agreement he
  obtain ⟨_,_,ha⟩ := Polygon.unique_section hT S (Agree.refl u _) (Agree.refl u _)
    (hp.mono (subset_univ _)) (hp.mono (subset_univ _))
  exact ha i

/-- The trajectory and section point of a canonical itinerary. -/
def decode (b : words z β n₀ N) : Orbit T := b.property.choose

/-- Decode canonical. -/
theorem decode_canonical (b : words z β n₀ N) : Canonical z β n₀ N (decode b) :=
  b.property.choose_spec.1

/-- Decode ball. -/
theorem decode_ball (b : words z β n₀ N) : (decode b).ball = b.val :=
  b.property.choose_spec.2

/-- Encoded point. -/
def encodedPoint (S : Projection T M) (b : words z β n₀ N) : cylinder S z β n₀ N :=
  ⟨(decode b).point S 0,decode b,(decode_canonical b).inQ,rfl⟩

/-- Encoded bijective. -/
theorem encoded_bijective (hT : T.FiniteHorizon) (S : Projection T M)
    (z : Orbit T) (β : ℝ) (n₀ N : ℕ) :
    Function.Bijective (encodedPoint S (z := z) (β := β) (n₀ := n₀) (N := N)) := by
  constructor
  · intro a b he
    have hh := (decode_canonical a).unique (decode_canonical b) hT (congrArg Subtype.val he)
    exact Subtype.ext ((decode_ball a).symm.trans
      ((congrArg Orbit.ball (eq_of_col hh)).trans (decode_ball b)))
  intro p
  obtain ⟨w,hw,he⟩ := (canonical_iff hT).mp p.property
  let b : words z β n₀ N := ⟨w.ball,w,hw,rfl⟩
  exact ⟨b,Subtype.ext ((point_of_ball (w := decode b) (u := w) hT S (decode_ball b) 0).trans he)⟩

/-- Eventually agree. -/
theorem eventually_agree (b : words z β n₀ N) (n : ℕ) :
    ∀ᶠ a in 𝓝 b, Agree (decode a) (decode b) (Icc (-(n:ℤ)) n) := by
  have ht : ∀ᶠ a in 𝓝 b, ∀ i ∈ Icc (-(n:ℤ)) (n:ℤ), a.val i = b.val i := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr (fun i _ => ?_)
    have hc : Continuous (fun a : words z β n₀ N => a.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact hc.continuousAt (IsOpen.mem_nhds (isOpen_discrete {b.val i}) (mem_singleton _))
  filter_upwards [ht] with a ha
  apply Polygon.literal_agreement
  rwa [decode_ball,decode_ball]

/-- Long finite agreement implies continuity of the decoding. -/
theorem encoded_continuous (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    (z : Orbit T) (β : ℝ) (n₀ N : ℕ) :
    Continuous (encodedPoint S (z := z) (β := β) (n₀ := n₀) (N := N)) := by
  refine continuous_iff_continuousAt.mpr (fun b => Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  have ho := offset_pos hT
  obtain ⟨n,hn⟩ := Polygon.small_word hp (le_rfl : (1:ℝ) ≤ 1)
    (by positivity : 0 < ε/(1+offset T)) 0
  filter_upwards [eventually_agree b n] with a ha
  have hs := hn _ _ ha
  rw [one_mul,exp_zero] at hs
  have hh : Polygon.size (decode a) (decode b) < ε/(1+offset T) :=
    by linarith only [hs,show 0 < ε/(1+offset T) by positivity]
  exact (ha.projected (by simp : (0:ℤ) ∈ Icc (-(n:ℤ)) n) hT S).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < 1+offset T)).mp hh)

/-- Compactness of the tested set on the shifted periodic section. -/
theorem compact_cylinder (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    (z : Orbit T) (hb : 0 ≤ β) (n₀ N : ℕ) : IsCompact (cylinder S z β n₀ N) := by
  have := isCompact_iff_compactSpace.mp (compact_words hT z hb n₀ N)
  exact isCompact_iff_compactSpace.mpr
    ((encoded_bijective hT S z β n₀ N).2.compactSpace (encoded_continuous hT S hp z β n₀ N))

/-- Homeomorphism from the bilateral words to the tested set. -/
def coding (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    (z : Orbit T) (hb : 0 ≤ β) (n₀ N : ℕ) :
    words z β n₀ N ≃ₜ cylinder S z β n₀ N := by
  have := isCompact_iff_compactSpace.mp (compact_words hT z hb n₀ N)
  have ht := encoded_continuous hT S hp z β n₀ N
  exact (Equiv.ofBijective _ (encoded_bijective hT S z β n₀ N)).toHomeomorphOfContinuousClosed
    ht ht.isClosedMap

end Flows.Billiards3D.Section.Orbit
end

/- Split the canonical word at index zero. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {z w u : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- Two canonical words agreeing through zero agree literally. -/
theorem Canonical.literal (hw : Canonical z β n₀ N w) (hu : Canonical z β n₀ N u)
    {A : Set ℤ} (h₀ : 0 ∈ A) (h : Agree w u A) : EqOn w.ball u.ball A := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  have hh := (ha 0 h₀).2
  rw [hw.ball,hu.ball] at hh
  have hz : a = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  subst a
  exact fun i hi => Prod.ext (ha i hi).1.symm ((ha i hi).2.trans (add_zero _)).symm

/-- Future and past coordinates including the central ball. -/
def rightWord (b : words z β n₀ N) : ℕ → Polygon.Label T := fun n => b.val n

/-- Left word. -/
def leftWord (b : words z β n₀ N) : ℕ → Polygon.Label T := fun n => b.val (-(n:ℤ))

/-- Futures. -/
def futures (z : Orbit T) (β : ℝ) (n₀ N : ℕ) :=
  range (rightWord (z := z) (β := β) (n₀ := n₀) (N := N))

/-- Pasts. -/
def pasts (z : Orbit T) (β : ℝ) (n₀ N : ℕ) :=
  range (leftWord (z := z) (β := β) (n₀ := n₀) (N := N))

/-- Halves. -/
def halves (b : words z β n₀ N) : futures z β n₀ N × pasts z β n₀ N :=
  (⟨rightWord b,b,rfl⟩,⟨leftWord b,b,rfl⟩)

/-- Continuous right. -/
theorem continuous_right : Continuous (rightWord (z := z) (β := β) (n₀ := n₀) (N := N)) :=
  continuous_pi (fun i => (continuous_apply (i:ℤ)).comp continuous_subtype_val)

/-- Continuous left. -/
theorem continuous_left : Continuous (leftWord (z := z) (β := β) (n₀ := n₀) (N := N)) :=
  continuous_pi (fun i => (continuous_apply (-(i:ℤ))).comp continuous_subtype_val)

/-- Continuous halves. -/
theorem continuous_halves : Continuous (halves (z := z) (β := β) (n₀ := n₀) (N := N)) :=
  (continuous_right.subtype_mk _).prodMk (continuous_left.subtype_mk _)

/-- Compact halves. -/
theorem compact_halves (hT : T.FiniteHorizon) (hb : 0 ≤ β) (z : Orbit T) (n₀ N : ℕ) :
    IsCompact (futures z β n₀ N) ∧ IsCompact (pasts z β n₀ N) := by
  have := isCompact_iff_compactSpace.mp (compact_words hT z hb n₀ N)
  exact ⟨isCompact_range continuous_right,isCompact_range continuous_left⟩

/-- Halves injective. -/
theorem halves_injective : Function.Injective (halves (z := z) (β := β) (n₀ := n₀) (N := N)) := by
  intro b c he
  apply Subtype.ext
  funext i
  rcases le_total 0 i with hi|hi
  · have hh : rightWord b = rightWord c := congrArg (fun p => p.1.val) he
    simpa only [rightWord,Int.toNat_of_nonneg hi] using congrFun hh i.toNat
  have hh : leftWord b = leftWord c := congrArg (fun p => p.2.val) he
  simpa only [leftWord,Int.toNat_of_nonneg (neg_nonneg.mpr hi),neg_neg] using congrFun hh (-i).toNat

/-- Existence of a crossing inside the tested cylinder. -/
def ProductWords (z : Orbit T) (β : ℝ) (n₀ N : ℕ) : Prop :=
  ∀ w u : Orbit T, w.InQ z β n₀ N → u.InQ z β n₀ N →
    ∃ v : Orbit T, v.InQ z β n₀ N ∧ Agree w v (Iic 0) ∧ Agree u v (Ici 0)

/-- Bilateral exchange makes the symbolic chart onto. -/
theorem halves_surjective (hw : ProductWords z β n₀ N) :
    Function.Surjective (halves (z := z) (β := β) (n₀ := n₀) (N := N)) := by
  rintro ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩⟩
  obtain ⟨v,hv,hl,hr⟩ := hw _ _ (decode_canonical b).inQ (decode_canonical a).inQ
  obtain ⟨c,hc⟩ := translated hv.1
  have hq : Canonical z β n₀ N (v.translate c) :=
    ⟨hc,good_of_agree hv.2 (v.translate_agree c univ)⟩
  let p : words z β n₀ N := ⟨(v.translate c).ball,v.translate c,hq,rfl⟩
  refine ⟨p,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change rightWord p = rightWord a
    have he := hq.literal (decode_canonical a) (by simp : (0:ℤ) ∈ Ici 0)
      ((v.translate_agree c _).symm.trans hr.symm)
    funext i
    have hh := he (show (i:ℤ) ∈ Ici 0 by simp)
    rw [decode_ball] at hh
    exact hh
  change leftWord p = leftWord b
  have he := hq.literal (decode_canonical b) (by simp : (0:ℤ) ∈ Iic 0)
    ((v.translate_agree c _).symm.trans hl.symm)
  funext i
  have hh := he (show -(i:ℤ) ∈ Iic 0 by simp)
  rw [decode_ball] at hh
  exact hh

/-- Homeomorphism from the product of the two projections. -/
def chart (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    (hb : 0 ≤ β) (hw : ProductWords z β n₀ N) :
    (futures z β n₀ N × pasts z β n₀ N) ≃ₜ cylinder S z β n₀ N := by
  have := isCompact_iff_compactSpace.mp (compact_words hT z hb n₀ N)
  let e := Equiv.ofBijective _ ⟨halves_injective,halves_surjective hw⟩
  exact (e.toHomeomorphOfContinuousClosed continuous_halves continuous_halves.isClosedMap).symm.trans
    (coding hT S hp z hb n₀ N)

/-- Chart halves. -/
theorem chart_halves (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    (hb : 0 ≤ β) (hw : ProductWords z β n₀ N) (a : words z β n₀ N) :
    chart hT S hp hb hw (halves a) = encodedPoint S a := by
  let e := Equiv.ofBijective _ ⟨halves_injective,halves_surjective hw⟩
  change encodedPoint S (e.symm (e a)) = encodedPoint S a
  rw [e.symm_apply_apply]

end Flows.Billiards3D.Section.Orbit
end
