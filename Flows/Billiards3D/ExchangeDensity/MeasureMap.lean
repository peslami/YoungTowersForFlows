import Flows.Billiards3D.ExchangeDensity.MeasureSwap
import Flows.Billiards3D.Endpoints.EndpointChart

/-! # Measurable finite exchange on the shifted collision section

Use the centered endpoint charts of the two actual words. On each pair of
finite patterns the new middle point is read from the switched endpoint chart.
The construction is simultaneous over all input patterns with one fixed
central lift and does not require the two patterns to agree elsewhere.
-/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {n : ℕ} {o : Label T}
local notation "X" => E3 × E3

private theorem pattern_unique (hT : T.FiniteHorizon) {a b : Pattern o n} {x : X}
    (ha : x ∈ finiteWindow (restore a) n) (hb : x ∈ finiteWindow (restore b) n) : a = b := by
  have h := window_labels hT ((restore_zero a).trans (restore_zero b).symm) ha hb
  refine Subtype.ext (funext fun i => ?_)
  exact (restore_val a i).symm.trans ((h i (inside_iff.mpr i.property)).trans (restore_val b i))

private theorem measurable_half (hT : T.FiniteHorizon) (o : Label T) (hn : 0 < n) :
    ∃ g : (X × X) → X, Measurable g ∧
    ∀ w u : Orbit T, w.ball 0 = o → u.ball 0 = o →
    ∀ p : States, Crossed (some n) w u p →
      g (midState w,midState u) = periodic (splice w u) (p 0) := by
  classical
  let I := Pattern o n × Pattern o n
  have : Countable I := by unfold I Pattern; infer_instance
  let a₀ : Pattern o n := ⟨fun _ => o,rfl⟩
  have : Nonempty I := ⟨(a₀,a₀)⟩
  let U (j : I) := finiteWindow (restore j.1) n ×ˢ finiteWindow (restore j.2) n
  have hU (j : I) : MeasurableSet (U j) :=
    (finiteWindow_measurable hT _ _).prod (finiteWindow_measurable hT _ _)
  let F (z : Word T) := (finiteWindow z n).piecewise (endpointChart z n) (fun _ => (0 : X))
  have hF (z : Word T) : Measurable (F z) :=
    (chart_continuous hT z n).measurable_piecewise continuousOn_const
      (finiteWindow_measurable hT _ _)
  choose W hW _ hInv using fun z : Word T => finite_inverse hT z hn
  let G (j : I) (p : X × X) :=
    W (switched (restore j.1) (restore j.2)) ((F (restore j.1) p.1).1,(F (restore j.2) p.2).2)
  have hG (j : I) : Measurable (G j) :=
    (hW _).comp (((hF (restore j.1)).comp measurable_fst).fst.prodMk
      ((hF (restore j.2)).comp measurable_snd).snd)
  have hpair : Pairwise fun i j => EqOn (G i) (G j) (U i ∩ U j) := by
    intro i j hij p hp
    exact (hij (Prod.ext (pattern_unique hT hp.1.1 hp.2.1)
      (pattern_unique hT hp.1.2 hp.2.2))).elim
  obtain ⟨g,hg,hg'⟩ := exists_measurable_piecewise U hU G hG hpair
  refine ⟨g,hg,?_⟩
  intro w u hw hu p hp
  obtain ⟨a,ha⟩ := restore_cover w hw n
  obtain ⟨b,hb⟩ := restore_cover u hu n
  have matched {f : Pattern o n} {v : Orbit T} (hv : v.ball 0 = o)
      (hh : midState v ∈ finiteWindow (restore f) n) : Matches (restore f) n v := by
    have hi : Matches v.ball n v := fun _ _ => rfl
    exact window_labels hT (hv.trans (restore_zero f).symm) ⟨v.col,hi.segment,rfl⟩ hh
  have hm := matched hw ha
  have hm' := matched hu hb
  have hs : Segment (some n) T (switched (restore a) (restore b)) p :=
    ⟨fun i hi => by rw [← splice_labels hm hm' i hi]; exact hp.sphere i hi,
      hp.outgoing,hp.hit,hp.clear,hp.step⟩
  have hh {f : Pattern o n} {v : Orbit T} (hh : midState v ∈ finiteWindow (restore f) n)
      (hv : Matches (restore f) n v) : F (restore f) (midState v) = positions v n := by
    unfold F
    rw [Set.piecewise,ite_eq_left hh,midState_eq hv]
    exact chart_segment hT hv.segment
  rw [hg' (a,b) (show (midState w,midState u) ∈ U (a,b) from ⟨ha,hb⟩)]
  change W (switched (restore a) (restore b))
    ((F (restore a) (midState w)).1,(F (restore b) (midState u)).2) = _
  have he := hInv _ p hs
  obtain ⟨hl,hr⟩ := hp.ends n rfl
  rw [hl,hr] at he
  rw [hh ha hm,hh hb hm']
  refine he.trans ?_
  rw [periodic,periodic,splice_labels hm hm' 0 (inside_zero n)]

/-- The value of the measurable map on any pair with two finite crossings. -/
structure RealizesSwap (o : Label T) (n : ℕ) (f : (X × X) → (X × X)) : Prop where
  measurable : Measurable f
  apply : ∀ w u : Orbit T, w.ball 0 = o → u.ball 0 = o →
    ∀ p q : States, Crossed (some n) w u p → Crossed (some n) u w q →
    f (midState w,midState u) = (periodic (splice w u) (p 0),periodic (splice u w) (q 0))

theorem finite_map (hT : T.FiniteHorizon) (o : Label T) (hn : 0 < n) :
    ∃ f, RealizesSwap o n f := by
  obtain ⟨g,hg,he⟩ := measurable_half hT o hn
  exact ⟨fun p => (g p,g p.swap),hg.prodMk (hg.comp measurable_swap),
    fun w u hw hu p q hp hq => Prod.ext (he w u hw hu p hp) (he u w hu hw q hq)⟩

/-- Domination of the pushforward at a fixed positive depth. All input
crossings are required only on the measurable set used for restriction. -/
theorem finite_map_domination (hT : T.FiniteHorizon) {n : ℕ} (hn : 0 < n) {o : Label T}
    {A : Set (X × X)} {K : ℝ}
    (hA : MeasurableSet A)
    (hc : ∀ᵐ p ∂(T.muFlat (offset T)).prod (T.muFlat (offset T)), p ∈ A →
      overBall o p.1 ∧ overBall o p.2)
    (h : ∀ w u : Orbit T, w.ball 0 = o → u.ball 0 = o → (midState w,midState u) ∈ A →
      (∃ p, Crossed (some n) w u p) ∧ (∃ p, Crossed (some n) u w p) ∧
      ∀ x y : Orbit T, Swapped w u n x → Swapped u w n y →
        endDensity w n * endDensity u n ≤ K * (endDensity x n * endDensity y n)) :
    ∃ f, RealizesSwap o n f ∧
      Measure.map f (((T.muFlat (offset T)).prod (T.muFlat (offset T))).restrict A) ≤
        ENNReal.ofReal K • ((T.muFlat (offset T)).prod (T.muFlat (offset T))) := by
  obtain ⟨f,hf⟩ := finite_map hT o hn
  refine ⟨f,hf,Measure.le_iff.mpr ?_⟩
  intro B hB
  rw [Measure.map_apply hf.measurable hB,Measure.restrict_apply (hf.measurable hB),
    smul_apply,smul_eq_mul]
  refine finite_domination hT hn ((hf.measurable hB).inter hA) hB
    (o := o) (by filter_upwards [hc] with p hp using fun h => hp h.2) ?_
  rintro w u hw hu ⟨hB',hA'⟩
  obtain ⟨hp,hq,hr⟩ := h w u hw hu hA'
  refine ⟨hp,hq,?_⟩
  intro x y hx hy
  have hm : Interior (some n) 0 := by intro m h; cases h; omega
  have hx' : Crossed (some n) w u x.col :=
    ⟨hx.labels.segment,hm,hw.trans hu.symm,fun m he => by cases he; exact ⟨hx.start,hx.finish⟩⟩
  have hy' : Crossed (some n) u w y.col :=
    ⟨hy.labels.segment,hm,hu.trans hw.symm,fun m he => by cases he; exact ⟨hy.start,hy.finish⟩⟩
  refine ⟨?_,hr x y hx hy⟩
  rw [mem_preimage,hf.apply w u hw hu _ _ hx' hy',← midState_eq hx.labels,
    ← midState_eq hy.labels] at hB'
  exact hB'

end Flows.Billiards3D.Section.Polygon
end
