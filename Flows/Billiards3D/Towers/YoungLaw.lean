import Flows.Billiards3D.Towers.WordFamily
import Flows.Billiards3D.Towers.JoinSimultaneous
import Flows.Framework.Suspension.RectangleStructure

/-! # The invariant rectangle law for the supported collision branches -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section.Branches
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} {R : Steps S} [MetricSpace A.I] [MetricSpace A.J]
    {ι : Type} {γ K : ℝ} {k : ℕ} (P : Branches A R ι γ k)

/-- Clocks on the supported strips.
The time at the unstable origin is read at the arriving past. -/
def data (u : A.I) (v : A.J) (U : ℝ) : BranchData A.first.support A.J ι where
  shift x y := A.a x.val v y - (A.b y u x.val - U)
  inverse := P.inv
  stable := P.e
  timeS x := A.futureTime R v x.val
  timeU i y := A.pastTime R u U (P.e i y)

/-- Recover the departing pair on every branch. -/
theorem recover (i : ι) (x : A.first.support) (y : A.J) :
    A.revisit R.prev (x.val,P.e i y) = ((P.inv i x).val,y) := by
  have hh := P.hit i _ (P.inside i x) y
  have he := (A.revisit_inv R.next_maps R.prev_next ((P.positive i).trans_eq hh.symm)).2
  rw [P.revisit i _ (P.inside i x) y,P.right] at he
  exact he

/-- Disjoint images in the past coordinate. -/
theorem separate (x : A.first.support) :
    Pairwise (fun i j => Disjoint (range (P.e i)) (range (P.e j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ ⟨v,he⟩
  have h := P.recover j x v
  rw [he,P.recover] at h
  have hx : P.inv i x = P.inv j x := Subtype.ext (congrArg Prod.fst h)
  exact Set.disjoint_left.mp (P.disjoint hij) (P.inside i x) (hx.symm ▸ P.inside j x)

variable [BorelSpace A.I] [SecondCountableTopology A.I]

omit [MetricSpace A.J] in
/-- Projection to the two supported marginals.
Inclusion into the original future space is a measurable embedding. -/
theorem marginals {H : A.I × A.J → ℝ} (h₁ : A.Q1 H K) :
    MeasurePreserving Prod.fst (A.retained H) (Support.core A.first) ∧
    MeasurePreserving Prod.snd (A.retained H) A.second := by
  have hm := A.include_mass h₁
  refine ⟨⟨measurable_fst,(Support.embedded A.first).map_injective ?_⟩,⟨measurable_snd,?_⟩⟩
  · rw [(Support.inclusion A.first).map_eq,Measure.map_map measurable_subtype_coe measurable_fst,
      show Subtype.val ∘ Prod.fst = Prod.fst ∘ A.includePair from rfl,
      ← Measure.map_map measurable_fst hm.measurable,hm.map_eq]
    rfl
  change (A.retained H).map (Prod.snd ∘ A.includePair) = A.second
  rw [← Measure.map_map measurable_snd hm.measurable,hm.map_eq]
  rfl

/-- Rectangle law. The return on the entire product
has a measurable inverse on a set of full measure. The strip identities
and disjointness used in the proof hold pointwise. -/
theorem law (hT : T.FiniteHorizon) {H : A.I × A.J → ℝ} (h₁ : A.Q1 H K)
    (hK : 0 < K) (u : A.first.support) (v : A.J) (U : ℝ) :
    RectangleLaw (P.data u.val v U) P.F P.strip (A.advance R u)
      (Support.core A.first) A.second (A.retained H) (H ∘ A.includePair) := by
  obtain ⟨hf,hs⟩ := marginals h₁
  obtain ⟨ha,_,hb⟩ := A.invertible R hT h₁ u univ MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ => trivial)
  refine ⟨hf,hs,rfl,h₁.2.2.2.2.1.comp A.include_meas.measurable,
    fun p => (inv_pos.mpr hK).trans_le (h₁.2.2.2.2.2.1 _).1,
    P.measurable,P.cover,fun i => (P.mass i).ne',?_,?_,P.invariant.measurable,
    P.e_meas,P.inv_meas,P.inside,P.right,P.left,?_,ha,?_⟩
  · intro i j hij
    change Support.core A.first (P.strip i ∩ P.strip j) = 0
    rw [disjoint_iff_inter_eq_empty.mp (P.disjoint hij),measure_empty]
  · intro i j hij
    change A.second (range (P.e i) ∩ range (P.e j)) = 0
    rw [disjoint_iff_inter_eq_empty.mp (P.separate u hij),measure_empty]
  · intro i
    apply Filter.Eventually.of_forall
    rintro ⟨x,y⟩ hx
    change (Support.cut A.first u (A.revisit R.next (x.val,y)).1,
      (A.revisit R.next (x.val,y)).2) = (P.F x,P.e i y)
    rw [P.revisit i x hx]
    exact Prod.ext (Support.cut_val _ _ _) rfl
  exact ⟨{p | A.retreat R u univ (A.advance R u p) = p},hb,
    fun a ha' b hb' he => ha'.symm.trans ((congrArg (A.retreat R u univ) he).trans hb')⟩

end Flows.Billiards3D.Section.Branches
