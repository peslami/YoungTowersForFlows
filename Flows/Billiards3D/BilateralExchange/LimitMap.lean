import Flows.Billiards3D.BilateralExchange.Junction
import Flows.Billiards3D.BilateralExchange.PushLimit

/-! # The limiting map in shifted collision coordinates -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

local notation "Z" => (X × X)
variable {b B r C : ℝ} {f : ℕ → Z → Z}

def pairMeasure (T : Table) := (T.muFlat (offset T)).prod (T.muFlat (offset T))

def Identifies (w u : Orbit T) (b B r : ℝ) (z : Z) : Prop :=
  ∃ v y : Orbit T, Junction w u v b B r ∧ Junction u w y b B r ∧
    z = (midState v,midState y)

theorem pair_limit (hw : w.ball 0 = o) (hu : u.ball 0 = o)
    (h : Junctions T e t α k b B r)
    (hp : (midState w,midState u) ∈ allDepths o e t α k)
    (hf : ∀ n : ℕ, 0 < n → RealizesSwap o n (f n)) :
    ∃ z, Identifies w u b B r z ∧
      Tendsto (fun n => f n (midState w,midState u)) atTop (𝓝 z) := by
  have g (n : ℕ) (hn : 0 < n) := (mem_pairDomain hw hu).mp (allDepths_iff.mp hp n hn)
  obtain ⟨v,hv,p,hp',ht⟩ := h w u g
  obtain ⟨y,hy,q,hq,hs⟩ := h u w (fun n hn => (g n hn).flip)
  refine ⟨_,⟨v,y,hv,hy,rfl⟩,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  have per (z : Word T) : Continuous (periodic z) := by unfold periodic flow0 tshift; fun_prop
  unfold midState
  rw [hv.word,hy.word]
  refine ((((per _).tendsto _).comp (tendsto_pi_nhds.mp ht 0)).prodMk_nhds
    (((per _).tendsto _).comp (tendsto_pi_nhds.mp hs 0))).congr' ?_
  exact Eventually.of_forall fun j =>
    ((hf _ (Nat.succ_pos j)).apply w u hw hu _ _ (hp' j) (hq j)).symm

/-- The finite maps and limiting map live on the same section. The conull
conclusion is quantified separately for each prescribed set. -/
structure LimitExchange (o : Label T) (e t α k b B r C : ℝ) (F : Z → Z) : Prop where
  domain : MeasurableSet (allDepths o e t α k)
  measurable : Measurable F
  outside : ∃ z, ∀ x ∉ allDepths o e t α k, F x = z
  identifies : ∀ w u : Orbit T, w.ball 0 = o → u.ball 0 = o →
    (midState w,midState u) ∈ allDepths o e t α k →
    Identifies w u b B r (F (midState w,midState u))
  approximants : ∃ f : ℕ → Z → Z,
    (∀ n : ℕ, 0 < n → RealizesSwap o n (f n) ∧
      Measure.map (f n) ((pairMeasure T).restrict (allDepths o e t α k)) ≤
        ENNReal.ofReal C • pairMeasure T) ∧
    ∀ x ∈ allDepths o e t α k, Tendsto (fun n => f n x) atTop (𝓝 (F x))
  dominated : Measure.map F ((pairMeasure T).restrict (allDepths o e t α k)) ≤
    ENNReal.ofReal C • pairMeasure T
  conull : ∀ Y : Set X, (∀ᵐ x ∂T.muFlat (offset T), x ∈ Y) →
    ∀ᵐ p ∂(pairMeasure T).restrict (allDepths o e t α k), (F p).1 ∈ Y ∧ (F p).2 ∈ Y

theorem assemble (hT : T.FiniteHorizon) (h : Junctions T e t α k b B r)
    (hf : ∀ n : ℕ, 0 < n → RealizesSwap o n (f n) ∧
      Measure.map (f n) ((pairMeasure T).restrict (allDepths o e t α k)) ≤
        ENNReal.ofReal C • pairMeasure T) :
    ∃ F, LimitExchange o e t α k b B r C F := by
  classical
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have : IsFiniteMeasure (pairMeasure T) := by unfold pairMeasure; infer_instance
  have hr (n : ℕ) (hn : 0 < n) := (hf n hn).1
  have ex (x : Z) : ∃ z, x ∈ allDepths o e t α k →
      Tendsto (fun n => f n x) atTop (𝓝 z) := by
    by_cases hx : x ∈ allDepths o e t α k
    · obtain ⟨w,u,hw,hu,rfl⟩ := references hT hx
      obtain ⟨z,_,ht⟩ := pair_limit hw hu h hx hr
      exact ⟨z,fun _ => ht⟩
    exact ⟨x,fun h' => (hx h').elim⟩
  choose g hg using ex
  obtain ⟨F,hF,he,ho,hd⟩ := push_limit (allDepths_meas hT)
    (fun n hn => (hr n hn).measurable) (fun n hn => (hf n hn).2) hg
  refine ⟨F,allDepths_meas hT,hF,ho,?_,⟨f,hf,fun x hx => by rw [he hx]; exact hg x hx⟩,
    hd,fun _ hy => conull_outputs hF hd hy⟩
  intro w u hw hu hx
  obtain ⟨z,hz,ht⟩ := pair_limit hw hu h hx hr
  rw [he hx,tendsto_nhds_unique (hg _ hx) ht]
  exact hz

end Flows.Billiards3D.Section.Polygon
end
