import Flows.Billiards3D.GrazingLimits.UniqueMark
import Flows.Billiards3D.GrazingLimits.ContactLocal

/-! # One incoming branch for all nearby marked trajectories -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

variable {b : Label T} {j : ℕ}

/-- The same incoming ray reaches the same tangency, since a fixed ray
has at most one perpendicular foot on the specified sphere. -/
theorem Converges.sole_transfer {d : ℕ → Orbit T} {y : Positions} {u : Word T}
    (hx : Converges a x z) (hy : Converges d y u)
    (h0 : state x 0 = state y 0) (hm : Sole T x j b) : Sole T y j b := by
  have hn : ∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T x l c := by
    intro l hl c hc
    have := (hx.only_mark hm hc).1
    omega
  have hone : ∀ c : Label T, IncomingMark T x j c → c = b :=
    fun c hc => (hx.only_mark hm hc).2
  obtain ⟨t,ht,hg,hf⟩ := hm
  have hmark : IncomingMark T x j b := ⟨t,⟨ht,hg.time.2⟩,hg.sphere,hg.perp⟩
  obtain ⟨⟨s,hs,hb,hp⟩,_,ha⟩ := hx.sync hy h0 hmark hn hone
  have he := ha j le_rfl
  have hq : x j = y j := congrArg Prod.fst he
  have hv : velocity x j = velocity y j := congrArg Prod.snd he
  have hu := velocity_unit (hy.positive j)
  have ht' := hg.perp
  rw [hq,hv] at ht'
  have heq : t = s := by
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at ht' hp
    linarith only [ht',hp]
  rw [heq,he] at hf
  exact ⟨s,hs.1,⟨⟨hs.1.le,hs.2⟩,hb,hp⟩,hf⟩

/-- The rejected flight is either the flight approaching the tangency or
the flight just after its insertion. In either case the incoming test applies. -/
theorem sole_sheet (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (N : ℕ) (hm : Sole T x j b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Orbit T, dist (w.col 0) (state x 0) < δ →
      (∀ l : ℕ, l ≤ j → w.ball l = z l) ∧ ∀ i : ℕ, i ≤ N → ∀ s : ℝ, 0 < s → s < δ →
      ¬ Margins w i s → j ≤ i ∧ i ≤ j+1 ∧
      |tanH (T.ctr b.1 b.2) (T.radius b.1) (w.col j)| < s := by
  apply sheet_neighborhood hT hx hp N j b
  intro d y u hy h0 l c h
  obtain ⟨hl,hc⟩ := hy.only_mark (hx.sole_transfer hy h0 hm) h
  exact ⟨by omega,hc⟩

/-- A grazing in the opposite direction leaves every fixed future
prefix clear on some neighborhood. -/
theorem sole_clear (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (n₀ : ℕ) (hm : Sole T x i b) (hi : i < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Orbit T, dist (w.col 0) (state x 0) < δ →
      (∀ l : ℕ, l ≤ n₀ → w.ball l = z l) ∧ ∀ l : ℕ, l < n₀ → Margins w l δ := by
  apply clear_neighborhood hT hx hp n₀
  intro l _ c hc
  have := (hx.only_mark hm hc).1
  omega

end Flows.Billiards3D.Section.Polygon
end
