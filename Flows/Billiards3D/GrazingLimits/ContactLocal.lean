import Flows.Billiards3D.GrazingLimits.ContactNear

/-! # A single signed test at every sufficiently nearby regular center -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

/-- Every small margin at bounded depth comes from one incoming signed test.
The finite word is fixed only up to the start of the affected flight. -/
theorem sheet_neighborhood (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (N j : ℕ) (b : Label T)
    (hm : ∀ {d : ℕ → Orbit T} {y : Positions} {u : Word T}, Converges d y u →
      state x 0 = state y 0 → ∀ l : ℕ, ∀ c : Label T, IncomingMark T y l c → l = j ∧ c = b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Orbit T, dist (w.col 0) (state x 0) < δ →
      (∀ l : ℕ, l ≤ j → w.ball l = z l) ∧ ∀ i : ℕ, i ≤ N → ∀ s : ℝ, 0 < s → s < δ →
      ¬ Margins w i s → j ≤ i ∧ i ≤ j+1 ∧
      |tanH (T.ctr b.1 b.2) (T.radius b.1) (w.col j)| < s := by
  have hn : ∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T x l c :=
    fun l hl c h => hl.ne (hm hx rfl l c h).1
  let P (w : Orbit T) (s : ℝ) := (∀ l : ℕ, l ≤ j → w.ball l = z l) ∧
    ∀ i : ℕ, i ≤ N → ¬ Margins w i s → j ≤ i ∧ i ≤ j+1 ∧
      |tanH (T.ctr b.1 b.2) (T.radius b.1) (w.col j)| < s
  have he : ∀ {d : ℕ → Orbit T} {y : Positions} {u : Word T}, Converges d y u →
      state x 0 = state y 0 → ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) →
      ∀ᶠ n in atTop, P (d n) (s n) := by
    intro d y u hy h0 s hs
    have hp' : state y 0 ∈ T.MPos := h0 ▸ hp
    refine (hx.labels_near hy h0 hn).and ?_
    refine (eventually_all_finite (finite_Iic N)).mpr ?_
    intro i _
    filter_upwards [hy.nonnegative_localize hT hp' hs i] with n hl
    intro hf
    obtain ⟨l,h1,h2,c,hc,ht⟩ := hl hf
    obtain ⟨rfl,rfl⟩ := hm hy h0 l c hc
    exact ⟨h1,h2,ht⟩
  obtain ⟨δ,hδ,hnear⟩ := near_of_marked hT x P he
  exact ⟨δ,hδ,fun w hw => ⟨(hnear w hw δ hδ le_rfl).1,
    fun i hi s hs hδ' => (hnear w hw s hs hδ'.le).2 i hi⟩⟩

/-- A prefix with no grazing persists with a positive common margin,
without restricting subsequent collisions. -/
theorem clear_neighborhood (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (n₀ : ℕ)
    (hn : ∀ l : ℕ, l < n₀ → ∀ c : Label T, ¬ IncomingMark T x l c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Orbit T, dist (w.col 0) (state x 0) < δ →
      (∀ l : ℕ, l ≤ n₀ → w.ball l = z l) ∧ ∀ i : ℕ, i < n₀ → Margins w i δ := by
  let P (w : Orbit T) (s : ℝ) := (∀ l : ℕ, l ≤ n₀ → w.ball l = z l) ∧
    ∀ i : ℕ, i < n₀ → Margins w i s
  have he : ∀ {d : ℕ → Orbit T} {y : Positions} {u : Word T}, Converges d y u →
      state x 0 = state y 0 → ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) →
      ∀ᶠ n in atTop, P (d n) (s n) := by
    intro d y u hy h0 s hs
    have hp' : state y 0 ∈ T.MPos := h0 ▸ hp
    have hc := (hx.sync_clear hy h0 hn).1
    refine (hx.labels_near hy h0 hn).and ?_
    refine (eventually_all_finite (finite_Iio n₀)).mpr ?_
    intro i hi
    filter_upwards [hy.nonnegative_localize hT hp' hs i] with n hl
    by_contra hf
    obtain ⟨l,h1,_,c,hc',_⟩ := hl hf
    exact hc l (lt_of_le_of_lt h1 hi) c hc'
  obtain ⟨δ,hδ,hnear⟩ := near_of_marked hT x P he
  exact ⟨δ,hδ,fun w hw => hnear w hw δ hδ le_rfl⟩

end Flows.Billiards3D.Section.Polygon
end
