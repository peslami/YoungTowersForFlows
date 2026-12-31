import Flows.Billiards3D.Tiles.TileSupport

/-! # The box estimates for the billiard Young structure -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- Box families at all sufficiently small scales.
The two coordinate readings are fixed on each chart cube. -/
def Block.Tiled (A : Block S) {K : ℝ} (U : Chart S K) (Q : A.I × A.J → ℝ)
    (κ a β C c D : ℝ) : Prop :=
  ∀ᶠ q : ℝ in 𝓝[>] 0,
    ∃ (F : Set (Index × Index))
      (P : Tiles.Family A U F (side β q) (width β q) (2*K*side β q^(1+κ))),
      Finite P.Key ∧ Pairwise (fun i j => Disjoint (P.piece i) (P.piece j)) ∧
      (∀ k, P.piece k ⊆ A.Q ∩ U.coord ⁻¹' cube (Tiles.base (side β q) k.val.1) (side β q)) ∧
      (∀ k : P.Key, MeasurableSet (P.piece k) ∧
        (flat S).real (P.piece k) ∈ Icc (c*width β q ^ 4) (D*width β q ^ 4) ∧
        A.Prepared U κ (side β q) (width β q) (lower β q) (c/D/C^2) (D/c*C^2)
        (P.X k.val.1) (P.Y k.val.1) (corner (width β q) k.val.2.1) (corner (width β q) k.val.2.2)
        ((Prod.fst '' A.patch U (Tiles.base (side β q) k.val.1) (side β q)) ∩
          P.X k.val.1 ⁻¹' square (corner (width β q) k.val.2.1) (width β q))
        ((Prod.snd '' A.patch U (Tiles.base (side β q) k.val.1) (side β q)) ∩
          P.Y k.val.1 ⁻¹' square (corner (width β q) k.val.2.2) (width β q))) ∧
      (flat S).real (A.Q \ P.union) ≤ q^(Choice.exponent a β) ∧
      (flat S).real (P.boundary (Tiles.upper β q)) ≤ q^(Choice.exponent a β) ∧
      (∀ j : F, A.SmallCube Q U κ (side β q) (Tiles.base (side β q) j) ∧
        A.AtPatch U (Tiles.base (side β q) j) κ (side β q)
        (P.affine j) (P.X j) (P.Y j)) ∧
      ∀ W : ℝ, 0 ≤ W → ∃ E : Set (M), (flat S).real E ≤
        ((2+4*D/c)*(K^2*W+2))*q^(Choice.exponent a β) ∧
        ∀ k k' : P.Key, k ≠ k' → ∀ x ∈ P.piece k, ∀ y ∈ P.piece k',
          dist x y ≤ W*Tiles.upper β q → x ∈ E

set_option maxHeartbeats 1100000 in
/-- For Lemma 21.4. Uniform selection with the tower.
The box exponent, the loss exponent and the constants for the
section volume precede both spacing and cylinder depth. -/
theorem tiled_towers (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ C lam β γ K κ a₀ c₅ c : ℝ, PairRates T C lam ∧ 0 < β ∧ β < lam/2 ∧
      ∃ hγ : 0 < γ, 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 0 < c₅ ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∃ (W : Window.Data T) (hl : 3*(1+offset T) ≤ K),
        W.center = z.atSection 0 ∧ W.F = Window.frames z ∧
        ∃ τ l u : ℝ, Choice κ a₀ τ ∧ 0 < Choice.exponent a₀ τ ∧ 0 < l ∧ 0 < u ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ D a r : ℝ, 1 ≤ D ∧ 0 < a ∧ 0 < r ∧ ∃ G : d.block.I × d.block.J → ℝ,
            d.block.Q1 G D ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧
            d.block.Q4 a r D ∧ d.block.Q5 γ c₅ D ∧ d.block.Q6 G γ D ∧
            d.block.Q7In G κ a₀ (W.chart (periodic hT) hl) 2 ∧
            d.block.Q8 (flow hT) c D ∧ d.Carries hγ G k ∧
            d.block.Tiled (W.chart (periodic hT) hl) G κ a₀ τ D l u := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,
    n₀,hn,z,hz,W,hl,hw,hf,h⟩ := towers_of_mixing hT hm
  obtain ⟨τ,hτ⟩ := Tiles.choose hκ ha
  obtain ⟨l,u,hL,hU,ht⟩ := W.tiles (n₀ := n₀) (γ := β) hT hw hf hp hl hK
  refine ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,
    n₀,hn,z,hz,W,hl,hw,hf,τ,l,u,hτ,hτ.exponents.1,hL,hU,fun k => ?_⟩
  filter_upwards [h k,ht] with N hN hs
  obtain ⟨d,D,a,r,hD,ha',hr,G,h₁,h₂,h₃,h₄,hq₅,h₆,h₇,h₈,hy⟩ := hN
  exact ⟨d,D,a,r,hD,ha',hr,G,h₁,h₂,h₃,h₄,hq₅,h₆,h₇,h₈,hy,hs d hτ hκ h₁ hD h₇⟩

end Flows.Billiards3D.Section
