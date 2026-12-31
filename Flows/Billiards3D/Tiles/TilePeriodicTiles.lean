import Flows.Billiards3D.Tiles.TileUniformTiles
import Flows.Billiards3D.Tiles.TileLocalCubes
import Flows.Billiards3D.Exchange.Regular

/-! # TilePeriodicTiles -/

open Billiard3D Real MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion Tiles
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {L lam γ : ℝ} {n₀ : ℕ}

set_option maxHeartbeats 700000 in
/-- For Lemma 21.4. On the periodic coded blocks the two
volume constants precede the spacing and central length.
The family in each block works for every distance multiplier. -/
theorem tiles (hw : W.center = z.atSection 0) (hF : W.F = frames z)
    (hp : PairRates T L lam) {K : ℝ} (hK : 3*(1+Section.offset T) ≤ K) (hk : 1 ≤ K) :
    let S := periodic hT
    let U := W.chart S hK
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
    ∀ᶠ N : ℕ in atTop, ∀ d : Coded S z γ n₀ N L lam,
      ∀ {κ a β C : ℝ} {Q : d.block.I × d.block.J → ℝ},
      Choice κ a β → 0 < κ → d.block.Q1 Q C → 1 ≤ C → d.block.Q7In Q κ a U 2 →
    ∀ᶠ q : ℝ in 𝓝[>] 0,
      ∃ (F : Set (Index × Index))
        (P : Tiles.Family d.block U F (side β q) (width β q) (2*K*side β q^(1+κ))),
        Finite P.Key ∧ Pairwise (fun i j => Disjoint (P.piece i) (P.piece j)) ∧
        (∀ k, P.piece k ⊆ d.block.Q ∩ U.coord ⁻¹' cube (base (side β q) k.val.1) (side β q)) ∧
        (∀ k : P.Key, MeasurableSet (P.piece k) ∧
          (flat S).real (P.piece k) ∈ Icc (c*width β q ^ 4) (D*width β q ^ 4) ∧
          d.block.Prepared U κ (side β q) (width β q) (lower β q) (c/D/C^2) (D/c*C^2)
          (P.X k.val.1) (P.Y k.val.1) (corner (width β q) k.val.2.1) (corner (width β q) k.val.2.2)
          ((Prod.fst '' d.block.patch U (base (side β q) k.val.1) (side β q)) ∩
            P.X k.val.1 ⁻¹' square (corner (width β q) k.val.2.1) (width β q))
          ((Prod.snd '' d.block.patch U (base (side β q) k.val.1) (side β q)) ∩
            P.Y k.val.1 ⁻¹' square (corner (width β q) k.val.2.2) (width β q))) ∧
        (flat S).real (d.block.Q \ P.union) ≤ q^(Choice.exponent a β) ∧
        (flat S).real (P.boundary (upper β q)) ≤ q^(Choice.exponent a β) ∧
        (∀ j : F, d.block.SmallCube Q U κ (side β q) (base (side β q) j) ∧
          d.block.AtPatch U (base (side β q) j) κ (side β q)
          (P.affine j) (P.X j) (P.Y j)) ∧
        ∀ W : ℝ, 0 ≤ W → ∃ E : Set (Phase T), (flat S).real E ≤
          ((2+4*D/c)*(K^2*W+2))*q^(Choice.exponent a β) ∧
          ∀ k k' : P.Key, k ≠ k' → ∀ x ∈ P.piece k, ∀ y ∈ P.piece k',
            dist x y ≤ W*upper β q → x ∈ E := by
  intro S U
  obtain ⟨R,_,hR,_,_,l,r,hl,hl',hr,hr',hv,hx⟩ :=
    W.local_cubes (β := γ) (n₀ := n₀) hT hw hF hp hK
  have hK' := zero_lt_one.trans_le hk
  have hc := ENNReal.toReal_pos hl.ne' hl'.ne
  have hd := ENNReal.toReal_pos hr.ne' hr'.ne
  have hn : flat S univ = 1 := flat_one hT _
  have : IsFiniteMeasure (flat S) := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  have hu : (flat S).real univ = 1 := by rw [measureReal_def,hn,ENNReal.toReal_one]
  refine ⟨l.toReal/(32*K^4),16*r.toReal*K^4,by positivity,by positivity,?_⟩
  filter_upwards [hx] with N hx'
  intro d κ a β C Q h hκ hq hC h₇
  filter_upwards [uniform_tiles d h hκ hq hC h₇ hk hl hl'.ne hr hr'.ne hu
    (regular_full hT) hv hR (hx' d)] with q hh
  obtain ⟨F,P,hp',hm,hs,hb,hi,hw'⟩ := hh
  refine ⟨F,P,hp',P.disjoint,?_,hm,hs,hb,hi,?_⟩
  · intro k x hm'
    exact ⟨(P.member k hm').1,cell_subset _ _ (P.cell_mem k hm')⟩
  rw [show 4*(16*r.toReal*K^4) = 64*r.toReal*K^4 by ring]
  exact hw'

end Flows.Billiards3D.Section.Window.Data
