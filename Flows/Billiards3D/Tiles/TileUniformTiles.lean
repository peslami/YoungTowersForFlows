import Flows.Billiards3D.Tiles.TileFamilyRetained
import Flows.Billiards3D.Tiles.TileLossBound

/-! # TileUniformTiles -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}
variable {κ C w : ℝ} {H : A.I × A.J → ℝ}
variable [BorelSpace M] [IsFiniteMeasure (flat S)] {l r : ℝ≥0∞} {G : Set M}
    {z : Orbit T} {a β γ L lam R : ℝ} {n₀ N : ℕ}

set_option maxHeartbeats 900000 in
/-- The family in Lemma 21.4 on the coded block.
The same map and readings apply to all products of a cell.
The distance multiplier is chosen after the whole family. -/
theorem uniform_tiles (d : Coded S z γ n₀ N L lam)
    {Q : d.block.I × d.block.J → ℝ} (h : Choice κ a β)
    (hκ : 0 < κ) (hq : d.block.Q1 Q C) (hC : 1 ≤ C)
    (h₇ : d.block.Q7In Q κ a U 2) (hk : 1 ≤ K)
    (hl : 0 < l) (hl' : l ≠ ∞) (hr : 0 < r) (hr' : r ≠ ∞)
    (hn : (flat S).real univ = 1) (ha : ∀ᵐ x ∂flat S, x ∈ regular S)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hR : 0 < R)
    (hx : ∀ e : ℝ, 0 < e → e < R → ∀ p, (∃ x ∈ d.block.Q, U.coord x ∈ cube p e) →
      cube p e ⊆ U.target ∧ onSection U (cube p e) ⊆ G) :
    let c := l.toReal / (32*K^4)
    let D := 16*r.toReal*K^4
    ∀ᶠ q : ℝ in 𝓝[>] 0,
      ∃ (F : Set (Index × Index))
        (P : Family d.block U F (side β q) (width β q) (2*K*side β q^(1+κ))),
        Finite P.Key ∧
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
        ∀ W : ℝ, 0 ≤ W → ∃ E : Set M, (flat S).real E ≤
          ((2+64*r.toReal*K^4/c)*(K^2*W+2))*q^(Choice.exponent a β) ∧
          ∀ k k' : P.Key, k ≠ k' → ∀ x ∈ P.piece k, ∀ y ∈ P.piece k',
            dist x y ≤ W*upper β q → x ∈ E := by
  intro c D
  have hK := zero_lt_one.trans_le hk
  have hc : 0 < c := div_pos (ENNReal.toReal_pos hl.ne' hl') (by positivity)
  let ε := c/40000
  have hε : 0 < ε := by unfold ε; positivity
  let Z := 2+2*K^a
  filter_upwards [h.layout_sizes K R hR, h.fixed h₇ hk,
    h.loss_power Z ((r.toReal/ε)*Z) (8*r.toReal/l.toReal) K,
    h.strip_power K 1 (64*r.toReal*K^4/c)] with q h₁ h₂ h₃ h₄
  obtain ⟨hq₀,hq₁,he,he',heR,hw,hw',hw'',hs⟩ := h₁
  obtain ⟨herr,E,hE,hE',hgood⟩ := h₂
  have hb : 0 < width β q := Real.rpow_pos_of_pos hq₀ _
  have hbw : lower β q/200 ≤ width β q := by linarith only [hw,hw',hw'']
  have hd : 2*K*side β q^(1+κ) ≤ width β q/4 := by linarith only [herr,hbw]
  obtain ⟨F,_,hF,hdiscard⟩ :=
    selected_cells hK hq₀ hl hr' hε hv hE hE' h₇.1 (hx _ he heR)
  have hmeet (i) (hi : i ∈ F) : ∃ x ∈ d.block.Q, U.coord x ∈ cell (side β q) i := by
    obtain ⟨x,hx',hi'⟩ := (hF i hi).1
    exact ⟨x,hx'.1,hi'⟩
  have hcube (i) (hi : i ∈ F) :=
    hx _ he heR (base (side β q) i) (by
      obtain ⟨x,hx',hi'⟩ := hmeet i hi
      exact ⟨x,hx',cell_subset _ i hi'⟩)
  have htest (i) (hi : i ∈ F) :=
    hgood _ (hcube i hi).1 (by
      obtain ⟨x,hx',hi'⟩ := (hF i hi).1
      exact ⟨x,hx',cell_subset _ i hi'⟩)
  obtain ⟨P,hP⟩ := choose_family d hk h₇.1 he he' hb hκ hd (F := F) (Q := Q)
    (fun i hi => ⟨hmeet i hi,(htest i hi).1⟩)
  have hret := P.retained hq hC hw hbw hl hl' hr hr' herr ha hv hcube hP
    (E := E) (fun i hi => (hF i hi).2) (fun i hi => (htest i hi).2)
  have hm := fun k => (hret k).1
  have hm' := fun k => (hret k).2.1.1
  have hδ : 2*K*side β q^(1+κ) < upper β q := by linarith only [herr,hw,hw']
  have hBd := P.boundary_power h hq₀ hq₁ (by positivity) hδ hr' hn rfl
    h₄.2.1 h₄.2.2 hv hcube hc hm hm'
  exact ⟨F,P,P.finite hc hm hm',hret,P.loss_bound hK hl hl' hr' hn hs hv hcube hdiscard h₃,
    hBd.1,fun j => ⟨(htest j j.property).1,hP j⟩,hBd.2⟩

end Flows.Billiards3D.Section.Tiles
