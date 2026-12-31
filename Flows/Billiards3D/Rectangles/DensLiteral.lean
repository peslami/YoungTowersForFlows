import Flows.Billiards3D.Rectangles.DensKeys

/-! # DensLiteral -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- The finite keys detect agreement up to translation
on the entire interval from zero to the prescribed depth. -/
theorem prefix_iff (x u : d.block.I) (y v : d.block.J) (n : ℕ) :
    d.prefixData.key n x = d.prefixData.key n u ↔
    Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (u,v)) (Icc 0 n) := by
  obtain ⟨a,ha,hp⟩ := d.exists_word (x,y)
  obtain ⟨b,hb,hq⟩ := d.exists_word (u,v)
  have hp' := hp.mono (subset_univ (Icc 0 (n:ℤ)))
  have hq' := hq.mono (subset_univ (Icc 0 (n:ℤ)))
  have hx : (halves a).1 = x := congrArg Prod.fst ha
  have hu : (halves b).1 = u := congrArg Prod.fst hb
  constructor
  · intro he
    refine hp'.trans (Agree.trans (Polygon.literal_agreement ?_) hq'.symm)
    have hh : d.initial n x = d.initial n u := sigma_mk_injective he
    rw [← hx,← hu] at hh
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    rw [decode_ball,decode_ball]
    have h := congrFun hh ⟨i.toNat,by omega⟩
    change a.val (i.toNat:ℤ) = b.val (i.toNat:ℤ) at h
    rwa [Int.toNat_of_nonneg hl] at h
  intro he
  have ht := (decode_canonical a).literal (decode_canonical b) (by simp : (0:ℤ) ∈ Icc 0 (n:ℤ))
    (hp'.symm.trans (he.trans hq'))
  rw [decode_ball,decode_ball] at ht
  rw [← hx,← hu]
  change (⟨n+1,d.initial n _⟩ : Keys T) = ⟨n+1,d.initial n _⟩
  apply congrArg (Sigma.mk (n+1))
  exact funext fun i => ht (show (i.val:ℤ) ∈ Icc 0 (n:ℤ) from ⟨by omega,by omega⟩)

end Flows.Billiards3D.Section.Coded
