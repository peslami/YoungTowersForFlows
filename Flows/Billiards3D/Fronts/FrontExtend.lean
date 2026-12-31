import Flows.Billiards3D.Fronts.FrontFirst

/-! # Extending the timed representation through further collisions -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {P : Params} {ℓ : StdPair} {G H : Coll} {s : G.ι → ℝ}
    {n : ℕ} {L : ℝ}

/-- Timed observations in planar charts. -/
theorem total_timed (T : Table) (hg : P.IsGenFamily G) (s : G.ι → ℝ)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    total G (fun i u => f (act T (-s i) ((G.pair i).phase u))) =
      ∑' i, ENNReal.ofReal (G.p i) * ∫⁻ x, f (act T (-s i) x) ∂(G.pair i).meas := by
  apply tsum_congr
  intro i
  exact congrArg (fun z => ENNReal.ofReal (G.p i) * z)
    (lintegral_map' (hf.comp (measurable_act T (-s i))).aemeasurable
      (hg.pair i).aemeasurable_phase).symm

/-- Transport through the collision section.
Add the two actual times, then eliminate the later one using the
disintegration over the parent labels. -/
theorem Spread.extend (ha : T.Adm P) (hg : P.IsGenFamily G)
    (hp : ∀ i, T.IsPair P (G.pair i)) (hh : P.IsGenFamily H)
    (hs : Spread T ℓ G s) (S : Return T P n G H) :
    Spread T ℓ H (fun j => s (S.parent j) + S.time j) := by
  intro f hf
  rw [← total_timed T hh _ hf,← hs f hf,← total_timed T hg _ hf]
  let g (i : G.ι) (v : E2) := f (act T (-s i) ((G.pair i).phase v))
  have hm (i) : AEMeasurable (g i) (G.pair i).chartMeas :=
    (hf.comp (measurable_act T _)).comp_aemeasurable (hg.pair i).aemeasurable_phase
  refine Eq.trans ?_ (S.integrate g hm)
  apply tsum_congr
  intro j
  congr 1
  apply lintegral_congr_ae
  filter_upwards [(hh.pair j).ae_chartMeas] with v hv
  have hΩ := (hp (S.parent j)).isPre.mem_Omega ha (S.chain j v hv).1
  unfold g
  rw [S.phase j v hv,← positive T (S.duration j).1,add ha.const.finiteHorizon hΩ,
    neg_add,add_assoc,neg_add_cancel,add_zero]

/-- Physical contraction back through the collision section.
Use the inverse estimate at the first of the section points, then
return from the section to the parent graph. -/
theorem Return.move (S : Return T P n G H) (c : Charts T P L)
    (hp : ∀ i, T.IsPair P (G.pair i)) (j : H.ι) :
    Move T P (G.pair (S.parent j)) (H.pair j) n (S.time j)
      (2*L*P.Kf * P.νs P.a ^ n) := by
  refine ⟨S.descent j,S.back j,fun v hv =>
    ⟨(S.chain j v hv).1,S.phase j v hv,(S.chain j v hv).2.1,fun u hu => ?_⟩⟩
  have h₁ := (S.chain j v hv).2.2.2 u hu 0 (Nat.zero_le _)
  simp only [Function.iterate_zero_apply,Nat.sub_zero] at h₁
  have h₂ := (c.bounds _ (hp _) _ (S.chain j v hv).1 _ (S.chain j u hu).1).2.1
  have h₃ := ((hp (S.parent j)).std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le
    (S.chain j u hu).1 (S.chain j v hv).1
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans c.one))
  exact h₃.trans ((mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Flows.Billiards3D.Front
