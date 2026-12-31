import Lean
import Flows

/-! # Transitive axiom check

Inspect all declarations from this library, including their dependencies.
A new axiom or an incomplete proof makes this file fail to elaborate.
-/

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (n, _) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Flows).isPrefixOf mod || (`ErgodicTheory).isPrefixOf mod then
        let axs ← collectAxioms n
        for ax in axs do
          unless allowed.contains ax do
            throwError "{n} depends on {ax}"
        count := count + 1
  if count == 0 then throwError "No declarations from Flows found"
  logInfo m!"Verified the transitive axioms of {count} declarations."

#print axioms Flows.Framework.YoungStructure.Realization.theoremA
#print axioms Flows.Anosov.Generated.theoremB
#print axioms Flows.Billiards3D.Section.volume_mixing
#print axioms Flows.Billiards3D.Front.theoremD

#print axioms mixing_of_finiteHorizon
#print axioms shifted_mixing_of_finiteHorizon
#print axioms Flows.Main.theoremA
#print axioms Flows.Main.theoremB
#print axioms Flows.Main.theoremC
#print axioms Flows.Main.theoremD
#check @Flows.Main.theoremA
#check @Flows.Main.theoremB
#check @Flows.Main.theoremC
#check @Flows.Main.theoremD

/-! ## Dependence on qualitative mixing

Trace both types and proof terms. The collision proof may use the
definition of mixing. The shifted version may additionally use the
conjugation of the collision section by a short free flight. The
application theorems must use the proved collision limit. -/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for root in [``mixing_of_finiteHorizon, ``shifted_mixing_of_finiteHorizon,
    ``Flows.Main.theoremC, ``Flows.Main.theoremD] do
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    let mut todo := [root]
    let geom := root == ``mixing_of_finiteHorizon || root == ``shifted_mixing_of_finiteHorizon
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Missing {n}"
      todo := c.getUsedConstantsAsSet.toList ++ todo
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if (`Flows).isPrefixOf m || (`Billiard3D).isPrefixOf m ||
            (`ErgodicTheory).isPrefixOf m || (`TauCeti).isPrefixOf m then
          mods := mods.insert m
          if geom && (`Billiard3D.Equidistribution).isPrefixOf m then
            IO.println s!"{root} uses {n}"
            unless n == ``Billiard3D.Table.Mixing ||
                (root == ``shifted_mixing_of_finiteHorizon && (`Billiard3D.Table.mixing_flat).isPrefixOf n) do
              throwError "Unexpected use: {n}"
          if geom && ((`Flows.Billiards3D.Towers).isPrefixOf m ||
             (`Flows.Billiards3D.Mixing).isPrefixOf m || (`Flows.Billiards3D.Results).isPrefixOf m ||
             (`Flows.Main).isPrefixOf m || (`Flows.Framework.Mixing).isPrefixOf m ||
             n.toString.contains "equi_of_mixing" || n.toString.contains "exists_setup") then
            throwError "Unexpected use: {n}"
    unless seen.contains ``HopfMixing.mixing_of_dense do throwError "Missing Hopf argument"
    if seen.contains ``Flows.Billiards3D.Section.Polygon.Coding.collision_K then
      throwError "Unexpected use of the collision K-property"
    for m in mods do
      if (`ErgodicTheory.Entropy).isPrefixOf m || (`Flows.Ergodic).isPrefixOf m ||
          m == `Flows.Billiards3D.Coding.Pinsker || m == `Flows.Billiards3D.Coding.Kolmogorov then
        throwError "Unexpected dependency of {root} on {m}"
    unless seen.contains ``mixing_of_finiteHorizon do throwError "Missing derivation"
    IO.println s!"Root {root} constants {seen.toList.length} modules {mods.toList.length}"
