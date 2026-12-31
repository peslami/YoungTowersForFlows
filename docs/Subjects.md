# Choosing an import

Each link names a Lean module. Put `import` before the module name.
The last column counts the distinct library modules reached by the import,
including the selected module. It excludes external libraries.

```mermaid
graph TD
  E[ErgodicTheory] --> M[Mathlib]
  F[Framework] --> E
  A[Anosov] --> F
  B[Billiards3D] --> F
  A --> T[TauCeti]
  B --> C[Billiard3D]
  B --> K[Flows.Ergodic]
  K --> E
  K --> T
  L[Flows] --> A
  L --> B
  L --> F
```

Arrows point to prerequisites. The [interactive graph](Graph.html) gives
direct imports and a separate view of dependencies between declarations.
For the theorem numbers see the [correspondence table](Correspondence.md).

## ErgodicTheory

| Subject | Import | Modules |
|---|---|---:|
| Measurable real actions | [`ErgodicTheory.Suspension.BorelFlow`](../ErgodicTheory/Suspension/BorelFlow.lean) | 1 |
| First-return integral formula | [`ErgodicTheory.Inducing.Kac`](../ErgodicTheory/Inducing/Kac.lean) | 7 |
| Induced invariant measure | [`ErgodicTheory.Inducing.InducedMeasure`](../ErgodicTheory/Inducing/InducedMeasure.lean) | 8 |
| Two-sided orbit coverage | [`ErgodicTheory.Inducing.Coverage`](../ErgodicTheory/Inducing/Coverage.lean) | 9 |
| Roof measure and invariance | [`ErgodicTheory.Suspension.Invariance`](../ErgodicTheory/Suspension/Invariance.lean) | 4 |
| Suspension action in real time | [`ErgodicTheory.Suspension.Suspension`](../ErgodicTheory/Suspension/Suspension.lean) | 9 |
| Finite return counts | [`ErgodicTheory.Suspension.PartialReturn`](../ErgodicTheory/Suspension/PartialReturn.lean) | 11 |
| Symbolic past measures | [`ErgodicTheory.NaturalExtension.PastMeasure`](../ErgodicTheory/NaturalExtension/PastMeasure.lean) | 4 |
| Natural extension and density | [`ErgodicTheory.NaturalExtension.NaturalExtension`](../ErgodicTheory/NaturalExtension/NaturalExtension.lean) | 17 |
| Strong continuity on square-integrable observables | [`ErgodicTheory.Spectral.StrongContinuity`](../ErgodicTheory/Spectral/StrongContinuity.lean) | 7 |
| Eigenfunctions and mean-square weak mixing | [`ErgodicTheory.Spectral.Criterion`](../ErgodicTheory/Spectral/Criterion.lean) | 13 |
| Hölder observables and correlation bounds | [`ErgodicTheory.Observables.Bounds`](../ErgodicTheory/Observables/Bounds.lean) | 2 |
| Profiles on individual plaques | [`ErgodicTheory.Observables.Profiles`](../ErgodicTheory/Observables/Profiles.lean) | 2 |
| Metric entropy of a selfmap | [`ErgodicTheory.MetricEntropy`](../ErgodicTheory/MetricEntropy.lean) | 1 |
| Hopf argument by weak limits | [`ErgodicTheory.HopfMixing`](../ErgodicTheory/HopfMixing.lean) | 1 |
| Conditional entropy and the chain rule | [`ErgodicTheory.Entropy.ChainRule`](../ErgodicTheory/Entropy/ChainRule.lean) | 3 |
| Entropy rates from finite words | [`ErgodicTheory.Entropy.PartitionRate`](../ErgodicTheory/Entropy/PartitionRate.lean) | 10 |
| Adjoining a generated partition modulo zero | [`ErgodicTheory.Entropy.Generated`](../ErgodicTheory/Entropy/Generated.lean) | 11 |
| Entropy of the remote future | [`ErgodicTheory.Entropy.RemoteFuture`](../ErgodicTheory/Entropy/RemoteFuture.lean) | 10 |
| K-property from Pinsker triviality | [`ErgodicTheory.Entropy.Kolmogorov`](../ErgodicTheory/Entropy/Kolmogorov.lean) | 16 |
| Finite partitions and entropy rates | [`ErgodicTheory.Entropy`](../ErgodicTheory/Entropy.lean) | 17 |

## Flows.Ergodic

| Subject | Import | Modules |
|---|---|---:|
| Decreasing conditional projections | [`Flows.Ergodic.Decreasing`](../Flows/Ergodic/Decreasing.lean) | 1 |
| Mixing from the one-sided algebra criterion | [`Flows.Ergodic.Mixing`](../Flows/Ergodic/Mixing.lean) | 18 |
| From decreasing projections to mixing | [`Flows.Ergodic`](../Flows/Ergodic.lean) | 19 |

## Flows.Framework

| Subject | Import | Modules |
|---|---|---:|
| Young structures and elapsed-time tails | [`Flows.Framework.Towers.YoungStructure`](../Flows/Framework/Towers/YoungStructure.lean) | 36 |
| Realization and projection | [`Flows.Framework.Towers.Realization`](../Flows/Framework/Towers/Realization.lean) | 45 |
| Approximate landing | [`Flows.Framework.Landing.Landing`](../Flows/Framework/Landing/Landing.lean) | 42 |
| Displacement hypotheses | [`Flows.Framework.Displacement.DisplacementBands`](../Flows/Framework/Displacement/DisplacementBands.lean) | 64 |
| The single-box criterion | [`Flows.Framework.Criteria.Criterion`](../Flows/Framework/Criteria/Criterion.lean) | 6 |
| The section criterion | [`Flows.Framework.Sections.SectionFromAgreement`](../Flows/Framework/Sections/SectionFromAgreement.lean) | 595 |
| Theorem A | [`Flows.Framework.Mixing.TheoremA`](../Flows/Framework/Mixing/TheoremA.lean) | 479 |

## Flows.Anosov

| Subject | Import | Modules |
|---|---|---:|
| Generator and regularity | [`Flows.Anosov.Geometry.Generated`](../Flows/Anosov/Geometry/Generated.lean) | 2 |
| Variational pressure and equilibrium measures | [`Flows.Anosov.Equilibrium.Principle`](../Flows/Anosov/Equilibrium/Principle.lean) | 5 |
| Entropy of the time-one map | [`Flows.Anosov.Equilibrium.TimeOne`](../Flows/Anosov/Equilibrium/TimeOne.lean) | 7 |
| Growth rate of separated sums | [`Flows.Anosov.Pressure.PlaqueRate`](../Flows/Anosov/Pressure/PlaqueRate.lean) | 463 |
| Plante’s criterion | [`Flows.Anosov.Plante.PlanteCriterionFinal`](../Flows/Anosov/Plante/PlanteCriterionFinal.lean) | 163 |
| Choice of the finite atlas | [`Flows.Anosov.Records.RefinedAtlas`](../Flows/Anosov/Records/RefinedAtlas.lean) | 839 |
| Equilibrium existence and uniqueness | [`Flows.Anosov.Equilibrium.TransitiveEquilibrium`](../Flows/Anosov/Equilibrium/TransitiveEquilibrium.lean) | 1754 |
| Theorem B | [`Flows.Anosov.Characterization.TheoremB`](../Flows/Anosov/Characterization/TheoremB.lean) | 1757 |

## Flows.Billiards3D

| Subject | Import | Modules |
|---|---|---:|
| Lifted orbits | [`Flows.Billiards3D.Geometry.Orbit`](../Flows/Billiards3D/Geometry/Orbit.lean) | 1 |
| Incidence | [`Flows.Billiards3D.Geometry.Incidence`](../Flows/Billiards3D/Geometry/Incidence.lean) | 10 |
| Endpoint coordinates | [`Flows.Billiards3D.Endpoints.EndResult`](../Flows/Billiards3D/Endpoints/EndResult.lean) | 67 |
| Rectangle theorem | [`Flows.Billiards3D.Rectangles.SmallResult`](../Flows/Billiards3D/Rectangles/SmallResult.lean) | 320 |
| Volume mixing under the collision premise | [`Flows.Billiards3D.Mixing.ContactTower`](../Flows/Billiards3D/Mixing/ContactTower.lean) | 963 |
| Wave fronts and heirs under the collision premise | [`Flows.Billiards3D.Rotation.SingleFront`](../Flows/Billiards3D/Rotation/SingleFront.lean) | 1357 |
| Finite exchange estimates | [`Flows.Billiards3D.ExchangeDensity.FiniteExchange`](../Flows/Billiards3D/ExchangeDensity/FiniteExchange.lean) | 125 |
| Bilateral exchange estimates | [`Flows.Billiards3D.BilateralExchange.BilateralExchange`](../Flows/Billiards3D/BilateralExchange/BilateralExchange.lean) | 133 |
| Exceptional volume | [`Flows.Billiards3D.ExceptionalVolume.ExceptionalVolume`](../Flows/Billiards3D/ExceptionalVolume/ExceptionalVolume.lean) | 277 |
| Chains in a prescribed conull set | [`Flows.Billiards3D.LocalErgodicity.CollisionChains`](../Flows/Billiards3D/LocalErgodicity/CollisionChains.lean) | 332 |
| Local ergodicity | [`Flows.Billiards3D.LocalErgodicity.LocalErgodicity`](../Flows/Billiards3D/LocalErgodicity/LocalErgodicity.lean) | 335 |
| Ergodicity of all positive iterates | [`Flows.Billiards3D.Ergodicity.Quotient`](../Flows/Billiards3D/Ergodicity/Quotient.lean) | 358 |
| Finite symbolic generator | [`Flows.Billiards3D.Coding.Generator`](../Flows/Billiards3D/Coding/Generator.lean) | 362 |
| Pinsker triviality | [`Flows.Billiards3D.Coding.Pinsker`](../Flows/Billiards3D/Coding/Pinsker.lean) | 382 |
| K-property of the collision map | [`Flows.Billiards3D.Coding.Kolmogorov`](../Flows/Billiards3D/Coding/Kolmogorov.lean) | 387 |
| Hopf argument on the collision shift | [`Flows.Billiards3D.Coding.WeakLimits`](../Flows/Billiards3D/Coding/WeakLimits.lean) | 368 |
| Collision mixing and the shifted section | [`Flows.Billiards3D.CollisionMixing`](../Flows/Billiards3D/CollisionMixing.lean) | 369 |
| Theorems C and D from finite horizon | [`Flows.Billiards3D.Results`](../Flows/Billiards3D/Results.lean) | 1560 |
| Theorems A–D | [`Flows.Main`](../Flows/Main.lean) | 2800 |

## Conventions

In the ergodic theory modules, `Flows.Framework` contains the inducing,
tower and spectral declarations. The selfmap entropy namespace is
`Flows.ErgodicTheory`. At time one, the partition equivalence preserves
each finite label set and the measure of every word. The equality
`Flows.Anosov.Flow.entropy_timeOne` identifies the suprema of the
infima over positive word lengths.

The spectral criterion assumes a finite invariant measure. The final
observable has integral zero. The initial observable is conjugated,
and the squared correlations are integrated over the interval from
$T$ to $2T$ and divided by $T$. The mixing estimate in Theorem A uses
the product of the two observables directly.

The Hopf argument in
`ErgodicTheory.HopfMixing` uses Mathlib alone. The billiard application
uses eventual agreement of forward and backward collision names and
constancy along chains. Its import `Flows.Billiards3D.CollisionMixing`
is independent of the entropy proof. For the K-property of the collision
shift, import `Flows.Billiards3D.Coding.Kolmogorov` separately.

The namespace `FlowEntropy` contains finite partition identities, entropy
rates and the generating one-sided algebra criterion for the K-property.
Use `ErgodicTheory.Entropy` with Mathlib alone. The deduction of mixing from the K-property
in `Flows.Ergodic` also uses TauCeti for decreasing conditional projections.

For billiards, the lifted orbit geometry can be used separately from the
rectangle and front theorems. The [collision-map mixing theorem](Mathematics.md#collision-map-mixing-in-theorems-c-and-d)
derives the qualitative premise used by the quantitative estimates for
standard families. Import `Flows.Billiards3D.CollisionMixing` for the
collision theorem and its transfer to the shifted section. Import
`Flows.Main` for Theorems C and D with finite horizon.
