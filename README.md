# Young towers for flows and exponential mixing

**Peyman Eslami** is the author of the paper and directed the formalization.

The `YoungTowersForFlows` repository provides the Lean 4 library `Flows`. The
abstract estimates use elapsed time. The applications concern transitive
Anosov flows in dimension three and dispersing billiards on the three-torus.

[Main statements](Flows/Main.lean) · [Setup and verification](docs/Setup.md) · [Selective imports](docs/Subjects.md) · [Mathematical guide](docs/Mathematics.md) · [Manuscript correspondence](docs/Correspondence.md)

For a Mathlib-only installation choose [ErgodicTheory](packages/ErgodicTheory/lakefile.toml)
or [Framework](packages/Framework/lakefile.toml). See the [downstream setup](docs/Setup.md#using-a-component).

## Main results

Section 23 of the paper lists the Lean declarations for Theorems A–D.

| Theorem | Proof | Conclusion |
|---|---|---|
| A | [`theoremA`](Flows/Framework/Mixing/TheoremA.lean) | Approximate landing and equidistribution are equivalent. Mixing holds for bounded Hölder observables. Each unstable plaque has a uniform equidistribution estimate. |
| B | [`theoremB`](Flows/Anosov/Characterization/TheoremB.lean) | Each Hölder potential has a unique equilibrium measure. Topological mixing, failure of joint integrability, the circuit criterion and exponential mixing of all equilibrium measures are equivalent. |
| C | [`Flows.Main.theoremC`](Flows/Main.lean) | Exponential mixing for normalized Liouville volume with independent Hölder exponents. |
| D | [`Flows.Main.theoremD`](Flows/Main.lean) | Exponential equidistribution for each ready wave front and each heir, with the weighted boundary factor. |

**Billiards.** For disjoint spherical scatterers on the three-torus,
[`mixing_of_finiteHorizon`](Flows/Billiards3D/CollisionMixing.lean)
proves qualitative mixing of the collision map from finite horizon.
The [Hopf argument](ErgodicTheory/HopfMixing.lean) uses weak limits in both
directions of time. The [collision proof](Flows/Billiards3D/Coding/WeakLimits.lean)
applies it to a shift on a finite alphabet.
Theorems C and D use this result to derive the quantitative estimates.
See the [proof outline](docs/Mathematics.md#collision-map-mixing-in-theorems-c-and-d).

The [entropy theory and K-criterion](ErgodicTheory/Entropy.lean) use Mathlib
alone. The separate [deduction of mixing from the K-property](Flows/Ergodic.lean) also uses TauCeti and
applies independently of billiards.

## Getting started

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root.

```sh
lake exe cache get
lake build Flows
lake env lean Examples.lean
lake env lean Verification.lean
```

Import `Flows.Main` for the four statements or `Flows` for the full library.
For example, the following file uses only the variational principle and its prerequisites.

```lean
import Flows.Anosov.Equilibrium.Principle

#check Flows.Anosov.Flow.pressure
#check Flows.Anosov.Flow.Equilibrium
```

[Examples](Examples.lean) treat the extended gauge and the final arrival of
a partially defined return map. The [interactive graph](docs/Graph.html)
opens locally in a browser after checkout. It displays dependencies and
uses of a declaration or module. The [subject guide](docs/Subjects.md)
includes a static overview.

## AI statement

AI generated the entire original Lean formalization under Peyman Eslami’s
direction, including the Hopf argument and its application to the collision map.

## License and attribution

Peyman Eslami licenses all rights he holds in the original contributions
under the [Apache License 2.0](LICENSE). Third-party contributions retain
their respective licenses and notices.

This library uses [Mathlib](https://github.com/leanprover-community/mathlib4),
[TauCeti](https://github.com/TauCetiProject/TauCeti) and
[Billiard3D](https://github.com/carlangelo-liverani/Billiard3D).
See [attribution and source acknowledgments](docs/Attribution.md).
