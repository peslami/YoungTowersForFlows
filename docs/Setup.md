# Building and checking Flows

The [toolchain file](../lean-toolchain) selects Lean 4.36.0 through Elan.
Lake reads exact Git revisions from the [manifest](../lake-manifest.json).
Run the commands in the project root. The first command fetches the public
Mathlib cache. The first build also compiles the parts of TauCeti and
Billiard3D used by the applications.

```sh
lake exe cache get
lake build Flows
```

## Using a component

To use only Mathlib and the general results, add the following dependency
to a consumer project with the same toolchain. Here the checkout is the sibling directory
`YoungTowersForFlows`. Choose one of the two configurations.

```toml
[[require]]
name = "FlowsErgodicTheory"
path = "../YoungTowersForFlows/packages/ErgodicTheory"
```

```lean
import ErgodicTheory.Inducing.Kac
import ErgodicTheory.MetricEntropy
import ErgodicTheory.Entropy

#check Flows.Framework.Inducing.FirstReturn.kac
#check Flows.ErgodicTheory.metricEntropy
#check FlowEntropy.H_chain
#check FlowEntropy.rate_limit
```

For Young structures, use the second package. It includes ErgodicTheory
as a local dependency. Both packages share the Lean sources at the root
of the same checkout. Neither package requires the application libraries.

```toml
[[require]]
name = "FlowsFramework"
path = "../YoungTowersForFlows/packages/Framework"
```

```lean
import Flows.Framework.Mixing.TheoremA

#check Flows.Framework.YoungStructure.Realization.theoremA
```

Run `lake update` from the consumer directory to record its dependencies.
For full entry modules use `import ErgodicTheory` or `import Flows.Framework`.
Import paths select files. The declaration names are independent of those paths.

## Components

```sh
lake build ErgodicTheory
lake build Flows.Framework
lake build Flows.Anosov
lake build Flows.Ergodic
lake build Flows.Billiards3D.CollisionMixing
lake build Flows.Billiards3D
```

Framework has no imports from the applications. Each application can use
Framework and its own external dependencies. To check this separation from
a clean checkout, copy `ErgodicTheory.lean`, the `ErgodicTheory/` directory, the toolchain, manifest, Lake configuration,
`Flows/Framework.lean` and `Flows/Framework/` into an empty directory,
retaining their relative paths. Add only the corresponding entry file and
directory of the application being checked. For billiards also copy
`Flows/Ergodic.lean` and `Flows/Ergodic/`. Fetch the cache and run the
corresponding component command there.

The Mathlib-only package includes `FlowEntropy.KCriterion`. The full package
provides `Flows.Ergodic` for the implication from this criterion to mixing.
Its decreasing conditional projections use TauCeti.
To use the collision-map theorem on its own, import the following module.

```lean
import Flows.Billiards3D.CollisionMixing

#check mixing_of_finiteHorizon
#check shifted_mixing_of_finiteHorizon
```

The collision theorem imports the Hopf proof. The following imports can
also be used individually. The last import also provides the implication from the
K-property to mixing using conditional projections.

```lean
import ErgodicTheory.HopfMixing
import Flows.Billiards3D.Coding.Pinsker
import Flows.Billiards3D.Coding.Kolmogorov

#check HopfMixing.mixing_of_dense
#check HopfMixing.mixing_of_asymptotic
#check Flows.Billiards3D.Section.Polygon.Coding.collision_K
```

## Examples and axioms

```sh
lake env lean -t 0 -DwarningAsError=true Examples.lean
lake env lean -t 0 -DwarningAsError=true Verification.lean
```

The [examples](../Examples.lean) check the singleton and infinite cases
of the displacement gauge and the distinction between the last arrival
and a new departure. [Verification](../Verification.lean) traverses all
declarations in modules under `Flows` and `ErgodicTheory`. It rejects any transitive axiom
outside `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical
hypotheses are part of theorem types. Review them in [Main](../Flows/Main.lean).

The final example specializes the collision theorem to two periodic events.
The dependency test traces the proofs of the collision and shifted limits
and checks that both Theorem C and Theorem D use the finite-horizon result.
The qualitative collision proof excludes the quantitative mixing and tower
constructions. The verification commands above check the two drivers with
trust level zero and warnings treated as errors.

## Local API documentation

The [doc-gen4 project](api/lakefile.toml) uses its own pinned manifest.
From the repository root, after building Flows, run

```sh
cd docs/api
DOCGEN_SRC=file lake build Flows:docs
```

The output is local to the documentation project under `.lake/build/doc`.
For navigation across modules, open the generated index through a local
HTTP server bound to the loopback interface. For example, from `docs/api` run

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/doc
```

Open [the local index](http://127.0.0.1:8000/) in a browser. The
[dependency explorer](Graph.html) is separate and needs no server.

## Lightweight checks

Run `python3 docs/checks/verify.py` for a source import and package check.
The [workflow template](checks/lean.yml.example) is inactive. It describes
a lightweight push and pull-request job and a separate manual Lean job.
The source check helps detect dependency mistakes before a build.
Use the Lean checks above for mathematical verification.
