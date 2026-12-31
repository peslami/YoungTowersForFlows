# Attribution

Peyman Eslami is the project author and directed the AI generation of the
original Lean formalization. He licenses the rights he holds in these
contributions under the [Apache License 2.0](../LICENSE).
The following credits and notices apply to the libraries and adaptations used here.

The mathematical reference is *Young towers for flows and exponential mixing*.
The [correspondence table](Correspondence.md) uses its numbering.

* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), by the Mathlib community, supplies the underlying mathematical library.
* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), by the TauCeti contributors, supplies the maximal flow theorem used for [generator regularity](../Flows/Anosov/Geometry/Generated.lean), [convergence for decreasing algebras](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Martingale/Convergence.lean) and the [projection onto a trivial algebra](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Function/ConditionalExpectation.lean). The proof for moving intersections in [the abstract mixing argument](../Flows/Ergodic/Decreasing.lean) adapts the convergence argument of the Tau Ceti contributors (copyright 2026, Apache 2.0).
* [Billiard3D](https://github.com/carlangelo-liverani/Billiard3D/tree/34d582095a221c4e47e480fb4e2b857a282dc263), copyright 2026 Giovanni Canestrari, Shuang Chen and Carlangelo Liverani, supplies the billiard table, collision dynamics and standard-family estimates. The [segment clearance proof](../Flows/Billiards3D/Visibility/SegmentClearance.lean) adapts [`Table.isClosed_others`](https://github.com/carlangelo-liverani/Billiard3D/blob/34d582095a221c4e47e480fb4e2b857a282dc263/Billiard3D/Setting/FlatSection.lean#L441) to an excluded family of spheres. The following files identify further adaptations in their source comments.

* [Flows.Billiards3D.Collision.CollisionMass](../Flows/Billiards3D/Collision/CollisionMass.lean)
* [Flows.Billiards3D.Collision.CollisionScale](../Flows/Billiards3D/Collision/CollisionScale.lean)
* [Flows.Billiards3D.Collision.CollisionSlab](../Flows/Billiards3D/Collision/CollisionSlab.lean)
* [Flows.Billiards3D.Exchange.Flux](../Flows/Billiards3D/Exchange/Flux.lean)
* [Flows.Billiards3D.Flow.Shift](../Flows/Billiards3D/Flow/Shift.lean)
* [Flows.Billiards3D.Fronts.FrontFirst](../Flows/Billiards3D/Fronts/FrontFirst.lean)
* [Flows.Billiards3D.Rotation.RotationShort](../Flows/Billiards3D/Rotation/RotationShort.lean)

These three libraries use Apache 2.0. Lake fetches their sources separately. The API documentation uses [doc-gen4](https://github.com/leanprover/doc-gen4).
