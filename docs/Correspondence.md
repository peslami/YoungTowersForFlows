# Manuscript correspondence

The numbering follows *Young towers for flows and exponential mixing*.
Section 23 gives the correspondence for the four main theorems.
Links select representative declarations, including supporting definitions
where the argument is split across several files. The [mathematical guide](Mathematics.md)
explains the constructions. [Main](../Flows/Main.lean) collects the four statements.

Lemma 20.4a establishes qualitative mixing of the collision map.
For the spherical tables of Theorems C and D,
[`mixing_of_finiteHorizon`](../Flows/Billiards3D/CollisionMixing.lean)
supplies this result from finite horizon.
The [proof outline](Mathematics.md#collision-map-mixing-in-theorems-c-and-d)
explains how the collision estimates enter condition (Q4). The intermediate
declarations below that accept `T.Mixing` can be used with this theorem.

## Reading the correspondence

Numbers in the proof comments refer to the paper unless another source is named.
A heading such as “For Lemma 19.2” identifies a contribution to the proof.
Supporting results have descriptive titles. A single row can point to several
declarations, each treating a different part of the argument.

For example, in Lemma 19.2(i), `Agree.energy` gives the exact drop at one
collision. The estimates for a common itinerary use this identity.
In Lemma 19.2(v), `Agree.unique` gives uniqueness up to a lattice translation.

## Principal results

| Manuscript | Lean |
|---|---|
| Theorem A | [`Flows.Framework.YoungStructure.Realization.theoremA`](../Flows/Framework/Mixing/TheoremA.lean#L58) |
| Theorem B | [`Flows.Anosov.Generated.theoremB`](../Flows/Anosov/Characterization/TheoremB.lean#L29) |
| Theorem C | [`Flows.Main.theoremC`](../Flows/Main.lean) |
| Theorem D | [`Flows.Main.theoremD`](../Flows/Main.lean) |

## Named conditions

| Manuscript | Lean |
|---|---|
| (F1) | [`Flows.Framework.YoungStructure`](../Flows/Framework/Towers/YoungStructure.lean#L68) |
| (F2) | [`Flows.Framework.StripLaw`](../ErgodicTheory/NaturalExtension/Gibbs.lean#L23) |
| (F3) | [`Flows.Framework.TimeEstimates`](../Flows/Framework/Towers/YoungStructure.lean#L53) |
| (F4) | [`Flows.Framework.StripLaw`](../ErgodicTheory/NaturalExtension/Gibbs.lean#L23)<br>[`Flows.Framework.Past.Distortion`](../ErgodicTheory/NaturalExtension/WordDistortion.lean#L23) |
| (F5) | [`Flows.Framework.Boxes.Geometry`](../Flows/Framework/Displacement/DisplacementBoxes.lean#L48)<br>[`Flows.Framework.EndpointBounds`](../Flows/Framework/Criteria/DisplacementMeasures.lean#L56) |
| (F6) | [`Flows.Framework.Boxes.Band`](../Flows/Framework/Displacement/DisplacementBands.lean#L42)<br>[`Flows.Framework.Boxes.Pair`](../Flows/Framework/Displacement/DisplacementBoxes.lean#L62) |
| (F5*) | [`Flows.Framework.F5Star`](../Flows/Framework/Criteria/DisplacementMeasures.lean#L115) |
| (Q1) | [`Flows.Billiards3D.Section.Block.Q1`](../Flows/Billiards3D/Rectangles/Clauses.lean#L48) |
| (Q2) | [`Flows.Billiards3D.Section.Block.Q2`](../Flows/Billiards3D/Rectangles/Clauses.lean#L58) |
| (Q3) | [`Flows.Billiards3D.Section.Block.Q3`](../Flows/Billiards3D/Rectangles/Clauses.lean#L72) |
| (Q4) | [`Flows.Billiards3D.Section.Block.Q4`](../Flows/Billiards3D/Rectangles/Clauses.lean#L84) |
| (Q5) | [`Flows.Billiards3D.Section.Block.Q5`](../Flows/Billiards3D/Rectangles/Clauses.lean#L91) |
| (Q6) | [`Flows.Billiards3D.Section.Block.Q6`](../Flows/Billiards3D/Visits/VisitModulus.lean#L14) |
| (Q7) | [`Flows.Billiards3D.Section.Block.Q7`](../Flows/Billiards3D/Rectangles/Statement.lean#L72) |
| (Q8) | [`Flows.Billiards3D.Section.Block.Q8`](../Flows/Billiards3D/Rectangles/LateTests.lean#L15) |

## Young structures and mixing

| Manuscript | Lean |
|---|---|
| Definition 2.1 | [`Flows.Framework.YoungStructure`](../Flows/Framework/Towers/YoungStructure.lean#L68)<br>[`Flows.Framework.YoungStructure.ExponentialTail`](../Flows/Framework/Towers/YoungStructure.lean#L119) |
| Remark 2.2 | [`Flows.Framework.YoungStructure.strip_image`](../Flows/Framework/Towers/YoungOrigins.lean#L18)<br>[`Flows.Framework.YoungStructure.constant_roof`](../Flows/Framework/Towers/YoungOrigins.lean#L46) |
| Remark 2.3 | See Lemma 2.3a for the density used here.<br>[`Flows.Framework.ReferenceLaw.normalize`](../Flows/Framework/InvariantDensity/InvariantDensity.lean#L40)<br>[`Flows.Framework.ReferenceLaw.normalized_extension`](../Flows/Framework/InvariantDensity/NormalizedPasts.lean#L32)<br>[`Flows.Framework.ReferenceLaw.normalized_complete`](../Flows/Framework/InvariantDensity/NormalizedPasts.lean#L47) |
| Remark 2.4 | [`Flows.Framework.YoungStructure.iterate_data`](../Flows/Framework/Towers/YoungIterate.lean#L92)<br>[`Flows.Framework.YoungStructure.Realization.iterate_phase`](../Flows/Framework/Towers/IterateMeasure.lean#L30) |
| Lemma 2.5 | [`Flows.Framework.NaturalExtension`](../ErgodicTheory/NaturalExtension/NaturalExtension.lean#L22)<br>[`Flows.Framework.YoungStructure.Realization.stable_eq`](../Flows/Framework/Towers/UniqueMeasure.lean#L38) |
| Lemma 2.6 | [`Flows.Framework.RectangleLaw`](../Flows/Framework/Suspension/RectangleLaw.lean#L23)<br>[`Flows.Framework.BlockData.rectangle_integral`](../Flows/Framework/Suspension/SignedRectangle.lean#L44) |
| Lemma 2.7 | [`Flows.Framework.Representative.norm_version`](../Flows/Framework/Suspension/VersionEndpoints.lean#L36)<br>[`Flows.Framework.Representative.endpoints`](../Flows/Framework/Suspension/VersionEndpoints.lean#L22) |
| Lemma 2.8 | [`Flows.Framework.Alignment.origin`](../Flows/Framework/ReturnMaps/Alignment.lean#L110)<br>[`Flows.Framework.Alignment.circuit`](../Flows/Framework/ReturnMaps/Alignment.lean#L116)<br>[`Flows.Framework.ReturnChart.of_strip_times`](../Flows/Framework/ReturnMaps/StripOrigins.lean#L42) |
| Proposition 2.9 | [`Flows.Framework.PlaqueJacobian.maps_of_index`](../Flows/Framework/ReturnMaps/MapProofIndex.lean#L61)<br>[`Flows.Framework.PlaqueJacobian.of_product_steps`](../Flows/Framework/ReturnMaps/MapProofSection.lean#L28) |
| Lemma 3.1 | [`Flows.Framework.selfsimilar`](../Flows/Framework/Displacement/Displacement.lean#L37) |
| Lemma 3.2 | [`Flows.Framework.Visits.often_iff_weights`](../Flows/Framework/Visits/VisitEquivalence.lean#L55) |
| Remark 3.3 | [`Flows.Framework.Visits.Family.densities`](../Flows/Framework/Visits/VisitFamily.lean#L36)<br>[`Flows.Framework.Boxes.band_error`](../Flows/Framework/Displacement/BoxIteration.lean#L65) |
| Definition 3.4 | [`Flows.Framework.LandsWith`](../Flows/Framework/Landing/Landing.lean#L37)<br>[`Flows.Framework.Lands`](../Flows/Framework/Landing/Landing.lean#L50)<br>[`Flows.Framework.LandingApprox`](../Flows/Framework/Landing/Landing.lean#L20) |
| Theorem 3.5 | [`Flows.Framework.YoungStructure.Realization.main`](../Flows/Framework/Mixing/Main.lean#L39)<br>[`Flows.Framework.YoungStructure.Realization.uniform_landing`](../Flows/Framework/Mixing/TheoremA.lean#L22) |
| Proposition 4.1 | [`Flows.Framework.singleBox_of_star`](../Flows/Framework/Criteria/Criterion.lean#L112)<br>[`Flows.Framework.YoungStructure.Realization.mixing_of_star`](../Flows/Framework/Criteria/OneBoxMixing.lean#L20) |
| Proposition 4.2 | [`Flows.Framework.YoungStructure.Realization.recode_star_ae`](../Flows/Framework/Criteria/ConversePastBands.lean#L58)<br>[`Flows.Framework.YoungStructure.Realization.recode`](../Flows/Framework/Criteria/Recoding.lean#L61) |
| Proposition 4.3 | [`Flows.Framework.Cylinders.Comparable`](../Flows/Framework/Criteria/CylinderData.lean#L28)<br>[`Flows.Framework.YoungStructure.strip_size_infimum`](../Flows/Framework/Criteria/StripSizeInfimum.lean#L19) |
| Remark 4.4 | [`Flows.Framework.IntervalBranches`](../Flows/Framework/Criteria/UniformNonintegrability.lean#L17)<br>[`Flows.Framework.IntervalBranches.Presents.large`](../Flows/Framework/Criteria/UniformNonintegrabilityLower.lean#L68) |
| Proposition 4.5 | [`Flows.Framework.Contact.signed_blocks`](../Flows/Framework/Criteria/SignedBlockContact.lean#L46) |
| Proposition 4.6 | [`Flows.Framework.YoungStructure.Obstruction.roof`](../Flows/Framework/Obstructions/ObstructionRoof.lean#L42)<br>[`Flows.Framework.YoungStructure.Obstruction.obstruction`](../Flows/Framework/Obstructions/ObstructionFailure.lean#L72) |
| Definition 5.1 | [`Flows.Framework.Profile.Amplitude`](../Flows/Framework/Profiles/Amplitudes.lean#L52)<br>[`Flows.Framework.Profile.mass_shift`](../Flows/Framework/Profiles/ProfileShift.lean#L59) |
| Lemma 5.2 | [`Flows.Framework.dyadicWidth`](../Flows/Framework/Profiles/QuarterDifference.lean#L59)<br>[`Flows.Framework.Profile.observation_series`](../Flows/Framework/Profiles/ObservationSeries.lean#L52) |
| Lemma 5.3 | [`Flows.Framework.Profile.exists_reference`](../Flows/Framework/Profiles/SmoothReference.lean#L26)<br>[`Flows.Framework.Profile.Reference.steps`](../Flows/Framework/Profiles/SignedReferenceSteps.lean#L32) |
| Lemma 5.4 | [`Flows.Framework.YoungStructure.Realization.preceding_eq`](../Flows/Framework/Profiles/PastClocks.lean#L25)<br>[`Flows.Framework.YoungStructure.complex_contraction`](../Flows/Framework/Profiles/ComplexContraction.lean#L31) |
| Lemma 5.5 | [`Flows.Framework.YoungStructure.entry`](../Flows/Framework/Profiles/StableEntry.lean#L62)<br>[`Flows.Framework.YoungStructure.entry_pointwise_sum`](../Flows/Framework/Profiles/EntryPointwise.lean#L75) |
| Lemma 6.1 | [`Flows.Framework.YoungStructure.Realization.fullAverage_square`](../Flows/Framework/Cancellation/StableMeanNorm.lean#L93)<br>[`Flows.Framework.YoungStructure.Realization.weighted_orthogonal`](../Flows/Framework/Cancellation/BoxOrthogonality.lean#L81) |
| Lemma 6.2 | [`Flows.Framework.YoungStructure.Realization.entryDifference_bounds`](../Flows/Framework/Cancellation/EntryIterate.lean#L112)<br>[`Flows.Framework.YoungStructure.Realization.initial_square`](../Flows/Framework/Cancellation/InitialDepth.lean#L59) |
| Lemma 6.3 | [`Flows.Framework.YoungStructure.Realization.weightedBase_backward`](../Flows/Framework/Cancellation/VisitBase.lean#L55)<br>[`Flows.Framework.YoungStructure.Realization.entry_variable_shift`](../Flows/Framework/Cancellation/EntryShifts.lean#L86) |
| Lemma 6.4 | [`Flows.Framework.widthEnvelope`](../Flows/Framework/Cancellation/WidthEnvelope.lean#L16)<br>[`Flows.Framework.YoungStructure.Realization.earlier_returns`](../Flows/Framework/Cancellation/EarlierGap.lean#L117) |
| Lemma 6.5 | [`Flows.Framework.YoungStructure.Realization.small_pair_gap`](../Flows/Framework/Cancellation/SmallPairGap.lean#L42)<br>[`Flows.Framework.YoungStructure.Realization.small_visits`](../Flows/Framework/Cancellation/SmallVisits.lean#L40) |
| Proposition 6.6 | [`Flows.Framework.YoungStructure.Realization.block_contraction`](../Flows/Framework/Cancellation/BlockContraction.lean#L42) |
| Lemma 6.7 | [`Flows.Framework.WeightedHeight`](../Flows/Framework/Recovery/WeightedHeight.lean#L17)<br>[`Flows.Framework.YoungStructure.Realization.short_replacement`](../Flows/Framework/Cancellation/ShortReplacement.lean#L33) |
| Remark 6.8 | [`Flows.Framework.Resonance.output_inside`](../Flows/Framework/Cancellation/ResonanceCosine.lean#L113)<br>[`Flows.Framework.Resonance.one_scale`](../Flows/Framework/Cancellation/ResonanceArrival.lean#L121) |
| Lemma 7.1 | [`Flows.Framework.YoungStructure.Realization.tower_continuous`](../Flows/Framework/Eigenfunctions/TowerEigen.lean#L23)<br>[`Flows.Framework.YoungStructure.Realization.past_coefficient`](../Flows/Framework/Eigenfunctions/EigenFactor.lean#L58) |
| Lemma 7.2 | [`Flows.Framework.YoungStructure.Realization.eigen_nonvanishing_false`](../Flows/Framework/Eigenfunctions/EigenBox.lean#L155)<br>[`Flows.Framework.YoungStructure.Realization.no_eigen`](../Flows/Framework/Eigenfunctions/NoEigen.lean#L24) |
| Lemma 7.3 | [`Flows.Framework.TimeMeans.ContinuousAction`](../ErgodicTheory/Spectral/TimeKoopman.lean#L31)<br>[`Flows.Framework.YoungStructure.Realization.tower_time_mean`](../Flows/Framework/Eigenfunctions/TowerTimeMean.lean#L25) |
| Lemma 7.4 | [`Flows.Framework.Tower.Suspension.unfolding`](../Flows/Framework/Replacement/TowerUnfolding.lean#L53)<br>[`Flows.Framework.YoungStructure.Realization.signed_unfolding`](../Flows/Framework/Replacement/SignedUnfolding.lean#L75) |
| Lemma 7.5 | [`Flows.Framework.YoungStructure.Realization.towerInput_mass`](../Flows/Framework/Replacement/TowerInput.lean#L54)<br>[`Flows.Framework.YoungStructure.Realization.delayed_bounds`](../Flows/Framework/Replacement/DelayedBounds.lean#L35) |
| Lemma 7.6 | [`Flows.Framework.TimeMeans.common_delay_memLp`](../ErgodicTheory/Spectral/CommonDelay.lean#L131)<br>[`Flows.Framework.YoungStructure.Realization.delay_entry_uniform`](../Flows/Framework/Replacement/DelayEntry.lean#L60) |
| Proposition 7.7 | [`Flows.Framework.YoungStructure.Realization.replacement_of_cases`](../Flows/Framework/Replacement/StableReplacement.lean#L29) |
| Lemma 8.1 | [`Flows.Framework.YoungStructure.Realization.recovery_of_stable`](../Flows/Framework/Recovery/StableRecovery.lean#L70)<br>[`Flows.Framework.Recovery.Parameters.group_le`](../Flows/Framework/Recovery/RecoveryDecay.lean#L66) |
| Theorem 9.1 | [`Flows.Framework.YoungStructure.Realization.decay_centered`](../Flows/Framework/Decay/CenteredDecay.lean#L34)<br>[`Flows.Framework.YoungStructure.Realization.decay_centered_complex`](../Flows/Framework/Decay/ScalarCenteredDecay.lean#L17) |
| Lemma 9.2 | [`Flows.Framework.Recovery.two_scales`](../Flows/Framework/Decay/ReplacementStep.lean#L51)<br>[`Flows.Framework.Recovery.total_bound`](../Flows/Framework/Decay/RecoverySum.lean#L34) |
| Remark 9.3 | [`Flows.Framework.WindowIteration.choose_scale`](../Flows/Framework/Decay/WindowRate.lean#L18)<br>[`Flows.Framework.YoungStructure.Realization.delay_entry_uniform`](../Flows/Framework/Replacement/DelayEntry.lean#L60) |
| Proposition 10.1 | [`Flows.Framework.YoungStructure.Realization.plaque_decay`](../Flows/Framework/Mixing/Main.lean#L31)<br>[`Flows.Framework.YoungStructure.Realization.plaque_decay_complex`](../Flows/Framework/Plaques/ScalarPlaqueRate.lean#L18) |
| Lemma 10.2 | [`Flows.Framework.YoungStructure.Realization.UnstableRegular`](../Flows/Framework/Plaques/UnstableRegular.lean#L37)<br>[`Flows.Framework.YoungStructure.Realization.unstable_representations`](../Flows/Framework/Plaques/DensityProfiles.lean#L28) |
| Corollary 10.3 | [`Flows.Framework.YoungStructure.Realization.unstable_rate`](../Flows/Framework/Mixing/ShadowRate.lean#L42)<br>[`Flows.Framework.YoungStructure.Realization.shadow_landing`](../Flows/Framework/Mixing/ShadowLanding.lean#L84) |
| Corollary 10.4 | [`Flows.Framework.Thickening.smooth_kernel`](../Flows/Framework/Mixing/SmoothKernel.lean#L96)<br>[`Flows.Framework.YoungStructure.Realization.thickened_complex`](../Flows/Framework/Mixing/ScalarThickRate.lean#L23) |

## Anosov flows

| Manuscript | Lean |
|---|---|
| Lemma 11.1 | [`Flows.Anosov.Flow.Normal.regular_lines`](../Flows/Anosov/Geometry/Bridge.lean#L134)<br>[`Flows.Anosov.Flow.prescribed_disks`](../Flows/Anosov/Geometry/BoxPrescribed.lean#L86) |
| Lemma 11.2 | [`Flows.Anosov.Flow.Adapted.circulation`](../Flows/Anosov/Geometry/CircuitFundamental.lean#L87)<br>[`Flows.Anosov.Flow.local_circuits`](../Flows/Anosov/Geometry/CirculationFinal.lean#L99) |
| Lemma 11.3 | [`Flows.Anosov.Flow.JointlyIntegrable`](../Flows/Anosov/Plante/JointFoliation.lean#L18)<br>[`Flows.Anosov.Flow.JointlyIntegrable.global_section`](../Flows/Anosov/Plante/PlanteGlobalSection.lean#L17) |
| Lemma 11.4 | [`Flows.Anosov.Flow.orientation_cover`](../Flows/Anosov/Orientation/OrientationReduction.lean#L16)<br>[`Flows.Anosov.Flow.TopMixing.exponential`](../Flows/Anosov/Sections/AnosovMixing.lean#L58) |
| Lemma 11.5 | [`Flows.Anosov.Flow.Heights.unstable`](../Flows/Anosov/Geometry/HeightsSides.lean#L16)<br>[`Flows.Anosov.Flow.Heights.Window.atlas`](../Flows/Anosov/Geometry/HeightsAtlas.lean#L55) |
| Lemma 11.6 | [`Flows.Anosov.Passage.all_passages`](../Flows/Anosov/Passages/PassageAllPassages.lean#L16)<br>[`Flows.Anosov.Relative.Parameters.stable_width`](../Flows/Anosov/Passages/AnosovResidualWidth.lean#L17) |
| Lemma 11.7 | [`Flows.Anosov.Flow.Transitive.transverse_measures`](../Flows/Anosov/Passages/AnosovResidualAtlas.lean#L76)<br>[`Flows.Anosov.Visits.cover_assigned`](../Flows/Anosov/Passages/AnosovResidualTransfer.lean#L256) |
| Lemma 12.1 | [`Flows.Anosov.Flow.Transitive.exponential_integral`](../Flows/Anosov/Visits/VisitsEquilibriumAtlas.lean#L37)<br>[`Flows.Anosov.Flow.Transitive.support`](../Flows/Anosov/Equilibrium/TransitiveEquilibrium.lean#L43) |
| Lemma 12.2 | [`Flows.Anosov.Flow.Transitive.arc_jacobian`](../Flows/Anosov/Visits/VisitsEquilibriumJacobian.lean#L36)<br>[`Flows.Anosov.Visits.range_jacobian`](../Flows/Anosov/Visits/VisitsRangeJacobian.lean#L54) |
| Lemma 12.3 | [`Flows.Anosov.Visits.Visit.positive`](../Flows/Anosov/Visits/VisitsPlateau.lean#L22)<br>[`Flows.Anosov.Visits.measured_visits`](../Flows/Anosov/Visits/VisitsMeasuredVisits.lean#L62) |
| Lemma 12.4 | [`Flows.Anosov.Visits.Visit.ordinary_tail`](../Flows/Anosov/Visits/VisitsGlobalTail.lean#L70)<br>[`Flows.Anosov.Visits.Cutoff.inner_deficit`](../Flows/Anosov/Visits/VisitsInnerDeficit.lean#L21) |
| Lemma 12.5 | [`Flows.Anosov.Visits.Cutoff.box_weights`](../Flows/Anosov/Visits/VisitsBoxWeights.lean#L21)<br>[`Flows.Anosov.Visits.MeasuredBox.disk_marginals`](../Flows/Anosov/Visits/VisitsDiskMarginals.lean#L26) |
| Proposition 12.6 | [`Flows.Anosov.Scales.directional`](../Flows/Anosov/Records/ScalesDirection.lean#L48)<br>[`Flows.Anosov.Records.CutoffDisplacements.refined`](../Flows/Anosov/Records/RefinedAtlas.lean#L104) |
| Lemma 13.1 | [`Flows.Anosov.Relative.Limit`](../Flows/Anosov/RelativeMotion/RelativeUniform.lean#L17)<br>[`Flows.Anosov.Relative.subdivide`](../Flows/Anosov/RelativeMotion/RelativeSubdivide.lean#L65) |
| Lemma 13.2 | [`Flows.Anosov.Relative.OneFlight`](../Flows/Anosov/RelativeMotion/RelativeReference.lean#L45)<br>[`Flows.Anosov.Relative.AtReference.one_flight`](../Flows/Anosov/RelativeMotion/RelativeOnePoint.lean#L48) |
| Lemma 13.3 | [`Flows.Anosov.Relative.Parameters.finite_bounds`](../Flows/Anosov/RelativeMotion/RelativeFiniteBounds.lean#L17)<br>[`Flows.Anosov.Relative.oriented_projected`](../Flows/Anosov/RelativeMotion/RelativeProjectedLimit.lean#L62) |
| Definition 13.4 | [`Flows.Anosov.Relative.TestArc.ForwardWitness`](../Flows/Anosov/RelativeMotion/RelativeWitness.lean#L53)<br>[`Flows.Anosov.Relative.oriented_tests`](../Flows/Anosov/RelativeMotion/RelativeWitnessTests.lean#L62) |
| Lemma 13.5 | [`Flows.Anosov.Relative.Parameters.specified_witness`](../Flows/Anosov/RelativeMotion/RelativeNearWitness.lean#L29)<br>[`Flows.Anosov.Relative.Parameters.near_witness`](../Flows/Anosov/RelativeMotion/RelativeNearWitness.lean#L58) |
| Lemma 13.6 | [`Flows.Anosov.Relative.Parameters.rigidity`](../Flows/Anosov/RelativeMotion/RelativeRigidity.lean#L27)<br>[`Flows.Anosov.Equilibrium.geometric_products`](../Flows/Anosov/Conformal/PlaqueGeometricProducts.lean#L21) |
| Lemma 14.1 | [`Flows.Anosov.Scales.carrytest`](../Flows/Anosov/Scales/ScalesCarryTest.lean#L23)<br>[`Flows.Anosov.Scales.witness_circuit`](../Flows/Anosov/Scales/ScalesWitnessCircuit.lean#L63) |
| Lemma 14.2 | [`Flows.Anosov.Scales.OneEnd`](../Flows/Anosov/Scales/ScalesOneEnd.lean#L19)<br>[`Flows.Anosov.Scales.atlas_estimates`](../Flows/Anosov/Records/ScalesLocalEstimates.lean#L37) |
| Lemma 14.3 | [`Flows.Anosov.Visits.Shift.FixedFirst`](../Flows/Anosov/Scales/VisitsShiftDisplacements.lean#L31)<br>[`Flows.Anosov.Scales.fixed_ordinary_displacements`](../Flows/Anosov/Scales/ScalesOrdinaryDisplacements.lean#L22) |
| Lemma 14.4 | [`Flows.Anosov.Scales.Band.bothEnds`](../Flows/Anosov/Scales/ScalesMainTerm.lean#L20)<br>[`Flows.Anosov.Scales.short_main_term`](../Flows/Anosov/Scales/ScalesShortEstimates.lean#L57) |
| Lemma 14.5 | [`Flows.Anosov.Scales.large_of_carries`](../Flows/Anosov/Scales/ScalesBothWitnesses.lean#L59)<br>[`Flows.Anosov.Scales.short_witness_scales`](../Flows/Anosov/Scales/ScalesShortEstimates.lean#L72) |
| Lemma 15.1 | [`Flows.Anosov.Records.Record.waiting`](../Flows/Anosov/Records/RecordsEstimate.lean#L19)<br>[`Flows.Anosov.Records.distinguished_partitions`](../Flows/Anosov/Records/RecordsDistinguished.lean#L69) |
| Lemma 15.2 | [`Flows.Anosov.Records.Estimates`](../Flows/Anosov/Records/RecordsEstimates.lean#L19)<br>[`Flows.Anosov.Records.both_displacements`](../Flows/Anosov/Records/RecordsBothDisplacements.lean#L22) |
| Lemma 15.3 | [`Flows.Anosov.Records.jump_integral`](../Flows/Anosov/Records/RecordsJump.lean#L21)<br>[`Flows.Anosov.Records.paired_jumps`](../Flows/Anosov/Records/RecordsPairedJumps.lean#L63) |
| Lemma 16.1 | [`Flows.Anosov.Flow.nonreturn_rectangle`](../Flows/Anosov/Sections/SectionInitial.lean#L90)<br>[`Flows.Anosov.Flow.rectangle_of_late_arcs`](../Flows/Anosov/Sections/SectionRectangle.lean#L37) |
| Lemma 16.2 | [`Flows.Anosov.Records.whole`](../Flows/Anosov/Sections/SectionWhole.lean#L32)<br>[`Flows.Anosov.Records.PlaqueDomain.UniformReturns.identities`](../Flows/Anosov/Sections/SectionCoordinates.lean#L149) |
| Theorem 16.3 | [`Flows.Anosov.Flow.return_structures`](../Flows/Anosov/Sections/AnosovMixing.lean#L31) |
| Corollary 16.4 | [`Flows.Anosov.Flow.strong_arc_covers`](../Flows/Anosov/Sections/AnosovMixing.lean#L42)<br>[`Flows.Anosov.Arcs.prescribed_arcs`](../Flows/Anosov/Arcs/ArcPrescribed.lean#L49) |

## Billiards

| Manuscript | Lean |
|---|---|
| Proposition 18.1 | [`Flows.Billiards3D.Section.rectangles`](../Flows/Billiards3D/Rectangles/SmallResult.lean#L30) |
| Lemma 19.1 | [`Flows.Billiards3D.Section.Orbit.incidence`](../Flows/Billiards3D/Geometry/Incidence.lean#L12)<br>[`Flows.Billiards3D.Section.ae_orbit`](../Flows/Billiards3D/Endpoints/Bilateral.lean#L55) |
| Lemma 19.2 | (i) [`Flows.Billiards3D.Section.Agree.energy`](../Flows/Billiards3D/Geometry/Energy.lean#L69)<br>(v) [`Flows.Billiards3D.Section.Agree.unique`](../Flows/Billiards3D/Geometry/Variation.lean#L219) |
| Lemma 19.3 | [`Flows.Billiards3D.Section.alignment_rates`](../Flows/Billiards3D/Geometry/Rates.lean#L12)<br>[`Flows.Billiards3D.Section.Alignment`](../Flows/Billiards3D/Geometry/Alignment.lean#L324) |
| Lemma 19.4 | [`Flows.Billiards3D.Section.curvature_rates`](../Flows/Billiards3D/Geometry/CurvatureRates.lean#L11)<br>[`Flows.Billiards3D.Section.Curvature.compare_earlier`](../Flows/Billiards3D/Geometry/Compare.lean#L377) |
| Lemma 19.5 | [`Flows.Billiards3D.Section.Curvature.slope_table`](../Flows/Billiards3D/Geometry/SlopeTable.lean#L11) |
| Lemma 19.6 | [`Flows.Billiards3D.Section.Polygon.endpoint_bound`](../Flows/Billiards3D/Endpoints/EndResult.lean#L40)<br>[`Flows.Billiards3D.Section.Polygon.Segment.jacobian_split`](../Flows/Billiards3D/Endpoints/EndSplit.lean#L41) |
| Lemma 20.1 | [`Flows.Billiards3D.Section.exchange_table`](../Flows/Billiards3D/Exchange/ExchangeTable.lean#L14)<br>[`Flows.Billiards3D.Section.Polygon.Crossed.unique`](../Flows/Billiards3D/Exchange/Segment.lean#L384) |
| Lemma 20.2 | [`Flows.Billiards3D.Section.Cutoff.Bounds`](../Flows/Billiards3D/Exchange/Size.lean#L102)<br>[`Flows.Billiards3D.Section.Cutoff.clearance`](../Flows/Billiards3D/Exchange/Size.lean#L145) |
| Lemma 20.3 | [`Flows.Billiards3D.Section.product_table`](../Flows/Billiards3D/Exchange/ExchangeTable.lean#L22)<br>[`Flows.Billiards3D.Section.Orbit.InQ.later`](../Flows/Billiards3D/Exchange/Cross.lean#L80) |
| Lemma 20.4 | [`Flows.Billiards3D.Section.exchange_bounds_table`](../Flows/Billiards3D/Exchange/SwapTable.lean#L82)<br>[`Flows.Billiards3D.Section.Coded.ExchangeBounds.symmetric`](../Flows/Billiards3D/Exchange/SwapAgreement.lean#L114) |
| Lemma 20.5 | [`Flows.Billiards3D.Collision.exists_small_setup_at`](../Flows/Billiards3D/Collision/CollisionScale.lean#L45)<br>[`Flows.Billiards3D.Section.projected_estimates`](../Flows/Billiards3D/Collision/Projected.lean#L59) |
| Lemma 20.6 | [`Flows.Billiards3D.Section.upper_visits`](../Flows/Billiards3D/Visits/VisitUpperSection.lean#L53)<br>[`Flows.Billiards3D.Visits.fraction`](../Flows/Billiards3D/Visits/VisitDeficit.lean#L17) |
| Lemma 21.1 | [`Flows.Billiards3D.Section.Branches`](../Flows/Billiards3D/Towers/WordFamily.lean#L13)<br>[`Flows.Billiards3D.Section.Coded.branches`](../Flows/Billiards3D/Towers/WordFamily.lean#L52) |
| Lemma 21.2 | [`Flows.Billiards3D.Section.Coded.unstable_integral_shift`](../Flows/Billiards3D/Towers/JoinOrigins.lean#L69)<br>[`Flows.Billiards3D.Section.Coded.unstable_integral`](../Flows/Billiards3D/Towers/JoinOrigins.lean#L85) |
| Proposition 21.3 | [`Flows.Billiards3D.Section.towers_of_mixing`](../Flows/Billiards3D/Towers/YoungTower.lean#L80) |
| Lemma 21.4 | [`Flows.Billiards3D.Section.Window.Data.tiles`](../Flows/Billiards3D/Tiles/TilePeriodicTiles.lean#L19)<br>[`Flows.Billiards3D.Section.tiled_towers`](../Flows/Billiards3D/Tiles/TileTower.lean#L43) |
| Theorem 21.5 | [`Flows.Billiards3D.Section.volume_mixing`](../Flows/Billiards3D/Results.lean#L19)<br>[`Flows.Billiards3D.Section.Coded.Carries.contact`](../Flows/Billiards3D/Mixing/ContactTower.lean#L34) |
| Theorem 21.6 | [`Flows.Framework.SectionAgreement.Product.from_section`](../Flows/Framework/Sections/SectionFromAgreement.lean#L37) |
| Corollary 21.7 | [`Flows.Billiards3D.Section.single_plaques_of_mixing`](../Flows/Billiards3D/Mixing/SinglePlaque.lean#L47) |
| Lemma 22.1 | [`Flows.Billiards3D.Front.lip_step`](../Flows/Billiards3D/Fronts/FrontCurvature.lean#L18)<br>[`Flows.Billiards3D.Front.lip_curvature`](../Flows/Billiards3D/Fronts/FrontCurvature.lean#L73) |
| Theorem 22.2 | [`Flows.Billiards3D.Front.theoremD`](../Flows/Billiards3D/Results.lean#L30) |
| Lemma 22.3 | [`Flows.Billiards3D.Front.Growth`](../Flows/Billiards3D/Fronts/FrontGrowth.lean#L25)<br>[`Flows.Billiards3D.Front.curvature`](../Flows/Billiards3D/Fronts/FrontGeometry.lean#L77) |
| Lemma 22.4 | [`Flows.Billiards3D.Front.chart_grazing`](../Flows/Billiards3D/Fronts/FrontGrazing.lean#L73)<br>[`Flows.Billiards3D.Collision.Slab`](../Flows/Billiards3D/Collision/CollisionSlab.lean#L14) |
| Lemma 22.5 | [`Flows.Billiards3D.Front.Rotation.Recent`](../Flows/Billiards3D/Rotation/RotationHeir.lean#L13)<br>[`Flows.Billiards3D.Front.Rotation.reductions`](../Flows/Billiards3D/Rotation/RotationSelection.lean#L11) |
| Lemma 22.6 | [`Flows.Billiards3D.Front.Rotation.Kernels`](../Flows/Billiards3D/Rotation/SweepScale.lean#L28)<br>[`Flows.Billiards3D.Front.Rotation.smoothed_on_plane`](../Flows/Billiards3D/Landing/DiskSumPlane.lean#L17) |
| Proposition 22.7 | [`Flows.Billiards3D.Front.Rotation.DiskTilt`](../Flows/Billiards3D/Landing/DiskReadyInputs.lean#L29)<br>[`Flows.Billiards3D.Front.Rotation.Transport.tilt_of_signed`](../Flows/Billiards3D/Rotation/TiltResult.lean#L21) |
| Lemma 22.8 | [`Flows.Billiards3D.Front.Angular.one_step`](../Flows/Billiards3D/Transport/AngularSection.lean#L39)<br>[`Flows.Billiards3D.Front.Rotation.Transport.Disk.chart_displacement`](../Flows/Billiards3D/Transport/TransportDisplacement.lean#L64) |
| Lemma 22.9 | [`Flows.Billiards3D.Front.Rotation.start_fixed`](../Flows/Billiards3D/Transport/StartFixed.lean#L45)<br>[`Flows.Billiards3D.Front.Rotation.Transport.Disk.first_identity`](../Flows/Billiards3D/Transport/WeakSeed.lean#L34) |
| Lemma 22.10 | [`Flows.Billiards3D.Front.Rotation.Transport.Identity`](../Flows/Billiards3D/Transport/TransportSigned.lean#L22)<br>[`Flows.Billiards3D.Front.Rotation.Transport.signed_charts`](../Flows/Billiards3D/Transport/EndLocalSignedCharts.lean#L28) |
| Lemma 22.11 | [`Flows.Billiards3D.Front.Rotation.Transport.Evolution.correction`](../Flows/Billiards3D/Transport/TransportBounds.lean#L29)<br>[`Flows.Billiards3D.Front.Rotation.Transport.Disk.signed_disks`](../Flows/Billiards3D/Transport/WeakDisk.lean#L15) |
| Proposition 22.12 | [`Flows.Billiards3D.Front.single_front_landing`](../Flows/Billiards3D/Rotation/SingleFront.lean#L27) |

## Appendix A

| Manuscript | Lean |
|---|---|
| Lemma A.1 | [`Flows.Anosov.Smoothing.flow_metric`](../Flows/Anosov/AdaptedMetric/MetricWitness.lean#L76)<br>[`Flows.Anosov.Flow.AdaptedMetric.multipliers`](../Flows/Anosov/AdaptedMetric/MetricAdapted.lean#L82) |
| Definition A.2 | [`Flows.Anosov.Flow.Tracks.forward`](../Flows/Anosov/Conformal/AppendixLimits.lean#L19)<br>[`Flows.Anosov.Flow.LeafDistance.stable_segment`](../Flows/Anosov/Equilibrium/AppendixArcFormula.lean#L40) |
| Lemma A.3 | [`Flows.Anosov.Equilibrium.conformal_measures`](../Flows/Anosov/Pressure/PlaqueEquilibrium.lean#L35)<br>[`Flows.Anosov.Flow.LeafDistance.stable_segment`](../Flows/Anosov/Equilibrium/AppendixArcFormula.lean#L40) |
| Lemma A.4 | [`Flows.Anosov.Equilibrium.equilibrium_in_box`](../Flows/Anosov/Equilibrium/EquilibriumInBox.lean#L25)<br>[`Flows.Anosov.Equilibrium.ProductFamilies.WeakProduct.ambient`](../Flows/Anosov/Equilibrium/AppendixWeakAmbient.lean#L49) |
| Lemma A.5 | [`Flows.Anosov.Equilibrium.geometric_products`](../Flows/Anosov/Conformal/PlaqueGeometricProducts.lean#L21)<br>[`Flows.Anosov.Flow.AdaptedMetric.geometric_equilibrium`](../Flows/Anosov/AdaptedMetric/MetricGeometric.lean#L131) |


## Supporting statements

| Manuscript | Lean constructions |
|---|---|
| Lemma 2.3a | [InvariantDensity](../Flows/Framework/InvariantDensity/InvariantDensity.lean), [NormalizedPasts](../Flows/Framework/InvariantDensity/NormalizedPasts.lean) |
| Lemma 2.9a | [MapProofIndex](../Flows/Framework/ReturnMaps/MapProofIndex.lean) |
| Lemma 4.4a | [SignedBlockLower](../Flows/Framework/Criteria/SignedBlockLower.lean) |
| Definition 12.1a | [VisitsArcPieces](../Flows/Anosov/Visits/VisitsArcPieces.lean), [VisitsBlend](../Flows/Anosov/Visits/VisitsBlend.lean) |
| Lemma 12.6a | [RefinedAtlas](../Flows/Anosov/Records/RefinedAtlas.lean) |
| Lemma 20.4a | [CollisionMixing](../Flows/Billiards3D/CollisionMixing.lean), [PeriodicTransfer](../Flows/Billiards3D/Coding/PeriodicTransfer.lean) |
| Appendix A, pressure and time-one entropy | [TimeOne](../Flows/Anosov/Equilibrium/TimeOne.lean), [MetricEntropy](../ErgodicTheory/MetricEntropy.lean) |

## Appendix B

These entries group the supporting constructions by argument. The
manuscript uses quotient collision states. The formal argument uses
periodic sets on the lift and a bilateral symbolic model. Numbering
refers to the proof by weak limits.

| Results | Construction | Lean |
|---|---|---|
| B.1–B.2 | Regular section and invariant measure | [SectionShift](../Flows/Billiards3D/RegularOrbits/SectionShift.lean), [InvariantCore](../Flows/Billiards3D/RegularOrbits/InvariantCore.lean) |
| B.3–B.4 | Itineraries and angular variations | [Generator](../Flows/Billiards3D/Coding/Generator.lean), [PencilGradient](../Flows/Billiards3D/TangentDirections/PencilGradient.lean) |
| B.5–B.6 | Flight margins and small sets | [Margins](../Flows/Billiards3D/Minimizers/Margins.lean), [FluxSlab](../Flows/Billiards3D/Tangencies/FluxSlab.lean) |
| B.7–B.9 | Finite domains, decay and regularity | [Polygon](../Flows/Billiards3D/Exchange/Polygon.lean), [IncidenceDecay](../Flows/Billiards3D/Minimizers/IncidenceDecay.lean), [PhysicalFlights](../Flows/Billiards3D/Minimizers/PhysicalFlights.lean) |
| B.10–B.12 | Finite exchange and uniform density | [FiniteSwap](../Flows/Billiards3D/Exchange/FiniteSwap.lean), [HalfDecay](../Flows/Billiards3D/Exchange/HalfDecay.lean), [FiniteExchange](../Flows/Billiards3D/ExchangeDensity/FiniteExchange.lean) |
| B.13–B.14 | Links and bilateral exchange | [Link](../Flows/Billiards3D/Chains/Link.lean), [BilateralExchange](../Flows/Billiards3D/BilateralExchange/BilateralExchange.lean) |
| B.15–B.18 | Clearance, grazing and limiting contacts | [ContactSheet](../Flows/Billiards3D/Tangencies/ContactSheet.lean), [SecondTangencies](../Flows/Billiards3D/TangentDirections/SecondTangencies.lean), [UniquePhysical](../Flows/Billiards3D/GrazingLimits/UniquePhysical.lean) |
| B.19–B.21 | Rejection, incoming sheet and volume | [OneSheet](../Flows/Billiards3D/ExceptionalVolume/OneSheet.lean), [ExceptionalVolume](../Flows/Billiards3D/ExceptionalVolume/ExceptionalVolume.lean) |
| B.22–B.23 | Chains and agreement on a half-orbit | [EventualNames](../Flows/Billiards3D/LocalErgodicity/EventualNames.lean), [CollisionChains](../Flows/Billiards3D/LocalErgodicity/CollisionChains.lean) |
| B.24–B.26 | Local connection and null cones | [Anchor](../Flows/Billiards3D/Chains/Anchor.lean), [GrazingConnection](../Flows/Billiards3D/Connectivity/GrazingConnection.lean), [NullCones](../Flows/Billiards3D/Connectivity/NullCones.lean) |
| B.27 | Prescribed vertices on each scatterer | [CollisionChains](../Flows/Billiards3D/LocalErgodicity/CollisionChains.lean) |
| B.28–B.29 | Transitions, connectivity and short walks | [Transitions](../Flows/Billiards3D/Visibility/Transitions.lean), [FlightConnected](../Flows/Billiards3D/Visibility/FlightConnected.lean), [TransitionTriangle](../Flows/Billiards3D/Visibility/TransitionTriangle.lean) |
| B.30 | Propagation of translated values | [WalkShifts](../Flows/Billiards3D/Ergodicity/WalkShifts.lean), [GlobalConstancy](../Flows/Billiards3D/Coding/GlobalConstancy.lean) |
| B.31–B.32 | Saturation and one-sided limits | [HopfMixing](../ErgodicTheory/HopfMixing.lean) |
| B.33 | Joint saturation via constant_of_saturated | [GlobalConstancy](../Flows/Billiards3D/Coding/GlobalConstancy.lean), [WeakLimits](../Flows/Billiards3D/Coding/WeakLimits.lean) |
| B.34 | Mixing via mixing_of_dense and mixing_of_weak_limits | [HopfMixing](../ErgodicTheory/HopfMixing.lean), [WeakLimits](../Flows/Billiards3D/Coding/WeakLimits.lean), [CollisionMixing](../Flows/Billiards3D/CollisionMixing.lean) |
