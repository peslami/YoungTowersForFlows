# Mathematical guide

A formalization in [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) of results from *Young towers for flows and exponential mixing*.

## Theorem A

[Theorem A](../Flows/Framework/Mixing/TheoremA.lean) states the three conclusions of
[Theorem 3.5](../Flows/Framework/Mixing/Main.lean) together in
`Flows.Framework.YoungStructure.Realization.theoremA`. The hypotheses
are a Young structure with exponential tail and conditions (F5) and (F6)
for its tower. Every such structure admits a
[realization](../Flows/Framework/Towers/Realization.lean).

1. Approximate landing of a finite signed measure is equivalent to
   exponential equidistribution to its mass times the tower measure.
   For fixed landing data a single rate works for every bound on total
   variation. Only the prefactor needs that bound.
2. Exponential mixing holds for bounded real and complex Hölder
   observables, with the two exponents chosen independently in (0, 1].
3. Equidistribution holds on every unstable plaque, uniformly in the
   past for each fixed Hölder exponent of the density.

The first and third estimates use [tests](../ErgodicTheory/Observables/Profiles.lean)
bounded by one and Lipschitz both in space and along the flow. The
supremum norm plus the Hölder seminorm bounds each term in
[the Hölder estimates](../Flows/Framework/Plaques/HolderEnvelope.lean).

## Young structures

[Definition 2.1](../Flows/Framework/Towers/YoungStructure.lean) gives the hypotheses (F1)–(F4) and the exponential tail condition. The [partial return count](../ErgodicTheory/Suspension/PartialReturn.lean) includes the last arrival even when the next departure is undefined. Every Young structure [admits a tower](../Flows/Framework/Towers/Realization.lean). Its [phase measure](../Flows/Framework/Towers/UniqueMeasure.lean) is independent of the realization.

[Strip images and coinciding origins](../Flows/Framework/Towers/YoungOrigins.lean) give the coordinate identities of Remark 2.2.

## Invariant density

For a reference measure satisfying the strip identities, [Lemma 2.3a](../Flows/Framework/InvariantDensity/InvariantDensity.lean) constructs a positive invariant density. The [Cesàro means](../Flows/Framework/InvariantDensity/TransferLimit.lean) admit a subsequence converging at every future. The [transfer equation](../Flows/Framework/InvariantDensity/TransferFixed.lean) normalizes the branch weights. The [symbolic marginal](../Flows/Framework/InvariantDensity/NormalizedPasts.lean) is defined using these adjusted weights. For incomplete past spaces the coding condition must be checked against this marginal.

## Natural extension

[Lemma 2.5](../ErgodicTheory/NaturalExtension/NaturalExtension.lean), `Flows.Framework.StripLaw.exists_naturalExtension`, constructs the invariant measure on futures and symbolic pasts. The [cylinder weights](../ErgodicTheory/NaturalExtension/Words.lean) determine the past measure at each future. The [limiting ratio](../ErgodicTheory/NaturalExtension/Ratio.lean) compares these measures with a fixed reference measure. Dividing by the integral of this ratio over futures gives a jointly measurable density relative to the two marginals. It is bounded above and away from zero and uniformly Hölder in the future coordinate.

## Measure of the tower

The [stable projection](../ErgodicTheory/NaturalExtension/Projection.lean) is defined on a shift-invariant domain of full measure. The [projected measure](../Flows/Framework/NaturalExtension/TowerMeasure.lean) has mass one and is invariant at every real time. The proof compares two subdivisions of an orbit segment. [Grouping consecutive returns](../ErgodicTheory/Suspension/LongerReturns.lean) on the same section leaves this measure unchanged.

The [suspension flow](../ErgodicTheory/Suspension/Suspension.lean) reduces each time coordinate to the unique representative in a half-open fiber. Its [projection identity](../Flows/Framework/NaturalExtension/FlowExtension.lean) holds for all real times on one set of full measure. The [forward formula](../ErgodicTheory/Suspension/ReturnCount.lean) counts an arrival at its exact arrival time.

For a block of $k$ returns the [departure strips](../Flows/Framework/Towers/WordStrips.lean) are the images of inverse words. The most recent letter acts last on the past coordinate. The [grouped strip law](../Flows/Framework/Towers/BlockBranches.lean) uses the product of the successive Gibbs weights. The [two clocks](../Flows/Framework/Towers/BlockReturns.lean) retain their exact relation, and the [count of complete blocks](../Flows/Framework/Towers/BlockCount.lean) is the original count divided by $k$ and rounded down.

[Regrouping the symbolic past](../Flows/Framework/Towers/BlockCoding.lean) sends the original joint measure to the grouped extension. This gives the [iterated Young structure](../Flows/Framework/Towers/YoungIterate.lean) of Remark 2.4. Its [phase measure](../Flows/Framework/Towers/IterateMeasure.lean) agrees with the original one for every choice of the two realizations.

Grouping $k$ successive returns preserves [exponential integrability](../Flows/Framework/Towers/GroupedTimes.lean) with exponent $c/k$ for an original exponent $c$. For [signed return times](../Flows/Framework/Suspension/GroupedSegments.lean), both the integrated observable and the mean time acquire a factor of $k$. When the coding sends the symbolic measure to the invariant rectangle measure, the [rectangle formula](../Flows/Framework/Suspension/GroupedRectangle.lean) then uses a single signed return. Positivity of the grouped time gives a positive mean for the original time.

## Unfolding the suspension

The [integer changes of origin](../Flows/Framework/Replacement/IntegerStep.lean) preserve the unrestricted product measure. The [unfolding formula](../Flows/Framework/Replacement/TowerUnfolding.lean) integrates a sum over these origins against the normalized tower measure. For the [unstable heights](../Flows/Framework/Replacement/RealizedUnfolding.lean), exactly one preceding return interval contains each translated height almost everywhere. Integrating this identity against a nonnegative kernel of integral one gives the [partition of unity](../Flows/Framework/Replacement/UnstableCutoff.lean).

The [unstable suspension measure](../Flows/Framework/Plaques/UnstableMeasure.lean) projects to the same phase measure. Its [integral formula](../Flows/Framework/Plaques/UnstableIntegral.lean) integrates first over the preceding return interval, then over futures with the joint density, and finally over the past marginal. Splitting the height into [unit levels](../Flows/Framework/Plaques/HeightLevels.lean) gives the [delayed contributions](../Flows/Framework/Plaques/LevelValue.lean) at each fixed future and past.

The [delayed family](../Flows/Framework/Plaques/LevelFamily.lean) satisfies [uniform profile estimates](../Flows/Framework/Plaques/LevelRegular.lean) at every delay for almost every past. The [translation estimate](../Flows/Framework/Plaques/HeightTranslation.lean) separates the overlap of the two intervals from the two endpoint contributions. The [future estimate](../Flows/Framework/Plaques/LevelFuture.lean) accounts for variation of both the density and the observable.

## Invariant rectangles

For a rectangle with a bounded positive density bounded away from zero, the [branch identity](../Flows/Framework/Suspension/RectangleLaw.lean) is required almost everywhere on each strip. The [arrival sets](../Flows/Framework/Suspension/ArrivalSets.lean) have Borel representatives, even when the past maps are injective only on conull sets. Integrating the density over each full past image gives the [Gibbs identity](../Flows/Framework/Suspension/RectangleGibbs.lean), the [strip law](../Flows/Framework/Suspension/RectangleWeights.lean) and [logarithmic distortion](../Flows/Framework/Suspension/RectangleDistortion.lean) under the uniform Hölder bound.

The [backward itinerary](../Flows/Framework/Suspension/RectangleItinerary.lean) gives the natural extension measure by [uniqueness on cylinders](../Flows/Framework/Suspension/InvariantPasts.lean). A [Borel graph](../Flows/Framework/Suspension/PastGraph.lean) identifies the past coordinate from the geometric error bounds. Thus [Lemma 2.6(i)](../Flows/Framework/Suspension/RectangleExtension.lean) recovers the rectangle measure even for incomplete past spaces.

[Lemma 2.6(ii)](../Flows/Framework/Suspension/RectangleStructure.lean) constructs a Young structure when both clocks have a positive lower bound after grouping and the grouped return satisfies the orbit estimates. Every realization projects to the given rectangle measure on the section. The [phase integral](../Flows/Framework/Suspension/SignedRectangle.lean) uses the original signed stable clock, whose mean is positive.

## Continuous representatives

[Lemma 2.7](../Flows/Framework/Suspension/ContinuousVersion.lean) extends a Hölder bound on almost every pair to every pair without increasing the constant. The proof compares two points through an intermediate point in a dense set. The [family theorem](../Flows/Framework/Suspension/MeasurableVersion.lean) gives joint measurability and the [density version](../Flows/Framework/Suspension/DensityVersion.lean) preserves both marginal normalizations.

## Alignment times

The [alignment identities](../Flows/Framework/ReturnMaps/AlignedClocks.lean) in Lemma 2.8 give the two signed clocks for a single rectangle return. A [section length](../Flows/Framework/ReturnMaps/StripLengths.lean) prescribed on each strip defines one function of the future exactly when the prescriptions agree on all intersections. First returns give this agreement. For general returns with pairwise null intersections the prescriptions agree off a measurable null set. The [signed integral identity](../Flows/Framework/ReturnMaps/OriginIntegrals.lean) cancels the change of origin under an invariant return measure.

For first returns, [Kac’s formula](../ErgodicTheory/Inducing/Kac.lean) and [invariance of the induced measure](../ErgodicTheory/Inducing/InducedMeasure.lean) give the [rectangle integral](../Flows/Framework/ReturnMaps/FirstReturnChart.lean) for bounded measurable real functions. A positive integrable section roof gives unit mass in phase space and a positive mean stable time.

## From maps to flows

In a common future coordinate the [inverse quotient weight](../Flows/Framework/ReturnMaps/PlaqueJacobian.lean) is the density of the projected arrival plaque divided by the forward Jacobian at departure. The [holonomy product criterion](../Flows/Framework/ReturnMaps/HolonomyProduct.lean) derives the return cocycle from limiting Jacobian products, exponential bounds on the logarithms of their tails and unstable distortion. The [section estimates](../Flows/Framework/ReturnMaps/HolonomyCocycle.lean) also give a sufficient bound for the unstable distortion of a whole return. Given the [logarithmic cocycle estimates](../Flows/Framework/ReturnMaps/PlaqueCocycle.lean) with rate $\beta$, the [logarithm of the quotient weight](../Flows/Framework/ReturnMaps/QuotientJacobian.lean) has variation bounded by a constant times $(\sqrt{\beta})^n$ on arrival cylinders of length $n$.

The [domain of infinite returns](../Flows/Framework/ReturnMaps/InfiniteFutures.lean) is measurable and has full measure under the reference strip law. Each [restricted branch](../Flows/Framework/ReturnMaps/FutureRestriction.lean) maps bijectively onto this domain. Identifying the label fibers with the original strips requires unique strip membership at every retained future. Under this condition the [restricted section](../Flows/Framework/ReturnMaps/FutureSection.lean) preserves the quotient identity and the integrability estimates.

The [stable contraction argument](../Flows/Framework/ReturnMaps/PlaqueContraction.lean) uses the inverse chart on one compact stable plaque to control the diameters of images of long words. The [past projection](../Flows/Framework/ReturnMaps/PlaqueCoding.lean) is continuous and intertwines prepending a symbol with its stable branch. The [lifted section](../Flows/Framework/ReturnMaps/PlaqueSection.lean) preserves the total length of every cylinder and the [roof estimates](../Flows/Framework/ReturnMaps/PlaqueRoof.lean).

Given the [symbolic section data](../Flows/Framework/ReturnMaps/MapSection.lean) of Proposition 2.9, the [backward roof estimate](../Flows/Framework/ReturnMaps/RoofVariation.lean) gives convergence of the unstable alignment series. The [two origins](../Flows/Framework/ReturnMaps/MapOrigins.lean) satisfy the return identities. On a common cylinder of $N$ returns the [shift variation](../Flows/Framework/ReturnMaps/MapShift.lean) is at most $5C\alpha^{N/2}/(1-\alpha)$. The [clock bounds](../Flows/Framework/ReturnMaps/MapClocks.lean) and [tail estimate](../Flows/Framework/ReturnMaps/MapTail.lean) compare section lengths with signed times.

For injective future itineraries the [separation metric](../Flows/Framework/ReturnMaps/FutureMetric.lean) preserves the Borel sets and gives a uniform Lipschitz bound for the shift. Given the quotient change of variables and exponential variation of the logarithmic weights, the [invariant quotient measure](../Flows/Framework/ReturnMaps/FutureMeasure.lean) has full support and retains the integrability estimates for the adjusted stable time.

Both [grouped clocks](../Flows/Framework/ReturnMaps/MapBlocks.lean) exceed any prescribed time for all sufficiently long words. The [grouped construction](../Flows/Framework/ReturnMaps/MapIterate.lean) uses the same invariant future measure for every such length. It gives a Young structure when the three orbit estimates hold for the grouped return with the common exponent. If the section length has an exponential integral with exponent $b$ and the roof is bounded above by $L$, the grouped stable time for $n$ returns admits exponent $b/(Ln)$.

## Recurrence

[Lemma 3.2](../Flows/Framework/Visits/VisitEquivalence.lean) characterizes exponentially frequent visits by two inequalities for a [family of weights](../Flows/Framework/Visits/VisitFamily.lean) with uniformly bounded integrals. For a set containing the image of a full inverse word, the [strip integral bound](../Flows/Framework/Visits/BranchVisits.lean) gives strict decay of the integral of the exponential visit penalty. This proves [exponential frequency](../Flows/Framework/Visits/WordFrequency.lean) for such sets.

## Displacement and the single-box criterion

A flow can have different return times when measured from stable and unstable origins. Write $s(x,y)$ for the time shift between these origins at future $x$ and past $y$. The displacement around a rectangle is

$$
T(x,x';y,v)=s(x',v)-s(x,v)-s(x',y)+s(x,y).
$$

[Lemma 3.1](../Flows/Framework/Displacement/Displacement.lean), `Flows.Framework.selfsimilar`, transfers an inverse branch acting on the futures to the corresponding stable map acting on the pasts. The return times cancel in the alternating sum.

The [displacement conditions](../Flows/Framework/Displacement/DisplacementBands.lean) use one family of visit weights. The boxes, gauge and exceptional set stay fixed across each band of scales. The estimates apply along both pairs from the triple measures after every finite sequence of inverse branches. The [coherence estimates](../Flows/Framework/Displacement/BoxIteration.lean) bound the accumulated error when the past changes within a box. The [single-box implications](../Flows/Framework/Displacement/OneBoxConditions.lean) connect these conditions to the two criteria below.

[Proposition 4.1](../Flows/Framework/Criteria/Criterion.lean), `Flows.Framework.singleBox_of_star`, proves the implication from (F5*) to (F5) and (F6) for the full box. The [single-box gauge](../Flows/Framework/Criteria/SingleBox.lean) is

$$
D(x,x')=\sup_{y\ne v}\frac{|T(x,x';y,v)|}{d_J(y,v)^\eta}.
$$

It may be infinite. For each fixed pair of distinct pasts the quotient is continuous in the two future coordinates by (F3). Its supremum is therefore lower semicontinuous. The [measure estimates](../Flows/Framework/Criteria/DisplacementMeasures.lean) use the original measures on triples and retain both endpoint bounds. The implication is a geometric criterion. The deduction of exponential mixing additionally requires the decay theorem.

[Proposition 4.2](../Flows/Framework/Criteria/FullBox.lean), `Flows.Framework.symbolic_of_fullBox`, gives the converse for symbolic pasts. A common prefix transfers to the futures by Lemma 3.1. The proof combines the [accumulated coherence error](../Flows/Framework/Criteria/Coherence.lean) with contraction in the future coordinate to obtain a [relative estimate](../Flows/Framework/Criteria/PrefixEstimate.lean) uniform in the scale. The projection need not be injective.

The [specializations to Young structures](../Flows/Framework/Criteria/YoungBox.lean) use the geometric marginal for the forward implication and a shift-invariant domain of full measure for the converse. The [symbolic replacement](../Flows/Framework/Criteria/Recoding.lean) enlarges the coding domain by all finite prefixes. It preserves the exponential tail and the [tower and phase measures](../Flows/Framework/Criteria/RecodedMeasure.lean). The converse permits exceptional pasts in the size and coherence estimates. For each pair of futures, the displacement bound at almost every reference past must hold simultaneously for every second past, as follows from the displayed gauge hypothesis.

[Interval branches](../Flows/Framework/Criteria/UniformNonintegrabilityCriterion.lean) give a criterion in terms of differentiated roof series. For [distances on unstable plaques](../Flows/Framework/Criteria/ContactMixing.lean), taking long blocks gives the contraction needed for the displacement conditions.

[Vanishing displacement](../Flows/Framework/Obstructions/ObstructionFailure.lean) obstructs exponential decay on the suspension. The proof sums the contributions of all return counts and uses analytic continuation.

## Exponential moments

The [clock identity](../Flows/Framework/Profiles/PastClocks.lean) compares the two preceding return sums by the difference of the endpoint shifts. The [conditional recurrence](../Flows/Framework/Profiles/PastStep.lean) removes one symbol at each step. It gives [uniform stable moments](../Flows/Framework/Profiles/PastUniform.lean) for every fixed future and [unstable moments](../Flows/Framework/Profiles/PastSums.lean) integrated over the past marginal, with one range of exponents for all return lengths.

The [forward moment](../Flows/Framework/Profiles/ForwardMoment.lean) bounds the measure of futures with [few completed returns](../Flows/Framework/Profiles/FewReturns.lean). A return at the observation time counts as completed. Choosing a threshold linear in time gives [averaged stable contraction](../Flows/Framework/Profiles/AveragedContraction.lean) uniformly in both stable coordinates. The [complex estimate](../Flows/Framework/Profiles/ComplexContraction.lean) has the same decay rate.

## Profiles and approximate landing

A [profile](../ErgodicTheory/Observables/Profiles.lean) specifies a past and a density in future and height coordinates. [Observations](../Flows/Framework/Landing/Observations.lean) integrate first in height and then against the normalized future measure. For a regular profile with radius $R$ and height norm bound $K$, a test bounded by $L$ gives an absolute integral at most $(1+2R)KL$.

[Approximate landing](../Flows/Framework/Landing/Landing.lean) allows the past, profile and delay to vary measurably with a label. The [delayed observation](../Flows/Framework/Landing/ProfileFamily.lean) is integrable even before the delay has elapsed. The constant test controls the difference between the signed mass and the integrated profile masses.

The [forward implication in Theorem 3.5(i)](../Flows/Framework/Mixing/Equidistribution.lean) uses the [regular profile estimate](../Flows/Framework/Mixing/PlaqueRate.lean) as a hypothesis. The [integral over delays](../Flows/Framework/Mixing/DelayedDecay.lean) contributes a second factor of the approximation cost. The [scale choice](../Flows/Framework/Mixing/LandingScale.lean) gives an explicit decay rate independent of the total variation of the signed measure.

The [converse](../Flows/Framework/Mixing/LandingConverse.lean) uses a representation of the invariant mean by delayed profiles. Normalizing the label measure and scaling the profiles by the signed mass times the original label mass gives one family for every approximation scale. The [integer levels](../Flows/Framework/Mixing/LandingLevels.lean) supply the exponential delay integral from a geometric tail. [Exceptional labels](../Flows/Framework/Mixing/RegularLabels.lean) can be assigned zero profiles without changing any level integral.

## Individual unstable plaques

The [normalized interval kernel](../Flows/Framework/Mixing/HeightKernel.lean) thickens a future density into a [regular profile](../Flows/Framework/Mixing/ThickProfile.lean). For a test with time Lipschitz constant $L$, the [cost of removing the height average](../Flows/Framework/Mixing/WindowAverage.lean) is at most $L$ times the interval radius for densities bounded by one. The [single-plaque estimate](../Flows/Framework/Mixing/SinglePlaque.lean) follows from the regular profile estimate with half its decay rate, uniformly in the choice of plaque.

## Amplitudes and dyadic differences

An [amplitude](../Flows/Framework/Profiles/Amplitudes.lean) has a height norm bound and a bound on variation along the plaque whose sum is at most one. The [observation estimate](../Flows/Framework/Profiles/AmplitudeBounds.lean) uses the square root of the support length. For regular profiles, [interpolation](../Flows/Framework/Plaques/ScaleInterpolation.lean) trades half the exponent for decay of the [amplitude coefficients](../Flows/Framework/Plaques/ScaleAmplitude.lean) with the dyadic index.

The [triangular kernel](../Flows/Framework/Profiles/TentKernel.lean) satisfies a refinement identity at adjacent widths. The [finite decomposition](../Flows/Framework/Profiles/DyadicSplitting.lean) telescopes pointwise to the average at the finest width. [Continuity of translations](../Flows/Framework/Profiles/HeightContinuity.lean) gives [convergence in L²](../Flows/Framework/Profiles/TentLimit.lean) for every fixed initial scale.

Triangular smoothing equals [two successive interval averages](../Flows/Framework/Profiles/SuccessiveAverages.lean). The [Sobolev estimate](../Flows/Framework/Profiles/SobolevInputs.lean) uses the one-dimensional H¹ convention of a locally absolutely continuous representative with square-integrable derivative. The input at each scale is bounded by the smaller of the L² norm and the H¹ norm multiplied by the dyadic factor.

For each bounded Borel test, the [observation series](../Flows/Framework/Profiles/ObservationSeries.lean) converges in increasing index order at every real time. The [output mass identity](../Flows/Framework/Profiles/OutputMass.lean) leaves only the zeroth index to correct when [centering the series](../Flows/Framework/Profiles/CenteredObservation.lean) with a reference profile of mass one.

A [smooth reference profile](../Flows/Framework/Profiles/SmoothReference.lean) of mass one exists on every plaque. Subdividing a [signed time shift](../Flows/Framework/Profiles/SignedReferenceSteps.lean) $b$ into steps of size at most one half expresses the change in its index-zero observation as a sum of at most $2(1+|b|)$ centered observations with a common coefficient and a common unit amplitude.

For radius $R \ge 1$, a [partition into at most $3R$ pieces](../Flows/Framework/Profiles/AmplitudePartition.lean) recovers the profile pointwise. Translating each piece to the origin preserves both amplitude bounds. The [recentering identity](../Flows/Framework/Profiles/Recenter.lean) expresses the centered observation of the full profile as a finite sum of centered observations of unit amplitudes. The time offsets have absolute value at most $R$, and the sum of absolute coefficients is at most $CR^2$.

The [change to stable heights](../Flows/Framework/Profiles/StableEntry.lean) adds the shift $\varsigma(x,y)$ to the height argument of each output. At index zero the reference uses its own past. The centered profile has [zero product integral](../Flows/Framework/Profiles/EntryMass.lean) and [uniform support and height bounds](../Flows/Framework/Profiles/EntryBounds.lean). The [observation identity](../Flows/Framework/Profiles/EntryObservation.lean) separates the error from averaging over the past into the input contribution and, at index zero, a reference contribution.

Under the exponential tail, the [entry error decays exponentially](../Flows/Framework/Profiles/EntryDecay.lean) uniformly over all unit amplitudes, indices and scales $Q\ge 0$ for a fixed reference. The [unit interval estimate](../Flows/Framework/Profiles/JointContraction.lean) uses the upper density bound once. Summing over [consecutive intervals](../Flows/Framework/Profiles/EntryWindows.lean) covering the support and applying the [height pairing estimate](../Flows/Framework/Profiles/WindowPairing.lean) gives half the decay rate of the squared difference.

The [triangular average is differentiable at every height](../Flows/Framework/Profiles/TentDifferentiation.lean). The [signed kernel estimate](../Flows/Framework/Profiles/HeightConvolution.lean) gives the derivative bound $4/r_j$ for the dyadic output of a unit amplitude. After the change of origin, [the derivative and future Hölder bounds](../Flows/Framework/Profiles/StableOutput.lean) both scale as $C/r_j$. The [stable entry theorem](../Flows/Framework/Profiles/EntryEstimates.lean) combines these bounds with support, zero mass and exponential accuracy.

The [square norms of the triangular kernel and its derivative](../Flows/Framework/Profiles/TentSquareNorm.lean) control the output at each height. For a fixed reference, the [pointwise estimates](../Flows/Framework/Profiles/EntryPointwise.lean) bound the entry value, its height derivative and its future Hölder seminorm by $B/r_j^2$ each, uniformly in the index and scale $Q\ge 0$.

## Stable averaging and transfer

At fixed future and height, [disintegration](../Flows/Framework/Cancellation/StableDisintegration.lean) integrates the symbolic past against its normalized conditional measure. The [full stable average](../Flows/Framework/Cancellation/StableMeanNorm.lean) first converts unstable heights to stable heights. Both this average and the [transfer at any return depth](../Flows/Framework/Cancellation/StableTransfer.lean) contract the product $L^2$ norm. The [change of origin across returns](../Flows/Framework/Cancellation/ReturnCoordinates.lean) uses the two endpoint shifts and holds almost everywhere.

[Removing the first past symbol](../Flows/Framework/Cancellation/HeadIntegration.lean) shows that the [transfer at depth $n$](../Flows/Framework/Cancellation/TransferPowers.lean) equals the $n$th power of the transfer at depth one. The full average after $n$ returns agrees almost everywhere with transfer of the initial full average. [Inserting an operator between returns](../Flows/Framework/Cancellation/ReturnIteration.lean) preserves this identity whenever the operator preserves square integrability and the full average.

At fixed future and stable height, the [partial average](../Flows/Framework/Cancellation/BoxSectionMean.lean) uses the normalized restriction of the past measure to each box section and leaves uncovered values unchanged. For countably many disjoint measurable sections, [the section estimates](../Flows/Framework/Sections/SectionMean.lean) give preservation of the integral, contraction in $L^2$ and orthogonality of the residual to the average.

The [jointly measurable partial average](../Flows/Framework/Cancellation/StableBox.lean) contracts the product square norm. After the [return to unstable heights](../Flows/Framework/Cancellation/BoxAbsorption.lean), the full stable average absorbs every insertion of this operator. For any nonnegative measurable real weight depending on the future, [weighted orthogonality](../Flows/Framework/Cancellation/BoxOrthogonality.lean) holds whenever the input has finite weighted square integral.

## Differences of translates

The [derivative estimate](../Flows/Framework/Cancellation/TranslateBounds.lean) controls the height norm of a translate difference linearly in the increment. Both this bound and the uniform height bound persist through [successive returns and partial averages](../Flows/Framework/Cancellation/EntryIterate.lean). For a finite base measure $m$, the [supremum of the normalized differences](../Flows/Framework/Cancellation/WidthScale.lean) is at most $2 C \sqrt{m(\mathrm{univ})} \, r^{-\eta}$ at entry scale $r>0$ for $0 \le \eta \le 1$.

For sufficiently small scales and a common bound on the base mass, the [relevant increments](../Flows/Framework/Cancellation/RelevantWindow.lean) lie between $r^{1+\beta/2}$ and $r^{1-\beta/2}$. At fixed past the [variation between futures](../Flows/Framework/Cancellation/EntryVariation.lean) contracts during the first block of returns. The [logarithmic depth estimate](../Flows/Framework/Cancellation/InitialDepth.lean) gives the bound $r^2$ for the normalized difference when the block coefficient is at least $6/(\gamma |\log \lambda|)$.

At every positive dyadic index, integrating the profile over a height interval leaves [two endpoint integrals](../Flows/Framework/Cancellation/HeightBlock.lean) of length $r$. The [endpoint estimate persists](../Flows/Framework/Cancellation/EntryBlock.lean) through all returns and partial averages. [Comparison with the interval mean](../Flows/Framework/Cancellation/WidthMean.lean) then [bounds the product norm of the iterate](../Flows/Framework/Cancellation/IterateWidth.lean) by $4\sqrt{m(\mathrm{univ})}\,r/b + 2b^\eta A_i$ for every interval length $0<b\le 1$, where $A_i$ is the width of the iterate.

## Endpoint measures

The [weighted base measure](../Flows/Framework/Cancellation/VisitBase.lean) uses a density depending only on the future. [Replacing the past](../Flows/Framework/Cancellation/PastReplacement.lean) inside the active box preserves this measure by disintegration. For an incoming measure bounded by $\Theta m_w$, the [two endpoint estimates](../Flows/Framework/Cancellation/VisitEndpoints.lean) give the same bound after replacement and $\Theta e^{C\varepsilon}m_w$ after the inverse return.

For a shift bounded in absolute value by $d$, [symmetry of the height integral](../Flows/Framework/Cancellation/ShiftEnergy.lean) reduces the comparison to positive increments up to $d$. The [image measure bound](../Flows/Framework/Cancellation/VariableEnergy.lean) applies separately at each fixed increment. The resulting [variable shift estimate](../Flows/Framework/Cancellation/EntryShifts.lean) bounds the norm of the change in the normalized difference by $5\sqrt{\Theta}\min(1,(d/u)^\eta)A_i$ for $0<u\le 1$.

The [single-box criterion](../Flows/Framework/Criteria/OneBoxMixing.lean) implies exponential mixing under the tail assumption. [Stopping cylinders](../Flows/Framework/Criteria/CylinderExit.lean) admit a [geometric sum estimate](../Flows/Framework/Criteria/CylinderSum.lean) on arbitrary measurable sets of futures.

For [displacement comparable to a distance](../Flows/Framework/Criteria/CylinderData.lean), [retaining cylinders](../Flows/Framework/Criteria/CylinderDescendants.lean) of comparable size preserves at least half the mass of the parent. The [resulting pairs](../Flows/Framework/Criteria/CylinderMixing.lean) prove the single-box criterion and exponential mixing.

## Pairs on one unstable plaque

The [joint measure of the original future and the witness triple](../Flows/Framework/Cancellation/WitnessJoint.lean) uses the visit weight on the distinguished set. [Adding the restricted past](../Flows/Framework/Cancellation/EndpointProduct.lean) supplies the box mass. [Summing over disjoint boxes](../Flows/Framework/Cancellation/WitnessMeasure.lean) gives a finite measure for [both ordered pairs](../Flows/Framework/Cancellation/InitialPairs.lean). The second endpoint retains the factor tail bound after comparison with the weighted joint measure.

For each prescribed pair of futures satisfying the continuation hypothesis, [the full set of pasts](../Flows/Framework/Cancellation/PairPasts.lean) accounts for the order of integration in the displacement bounds. [Common replacements](../Flows/Framework/Cancellation/PairContinuation.lean) preserve admissibility almost everywhere. Along a finite sequence of paired returns, [the gauge recurrence](../Flows/Framework/Cancellation/PairGauge.lean) bounds the relative translation and shows when stopping forces an exceptional endpoint.

On a common section, the [normalized conditional densities](../Flows/Framework/Sections/SectionDensity.lean) have the same reference measure. Their minimum defines the [common replacement](../Flows/Framework/Cancellation/CommonPast.lean). After $k$ inverse returns, each [remainder](../Flows/Framework/Cancellation/PastLoss.lean) is bounded by $L\lambda^{\zeta k}$ times the corresponding endpoint measure, uniformly over sections. The [integrated square estimate](../Flows/Framework/Cancellation/DominatedMean.lean) retains the square of this factor.

The [symbolic boxes](../Flows/Framework/Cancellation/SymbolicBoxes.lean) inherit the geometric bounds under projection. The [common transition](../Flows/Framework/Cancellation/PairChoice.lean) stops separated pairs and retains the past when both endpoints are uncovered. [Each projected measure](../Flows/Framework/Cancellation/PairEndpoints.lean) is dominated by its own full replacement. [Iteration](../Flows/Framework/Cancellation/PairEvolution.lean) multiplies the initial endpoint bounds by at most $e^{C\varepsilon k}$ at depth $k$, retaining the tail factor on restrictions of the initial measure.

The [large-factor estimate](../Flows/Framework/Cancellation/PairGap.lean) bounds the difference of the two profiles on the strict upper tail. [Translation invariance in height](../Flows/Framework/Cancellation/TerminalPair.lean) transfers the initial inverse returns to the pair measure and gives a terminal estimate using the initial profile bound. At a separation, [the exceptional-set estimate](../Flows/Framework/Cancellation/SeparationCost.lean) uses both endpoint bounds and the almost-everywhere stopping implication.

The [initial geometric estimates](../Flows/Framework/Cancellation/WitnessReach.lean) integrate first over the original future, then over its witness triple and finally over the restricted past. [Measurable tests](../Flows/Framework/Cancellation/ReachablePair.lean) propagate the consequences of reachability through each common transition. A measurable hull preserves the outer measure of the exceptional union, so the [sum of the separation costs](../Flows/Framework/Cancellation/SeparationSum.lean) requires no measurability assumption on the exceptional set.

Each [density remainder](../Flows/Framework/Cancellation/PairLoss.lean) restores the full replacement at its endpoint when added to the common measure on continuing pairs. [Integration in height](../Flows/Framework/Cancellation/HeightMass.lean) removes the endpoint translations. The [density contribution](../Flows/Framework/Cancellation/DensityCost.lean) retains the geometric decay factor and includes the growth from the next inverse return.

For a change of partner, the [relative translation](../Flows/Framework/Cancellation/PartnerOffset.lean) equals the displacement because the two return times agree. The [estimate on one factor band](../Flows/Framework/Cancellation/PartnerBand.lean) uses the upper endpoint for the displacement and the lower endpoint for the measure bound. The [dyadic sum](../Flows/Framework/Cancellation/PartnerSum.lean) is uniform in the cutoff. [Averaging over common pasts](../Flows/Framework/Cancellation/PartnerMean.lean) preserves this estimate.

For each fixed pair, [the endpoint identities](../Flows/Framework/Cancellation/EndpointAverage.lean) hold at almost every height. [The gap decomposition](../Flows/Framework/Cancellation/GapStep.lean) separates the stopped part from the continuing gap and the three replacement errors. [The triangle inequality on the product](../Flows/Framework/Cancellation/GapTriangle.lean) gives a [recurrence over successive returns](../Flows/Framework/Cancellation/GapRecurrence.lean) with coefficient one on the next gap.

The [weighted width envelope](../Flows/Framework/Cancellation/WidthEnvelope.lean) discounts earlier widths. The [common decay rate](../Flows/Framework/Cancellation/ReplacementTail.lean) absorbs the growth of the endpoint measures for small visit exponents. For [both initial comparisons](../Flows/Framework/Cancellation/PairInput.lean), the [sum of replacement errors](../Flows/Framework/Cancellation/ReplacementSum.lean) decays geometrically in the initial block length. [Splitting the initial factor](../Flows/Framework/Cancellation/GapCut.lean) and combining the five estimates gives [Lemma 6.4 for real profiles](../Flows/Framework/Cancellation/EarlierGap.lean).

## Losses at visits

The [weighted loss identity](../Flows/Framework/Cancellation/VisitLoss.lean) records the discarded profile at each return with the weight transported through the remaining steps. The [growth of the width envelope](../Flows/Framework/Cancellation/VisitGrowth.lean) and [near equality at the last return](../Flows/Framework/Cancellation/NearLoss.lean) bound the loss on every prefix of the block.

[Transport to both endpoints](../Flows/Framework/Cancellation/RecentTransport.lean) bounds the [accumulated loss on recent returns](../Flows/Framework/Cancellation/RecentGap.lean). Combining it with the [earlier returns](../Flows/Framework/Cancellation/NearPairs.lean) gives a [uniform comparison for both witness pairs](../Flows/Framework/Cancellation/SmallPairGap.lean).

The [covariance identity](../Flows/Framework/Cancellation/BoxCovariance.lean) compares two pasts at the same two future coordinates. Integrating against the [product of the normalized section measures](../Flows/Framework/Cancellation/WitnessSquare.lean) with one factor of the section mass recovers the original witness measure on either projection. The [displacement bound](../Flows/Framework/Cancellation/WitnessTests.lean) controls the size of the translation. Its [integrated norm](../Flows/Framework/Cancellation/RectangleCost.lean) is at most twice the norm of the gap between the two future coordinates.

On the set of large displacements, [telescoping full steps](../Flows/Framework/Cancellation/ShiftTelescope.lean) leaves a residual increment of at most one step. The [endpoint estimates](../Flows/Framework/Cancellation/SquareShifts.lean) control this remainder in the [translation estimate](../Flows/Framework/Cancellation/SquareTranslation.lean). A [comparison at two heights](../Flows/Framework/Cancellation/ShiftTransfer.lean) then transfers the bound to the [original future](../Flows/Framework/Cancellation/OriginalTranslation.lean) on the same set.

The [lower mass comparison](../Flows/Framework/Cancellation/OffsetMass.lean) gives the [weighted estimate inside the boxes](../Flows/Framework/Cancellation/CoveredEnergy.lean). The [uncovered part](../Flows/Framework/Cancellation/UncoveredEnergy.lean) uses the uniform height bound. The [finite average](../Flows/Framework/Cancellation/EntryAverageIdentity.lean) telescopes to a normalized difference at a longer increment. Estimating the [difference from the average](../Flows/Framework/Cancellation/AverageGap.lean) gives the [bound on the distinguished set](../Flows/Framework/Cancellation/DistinguishedAverage.lean). The [parameter estimates](../Flows/Framework/Cancellation/AverageParameters.lean) allow the [averaging length to be fixed first](../Flows/Framework/Cancellation/AverageChoices.lean).

The [window for a large difference](../Flows/Framework/Cancellation/NearWindow.lean) keeps the [longer increment](../Flows/Framework/Cancellation/AverageWindow.lean) within the unit interval. Combining these bounds with the pair estimates proves [Lemma 6.5 for real profiles](../Flows/Framework/Cancellation/SmallVisits.lean). Near equality at the final return forces a small norm on the distinguished set at every visit after the initial block.

## Cancellation at positive indices

[Restricting the losses](../Flows/Framework/Cancellation/VisitRestriction.lean) and [summing the visits](../Flows/Framework/Cancellation/VisitSumBound.lean) bounds the contribution of the distinguished set. The [weighted visit inequality](../Flows/Framework/Cancellation/VisitProfile.lean) gives a [strict coefficient](../Flows/Framework/Cancellation/BlockBracket.lean) at the last return. The [earlier widths](../Flows/Framework/Cancellation/EnvelopeStep.lean) carry one extra discount. A [single visit parameter](../Flows/Framework/Cancellation/BlockParameters.lean) therefore gives [contraction over a block](../Flows/Framework/Cancellation/BlockContraction.lean) whenever the initial envelope exceeds the threshold.

[Iteration over complete blocks](../Flows/Framework/Cancellation/BlockDecay.lean) yields [power decay](../Flows/Framework/Cancellation/BlockPower.lean) for the [final width](../Flows/Framework/Cancellation/LastWidth.lean). Choosing the [height interval](../Flows/Framework/Cancellation/WidthBalance.lean) and [removing the visit weight](../Flows/Framework/Cancellation/StableEntryBound.lean) gives [Proposition 6.6 for real profiles](../Flows/Framework/Cancellation/EntryCancellation.lean). The [return count](../Flows/Framework/Cancellation/BlockTime.lean) is logarithmic in the reciprocal width and uniform over the [entry profiles](../Flows/Framework/Cancellation/CancellationEntry.lean).

The [integrated height norm](../Flows/Framework/Cancellation/ShortNorm.lean) retains the cancellation gain. To estimate the derivative after stable transfer, use the [entry representative](../Flows/Framework/Cancellation/EntryLine.lean) and [weighted translation bounds](../Flows/Framework/Cancellation/WeightOrigin.lean). The [conditional moment at twice the exponent](../Flows/Framework/Cancellation/PrecedingSquare.lean) supplies the square integrable bound for [averaging the derivatives](../Flows/Framework/Cancellation/VariableMean.lean). This gives the [stable transfer estimate](../Flows/Framework/Cancellation/ShortTransfer.lean) and the [height bounds in unstable coordinates](../Flows/Framework/Cancellation/ShortLine.lean).

For two futures with a common past, the [clock identity](../Flows/Framework/Cancellation/ShortClocks.lean) cancels the interior shifts. Compare the [two entry profiles](../Flows/Framework/Cancellation/ShortFiber.lean) and the [two density factors](../Flows/Framework/Cancellation/ShortVariation.lean) before [integrating their difference](../Flows/Framework/Cancellation/ShortMean.lean). The [past marginal estimate](../Flows/Framework/Cancellation/PastSquare.lean) controls the resulting exponential weight. This proves [future regularity](../Flows/Framework/Cancellation/ShortStable.lean) and [readiness at the cancellation time](../Flows/Framework/Cancellation/ShortReady.lean). The [observation identity](../Flows/Framework/Cancellation/ShortObservation.lean) expresses the original observation at the current stable origin.

The [change of past](../Flows/Framework/Cancellation/ShortPairing.lean) gives an integral of the difference of the two tests. At a fixed first past, use a [common height interval](../Flows/Framework/Cancellation/ShortWindow.lean) centered at the negative preceding time of a reference future. The [section estimate](../Flows/Framework/Cancellation/PastSectionBound.lean) and the [exponential moment](../Flows/Framework/Cancellation/ShortMoment.lean) give the [observation error](../Flows/Framework/Cancellation/ShortError.lean). [Combining the errors](../Flows/Framework/Cancellation/ShortCombine.lean) proves [Lemma 6.7 for real profiles](../Flows/Framework/Cancellation/ShortReplacement.lean) and reduces centered decay to the delayed input at index zero.

The [single-scale example](../Flows/Framework/Cancellation/ResonanceArrival.lean) bounds the norm change for a truncated oscillating amplitude under a shift of one period.

## Eigenfunctions of the suspension

[Time translation](../ErgodicTheory/Spectral/TimeTranslation.lean) on a product and a
[bounded interval of observation](../ErgodicTheory/Spectral/OrbitCutoff.lean) give
[strong continuity](../ErgodicTheory/Spectral/StrongContinuity.lean) for every jointly
measurable flow preserving a σ-finite measure.

On the [suspension](../ErgodicTheory/Spectral/EigenSuspension.lean), first identify
the coefficient on each [vertical interval](../ErgodicTheory/Spectral/EigenInterval.lean).
A [single crossing](../ErgodicTheory/Spectral/EigenCrossing.lean) gives its return
equation. The [square integral](../ErgodicTheory/Spectral/EigenIntegrability.lean)
is finite on the section. Approximation by functions of a
[finite past](../ErgodicTheory/Spectral/EigenPast.lean) and repeated use of the
[return equation](../ErgodicTheory/Spectral/EigenFuture.lean) then yield the
[future representation](../Flows/Framework/Eigenfunctions/EigenCoefficient.lean) in Lemma 7.1.

At the unstable origin the [backward phase](../Flows/Framework/Eigenfunctions/EigenBackward.lean)
depends only on the past. For a [bounded Lipschitz approximation](../Flows/Framework/Eigenfunctions/EigenApproximation.lean)
of the future coefficient, [inverse contraction](../Flows/Framework/Eigenfunctions/EigenVariation.lean)
allows a [fixed reference future](../Flows/Framework/Eigenfunctions/EigenComparison.lean).
Invariance controls the integral error and gives the
[past representation](../Flows/Framework/Eigenfunctions/EigenFactor.lean).
[Lemma 7.1](../Flows/Framework/Eigenfunctions/TowerEigen.lean) states both representations
on the realized suspension.

[Lemma 7.2](../Flows/Framework/Eigenfunctions/NoEigen.lean) gives ergodicity and excludes
nonconstant eigenfunctions on both flows. The [constant modulus](../Flows/Framework/Eigenfunctions/EigenModulus.lean)
reduces the nonzero frequency case to a nonvanishing coefficient.
[Box selection](../Flows/Framework/Eigenfunctions/EigenBox.lean) supplies [four corners](../Flows/Framework/Eigenfunctions/EigenCorners.lean)
whose displacement is nonzero and shorter than a period.
[Invariant indicators and projection](../ErgodicTheory/Spectral/EigenErgodic.lean)
give ergodicity and the conclusions on the original flow.

For Lemma 7.3, [compact operators on the tensor product](../ErgodicTheory/Spectral/TimeTensor.lean)
exclude invariant kernels on the centered subspace. The
[diagonal action](../ErgodicTheory/Spectral/TimeDiagonal.lean) then gives a uniform
bound for time averages over the full initial ball.
[Composition with the flow](../ErgodicTheory/Spectral/TimeKoopman.lean) realizes
this action on observables. The [real time-mean estimate](../ErgodicTheory/Spectral/TimeSquare.lean)
applies to the [normalized suspension](../Flows/Framework/Eigenfunctions/TowerTimeMean.lean).

[Signed unfolding](../Flows/Framework/Replacement/SignedUnfolding.lean) gives the
mass and observation identities for the [normalized input](../Flows/Framework/Replacement/TowerInput.lean).
The lower bound on the roof gives a [uniform count](../Flows/Framework/Replacement/InputCount.lean)
of the origins in a bounded height interval.
The time-mean estimate gives a [common delay for finite families](../ErgodicTheory/Spectral/CommonDelay.lean)
and then for [families with finite approximations](../ErgodicTheory/Spectral/DelayNets.lean)
in the square integral norm.

The [delayed sum](../Flows/Framework/Replacement/DelayedOrigins.lean) agrees with the translated
input after normalization on a common full set. A [finite list of returns](../Flows/Framework/Replacement/DelayDepths.lean)
works for all futures at a fixed past, giving [uniform regularity](../Flows/Framework/Replacement/DelayedRegular.lean)
independently of the delay. [Subsequence estimates](../Flows/Framework/Replacement/ProfileNets.lean)
give finite approximations for [tower inputs](../Flows/Framework/Replacement/InputNets.lean)
and [exponentially decreasing outputs](../Flows/Framework/Replacement/OutputNets.lean).

The [arrival density](../Flows/Framework/Replacement/ArrivalDensity.lean) preserves the
[observation before averaging](../Flows/Framework/Replacement/ArrivalObservation.lean).
Averaging over the past gives [exponential height decay](../Flows/Framework/Replacement/ArrivalDecay.lean)
uniformly in the delay. The [exact pairing](../Flows/Framework/Replacement/DelayPairing.lean)
with [final tests](../Flows/Framework/Replacement/FinalTest.lean) gives [one common delay](../Flows/Framework/Replacement/DelayUniform.lean)
for a centered family with uniform support and regularity bounds under
the tower eigenfunction criterion.

At index zero the [common delay](../Flows/Framework/Replacement/DelayEntry.lean) works for
every unit amplitude. The [shifted estimates](../Flows/Framework/Replacement/DecayShift.lean)
control the weighted height derivative and the variation in the future.
The [averaging error](../Flows/Framework/Replacement/ArrivalGap.lean) reduces to
[a height window](../Flows/Framework/Replacement/ArrivalWindow.lean) for each fixed past.

## Recovery in the height coordinate

A [weighted height bound](../Flows/Framework/Recovery/WeightedHeight.lean) in the translated coordinate $s+d$ controls the [absolute height integral](../Flows/Framework/Recovery/WeightedIntegral.lean) uniformly in the displacement $d$. Outside the interval $(-b,b)$, the height norm gains a factor $e^{c(d-b)}$ for any positive rate $c$ at most the weight exponent. Integrating this factor using the [unstable return moments](../Flows/Framework/Recovery/RecoveryTail.lean) gives a uniform estimate for [outer height cutoffs](../Flows/Framework/Recovery/RecoveryShell.lean).

The [smooth height partition](../Flows/Framework/Recovery/HeightPartition.lean) consists of a central cutoff and differences of successive cutoffs. Its first derivative bound is uniform in the radius and index. Multiplication by each piece contracts the height norm and preserves [Sobolev regularity](../Flows/Framework/Recovery/SobolevCutoff.lean) with a uniform bound. The [integral identity](../Flows/Framework/Recovery/PartitionIntegral.lean) applies to every integrable real function with a measurable height coordinate.

The [depth assignment](../Flows/Framework/Recovery/RecoveryIndex.lean) reserves depth zero for the central piece of the initial mean. Every other depth is the number of returns plus the shell index. The [integrated piece estimates](../Flows/Framework/Recovery/LocalizedDecay.lean) give [exponential decay after summing labels](../Flows/Framework/Recovery/RecoveryDecay.lean). The [regrouping theorem](../Flows/Framework/Recovery/RecoveryRegroup.lean) recovers the limit of the means provided the shell integrals represent their successive differences and satisfy the stated size bound.

The [recovered profiles](../Flows/Framework/Recovery/RecoveredPlaque.lean) multiply the localized height factors by the joint density at the coded past. The [shell identity](../Flows/Framework/Recovery/PastKernelIntegral.lean) integrates the partition over height, future and past. The [recovery theorem from mean estimates](../Flows/Framework/Recovery/MeanRecovery.lean) constructs a single family for every real time and bounded Borel test. The convergence and estimates of the plaque means remain hypotheses.

Under a [backward return](../Flows/Framework/Recovery/HeightTransport.lean), the height argument increases by the preceding unstable return time. The observation time remains fixed. For [profiles constant along unstable plaques](../Flows/Framework/Recovery/PastTransport.lean), the return shifts the symbolic past and translates the height. If the weighted errors of the plaque approximations tend to zero, their [observations converge](../Flows/Framework/Recovery/MeanLimit.lean) and the successive corrections telescope from any initial return count.

For a jointly measurable profile with uniformly bounded weighted height norm and weighted Hölder constant $L$ in the future coordinate, the [plaque mean](../Flows/Framework/Recovery/PlaqueMean.lean) uses the normalized measure $H(x,y)\,d\nu_I(x)$ at fixed past $y$. After $n$ backward returns the [weighted error](../Flows/Framework/Recovery/MeanContraction.lean) is at most $L(\lambda^\gamma)^n$, where $\lambda$ is the inverse contraction factor and $\gamma>0$ is the Hölder exponent. The [successive correction](../Flows/Framework/Recovery/MeanCorrection.lean) has at most twice this bound in the height coordinate translated by the elapsed time of $n+1$ returns.

The [integrated height norm of the initial mean](../Flows/Framework/Recovery/InitialMean.lean) is at most the original integrated height norm at every return depth. The [integral triangle inequality](../Flows/Framework/Recovery/MeanSize.lean) preserves the decay rate when averaging over each plaque. With the Sobolev bounds for the [correction sequence](../Flows/Framework/Recovery/CorrectionSize.lean) and the observation identity for bounded measurable tests, these estimates [give the hypotheses for recovery](../Flows/Framework/Recovery/MeanAssembly.lean).

The [Sobolev mean theorem](../Flows/Framework/Recovery/SobolevMean.lean) constructs a locally absolutely continuous representative by integrating [measurable slopes](../Flows/Framework/Recovery/SobolevVersion.lean). The derivative retains the translated weight. This gives [uniform Sobolev bounds for the corrections](../Flows/Framework/Recovery/SequenceRegularity.lean). Under the exponential tail, [recovery of ready stable profiles](../Flows/Framework/Recovery/StableRecovery.lean) holds for $q\ge 1$. Changing from unstable height $s$ to stable height $s-\varsigma(x,y)$ preserves the observation at every real time. One family works for all bounded measurable tests, with the profile bounds on a common full set of symbolic pasts.

## Centered decay from a one-step estimate

The [recovery coefficient estimate](../Flows/Framework/Decay/RecoveryWeights.lean) integrates the minimum of the height norm and a uniform Sobolev bound over the normalized past measure. Interpolating the two resulting estimates gives [joint exponential decay](../Flows/Framework/Decay/RecoveryExponent.lean) in the recovery level and window index, even after the quadratic cost of [recentering](../Flows/Framework/Decay/LocalWindowBounds.lean). When the recovered masses sum to zero, [subtracting a common reference](../Flows/Framework/Decay/RecoveryCancellation.lean) preserves the observation sum.

For a [recovered product profile](../Flows/Framework/Decay/RecoveryProduct.lean), the dyadic input operator acts only on the height factor. The [observation estimate](../Flows/Framework/Decay/ProductObservation.lean) includes profiles of zero height norm. At each depth the [series majorant](../Flows/Framework/Decay/RecoveryIntegral.lean) can be integrated term by term over the past. The [family estimate](../Flows/Framework/Decay/RecoveredFamily.lean) combines these bounds in an absolutely convergent double series under the recovery and zero-mass hypotheses.

The [replacement reduction](../Flows/Framework/Replacement/StableReplacement.lean) separates the [two index ranges](../Flows/Framework/Replacement/ReplacementCases.lean). Positive indices use the logarithmic scale of the dyadic width and zero delay. Index zero requires one delay for all unit amplitudes at each pair of scales $Q_c\ge Q$. The [mass calculation](../Flows/Framework/Replacement/ReplacementMass.lean) uses the constant test at arbitrarily late times. Under the exponential tail, these two estimates for each $0<\gamma<\zeta/2$ with a fixed reference imply centered decay.

The [recovery identity](../Flows/Framework/Decay/RecoveryIdentity.lean) at the constant test supplies the mass cancellation. The [two-scale estimate](../Flows/Framework/Decay/ReplacementStep.lean) allows any zero-index scale $Q_c \ge Q$ with constants uniform in both scales. For [symbolic recovery](../Flows/Framework/Decay/SymbolicRecovery.lean), the joint density provides the required Hölder bounds. The [choice of representatives](../Flows/Framework/Decay/RecoveryVersion.lean) preserves all observation integrals on changing the profiles on one common null set of pasts.

The [one-step inequality](../Flows/Framework/Decay/LocalWindow.lean) keeps the Lipschitz test fixed while varying the plaque, unit amplitude and observation time. A [truncated exponential weight](../Flows/Framework/Decay/WindowWeight.lean) gives a finite upper bound before decay is known. The [weighted inequality](../Flows/Framework/Decay/WindowStep.lean) retains geometric decay in both summation indices. Combining [early and late times](../Flows/Framework/Decay/WindowContraction.lean) gives a contraction independent of the truncation time.

The [choice of rate](../Flows/Framework/Decay/WindowRate.lean) allows the replacement delay to depend on the initial scale. The [centered decay theorem under the one-step hypothesis](../Flows/Framework/Decay/WindowDecay.lean) chooses a scale in $(\log 2)\mathbb N$ above both thresholds. The [replacement at index zero](../Flows/Framework/Replacement/DelayedBounds.lean) and the positive-index estimate supply both inputs to this argument.

## Comparison with a reference profile

For a fixed [reference profile](../Flows/Framework/Plaques/ReferenceProfile.lean), two estimates suffice for plaque decay. One compares a regular profile with its mass times the reference observation. The other controls changes of the reference observation over intervals of length at most one half. Applying the density formula to the constant function gives [convergence to the invariant mean](../Flows/Framework/Plaques/ReferenceMean.lean) under these estimates. The [reduction](../Flows/Framework/Plaques/ReferenceDecay.lean) covers all real times.

The [centered estimate](../Flows/Framework/Plaques/CenteredEstimate.lean) for unit amplitudes at nonnegative times extends to signed times and every fixed support radius. The [comparison proof](../Flows/Framework/Plaques/CenteredComparison.lean) sums the dyadic estimates and controls short shifts of the smoothed reference. With an exponential tail, [centered decay implies plaque decay](../Flows/Framework/Plaques/CenteredReduction.lean), real and complex mixing, the landing criterion and equidistribution on individual plaques. The [averaging error](../Flows/Framework/Replacement/ArrivalCost.lean) uses the preceding return to control the number of height intervals.

## Hölder mixing

The [backward orbit estimates](../Flows/Framework/Plaques/UnstableRegular.lean) give unstable regularity of real Hölder observables on each short time interval and its translated overlap. For Hölder exponent β and orbit exponent ζ the resulting exponent is ζβ/2. The [density reduction](../Flows/Framework/Plaques/RegularDensityBounds.lean) therefore reduces the representation step to observables with this regularity.

The [density formula](../Flows/Framework/Plaques/DensityFormula.lean) holds for all real times and bounded Borel tests. The [exponential tail](../Flows/Framework/Plaques/DelayTail.lean) gives a finite label measure with an exponential delay moment. The [uniform representation](../Flows/Framework/Plaques/DensityProfiles.lean) and [landing criterion](../Flows/Framework/Mixing/LandingReduction.lean) reduce mixing and landing to the [regular plaque decay estimate](../Flows/Framework/Mixing/Main.lean) under the exponential tail hypothesis.

The [mixing reduction](../Flows/Framework/Mixing/MixingReduction.lean) uses the representation together with decay for regular profiles. Integrating over labels gives the [Lipschitz correlation estimate](../Flows/Framework/Mixing/DensityCorrelation.lean). The [lower Lipschitz envelope](../Flows/Framework/Plaques/HolderEnvelope.lean) then gives the [Hölder estimate](../Flows/Framework/Mixing/HolderMixing.lean) with the decay rate multiplied by the second Hölder exponent. The [complex expansion](../Flows/Framework/Mixing/ComplexCorrelation.lean) preserves this rate. Applying the same representation to the [constant density](../Flows/Framework/Mixing/InvariantProfiles.lean) supplies the invariant mean used in the landing converse.

The [centered estimate](../Flows/Framework/Decay/CenteredDecay.lean) holds for any fixed smooth reference. The [shadowing criterion](../Flows/Framework/Mixing/ShadowLanding.lean) converts delayed signed densities to approximate landing. The [thickened plaque estimate](../Flows/Framework/Mixing/Thickened.lean) covers smooth kernels and normalized intervals.

## Anosov geometry

The [local graph transform](../Flows/Anosov/Geometry/ChartNeighborhood.lean) uses strict
derivative bounds at each point. On a [finite atlas](../Flows/Anosov/Geometry/ChartPatches.lean)
with compact chart closures these bounds give a common Hölder estimate
for derivatives of the invariant graphs.

The [projected line fields](../Flows/Anosov/Geometry/Bridge.lean) have Hölder derivatives
in finite aligned atlases for the [smooth flow model](../Flows/Anosov/Geometry/Model.lean).
This model includes spatial regularity of fixed-time maps. The [local integral
curves](../Flows/Anosov/Geometry/CurveSolve.lean) retain the derivative exponent jointly
in time and initial position.

[Prescribed transverse disks](../Flows/Anosov/Geometry/BoxPrescribed.lean) admit adapted local coordinates with Hölder derivatives. The [circulation formula](../Flows/Anosov/Geometry/CircuitFundamental.lean) gives the time added by four strong lifts and is [additive under subdivision](../Flows/Anosov/Geometry/CircuitSplit.lean).

The [geometric criterion](../Flows/Anosov/Plante/CircuitCriterion.lean) identifies failure of joint integrability with existence of a nonzero small circuit. For the transitive flow model, [such a circuit implies topological mixing](../Flows/Anosov/Plante/PlanteSufficient.lean).

Joint integrability gives a [compact global section](../Flows/Anosov/Plante/PlanteGlobalSection.lean). Under the additional mixing hypothesis, [transverse coordinates](../Flows/Anosov/Plante/PlanteTransfer.lean) agree in distance on overlapping chart domains.

The [Plante criterion](../Flows/Anosov/Plante/PlanteCriterionFinal.lean) relates topological mixing, failure of joint integrability and nonzero circuit time for the transitive flow model. The [orientation cover](../Flows/Anosov/Orientation/OrientationReduction.lean) preserves the pressure, lifts equilibrium measures and transfers correlation bounds.

The [adapted heights](../Flows/Anosov/Geometry/HeightsAtlas.lean) have a uniform Hölder estimate in a finite family of boxes. The [product of the transverse derivatives](../Flows/Anosov/Passages/PassagePositive.lean) is comparable with the absolute Jacobian.

[Uniform passage estimates](../Flows/Anosov/Passages/PassageAllPassages.lean) control the mixed time derivatives, distortion, Jacobians and integrals along tracked slices.

[Generator regularity](../Flows/Anosov/Geometry/Generated.lean) follows from the maximal flow theorem of the [TauCeti contributors](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), licensed under Apache 2.0. [Density of periodic points](../Flows/Anosov/Characterization/PeriodicDense.lean) uses two transverse first returns. The [converse mixing implication](../Flows/Anosov/Characterization/MixingConverse.lean) requires a measure of full support.

For a topologically mixing flow with adapted expansion bounds, [weighted separated sets](../Flows/Anosov/Pressure/PlaquePaired.lean) give the same growth rate in both time directions for every sufficiently small common radius. The resulting [conformal measures](../Flows/Anosov/Conformal/PlaqueConformalArcs.lean) have uniform mass bounds on arcs and transform under holonomy with a continuous time shift. For the [unstable geometric potential](../Flows/Anosov/Pressure/PlaqueZeroPaired.lean) the rate is zero.

The [invariant product measure](../Flows/Anosov/Equilibrium/AppendixRealize.lean) gives [equilibrium uniqueness and pressure](../Flows/Anosov/Pressure/PlaqueEquilibrium.lean). For topologically mixing flows, the [first-return structures, arc estimates and exponential mixing theorem](../Flows/Anosov/Sections/AnosovMixing.lean) use the original metric. The mixing conclusion holds without an orientation assumption.

[Theorem B](../Flows/Anosov/Characterization/TheoremB.lean) gives the four equivalent conditions for a transitive Anosov flow generated by a C³ vector field. The [equilibrium measure](../Flows/Anosov/Equilibrium/TransitiveEquilibrium.lean) is unique, has full support and is ergodic. Its [box formula](../Flows/Anosov/Equilibrium/EquilibriumInBox.lean) uses one normalization for every crossing weak stable plaque.

On an Anosov section, the [first-return construction](../Flows/Anosov/Sections/SectionRealization.lean) uses the transverse interval density and visit bounds. The [shifted suspension](../Flows/Anosov/Sections/SectionProjection.lean) identifies the phase measure for every realization.

The [equilibrium Jacobian estimates](../Flows/Anosov/Visits/VisitsEquilibriumJacobian.lean) use a common exponent for the ambient measure, normalized measures on strong unstable arcs and terminal integrals on the initial label intervals. Long arcs admit a subdivision into equal lengths. The bound holds for every normalized combination of the local arc measures.


## Billiard geometry

The public [Billiard3D library](https://github.com/carlangelo-liverani/Billiard3D/tree/34d582095a221c4e47e480fb4e2b857a282dc263) is a dependency for billiard geometry. Copyright 2026 Giovanni Canestrari, Shuang Chen, Carlangelo Liverani. Licensed under Apache 2.0.

For regular bilateral collision itineraries, [incidence and distance estimates](../Flows/Billiards3D/Geometry/Incidence.lean) give [time alignment](../Flows/Billiards3D/Geometry/Rates.lean). The [curvature estimates](../Flows/Billiards3D/Geometry/CurvatureRates.lean) and [slope comparisons](../Flows/Billiards3D/Geometry/SlopeTable.lean) use constants uniform over these itineraries.

[Endpoint coordinates](../Flows/Billiards3D/Endpoints/EndResult.lean) give the flux density on each positive-length window and an exponential bound on symmetric products of inverse incidence factors. [Exchange of itineraries](../Flows/Billiards3D/Exchange/ExchangeTable.lean) applies to finite windows and bilateral orbits.

[Exchange bounds](../Flows/Billiards3D/Exchange/SwapTable.lean) compare the restricted product measures. The files on shifts, clearance and collision classes adapt the indicated arguments of Canestrari, Chen and Liverani under Apache 2.0.

### Collision-map mixing in Theorems C and D

The [main declarations](../Flows/Main.lean) for C and D use the
[table and finite horizon definitions][ccl-table] of Canestrari, Chen and
Liverani (CCL). The scatterers are closed balls of positive, possibly
different radii in three dimensions. Distinct periodic lifts are strictly
separated. Finite horizon means that every straight line meets the interior
of the scatterers. The [collision theorem](../Flows/Billiards3D/CollisionMixing.lean)
has the following type.

```lean
theorem mixing_of_finiteHorizon {T : Billiard3D.Table}
    (hT : T.FiniteHorizon) : T.Mixing
```

For a table $T$, write $F$ for the collision map `T.F` and $\mu$ for the [collision measure][ccl-mu] `T.mu`, normalized by the mass of one cell. CCL’s [definition of `T.Mixing`][ccl-mixing] requires that for all measurable sets $A,B$ in the lifted position and velocity space, invariant under lattice translations of the position,

$$
\lim_{n\to\infty}\mu(A\cap (F^n)^{-1}B)=\mu(A)\mu(B).
$$

The normalized measure uses the outgoing flux on one chosen lift of each
sphere. The fundamental representatives can extend outside a fixed cube.
The periodicity of the observables permits changes of lift. The theorem
[`shifted_mixing_of_finiteHorizon`](../Flows/Billiards3D/CollisionMixing.lean#L15) transfers the limit to the section
obtained by a short free flight at the [fixed offset](../Flows/Billiards3D/Geometry/Orbit.lean).

The proof has three main steps.

1. **From local chains to the transition graph.** Minimizing polygons and
   exchange estimates give [chains of stable and unstable links](../Flows/Billiards3D/LocalErgodicity/CollisionChains.lean).
   For any prescribed conull set of vertices, each scatterer contains a
   chain class of full relative measure. An edge of the transition graph requires a family
   of flights of positive collision measure. The shortest gap across a split
   of labels gives connectivity. Reversal and perturbation of a simple
   grazing give [closed walks of lengths two and three](../Flows/Billiards3D/Ergodicity/AllPowers.lean)
   with a common base.
   Different lifts in the construction may have the same quotient label.
2. **Joint saturation on the collision shift.** Record the current and
   next scatterers and the relative lattice translation at each collision.
   The [bilateral coding](../Flows/Billiards3D/Coding/BilateralModel.lean)
   identifies a full-measure part of the section with its symbolic image.
   The paper works with asymptotic collision states. Here a link gives
   eventual agreement of symbols in one direction. For a real square
   integrable function saturated in both directions, intersect its two
   full-measure sets before testing any pair. For each forward translate
   pull this intersection back by the shift. Apply
   [constant_mass](../Flows/Billiards3D/Coding/GlobalConstancy.lean)
   to the inverse image of each Borel set of values. The chains supply one
   value per scatterer for each translated indicator. The walks force
   periods two and three and connectivity identifies the values. Thus
   [constant_of_saturated](../Flows/Billiards3D/Coding/WeakLimits.lean)
   gives an almost everywhere constant function.
3. **Weak limits.** In
   [HopfMixing.mixing_of_dense](../ErgodicTheory/HopfMixing.lean)
   take the weak limit of the forward iterates of a centered function,
   then of the backward iterates of that limit along the same ultrafilter
   tending to infinity. The latter limit is saturated in both directions
   by weak closedness and the one-sided limit argument. It is constant.
   Pairing it with the centered function shows that the first limit has
   squared norm zero. For the shift, continuous functions on the compact
   finite-alphabet product are the dense tests. Eventual agreement gives
   convergence on each finite coordinate window. Finally
   [transfer](../Flows/Billiards3D/Coding/PeriodicTransfer.lean) gives
   the limit for periodic sets with normalized flux on one cell.

See Babillot, [Lemma 1](https://doi.org/10.1007/BF02773153), for the
two directions of time, and Coudène, Hasselblatt and Troubetzkoy,
[Theorems 3.1 and 3.3](https://arxiv.org/pdf/1406.4015v2#page=8),
for saturation and mixing.

The proof uses the spherical geometry of the stated tables. It requires
no complexity bound and makes no assertion about the general
multidimensional setting of Bálint, Chernov, Szász and Tóth (2002).

### Separate proof through the K-property

The [entropy argument](../Flows/Billiards3D/Coding/LinkSaturation.lean)
uses the same bilateral coding and geometric estimates. A zero-entropy
binary partition is constant along links on a set of full measure.
Propagation for its translates proves
[triviality of the Pinsker algebra](../Flows/Billiards3D/Coding/Pinsker.lean).
The [collision K-property](../Flows/Billiards3D/Coding/Kolmogorov.lean)
follows from the resulting triviality of the remote future. The import
`Flows.Billiards3D.CollisionMixing` is independent of this argument.

### Reusable entropy and mixing results

The namespace `FlowEntropy` contains the [finite partition theory](../ErgodicTheory/Entropy.lean).
For an invertible measure-preserving map on a space of total mass one,
the [entropy rate](../ErgodicTheory/Entropy/Blocks.lean) equals the entropy
of the current symbol conditioned on the strict future.
The [partition identity](../ErgodicTheory/Entropy/PartitionRate.lean)
relates this formula to `Flows.ErgodicTheory.partitionEntropy`.
[Adjoining a partition](../ErgodicTheory/Entropy/Generated.lean) leaves
the rate unchanged if its cells are measurable modulo zero in the algebra
of bilateral names or if its rate is zero. The [saturation theorem](../ErgodicTheory/Entropy/Saturation.lean)
handles both directions on a common conull set.

The [K-criterion](../ErgodicTheory/Entropy/Kolmogorov.lean) treats events
with a measurable representative in every completed future. The
[implication from this criterion to mixing](../Flows/Ergodic/Mixing.lean)
uses [decreasing projections](../Flows/Ergodic/Decreasing.lean) from TauCeti.
These results do not require a billiard model.

### Use of the collision limit

The limit supplies the qualitative premise in CCL’s [`main_theorem`][ccl-main].
For Lemma 20.5 the [collision estimates](../Flows/Billiards3D/Collision/CollisionScale.lean)
apply CCL’s `equi_of_mixing`, exposed as [`equidistribution_of_mixing`][ccl-main],
to standard families. The resulting quantitative estimates enter condition
(Q4) of the rectangle construction. The tower argument then gives decay in
elapsed time. No mixing rate for the collision map or mixing assumption on
the flow is required.

[ccl-table]: https://github.com/carlangelo-liverani/Billiard3D/blob/34d582095a221c4e47e480fb4e2b857a282dc263/Billiard3D/Setting/Setting.lean#L63-L93
[ccl-main]: https://github.com/carlangelo-liverani/Billiard3D/blob/34d582095a221c4e47e480fb4e2b857a282dc263/Billiard3D/Main.lean#L78-L157
[ccl-mu]: https://github.com/carlangelo-liverani/Billiard3D/blob/34d582095a221c4e47e480fb4e2b857a282dc263/Billiard3D/Setting/BilliardMeasure.lean#L621
[ccl-mixing]: https://github.com/carlangelo-liverani/Billiard3D/blob/34d582095a221c4e47e480fb4e2b857a282dc263/Billiard3D/Equidistribution/Mixing.lean#L17-L19

### Visits and rectangle construction

A [common lower fraction](../Flows/Billiards3D/Visits/VisitLowerSection.lean) and [bounds on exceptional visits](../Flows/Billiards3D/Visits/VisitUpperSection.lean) control the counts on the collision section.

The [rectangle theorem](../Flows/Billiards3D/Rectangles/SmallResult.lean) gives all eight conditions on a single positive rectangle. Its construction allows an arbitrary prescribed minimum number of collisions before a return.

[Invariant flow volume](../Flows/Billiards3D/Flow/FlowVolume.lean) and [aligned past flights](../Flows/Billiards3D/Towers/JoinOrigins.lean) provide the volume and integral estimates for billiards.

[Billiard towers](../Flows/Billiards3D/Towers/YoungTower.lean) have exponential tails and project to normalized Liouville measure. The construction uses the qualitative mixing theorem above.

[Theorem C](../Flows/Main.lean) applies the [conditional billiard mixing estimate](../Flows/Billiards3D/Mixing/ContactTower.lean) to obtain exponential decay for normalized Liouville measure with independently chosen Hölder exponents. The constants are uniform over observables and nonnegative times.

For [one unstable plaque](../Flows/Billiards3D/Mixing/SinglePlaque.lean) the estimate is uniform over the past and applies at every nonnegative time. It uses the [short-flight layer estimate](../Flows/Billiards3D/Mixing/LayerTest.lean) near collisions.

[Theorem D](../Flows/Main.lean) applies the [conditional estimate for single wave fronts](../Flows/Billiards3D/Rotation/SingleFront.lean). The estimate holds separately on every ready initial front and every heir, with a factor of one plus the weighted boundary length. The constants are uniform for a fixed front class and curvature variation bound. [Summation over families](../Flows/Billiards3D/Fronts/FrontFamily.lean) uses the weighted boundary bound.
