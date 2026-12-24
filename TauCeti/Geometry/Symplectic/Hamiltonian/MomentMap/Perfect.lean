/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Morse.Bott.Inequalities
public import TauCeti.Geometry.Manifold.Morse.Connected
public import TauCeti.Geometry.Manifold.Morse.FundamentalGroup
public import TauCeti.Geometry.Manifold.Morse.Perfect
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Isolated
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.MorseBott
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.MorseBottNormal
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import scripts.DocRoles

set_option doc.verso true

/-!
# Perfect moment map components

Let a compact Lie group $`G` act smoothly by symplectomorphisms on a compact manifold $`M` with a
nondegenerate two-form $`\sigma` and moment map $`\mu`. At every critical point, the component
$`\mu^{\xi} = \langle\mu, \xi\rangle` has even Morse index and even coindex
({name}`TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex`). So whenever $`\mu^{\xi}` is a
Morse function, the lacunary principle applies to it
({name}`TauCeti.IsMorse.isPerfectMorse_of_even`), and neither $`\mu^{\xi}` nor $`-\mu^{\xi}` has a
critical point of index one:

* $`\mu^{\xi}` is a perfect Morse function for every division ring of coefficients $`k`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isPerfectMorse`);
* if $`M` is connected, $`\mu^{\xi}` has a single local minimum, which is its global minimum, and a
  single local maximum, which is its global maximum, since a Morse function without critical points
  of index one has at most one local minimum
  ({name}`TauCeti.IsMorse.subsingleton_setOf_isLocalMin_of_manifoldMorseIndex_ne_one`): see
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.subsingleton_setOf_isLocalMin`,
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_isLocalMin` and their counterparts for
  maxima.

When the closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group, the
critical points of $`\mu^{\xi}` are the fixed points of $`G`. If moreover every fixed point is
isolated, it has no nonzero tangent vector fixed by $`G`
({name}`TauCeti.eq_zero_of_forall_mfderiv_smul_eq_of_compactSpace`), so $`\mu^{\xi}` is a Morse
function ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMorse_of_eq_top`), and the Betti number
$`b_j(M; k)` is the number of fixed points at which $`\mu^{\xi}` has index $`j`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_ncard`). There are finitely many fixed
points ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_fixedPoints_of_eq_top`), so finitely many
of each index
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_fixedPoints_manifoldMorseIndex_eq`).

For a torus, that is a compact connected abelian Lie group, such $`\xi` exist, and the Betti numbers
of $`M` are those of a space with only even cells, one for each fixed point:

* the fixed points are finite in number
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_fixedPoints`);
* the odd Betti numbers vanish
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_zero_of_odd`);
* the sum of the Betti numbers is the number of fixed points
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.sum_bettiNumber_eq_ncard_fixedPoints`);
* if $`M` is connected, it is simply connected
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.simplyConnectedSpace`), as there are no critical
  points of index one.

These conclusions use the isolation of the fixed points: a trivial action on a symplectic surface of
positive genus has one fixed component and nonzero first Betti number. The homology here is singular
homology with coefficients in a division ring. Since every index of a Morse $`\mu^{\xi}` is even,
the integral homology of $`M` is also free and vanishes in odd degrees, by the general results
{name (scope := "TauCeti.Geometry.Manifold.Morse.IntegralHomology")}`TauCeti.IsMorse.free_singularHomology_int`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.IntegralHomology")}`TauCeti.IsMorse.isZero_singularHomology_int_of_odd`
in {module -checked}`TauCeti.Geometry.Manifold.Morse.IntegralHomology`; no cell structure beyond
finiteness is needed.

Without isolated fixed points, $`\mu^{\xi}` is still a Morse–Bott function
({name}`TauCeti.SmoothTwoForm.IsMomentMap.isMorseBott`), and the indices of the pieces $`S(a)` of
every Morse–Bott family $`i a : S a \to M` of $`\mu^{\xi}` are even
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.even_index`), as are their coindices. Hence, on a
compact manifold modelled on a finite-dimensional space:

* the Euler characteristic of $`M` is the sum $`\chi(M) = \sum_a \chi(S(a))` of those of the
  critical submanifolds ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.eulerChar_eq_sum_eulerChar`);
  when the closure of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group, the critical set
  is the fixed-point set $`M^G`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints_of_eq_top`), so the
  $`S(a)` are the connected components of $`M^G`
  ({name}`TauCeti.IsMorseBottFamily.range_eq_connectedComponentIn`);
* the negative normal bundle of every nondegenerate critical submanifold of $`\mu^{\xi}` of constant
  index is oriented relative to a suitable smooth fibre metric
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_negativeNormalBundleOrientation`),
  and so is its positive normal bundle when $`-\mu^{\xi}` has constant index along it
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_positiveNormalBundleOrientation`);
  these orientations come from complex structures
  ({name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalComplexStructure`
  and
  {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.positiveNormalComplexStructure`),
  since an invariant compatible almost complex structure preserves the Hessian of $`\mu^{\xi}`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_of_invariant`);
* hence Bott's attachment across a critical level holds with coefficients in every commutative ring
  $`K`, for instance $`\mathbb{Z}`: if $`c` is the only critical value of $`\mu^{\xi}` in $`[a, b]`,
  $`a < c < b` and the band $`(\mu^{\xi})^{-1}[a, b]` is compact, then
  $`H_n(\{\mu^{\xi} \le b\}, \{\mu^{\xi} \le a\}; K)` is the direct sum of the groups
  $`H_{n - \lambda_j}(S(j); K)` over the pieces $`S(j)` on the level $`c` of index
  $`\lambda_j \le n`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_sublevelPair_iso_sigma`),
  with no orientability hypothesis on the critical submanifolds;
* consequently, if every piece has vanishing odd Betti numbers over a field $`K`, such as
  $`\mathbb{Q}` or $`\mathbb{F}_2`, then $`\mu^{\xi}` is perfect over $`K`:
  $`b_n(M; K) = \sum b_{n - \lambda_a}(S(a); K)` over the pieces of index $`\lambda_a \le n`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum`), and the odd Betti numbers of
  $`M` over $`K` vanish
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_zero_of_odd_of_isMorseBottFamily`).

The Euler characteristic identity is the corresponding result for Morse–Bott families with pieces of
even index ({name}`TauCeti.IsMorseBottFamily.eulerChar_eq_sum_eulerChar_of_even`), as the sign
$`(-1)^{\lambda_a}` of every piece is $`1`. The Betti number identities are the corresponding
results for Morse–Bott families with oriented negative normal bundles and pieces of even index
({name}`TauCeti.IsMorseBottFamily.bettiNumber_eq_sum_of_orientation_of_even` and its odd-degree
companion), which follow from the lacunary principle for the Morse–Bott inequalities with oriented
negative normal bundles: since every index is even, the counts
$`c_n = \sum b_{n - \lambda_a}(S(a); K)` vanish in odd degrees. The hypothesis on the pieces cannot
be dropped: a trivial action on a symplectic surface of positive genus has a single critical
submanifold, the whole surface, which has nonzero first Betti number.

Closedness of $`\sigma` and equivariance of $`\mu` are not used.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* F. C. Kirwan, _Cohomology of quotients in symplectic and algebraic geometry_, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
-/

public section

open Bundle Filter Manifold Module Set Topology
open scoped Manifold ContDiff

universe u

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (k : Type u) [DivisionRing k]

include h hσ hσG

/-! ### Morse components -/

/-- *Morse components of a moment map are perfect.* For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map {lean}`μ`, every component $`\mu^{\xi}`
which is a Morse function is perfect for every division ring of coefficients: its indices are even.
-/
theorem isPerfectMorse (hξ : IsMorse I' fun y ↦ μ y ξ) :
    IsPerfectMorse I' k fun y ↦ μ y ξ :=
  hξ.isPerfectMorse_of_even fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp

/-- At a critical point, neither a moment map component nor its negative has Morse index one. -/
private theorem manifoldMorseIndex_ne_one {f : M → ℝ}
    (hf : f = (fun y ↦ μ y ξ) ∨ f = -fun y ↦ μ y ξ) {p : M} (hp : p ∈ criticalPoints I' f) :
    manifoldMorseIndex I' f p ≠ 1 := fun h1 ↦ by
  rcases hf with rfl | rfl
  · exact Nat.not_even_one (h1 ▸ h.even_manifoldMorseIndex hσ hσG hp)
  · rw [criticalPoints_neg] at hp
    exact Nat.not_even_one (h1 ▸ h.even_manifoldMorseIndex_neg hσ hσG hp)

/-- *A Morse component has a single local minimum.* For a compact Lie group acting smoothly by
symplectomorphisms of a compact connected manifold, with moment map {lean}`μ`, a component
$`\mu^{\xi}` which is a Morse function has at most one local minimum. -/
theorem subsingleton_setOf_isLocalMin [ConnectedSpace M] (hξ : IsMorse I' fun y ↦ μ y ξ) :
    {p | IsLocalMin (fun y ↦ μ y ξ) p}.Subsingleton :=
  hξ.subsingleton_setOf_isLocalMin_of_manifoldMorseIndex_ne_one
    fun _ ↦ h.manifoldMorseIndex_ne_one hσ hσG (.inl rfl)

/-- *A local minimum of a Morse component is the global minimum.* For a compact Lie group acting
smoothly by symplectomorphisms of a compact connected manifold, with moment map {lean}`μ`, every
local minimum of a component $`\mu^{\xi}` which is a Morse function is a global minimum. -/
theorem isMinOn_of_isLocalMin [ConnectedSpace M] (hξ : IsMorse I' fun y ↦ μ y ξ) {p : M}
    (hp : IsLocalMin (fun y ↦ μ y ξ) p) : IsMinOn (fun y ↦ μ y ξ) univ p :=
  hξ.isMinOn_of_isLocalMin_of_manifoldMorseIndex_ne_one
    (fun _ ↦ h.manifoldMorseIndex_ne_one hσ hσG (.inl rfl)) hp

/-- *A Morse component has a single local maximum.* For a compact Lie group acting smoothly by
symplectomorphisms of a compact connected manifold, with moment map {lean}`μ`, a component
$`\mu^{\xi}` which is a Morse function has at most one local maximum. -/
theorem subsingleton_setOf_isLocalMax [ConnectedSpace M] (hξ : IsMorse I' fun y ↦ μ y ξ) :
    {p | IsLocalMax (fun y ↦ μ y ξ) p}.Subsingleton := fun _ hp _ hq ↦
  hξ.neg.subsingleton_setOf_isLocalMin_of_manifoldMorseIndex_ne_one
    (fun _ ↦ h.manifoldMorseIndex_ne_one hσ hσG (.inr rfl)) (IsLocalMax.neg hp)
    (IsLocalMax.neg hq)

/-- *A local maximum of a Morse component is the global maximum.* For a compact Lie group acting
smoothly by symplectomorphisms of a compact connected manifold, with moment map {lean}`μ`, every
local maximum of a component $`\mu^{\xi}` which is a Morse function is a global maximum. -/
theorem isMaxOn_of_isLocalMax [ConnectedSpace M] (hξ : IsMorse I' fun y ↦ μ y ξ) {p : M}
    (hp : IsLocalMax (fun y ↦ μ y ξ) p) : IsMaxOn (fun y ↦ μ y ξ) univ p := fun y _ ↦
  neg_le_neg_iff.1 (hξ.neg.isMinOn_of_isLocalMin_of_manifoldMorseIndex_ne_one
    (fun _ ↦ h.manifoldMorseIndex_ne_one hσ hσG (.inr rfl)) hp.neg (mem_univ y))

/-! ### Isolated fixed points -/

omit hσG in
/-- *Generic components are Morse when fixed points are isolated.* For a compact Lie group acting
smoothly on a compact manifold, with moment map {lean}`μ`, all of whose fixed points are isolated,
the component $`\mu^{\xi}` is a Morse function whenever the closure of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group. -/
theorem isMorse_of_eq_top (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    IsMorse I' fun y ↦ μ y ξ :=
  (h.isMorse_iff_of_eq_top hσ hξ).2 fun p hp _ hv ↦
    eq_zero_of_forall_mfderiv_smul_eq_of_compactSpace I hp (hiso p hp) hv

/-- *Betti numbers count fixed points.* For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map {lean}`μ`, all of whose fixed points are
isolated, and for {lean}`ξ` such that the closure of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the
whole group, the Betti number $`b_j(M; k)` is the number of fixed points at which $`\mu^{\xi}` has
Morse index {lean}`j`, for every division ring {lean}`k`. -/
theorem bettiNumber_eq_ncard (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (j : ℕ) :
    bettiNumber k M j =
      {p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = j}.ncard := by
  rw [(h.isPerfectMorse hσ hσG k (h.isMorse_of_eq_top hσ hξ hiso)).bettiNumber_eq_ncard j,
    h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]

omit hσG in
/-- *Isolated fixed points are finite in number.* If all fixed points are isolated and the closure
of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group, there are finitely many fixed
points: they are the critical points of the Morse function $`\mu^{\xi}` on a compact manifold. -/
theorem finite_fixedPoints_of_eq_top (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    (MulAction.fixedPoints G M).Finite := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso).finite_criticalPoints

omit hσG in
/-- *Finitely many fixed points of each index.* If all fixed points are isolated and the closure of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group, there are finitely many fixed points at
which $`\mu^{\xi}` has a given Morse index. -/
theorem finite_fixedPoints_manifoldMorseIndex_eq
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (d : ℕ) :
    Finite ↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = d} :=
  ((h.finite_fixedPoints_of_eq_top hσ hξ hiso).subset (sep_subset _ _)).to_subtype

section Torus

variable [IsMulCommutative G] [PreconnectedSpace G]

omit hσG in
/-- *Isolated fixed points of a torus action are finite in number.* For a torus acting smoothly
on a compact manifold with a moment map, if every fixed point is isolated, then there are finitely
many fixed points. -/
theorem finite_fixedPoints
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    (MulAction.fixedPoints G M).Finite := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact h.finite_fixedPoints_of_eq_top hσ hξ hiso

/-- *Odd Betti numbers vanish.* For a torus acting smoothly by symplectomorphisms of a compact
manifold, with a moment map and isolated fixed points, the odd Betti numbers of the manifold
vanish for every division ring of coefficients. -/
theorem bettiNumber_eq_zero_of_odd
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    {j : ℕ} (hj : Odd j) : bettiNumber k M j = 0 := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).bettiNumber_eq_zero_of_odd
    (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) hj

/-- *The total Betti number is the number of fixed points.* For a torus acting smoothly by
symplectomorphisms of a compact manifold, with a moment map and isolated fixed points, the sum of
the Betti numbers of the manifold, for every division ring of coefficients, is the number of fixed
points. -/
theorem sum_bettiNumber_eq_ncard_fixedPoints
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber k M j =
      (MulAction.fixedPoints G M).ncard := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  rw [(h.isPerfectMorse hσ hσG k (h.isMorse_of_eq_top hσ hξ hiso)).sum_bettiNumber_eq_ncard,
    h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]

/-- *Isolated fixed points force simple connectivity.* A compact connected manifold carrying a
smooth symplectic torus action with a moment map and isolated fixed points is simply
connected. -/
theorem simplyConnectedSpace [ConnectedSpace M]
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    SimplyConnectedSpace M := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  have hM := h.isMorse_of_eq_top hσ hξ hiso
  exact hM.simplyConnectedSpace_of_manifoldMorseIndex_ne_one hM.contMDiff.continuous.isProperMap
    (isCompact_range hM.contMDiff.continuous).bddBelow
    fun _ ↦ h.manifoldMorseIndex_ne_one hσ hσG (.inl rfl)

end Torus

end Morse

/-! ### Normal bundles of critical submanifolds -/

section NormalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)

include h hσ hσG

/-- *The negative normal bundles of moment map components are orientable.* For a compact Lie group
acting smoothly by symplectomorphisms of a σ-compact manifold, with moment map {lean}`μ`, let $`i`
be a nondegenerate critical submanifold of a component $`\mu^{\xi}`, of constant index {lean}`r`.
Then there is a smooth fibre metric $`g` on the normal bundle of $`i` relative to which the negative
normal bundle of $`i` is oriented. See also
{name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalComplexStructure`
for the complex structure of the negative normal bundle. -/
theorem exists_nonempty_negativeNormalBundleOrientation (hn : (∞ : ℕ∞ω) ≠ 0) {F₀ H₀ S₀ P₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
    {J₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace S₀] [ChartedSpace H₀ S₀]
    [IsManifold J₀ ∞ S₀] [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    {i₀ : SmoothEmbedding J₀ I' ∞ S₀ M} (hi₀ : i₀.IsNondegenerateCriticalSubmanifold fun y ↦ μ y ξ)
    (hdim : finrank ℝ P₀ = finrank ℝ E' - finrank ℝ F₀) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I' (fun y ↦ μ y ξ) (i₀ s) = r) :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.NegativeNormalBundleOrientation hn (h.contMDiff ξ) hdim g hr) := by
  -- An invariant compatible almost complex structure preserves the Hessian of `μ^ξ`, so the
  -- negative normal bundle is complex, and its complex orientation orients it.
  obtain ⟨K, hK, hKG⟩ := hσ.exists_compatible_mfderiv_smul_apply_of_compactSpace (IG := I) hσG
  exact hi₀.exists_nonempty_negativeNormalBundleOrientation hn (h.contMDiff ξ) hdim
    (fun s u v ↦ h.criticalHessian_apply_apply_eq_of_invariant hσ hK.invariant hKG
      (hi₀.mem_criticalPoints s) u v) hr

/-- *The positive normal bundles of momentum map components are orientable.* For a compact Lie group
acting smoothly by symplectomorphisms of a σ-compact manifold, with momentum map {lean}`μ`, let $`i`
be a nondegenerate critical submanifold of a component $`\mu^{\xi}`, along which $`-\mu^{\xi}` has
constant index {lean}`r'`. Then there is a smooth fibre metric $`g` on the normal bundle of $`i`
relative to which the positive normal bundle of $`i` is oriented. See also
{name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.positiveNormalComplexStructure`
for the complex structure of the positive normal bundle. -/
theorem exists_nonempty_positiveNormalBundleOrientation (hn : (∞ : ℕ∞ω) ≠ 0) {F₀ H₀ S₀ P₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
    {J₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace S₀] [ChartedSpace H₀ S₀]
    [IsManifold J₀ ∞ S₀] [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    {i₀ : SmoothEmbedding J₀ I' ∞ S₀ M} (hi₀ : i₀.IsNondegenerateCriticalSubmanifold fun y ↦ μ y ξ)
    (hdim : finrank ℝ P₀ = finrank ℝ E' - finrank ℝ F₀) {r' : ℕ}
    (hr' : ∀ s, manifoldMorseIndex I' (-fun y ↦ μ y ξ) (i₀ s) = r') :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.PositiveNormalBundleOrientation hn (h.contMDiff ξ) hdim g hr') := by
  -- An invariant compatible almost complex structure preserves the Hessian of `μ^ξ`, so the
  -- positive normal bundle is complex, and its complex orientation orients it.
  obtain ⟨K, hK, hKG⟩ := hσ.exists_compatible_mfderiv_smul_apply_of_compactSpace (IG := I) hσG
  exact hi₀.exists_nonempty_positiveNormalBundleOrientation hn (h.contMDiff ξ) hdim
    (fun s u v ↦ h.criticalHessian_apply_apply_eq_of_invariant hσ hK.invariant hKG
      (hi₀.mem_criticalPoints s) u v) hr'

end NormalBundle

/-! ### Morse–Bott components -/

section MorseBott

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  {ι : Type*} {F HF : ι → Type*} [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  [∀ a, TopologicalSpace (HF a)] {J : ∀ a, ModelWithCorners ℝ (F a) (HF a)} {S : ι → Type u}
  [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (HF a) (S a)]
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)

include h hσ hσG

section Index

variable [SigmaCompactSpace M] {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I' n (S a) M}

/-- *The pieces of a Morse–Bott family of a moment map component have even index.* For a compact
Lie group acting smoothly by symplectomorphisms of a σ-compact manifold, with moment map {lean}`μ`,
every piece of a Morse–Bott family of a component $`\mu^{\xi}` has even index. -/
theorem even_index (hi : IsMorseBottFamily i fun y ↦ μ y ξ) (a : ι) : Even (hi.index a) := by
  rw [hi.index_def]
  exact h.even_manifoldMorseIndex hσ hσG (hi.range_subset_criticalPoints a (mem_range_self _))

/-- *The pieces of a Morse–Bott family of a moment map component have even coindex.* For a compact
Lie group acting smoothly by symplectomorphisms of a σ-compact manifold, with moment map {lean}`μ`,
every piece of a Morse–Bott family of a component $`\mu^{\xi}` has even index for $`-\mu^{\xi}`. -/
theorem even_index_neg (hi : IsMorseBottFamily i fun y ↦ μ y ξ) (a : ι) :
    Even (hi.neg.index a) := by
  rw [hi.neg.index_def]
  exact h.even_manifoldMorseIndex_neg hσ hσG (hi.range_subset_criticalPoints a (mem_range_self _))

end Index

section Level

open AlgebraicTopology CategoryTheory Limits

variable [SecondCountableTopology M] [∀ a, FiniteDimensional ℝ (F a)] [∀ a, (J a).Boundaryless]
  [∀ a, IsManifold (J a) ∞ (S a)] {i : ∀ a, SmoothEmbedding (J a) I' ∞ (S a) M}
  (hi : IsMorseBottFamily i fun y ↦ μ y ξ)

include hi

/-- *The homology across a critical level of a moment map component.* For a compact Lie group acting
smoothly by symplectomorphisms of a Hausdorff second-countable manifold, with moment map {lean}`μ`,
let $`i j : S j \to M` be a Morse–Bott family of a component $`\mu^{\xi}`, the piece $`S(j)` having
index $`\lambda_j`. Let $`a < c < b` be such that the band $`(\mu^{\xi})^{-1}[a, b]` is compact and
{lean}`c` is its only critical value. Then for every commutative ring {lean}`K`, for instance
$`\mathbb{Z}`, $`H_n(\{\mu^{\xi} \le b\}, \{\mu^{\xi} \le a\}; K)` is isomorphic to
$`\coprod H_{n - \lambda_j}(S(j); K)`, the coproduct running over the pieces on the level
$`\mu^{\xi} = c` with $`\lambda_j \le n`, in every degree {lean}`n`.

No orientability hypothesis on the critical submanifolds is needed: the negative normal bundles are
complex for an invariant compatible almost complex structure, so they are oriented
({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_negativeNormalBundleOrientation`), and
their Thom classes exist over every commutative ring. -/
theorem nonempty_singularHomology_sublevelPair_iso_sigma (K : Type u) [CommRing K] {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact ((fun y ↦ μ y ξ) ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I' (fun y ↦ μ y ξ), μ x ξ ∈ Icc a b → μ x ξ = c) (n : ℕ) :
    haveI : Finite {j // (∀ s, μ (i j s) ξ = c) ∧ hi.index j ≤ n} :=
      hi.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ And.left
    Nonempty ((sublevelPair (fun y ↦ μ y ξ) (hac.trans hcb).le).singularHomology
        (ModuleCat.of K K) n ≅
      ∐ fun j : {j // (∀ s, μ (i j s) ξ = c) ∧ hi.index j ≤ n} ↦
        ((singularHomologyFunctor (ModuleCat.{u} K) (n - hi.index j)).obj (ModuleCat.of K K)).obj
          (TopCat.of (S j))) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I'
  have hr (j : ι) (s : S j) := hi.manifoldMorseIndex_eq_index (by simp) j s
  -- The negative normal bundles of the pieces are oriented, so no orientation is assumed.
  choose g o using fun j ↦ h.exists_nonempty_negativeNormalBundleOrientation hσ hσG (by simp)
    (hi.isNondegenerateCriticalSubmanifold j) finrank_euclideanSpace_fin (hr j)
  exact hi.nonempty_singularHomology_sublevelPair_iso_sigma_of_orientation (by simp)
    (fun _ ↦ finrank_euclideanSpace_fin) g hr (fun j ↦ (o j).some) K hac hcb hcompact hcrit n

end Level

variable [SecondCountableTopology M] [CompactSpace M] [Fintype ι] [∀ a, FiniteDimensional ℝ (F a)]
  [∀ a, (J a).Boundaryless] [∀ a, IsManifold (J a) ∞ (S a)]
  {i : ∀ a, SmoothEmbedding (J a) I' ∞ (S a) M} (hi : IsMorseBottFamily i fun y ↦ μ y ξ)

include hi

omit [SecondCountableTopology M] [∀ a, FiniteDimensional ℝ (F a)] in
/-- *The Euler characteristic of a Hamiltonian manifold is that of the critical set.* For a compact
Lie group acting smoothly by symplectomorphisms of a compact manifold, with moment map {lean}`μ`,
let $`i a : S a \to M` be a Morse–Bott family of a component $`\mu^{\xi}`. Then
$`\chi(M) = \sum_a \chi(S(a))`.
-/
theorem eulerChar_eq_sum_eulerChar [FiniteCWType M] [∀ a, FiniteCWType (S a)] :
    eulerChar M = ∑ a, eulerChar (S a) :=
  hi.eulerChar_eq_sum_eulerChar_of_even (h.even_index hσ hσG hi)

/-- *Moment map components are perfect over evenly graded critical submanifolds.* For a compact Lie
group acting smoothly by symplectomorphisms of a compact manifold, with moment map {lean}`μ`, let
$`i a : S a \to M` be a Morse–Bott family of a component $`\mu^{\xi}`, the piece $`S(a)` having
index $`\lambda_a`, and let {lean}`K` be any field, such as $`\mathbb{Q}`. If the odd Betti numbers
of every piece over {lean}`K` vanish, then $`b_n(M; K) = \sum b_{n - \lambda_a}(S(a); K)`, the sum
running over the pieces of index at most {lean}`n`. -/
theorem bettiNumber_eq_sum (K : Type u) [Field K]
    (hodd : ∀ a j, Odd j → bettiNumber K (S a) j = 0) (n : ℕ) :
    bettiNumber K M n = ∑ a with hi.index a ≤ n, bettiNumber K (S a) (n - hi.index a) := by
  have hr (a : ι) (s : S a) := hi.manifoldMorseIndex_eq_index (by simp) a s
  -- The negative normal bundles of the pieces are oriented, so no hypothesis on the characteristic
  -- of `K` or on the topology of the pieces is needed.
  choose g o using fun a ↦ h.exists_nonempty_negativeNormalBundleOrientation hσ hσG (by simp)
    (hi.isNondegenerateCriticalSubmanifold a) finrank_euclideanSpace_fin (hr a)
  exact hi.bettiNumber_eq_sum_of_orientation_of_even (by simp) K
    (fun _ ↦ finrank_euclideanSpace_fin) g hr (fun a ↦ (o a).some) (h.even_index hσ hσG hi) hodd n

omit [Fintype ι] in
/-- *Odd Betti numbers vanish over evenly graded critical submanifolds.* For a compact Lie group
acting smoothly by symplectomorphisms of a compact manifold, with moment map {lean}`μ`, let
$`i a : S a \to M` be a Morse–Bott family of a component $`\mu^{\xi}` and {lean}`K` any field. If
the odd Betti numbers of every piece over {lean}`K` vanish, so do those of {lean}`M`. -/
theorem bettiNumber_eq_zero_of_odd_of_isMorseBottFamily (K : Type u) [Field K]
    (hodd : ∀ a j, Odd j → bettiNumber K (S a) j = 0) {n : ℕ} (hn : Odd n) :
    bettiNumber K M n = 0 := by
  have hr (a : ι) (s : S a) := hi.manifoldMorseIndex_eq_index (by simp) a s
  choose g o using fun a ↦ h.exists_nonempty_negativeNormalBundleOrientation hσ hσG (by simp)
    (hi.isNondegenerateCriticalSubmanifold a) finrank_euclideanSpace_fin (hr a)
  exact hi.bettiNumber_eq_zero_of_odd_of_orientation_of_even (by simp) K
    (fun _ ↦ finrank_euclideanSpace_fin) g hr (fun a ↦ (o a).some) (h.even_index hσ hσG hi) hodd
    hn

end MorseBott

end TauCeti.SmoothTwoForm.IsMomentMap
