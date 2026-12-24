/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal spaces of embeddings cut out by equations

Let $`f : M \to N` be a smooth embedding into a manifold modelled on a finite-dimensional space
$`F`, and let $`g : N \to V` be a map to a normed space which is constant on the image of $`f` near
$`x`, has $`f(x)` as a regular point (surjective differential), and such that the dimensions add up:
$`\dim E + \dim V = \dim F`, where $`E` is the model of $`M`. This is the situation of a submanifold
cut out by $`\dim V` independent equations. Then the tangent sequence

$`0 \to T_x M \to T_{f x} N \to V \to 0`,

formed by the differentials of $`f` and of $`g`, is exact. Its injectivity on the left is the
immersion property of $`f`; exactness in the middle
({forward}`TauCeti.SmoothEmbedding.tangentRange_eq_ker_mfderiv`,
{forward}`TauCeti.SmoothEmbedding.exact_mfderiv_mfderiv`) is the tangent space of a regular level,
{name}`TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`. Consequently the differential of $`g`
induces an isomorphism from the intrinsic normal space of $`f` at $`x` onto $`V`
({forward}`TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel`), sending the normal class of an ambient
tangent vector $`v` to $`\operatorname{dg}(v)`. This is the normed-space case of a more general
fact: whenever the tangent range of $`f` is the kernel of the onto differential of a map $`\pi` into
a manifold, $`d\pi` induces an isomorphism from the normal space onto the tangent space of the
target ({forward}`TauCeti.SmoothEmbedding.normalSpaceEquivOfSurjective`).

The constancy hypothesis only asks that $`g \circ f` be locally constant; $`f` need not be the
inclusion of a whole level set of $`g`. The surjectivity and dimension hypotheses are what force the
image of $`df` to fill the kernel of $`dg`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.38, for the tangent space of a regular level set.
-/

public section

open Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)

section Surjective

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {J' : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {π : N → P}

/-- *The normal space of an embedding whose tangent space is the kernel of a submersion.* If the
tangent range of {lean}`f` at {lean}`x` is the kernel of the differential of a map {lean}`π` at
{lean}`f x`, and this differential is onto, then it descends to a linear equivalence from the normal
space of {lean}`f` at {lean}`x` onto the tangent space of the target of {lean}`π` at {lean}`π (f x)`
({forward}`TauCeti.SmoothEmbedding.normalSpaceEquivOfSurjective_normalClass`). This applies to a
fibre of {lean}`π` through a regular point. -/
noncomputable def normalSpaceEquivOfSurjective (hsurj : IsRegularPoint J J' π (f x))
    (htan : f.isImmersion.tangentRange x hn = (mfderiv J J' π (f x)).ker) :
    f.isImmersion.NormalSpace x hn ≃ₗ[𝕜] TangentSpace J' (π (f x)) :=
  (Submodule.quotEquivOfEq _ _ htan).trans
    ((mfderiv J J' π (f x)).toLinearMap.quotKerEquivOfSurjective (isRegularPoint_iff.1 hsurj))

/-- The normal-space equivalence induced by {lean}`π` sends the normal class of an ambient tangent
vector {lean}`v` to the differential of {lean}`π` applied to {lean}`v`. -/
@[simp]
theorem normalSpaceEquivOfSurjective_normalClass (hsurj : IsRegularPoint J J' π (f x))
    (htan : f.isImmersion.tangentRange x hn = (mfderiv J J' π (f x)).ker)
        (v : TangentSpace J (f x)) :
    f.normalSpaceEquivOfSurjective x hn hsurj htan (f.isImmersion.normalClass x hn v) =
      mfderiv J J' π (f x) v := by
  rw [Manifold.IsImmersion.normalClass_def]
  -- `quotEquivOfEq` fixes classes, so this is the first isomorphism theorem on the class of `v`.
  exact (mfderiv J J' π (f x)).toLinearMap.quotKerEquivOfSurjective_apply_mk
    (isRegularPoint_iff.1 hsurj) v

end Surjective

variable [FiniteDimensional 𝕜 F] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {g : N → V} {c : V}
  (hgf : ∀ᶠ y in 𝓝 x, g (f y) = c) (hsurj : IsRegularPoint J 𝓘(𝕜, V) g (f x))
  (hdim : Module.finrank 𝕜 E + Module.finrank 𝕜 V = Module.finrank 𝕜 F)
include hn hgf hsurj hdim

/-- *The tangent space of an embedding cut out by equations is the kernel of their differential.* If
{lean}`g` is constant on the image of the embedding {lean}`f` near {lean}`x`, has surjective
differential at {lean}`f x`, and the dimension of the source of {lean}`f` plus that of the target of
{lean}`g` is the ambient dimension, then the tangent range of {lean}`f` at {lean}`x` is the kernel
of the differential of {lean}`g`. -/
theorem tangentRange_eq_ker_mfderiv :
    f.isImmersion.tangentRange x hn = (mfderiv J 𝓘(𝕜, V) g (f x)).ker :=
  hsurj.range_mfderiv_eq_ker_mfderiv hgf (f.isImmersion.mfderiv_injective hn x) hdim

/-- *The tangent sequence of an embedding cut out by equations is exact in the middle.* Under the
hypotheses of {name}`TauCeti.SmoothEmbedding.tangentRange_eq_ker_mfderiv`, the differentials
$`T_x M \to T_{f x} N \to V` of {lean}`f` and of {lean}`g` form an exact sequence. -/
theorem exact_mfderiv_mfderiv :
    Function.Exact (mfderiv I J f x) (mfderiv J 𝓘(𝕜, V) g (f x)) :=
  LinearMap.exact_iff.2 (f.tangentRange_eq_ker_mfderiv x hn hgf hsurj hdim).symm

variable [CompleteSpace 𝕜]

/-- *The normal space of an embedding cut out by equations.* Under the hypotheses of
{name}`TauCeti.SmoothEmbedding.tangentRange_eq_ker_mfderiv`, the differential of {lean}`g` at
{lean}`f x` induces a continuous linear equivalence from the normal space of {lean}`f` at {lean}`x`
onto {lean}`V` ({forward}`TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel_normalClass`). -/
noncomputable def normalSpaceEquivOfLevel : f.isImmersion.NormalSpace x hn ≃L[𝕜] V :=
  (f.normalSpaceEquivOfSurjective x hn hsurj
    (f.tangentRange_eq_ker_mfderiv x hn hgf hsurj hdim)).toContinuousLinearEquiv

/-- The normal-space equivalence induced by {lean}`g` sends the normal class of an ambient tangent
vector {lean}`v` to the differential of {lean}`g` applied to {lean}`v`. -/
@[simp]
theorem normalSpaceEquivOfLevel_normalClass (v : TangentSpace J (f x)) :
    f.normalSpaceEquivOfLevel x hn hgf hsurj hdim (f.isImmersion.normalClass x hn v) =
      mfderiv J 𝓘(𝕜, V) g (f x) v := by
  rw [normalSpaceEquivOfLevel]
  exact (congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
    (f.normalSpaceEquivOfSurjective x hn hsurj _)) _).trans
    (f.normalSpaceEquivOfSurjective_normalClass x hn hsurj _ v)

end TauCeti.SmoothEmbedding
