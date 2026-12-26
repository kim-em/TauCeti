/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Graded.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The λ-ring structure on the completion of the symmetric functions

Let $`A` be a commutative ring with a pre-λ structure $`\Lambda`. The pre-λ structure
{name}`TauCeti.PreLambdaStructure.symmetricFunction` of $`\Lambda` on the ring $`\Lambda_A` of
symmetric functions over $`A` extends to its completion $`\hat{\Lambda}_A`, the formal sums
$`g = \Sigma_n g_n` of symmetric functions $`g_n` of degree $`n`. The reason is that the
λ-operations of $`\Lambda_A` are local in the degree
({name}`TauCeti.PreLambdaStructure.isDegreeLocal_symmetricFunction`): the component of degree $`d`
of $`\lambda^k(f)` only depends on the components of $`f` of degree at most $`d`.

So the component of degree $`d` of $`\lambda^k(g)`, for $`g` in $`\hat{\Lambda}_A`, is the component
of degree $`d` of $`\lambda^k(g_0 + \cdots + g_d)` in $`\Lambda_A`. This is the construction
{name}`TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion` for the grading of $`\Lambda_A` by
degree, which applies to every graded ring whose λ-operations are local in the degree. It is the
unique pre-λ structure on $`\hat{\Lambda}_A` for which the inclusion of $`\Lambda_A` is a morphism
({name}`TauCeti.PreLambdaStructure.IsDegreeLocal.toGradedCompletionHom`) and in which the component
of degree $`d` of $`\lambda^k(g)` only depends on the components of $`g` of degree at most $`d`
({name}`TauCeti.PreLambdaStructure.IsDegreeLocal.eq_gradedCompletion`). It is special exactly when
$`\Lambda` is.

With this structure, the plethysm $`f[g]`
({name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic")}`TauCeti.SymmetricFunction.plethysm`)
is defined for every symmetric function $`f` over $`A` and every $`g` in $`\hat{\Lambda}_A`.

## Main definitions

* {name}`TauCeti.PreLambdaStructure.completedSymmetricFunction` of $`\Lambda`: the pre-λ
  structure on $`\hat{\Lambda}_A`.

## Main results

* {forward}`TauCeti.PreLambdaStructure.isSpecial_completedSymmetricFunction_iff`: the structure on
  $`\hat{\Lambda}_A` is special exactly when $`\Lambda` is.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, Chapter I, Section 2, for the
  completion of the ring of symmetric functions.
* S. Garoufalidis and E. Getzler, *Graph complexes and the symplectic character of the Torelli
  group*, Appendix A.3, for the completion of the ring of symmetric functions as a λ-ring.
* This instance of the construction was first formalized, over $`\mathbb{Z}`, in
  [Tau Ceti PR #59279](https://github.com/TauCetiProject/TauCeti/pull/59279).
-/

public noncomputable section

namespace TauCeti

namespace PreLambdaStructure

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)

/-- *The pre-λ structure on the completion of the symmetric functions* over a pre-λ ring {lean}`A`:
the component of degree $`d` of $`\lambda^k(g)` is that of $`\lambda^k(g_0 + \cdots + g_d)`, for the
pre-λ structure {lean}`TauCeti.PreLambdaStructure.symmetricFunction Λ` on $`\Lambda_A`. -/
abbrev completedSymmetricFunction : PreLambdaStructure (CompletedSymmetricFunction A) :=
  (isDegreeLocal_symmetricFunction Λ).gradedCompletion

/-- *The pre-λ structure on the completion of the symmetric functions is special* exactly when
the structure on the coefficients {lean}`A` is. -/
theorem isSpecial_completedSymmetricFunction_iff :
    (completedSymmetricFunction Λ).IsSpecial ↔ Λ.IsSpecial :=
  (isDegreeLocal_symmetricFunction Λ).isSpecial_gradedCompletion_iff.trans
    isSpecial_symmetricFunction_iff

end PreLambdaStructure

end TauCeti
