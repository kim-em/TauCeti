/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
public import TauCeti.RingTheory.Grassmannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed conditions on the Grassmannian

Let $`M` be a module over a commutative ring $`R`, and $`N` a point of the Grassmannian functor
$`A \mapsto G(k, A \otimes_{R} M; A)`, or more generally any $`A`-submodule of $`A \otimes_{R} M`.
Many conditions on the base change of $`N` along an $`R`-algebra map $`A \to B` have the form: a
$`B`-linear map $`\Phi` out of $`B \otimes_{R} M` vanishes on the base change of $`N`. When, on the
image of $`A \otimes_{R} M`, the map $`\Phi` is the base change of an $`A`-linear map $`\Psi` to a
projective $`A`-module, such a condition holds exactly when $`A \to B` kills the content
({name}`Submodule.minorsIdeal` with index $`1`) of $`\Psi(N)`, so it is a closed condition. This
follows from {name}`IsBaseChange.minorsIdeal_one_le_ker_iff`.

## Main results

* {forward}`Module.Grassmannian.ker_baseChangeMkQ_le_ker_iff_minorsIdeal_le`: a linear condition on
  the base change of a point of the Grassmannian, which is the base change of a condition on the
  point, is cut out by a content ideal.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {A B : Type w} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] {M : Type v} [AddCommGroup M] [Module R M] [Algebra A B] [IsScalarTower R A B]

/-- *Closed conditions on the base change of a submodule.* Let $`N \le A \otimes_{R} M` and let
{lean}`Φ` be a {lean}`B`-linear map out of $`B \otimes_{R} M` which, on the image of
$`A \otimes_{R} M`, is the base change $`g \circ \Psi` of an {lean}`A`-linear map {lean}`Ψ` to a
projective module {lean}`X`. Then {lean}`Φ` vanishes on the kernel of {lean}`baseChangeMkQ B N`, the
base change of {lean}`N` to {lean}`B`, exactly when $`A \to B` kills the content of $`\Psi(N)`. -/
theorem ker_baseChangeMkQ_le_ker_iff_minorsIdeal_le (N : Submodule A (A ⊗[R] M))
    {X Y : Type*} [AddCommGroup X] [Module A X] [Module.Projective A X] [AddCommGroup Y]
    [Module B Y] [Module A Y] [IsScalarTower A B Y] (Φ : B ⊗[R] M →ₗ[B] Y)
    (Ψ : A ⊗[R] M →ₗ[A] X) {g : X →ₗ[A] Y} (hg : IsBaseChange B g)
    (hΦ : ∀ x, Φ ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x) = g (Ψ x)) :
    LinearMap.ker (baseChangeMkQ B N) ≤ LinearMap.ker Φ ↔
      (N.map Ψ).minorsIdeal 1 ≤ RingHom.ker (algebraMap A B) := by
  simp [ker_baseChangeMkQ_le_ker_iff, hΦ, hg.minorsIdeal_one_le_ker_iff]

end Module.Grassmannian
