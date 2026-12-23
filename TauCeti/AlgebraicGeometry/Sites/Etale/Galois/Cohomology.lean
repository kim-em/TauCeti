/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the étale cohomology of a scalar extension

Let $`X` be a scheme over a commutative ring $`R`, $`\Omega` an $`R`-algebra and
$`X_{\Omega} = X \times_{\operatorname{Spec} R} \operatorname{Spec} \Omega` the scalar extension
({name}`TauCeti.genericFiber` applied to R and Ω), with projection
$`pr : X_{\Omega} \longrightarrow X`. An $`R`-algebra automorphism $`\sigma` of $`\Omega` gives the
automorphism $`\sigma_X = id_X \times \operatorname{Spec} \sigma` of $`X_{\Omega}` over $`X`
({name}`TauCeti.genericFiberAut`), and hence, for an abelian sheaf $`F` on the small étale site of
$`X`, the automorphism $`\rho(\sigma) := (\sigma_X)^\natural` of $`H^n(X_{\Omega}, pr^{-1} F)`: pull
back along $`\sigma_X`, then identify $`\sigma_X^{-1} pr^{-1} F` with $`pr^{-1} F`
({name}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction`).

Both $`\sigma \mapsto \sigma_X` and $`a \mapsto a^\natural` reverse composition,
$`(\sigma\tau)_X = \tau_X \circ \sigma_X` and $`(a \circ b)^\natural = b^\natural \circ a^\natural`,
so $`\rho(\sigma\tau) = \rho(\sigma) \rho(\tau)`: $`\rho` is a left action of
$`\operatorname{Aut}_R(\Omega)` on $`H^n(X_{\Omega}, pr^{-1} F)` by additive automorphisms, natural
in $`F` and compatible with the connecting homomorphisms of short exact sequences of sheaves on
$`X`.

For a field $`k` and $`\Omega = k^{sep}` = {name}`SeparableClosure` $`k`, composing with restriction
from the absolute Galois group $`G_k` = {name}`Field.absoluteGaloisGroup` $`k` gives the Galois
action of $`G_k` on the étale cohomology $`H^n(X_{k^{sep}}, pr^{-1} F)` of the base change of a
$`k`-scheme to $`k^{sep}`. For $`\Omega` = {name}`AlgebraicClosure` $`k` the group
$`\operatorname{Aut}_k(\Omega)` is $`G_k` itself, and the same construction acts on the étale
cohomology of the base change of $`X` to an algebraic closure of $`k`.

## Main declarations

* {forward}`TauCeti.smallEtaleGaloisAction` applied to R, Ω, toBase, F and n: the left action the
  monoid homomorphism from $`\operatorname{Aut}_R(\Omega)` to {name}`AddMonoid.End` of
  $`H^n(X_{\Omega}, pr^{-1} F)`, $`\sigma \mapsto (\sigma_X)^\natural`.
* {forward}`TauCeti.smallEtaleGaloisAction_naturality`, {forward}`TauCeti.smallEtaleGaloisAction_δ`:
  naturality in the coefficient sheaf and compatibility with connecting homomorphisms.
* {forward}`TauCeti.smallEtaleAbsoluteGaloisAction` applied to k, toBase, F and n: the action of
  {name}`Field.absoluteGaloisGroup` k on $`H^n(X_{k^{sep}}, pr^{-1} F)`
  through restriction to $`k^{sep}`.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
* J. S. Milne, _Lectures on Étale Cohomology_, Theorem 14.9 and Remark 14.10.
* The Stacks Project, Tag 03QW.
-/

public section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry

namespace TauCeti

noncomputable section

section General

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- *The Galois action on the étale cohomology of a scalar extension.* For a scheme {lean}`X` over
{lean}`R`, an {lean}`R`-algebra {lean}`Ω` and an abelian sheaf {lean}`F` on the small étale site of
{lean}`X`, the left action of the {lean}`R`-algebra automorphisms of {lean}`Ω` on
$`H^n(X_{\Omega}, pr^{-1} F)`, where $`pr : X_{\Omega} \longrightarrow X` is the projection of the
scalar extension: $`\sigma` acts by $`(\sigma_X)^\natural`, the pullback along
$`\sigma_X = id_X \times \operatorname{Spec} \sigma` followed by the identification
$`\sigma_X^{-1} pr^{-1} F \cong pr^{-1} F`. It is a homomorphism,
$`\rho(\sigma\tau) = \rho(\sigma) \rho(\tau)`, because $`\sigma \mapsto \sigma_X` and
$`a \mapsto a^\natural` both reverse composition. -/
def smallEtaleGaloisAction (n : ℕ) :
    (Ω ≃ₐ[R] Ω) →* AddMonoid.End
      (Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :=
  ((genericFiberι R Ω toBase).smallEtaleCoverActionHom F n).comp (genericFiberAut R Ω toBase)

/-- {lean}`σ` acts by the cover action $`(\sigma_X)^\natural` of $`\sigma_X` =
{lean}`genericFiberMap R (σ : Ω →ₐ[R] Ω) toBase`. -/
lemma smallEtaleGaloisAction_apply {n : ℕ} (σ : Ω ≃ₐ[R] Ω)
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase F n σ x =
      (genericFiberι R Ω toBase).smallEtaleCoverAction (genericFiberMap R (σ : Ω →ₐ[R] Ω) toBase)
        (genericFiberMap_genericFiberι R _ toBase) F n x := by
  simp [smallEtaleGaloisAction]

/-- The Galois action is natural in the coefficient sheaf on {lean}`X`. -/
theorem smallEtaleGaloisAction_naturality (σ : Ω ≃ₐ[R] Ω)
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleGaloisAction R Ω toBase F₂ n σ
        (Sheaf.H.map (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).map f)
          n x) =
      Sheaf.H.map (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).map f) n
        (smallEtaleGaloisAction R Ω toBase F₁ n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_naturality _ _ _ f x

/-- The Galois action commutes with the connecting homomorphisms of a short exact sequence of
abelian sheaves on {lean}`X`, pulled back to $`X_{\Omega}`. -/
theorem smallEtaleGaloisAction_δ (σ : Ω ≃ₐ[R] Ω)
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj S.X₃)
      n₀) :
    smallEtaleGaloisAction R Ω toBase S.X₁ n₁ σ
        (Sheaf.H.δ (hS.map_of_exact ((genericFiberι R Ω toBase).smallEtalePullback
          AddCommGrpCat.{u})) n₀ n₁ h x) =
      Sheaf.H.δ (hS.map_of_exact ((genericFiberι R Ω toBase).smallEtalePullback
          AddCommGrpCat.{u})) n₀ n₁ h (smallEtaleGaloisAction R Ω toBase S.X₃ n₀ σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_δ _ _ _ hS n₀ n₁ h x

end General

section AbsoluteGaloisGroup

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- *The Galois action on the étale cohomology of $`X_{k^{sep}}`.* For a scheme {lean}`X` over a
field {lean}`k` and an abelian sheaf {lean}`F` on the small étale site of {lean}`X`, the left action
of the absolute Galois group $`G_k` = {name}`Field.absoluteGaloisGroup` $`k` on
$`H^n(X_{k^{sep}}, pr^{-1} F)`, where
$`X_{k^{sep}} = X \times_{\operatorname{Spec} k} \operatorname{Spec} k^{sep}` for the separable
closure $`k^{sep}` = {lean}`SeparableClosure k`: $`\sigma` acts through its restriction
$`\sigma|_{k^{sep}}` by $`\rho(\sigma) = (\sigma|_{k^{sep}})_X^\natural`. -/
def smallEtaleAbsoluteGaloisAction (n : ℕ) :
    Field.absoluteGaloisGroup k →* AddMonoid.End
      (Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        AddCommGrpCat.{u}).obj F) n) :=
  (smallEtaleGaloisAction k (SeparableClosure k) toBase F n).comp
    (absoluteGaloisGroupRestrictEquiv k).toMonoidHom

/-- $`\sigma \in G_k` acts on $`H^n(X_{k^{sep}}, pr^{-1} F)` as its restriction to $`k^{sep}` does.
-/
lemma smallEtaleAbsoluteGaloisAction_apply {n : ℕ} (σ : Field.absoluteGaloisGroup k)
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAbsoluteGaloisAction k toBase F n σ x =
      smallEtaleGaloisAction k (SeparableClosure k) toBase F n
        (absoluteGaloisGroupRestrictEquiv k σ) x :=
  (rfl)

end AbsoluteGaloisGroup

end

end TauCeti
