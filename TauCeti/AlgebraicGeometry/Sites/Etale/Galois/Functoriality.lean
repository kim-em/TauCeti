/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Cohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the Galois action on the étale cohomology of a scalar extension

Let $`X` be a scheme over a commutative ring $`R` and $`\Omega` an $`R`-algebra. The $`R`-algebra
automorphisms of $`\Omega` act on $`H^n(X_{\Omega}, pr^{-1} F)` by
$`\rho(\sigma) = (\sigma_X)^\natural` ({name}`TauCeti.smallEtaleGaloisAction`). This file proves
that the maps on cohomology induced by the natural morphisms between scalar extensions are
equivariant. Each is the map of covers $`h^\sharp` of
{name}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap` for a morphism $`h` of scalar extensions
with $`h \circ \sigma'_{X'} = \sigma_X \circ h`, so each follows from the intertwining theorem
{name}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap`.

* *Pullback along a morphism over $`R`.* For $`f : X' \longrightarrow X` over $`R`, the pullback
  along $`f_{\Omega} = f \times id : X'_{\Omega} \longrightarrow X_{\Omega}` from
  $`H^n(X_{\Omega}, pr^{-1} F)` to $`H^n(X'_{\Omega}, pr'^{-1} f^{-1} F)` commutes with
  $`\rho(\sigma)`.
* *Change of the algebra $`\Omega`.* For an $`R`-algebra map $`\varphi : \Omega \to \Omega'` and
  automorphisms $`\sigma` of $`\Omega` and $`\sigma'` of $`\Omega'` with
  $`\sigma' \circ \varphi = \varphi \circ \sigma`, the pullback along
  $`X_{\Omega'} \longrightarrow X_{\Omega}` intertwines $`\rho(\sigma)` with $`\rho(\sigma')`. For
  an isomorphism $`\tau : \Omega \cong \Omega'` this is the change of separable closure: the
  pullback intertwines $`\rho(\sigma)` with $`\rho(\tau \sigma \tau^{-1})`. For a field $`k` and the
  inclusion $`k^{sep} \subseteq k^{alg}` it says that the pullback
  $`H^n(X_{k^{sep}}, pr^{-1} F) \to H^n(X_{k^{alg}}, pr^{-1} F)` is equivariant for the absolute
  Galois group $`G_k`.
* *Change of the base ring.* For an $`R`-algebra $`R'`, an $`R'`-algebra $`\Omega'` over $`R` and an
  $`R`-algebra map $`\varphi : \Omega \to \Omega'`, the pullback along
  $`(X_{R'})_{\Omega'} \cong X_{\Omega'} \longrightarrow X_{\Omega}` intertwines $`\rho(\sigma)` on
  the cohomology of $`X_{\Omega}` with $`\rho(\sigma')` on that of $`(X_{R'})_{\Omega'}`, for an
  $`R'`-algebra automorphism $`\sigma'` of $`\Omega'` and an $`R`-algebra automorphism $`\sigma` of
  $`\Omega` with $`\sigma' \circ \varphi = \varphi \circ \sigma`. For a field extension
  $`k \subseteq k'` and compatible separable closures this is the equivariance of
  $`H^n(X_{k^{sep}}, pr^{-1} F) \to H^n((X_{k'})_{k'^{sep}}, pr^{-1} F)` along restriction
  $`G_{k'} \to G_k`.

## Main results

* {forward}`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom`: pullback along
  a morphism of schemes over $`R` is equivariant.
* {forward}`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap`: pullback along the
  comparison map of an $`R`-algebra map $`\Omega \to \Omega'` intertwines compatible automorphisms.
* {forward}`TauCeti.smallEtaleGaloisAction_autCongr_smallEtaleCoverMap_genericFiberMap`: the change
  of $`\Omega` along an isomorphism $`\tau` intertwines $`\rho(\sigma)` with
  $`\rho(\tau \sigma \tau^{-1})`.
* {forward}`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_separableClosure_val`: the pullback
  from the cohomology of $`X_{k^{sep}}` to that of $`X_{k^{alg}}` is $`G_k`-equivariant.
* {forward}`TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberTowerIso`: pullback along
  a change of the base ring intertwines compatible automorphisms.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
* J. S. Milne, _Lectures on Étale Cohomology_, Theorem 14.9 and Remark 14.10.
-/

public section

universe w u

open CategoryTheory AlgebraicGeometry

namespace TauCeti

noncomputable section

section OfHom

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X X' : Scheme.{u}} {toBase : X ⟶ Spec (.of R)} {toBase' : X' ⟶ Spec (.of R)}
  (f : X' ⟶ X) (hf : f ≫ toBase = toBase')
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω toBase').left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- *Pullback along a morphism over {lean}`R` is Galois-equivariant.* For a morphism
$`f : X' \longrightarrow X` of schemes over {lean}`R` and an {lean}`R`-algebra automorphism
{lean}`σ` of {lean}`Ω`, the pullback , an additive homomorphism from $`H^n(X_{\Omega}, pr^{-1} F)`
to $`H^n(X'_{\Omega}, pr'^{-1} f^{-1} F)`, along the scalar extension $`f_{\Omega} = f \times id`
commutes with the Galois actions $`\rho(\sigma)` on both sides. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMapOfHom (σ : Ω ≃ₐ[R] Ω)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω toBase' ((f.smallEtalePullback AddCommGrpCat.{u}).obj F) n σ
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω toBase') f
          (genericFiberMapOfHom R Ω f hf) (genericFiberMapOfHom_genericFiberι R Ω f hf) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  exact Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _
    (genericFiberMap_genericFiberMapOfHom R Ω f hf (σ : Ω →ₐ[R] Ω)) F x

end OfHom

section ChangeOfAlgebra

variable (R : Type u) {Ω Ω' : Type u} [CommRing R] [CommRing Ω] [CommRing Ω'] [Algebra R Ω]
  [Algebra R Ω'] (φ : Ω →ₐ[R] Ω')
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω' toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- *Change of the algebra intertwines compatible automorphisms.* For an {lean}`R`-algebra map
$`\varphi : \Omega \to \Omega'` and {lean}`R`-algebra automorphisms {lean}`σ` of {lean}`Ω` and
{lean}`σ'` of {lean}`Ω'` with $`\sigma' \circ \varphi = \varphi \circ \sigma`, the pullback , an
additive homomorphism from $`H^n(X_{\Omega}, pr^{-1} F)` to
$`H^n(X_{\Omega'}, pr'^{-1} (\mathbb{1}_X)^{-1} F)`, along the comparison map
$`X_{\Omega'} \longrightarrow X_{\Omega}` of {lean}`φ` intertwines $`\rho(\sigma)` with
$`\rho(\sigma')`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R] Ω') (hσ : (σ' : Ω' →ₐ[R] Ω').comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R φ toBase) (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R φ toBase) (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _ ?_ F x
  rw [← genericFiberMap_comp, ← genericFiberMap_comp, hσ]

/-- *Change of the algebra along an isomorphism.* For an {lean}`R`-algebra isomorphism
$`\tau : \Omega \simeq \Omega'`, the pullback , an additive homomorphism from
$`H^n(X_{\Omega}, pr^{-1} F)` to $`H^n(X_{\Omega'}, pr'^{-1} (\mathbb{1}_X)^{-1} F)`, along the
comparison map of {lean}`τ` intertwines $`\rho(\sigma)` with $`\rho(\tau \sigma \tau^{-1})`. For two
separable closures of a field this compares their Galois actions. -/
theorem smallEtaleGaloisAction_autCongr_smallEtaleCoverMap_genericFiberMap (τ : Ω ≃ₐ[R] Ω')
    (σ : Ω ≃ₐ[R] Ω) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n (AlgEquiv.autCongr τ σ)
        ((genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase) (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap (genericFiberι R Ω' toBase) (𝟙 X)
          (genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase) (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) :=
  smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap R (τ : Ω →ₐ[R] Ω') toBase σ _
    (AlgHom.ext fun y ↦ by simp [AlgEquiv.autCongr_apply]) F x

end ChangeOfAlgebra

section AlgebraicClosure

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w}
  (Sheaf ((genericFiber k (AlgebraicClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- *The comparison of $`X_{k^{sep}}` with $`X_{k^{alg}}` is Galois-equivariant.* For a scheme
{lean}`X` over a field {lean}`k`, the pullback , an additive homomorphism from
$`H^n(X_{k^{sep}}, pr^{-1} F)` to $`H^n(X_{k^{alg}}, pr'^{-1} (\mathbb{1}_X)^{-1} F)`, along the
projection $`X_{k^{alg}} \longrightarrow X_{k^{sep}}` induced by the inclusion
$`k^{sep} \subseteq k^{alg}` intertwines the action of $`\sigma \in G_k` on $`X_{k^{sep}}` through
its restriction to $`k^{sep}` with its action on $`X_{k^{alg}}`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_separableClosure_val
    (σ : Field.absoluteGaloisGroup k) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction k (AlgebraicClosure k) toBase
        (((𝟙 X : X ⟶ X).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (AlgebraicClosure k) toBase) (𝟙 X)
          (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase) (by simp) F n
          x) =
      (genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (AlgebraicClosure k) toBase) (𝟙 X)
          (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase) (by simp) F n
        (smallEtaleAbsoluteGaloisAction k toBase F n σ x) := by
  rw [smallEtaleAbsoluteGaloisAction_apply]
  exact smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberMap k
    (separableClosure k (AlgebraicClosure k)).val toBase (absoluteGaloisGroupRestrictEquiv k σ) σ
    (AlgHom.ext fun y ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply k σ y).symm) F x

end AlgebraicClosure

section Tower

variable (R R' : Type u) {Ω Ω' : Type u} [CommRing R] [CommRing R'] [CommRing Ω] [CommRing Ω']
  [Algebra R R'] [Algebra R Ω] [Algebra R' Ω'] [Algebra R Ω'] [IsScalarTower R R' Ω']
  (φ : Ω →ₐ[R] Ω')
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R' Ω' (genericFiber R R' toBase).hom).left.smallEtaleTopology)
    AddCommGrpCat.{u})]

/-- *Change of the base ring intertwines compatible automorphisms.* For an {lean}`R`-algebra
{lean}`R'`, an {lean}`R'`-algebra {lean}`Ω'` over {lean}`R`, an {lean}`R`-algebra map
$`\varphi : \Omega \to \Omega'`, an {lean}`R`-algebra automorphism {lean}`σ` of {lean}`Ω` and an
{lean}`R'`-algebra automorphism {lean}`σ'` of {lean}`Ω'` with
$`\sigma' \circ \varphi = \varphi \circ \sigma`, the pullback , an additive homomorphism from
$`H^n(X_{\Omega}, pr^{-1} F)` to $`H^n((X_{R'})_{\Omega'}, pr'^{-1} pr_{R'}^{-1} F)`, along
$`(X_{R'})_{\Omega'} \cong X_{\Omega'} \longrightarrow X_{\Omega}` intertwines $`\rho(\sigma)` on
$`X_{\Omega}` with $`\rho(\sigma')` on the scheme $`X_{R'}` over {lean}`R'`. For a field extension
$`k \subseteq k'` and an embedding $`\varphi : k^{sep} \to k'^{sep}` over $`k`, it applies to every
$`\sigma' \in \operatorname{Aut}_{k'}(k'^{sep})` and its restriction {lean}`σ` along {lean}`φ`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMap_genericFiberTowerIso (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R'] Ω') (hσ : ((σ' : Ω' →ₐ[R'] Ω').restrictScalars R).comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R' Ω' (genericFiber R R' toBase).hom
        (((genericFiberι R R' toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMap
          (genericFiberι R' Ω' (genericFiber R R' toBase).hom) (genericFiberι R R' toBase)
          ((genericFiberTowerIso R R' Ω' toBase).hom ≫ genericFiberMap R φ toBase)
          (by simp) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMap
          (genericFiberι R' Ω' (genericFiber R R' toBase).hom) (genericFiberι R R' toBase)
          ((genericFiberTowerIso R R' Ω' toBase).hom ≫ genericFiberMap R φ toBase)
          (by simp) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMap _ _ _ _ _ _ _ _ _ ?_ F x
  rw [genericFiberMap_genericFiberTowerIso_hom_assoc, ← genericFiberMap_comp, hσ,
    genericFiberMap_comp, Category.assoc]

end Tower

end

end TauCeti
