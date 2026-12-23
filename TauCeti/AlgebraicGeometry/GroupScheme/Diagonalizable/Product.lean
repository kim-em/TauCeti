/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of diagonalizable group schemes over a base

For finitely generated abelian groups $`M` and $`N` and a scheme $`S`, the diagonalizable group
$`D_S(M \times N)` is the product $`D_S(M) \times_S D_S(N)` of group schemes over $`S`, the
projections being the homomorphisms $`D(\mathrm{inl}) : D_S(M \times N) \longrightarrow D_S(M)` and
$`D(\mathrm{inr}) : D_S(M \times N) \longrightarrow D_S(N)` induced by the two inclusions. For
instance $`D_S(\mathbb{Z} \times \mathbb{Z}/n) \cong \mathbb{G}_{m,S} \times_S \mu_{n,S}` and
$`D_S(\mathbb{Z}^2) \cong \mathbb{G}_{m,S}^2`.

Over $`\operatorname{Spec} \mathbb{Z}` this is
{name}`TauCeti.DiagonalizableGroup.isIso_lift_groupSchemeMap`, the identification
$`\mathbb{Z}[M \times N] \cong \mathbb{Z}[M] \otimes \mathbb{Z}[N]` of group algebras. Base change
along $`S \longrightarrow \operatorname{Spec} \mathbb{Z}` is a right adjoint, so it preserves
products of group schemes, and the statement over $`S` follows.

## Main declarations

* {forward}`TauCeti.GroupScheme.diagonalizableProdIso`: the isomorphism
  $`D_S(M \times N) \cong D_S(M) \otimes D_S(N)`, whose components are $`D(\mathrm{inl})` and
  $`D(\mathrm{inr})`
  ({forward (full := TauCeti.GroupScheme.diagonalizableProdIso_hom_fst)}`diagonalizableProdIso_hom_fst`,
  {forward (full := TauCeti.GroupScheme.diagonalizableProdIso_hom_snd)}`diagonalizableProdIso_hom_snd`).

## References

* M. Demazure, A. Grothendieck et al., _Schémas en groupes_ (SGA 3), Exp. VIII, §1: the
  diagonalizable groups $`D_S(M)`.
-/

public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (M N : Type u) [AddCommGroup M] [AddGroup.FG M] [AddCommGroup N]
  [AddGroup.FG N]

/-- The homomorphism $`D_S(M \times N) \longrightarrow D_S(M) \times D_S(N)` with components
$`D(\mathrm{inl})` and $`D(\mathrm{inr})` is an isomorphism. -/
instance isIso_lift_diagonalizableMap_inl_inr :
    IsIso (lift (diagonalizableMap S (AddMonoidHom.inl M N))
      (diagonalizableMap S (AddMonoidHom.inr M N))) := by
  -- Over `Spec ℤ`, `(m, n) ↦ (m, 0) + (0, n)` is the identity of `M × N`.
  have hbij : Function.Bijective ((AddMonoidHom.toMultiplicative (AddMonoidHom.inl M N)).coprod
      (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M N))) := by
    convert (MulEquiv.prodMultiplicative M N).symm.bijective using 1
    ext ⟨a, b⟩ <;> simp [MonoidHom.coprod_apply, MulEquiv.prodMultiplicative]
  have := DiagonalizableGroup.isIso_lift_groupSchemeMap (ULift.{u} ℤ)
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M N)))
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M N))) hbij
  -- Base change is monoidal, so it carries the product over `Spec ℤ` to the product over `S`.
  have h := Functor.Monoidal.lift_μ (Over.pullback (specULiftZIsTerminal.from S)).mapGrp
    (DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ)
      (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M N))))
    (DiagonalizableGroup.groupSchemeMap (ULift.{u} ℤ)
      (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M N))))
  rw [← diagonalizableMap_def, ← diagonalizableMap_def] at h
  have : IsIso (lift (diagonalizableMap S (AddMonoidHom.inl M N))
      (diagonalizableMap S (AddMonoidHom.inr M N)) ≫ Functor.LaxMonoidal.μ _ _ _) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Functor.LaxMonoidal.μ _ _ _)

/-- *$`D_S(M \times N)` is the product of $`D_S(M)` and $`D_S(N)`*: the isomorphism
$`D_S(M \times N) \cong D_S(M) \times_S D_S(N)` whose components are the homomorphisms
$`D(\mathrm{inl})` and $`D(\mathrm{inr})` induced by the two inclusions {lean}`M →+ M × N` and
{lean}`N →+ M × N`. -/
noncomputable def diagonalizableProdIso :
    diagonalizable S (M × N) ≅ diagonalizable S M ⊗ diagonalizable S N :=
  asIso (lift (diagonalizableMap S (AddMonoidHom.inl M N))
    (diagonalizableMap S (AddMonoidHom.inr M N)))

/-- The first component of {name}`diagonalizableProdIso` is
$`D(\mathrm{inl}) : D_S(M \times N) \longrightarrow D_S(M)`. -/
@[reassoc (attr := simp)]
theorem diagonalizableProdIso_hom_fst :
    (diagonalizableProdIso S M N).hom ≫ fst _ _ = diagonalizableMap S (AddMonoidHom.inl M N) :=
  lift_fst _ _

/-- The second component of {name}`diagonalizableProdIso` is
$`D(\mathrm{inr}) : D_S(M \times N) \longrightarrow D_S(N)`. -/
@[reassoc (attr := simp)]
theorem diagonalizableProdIso_hom_snd :
    (diagonalizableProdIso S M N).hom ≫ snd _ _ = diagonalizableMap S (AddMonoidHom.inr M N) :=
  lift_snd _ _

/-- The inverse of {name}`diagonalizableProdIso` followed by $`D(\mathrm{inl})` is the first
projection. -/
@[reassoc (attr := simp)]
theorem diagonalizableProdIso_inv_diagonalizableMap_inl :
    (diagonalizableProdIso S M N).inv ≫ diagonalizableMap S (AddMonoidHom.inl M N) = fst _ _ := by
  rw [Iso.inv_comp_eq, diagonalizableProdIso_hom_fst]

/-- The inverse of {name}`diagonalizableProdIso` followed by $`D(\mathrm{inr})` is the second
projection. -/
@[reassoc (attr := simp)]
theorem diagonalizableProdIso_inv_diagonalizableMap_inr :
    (diagonalizableProdIso S M N).inv ≫ diagonalizableMap S (AddMonoidHom.inr M N) = snd _ _ := by
  rw [Iso.inv_comp_eq, diagonalizableProdIso_hom_snd]

end TauCeti.GroupScheme
