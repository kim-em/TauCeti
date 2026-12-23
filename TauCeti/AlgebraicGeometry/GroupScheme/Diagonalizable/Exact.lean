/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Finiteness
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Exact
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of diagonalizable group schemes over a base

The diagonalizable group scheme $`D_S(M)` of {name}`TauCeti.GroupScheme.diagonalizable` is a
contravariant exact functor of the finitely generated abelian group $`M`, over every base scheme
$`S`:

* for an additive group homomorphism $`\varphi` from $`N` to $`M`, if injective,
  $`D(\varphi) : D_S(M) \longrightarrow D_S(N)` is flat and surjective, that is, faithfully flat;
* for $`N \to M \to P \to 0` exact, $`D(\psi) : D_S(P) \longrightarrow D_S(M)` is the kernel of
  $`D(\varphi)` in the category of group schemes over $`S`; in particular the kernel of
  $`D(\varphi)` is $`D_S(M / \operatorname{range}(\varphi))`, embedded by the quotient map.

So a short exact sequence $`0 \to L \to M \to P \to 0` gives a kernel $`D(P) \longrightarrow D(M)`
of the faithfully flat $`D(M) \longrightarrow D(L)`. For the multiplication by $`n \ne 0` on
$`\mathbb{Z}`, this says that $`t \mapsto t^n` is a faithfully flat endomorphism of
$`\mathbb{G}_m = D_S(\mathbb{Z})` with kernel $`D_S(\mathbb{Z}/n)`, whether or not $`n` is
invertible on $`S`. The kernel statement needs no injectivity: for $`\varphi : \mathbb{Z} \to 0`,
$`D(\varphi)` is the unit section $`S \longrightarrow \mathbb{G}_m`, with kernel $`D_S(0)`, and it
is not flat in general.

Over $`\operatorname{Spec} \mathbb{Z}` these are
{name}`TauCeti.DiagonalizableGroup.flat_groupSchemeMap_of_injective`,
{name}`TauCeti.DiagonalizableGroup.surjective_groupSchemeMap_of_injective` and
{name}`TauCeti.DiagonalizableGroup.isPullback_groupSchemeMap_of_exact`; base change along
$`S \longrightarrow \operatorname{Spec} \mathbb{Z}` preserves flat and surjective morphisms and
finite limits.

## Main declarations

* {forward}`TauCeti.GroupScheme.flat_diagonalizableMap` and
  {forward}`TauCeti.GroupScheme.surjective_diagonalizableMap`: $`D(\varphi)` is faithfully flat for
  $`\varphi` injective.
* {forward}`TauCeti.GroupScheme.diagonalizableMap_comp_diagonalizableMap_eq_zero`:
  $`D(\psi) \gg D(\varphi)` is trivial when $`\psi \circ \varphi = 0`.
* {forward}`TauCeti.GroupScheme.isKernelDiagonalizableMapOfExact`: $`D(\psi)` is a kernel of
  $`D(\varphi)` for $`N \to M \to P \to 0` exact.
* {forward}`TauCeti.GroupScheme.isKernelDiagonalizableMap`:
  $`D_S(M / \operatorname{range}(\varphi)) \longrightarrow D_S(M)` is a kernel of $`D(\varphi)`.

## References

* M. Demazure, A. Grothendieck et al., _Schémas en groupes_ (SGA 3), Exp. VIII, 3.1 and 3.2 a).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) {M N P : Type u} [AddCommGroup M] [AddGroup.FG M]
  [AddCommGroup N] [AddGroup.FG N] [AddCommGroup P] [AddGroup.FG P]

/-- For {lean}`φ : N →+ M` injective, $`D(\varphi) : D_S(M) \longrightarrow D_S(N)` is flat. -/
theorem flat_diagonalizableMap {φ : N →+ M} (hφ : Function.Injective φ) :
    Flat (diagonalizableMap S φ).hom.hom.left := by
  rw [diagonalizableMap_def, Functor.mapGrp_map_hom_hom]
  exact MorphismProperty.overPullbackMap _ _
    (DiagonalizableGroup.flat_groupSchemeMap_of_injective _ _ hφ)

/-- For {lean}`φ : N →+ M` injective, $`D(\varphi) : D_S(M) \longrightarrow D_S(N)` is surjective.
-/
theorem surjective_diagonalizableMap {φ : N →+ M} (hφ : Function.Injective φ) :
    Surjective (diagonalizableMap S φ).hom.hom.left := by
  rw [diagonalizableMap_def, Functor.mapGrp_map_hom_hom]
  exact MorphismProperty.overPullbackMap _ _
    (DiagonalizableGroup.surjective_groupSchemeMap_of_injective _ _ hφ)

/-- For $`N \to M \to P \to 0` exact, the square formed by
$`D(\psi) : D_S(P) \longrightarrow D_S(M)`, $`D(\varphi)` and the unit section of $`D_S(N)` is a
pullback: it is the base change of the square over $`\operatorname{Spec} \mathbb{Z}`, whose corner
is the base change of the trivial group, a zero object. -/
private theorem isPullback_diagonalizableMap_of_exact {φ : N →+ M} {ψ : M →+ P}
    (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    IsPullback (diagonalizableMap S ψ)
      (0 : diagonalizable S P ⟶ (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
        (Grp.trivial _))
      (diagonalizableMap S φ)
      (0 : (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj (Grp.trivial _) ⟶
        diagonalizable S N) := by
  have hsq := (DiagonalizableGroup.isPullback_groupSchemeMap_of_exact (ULift.{u} ℤ)
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative φ))
    (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative ψ)) hψ
    (by rw [FGCommGrpCat.hom_hom_ofHom, FGCommGrpCat.hom_hom_ofHom,
      MonoidHom.coe_toMultiplicative_range, MonoidHom.coe_toMultiplicative_ker,
      AddMonoidHom.exact_iff.1 h])).map (Over.pullback (specULiftZIsTerminal.from S)).mapGrp
  rw [Functor.map_zero, Functor.map_zero] at hsq
  rwa [diagonalizableMap_def, diagonalizableMap_def]

/-- If $`\psi \circ \varphi = 0`, then $`D(\psi) \gg D(\varphi) : D_S(P) \longrightarrow D_S(N)` is
the trivial homomorphism. -/
theorem diagonalizableMap_comp_diagonalizableMap_eq_zero {φ : N →+ M} {ψ : M →+ P}
    (h : ψ.comp φ = 0) : diagonalizableMap S ψ ≫ diagonalizableMap S φ = 0 := by
  -- `ψ` factors through the quotient `M ⧸ φ.range`, whose `D` is the kernel of `D(φ)`.
  have hle : φ.range ≤ ψ.ker := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  rw [← QuotientAddGroup.lift_comp_mk' φ.range ψ hle, diagonalizableMap_comp, Category.assoc,
    (isPullback_diagonalizableMap_of_exact S (QuotientAddGroup.mk'_surjective φ.range)
      (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range))).w,
    zero_comp, comp_zero]

/-- For $`N \to M \to P \to 0` exact, $`D(\psi) : D_S(P) \longrightarrow D_S(M)` is a kernel of
$`D(\varphi) : D_S(M) \longrightarrow D_S(N)` in the category of group schemes over {lean}`S`. -/
noncomputable def isKernelDiagonalizableMapOfExact {φ : N →+ M} {ψ : M →+ P}
    (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    IsLimit (KernelFork.ofι (diagonalizableMap S ψ)
      (diagonalizableMap_comp_diagonalizableMap_eq_zero S h.addMonoidHom_comp_eq_zero)) :=
  (isPullback_diagonalizableMap_of_exact S hψ h).isLimitKernelForkOfIsZero
    (Functor.map_isZero _ (Grp.isZero_trivial _))

/-- The kernel of $`D(\varphi) : D_S(M) \longrightarrow D_S(N)` is
$`D_S(M / \operatorname{range}(\varphi))`, embedded by the homomorphism induced by the quotient map
{lean}`M → M ⧸ φ.range`. -/
noncomputable def isKernelDiagonalizableMap (φ : N →+ M) :
    IsLimit (KernelFork.ofι (diagonalizableMap S (QuotientAddGroup.mk' φ.range))
      (diagonalizableMap_comp_diagonalizableMap_eq_zero S
        (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range)).addMonoidHom_comp_eq_zero)) :=
  isKernelDiagonalizableMapOfExact S (QuotientAddGroup.mk'_surjective φ.range)
    (AddMonoidHom.exact_iff.2 (QuotientAddGroup.ker_mk' φ.range))

end TauCeti.GroupScheme
