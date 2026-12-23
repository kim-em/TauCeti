/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Prod
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K`-theory of mapping cones

For a $`\star`-homomorphism $`\varphi` from $`A` to $`B` (non-unital, $`\mathbb{C}`-linear) of
C⋆-algebras, the mapping cone $`C_\varphi` = {name}`TauCeti.CStarMappingCone` $`\varphi` sits in the
extension $`0 \to SB \to C_\varphi \to A \to 0`. This file records the $`K`-theoretic consequences
of the homotopy theory of mapping cones:

* homotopic maps have isomorphic mapping-cone $`K`-groups: a homotopy $`\Phi` from $`\varphi_0` to
  $`\varphi_1` induces $`K_0(C_{\varphi_0}) \simeq_{+} K_0(C_{\varphi_1})` and
  $`K_1(C_{\varphi_0}) \simeq_{*} K_1(C_{\varphi_1})` through the homotopy equivalence
  {name}`TauCeti.CStarMappingCone.homotopyEquiv` Φ (as
  {name}`TauCeti.StarHomotopyEquiv.unitizationKZeroEquiv` of
  {name (full := TauCeti.CStarMappingCone.homotopyEquiv)}`homotopyEquiv` Φ and
  {name}`TauCeti.StarHomotopyEquiv.unitizationKOneEquiv` of
  {name (full := TauCeti.CStarMappingCone.homotopyEquiv)}`homotopyEquiv` Φ);
* the mapping cone of the identity is contractible, so $`K_0(C_{\mathrm{id}}) = 0` and
  $`K_1(C_{\mathrm{id}}) = 0`;
* the mapping cone of the zero map splits, $`K_0(C_0) \simeq_{+} K_0(A) \times K_0(SB)` and
  $`K_1(C_0) \simeq_{*} K_1(A) \times K_1(SB)`, and hence the same holds for every $`\varphi`
  homotopic to zero;
* the composite $`SB \to C_\varphi \to A` of the extension maps induces zero on $`K`-theory.

These are first $`K`-theoretic properties of the cone and mapping-cone exact sequences.

## Main declarations

* {forward}`TauCeti.CStarMappingCone.nonempty_unitizationKZeroEquiv_of_homotopic`,
  {forward (full := TauCeti.CStarMappingCone.nonempty_unitizationKOneEquiv_of_homotopic)}`nonempty_unitizationKOneEquiv_of_homotopic`:
  homotopic maps have isomorphic mapping-cone $`K_0`- and $`K_1`-groups.
* {forward}`TauCeti.CStarMappingCone.subsingleton_unitizationKZero_id`,
  {forward (full := TauCeti.CStarMappingCone.subsingleton_unitizationKOne_id)}`subsingleton_unitizationKOne_id`:
  $`K_0(C_{\mathrm{id}}) = 0` and $`K_1(C_{\mathrm{id}}) = 0`.
* {forward}`TauCeti.CStarMappingCone.zeroUnitizationKZeroEquiv`,
  {forward (full := TauCeti.CStarMappingCone.zeroUnitizationKOneEquiv)}`zeroUnitizationKOneEquiv`:
  $`K_i(C_0) \cong K_i(A) \times K_i(SB)`.
* {forward}`TauCeti.CStarMappingCone.nonempty_unitizationKZeroEquiv_prod_of_homotopic_zero`,
  {forward (full := TauCeti.CStarMappingCone.nonempty_unitizationKOneEquiv_prod_of_homotopic_zero)}`nonempty_unitizationKOneEquiv_prod_of_homotopic_zero`:
  for $`\varphi` homotopic to zero there exist isomorphisms
  $`K_i(C_\varphi) \cong K_i(A) \times K_i(SB)`.
* {forward}`TauCeti.CStarMappingCone.unitizationKZero_map_fstHom_comp_map_inr`,
  {forward (full := TauCeti.CStarMappingCone.unitizationKOne_map_fstHom_comp_map_inr)}`unitizationKOne_map_fstHom_comp_map_inr`,
  {forward (full := TauCeti.CStarMappingCone.unitizationKZero_map_fstHom_map_inr)}`unitizationKZero_map_fstHom_map_inr`,
  {forward (full := TauCeti.CStarMappingCone.unitizationKOne_map_fstHom_map_inr)}`unitizationKOne_map_fstHom_map_inr`:
  $`SB \to C_\varphi \to A` induces zero.

## References

* Bruce Blackadar, _K-Theory for Operator Algebras_, Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarMappingCone

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

section Homotopy

variable {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- Homotopic maps have isomorphic mapping-cone $`K_0`-groups. -/
theorem nonempty_unitizationKZeroEquiv_of_homotopic (h : φ₀.Homotopic φ₁) :
    Nonempty (UnitizationKZero ℂ (CStarMappingCone φ₀) ≃+
      UnitizationKZero ℂ (CStarMappingCone φ₁)) :=
  h.nonempty_starHomotopyEquiv_cStarMappingCone.map StarHomotopyEquiv.unitizationKZeroEquiv

/-- Homotopic maps have isomorphic mapping-cone $`K_1`-groups. -/
theorem nonempty_unitizationKOneEquiv_of_homotopic (h : φ₀.Homotopic φ₁) :
    Nonempty (UnitizationKOne ℂ (CStarMappingCone φ₀) ≃*
      UnitizationKOne ℂ (CStarMappingCone φ₁)) :=
  h.nonempty_starHomotopyEquiv_cStarMappingCone.map StarHomotopyEquiv.unitizationKOneEquiv

end Homotopy

section Identity

variable (A)

/-- *$`K_0` of the mapping cone of the identity vanishes*, since $`C_{\mathrm{id}}` ≅
{lean}`CStarCone A` is contractible. -/
instance subsingleton_unitizationKZero_id :
    Subsingleton (UnitizationKZero ℂ (CStarMappingCone (.id ℂ A))) :=
  (isContractibleCStarAlgebra_id A).subsingleton_unitizationKZero

/-- *$`K_1` of the mapping cone of the identity vanishes*, since $`C_{\mathrm{id}}` ≅
{lean}`CStarCone A` is contractible. -/
instance subsingleton_unitizationKOne_id :
    Subsingleton (UnitizationKOne ℂ (CStarMappingCone (.id ℂ A))) :=
  (isContractibleCStarAlgebra_id A).subsingleton_unitizationKOne

end Identity

section Zero

variable (A B)

/-- *$`K_0` of the mapping cone of the zero map*: $`K_0(C_0) \simeq_{+} K_0(A) \times K_0(SB)`,
through the splitting $`C_0 \simeq_{\star\mathrm{a}} A \times SB`. -/
def zeroUnitizationKZeroEquiv :
    UnitizationKZero ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ≃+
      UnitizationKZero ℂ A × UnitizationKZero ℂ (CStarSuspension B) :=
  (zeroEquivProd A B).toStarHomotopyEquiv.unitizationKZeroEquiv.trans
    UnitizationKZero.prodFstSndEquiv

@[simp]
theorem zeroUnitizationKZeroEquiv_apply
    (x : UnitizationKZero ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :
    zeroUnitizationKZeroEquiv A B x =
      UnitizationKZero.prodFstSndEquiv
        (UnitizationKZero.map (zeroEquivProd A B).toNonUnitalStarAlgHom x) := by
  simp [zeroUnitizationKZeroEquiv]

/-- *$`K_1` of the mapping cone of the zero map*: $`K_1(C_0) \simeq_{*} K_1(A) \times K_1(SB)`,
through the splitting $`C_0 \simeq_{\star\mathrm{a}} A \times SB`. -/
def zeroUnitizationKOneEquiv :
    UnitizationKOne ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ≃*
      UnitizationKOne ℂ A × UnitizationKOne ℂ (CStarSuspension B) :=
  (zeroEquivProd A B).toStarHomotopyEquiv.unitizationKOneEquiv.trans UnitizationKOne.prodEquiv

@[simp]
theorem zeroUnitizationKOneEquiv_apply
    (x : UnitizationKOne ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :
    zeroUnitizationKOneEquiv A B x =
      UnitizationKOne.prodEquiv
        (UnitizationKOne.map (zeroEquivProd A B).toNonUnitalStarAlgHom x) := by
  simp [zeroUnitizationKOneEquiv]

variable {A B}

/-- If {lean}`φ` is homotopic to zero, then $`K_0(C_\varphi) \cong K_0(A) \times K_0(SB)`. -/
theorem nonempty_unitizationKZeroEquiv_prod_of_homotopic_zero {φ : A →⋆ₙₐ[ℂ] B}
    (h : φ.Homotopic 0) :
    Nonempty (UnitizationKZero ℂ (CStarMappingCone φ) ≃+
      UnitizationKZero ℂ A × UnitizationKZero ℂ (CStarSuspension B)) :=
  (nonempty_unitizationKZeroEquiv_of_homotopic h).map
    fun e ↦ e.trans (zeroUnitizationKZeroEquiv A B)

/-- If {lean}`φ` is homotopic to zero, then $`K_1(C_\varphi) \cong K_1(A) \times K_1(SB)`. -/
theorem nonempty_unitizationKOneEquiv_prod_of_homotopic_zero {φ : A →⋆ₙₐ[ℂ] B}
    (h : φ.Homotopic 0) :
    Nonempty (UnitizationKOne ℂ (CStarMappingCone φ) ≃*
      UnitizationKOne ℂ A × UnitizationKOne ℂ (CStarSuspension B)) :=
  (nonempty_unitizationKOneEquiv_of_homotopic h).map
    fun e ↦ e.trans (zeroUnitizationKOneEquiv A B)

end Zero

section Extension

variable (φ : A →⋆ₙₐ[ℂ] B)

/-- The composite $`SB \to C_\varphi \to A` of the maps of the mapping-cone extension induces zero
on $`K_0`. -/
@[simp]
theorem unitizationKZero_map_fstHom_comp_map_inr :
    (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).comp
        (UnitizationKZero.map (inr φ)) = 0 := by
  rw [← UnitizationKZero.map_comp, fstHom_comp_inr, UnitizationKZero.map_zero]

/-- The composite $`SB \to C_\varphi \to A` of the maps of the mapping-cone extension sends every
class in $`K_0(SB)` to zero. -/
@[simp]
theorem unitizationKZero_map_fstHom_map_inr (x : UnitizationKZero ℂ (CStarSuspension B)) :
    UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)
        (UnitizationKZero.map (inr φ) x) = 0 :=
  DFunLike.congr_fun (unitizationKZero_map_fstHom_comp_map_inr φ) x

/-- The composite $`SB \to C_\varphi \to A` of the maps of the mapping-cone extension induces the
trivial map on $`K_1`. -/
@[simp]
theorem unitizationKOne_map_fstHom_comp_map_inr :
    (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).comp
        (UnitizationKOne.map (inr φ)) = 1 := by
  rw [← UnitizationKOne.map_comp, fstHom_comp_inr, UnitizationKOne.map_zero_eq_one]

/-- The composite $`SB \to C_\varphi \to A` of the maps of the mapping-cone extension sends every
class in $`K_1(SB)` to the identity. -/
@[simp]
theorem unitizationKOne_map_fstHom_map_inr (x : UnitizationKOne ℂ (CStarSuspension B)) :
    UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)
        (UnitizationKOne.map (inr φ) x) = 1 :=
  DFunLike.congr_fun (unitizationKOne_map_fstHom_comp_map_inr φ) x

end Extension

end CStarMappingCone

end TauCeti
