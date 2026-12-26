/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BlockSucc
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Rationality
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiating a rational representation restricted along the block inclusion

Restricting a rational representation $`\rho` of $`\operatorname{GL} (n + 1) \mathbb{C}` along the
block inclusion
{name}`TauCeti.glBlockSucc`
$`\colon \operatorname{GL} n \mathbb{C} \to \operatorname{GL} (n + 1) \mathbb{C}`,
$`g \mapsto \operatorname{diag}(g, 1)`, gives a rational representation of
$`\operatorname{GL} n \mathbb{C}` ({name}`TauCeti.IsRationalRep.comp_glBlockSucc`). Its differential
is the restriction of the differential of $`\rho` along the corner embedding
$`\mathfrak{gl}_n \to \mathfrak{gl}_{n+1}`, $`X \mapsto \operatorname{diag}(X, 0)`: the comodule of
the restriction is the corestriction of the comodule of $`\rho` along the coordinate morphism of the
block inclusion, {name}`TauCeti.GeneralLinear.blockSuccCoordinateMap`, whose tangent map is the
corner embedding.

This is the compatibility of differentiation with the chain
$`\operatorname{GL} 1 \subset \operatorname{GL} 2 \subset \cdots` that lets the Lie-algebraic
Gelfand–Tsetlin generators, which live in the enveloping algebras of the corners
$`\mathfrak{gl}_1 \subset \mathfrak{gl}_2 \subset \cdots`, act compatibly on the branching of a
rational representation.

## Main results

* {forward}`TauCeti.IsRationalRep.differential_comp_glBlockSucc`: the differential of the
  restriction is the differential of $`\rho` composed with the corner embedding.
* {forward}`TauCeti.IsRationalRep.lift_differential_comp_glBlockSucc`: the same statement for the
  actions of the universal enveloping algebras.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace IsRationalRep

open GeneralLinear

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin (n + 1)) ℂ) W}

/-- The comodule of the restriction of {lean}`ρ` along the block inclusion is the corestriction of
the comodule of {lean}`ρ` along the coordinate morphism of the block inclusion. -/
private theorem comodule_comp_glBlockSucc (hρ : IsRationalRep ρ) :
    hρ.comp_glBlockSucc.comodule =
      letI := hρ.comodule
      Comodule.Corestrict (blockSuccCoordinateMap ℂ n).toCoalgHom := by
  let _ := hρ.comodule
  refine (hρ.comp_glBlockSucc.eq_comodule _ fun g ↦ ?_).symm
  rw [Comodule.basePointsRepresentation_corestrict,
    mapDomain_blockSuccCoordinateMap_generalLinearToPoint, basePointsRepresentation_comodule,
    MonoidHom.comp_apply]

/-- *The differential of a restriction along the block inclusion* is the differential of the
original representation composed with the corner embedding $`X \mapsto \operatorname{diag}(X, 0)` of
$`\mathfrak{gl}_n` in $`\mathfrak{gl}_{n+1}`. -/
@[simp]
theorem differential_comp_glBlockSucc (hρ : IsRationalRep ρ) (X : Matrix (Fin n) (Fin n) ℂ) :
    hρ.comp_glBlockSucc.differential X = hρ.differential (glEmbedding ℂ Fin.castSuccEmb X) := by
  have hX : (tangentLieEquivMatrix (R := ℂ) (B := ℂ) (n + 1)).symm
      (glEmbedding ℂ Fin.castSuccEmb X) =
        derivationComp (blockSuccCoordinateMap ℂ n)
          ((tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm X) := by
    rw [LieEquiv.symm_apply_eq, tangentLieEquivMatrix_apply,
      tangentMatrix_derivationComp_blockSuccCoordinateMap, ← tangentLieEquivMatrix_apply,
      LieEquiv.apply_symm_apply]
  refine LinearMap.ext fun w ↦ ?_
  rw [differential_apply, differential_apply, hX, comodule_comp_glBlockSucc hρ]
  let _ := hρ.comodule
  exact Comodule.differential_corestrict W _ _ w

/-- *The enveloping-algebra form of {name}`TauCeti.IsRationalRep.differential_comp_glBlockSucc`*:
$`U(\mathfrak{gl}_n)` acts on the restriction of {lean}`ρ` along the block inclusion through the map
of enveloping algebras induced by the corner embedding. -/
theorem lift_differential_comp_glBlockSucc (hρ : IsRationalRep ρ)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    UniversalEnvelopingAlgebra.lift ℂ hρ.comp_glBlockSucc.differential u =
      UniversalEnvelopingAlgebra.lift ℂ hρ.differential
        (UniversalEnvelopingAlgebra.map ℂ (glEmbedding ℂ Fin.castSuccEmb) u) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun X ↦ ?_)
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.map_ι]
  exact hρ.differential_comp_glBlockSucc X

end IsRationalRep

end TauCeti
