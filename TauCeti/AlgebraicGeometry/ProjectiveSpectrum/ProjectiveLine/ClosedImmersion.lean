/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective line over a quotient ring

For an $`R`-algebra $`S`, the projection $`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R` is, up to
the coordinate identification $`S^2 = S \otimes_{R} R^2`, the coefficient projection
$`\operatorname{Proj}(S \otimes_{R} \operatorname{Sym}_R R^2) \longrightarrow \operatorname{Proj}(\operatorname{Sym}_R R^2)`
({name}`TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection_def`). That projection is the
base change of $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`, so it is affine
({name}`AlgebraicGeometry.Proj.isAffineHom_baseChangeProjection`), and when $`R \to S` is
surjective, for instance for a quotient $`S = R / I`, it is a closed immersion
({name}`AlgebraicGeometry.Proj.isClosedImmersion_baseChangeProjection`): the projective line over
$`R / I` is the closed subscheme of $`\mathbb{P}^1_R` cut out by $`I`. In particular, for a ring
$`A` and an element $`t`, the special fibre $`\mathbb{P}^1_{A/(t)}` is a closed subscheme of
$`\mathbb{P}^1_A`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.isAffineHom_baseChangeProjection`: the
  projection $`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R` is affine.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLine.isClosedImmersion_baseChangeProjection`: for a
  surjective $`R \to S`, the projection $`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R` is a closed
  immersion.
-/
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The projection $`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R` is affine, as the base change of
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`. -/
instance isAffineHom_baseChangeProjection : IsAffineHom (baseChangeProjection R S) := by
  rw [baseChangeProjection_def]
  infer_instance

/-- *The projective line over a quotient is a closed subscheme.* If $`R \to S` is surjective, the
projection $`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R`, the base change of the closed immersion
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`, is a closed immersion. -/
theorem isClosedImmersion_baseChangeProjection (h : Function.Surjective (algebraMap R S)) :
    IsClosedImmersion (baseChangeProjection R S) := by
  have := Proj.isClosedImmersion_baseChangeProjection
    (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) S h
  rw [baseChangeProjection_def]
  infer_instance

/-- The projection from the projective line over a quotient ring is a closed immersion. -/
instance isClosedImmersion_baseChangeProjection_quotient (I : Ideal R) :
    IsClosedImmersion (baseChangeProjection R (R ⧸ I)) :=
  isClosedImmersion_baseChangeProjection R (R ⧸ I) Ideal.Quotient.mk_surjective

end TauCeti.AlgebraicGeometry.projectiveLine
