/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Restricted.Jacobson
public import TauCeti.RingTheory.Connection.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat connections in the bracket form

A Kähler-valued connection $`\nabla` on an $`A`-module $`M` is flat in the bracket form when its
covariant derivative $`D \mapsto \nabla_D` ({name}`TauCeti.ModuleConnection.evalDerivation`) carries
the bracket of derivations to the commutator of $`R`-linear endomorphisms,
$`\nabla_{[D, E]} = [\nabla_D, \nabla_E]`. This is the Lie–Rinehart notion of flatness. When
$`\Omega_{A/R}` is projective, for instance over a smooth base, it agrees with the vanishing of the
curvature $`M \to M \otimes \Omega^2` (Katz, (1.0.5));
{name (scope := "TauCeti.RingTheory.Connection.Integrable")}`TauCeti.ModuleConnection.isIntegrable_iff_isFlat`
proves this. The canonical connection $`d` on $`A` is flat
({forward}`TauCeti.ModuleConnection.isFlat_moduleConnection`), and for a flat connection the
covariant derivatives along commuting derivations commute.

A flat connection makes {name}`TauCeti.ModuleConnection.evalDerivation` a morphism of Lie algebras
over $`R` ({forward}`TauCeti.ModuleConnection.IsFlat.evalDerivationLieHom`), so it preserves every
Lie polynomial, in particular Jacobson's $`\Lambda_p`
({forward}`TauCeti.ModuleConnection.IsFlat.evalDerivation_jacobson`). This is the input to the
additivity of the $`p`-curvature of a flat connection.

## References

* N. M. Katz, _Nilpotent connections and the monodromy theorem_, (1.0.5) and (5.2.7).
  {url}`https://www.numdam.org/item/PMIHES_1970__39__175_0/`
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
variable (c : ModuleConnection (KaehlerDifferential.D R A) M)

/-- A Kähler-valued connection is _flat_ (in the bracket form) if the covariant derivative along
the bracket of two derivations is the commutator of the covariant derivatives,
$`\nabla_{[D, E]} = \nabla_D \circ \nabla_E - \nabla_E \circ \nabla_D`. -/
def IsFlat : Prop :=
  ∀ D E : Derivation R A A, c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆

variable {c}

/-- Unfolding {name}`IsFlat`: the covariant derivative preserves brackets of derivations. -/
theorem isFlat_iff : c.IsFlat ↔
    ∀ D E : Derivation R A A, c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆ :=
  Iff.rfl

/-- The covariant derivative of a flat connection preserves brackets. -/
theorem IsFlat.evalDerivation_lie (hc : c.IsFlat) (D E : Derivation R A A) :
    c.evalDerivation ⁅D, E⁆ = ⁅c.evalDerivation D, c.evalDerivation E⁆ :=
  hc D E

/-- The covariant derivatives of a flat connection along two commuting derivations commute. -/
theorem IsFlat.commute_evalDerivation_of_lie_eq_zero (hc : c.IsFlat) {D E : Derivation R A A}
    (h : ⁅D, E⁆ = 0) : Commute (c.evalDerivation D) (c.evalDerivation E) := by
  have := hc.evalDerivation_lie D E
  rwa [h, map_zero, Ring.lie_def, eq_comm, sub_eq_zero] at this

/-- The canonical connection $`d` on {lean}`A` is flat. -/
theorem isFlat_moduleConnection :
    (KaehlerDifferential.D R A).moduleConnection.IsFlat := fun D E ↦ by
  simp only [evalDerivation_moduleConnection, Derivation.commutator_coe_linear_map]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The covariant derivative of a flat connection, as a morphism of Lie algebras over {lean}`R` from
the derivations of {lean}`A` to the {lean}`R`-linear endomorphisms of {lean}`M`. -/
noncomputable def IsFlat.evalDerivationLieHom (hc : c.IsFlat) :
    Derivation R A A →ₗ⁅R⁆ Module.End R M :=
  { c.evalDerivation.restrictScalars R with map_lie' := hc _ _ }

@[simp]
theorem IsFlat.evalDerivationLieHom_apply (hc : c.IsFlat) (D : Derivation R A A) :
    hc.evalDerivationLieHom D = c.evalDerivation D :=
  (rfl)

/-- The covariant derivative of a flat connection carries Jacobson's Lie polynomial
$`\Lambda_p(D, E)` of two derivations to $`\Lambda_p(\nabla_D, \nabla_E)` in the endomorphisms of
{lean}`M`. -/
theorem IsFlat.evalDerivation_jacobson (hc : c.IsFlat) (p : ℕ) (D E : Derivation R A A) :
    c.evalDerivation (TauCeti.LieAlgebra.jacobson p D E) =
      TauCeti.LieAlgebra.jacobson p (c.evalDerivation D) (c.evalDerivation E) := by
  rw [← hc.evalDerivationLieHom_apply, LieHom.map_jacobson, hc.evalDerivationLieHom_apply,
    hc.evalDerivationLieHom_apply]

end TauCeti.ModuleConnection
