/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.RepresentationTheory.InvariantForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Momentum maps with values in the Lie algebra

A momentum map takes values in the dual $`\mathfrak{g}^*` of a Lie algebra. A nondegenerate bilinear
form $`B` on a finite-dimensional $`\mathfrak{g}` identifies $`\mathfrak{g}` with $`\mathfrak{g}^*`
by $`B^\flat : X \mapsto B(X)` ({name}`LinearMap.BilinForm.toDual`), and through it a map
$`\mu : M \to \mathfrak{g}^*` becomes the map

$`\mu_B = (B^\flat)^{-1} \circ \mu : M \to \mathfrak{g}`, characterized by $`B(\mu_B(x)) = \mu(x)`

({forward}`TauCeti.lieAlgebraMomentMap`, {forward}`TauCeti.apply_lieAlgebraMomentMap`,
{forward}`TauCeti.lieAlgebraMomentMap_eq_iff`). Conversely a map $`\Phi : M \to \mathfrak{g}` is
$`\mu_B` for $`\mu = B^\flat \circ \Phi`, the map $`x \mapsto B(\Phi(x))`. Scaling $`B` by
$`c \ne 0` scales $`\mu_B` by $`c^{-1}`, so $`\mu_B` depends on $`B` and not only on its line.

When $`\mathfrak{g}` is the Lie algebra of a Lie group $`G` and $`B` is invariant under the adjoint
representation $`\operatorname{Ad}`, the identification $`B^\flat` intertwines $`\operatorname{Ad}`
with the coadjoint representation $`\operatorname{Ad}^*`
({name}`TauCeti.Representation.IsInvariantForm.toDual_symm_dual_apply`). So $`\mu_B` is equivariant
for $`\operatorname{Ad}` exactly where $`\mu` is equivariant for $`\operatorname{Ad}^*`: for
$`g \in G` and $`x \in M`, $`\mu_B(g \cdot x) = \operatorname{Ad}_g(\mu_B(x))` holds exactly when
$`\mu(g \cdot x) = \operatorname{Ad}^*_g(\mu(x))`
({forward}`TauCeti.lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff`). For a
coadjoint-equivariant momentum map
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`),
$`\mu_B` is therefore $`\operatorname{Ad}`-equivariant.

Such a form exists in two classical cases. On a compact Lie group an $`\operatorname{Ad}`-invariant
inner product is obtained by averaging
({name (scope := "TauCeti.Geometry.Lie.Adjoint.InvariantForm")}`TauCeti.Lie.exists_bilinForm_isInvariantForm_adjointRepresentation`);
this covers tori, on which the Killing form vanishes. On a finite-dimensional semisimple Lie algebra
over a field of characteristic zero the Killing form is nondegenerate (Cartan's criterion) and
invariant under every automorphism. For the rotation group $`\operatorname{SO}(3)` acting on
$`T\cdot\mathbb{R}^3`, the dot product read through the hat map
$`u \mapsto (v \mapsto u \times_3 v)` is invariant, and $`\mu_B` is the angular momentum
$`q \times_3 p`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal")}`TauCeti.CotangentBundle.lieAlgebraMomentMap_momentMap_specialOrthogonalGroup`).

## Main definitions

* {forward}`TauCeti.lieAlgebraMomentMap` applied to B, hB and μ: the map
  $`\mu_B = (B^\flat)^{-1} \circ \mu : M \to \mathfrak{g}`.

## Main results

* {forward}`TauCeti.apply_lieAlgebraMomentMap`: $`B(\mu_B(x)) = \mu(x)`.
* {forward}`TauCeti.lieAlgebraMomentMap_eq_iff`: $`\mu_B x = X` exactly when $`\mu x = B X`.
* {forward}`TauCeti.lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff`: for an
  $`\operatorname{Ad}`-invariant $`B`, $`\mu_B(g \cdot x) = \operatorname{Ad}_g(\mu_B(x))` exactly
  when $`\mu(g \cdot x) = \operatorname{Ad}^*_g(\mu(x))`.

## References

* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 14 (coadjoint orbits).
-/

public section

noncomputable section

namespace TauCeti

section Field

variable {K M 𝔤 : Type*} [Field K] [AddCommGroup 𝔤] [Module K 𝔤] [FiniteDimensional K 𝔤]

variable (B : LinearMap.BilinForm K 𝔤) (hB : B.Nondegenerate) in
/-- The *momentum map with values in the Lie algebra*
$`\mu_B = (B^\flat)^{-1} \circ \mu : M \to \mathfrak{g}` of a map $`\mu : M \to \mathfrak{g}^*`,
through a nondegenerate bilinear form {lean}`B` on {lean}`𝔤`: $`\mu_B x` is the element $`X` of
{lean}`𝔤` with $`B X = \mu x` ({forward}`TauCeti.lieAlgebraMomentMap_eq_iff`). -/
def lieAlgebraMomentMap (μ : M → Module.Dual K 𝔤) (x : M) : 𝔤 :=
  (B.toDual hB).symm (μ x)

variable {B : LinearMap.BilinForm K 𝔤} {hB : B.Nondegenerate}

theorem lieAlgebraMomentMap_apply (μ : M → Module.Dual K 𝔤) (x : M) :
    lieAlgebraMomentMap B hB μ x = (B.toDual hB).symm (μ x) :=
  (rfl)

/-- *The covector of $`\mu_B x` is {lean}`μ x`*: $`B(\mu_B(x)) = \mu(x)`. -/
@[simp]
theorem apply_lieAlgebraMomentMap (μ : M → Module.Dual K 𝔤) (x : M) :
    B (lieAlgebraMomentMap B hB μ x) = μ x :=
  LinearMap.ext fun Y ↦ by
    rw [lieAlgebraMomentMap_apply, LinearMap.BilinForm.apply_toDual_symm_apply]

/-- *The value of $`\mu_B` is the element whose covector is the value of {lean}`μ`*: $`\mu_B x = X`
exactly when {lean}`μ x = B X`. -/
theorem lieAlgebraMomentMap_eq_iff {μ : M → Module.Dual K 𝔤} {x : M} {X : 𝔤} :
    lieAlgebraMomentMap B hB μ x = X ↔ μ x = B X := by
  refine ⟨fun h ↦ by rw [← h, apply_lieAlgebraMomentMap], fun h ↦ ?_⟩
  rw [lieAlgebraMomentMap_apply, h, LinearEquiv.symm_apply_eq]
  exact LinearMap.ext fun Y ↦ (LinearMap.BilinForm.toDual_def hB).symm

end Field

section Group

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {M : Type*} [MulAction G M] {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)}
  {hB : B.Nondegenerate} {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- *Equivariance through an invariant form.* For a nondegenerate form {lean}`B` invariant under the
adjoint representation, $`\mu_B(g \cdot x) = \operatorname{Ad}_g(\mu_B(x))` holds exactly when
$`\mu(g \cdot x) = \operatorname{Ad}^*_g(\mu(x))`: the identification $`B^\flat` intertwines
$`\operatorname{Ad}` with the coadjoint representation $`\operatorname{Ad}^*`. -/
theorem lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff
    (hBG : Representation.IsInvariantForm (Lie.adjointRepresentation 𝕜 I G) B) {g : G} {x : M} :
    lieAlgebraMomentMap B hB μ (g • x) =
        Lie.adjointRepresentation 𝕜 I G g (lieAlgebraMomentMap B hB μ x) ↔
      μ (g • x) = Lie.coadjointRepresentation 𝕜 I G g (μ x) := by
  rw [lieAlgebraMomentMap_apply, lieAlgebraMomentMap_apply,
    ← hBG.toDual_symm_dual_apply hB, ← Lie.coadjointRepresentation_def,
    (B.toDual hB).symm.injective.eq_iff]

end Group

end TauCeti
