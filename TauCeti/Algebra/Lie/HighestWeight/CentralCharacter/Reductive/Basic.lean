/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Product
public import TauCeti.Algebra.Lie.Reductive.Enveloping.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# The Harish-Chandra isomorphism of a reductive Lie algebra

Let $`L` be a finite-dimensional reductive Lie algebra over a field $`K` of characteristic zero. Its
derived ideal $`[L, L]` has non-degenerate Killing form ({name}`TauCeti.isKilling_derivedSeries`);
fix a Cartan subalgebra $`H` of $`[L, L]` and a base $`b` of its root system. The centre of $`U(L)`
is $`\operatorname{Sym}(z(L)) \otimes Z(U([L, L]))`
({name}`TauCeti.UniversalEnvelopingAlgebra.reductiveCenterEquiv`), and tensoring the Harish-Chandra
isomorphisms of the derived ideal with the identity of $`\operatorname{Sym}(z(L))` gives, for $`K`
algebraically closed, the Harish-Chandra isomorphisms of $`L`,

$`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W\cdot}` and
$`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W}`

({forward}`TauCeti.reductiveHarishChandraIso`, {forward}`TauCeti.reductiveHarishChandraLinearIso`).
The Weyl group fixes $`z(L)` and $`\rho` is extended by zero on $`z(L)`, so the translation by
$`-\rho` relating the two does not move the $`\operatorname{Sym}(z(L))` factor
({forward}`TauCeti.reductiveHarishChandraIso_trans_congr_dotInvariantsEquivLinearInvariants`).

For an arbitrary central weight $`\zeta \in z(L)^*` and $`\lambda \in H^*`, the character
$`\operatorname{reductiveCentralCharacter}(b, \zeta, \lambda)` of $`Z(U(L))` is evaluation at
$`\zeta` on $`\operatorname{Sym}(z(L))` and the central character $`\chi_\lambda` of the Verma
module $`M(\lambda)` of $`[L, L]` on $`Z(U([L, L]))`. It is evaluation at $`(\zeta, \lambda)` after
the Harish-Chandra isomorphism
({forward}`TauCeti.reductiveCentralCharacter_eq_lift_reductiveHarishChandraIso`), or at
$`(\zeta, \lambda + \rho)` after the linear one
({forward}`TauCeti.reductiveCentralCharacter_sub_eq_lift_reductiveHarishChandraLinearIso`). Two of
these characters agree exactly when the central weights agree and the $`H`-weights lie in one dot
orbit ({forward}`TauCeti.reductiveCentralCharacter_eq_iff`). The input is the Harish-Chandra theorem
of the derived ideal; no Killing hypothesis on $`L` is used.

This follows {module}`TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Product`: each construction
here is its counterpart there ({name}`TauCeti.productCentralCharacter`,
{name}`TauCeti.productHarishChandraIso`, {name}`TauCeti.productHarishChandraLinearIso`) for
$`Z = z(L)` and $`S = [L, L]`, composed with the isomorphism
$`Z(U(L)) \simeq Z(U(z(L) \times [L, L]))` induced by the splitting $`L \simeq z(L) \times [L, L]`,
through which {name}`TauCeti.UniversalEnvelopingAlgebra.reductiveCenterEquiv` factors; the results
are derived from those of the product.

## Main definitions

* {forward}`TauCeti.reductiveCentralCharacter`: the central character of weight $`(\zeta, \lambda)`.
* {forward}`TauCeti.reductiveHarishChandraIso`:
  $`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W\cdot}`.
* {forward}`TauCeti.reductiveHarishChandraLinearIso`:
  $`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W}`.

## Main results

* {forward}`TauCeti.reductiveHarishChandraIso_symm_tmul`: the inverse on a pure tensor
  $`a \otimes p` is the product of the image of $`a \in \operatorname{Sym}(z(L)) = U(z(L))` and of
  the central element of $`U([L, L])` with Harish-Chandra image $`p`.
* {forward}`TauCeti.map_val_reductiveHarishChandraIso_apply`: followed by the inclusion of the
  invariants, the Harish-Chandra isomorphism is $`\operatorname{id} \otimes`
  {name}`TauCeti.hcProjection` of the centre comparison.
* {forward}`TauCeti.reductiveCentralCharacter_eq_iff`: Harish-Chandra's theorem on central
  characters for a reductive Lie algebra.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §23.3, for the
  Harish-Chandra isomorphism of the semisimple derived ideal.
* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter V, §5, for the
  Harish-Chandra isomorphism of a reductive Lie algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti

open LieAlgebra TauCeti.Algebra TauCeti.SymmetricAlgebra TauCeti.UniversalEnvelopingAlgebra

universe u v

variable {K : Type u} [Field K] [CharZero K]
  {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H (derivedSeries K L 1)]
  (b : (IsKilling.rootSystem H).Base)

local notation "U" => _root_.UniversalEnvelopingAlgebra K
local notation "SZ" => _root_.SymmetricAlgebra K (center K L)

/- The centre of `U(L)` and the centre of `U(z(L) × [L, L])`, through the splitting
`L ≃ z(L) × [L, L]`, through which `reductiveCenterEquiv` factors
(`TauCeti.UniversalEnvelopingAlgebra.reductiveCenterEquiv_eq_centerCongr_trans`). -/
local notation "ZE" => Subalgebra.centerCongr (mapEquiv K (centerDerivedEquiv K L))

/-! ### Central characters -/

/-- The *central character of weight $`(\zeta, \lambda)`* of $`Z(U(L))` for a reductive {lean}`L`,
with an arbitrary central weight $`\zeta \in z(L)^*` and $`\lambda \in H^*`: through the centre
comparison $`Z(U(L)) \simeq \operatorname{Sym}(z(L)) \otimes Z(U([L, L]))`, evaluation at {lean}`ζ`
on $`\operatorname{Sym}(z(L))` times the central character $`\chi_\lambda` of the Verma module
$`M(\lambda)` of $`[L, L]` on $`Z(U([L, L]))`. It is {name}`TauCeti.productCentralCharacter` through
the splitting $`L \simeq z(L) \times [L, L]`. -/
noncomputable def reductiveCentralCharacter (ζ : Module.Dual K (center K L))
    (lam : Module.Dual K H) : Subalgebra.center K (U L) →ₐ[K] K :=
  (productCentralCharacter b ζ lam).comp (ZE).toAlgHom

variable {b} in
/-- The central character of weight $`(\zeta, \lambda)` on the product of an element of
$`\operatorname{Sym}(z(L))` and a central element of $`U([L, L])`. -/
@[simp]
theorem reductiveCentralCharacter_reductiveCenterEquiv_symm_tmul (ζ : Module.Dual K (center K L))
    (lam : Module.Dual K H) (a : SZ) (c : Subalgebra.center K (U (derivedSeries K L 1))) :
    reductiveCentralCharacter b ζ lam ((reductiveCenterEquiv K L).symm (a ⊗ₜ[K] c)) =
      _root_.SymmetricAlgebra.lift ζ a * vermaCentralCharacter b lam c := by
  rw [reductiveCentralCharacter, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    centerCongr_reductiveCenterEquiv_symm_apply]
  exact productCentralCharacter_productCenterEquiv_symm_tmul ζ lam a c

variable [IsAlgClosed K]

/-! ### The isomorphisms -/

/-- *The Harish-Chandra isomorphism of a reductive Lie algebra*,
$`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W\cdot}`: the centre
comparison $`Z(U(L)) \simeq \operatorname{Sym}(z(L)) \otimes Z(U([L, L]))` followed by the identity
on $`\operatorname{Sym}(z(L))` tensored with the Harish-Chandra isomorphism of the derived ideal. It
is {name}`TauCeti.productHarishChandraIso` through the splitting $`L \simeq z(L) \times [L, L]`. -/
noncomputable def reductiveHarishChandraIso :
    Subalgebra.center K (U L) ≃ₐ[K] SZ ⊗[K] dotInvariants b :=
  (ZE).trans (productHarishChandraIso (center K L) b)

/-- *The linear Harish-Chandra isomorphism of a reductive Lie algebra*,
$`Z(U(L)) \simeq_{K\text{-alg}} \operatorname{Sym}(z(L)) \otimes S(H)^{W}`. -/
noncomputable def reductiveHarishChandraLinearIso :
    Subalgebra.center K (U L) ≃ₐ[K] SZ ⊗[K] linearInvariants H :=
  (ZE).trans (productHarishChandraLinearIso (center K L) b)

/-- The Harish-Chandra isomorphism of {lean}`L` is the Harish-Chandra isomorphism of $`[L, L]` on
the second factor of the centre comparison. -/
theorem reductiveHarishChandraIso_apply (z : Subalgebra.center K (U L)) :
    reductiveHarishChandraIso b z =
      Algebra.TensorProduct.congr (AlgEquiv.refl : SZ ≃ₐ[K] SZ) (harishChandraIso b)
        (reductiveCenterEquiv K L z) := by
  rw [reductiveHarishChandraIso, AlgEquiv.trans_apply, productHarishChandraIso_apply,
    reductiveCenterEquiv_apply]

/-- The linear Harish-Chandra isomorphism of {lean}`L` is the linear Harish-Chandra isomorphism of
$`[L, L]` on the second factor of the centre comparison. -/
theorem reductiveHarishChandraLinearIso_apply (z : Subalgebra.center K (U L)) :
    reductiveHarishChandraLinearIso b z =
      Algebra.TensorProduct.congr (AlgEquiv.refl : SZ ≃ₐ[K] SZ) (harishChandraLinearIso b)
        (reductiveCenterEquiv K L z) := by
  rw [reductiveHarishChandraLinearIso, AlgEquiv.trans_apply, productHarishChandraLinearIso_apply,
    reductiveCenterEquiv_apply]

/-- The Harish-Chandra isomorphism of {lean}`L` on the product of an element of
$`\operatorname{Sym}(z(L))` and a central element of $`U([L, L])`. -/
@[simp]
theorem reductiveHarishChandraIso_reductiveCenterEquiv_symm_tmul (a : SZ)
    (c : Subalgebra.center K (U (derivedSeries K L 1))) :
    reductiveHarishChandraIso b ((reductiveCenterEquiv K L).symm (a ⊗ₜ[K] c)) =
      a ⊗ₜ[K] harishChandraIso b c := by
  rw [reductiveHarishChandraIso, AlgEquiv.trans_apply, centerCongr_reductiveCenterEquiv_symm_apply]
  exact productHarishChandraIso_productCenterEquiv_symm_tmul _ b a c

/-- The linear Harish-Chandra isomorphism of {lean}`L` on the product of an element of
$`\operatorname{Sym}(z(L))` and a central element of $`U([L, L])`. -/
@[simp]
theorem reductiveHarishChandraLinearIso_reductiveCenterEquiv_symm_tmul (a : SZ)
    (c : Subalgebra.center K (U (derivedSeries K L 1))) :
    reductiveHarishChandraLinearIso b ((reductiveCenterEquiv K L).symm (a ⊗ₜ[K] c)) =
      a ⊗ₜ[K] harishChandraLinearIso b c := by
  rw [reductiveHarishChandraLinearIso, AlgEquiv.trans_apply,
    centerCongr_reductiveCenterEquiv_symm_apply]
  exact productHarishChandraLinearIso_productCenterEquiv_symm_tmul _ b a c

/-- The inverse Harish-Chandra isomorphism of {lean}`L` on a pure tensor $`a \otimes p` is the
product of the image of $`a \in \operatorname{Sym}(z(L)) = U(z(L))` and the image of the central
element of $`U([L, L])` with Harish-Chandra image {lean}`p`. -/
@[simp]
theorem reductiveHarishChandraIso_symm_tmul (a : SZ) (p : dotInvariants b) :
    ((reductiveHarishChandraIso b).symm (a ⊗ₜ[K] p) : U L) =
      map K (center K L).incl (symmetricAlgebraEquiv K (center K L) a) *
        map K (derivedSeries K L 1).incl
          ((harishChandraIso b).symm p : U (derivedSeries K L 1)) := by
  obtain ⟨c, rfl⟩ := (harishChandraIso b).surjective p
  rw [← reductiveHarishChandraIso_reductiveCenterEquiv_symm_tmul, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]
  exact reductiveCenterEquiv_symm_tmul K L a c

/-- The inverse linear Harish-Chandra isomorphism of {lean}`L` on a pure tensor $`a \otimes q`. -/
@[simp]
theorem reductiveHarishChandraLinearIso_symm_tmul (a : SZ) (q : linearInvariants H) :
    ((reductiveHarishChandraLinearIso b).symm (a ⊗ₜ[K] q) : U L) =
      map K (center K L).incl (symmetricAlgebraEquiv K (center K L) a) *
        map K (derivedSeries K L 1).incl
          ((harishChandraLinearIso b).symm q : U (derivedSeries K L 1)) := by
  obtain ⟨c, rfl⟩ := (harishChandraLinearIso b).surjective q
  rw [← reductiveHarishChandraLinearIso_reductiveCenterEquiv_symm_tmul, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]
  exact reductiveCenterEquiv_symm_tmul K L a c

/-- *The inclusion square of the Harish-Chandra isomorphism.* Followed by the inclusion of the
dot-invariants into $`S(H)`, the Harish-Chandra isomorphism of {lean}`L` is the centre comparison
followed by $`\operatorname{id} \otimes` {name}`TauCeti.hcProjection` of the derived ideal. -/
theorem map_val_reductiveHarishChandraIso_apply (z : Subalgebra.center K (U L)) :
    Algebra.TensorProduct.map (AlgHom.id K SZ) (dotInvariants b).val
        (reductiveHarishChandraIso b z) =
      Algebra.TensorProduct.map (AlgHom.id K SZ) (hcProjection b) (reductiveCenterEquiv K L z) := by
  rw [reductiveHarishChandraIso, AlgEquiv.trans_apply, map_val_productHarishChandraIso_apply,
    reductiveCenterEquiv_apply]

/-- *The inclusion square of the linear Harish-Chandra isomorphism.* -/
theorem map_val_reductiveHarishChandraLinearIso_apply (z : Subalgebra.center K (U L)) :
    Algebra.TensorProduct.map (AlgHom.id K SZ) (linearInvariants H).val
        (reductiveHarishChandraLinearIso b z) =
      Algebra.TensorProduct.map (AlgHom.id K SZ) (hcProjectionLinear b)
        (reductiveCenterEquiv K L z) := by
  rw [reductiveHarishChandraLinearIso, AlgEquiv.trans_apply,
    map_val_productHarishChandraLinearIso_apply, reductiveCenterEquiv_apply]

/-- The two Harish-Chandra isomorphisms of {lean}`L` differ by the translation by $`-\rho` on the
second factor only: $`\rho` is extended by zero on $`z(L)`. -/
theorem reductiveHarishChandraIso_trans_congr_dotInvariantsEquivLinearInvariants :
    (reductiveHarishChandraIso b).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (dotInvariantsEquivLinearInvariants b)) =
      reductiveHarishChandraLinearIso b := by
  rw [reductiveHarishChandraLinearIso,
    ← productHarishChandraIso_trans_congr_dotInvariantsEquivLinearInvariants]
  -- Mathlib has no `AlgEquiv.trans_assoc`: associativity of `AlgEquiv.trans` closes by defeq.
  rfl

variable {b}

/-- *Central characters through the Harish-Chandra isomorphism.* The central character of weight
$`(\zeta, \lambda)` is evaluation of the Harish-Chandra image at $`(\zeta, \lambda)`. -/
theorem reductiveCentralCharacter_eq_lift_reductiveHarishChandraIso
    (ζ : Module.Dual K (center K L)) (lam : Module.Dual K H) (z : Subalgebra.center K (U L)) :
    reductiveCentralCharacter b ζ lam z =
      Algebra.TensorProduct.lift (_root_.SymmetricAlgebra.lift ζ)
        ((_root_.SymmetricAlgebra.lift lam).comp (dotInvariants b).val) (fun _ _ ↦ .all _ _)
        (reductiveHarishChandraIso b z) := by
  rw [reductiveCentralCharacter, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    reductiveHarishChandraIso, AlgEquiv.trans_apply]
  exact productCentralCharacter_eq_lift_productHarishChandraIso ζ lam _

/-- *Central characters through the linear Harish-Chandra isomorphism.* The central character of
weight $`(\zeta, \lambda - \rho)` is evaluation of the linear Harish-Chandra image at
$`(\zeta, \lambda)`. -/
theorem reductiveCentralCharacter_sub_eq_lift_reductiveHarishChandraLinearIso
    (ζ : Module.Dual K (center K L)) (lam : Module.Dual K H) (z : Subalgebra.center K (U L)) :
    reductiveCentralCharacter b ζ (lam - weylVector (IsKilling.rootSystem H) b) z =
      Algebra.TensorProduct.lift (_root_.SymmetricAlgebra.lift ζ)
        ((_root_.SymmetricAlgebra.lift lam).comp (linearInvariants H).val) (fun _ _ ↦ .all _ _)
        (reductiveHarishChandraLinearIso b z) := by
  rw [reductiveCentralCharacter, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    reductiveHarishChandraLinearIso, AlgEquiv.trans_apply]
  exact productCentralCharacter_sub_eq_lift_productHarishChandraLinearIso ζ lam _

/-- *Harish-Chandra's theorem on central characters for a reductive Lie algebra.* The central
characters of weights $`(\zeta, \lambda)` and $`(\zeta', \mu)` agree exactly when $`\zeta = \zeta'`
and $`\mu` lies in the dot orbit of $`\lambda`. -/
theorem reductiveCentralCharacter_eq_iff {ζ ζ' : Module.Dual K (center K L)}
    {lam mu : Module.Dual K H} :
    reductiveCentralCharacter b ζ lam = reductiveCentralCharacter b ζ' mu ↔
      ζ = ζ' ∧ ∃ w, dotAction (IsKilling.rootSystem H) b w lam = mu := by
  rw [reductiveCentralCharacter, reductiveCentralCharacter]
  exact (AlgHom.cancel_right (ZE).surjective).trans productCentralCharacter_eq_iff

end TauCeti
