/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.GroupTheory.Commutator.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjectivity of the mod $`n` Galois action is a property of the $`j`-invariant

Let $`E` be an elliptic curve over a field $`K`, let $`\Omega` be a separably closed extension of
$`K` and let $`n` be invertible in $`\Omega`. The group of $`K`-automorphisms of $`\Omega` acts on
the $`n`-torsion $`E[n]` of $`E` over $`\Omega` ({name}`WeierstrassCurve.torsionGaloisAction`), and
one asks whether every additive automorphism of $`E[n]` arises in this way; for $`K = \mathbb{Q}`,
$`\Omega` an algebraic closure of $`\mathbb{Q}` and $`n = p` prime this is surjectivity of the mod
$`p` representation onto $`\operatorname{GL}_2(\mathbb{F}_p)`.

This file shows that the answer depends only on the $`j`-invariant of $`E` when $`j \ne 0, 1728`
({forward}`WeierstrassCurve.surjective_torsionGaloisAction_iff_of_j_eq`). An isomorphism over $`K`
transports the Galois action ({name}`WeierstrassCurve.surjective_torsionGaloisAction_smul_iff`), and
for a separable quadratic extension $`L/K` the Galois action on the twist $`E^L[n]` is that on
$`E[n]` multiplied by the quadratic character of $`L/K`
({name}`WeierstrassCurve.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map`). Since
$`E[n]` is isomorphic to $`\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}`, the sign $`-1` is
a central commutator in its automorphism group, so twisting by a sign character does not change
surjectivity ({name}`MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator`). This holds for
every $`n` invertible in $`\Omega`, including $`n = 2` and $`n = 3`.

## Main results

* {forward}`WeierstrassCurve.surjective_torsionGaloisAction_quadraticTwist_iff`: surjectivity of the
  Galois action on $`n`-torsion is invariant under quadratic twist by a separable quadratic
  extension.
* {forward}`WeierstrassCurve.surjective_torsionGaloisAction_iff_of_j_eq`: two elliptic curves over
  $`K` with the same $`j`-invariant $`j \ne 0, 1728` have surjective Galois actions on their
  $`n`-torsion simultaneously.

## References

* E. Lemos, _Some cases of Serre's uniformity problem_, Math. Z. 292 (2019), §2, proof of
  Theorem 1.1.
* J.-P. Serre, _Propriétés galoisiennes des points d'ordre fini des courbes elliptiques_, Invent.
  Math. 15 (1972), 259–331, §5.
-/

public section

open Subgroup Algebra.IsQuadraticExtension

namespace WeierstrassCurve

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [DecidableEq Ω]

/-- *Surjectivity of the Galois action on torsion is invariant under quadratic twist.* For a
separable quadratic extension $`L/K` inside the separably closed field {lean}`Ω`, and {lean}`n`
invertible in {lean}`Ω`, the {lean}`K`-automorphisms of {lean}`Ω` act on the {lean}`n`-torsion of
the twist $`E^L` through all additive automorphisms exactly when they do so on the {lean}`n`-torsion
of {lean}`E`. -/
theorem surjective_torsionGaloisAction_quadraticTwist_iff [IsSepClosed Ω] (E : WeierstrassCurve K)
    [E.IsElliptic] (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] [Algebra L Ω] [IsScalarTower K L Ω] {n : ℕ} (hn : (n : Ω) ≠ 0) :
    Function.Surjective ((E.quadraticTwist L).torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (E.torsionGaloisAction (K := Ω) n) := by
  set φ := (E.quadraticTwistPointEquiv L Ω).torsionByCongr n
  set e := AddEquiv.toMultiplicative (AddAut.congr φ)
  set f := E.torsionGaloisAction (K := Ω) n
  set f' := e.toMonoidHom.comp ((E.quadraticTwist L).torsionGaloisAction (K := Ω) n)
  -- transported to `E[n]`, the action on the twist is the action on `E` times the character
  have hf' (σ : Ω ≃ₐ[K] Ω) (P : AddSubgroup.torsionBy (E⁄Ω).toAffine.Point n) :
      (Multiplicative.toAdd (f' σ) P : (E⁄Ω).toAffine.Point) =
        (quadraticCharacter K L (σ.restrictNormal L) : ℤ) •
          (Multiplicative.toAdd (f σ) P : (E⁄Ω).toAffine.Point) := by
    simp [f, f', e, φ, AddAut.congr_apply,
      quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map]
  -- `E[n] ≅ ℤ/nℤ × ℤ/nℤ`, so negation is a central commutator of its additive automorphisms
  obtain ⟨eB⟩ : Nonempty (AddSubgroup.torsionBy (E⁄Ω).toAffine.Point n ≃+ ZMod n × ZMod n) := by
    -- `torsion_addEquiv_prod` is stated with the classical `DecidableEq Ω`, on which `Point`
    -- addition depends; replace it by the ambient instance, which is equal to it
    obtain rfl : ‹DecidableEq Ω› = Classical.decEq Ω := Subsingleton.elim _ _
    exact (E⁄Ω).torsion_addEquiv_prod n hn
  rw [← EquivLike.comp_surjective _ e, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.coe_comp]
  refine (MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator (f := f) (f' := f')
    fun σ ↦ ?_).symm
  rcases Int.units_eq_one_or (quadraticCharacter K L (σ.restrictNormal L)) with h | h
  · have : f' σ = f σ := by
      apply Multiplicative.toAdd.injective
      ext P
      simp [hf', h]
    rw [this, inv_mul_cancel]
    exact one_mem _
  · have : f' σ = f σ * Multiplicative.ofAdd (AddEquiv.neg _) := by
      apply Multiplicative.toAdd.injective
      ext P
      simp [hf', h]
    rw [this, inv_mul_cancel_left]
    exact mem_inf.2 ⟨AddAut.ofAdd_neg_mem_center _, AddAut.ofAdd_neg_mem_commutator eB⟩

/-- *Surjectivity of the Galois action on torsion depends only on the {name}`j`-invariant*, away
from $`j = 0, 1728`. Two elliptic curves over {lean}`K` with the same {name}`j`-invariant
$`j \ne 0, 1728` are isomorphic over {lean}`K` or quadratic twists of one another, so for every
{lean}`n` invertible in a separable closure {lean}`Ω` of {lean}`K` the {lean}`K`-automorphisms of
{lean}`Ω` act on the {lean}`n`-torsion of one through all additive automorphisms exactly when they
do so on the {lean}`n`-torsion of the other. -/
theorem surjective_torsionGaloisAction_iff_of_j_eq [IsSepClosure K Ω] {E E' : WeierstrassCurve K}
    [E.IsElliptic] [E'.IsElliptic] (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728) (hj : E'.j = E.j)
    {n : ℕ} (hn : (n : Ω) ≠ 0) :
    Function.Surjective (E'.torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (E.torsionGaloisAction (K := Ω) n) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  rcases E.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq (Ω := Ω) hj₀ hj₁₇₂₈ E' hj with
    ⟨C, hC⟩ | ⟨L, _, C, hC⟩
  · rw [← surjective_torsionGaloisAction_smul_iff Ω E' C, hC]
  · rw [← surjective_torsionGaloisAction_smul_iff Ω E' C, hC,
      surjective_torsionGaloisAction_quadraticTwist_iff Ω E L hn]

end WeierstrassCurve
