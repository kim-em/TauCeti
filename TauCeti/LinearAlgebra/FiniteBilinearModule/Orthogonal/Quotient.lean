/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal quotients of finite bilinear modules

Let $`A` be a finite bilinear module and let $`H` be an additive subgroup of it. The pairing of $`A`
restricted to $`H\bot` kills the vectors of $`H` that lie in $`H\bot`, so it descends to the
quotient

```
H⊥ / (H ∩ H⊥).
```

For an isotropic $`H`, where $`H \le H\bot`, this is the classical orthogonal quotient $`H\bot / H`.
The construction itself needs no isotropy hypothesis, and is given here without one; isotropy is
assumed exactly in the two places where it is used, namely the squared-order corollary and the
Lagrangian criterion.

The results are the ones the gluing theory of integral lattices asks of this quotient. It is
nondegenerate precisely when $`H` swallows the radical of $`A`, which for nondegenerate $`A` is
automatic. Its order is the index of $`H \cap H\bot` in $`H\bot`, so for nondegenerate $`A` and
isotropic $`H` the double-complement cardinality identity $`|H| |H\bot| = |A|` of
{module}`TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement` turns into

```
|H⊥ / H| · |H|² = |A|.
```

The quotient is trivial exactly when $`H\bot \le H`, hence — for isotropic $`H` — exactly when $`H`
is Lagrangian. Read through the discriminant form of an integral lattice, that last statement is the
module-level form of "an overlattice glued along a Lagrangian subgroup is unimodular".

The quadratic refinement
{name (scope := "TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Quotient")}`TauCeti.FiniteQuadraticModule.orthogonalQuotient`
of {module -checked}`TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Quotient` carries a
quadratic map on the same quotient group, and its underlying bilinear module is definitionally the
construction of this file;
{name (scope := "TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Quotient")}`TauCeti.FiniteQuadraticModule.orthogonalQuotient_toFiniteBilinearModule`
records that identification.

## Main declarations

* {forward}`TauCeti.FiniteBilinearModule.orthogonalQuotient`: the finite bilinear module induced on
  $`H\bot / (H \cap H\bot)`.
* {forward}`TauCeti.FiniteBilinearModule.orthogonalQuotient_pairing_mk`: its pairing, on
  representatives.
* {forward}`TauCeti.FiniteBilinearModule.radical_orthogonalQuotient`: its radical, as the image of
  the restricted radical.
* {forward}`TauCeti.FiniteBilinearModule.isNondegenerate_orthogonalQuotient_iff`: it is
  nondegenerate exactly when $`\operatorname{rad}(A) \le H`.
* {forward}`TauCeti.FiniteBilinearModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq`: the
  order computation $`|H^\bot / H| \cdot |H|^2 = |A|`, for a nondegenerate module and an isotropic
  subgroup.
* {forward}`TauCeti.FiniteBilinearModule.card_orthogonalQuotient_eq_one_iff_isLagrangian`: the
  quotient of an isotropic subgroup is trivial exactly when that subgroup is Lagrangian.
* {forward}`TauCeti.FiniteBilinearModule.subsingleton_orthogonalQuotient_iff_isLagrangian`: the same
  criterion phrased as {name}`Subsingleton`.
* {forward}`TauCeti.FiniteBilinearModule.Isometry.orthogonalQuotientEquiv`: transport of orthogonal
  quotients along an isometry carrying one subgroup onto another.

## References

* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_, §1.4,
  Proposition 1.4.1.
* W. Ebeling, _Lattices and Codes_, Chapter 1.
-/

public section

namespace TauCeti.FiniteBilinearModule

universe u v

variable (A : FiniteBilinearModule.{u})

/-! ## The induced pairing on $`H\bot / (H \cap H\bot)` -/

/-- *The orthogonal quotient of a finite bilinear module.* The pairing of {lean}`A` is restricted to
$`H\bot` and then divided by the part of {lean}`H` lying in $`H\bot`, which is degenerate for the
restricted pairing by
{name}`TauCeti.FiniteBilinearModule.addSubgroupOf_orthogonalComplement_le_radical_restrict`.

No isotropy hypothesis is needed: $`H \cap H\bot` is always killed by the restricted pairing. When
{lean}`H` is isotropic, so that $`H \le H\bot`, this is the classical $`H\bot / H`.

Exposed for the same reason as {name}`quotientOfLeRadical`, on which it is built: so that its
carrier reduces to the {name}`Submodule` quotient and maps out of it are definable with
{name}`Submodule.liftQ`, {name}`Submodule.mapQ` and {name}`Submodule.Quotient.equiv`, and so that
this package is definitionally the underlying bilinear module of
{name (scope := "TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Quotient")}`TauCeti.FiniteQuadraticModule.orthogonalQuotient`.
-/
@[expose] noncomputable def orthogonalQuotient (H : AddSubgroup A) : FiniteBilinearModule :=
  (A.restrict (A.orthogonalComplement H)).quotientOfLeRadical
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- The quotient map from $`H\bot` onto the orthogonal quotient. -/
noncomputable def orthogonalQuotientMk (H : AddSubgroup A) :
    A.orthogonalComplement H →+ A.orthogonalQuotient H :=
  quotientOfLeRadicalMk (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- The orthogonal-quotient map sends an element to its quotient class. -/
theorem orthogonalQuotientMk_apply (H : AddSubgroup A) (x : A.orthogonalComplement H) :
    A.orthogonalQuotientMk H x = Submodule.Quotient.mk x := by
  unfold orthogonalQuotientMk
  exact quotientOfLeRadicalMk_apply _ _ _ _

/-- The pairing of the orthogonal quotient is the pairing of {lean}`A` on representatives. -/
@[simp]
theorem orthogonalQuotient_pairing_mk (H : AddSubgroup A) (x y : A.orthogonalComplement H) :
    (A.orthogonalQuotient H).pairing (A.orthogonalQuotientMk H x)
      (A.orthogonalQuotientMk H y) = A.pairing x.val y.val :=
  quotientOfLeRadical_pairing_mk (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H) x y

/-- The quotient map onto the orthogonal quotient is surjective. -/
theorem orthogonalQuotientMk_surjective (H : AddSubgroup A) :
    Function.Surjective (A.orthogonalQuotientMk H) :=
  quotientOfLeRadicalMk_surjective (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- Every element of the orthogonal quotient is the class of an element of $`H\bot`. -/
@[elab_as_elim]
theorem orthogonalQuotient_induction_on (H : AddSubgroup A)
    {motive : A.orthogonalQuotient H → Prop} (q : A.orthogonalQuotient H)
    (mk : ∀ x : A.orthogonalComplement H, motive (A.orthogonalQuotientMk H x)) : motive q := by
  obtain ⟨x, rfl⟩ := A.orthogonalQuotientMk_surjective H q
  exact mk x

/-- *The radical of the orthogonal quotient* is the image of the radical of the restricted
pairing. -/
@[simp]
theorem radical_orthogonalQuotient (H : AddSubgroup A) :
    (A.orthogonalQuotient H).radical =
      ((H ⊔ A.radical).addSubgroupOf (A.orthogonalComplement H)).map
        (A.orthogonalQuotientMk H) := by
  unfold orthogonalQuotient orthogonalQuotientMk
  rw [radical_quotientOfLeRadical, A.radical_restrict_orthogonalComplement]

/-- *The kernel of the quotient map* onto the orthogonal quotient is the part of {lean}`H` that lies
in $`H\bot`. -/
@[simp]
theorem orthogonalQuotientMk_ker (H : AddSubgroup A) :
    (A.orthogonalQuotientMk H).ker = H.addSubgroupOf (A.orthogonalComplement H) :=
  quotientOfLeRadicalMk_ker (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- An element of $`H\bot` has zero class in the orthogonal quotient exactly when it lies in
{lean}`H`. -/
@[simp]
theorem orthogonalQuotientMk_eq_zero_iff (H : AddSubgroup A) (x : A.orthogonalComplement H) :
    A.orthogonalQuotientMk H x = 0 ↔ (x : A) ∈ H :=
  quotientOfLeRadicalMk_eq_zero_iff (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H) x

/-- Two elements of $`H\bot` have the same class in the orthogonal quotient exactly when they differ
by an element of {lean}`H`. -/
@[simp]
theorem orthogonalQuotientMk_eq_iff (H : AddSubgroup A) (x y : A.orthogonalComplement H) :
    A.orthogonalQuotientMk H x = A.orthogonalQuotientMk H y ↔ (x : A) - y ∈ H :=
  quotientOfLeRadicalMk_eq_iff (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H) x y

/-- Equal subgroups induce the same orthogonal quotient, up to the canonical isometry. -/
noncomputable def orthogonalQuotientCongr {H K : AddSubgroup A} (h : H = K) :
    Isometry (A.orthogonalQuotient H) (A.orthogonalQuotient K) := by
  subst h
  exact Isometry.refl _

/-- The canonical isometry between orthogonal quotients along equal subgroups is the identity on
representatives. -/
@[simp]
theorem orthogonalQuotientCongr_orthogonalQuotientMk {H K : AddSubgroup A} (h : H = K)
    (x : A.orthogonalComplement H) :
    A.orthogonalQuotientCongr h (A.orthogonalQuotientMk H x) =
      A.orthogonalQuotientMk K ⟨x.val, h ▸ x.property⟩ := by
  subst h
  simp only [orthogonalQuotientCongr, Isometry.refl_apply]

/-! ## Nondegeneracy -/

/-- *Nondegeneracy of the orthogonal quotient.* The quotient $`H\bot / (H \cap H\bot)` is
nondegenerate exactly when {lean}`H` contains the radical of {lean}`A`.

Only the radical can survive: an element of $`H\bot` orthogonal to all of $`H\bot` lies in
$`H\bot\bot`, which is {lean}`H` enlarged by the radical. -/
theorem isNondegenerate_orthogonalQuotient_iff (H : AddSubgroup A) :
    (A.orthogonalQuotient H).IsNondegenerate ↔ A.radical ≤ H := by
  have hiff := isNondegenerate_quotientOfLeRadical_iff (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)
  rw [A.radical_restrict_orthogonalComplement] at hiff
  refine hiff.trans ⟨fun hle x hx ↦ ?_, fun hle ↦ ?_⟩
  · have hxperp : x ∈ A.orthogonalComplement H := by
      rw [A.mem_orthogonalComplement_iff]
      exact fun y _ ↦ (A.mem_radical_iff x).mp hx y
    exact hle (x := ⟨x, hxperp⟩) (AddSubgroup.mem_addSubgroupOf.mpr (AddSubgroup.mem_sup_right hx))
  · rw [sup_eq_left.mpr hle]

variable {A} in
/-- The orthogonal quotient of a nondegenerate finite bilinear module is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_orthogonalQuotient (hA : A.IsNondegenerate)
    (H : AddSubgroup A) : (A.orthogonalQuotient H).IsNondegenerate :=
  (A.isNondegenerate_orthogonalQuotient_iff H).mpr (hA.radical_eq_bot ▸ bot_le)

/-! ## Order -/

/-- The order of the orthogonal quotient is the index of $`H \cap H\bot` in $`H\bot`. -/
theorem card_orthogonalQuotient (H : AddSubgroup A) :
    Nat.card (A.orthogonalQuotient H) = (H.addSubgroupOf (A.orthogonalComplement H)).index :=
  card_quotientOfLeRadical (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

variable {A} in
/-- *The general order formula for an orthogonal quotient.* In a nondegenerate finite bilinear
module, the orders of $`H\bot / (H \cap H\bot)`, $`H \cap H\bot`, and {lean}`H` multiply to the
order of the ambient module. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_addSubgroupOf_mul_card
    (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    Nat.card (A.orthogonalQuotient H) *
        Nat.card (H.addSubgroupOf (A.orthogonalComplement H)) * Nat.card H = Nat.card A := by
  rw [A.card_orthogonalQuotient H,
    (H.addSubgroupOf (A.orthogonalComplement H)).index_mul_card, mul_comm]
  exact hA.card_mul_card_orthogonalComplement H

variable {A} in
/-- *The order of the orthogonal quotient of an isotropic subgroup.*  In a nondegenerate finite
bilinear module, $`|H^\bot / H| \cdot |H|^2 = |A|`. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_sq (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient H) * Nat.card H ^ 2 = Nat.card A := by
  have hle : H ≤ A.orthogonalComplement H := (A.isIsotropic_iff_le_orthogonalComplement H).mp hH
  have hcard : Nat.card (H.addSubgroupOf (A.orthogonalComplement H)) = Nat.card H :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv
  simpa only [hcard, pow_two, mul_assoc] using
    (hA.card_orthogonalQuotient_mul_card_addSubgroupOf_mul_card H)

/-! ## The Lagrangian criterion -/

/-- The orthogonal quotient is trivial exactly when $`H\bot` is contained in {lean}`H`. No
hypothesis on {lean}`A` or on {lean}`H` is needed. -/
theorem card_orthogonalQuotient_eq_one_iff (H : AddSubgroup A) :
    Nat.card (A.orthogonalQuotient H) = 1 ↔ A.orthogonalComplement H ≤ H := by
  rw [A.card_orthogonalQuotient H, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]

/-- *The Lagrangian criterion.*  The orthogonal quotient of an isotropic subgroup is trivial
exactly when that subgroup is Lagrangian. -/
theorem card_orthogonalQuotient_eq_one_iff_isLagrangian {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient H) = 1 ↔ A.IsLagrangian H := by
  rw [A.card_orthogonalQuotient_eq_one_iff H, A.isLagrangian_def H]
  exact ⟨fun h ↦ le_antisymm ((A.isIsotropic_iff_le_orthogonalComplement H).mp hH) h,
    fun h ↦ h ▸ le_rfl⟩

/-- The orthogonal quotient of an isotropic subgroup is a subsingleton exactly when that subgroup
is Lagrangian. -/
theorem subsingleton_orthogonalQuotient_iff_isLagrangian {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    Subsingleton (A.orthogonalQuotient H) ↔ A.IsLagrangian H := by
  rw [← A.card_orthogonalQuotient_eq_one_iff_isLagrangian hH, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, And.left⟩

/-! ## Transport along isometries -/

namespace Isometry

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}

/-- An isometry maps the part of {lean}`H` in $`H\bot` onto the part of its image in the
corresponding orthogonal complement. -/
private theorem map_toIntSubmodule_addSubgroupOf_orthogonalComplement
    (f : Isometry A B) (H : AddSubgroup A) :
    (H.addSubgroupOf (A.orthogonalComplement H)).toIntSubmodule.map
        ((f.orthogonalComplementEquiv H).toIntLinearEquiv :
          A.orthogonalComplement H →ₗ[ℤ]
            B.orthogonalComplement (H.map f.toAddEquiv)) =
      ((H.map f.toAddEquiv).addSubgroupOf
        (B.orthogonalComplement (H.map f.toAddEquiv))).toIntSubmodule := by
  ext y
  rw [Submodule.mem_map_equiv]
  -- `mem_map_equiv` exposes membership in the underlying `ℤ`-submodules; normalize those
  -- coercions to the corresponding `AddSubgroup.addSubgroupOf` memberships so its public lemma
  -- and the representative formula for `orthogonalComplementEquiv` can be used.
  change (f.orthogonalComplementEquiv H).symm y ∈
      H.addSubgroupOf (A.orthogonalComplement H) ↔
    y ∈ (H.map f.toAddEquiv).addSubgroupOf
      (B.orthogonalComplement (H.map f.toAddEquiv))
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf,
    Isometry.coe_orthogonalComplementEquiv_symm_apply f H, ← Isometry.coe_toAddEquiv (f := f.symm),
    Isometry.symm_toAddEquiv]
  exact (AddSubgroup.mem_map_equiv (f := f.toAddEquiv) (K := H) (x := (y : B))).symm

/-- The additive equivalence of orthogonal quotients when the target subgroup is exactly the
image. -/
private noncomputable def orthogonalQuotientAddEquiv (f : Isometry A B) (H : AddSubgroup A) :
    A.orthogonalQuotient H ≃+ B.orthogonalQuotient (H.map f.toAddEquiv) :=
  (Submodule.Quotient.equiv _ _
    (f.orthogonalComplementEquiv H).toIntLinearEquiv
    (map_toIntSubmodule_addSubgroupOf_orthogonalComplement f H)).toAddEquiv

/-- The image-subgroup additive equivalence sends the class of $`x \in H\bot` to the class of
{lean}`f x`. -/
@[simp]
private theorem orthogonalQuotientAddEquiv_orthogonalQuotientMk (f : Isometry A B)
    (H : AddSubgroup A) (x : A.orthogonalComplement H) :
    f.orthogonalQuotientAddEquiv H (A.orthogonalQuotientMk H x) =
      B.orthogonalQuotientMk (H.map f.toAddEquiv)
        (f.orthogonalComplementEquiv H x) := by
  rw [orthogonalQuotientMk_apply, orthogonalQuotientMk_apply]
  -- After replacing the packaged quotient constructors by `Submodule.Quotient.mk`, expose the
  -- underlying quotient equivalence so Mathlib's `equiv_apply` and `mapQ_apply` lemmas match.
  change (Submodule.Quotient.equiv _ _
      (f.orthogonalComplementEquiv H).toIntLinearEquiv
      (map_toIntSubmodule_addSubgroupOf_orthogonalComplement f H))
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1

/-- The isometry of orthogonal quotients when the target subgroup is exactly the image. -/
private noncomputable def orthogonalQuotientMap (f : Isometry A B) (H : AddSubgroup A) :
    Isometry (A.orthogonalQuotient H) (B.orthogonalQuotient (H.map f.toAddEquiv)) where
  toAddEquiv := f.orthogonalQuotientAddEquiv H
  map_pairing' q r := by
    induction q using orthogonalQuotient_induction_on with
    | mk x =>
      induction r using orthogonalQuotient_induction_on with
      | mk y =>
        simp only [orthogonalQuotientAddEquiv_orthogonalQuotientMk, orthogonalQuotient_pairing_mk,
          Isometry.coe_orthogonalComplementEquiv_apply, f.map_pairing]

/-- The image-subgroup transport sends the class of $`x \in H\bot` to the class of {lean}`f x`. -/
@[simp]
private theorem orthogonalQuotientMap_orthogonalQuotientMk (f : Isometry A B)
    (H : AddSubgroup A) (x : A.orthogonalComplement H) :
    f.orthogonalQuotientMap H (A.orthogonalQuotientMk H x) =
      B.orthogonalQuotientMk (H.map f.toAddEquiv)
        (f.orthogonalComplementEquiv H x) := by
  rw [orthogonalQuotientMap]
  exact orthogonalQuotientAddEquiv_orthogonalQuotientMk f H x

/-- *Transport of an orthogonal quotient along an isometry.* An isometry $`f : A \cong B` carrying
{lean}`H` onto {lean}`K` induces an isometry $`H\bot / (H \cap H\bot) \cong K\bot / (K \cap K\bot)`.
-/
noncomputable def orthogonalQuotientEquiv (f : Isometry A B) {H : AddSubgroup A}
    {K : AddSubgroup B} (h : H.map f.toAddEquiv = K) :
    Isometry (A.orthogonalQuotient H) (B.orthogonalQuotient K) :=
  (f.orthogonalQuotientMap H).trans (B.orthogonalQuotientCongr h)

/-- *The representative formula for a transported orthogonal quotient.* The transported
isometry sends the class of $`x \in H\bot` to the class of $`f x \in K\bot`. -/
@[simp]
theorem orthogonalQuotientEquiv_orthogonalQuotientMk (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (h : H.map f.toAddEquiv = K)
    (x : A.orthogonalComplement H) :
    f.orthogonalQuotientEquiv h (A.orthogonalQuotientMk H x) =
      B.orthogonalQuotientMk K
        ⟨f (x : A), Isometry.map_mem_orthogonalComplement_of_map_eq f h x.property⟩ := by
  rw [orthogonalQuotientEquiv, trans_apply, orthogonalQuotientMap_orthogonalQuotientMk,
    B.orthogonalQuotientCongr_orthogonalQuotientMk]
  apply congrArg (B.orthogonalQuotientMk K)
  exact Subtype.ext (Isometry.coe_orthogonalComplementEquiv_apply f H x)

/-- *The inverse representative formula for a transported orthogonal quotient.* The inverse
transport sends the class of $`y \in K\bot` to the class of $`f^{-1} y \in H\bot`. -/
@[simp]
theorem orthogonalQuotientEquiv_symm_orthogonalQuotientMk (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (h : H.map f.toAddEquiv = K)
    (y : B.orthogonalComplement K) :
    (f.orthogonalQuotientEquiv h).symm (B.orthogonalQuotientMk K y) =
      A.orthogonalQuotientMk H
        ⟨f.symm (y : B), by
          rw [A.mem_orthogonalComplement_iff]
          intro x hx
          rw [← f.map_pairing, f.apply_symm_apply]
          exact (B.mem_orthogonalComplement_iff K (y : B)).mp y.property (f x)
            (h ▸ ⟨x, hx, rfl⟩)⟩ := by
  conv_rhs => rw [← (f.orthogonalQuotientEquiv h).symm_apply_apply (A.orthogonalQuotientMk H _),
    orthogonalQuotientEquiv_orthogonalQuotientMk]
  exact congrArg _ (congrArg _ (Subtype.ext (f.apply_symm_apply (y : B))).symm)

end Isometry

end TauCeti.FiniteBilinearModule
