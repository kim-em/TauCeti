/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
public import TauCeti.RingTheory.Norm.CharP

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
import TauCeti.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates on the Weil restriction of the multiplicative group

Let $`B` be a commutative $`A`-algebra with a finite basis $`b`. A point of
$`\operatorname{Res}_{B/A} \mathbb{G}_m` over a commutative $`A`-algebra $`R` is a unit
$`\sum_i b_i \otimes x_i` of $`B \otimes_{A} R`
({name}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`). An element of
$`B \otimes_{A} R` is a unit exactly when its norm over $`R` is ({name}`Algebra.isUnit_norm_iff`),
and this norm is the norm form $`N = \operatorname{Norm}(\sum_i X_i \otimes b_i) \in A[X]` of $`B`
evaluated at the coordinates $`x`. Hence $`\operatorname{Res}_{B/A} \mathbb{G}_m` is the open
complement of the hypersurface $`N = 0` in the affine space of $`B`:

```
Res_{B/A} 𝔾ₘ ≅ Spec A[X][1 / N],
```

where $`A[X]` is the polynomial ring on the coordinates $`X_i`. The isomorphism sends the $`i`-th
coefficient of the universal point to $`X_i`, and the norm morphism
$`\operatorname{Res}_{B/A} \mathbb{G}_m \to \mathbb{G}_m` becomes $`N` in these coordinates.

Let $`k` be a field of characteristic $`p` and $`B` an algebra with power basis
$`1, \alpha, \ldots, \alpha^{p - 1}` such that $`\alpha^p = a \in k`, for instance the purely
inseparable extension $`K = k(a^{1 / p})` when $`a` is not a $`p`-th power. Then the norm form is
the diagonal form $`N = \sum_i a^i X_i^p` ({name}`PowerBasis.norm_sum_X_tmul_gen_pow`), so

```
Res_{K/k} 𝔾ₘ ≅ Spec k[X₀, …, X_{p-1}][1 / ∑ᵢ aⁱ Xᵢ ^ p],
```

and the points over $`R` are the tuples $`x` for which $`\sum_i a^i x_i^p` is a unit of $`R`.
Moreover the $`p`-th power of every point is the image of its norm under the diagonal
$`\mathbb{G}_m \to \operatorname{Res}_{K/k} \mathbb{G}_m`: the $`p`-th power endomorphism of
$`\operatorname{Res}_{K/k} \mathbb{G}_m` factors through the norm to $`\mathbb{G}_m`. The statements
allow any exponential characteristic $`p`; in characteristic zero they concern only $`B = k`.

## Main declarations

In the namespace {name}`TauCeti.Algebra.WeilRestriction`:

* {forward (full := TauCeti.Algebra.WeilRestriction.isUnit_sum_tmul_iff)}`isUnit_sum_tmul_iff`:
  $`\sum_i b_i \otimes x_i` is a unit exactly when $`N(x)` is.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupUnitEquiv)}`multiplicativeGroupUnitEquiv`:
  the coordinate algebra of the Weil restriction is the unit-group localization at the generic norm.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv)}`multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv`:
  this isomorphism preserves the unit classified by a point.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquiv)}`multiplicativeGroupAlgEquiv`:
  *$`\operatorname{Res}_{B/A} \mathbb{G}_m \cong \operatorname{Spec} A[X][1 / N]`*, for every
  localization of $`A[X]` away from the norm form $`N`.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv)}`multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv`:
  the point attached to a homomorphism $`g` out of $`A[X][1 / N]` is the unit
  $`\sum_i b_i \otimes g(X_i)`.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquiv_universalCoefficient)}`multiplicativeGroupAlgEquiv_universalCoefficient`:
  the $`i`-th coefficient of the universal point is sent to $`X_i`.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquiv_normHom)}`multiplicativeGroupAlgEquiv_normHom`:
  the norm morphism $`\operatorname{Res}_{B/A} \mathbb{G}_m \to \mathbb{G}_m` is the norm form in
  these coordinates.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquivOfPowerBasis)}`multiplicativeGroupAlgEquivOfPowerBasis`:
  *$`\operatorname{Res}_{K/k} \mathbb{G}_m \cong \operatorname{Spec} k[X][1 / \sum_i a^i X_i^p]`*
  for $`K = k(a^{1 / p})`, characterized by
  {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquivOfPowerBasis)}`multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquivOfPowerBasis`,
  {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient)}`multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient`
  and
  {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquivOfPowerBasis_symm_algebraMap_X)}`multiplicativeGroupAlgEquivOfPowerBasis_symm_algebraMap_X`.
* {forward (full := TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquivOfPowerBasis_normHom)}`multiplicativeGroupAlgEquivOfPowerBasis_normHom`:
  in these coordinates the norm morphism is $`\sum_i a^i X_i^p`.

In the namespace {name}`PowerBasis`:

* {forward (full := PowerBasis.isUnit_sum_gen_pow_tmul_iff)}`isUnit_sum_gen_pow_tmul_iff`: for
  $`\alpha^p = a` in characteristic $`p`, $`\sum_i \alpha^i \otimes x_i` is a unit exactly when
  $`\sum_i a^i x_i^p` is.
* {forward (full := PowerBasis.pow_char_eq_unitsMap_norm)}`pow_char_eq_unitsMap_norm`: in this
  situation the $`p`-th power of a point is the diagonal image of its norm.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, 2nd ed. (2015), §1.1 and §A.5.
* J. S. Milne, _Algebraic Groups_ (2017), §2.i.
-/

public section

open MvPolynomial WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section UnitGroup

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] [Finite ι] (b : Module.Basis ι A B)

open TauCeti.UnitGroup

private noncomputable def coordinatePoints (R : Type*) [CommRing R] [Algebra A R] :
    (WeilRestriction A B B[T;T⁻¹] →ₐ[A] R) ≃ (CoordinateRing b →ₐ[A] R) :=
  (WithConv.equiv _).symm.trans
    ((multiplicativeGroupPoints A B R).toEquiv.trans (pointsEquiv b R).symm)

private theorem pointsEquiv_coordinatePoints {R : Type*} [CommRing R] [Algebra A R]
    (f : WeilRestriction A B B[T;T⁻¹] →ₐ[A] R) :
    pointsEquiv b R (coordinatePoints b R f) = multiplicativeGroupPoints A B R (toConv f) := by
  rw [coordinatePoints, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    WithConv.symm_equiv_apply]
  exact congrFun (MulEquiv.coe_toEquiv (multiplicativeGroupPoints A B R)) (toConv f)

private theorem coordinatePoints_comp {R S : Type*} [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (g : R →ₐ[A] S) (f : WeilRestriction A B B[T;T⁻¹] →ₐ[A] R) :
    coordinatePoints b S (g.comp f) = g.comp (coordinatePoints b R f) := by
  apply (pointsEquiv b S).injective
  rw [pointsEquiv_coordinatePoints, pointsEquiv_comp, pointsEquiv_coordinatePoints]
  exact multiplicativeGroupPoints_naturality g (toConv f)

private noncomputable def coordinateHom :
    WeilRestriction A B B[T;T⁻¹] →ₐ[A] CoordinateRing b :=
  (coordinatePoints b _).symm (AlgHom.id _ _)

private noncomputable def coordinateInv :
    CoordinateRing b →ₐ[A] WeilRestriction A B B[T;T⁻¹] :=
  coordinatePoints b _ (AlgHom.id _ _)

/-- The coordinate algebra of $`\operatorname{Res}_{B/A} \mathbb{G}_m` is isomorphic as an
{lean}`A`-algebra to the coordinate ring $`A[X][1 / N]` of the unit group in the basis {lean}`b`,
where $`N` is its norm form. -/
noncomputable def multiplicativeGroupUnitEquiv :
    WeilRestriction A B B[T;T⁻¹] ≃ₐ[A] CoordinateRing b := by
  refine AlgEquiv.ofAlgHom (coordinateHom b) (coordinateInv b) ?_ ?_
  · rw [coordinateInv, ← coordinatePoints_comp, AlgHom.comp_id, coordinateHom,
      Equiv.apply_symm_apply]
  · apply (coordinatePoints b _).injective
    rw [coordinatePoints_comp, coordinateHom, Equiv.apply_symm_apply, AlgHom.comp_id, coordinateInv]

private theorem multiplicativeGroupUnitEquiv_toAlgHom :
    (multiplicativeGroupUnitEquiv b).toAlgHom =
      (coordinatePoints b _).symm (AlgHom.id _ _) := by
  rw [multiplicativeGroupUnitEquiv, AlgEquiv.toAlgHom_ofAlgHom, coordinateHom]

/-- Pullback along the coordinate comparison preserves the unit classified by a point. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv
    {R : Type*} [CommRing R] [Algebra A R] (f : CoordinateRing b →ₐ[A] R) :
    multiplicativeGroupPoints A B R
      (toConv (f.comp (multiplicativeGroupUnitEquiv b).toAlgHom)) = pointsEquiv b R f := by
  rw [← pointsEquiv_coordinatePoints b, coordinatePoints_comp,
    multiplicativeGroupUnitEquiv_toAlgHom, Equiv.apply_symm_apply, AlgHom.comp_id]

end UnitGroup

section Coordinates

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B]
  [Module.Finite A B] {ι : Type*} [Fintype ι] (b : Module.Basis ι A B)

variable {A B}

variable (A B) in
/-- *The points of $`\operatorname{Res}_{B/A} \mathbb{G}_m` in coordinates.* For a commutative
{lean}`A`-algebra {lean}`R`, the element $`\sum_j b_j \otimes x_j` of $`B \otimes_{A} R` is a unit
exactly when the norm form $`N = \operatorname{Norm}(\sum_i X_i \otimes b_i)` of {lean}`B` in the
basis {lean}`b` takes a unit value $`N(x)` of {lean}`R`. -/
theorem isUnit_sum_tmul_iff {R : Type*} [CommRing R] [Algebra A R] (x : ι → R) :
    IsUnit (∑ j, b j ⊗ₜ[A] x j) ↔ IsUnit (aeval x
      (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i))) := by
  rw [← b.norm_sum_tmul_eq_aeval, Algebra.isUnit_norm_iff]
  exact ⟨fun h ↦ by simpa using h.map (Algebra.TensorProduct.comm A B R),
    fun h ↦ by simpa using h.map (Algebra.TensorProduct.comm A R B)⟩

variable (L : Type*) [CommRing L] [Algebra A L] [Algebra (MvPolynomial ι A) L]
  [IsScalarTower A (MvPolynomial ι A) L]
  [IsLocalization.Away
    (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i)) L]

omit [Module.Free A B] [Module.Finite A B] [Algebra A L] [IsScalarTower A (MvPolynomial ι A) L] in
private theorem normForm_isLocalizationAway : IsLocalization.Away b.normForm L := by
  rw [b.normForm_def]
  infer_instance

variable (A B)

/-- *The Weil restriction of $`\mathbb{G}_m` in coordinates.* For a commutative {lean}`A`-algebra
{lean}`B` with a finite basis {lean}`b`, $`\operatorname{Res}_{B/A} \mathbb{G}_m` is the open
subscheme $`\operatorname{Spec} A[X][1 / N]` of the affine space of {lean}`B`, where
$`N = \operatorname{Norm}(\sum_i X_i \otimes b_i)` is the norm form of {lean}`B` in the basis
{lean}`b`. Here {lean}`L` is any localization of $`A[X]` away from $`N`. The isomorphism sends the
$`i`-th universal coefficient of the universal point to $`X_i`
({forward}`multiplicativeGroupAlgEquiv_universalCoefficient`). -/
noncomputable def multiplicativeGroupAlgEquiv : WeilRestriction A B B[T;T⁻¹] ≃ₐ[A] L := by
  letI := normForm_isLocalizationAway b L
  exact (multiplicativeGroupUnitEquiv b).trans
    ((IsLocalization.algEquiv (Submonoid.powers b.normForm)
        (UnitGroup.CoordinateRing b) L).restrictScalars A)

private theorem multiplicativeGroupAlgEquiv_toAlgHom :
    let := normForm_isLocalizationAway b L
    (multiplicativeGroupAlgEquiv A B b L).toAlgHom =
      ((IsLocalization.algEquiv (Submonoid.powers b.normForm)
        (UnitGroup.CoordinateRing b) L).restrictScalars A).toAlgHom.comp
        (multiplicativeGroupUnitEquiv b).toAlgHom := by
  rw [multiplicativeGroupAlgEquiv]
  apply AlgHom.ext
  intro x
  simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply, AlgHom.comp_apply]

/-- The point of $`\operatorname{Res}_{B/A} \mathbb{G}_m` over $`A[X][1 / N]` classified by
{name}`multiplicativeGroupAlgEquiv` is the unit $`\sum_i b_i \otimes X_i`. -/
theorem multiplicativeGroupPoints_multiplicativeGroupAlgEquiv :
    (multiplicativeGroupPoints A B L (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom) :
      B ⊗[A] L) = ∑ i, b i ⊗ₜ[A] algebraMap (MvPolynomial ι A) L (X i) := by
  let := normForm_isLocalizationAway b L
  let e := IsLocalization.algEquiv (Submonoid.powers b.normForm) (UnitGroup.CoordinateRing b) L
  rw [multiplicativeGroupAlgEquiv_toAlgHom]
  refine (congrArg Units.val (multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv b
    (e.restrictScalars A).toAlgHom)).trans ?_
  simp only [UnitGroup.coe_pointsEquiv, AlgEquiv.toAlgHom_apply, AlgEquiv.restrictScalars_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ b i ⊗ₜ[A] x) (e.commutes (X i))

/-- The point of $`\operatorname{Res}_{B/A} \mathbb{G}_m` attached to an {lean}`A`-algebra map
$`g` from $`A[X][1 / N]` to $`R` is the unit $`\sum_i b_i \otimes g(X_i)` of $`B \otimes_{A} R`. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv {R : Type*} [CommRing R]
    [Algebra A R] (g : L →ₐ[A] R) :
    (multiplicativeGroupPoints A B R
        (toConv (g.comp (multiplicativeGroupAlgEquiv A B b L).toAlgHom)) : B ⊗[A] R) =
      ∑ i, b i ⊗ₜ[A] g (algebraMap (MvPolynomial ι A) L (X i)) := by
  have h := multiplicativeGroupPoints_naturality g
    (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom)
  rw [ofConv_toConv] at h
  rw [h, Units.coe_map, MonoidHom.coe_ofClass,
    multiplicativeGroupPoints_multiplicativeGroupAlgEquiv]
  simp

/-- The inverse of {name}`multiplicativeGroupAlgEquiv` sends the variable $`X_i` to the {lean}`i`-th
universal coefficient of the universal point. -/
@[simp]
theorem multiplicativeGroupAlgEquiv_symm_algebraMap_X (i : ι) :
    (multiplicativeGroupAlgEquiv A B b L).symm (algebraMap (MvPolynomial ι A) L (X i)) =
      universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) := by
  apply (multiplicativeGroupAlgEquiv A B b L).injective
  rw [AlgEquiv.apply_symm_apply]
  symm
  rw [← AlgEquiv.toAlgHom_apply, map_universalCoefficient, ← multiplicativeGroupPoints_apply,
    multiplicativeGroupPoints_multiplicativeGroupAlgEquiv, map_sum]
  simpa only [TensorProduct.comm_tmul] using b.tensorComponent_coord_sum_tmul _ i

/-- {name}`multiplicativeGroupAlgEquiv` sends the {lean}`i`-th universal coefficient of the
universal point to the variable $`X_i`. -/
@[simp]
theorem multiplicativeGroupAlgEquiv_universalCoefficient (i : ι) :
    multiplicativeGroupAlgEquiv A B b L
        (universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹])) =
      algebraMap (MvPolynomial ι A) L (X i) := by
  rw [← multiplicativeGroupAlgEquiv_symm_algebraMap_X A B b L, AlgEquiv.apply_symm_apply]

/-- *The norm morphism in coordinates.* Under {name}`multiplicativeGroupAlgEquiv`, the norm morphism
$`\operatorname{Res}_{B/A} \mathbb{G}_m \to \mathbb{G}_m` sends the coordinate $`T` of
$`\mathbb{G}_m` to the norm form $`N = \operatorname{Norm}(\sum_i X_i \otimes b_i)`. -/
theorem multiplicativeGroupAlgEquiv_normHom :
    multiplicativeGroupAlgEquiv A B b L (NormTorus.normHom A B (LaurentPolynomial.T 1)) =
      algebraMap (MvPolynomial ι A) L
        (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i)) := by
  -- on points, the norm morphism composed with the coordinate isomorphism is the norm of
  -- `∑ᵢ bᵢ ⊗ Xᵢ`, which is the norm form evaluated at the variables
  have h := congrArg Units.val (NormTorus.pointsMulEquiv_comp_normHom (R := L)
    (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom))
  rw [NormTorus.coe_norm, multiplicativeGroupPoints_multiplicativeGroupAlgEquiv, map_sum] at h
  simp only [MultiplicativeGroup.pointsMulEquiv_apply, laurentEvalEquiv_symm_apply,
    AlgHom.comp_apply, Algebra.TensorProduct.comm_tmul] at h
  refine h.trans ?_
  rw [b.norm_sum_tmul_eq_aeval]
  have : (aeval fun i ↦ algebraMap (MvPolynomial ι A) L (X i)) =
      IsScalarTower.toAlgHom A (MvPolynomial ι A) L := MvPolynomial.algHom_ext fun i ↦ by simp
  rw [this, IsScalarTower.coe_toAlgHom']

end Coordinates

section PowerBasis

variable (k B : Type*) [Field k] [CommRing B] [Algebra k B] (pb : PowerBasis k B)
  {p : ℕ} [ExpChar k p] {a : k}

/-- The localization away from $`\sum_i a^i X_i^p` is a localization away from the norm form. -/
private theorem isLocalizationAway_norm_of_powerBasis (hdim : pb.dim = p)
    (hgen : pb.gen ^ p = algebraMap k B a) (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (Fin pb.dim) k) L]
    [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p)
      L] :
    IsLocalization.Away (Algebra.norm (MvPolynomial (Fin pb.dim) k)
      (∑ i, (X i : MvPolynomial (Fin pb.dim) k) ⊗ₜ[k] pb.basis i)) L := by
  simp only [pb.coe_basis]
  rwa [pb.norm_sum_X_tmul_gen_pow hdim hgen]

/-- *$`\operatorname{Res}_{K/k} \mathbb{G}_m` in coordinates for $`K = k(a^{1 / p})`.* If
$`\alpha^p = a` for the generator $`\alpha` of a power basis of rank {lean}`p` over a field
{lean}`k` of exponential characteristic {lean}`p`, then
$`\operatorname{Res}_{B/k} \mathbb{G}_m \cong \operatorname{Spec} k[X_0, \ldots, X_{p-1}][1 / \sum_i a^i X_i^p]`.
Here {lean}`L` is any localization of the polynomial ring away from $`\sum_i a^i X_i^p`; the
variable $`X_i` is the coordinate of $`\alpha^i`
({forward}`multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient`). -/
noncomputable def multiplicativeGroupAlgEquivOfPowerBasis [Module.Finite k B] (hdim : pb.dim = p)
    (hgen : pb.gen ^ p = algebraMap k B a)
    (L : Type*) [CommRing L] [Algebra k L] [Algebra (MvPolynomial (Fin pb.dim) k) L]
    [IsScalarTower k (MvPolynomial (Fin pb.dim) k) L]
    [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p)
      L] :
    WeilRestriction k B B[T;T⁻¹] ≃ₐ[k] L :=
  have : Module.Free k B := .of_basis pb.basis
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv k B pb.basis L

variable [Module.Finite k B] (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
  (L : Type*) [CommRing L] [Algebra k L] [Algebra (MvPolynomial (Fin pb.dim) k) L]
  [IsScalarTower k (MvPolynomial (Fin pb.dim) k) L]
  [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p) L]

/-- The point of $`\operatorname{Res}_{B/k} \mathbb{G}_m` attached to an algebra map
{lean}`g : L →ₐ[k] R` out of $`k[X][1 / \sum_i a^i X_i^p]` is the unit
$`\sum_i \alpha^i \otimes g(X_i)` of $`B \otimes_{k} R`. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquivOfPowerBasis {R : Type*}
    [CommRing R] [Algebra k R] (g : L →ₐ[k] R) :
    (multiplicativeGroupPoints k B R
        (toConv (g.comp (multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L).toAlgHom)) :
        B ⊗[k] R) =
      ∑ i : Fin pb.dim,
        (pb.gen ^ (i : ℕ)) ⊗ₜ[k] g (algebraMap (MvPolynomial (Fin pb.dim) k) L (X i)) := by
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  have h := multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv k B pb.basis L g
  simp only [pb.coe_basis] at h
  exact h

/-- The inverse of {name}`multiplicativeGroupAlgEquivOfPowerBasis` sends the variable $`X_i` to the
coefficient of $`\alpha^i` in the universal point. -/
@[simp]
theorem multiplicativeGroupAlgEquivOfPowerBasis_symm_algebraMap_X (i : Fin pb.dim) :
    (multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L).symm
        (algebraMap (MvPolynomial (Fin pb.dim) k) L (X i)) =
      universalCoefficient (pb.basis.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) :=
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv_symm_algebraMap_X k B pb.basis L i

/-- {name}`multiplicativeGroupAlgEquivOfPowerBasis` sends the coefficient of $`\alpha^i` in the
universal point to the variable $`X_i`. -/
@[simp]
theorem multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient (i : Fin pb.dim) :
    multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L
        (universalCoefficient (pb.basis.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹])) =
      algebraMap (MvPolynomial (Fin pb.dim) k) L (X i) :=
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv_universalCoefficient k B pb.basis L i

/-- *The norm morphism in coordinates for $`K = k(a^{1 / p})`.* Under
{name}`multiplicativeGroupAlgEquivOfPowerBasis`, the norm morphism
$`\operatorname{Res}_{B/k} \mathbb{G}_m \to \mathbb{G}_m` sends the coordinate $`T` of
$`\mathbb{G}_m` to $`\sum_i a^i X_i^p`. -/
theorem multiplicativeGroupAlgEquivOfPowerBasis_normHom :
    multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L
        (NormTorus.normHom k B (LaurentPolynomial.T 1)) =
      algebraMap (MvPolynomial (Fin pb.dim) k) L
        (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p) := by
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  have h := multiplicativeGroupAlgEquiv_normHom k B pb.basis L
  simp only [pb.coe_basis] at h
  rwa [pb.norm_sum_X_tmul_gen_pow hdim hgen] at h

end PowerBasis

end TauCeti.Algebra.WeilRestriction

namespace PowerBasis

open TauCeti.Algebra.WeilRestriction

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] (pb : PowerBasis k B)
  {p : ℕ} [ExpChar k p] {a : k}

/-- *The points of $`\operatorname{Res}_{K/k} \mathbb{G}_m` for $`K = k(a^{1 / p})`.* If
$`\alpha^p = a` for the generator $`\alpha` of a power basis of rank {lean}`p` over a field of
exponential characteristic {lean}`p`, then over every commutative {lean}`k`-algebra {lean}`R` the
element $`\sum_i \alpha^i \otimes x_i` of $`B \otimes_{k} R` is a unit exactly when
$`\sum_i a^i x_i^p` is a unit of {lean}`R`. -/
theorem isUnit_sum_gen_pow_tmul_iff (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
    {R : Type*} [CommRing R] [Algebra k R] (x : Fin pb.dim → R) :
    IsUnit (∑ i : Fin pb.dim, (pb.gen ^ (i : ℕ)) ⊗ₜ[k] x i) ↔
      IsUnit (∑ i : Fin pb.dim, a ^ (i : ℕ) • x i ^ p) := by
  have : Module.Free k B := .of_basis pb.basis
  have : Module.Finite k B := .of_basis pb.basis
  have h := isUnit_sum_tmul_iff k B pb.basis x
  simp only [pb.coe_basis] at h
  rw [h, pb.norm_sum_X_tmul_gen_pow hdim hgen]
  simp

/-- *The {lean}`p`-th power factors through the norm.* If $`\alpha^p = a` for the generator
$`\alpha` of a power basis of rank {lean}`p` over a field of exponential characteristic {lean}`p`,
then the {lean}`p`-th power of every point {lean}`u` of $`\operatorname{Res}_{B/k} \mathbb{G}_m`
over a commutative {lean}`k`-algebra {lean}`R` is the image $`1 \otimes \operatorname{Nm}(u)` of its
norm under the diagonal $`\mathbb{G}_m \to \operatorname{Res}_{B/k} \mathbb{G}_m`. -/
theorem pow_char_eq_unitsMap_norm (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
    {R : Type*} [CommRing R] [Algebra k R] (u : (B ⊗[k] R)ˣ) :
    u ^ p = Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R)
      (TauCeti.NormTorus.norm k B R u) := by
  have : Module.Free k B := .of_basis pb.basis
  have : Module.Finite k B := .of_basis pb.basis
  ext
  apply (Algebra.TensorProduct.comm k B R).injective
  -- in `R ⊗[k] B` the `p`-th power is the norm, viewed as a scalar
  simp [pb.pow_char_eq_algebraMap_norm hdim hgen, TauCeti.NormTorus.coe_norm]

end PowerBasis
