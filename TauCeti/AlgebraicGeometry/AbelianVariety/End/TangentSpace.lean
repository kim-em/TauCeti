/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.TangentSpace
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.Dimension.DivisionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of endomorphisms on the tangent space

An endomorphism of an abelian variety $`A` over a field $`K` acts on the tangent space $`T_0A` at
the identity through its differential. Since the differential is additive
({name (full := TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_mul)}`AbelianVariety.tangentSpaceMap_mul`)
and turns composition into composition, this is a ring homomorphism from $`\operatorname{End} A` to
the $`K`-linear endomorphisms $`\operatorname{End}_K(T_0A)` of $`T_0A`, which extends $`K`-linearly
to the algebra $`K \otimes_{\mathbb{Z}} \operatorname{End} A` of endomorphisms with coefficients in
$`K`. For $`K = \mathbb{Q}` that algebra is the rational endomorphism algebra
$`\operatorname{End}^0 A = \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{End} A`, so endomorphisms
up to isogeny act on $`T_0A`. More generally, homomorphisms $`A \longrightarrow B` with coefficients
in $`K` act as $`K`-linear maps $`T_0A \to T_0B`, compatibly with composition, so that intertwining
relations between them can be read on tangent spaces.

Consequently $`T_0A` is a module over every division $`K`-algebra $`D` acting unitally through
$`K \otimes_{\mathbb{Z}} \operatorname{End} A`, and the tower law shows that the $`K`-dimension of
$`D` divides the dimension of $`T_0A`, which is the dimension of $`A`
({name (full := TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim)}`AbelianVariety.finrank_tangentSpace_eq_dim`);
the linear algebra is {name}`AlgHom.finrank_dvd_finrank`. Over $`\mathbb{Q}` this says that the
degree of a division algebra acting on $`A` up to isogeny divides $`\dim A`. In characteristic $`p`
the rational algebra $`\operatorname{End}^0 A` cannot act on the nonzero $`K`-vector space $`T_0A`,
since $`p` is zero there, and the statement concerns $`K \otimes_{\mathbb{Z}} \operatorname{End} A`
instead.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.tangentSpaceMap_mulBy)}`AbelianVariety.tangentSpaceMap_mulBy`:
  $`[n]` acts on the tangent space as $`n`.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.tangentSpaceRingHom)}`AbelianVariety.End.tangentSpaceRingHom`:
  the ring homomorphism from $`\operatorname{End} A` to the $`K`-linear endomorphisms
  $`\operatorname{End}_K(T_0A)` of $`T_0A`.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.tangentSpaceAlgHom)}`AbelianVariety.End.tangentSpaceAlgHom`:
  its $`K`-linear extension (a $`K`-algebra homomorphism from
  $`K \otimes_{\mathbb{Z}} \operatorname{End} A` to $`\operatorname{End}_K(T_0A)`).
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.CoefficientHom.tangentSpaceMap)}`AbelianVariety.CoefficientHom.tangentSpaceMap`:
  the $`K`-linear extension (a $`K`-linear map from $`\operatorname{CoefficientHom}(K, A, B)` to the
  $`K`-linear maps $`T_0A \to T_0B`) of the differential, which turns composition into composition
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.CoefficientHom.tangentSpaceMap_comp)}`AbelianVariety.CoefficientHom.tangentSpaceMap_comp`)
  and agrees with
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.End.tangentSpaceAlgHom)}`AbelianVariety.End.tangentSpaceAlgHom`
  on endomorphisms.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.finrank_dvd_finrank_tangentSpace)}`AbelianVariety.finrank_dvd_finrank_tangentSpace`:
  if a division $`K`-algebra $`D` maps unitally to $`K \otimes_{\mathbb{Z}} \operatorname{End} A`,
  then $`\dim_K D` divides $`\dim_K T_0A`.

## References

* K. A. Ribet, _Abelian varieties over ℚ and modular forms_, §2.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

/-- Multiplication by {lean}`n` acts on the tangent space at the identity as multiplication by
{lean}`n`. -/
@[simp]
lemma tangentSpaceMap_mulBy (A : AbelianVariety K) (n : ℤ) :
    tangentSpaceMap (mulBy A n) = n • LinearMap.id := by
  rw [mulBy_eq_zpow, tangentSpaceMap_zpow, tangentSpaceMap_id]

/-- Multiplication by {lean}`n` sends a tangent vector {lean}`v` at the identity to $`n \cdot v`. -/
lemma tangentSpaceMap_mulBy_apply (A : AbelianVariety K) (n : ℤ) (v : A.TangentSpace) :
    tangentSpaceMap (mulBy A n) v = n • v := by
  rw [tangentSpaceMap_mulBy, LinearMap.smul_apply, LinearMap.id_apply]

namespace End

/-- The endomorphism ring of an abelian variety acts on its tangent space at the identity: an
endomorphism acts through its differential. -/
noncomputable def tangentSpaceRingHom (A : AbelianVariety K) :
    End A →+* Module.End K A.TangentSpace where
  toFun x := tangentSpaceMap (toHom x)
  map_one' := by rw [toHom_one, tangentSpaceMap_id, Module.End.one_eq_id]
  map_mul' x y := by rw [toHom_mul, tangentSpaceMap_comp, Module.End.mul_eq_comp]
  map_zero' := by rw [toHom_zero, tangentSpaceMap_one]
  map_add' x y := by rw [toHom_add, tangentSpaceMap_mul]

/-- An endomorphism acts on the tangent space through its differential. -/
@[simp]
lemma tangentSpaceRingHom_apply (A : AbelianVariety K) (x : End A) :
    tangentSpaceRingHom A x = tangentSpaceMap (toHom x) :=
  (rfl)

/-- The {lean}`K`-linear extension of the action of the endomorphism ring on the tangent space to
the endomorphisms with coefficients in {lean}`K`. For $`K = \mathbb{Q}` this is the action of the
rational endomorphism algebra {lean}`End0 A = ℚ ⊗[ℤ] End A`. -/
noncomputable def tangentSpaceAlgHom (A : AbelianVariety K) :
    K ⊗[ℤ] End A →ₐ[K] Module.End K A.TangentSpace :=
  AlgHom.liftEquiv ℤ K (End A) (Module.End K A.TangentSpace)
    (tangentSpaceRingHom A).toIntAlgHom

/-- The pure tensor $`k \otimes x` acts on the tangent space as {lean}`k` times the differential of
{lean}`x`. -/
@[simp]
lemma tangentSpaceAlgHom_tmul (A : AbelianVariety K) (k : K) (x : End A) :
    tangentSpaceAlgHom A (k ⊗ₜ x) = k • tangentSpaceMap (toHom x) :=
  AlgHom.liftEquiv_tmul _ k x

end End

namespace CoefficientHom

open scoped Hom

variable {A B C : AbelianVariety K}

/-- A homomorphism with coefficients in {lean}`K` acts on the tangent spaces at the identity through
the {lean}`K`-linear extension of the differential. -/
noncomputable def tangentSpaceMap :
    CoefficientHom K A B →ₗ[K] A.TangentSpace →ₗ[K] B.TangentSpace :=
  (tangentSpaceMapAddHom A B).toIntLinearMap.liftBaseChange K

/-- The pure tensor $`k \otimes f` acts on tangent spaces as {lean}`k` times the differential of
{lean}`f`. -/
@[simp]
lemma tangentSpaceMap_tmul (k : K) (f : A ⟶ B) :
    tangentSpaceMap (k ⊗ₜ[ℤ] Additive.ofMul f) = k • AbelianVariety.tangentSpaceMap f := by
  rw [tangentSpaceMap, LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    tangentSpaceMapAddHom_apply, toMul_ofMul]

/-- A native homomorphism acts on tangent spaces through its differential. -/
@[simp]
lemma tangentSpaceMap_ofHom (f : A ⟶ B) :
    tangentSpaceMap (ofHom K f) = AbelianVariety.tangentSpaceMap f := by
  rw [ofHom_def, tangentSpaceMap_tmul, one_smul]

/-- The identity with coefficients acts on the tangent space as the identity. -/
@[simp]
lemma tangentSpaceMap_id (A : AbelianVariety K) :
    tangentSpaceMap (id K A) = LinearMap.id := by
  rw [← ofHom_id, tangentSpaceMap_ofHom, AbelianVariety.tangentSpaceMap_id]

/-- The action on tangent spaces turns composition, in categorical order, into composition of
linear maps. -/
@[simp]
lemma tangentSpaceMap_comp (f : CoefficientHom K A B) (g : CoefficientHom K B C) :
    tangentSpaceMap (comp f g) = (tangentSpaceMap g).comp (tangentSpaceMap f) := by
  induction f using TensorProduct.inductionOn with
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf', LinearMap.comp_add]
  | tmul k f =>
    induction g using TensorProduct.inductionOn with
    | add g g' hg hg' => simp only [map_add, hg, hg', LinearMap.add_comp]
    | tmul l g =>
      obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
      obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
      rw [comp_tmul, tangentSpaceMap_tmul, tangentSpaceMap_tmul, tangentSpaceMap_tmul,
        AbelianVariety.tangentSpaceMap_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        mul_comm]

/-- An endomorphism with coefficients in {lean}`K` acts on the tangent space as the corresponding
element of {lean}`K ⊗[ℤ] End A` does under {name}`End.tangentSpaceAlgHom`. -/
@[simp]
lemma tangentSpaceMap_endEquiv_symm (α : K ⊗[ℤ] End A) :
    tangentSpaceMap ((endEquiv K A).symm α) = End.tangentSpaceAlgHom A α := by
  induction α using TensorProduct.inductionOn with
  | add α β hα hβ => simp only [map_add, hα, hβ]
  | tmul k x =>
    have hx : (endEquiv K A).symm (k ⊗ₜ[ℤ] x) = k ⊗ₜ[ℤ] Additive.ofMul (End.toHom x) := by
      rw [LinearEquiv.symm_apply_eq, endEquiv_tmul, End.ofHom_toHom]
    rw [hx, tangentSpaceMap_tmul, End.tangentSpaceAlgHom_tmul]

end CoefficientHom

/-- *The dimension of an acting division algebra divides the dimension of the tangent space.* If a
division {lean}`K`-algebra {lean}`D` maps unitally into the endomorphisms of {lean}`A` with
coefficients in {lean}`K`, then $`\dim_K D` divides $`\dim_K T_0A`, which is {lean}`dim A` by
{name}`finrank_tangentSpace_eq_dim`. For $`K = \mathbb{Q}` the map is a unital action (a
$`\mathbb{Q}`-algebra homomorphism from $`D` to $`\operatorname{End}^0 A`) of {lean}`D` by
endomorphisms up to isogeny. -/
theorem finrank_dvd_finrank_tangentSpace (A : AbelianVariety K) {D : Type*} [DivisionRing D]
    [Algebra K D] (ι : D →ₐ[K] K ⊗[ℤ] End A) :
    Module.finrank K D ∣ Module.finrank K A.TangentSpace :=
  ((End.tangentSpaceAlgHom A).comp ι).finrank_dvd_finrank

end AbelianVariety

end AlgebraicGeometry

end TauCeti
