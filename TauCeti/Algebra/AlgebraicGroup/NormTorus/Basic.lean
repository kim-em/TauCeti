/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.NormTrace.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm maps and norm-one tori

Let $`k'` be a commutative $`k`-algebra that is free of finite rank $`d` as a $`k`-module. The
points of the Weil restriction $`\operatorname{Res}_{k'/k} \mathbb{G}_m` over a commutative
$`k`-algebra $`R` are the units of $`k' \otimes_{k} R`
({name}`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`). The norm of the free
$`R`-algebra $`R \otimes_{k} k'` of rank $`d` gives a homomorphism $`\operatorname{Nm}` from
$`(k' \otimes_{k} R)^\times` to $`R^\times`, natural in $`R`: this is the norm morphism
$`\operatorname{Res}_{k'/k} \mathbb{G}_m \to \mathbb{G}_m` on points. Its kernel is the group of
points of the norm kernel $`R_{k'/k}^1 \mathbb{G}_m`; when $`k'/k` is a finite separable field
extension (more generally, $`k'` is finite étale and free over $`k`) this is the norm-one torus, but
in general it need not be a torus: for $`k' = k[\varepsilon]/(\varepsilon^2)` over a field $`k` of
characteristic zero it contains a copy $`a \mapsto 1 + a\varepsilon` of the additive group
$`\mathbb{G}_a`. For $`\mathbb{C}/\mathbb{R}` on real points the norm is
$`z \mapsto z \cdot \operatorname{conj}(z)`.

This file defines the norm on points and its kernel, computes the norm on the diagonal
$`R^x \to (k' \otimes_{k} R)^x` and on the units of $`k'`, and proves its naturality in $`R`. By the
Yoneda lemma, the norm of the universal point of $`\operatorname{Res}_{k'/k} \mathbb{G}_m` is the
coordinate algebra map {forward}`TauCeti.NormTorus.normHom` of the norm morphism, which induces the
norm on points of every $`k`-algebra. The file also defines the image
$`\mu_n(R) \to \mu_n(k' \otimes_{k} R)` of the roots of unity along the diagonal, whose quotient is
the abstract group $`\mu_n(k' \otimes_{k} R) / \mu_n(R)`.

## Main definitions

* {forward}`TauCeti.NormTorus.norm` (applied to $`k`, $`k'`, $`R`): the norm from
  $`(k' \otimes_{k} R)^\times` to $`R^\times` (a monoid homomorphism), the algebra norm of
  $`R \otimes_{k} k'` over $`R` after commuting the tensor factors.
* {forward}`TauCeti.NormTorus.normOne` (applied to $`k`, $`k'`, $`R`): its kernel; for $`k'` free of
  finite rank over $`k`, the points over $`R` of the norm kernel, which is the norm-one torus when
  $`k'/k` is finite separable.
* {forward}`TauCeti.NormTorus.normHom` (applied to $`k`, $`k'`): the norm morphism
  $`\operatorname{Res}_{k'/k} \mathbb{G}_m \to \mathbb{G}_m`, as a $`k`-algebra map of coordinate
  algebras.
* {forward}`TauCeti.NormTorus.diagonalRootsOfUnity` (applied to $`k`, $`k'`, $`R`, $`n`): the image
  of $`\mu_n(R)` in $`\mu_n(k' \otimes_{k} R)`.

## Main results

* {forward}`TauCeti.NormTorus.norm_unitsMap_includeRight`: $`\operatorname{Nm}(1 \otimes r) = r^d`.
* {forward}`TauCeti.NormTorus.norm_unitsMap_includeLeft`: on $`a \otimes 1` with $`a \in k'^x`, the
  norm is the norm of $`a` over $`k`.
* {forward}`TauCeti.NormTorus.norm_eq_normUnits`: on $`k`-points, the norm is the norm of $`k'` over
  $`k`.
* {forward}`TauCeti.NormTorus.norm_unitsMap_lTensor`: the norm is natural in the coefficient algebra
  $`R`.
* {forward}`TauCeti.NormTorus.norm_self`: for the trivial extension $`k' = k` the norm is the
  identity, so the norm kernel is trivial ({forward}`TauCeti.NormTorus.normOne_self`).
* {forward}`TauCeti.NormTorus.pointsMulEquiv_comp_normHom`: on points, {name}`normHom` induces
  {name}`norm`.

## References

* F. Bruhat, J. Tits, _Groupes réductifs sur un corps local. II_, Publ. Math. IHÉS 60 (1984),
  1.5.13 and 1.5.17.
* T. Kaletha, _Supercuspidal L-packets_, §3.1, for $`\mu_n(k' \otimes_{k} R) / \mu_n(R)`.
-/

public section

open WithConv
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.NormTorus

variable (k k' R : Type*) [CommRing k] [CommRing k'] [Algebra k k'] [CommRing R] [Algebra k R]

/-- *The norm on points of $`\operatorname{Res}_{k'/k} \mathbb{G}_m`.* For a commutative
{lean}`k`-algebra {lean}`R`, the homomorphism {lean}`(k' ⊗[k] R)ˣ →* Rˣ` given by the algebra norm
of $`R \otimes_{k} k'` over {lean}`R`, after commuting the tensor factors. When {lean}`k'` is free
of rank $`d` over {lean}`k`, the {lean}`R`-algebra $`R \otimes_{k} k'` is free of rank $`d`, so this
is a determinant of size $`d`; otherwise {name}`Algebra.norm` is $`1` on modules without a finite
basis. -/
noncomputable def norm : (k' ⊗[k] R)ˣ →* Rˣ :=
  (Algebra.normUnits R).comp
    (Units.map (Algebra.TensorProduct.comm k k' R : k' ⊗[k] R →* R ⊗[k] k'))

variable {k k' R}

/-- The value of {name}`TauCeti.NormTorus.norm` is the algebra norm over {lean}`R` of the unit, read
in $`R \otimes_{k} k'`. -/
@[simp]
theorem coe_norm (u : (k' ⊗[k] R)ˣ) :
    (norm k k' R u : R) = Algebra.norm R (Algebra.TensorProduct.comm k k' R u) := by
  simp [norm]

/-- *The norm of the diagonal.* For {lean}`k'` free of rank $`d` over {lean}`k`, the norm of the
image $`1 \otimes r` of a unit {lean}`r` of {lean}`R` is $`r^d`. Geometrically, the composite of the
diagonal $`\mathbb{G}_m \to \operatorname{Res}_{k'/k} \mathbb{G}_m` with the norm is the $`d`-th
power map. -/
@[simp]
theorem norm_unitsMap_includeRight [Module.Free k k'] (r : Rˣ) :
    norm k k' R (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R) r) =
      r ^ Module.finrank k k' := by
  nontriviality R
  have : Nontrivial k := (algebraMap k R).domain_nontrivial
  ext
  -- after commuting the factors, `1 ⊗ r` is the scalar `r` of the free `R`-algebra `R ⊗[k] k'`
  rw [coe_norm, Units.coe_map, MonoidHom.coe_ofClass, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.comm_tmul,
    show (r : R) ⊗ₜ[k] (1 : k') = algebraMap R (R ⊗[k] k') r by simp, Algebra.norm_algebraMap,
    Module.finrank_baseChange, Units.val_pow_eq_pow_val]

variable (R) in
/-- *The norm of a unit of {lean}`k'`.* For {lean}`k'` free over {lean}`k`, the norm of the image
$`a \otimes 1` of a unit {lean}`a` of {lean}`k'` is the image in {lean}`R` of the norm of {lean}`a`
over {lean}`k`. -/
@[simp]
theorem norm_unitsMap_includeLeft [Module.Free k k'] (a : k'ˣ) :
    norm k k' R (Units.map (Algebra.TensorProduct.includeLeft : k' →ₐ[k] k' ⊗[k] R) a) =
      Units.map (algebraMap k R : k →* R) (Algebra.normUnits k a) := by
  ext
  simp

/-- *The norm on rational points.* Over $`R = k`, through $`k' \otimes_{k} k \simeq k'`, the norm is
the norm of {lean}`k'` over {lean}`k`. -/
theorem norm_eq_normUnits (u : (k' ⊗[k] k)ˣ) :
    norm k k' k u =
      Algebra.normUnits k (Units.map (Algebra.TensorProduct.rid k k k' : k' ⊗[k] k →* k') u) := by
  ext
  -- read `k ⊗[k] k'` as `k'` through `lid`, along which `comm` becomes `rid`
  rw [coe_norm, ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid k k'),
    Algebra.coe_normUnits, Units.coe_map, MonoidHom.coe_ofClass]
  exact congrArg _ (TensorProduct.lid_comm (R := k) (M := k') _)

/-- *Naturality of the norm.* For {lean}`k'` free over {lean}`k` and a {lean}`k`-algebra map
{lean}`h : R →ₐ[k] R'`, applying $`k' \otimes h` and then the norm over {lean}`R'` is applying the
norm over {lean}`R` and then {lean}`h`. -/
theorem norm_unitsMap_lTensor [Module.Free k k'] {R' : Type*} [CommRing R']
    [Algebra k R'] (h : R →ₐ[k] R') (u : (k' ⊗[k] R)ˣ) :
    norm k k' R' (Units.map (Algebra.TensorProduct.lTensor (S := k') k' h : k' ⊗[k] R →* k' ⊗[k] R')
        u) = Units.map (h : R →* R') (norm k k' R u) := by
  ext
  -- after commuting the factors, `k' ⊗ h` becomes `h ⊗ k'`, along which the norm is natural
  rw [coe_norm, Units.coe_map, MonoidHom.coe_ofClass,
    show Algebra.TensorProduct.lTensor (S := k') k' h (u : k' ⊗[k] R) =
      Algebra.TensorProduct.map (AlgHom.id k k') h u from rfl,
    Algebra.TensorProduct.comm_comp_map_apply, Algebra.norm_rTensor]
  simp

/-- *The norm for the trivial extension.* For $`k' = k`, the norm on $`(k \otimes_{k} R)^x` is the
identification $`k \otimes_{k} R \simeq R`. -/
@[simp]
theorem norm_self (u : (k ⊗[k] R)ˣ) :
    norm k k R u = Units.map (Algebra.TensorProduct.lid k R : k ⊗[k] R →* R) u := by
  ext
  -- read `R ⊗[k] k` as `R` through `rid`, along which `comm` becomes `lid`
  rw [coe_norm, ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.rid k R R),
    Algebra.norm_self, MonoidHom.id_apply, Units.coe_map, MonoidHom.coe_ofClass]
  exact TensorProduct.rid_comm (R := k) (M := R) _

section NormOne

variable (k k' R)

/-- *The points of the norm kernel.* The kernel of the norm {lean}`(k' ⊗[k] R)ˣ →* Rˣ`. When
{lean}`k'` is free of finite rank over {lean}`k`, this is the group of points over {lean}`R` of the
kernel $`R_{k'/k}^1 \mathbb{G}_m` of the norm morphism; if moreover $`k'/k` is a finite separable
field extension (or {lean}`k'` is finite étale over {lean}`k`) this is the norm-one torus, but in
general it need not be a torus. -/
noncomputable def normOne : Subgroup (k' ⊗[k] R)ˣ :=
  (norm k k' R).ker

variable {k k' R}

@[simp]
theorem mem_normOne {u : (k' ⊗[k] R)ˣ} : u ∈ normOne k k' R ↔ norm k k' R u = 1 :=
  MonoidHom.mem_ker

/-- The norm-one subgroups are functorial in the coefficient algebra: a {lean}`k`-algebra map
{lean}`h : R →ₐ[k] R'` carries points of norm one over {lean}`R` to points of norm one over
{lean}`R'`. -/
theorem unitsMap_lTensor_mem_normOne [Module.Free k k'] {R' : Type*}
    [CommRing R'] [Algebra k R'] (h : R →ₐ[k] R') {u : (k' ⊗[k] R)ˣ} (hu : u ∈ normOne k k' R) :
    Units.map (Algebra.TensorProduct.lTensor (S := k') k' h : k' ⊗[k] R →* k' ⊗[k] R') u ∈
      normOne k k' R' := by
  rw [mem_normOne] at hu ⊢
  rw [norm_unitsMap_lTensor, hu, map_one]

/-- For {lean}`k'` free of rank $`d` over {lean}`k`, a unit {lean}`r` of {lean}`R` lies in the norm
kernel through the diagonal $`r \mapsto 1 \otimes r` exactly when $`r^d = 1`. -/
theorem unitsMap_includeRight_mem_normOne_iff [Module.Free k k'] {r : Rˣ} :
    Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R) r ∈ normOne k k' R ↔
      r ^ Module.finrank k k' = 1 := by
  rw [mem_normOne, norm_unitsMap_includeRight]

variable (k R) in
/-- For the trivial extension $`k' = k` the norm kernel is trivial. -/
@[simp]
theorem normOne_self : normOne k k R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu ↦ ?_
  rw [mem_normOne, norm_self] at hu
  exact Units.map_injective (Algebra.TensorProduct.lid k R).injective (hu.trans (map_one _).symm)

end NormOne

section NormHom

variable (k k') [Module.Free k k'] [Module.Finite k k']

/-- *The norm morphism $`\operatorname{Res}_{k'/k} \mathbb{G}_m \to \mathbb{G}_m`*, as the
map {lean}`k[T;T⁻¹] →ₐ[k] Algebra.WeilRestriction k k' k'[T;T⁻¹]` of coordinate
algebras. It sends the coordinate $`T` of
$`\mathbb{G}_m` to the norm of the universal point of $`\operatorname{Res}_{k'/k} \mathbb{G}_m`; on
points over every {lean}`k`-algebra it induces {name}`TauCeti.NormTorus.norm`, see
{forward}`TauCeti.NormTorus.pointsMulEquiv_comp_normHom`. -/
noncomputable def normHom : k[T;T⁻¹] →ₐ[k] Algebra.WeilRestriction k k' k'[T;T⁻¹] :=
  laurentEval <| norm k k' _ <| Algebra.WeilRestriction.multiplicativeGroupPoints k k' _ <|
    toConv (AlgHom.id k _)

variable {k k'}

/-- *The norm morphism on points.* For a point {lean}`f` of
$`\operatorname{Res}_{k'/k} \mathbb{G}_m` over a commutative {lean}`k`-algebra {lean}`R`, the point
{lean}`f.ofConv.comp (normHom k k')` of $`\mathbb{G}_m` is the norm of the unit of
$`k' \otimes_{k} R` attached to {lean}`f`. -/
theorem pointsMulEquiv_comp_normHom
    (f : WithConv (Algebra.WeilRestriction k k' k'[T;T⁻¹] →ₐ[k] R)) :
    MultiplicativeGroup.pointsMulEquiv (toConv (f.ofConv.comp (normHom k k'))) =
      norm k k' R (Algebra.WeilRestriction.multiplicativeGroupPoints k k' R f) := by
  -- `f` is the image of the universal point under `f`, so this is the naturality of the norm
  have hf : f = toConv (f.ofConv.comp (AlgHom.id k _)) := by rw [AlgHom.comp_id, toConv_ofConv]
  rw [normHom, ← AlgHom.mapValue_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    MultiplicativeGroup.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, ← norm_unitsMap_lTensor,
    ← Algebra.WeilRestriction.multiplicativeGroupPoints_naturality, ← hf]

end NormHom

section RootsOfUnity

variable (k k' R)

/-- *The diagonal roots of unity.* The image of $`\mu_n(R)` in $`\mu_n(k' \otimes_{k} R)` under the
diagonal $`r \mapsto 1 \otimes r`. The quotient
{lean}`rootsOfUnity n (k' ⊗[k] R) ⧸ diagonalRootsOfUnity k k' R n` is the abstract group
$`\mu_n(k' \otimes_{k} R) / \mu_n(R)`. -/
noncomputable def diagonalRootsOfUnity (n : ℕ) : Subgroup (rootsOfUnity n (k' ⊗[k] R)) :=
  (restrictRootsOfUnity (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R) n).range

variable {k k' R}

theorem mem_diagonalRootsOfUnity {n : ℕ} {ζ : rootsOfUnity n (k' ⊗[k] R)} :
    ζ ∈ diagonalRootsOfUnity k k' R n ↔ ∃ r : rootsOfUnity n R,
      Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R) (r : Rˣ) =
        (ζ : (k' ⊗[k] R)ˣ) := by
  refine MonoidHom.mem_range.trans (exists_congr fun r ↦ ?_)
  rw [Subtype.ext_iff, Units.ext_iff, Units.ext_iff]
  simp only [restrictRootsOfUnity_coe_apply, Units.coe_map, MonoidHom.coe_ofClass]

variable (k R) in
/-- For the trivial extension $`k' = k`, every root of unity of $`k \otimes_{k} R` is diagonal. -/
@[simp]
theorem diagonalRootsOfUnity_self (n : ℕ) : diagonalRootsOfUnity k k R n = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun ζ ↦ mem_diagonalRootsOfUnity.2 ?_
  -- `1 ⊗ r ↦ r` is inverse to the diagonal, so `ζ` is the diagonal image of its image in `R`
  refine ⟨restrictRootsOfUnity (Algebra.TensorProduct.lid k R) n ζ, Units.ext ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_ofClass, restrictRootsOfUnity_coe_apply,
    Algebra.TensorProduct.includeRight_apply]
  rw [← Algebra.TensorProduct.lid_symm_apply]
  exact (Algebra.TensorProduct.lid k R).symm_apply_apply _

end RootsOfUnity

end TauCeti.NormTorus
