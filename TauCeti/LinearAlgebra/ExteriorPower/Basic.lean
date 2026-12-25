/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.LinearAlgebra.LinearIndependent.Cons
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.TensorPower.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Further results on exterior powers

This file records that the $`d`th exterior power of a finite free module over a commutative ring
vanishes as soon as $`d` exceeds the rank of the module, and that exterior powers of projective
modules are projective.

It then builds the $`R`-linear surjection {forward}`exteriorPower.fromTensorPower` from
$`\bigotimes_R^n M` to $`\bigwedge_R^n M` that is left inverse, up to the factor $`n!`, to
Mathlib's antisymmetrization {name}`exteriorPower.toTensorPower`: composing the
antisymmetrization with it is $`n! \cdot id` on the exterior power, while composing the
two the other way round is the antisymmetrization operator
$`\sum_{\sigma} \operatorname{sgn}(\sigma) \sigma` on the tensor power. Consequently the
antisymmetrization is injective once multiplication by $`n!` is injective on the exterior power, for
instance when $`n!` is a unit in the base ring, and its image is the image of that operator. That is
the statement a Young symmetrizer of a one-column shape consumes.

Finally, it describes images of exterior powers under induced maps: inside the exterior algebra, the
image of $`\bigwedge^n M` under $`f` is the $`n`th power of the degree-one image of $`f`, and over a
field an injective map embeds $`\bigwedge^n V` with its binomial dimension, with no finiteness
assumption since a positive exterior power of an infinite-dimensional space is infinite-dimensional.
Over a domain, when the exterior power is torsion-free (for instance over a field), an exterior
product with more factors in a finitely generated submodule than its rank vanishes, and moving the
remaining factors by vectors of that submodule does not change the product.

## Main definitions

* {forward}`exteriorPower.fromTensorPower` is the canonical surjection of the tensor power onto the
  exterior power.
* {forward}`LinearEquiv.exteriorPower` is the equivalence of exterior powers induced by a linear
  equivalence.
## Main results

* {forward}`exteriorPower.mem_span_ιMulti`: every element of $`\bigwedge_R^n M` is in the span of
  the decomposable vectors.
* {forward}`exteriorPower.coe_ιMulti_two`: in the exterior algebra, $`m \land a` is the product
  $`\iota(m) \cdot \iota(a)`.
* {forward}`exteriorPower.eq_zero_of_finrank_lt` states that every element of $`\bigwedge_R^d M` is
  zero when $`\operatorname{finrank}_R(M) < d`.
* {forward}`exteriorPower.instProjective`: exterior powers of projective modules are projective.
* {forward}`exteriorPower.fromTensorPower_comp_toTensorPower`: antisymmetrizing and projecting back
  is multiplication by $`n!`, whence {forward}`exteriorPower.toTensorPower_injective`.
* {forward}`exteriorPower.ιMulti_family_eq_ιMulti`: the term of {name}`exteriorPower.ιMulti_family`
  applied to $`R`, $`n` and $`v` at the only $`n`-element subset of {forward_lean}`Fin n` is the
  exterior product of $`v`.
* {forward}`exteriorPower.ιMulti_ne_zero_iff`: over a field, an exterior product of vectors is
  nonzero exactly when the vectors are linearly independent.
* {forward}`exteriorPower.ιMulti_comp_ne_zero_of_eq_basis`: lifts along a linear map $`g` of a basis
  of its target have a nonzero exterior product.
* {forward}`exteriorPower.ιMulti_append_subtype_ne_zero`: linearly independent families in two
  disjoint subspaces have a nonzero joint exterior product.
* {forward}`exteriorPower.toTensorPower_injective_of_flat`: antisymmetrization is injective for flat
  modules in every characteristic, without factorial invertibility.
* {forward}`exteriorPower.range_toTensorPower`: the image of the antisymmetrization is the image of
  the antisymmetrization operator on the tensor power.
* {forward}`exteriorPower.map_apply_ιMulti_two`, {forward}`exteriorPower.map_apply_map_of_comp_eq`
  and {forward}`exteriorPower.map_bijective`: the map induced by $`f` sends a two-vector
  $`u \land w` to $`f u \land f w`, induced maps preserve commuting squares, and bijective maps
  induce bijections of exterior powers.
* {forward}`exteriorPower.exists_finite_mem_range_map`: every element of an exterior power comes
  from the exterior power of a finitely generated submodule.
* {forward}`exteriorPower.range_map_le_range_map` and
  {forward}`exteriorPower.exists_mem_range_map_of_directed`: the range of an induced map grows with
  the range of the linear map, so every element of an exterior power comes from one member of a
  directed family of maps whose ranges cover the module.
* {forward}`exteriorPower.exists_map_subtype_eq_of_directed`: for a directed family of subgroups
  covering a commutative group, every element of an exterior power of the group comes from an
  exterior power of one of the subgroups.
* {forward}`exteriorPower.map_smul_eq_pow_smul`: the map induced by $`c \cdot f` on the $`n`th
  exterior power is $`c^n` times the map induced by $`f`.
* {forward}`exteriorPower.ofEq_ιMulti`: the identification of exterior powers of equal degree
  renumbers the factors of an exterior product, and {forward}`exteriorPower.coe_ιMulti_comp_cast`
  reads a renumbered exterior product in the exterior algebra.
* {forward}`Submodule.ιMulti_eq_zero_of_finrank_lt`: in a torsion-free exterior power over a domain,
  an exterior product vanishes when more of its factors than the rank of a finitely generated
  submodule lie in that submodule.
* {forward}`Submodule.ιMulti_eq_of_sub_mem`: in a torsion-free exterior power over a domain, an
  exterior product with at least $`\operatorname{rank} P` factors in a finitely generated submodule
  $`P` is unchanged when its other factors are moved by vectors of $`P`.
* {forward}`exteriorPower.toTensorPower_comp_map` and
  {forward}`exteriorPower.map_comp_fromTensorPower`: the antisymmetrization and the canonical
  surjection are natural in the module.
* {forward}`TauCeti.ExteriorAlgebra.ιMulti_comp_cast`: an exterior product in the exterior algebra
  is unchanged by renumbering its factors along {name}`Fin.cast`, an empty part of an appended
  family can be dropped ({forward}`TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_left`,
  {forward}`TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right`), and
  {forward}`TauCeti.ExteriorAlgebra.ιMulti_comp_append` splits the image of an appended family;
  {forward}`TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast` multiplies two renumbered families,
  whose concatenation has the exterior product of the concatenation before renumbering
  ({forward}`TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast_eq`).
* {forward}`TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero`: an exterior product of a family indexed by
  {forward_lean}`Fin n` with $`n = 0` is $`1`.
* {forward}`TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul`: exterior products of
  $`i` and $`j` vectors commute up to the scalar sign $`(-1)^{j \cdot i}`, and so do all elements of
  $`\bigwedge^i M` and $`\bigwedge^j M`
  ({forward}`TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem`), also in front of a
  further factor ({forward}`ExteriorAlgebra.ιMulti_mul_ιMulti_mul_eq_neg_one_pow_smul`); elements of
  even degree are central ({forward}`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`).
* {forward}`TauCeti.ExteriorAlgebra.exteriorPower_map_map`: the image of $`\bigwedge^n M` in the
  exterior algebra under the map induced by $`f` is the $`n`th power of the degree-one image of
  $`f`; in particular that map preserves the exterior degree
  ({forward}`LinearMap.exteriorAlgebra_map_mem_exteriorPower`).
* {forward}`TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one` and
  {forward}`TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one`: the first exterior power
  consists of the vectors, and {name}`ExteriorAlgebra.ιInv` recovers the vector from its image.
* {forward}`TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower` and
  {forward}`TauCeti.ExteriorAlgebra.wedgeLeft`: left multiplication by a vector carries
  $`\bigwedge^n M` into $`\bigwedge^{n+1} M`, packaged as the linear map $`v \mapsto m \land v` with
  values in degree $`n + 1`; it squares to zero
  ({forward}`TauCeti.ExteriorAlgebra.wedgeLeft_comp_wedgeLeft`), and
  {forward}`TauCeti.ExteriorAlgebra.wedgeLeftₗ` is exterior multiplication as a bilinear map.
* {forward}`TauCeti.ExteriorAlgebra.exists_ne_zero_wedgeLeft_eq_zero`: over a field, exterior
  multiplication by a nonzero vector kills a nonzero $`(k + 1)`-vector when $`k < \dim V`.
* {forward}`TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two`: a product of two vectors lies in
  $`\bigwedge^2 M`.
* {forward}`ExteriorAlgebra.ι_mul_ιMulti`: prepending a vector to a pure wedge in
  {name}`ExteriorAlgebra` over $`R` of $`M`.
* {forward}`ExteriorAlgebra.basis_mem_exteriorPower`: every wedge-basis element
  {name (scope := "Mathlib.LinearAlgebra.ExteriorAlgebra.Basis")}`Module.Basis.ExteriorAlgebra` of
  $`b` at $`S` lies in $`\bigwedge_R^{\operatorname{card}(S)} M`.
* {forward}`Module.Basis.exteriorAlgebra_repr_coe`: the coordinates of an element of
  $`\bigwedge^n M` in the basis
  {name (scope := "Mathlib.LinearAlgebra.ExteriorAlgebra.Basis")}`Module.Basis.ExteriorAlgebra` of
  $`b` are its coordinates in the basis {name}`Module.Basis.exteriorPower` of $`b` in degree $`n` at
  the index sets of cardinality $`n`, and vanish at the others
  ({forward}`Module.Basis.exteriorAlgebra_repr_coe_of_card_ne`). An element of $`\bigwedge M` lies
  in $`\bigwedge^n M` exactly when its only nonzero coordinates are at index sets of cardinality
  $`n` ({forward}`Module.Basis.mem_exteriorPower_iff_exteriorAlgebra_repr`).
* {forward}`TauCeti.ExteriorAlgebra.linearMap_ext_exteriorPower` and
  {forward}`TauCeti.ExteriorAlgebra.linearMap_ext₂_exteriorPower`: semilinear and sesquilinear maps
  out of $`\bigwedge_R M` are determined on homogeneous exterior powers.
* {forward}`exteriorPower.not_finite_of_not_finite`: a positive exterior power of an
  infinite-dimensional vector space is infinite-dimensional.
* {forward}`TauCeti.exteriorPower.finrank_range_map`: over a field, the image of $`\bigwedge^n V`
  under the map induced by an injective linear map has dimension $`\binom{\dim V}{n}`.
* {forward}`TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero`: over a field, a vector
  lies in the span of a linearly independent family exactly when its product with the exterior
  product of the family vanishes.
* {forward}`TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_of_span_eq_top`: the wedge of a
  spanning family of $`n` vectors spans $`\bigwedge^n M`; over a field, $`n` vectors of an
  $`n`-dimensional space span it exactly when their wedge spans its top exterior power
  ({forward}`TauCeti.exteriorPower.span_singleton_ιMulti_eq_top_iff`).

* {forward}`LinearEquiv.coe_exteriorPower_apply`: the exterior-algebra action of an induced
  equivalence.
* {forward}`exteriorPower.coe_eq_algebraMap_zeroEquiv`: the scalar empty-product coordinate in
  degree zero.
* {forward}`exteriorPower.ι_oneEquiv`: applying {name}`ExteriorAlgebra.ι` to
  the image of $`x` under {name}`exteriorPower.oneEquiv` recovers $`x` in
  {name}`ExteriorAlgebra` over $`R` of $`M`.

## References

The results use Mathlib's exterior-power basis and dimension formula from
{module}`Mathlib.LinearAlgebra.ExteriorPower.Basis`, by Sophie Morel and Daniel Morrison.
-/

public section

open scoped BigOperators TensorProduct

universe u w

variable {R : Type u} {M : Type w}

namespace exteriorPower

/-- Two semilinear maps with equal scalar maps agree if they agree on pure wedges. -/
lemma semilinearMap_ext [CommRing R] {S : Type*} [CommRing S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {n : ℕ}
    {τ₁ τ₂ : R →+* S} (hτ : τ₁ = τ₂) (φ : ⋀[R]^n M →ₛₗ[τ₁] N) (ψ : ⋀[R]^n M →ₛₗ[τ₂] N)
    (hmk : ∀ m : Fin n → M,
      φ (_root_.exteriorPower.ιMulti R n m) = ψ (_root_.exteriorPower.ιMulti R n m))
    (x : ⋀[R]^n M) : φ x = ψ x := by
  subst hτ
  exact LinearMap.congr_fun (LinearMap.ext_on_range (ιMulti_span R n M) hmk) x

/-- Every element of {lean}`⋀[R]^n M` lies in the span of the decomposable vectors; this is the
membership form of {name}`exteriorPower.ιMulti_span`, ready for {name}`Submodule.span_induction`. -/
theorem mem_span_ιMulti [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (x : ⋀[R]^n M) :
    x ∈ Submodule.span R (Set.range (ιMulti R n)) :=
  ιMulti_span R n M ▸ Submodule.mem_top

/-- In the exterior algebra, the exterior product of two vectors is the product of their images:
$`m \land a = \iota(m) \cdot \iota(a)`. -/
theorem coe_ιMulti_two [CommRing R] [AddCommGroup M] [Module R M] (m a : M) :
    (ιMulti R 2 ![m, a] : _root_.ExteriorAlgebra R M) =
      _root_.ExteriorAlgebra.ι R m * _root_.ExteriorAlgebra.ι R a := by
  simp [_root_.ExteriorAlgebra.ιMulti_apply]

section Vanishing

variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

/-- An exterior power above the rank of a finite free module is zero. -/
theorem eq_zero_of_finrank_lt (d : ℕ) (h : Module.finrank R M < d) (x : ⋀[R]^d M) :
    x = 0 := by
  have : Subsingleton (⋀[R]^d M) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Module.subsingleton R _
    · exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Module.finBasis R M)
        (Module.finBasis R M).span_eq d (by simpa using h)
  exact Subsingleton.elim x 0

end Vanishing

/-! ### Projectivity -/

section Projective

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior powers of a projective module are projective: {lean}`⋀[R]^n M` is a direct summand of
the exterior power of the free module {lean}`M →₀ R`. -/
instance instProjective [Module.Projective R M] (n : ℕ) : Module.Projective R (⋀[R]^n M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  refine .of_split (map n s) (map n (Finsupp.linearCombination R id)) ?_
  rw [← map_comp, hs, map_id]

end Projective

/-! ### The exterior power as a quotient of the tensor power -/

section FromTensorPower

variable [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)

variable (R M) in
/-- *The canonical surjection of the tensor power onto the exterior power*, sending a pure
tensor to the corresponding exterior product.

Mathlib's {name}`exteriorPower.toTensorPower` runs the other way, by antisymmetrization;
antisymmetrizing and then projecting back is $`n!` on the exterior power, while projecting and then
antisymmetrizing is the antisymmetrization operator
$`\sum_{\sigma} \operatorname{sgn}(\sigma) \sigma` on the tensor power. -/
noncomputable def fromTensorPower : (⨂[R]^n M) →ₗ[R] ⋀[R]^n M :=
  PiTensorProduct.lift (ιMulti R n).toMultilinearMap

@[simp]
theorem fromTensorPower_tprod (m : Fin n → M) :
    fromTensorPower R M n (PiTensorProduct.tprod R m) = ιMulti R n m :=
  PiTensorProduct.lift.tprod m

theorem fromTensorPower_surjective : Function.Surjective (fromTensorPower R M n) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← ιMulti_span R n M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨PiTensorProduct.tprod R v, fromTensorPower_tprod n v⟩

/-- Antisymmetrizing an exterior product and projecting it back multiplies by $`n!`: each of the
$`n!` signed reorderings returns the same exterior product. -/
@[simp]
theorem fromTensorPower_comp_toTensorPower :
    (fromTensorPower R M n) ∘ₗ (toTensorPower R M n) =
      n.factorial • LinearMap.id (R := R) (M := ⋀[R]^n M) := by
  refine LinearMap.ext_on (ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  have hsq : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ)) * ((Equiv.Perm.sign σ : ℤ)) = 1 := fun σ => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ)) • ιMulti R n (fun i => v (σ i)) = ιMulti R n v := fun σ => by
    rw [← Function.comp_def v σ, (ιMulti R n).map_perm, Units.smul_def, smul_smul, hsq, one_smul]
  rw [LinearMap.coe_comp, Function.comp_apply, toTensorPower_apply_ιMulti, map_sum]
  simp only [Units.smul_def, map_zsmul, fromTensorPower_tprod, h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The antisymmetrization is injective as soon as multiplication by $`n!` is injective on the
exterior power, for instance when $`n!` is a unit in the base ring, as over a $`\mathbb{Q}`-algebra
(see {name}`IsUnit.isSMulRegular`). -/
theorem toTensorPower_injective (h : IsSMulRegular (⋀[R]^n M) (n.factorial : R)) :
    Function.Injective (toTensorPower R M n) := fun x y hxy => h <| by
  -- Projecting back with the canonical surjection multiplies by `n!`.
  have hxy' : ((fromTensorPower R M n) ∘ₗ toTensorPower R M n) x =
      ((fromTensorPower R M n) ∘ₗ toTensorPower R M n) y :=
    congrArg (fromTensorPower R M n) hxy
  simpa [Nat.cast_smul_eq_nsmul] using hxy'

/-- Projecting a tensor to the exterior power and antisymmetrizing it back is the antisymmetrization
operator $`\sum_{\sigma} \operatorname{sgn}(\sigma) \sigma` of the tensor power. -/
theorem toTensorPower_comp_fromTensorPower :
    (toTensorPower R M n) ∘ₗ (fromTensorPower R M n) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.coe_comp, Function.comp_apply, fromTensorPower_tprod,
    toTensorPower_apply_ιMulti, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  simp [Units.smul_def, Equiv.Perm.inv_def]

/-- The antisymmetrization is natural in the module. -/
theorem toTensorPower_comp_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (toTensorPower R N n) ∘ₗ (map n f) =
      (PiTensorProduct.map fun _ : Fin n => f) ∘ₗ (toTensorPower R M n) := by
  refine LinearMap.ext_on (ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  simp [Units.smul_def, Function.comp_def]

/-- The canonical surjection is natural in the module. -/
theorem map_comp_fromTensorPower {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (map n f) ∘ₗ (fromTensorPower R M n) =
      (fromTensorPower R N n) ∘ₗ (PiTensorProduct.map fun _ : Fin n => f) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  simp [Function.comp_def]

/-- The image of the antisymmetrization is the image of the antisymmetrization operator
$`\sum_{\sigma} \operatorname{sgn}(\sigma) \sigma` on the tensor power. -/
theorem range_toTensorPower :
    LinearMap.range (toTensorPower R M n) =
      LinearMap.range (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap) := by
  rw [← toTensorPower_comp_fromTensorPower, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (fromTensorPower_surjective n), Submodule.map_top]

end FromTensorPower

/-! ### Exterior products of $`n` vectors in degree $`n` -/

section Family

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- In the basis-style family {lean}`ιMulti_family R n v` of exterior products of subfamilies of
{lean}`v : Fin n → M`, the term at the only {lean}`n`-element subset of {lean}`Fin n` is the
exterior product of {lean}`v`. -/
theorem ιMulti_family_eq_ιMulti {n : ℕ} (v : Fin n → M) (s : Set.powersetCard (Fin n) n) :
    ιMulti_family R n v s = ιMulti R n v := by
  -- The only `n`-element subset of `Fin n` is enumerated by the identity.
  have hs : (s : Finset (Fin n)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [s.prop, Fintype.card_fin])
  have he : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique s.prop (fun _ ↦ hs ▸ Finset.mem_univ _)
      strictMono_id).symm
  simp [ιMulti_family, he]

end Family

/-! ### Exterior products over a field -/

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a field, the exterior product of {lean}`n` vectors is nonzero exactly when they are
linearly independent. -/
theorem ιMulti_ne_zero_iff {n : ℕ} (v : Fin n → V) :
    ιMulti K n v ≠ 0 ↔ LinearIndependent K v := by
  refine ⟨fun h ↦ by_contra fun hv ↦ h ((ιMulti K n).map_linearDependent v hv), fun hv ↦ ?_⟩
  have hs : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [← ιMulti_family_eq_ιMulti v (Set.powersetCard.ofCard hs)]
  exact (ιMulti_family_linearIndependent_field (n := n) hv).ne_zero _

/-- The exterior product of lifts $`v_1, \ldots, v_n` along {lean}`g` of the vectors of a basis of
{lean}`W` is nonzero. -/
theorem ιMulti_comp_ne_zero_of_eq_basis {W : Type*} [AddCommGroup W] [Module K W]
    {g : V →ₗ[K] W} {n : ℕ} {b : Module.Basis (Fin n) K W} {v : Fin n → V}
    (hv : ∀ i, g (v i) = b i) : ιMulti K n (g ∘ v) ≠ 0 := by
  rw [show g ∘ v = ⇑b from funext hv]
  exact (ιMulti_ne_zero_iff _).2 b.linearIndependent

/-- A family of vectors of {lean}`p` followed by a family of vectors of {lean}`q` has a nonzero
exterior product when both families are linearly independent and {lean}`p`, {lean}`q` are disjoint.
-/
theorem ιMulti_append_subtype_ne_zero {p q : Submodule K V} (hpq : Disjoint p q) {m n : ℕ}
    {a : Fin m → p} {b : Fin n → q} (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    ιMulti K (m + n) (Fin.append (p.subtype ∘ a) (q.subtype ∘ b)) ≠ 0 := by
  rw [ιMulti_ne_zero_iff]
  refine TauCeti.linearIndependent_fin_append.2
    ⟨ha.map' _ p.ker_subtype, hb.map' _ q.ker_subtype, hpq.mono ?_ ?_⟩
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (a i).property)
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).property)

end Field

/-! ### Induced maps -/

section Bijective

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- Mapping a decomposable two-vector $`u \land w` by {lean}`exteriorPower.map 2 f` gives
$`f u \land f w`. -/
theorem map_apply_ιMulti_two (f : M →ₗ[R] N) (u w : M) :
    map 2 f (ιMulti R 2 ![u, w]) = ιMulti R 2 ![f u, f w] := by
  rw [map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exterior powers carry a commuting square $`e' \circ f = g \circ e` of linear maps to a commuting
square. -/
theorem map_apply_map_of_comp_eq {n : ℕ} {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {e : M →ₗ[R] N}
    {e' : M' →ₗ[R] N'} (h : e' ∘ₗ f = g ∘ₗ e) (y : ⋀[R]^n M) :
    map n e' (map n f y) = map n g (map n e y) := by
  rw [← LinearMap.comp_apply (map n e'), ← map_comp, h, map_comp, LinearMap.comp_apply]

/-- A bijective linear map induces a bijective map on every exterior power. -/
theorem map_bijective {n : ℕ} {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    Function.Bijective (map n f) :=
  ⟨map_injective (LinearEquiv.ofBijective f hf).symm.toLinearMap (by ext; simp),
    map_surjective hf.2⟩

/-- Every element of $`\bigwedge^n M` lies in the image of $`\bigwedge^n W \to \bigwedge^n M` for
some finitely generated submodule $`W \le M`. -/
theorem exists_finite_mem_range_map {n : ℕ} (X : ⋀[R]^n M) :
    ∃ W : Submodule R M, Module.Finite R W ∧ X ∈ LinearMap.range (map n W.subtype) := by
  induction mem_span_ιMulti X using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨Submodule.span R (Set.range v), Module.Finite.span_of_finite R (Set.finite_range v),
      ιMulti R n fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩
    simp [map_apply_ιMulti, Function.comp_def]
  | zero => exact ⟨⊥, inferInstance, 0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨W₁, _, x₁, rfl⟩ := hx
    obtain ⟨W₂, _, y₂, rfl⟩ := hy
    refine ⟨W₁ ⊔ W₂, inferInstance,
      map n (Submodule.inclusion le_sup_left) x₁ + map n (Submodule.inclusion le_sup_right) y₂, ?_⟩
    simp [← LinearMap.comp_apply, ← map_comp, Submodule.subtype_comp_inclusion]
  | smul r x _ hx =>
    obtain ⟨W, hW, x₀, rfl⟩ := hx
    exact ⟨W, hW, r • x₀, map_smul _ _ _⟩

/-- The range of the map induced on {lean}`n`th exterior powers grows with the range of the linear
map: if {lean}`LinearMap.range f ≤ LinearMap.range g`, then
$`\operatorname{range}(\bigwedge^n f) \le \operatorname{range}(\bigwedge^n g)`. -/
theorem range_map_le_range_map {n : ℕ} {P : Type*} [AddCommGroup P] [Module R P]
    {f : M →ₗ[R] N} {g : P →ₗ[R] N} (h : LinearMap.range f ≤ LinearMap.range g) :
    LinearMap.range (map n f) ≤ LinearMap.range (map n g) := by
  rw [LinearMap.range_eq_map, ← ιMulti_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  choose u hu using fun i ↦ h (LinearMap.mem_range_self f (v i))
  refine LinearMap.mem_range.2 ⟨ιMulti R n u, ?_⟩
  rw [map_apply_ιMulti, map_apply_ιMulti]
  exact congrArg (ιMulti R n) (funext hu)

/-- If the ranges of a directed family of linear maps $`f_i` from $`M_i` to $`N` cover {lean}`N`,
then every element of $`\bigwedge^n N` comes from $`\bigwedge^n M_i` for some $`i`. -/
theorem exists_mem_range_map_of_directed {n : ℕ} {ι : Type*} [Nonempty ι] {M' : ι → Type*}
    [∀ i, AddCommGroup (M' i)] [∀ i, Module R (M' i)] {f : ∀ i, M' i →ₗ[R] N}
    (hf : Directed (· ≤ ·) fun i ↦ LinearMap.range (f i))
    (htop : ⨆ i, LinearMap.range (f i) = ⊤) (x : ⋀[R]^n N) :
    ∃ i, x ∈ LinearMap.range (map n (f i)) := by
  have hR : Directed (· ≤ ·) fun i ↦ LinearMap.range (map n (f i)) :=
    fun i j ↦ (hf i j).imp fun _ hk ↦ ⟨range_map_le_range_map hk.1, range_map_le_range_map hk.2⟩
  refine (Submodule.mem_iSup_of_directed _ hR).1 ?_
  suffices h : ⨆ i, LinearMap.range (map n (f i)) = ⊤ from h ▸ Submodule.mem_top
  rw [eq_top_iff, ← ιMulti_span, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  -- the finitely many factors of `v` all lie in the range of a single `f j`
  choose i hi using fun k ↦
    (Submodule.mem_iSup_of_directed _ hf).1 (htop ▸ Submodule.mem_top (x := v k))
  obtain ⟨j, hj⟩ := hf.finite_le i
  choose u hu using fun k ↦ hj k (hi k)
  refine Submodule.mem_iSup_of_mem j (LinearMap.mem_range.2 ⟨ιMulti R n u, ?_⟩)
  rw [map_apply_ιMulti]
  exact congrArg (ιMulti R n) (funext hu)

/-- If {lean}`S` is a directed family of subgroups of a commutative group {lean}`A` whose union is
{lean}`A`, then every element of $`\bigwedge^n A`, for {lean}`A` viewed as a $`\mathbb{Z}`-module,
comes from $`\bigwedge^n S(i)` for some $`i`. -/
theorem exists_map_subtype_eq_of_directed {n : ℕ} {A : Type*} [CommGroup A] {ι : Type*}
    [Nonempty ι] {S : ι → Subgroup A} (hS : Directed (· ≤ ·) S) (hA : ⨆ i, S i = ⊤)
    (x : ⋀[ℤ]^n (Additive A)) :
    ∃ i y, map n (S i).subtype.toAdditive.toIntLinearMap y = x := by
  have hmono {i j : ι} (hij : S i ≤ S j) :
      LinearMap.range (S i).subtype.toAdditive.toIntLinearMap ≤
        LinearMap.range (S j).subtype.toAdditive.toIntLinearMap := by
    rw [← Subgroup.toIntLinearMap_subtype_comp_inclusion _ _ hij]
    exact LinearMap.range_comp_le_range _ _
  refine exists_mem_range_map_of_directed
    (fun i j ↦ (hS i j).imp fun _ hk ↦ ⟨hmono hk.1, hmono hk.2⟩) (eq_top_iff.2 fun a _ ↦ ?_) x
  have ha : a.toMul ∈ ⨆ i, S i := hA ▸ Subgroup.mem_top a.toMul
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hS).1 ha
  exact Submodule.mem_iSup_of_mem i ⟨Additive.ofMul ⟨a.toMul, hi⟩, by simp⟩

/-- Scaling a linear map by {lean}`c` scales the induced map on the {lean}`n`th exterior power by
$`c^n`. -/
@[simp] theorem map_smul_eq_pow_smul (n : ℕ) (c : R) (f : M →ₗ[R] N) :
    map n (c • f) = c ^ n • map n f := by
  apply linearMap_ext
  ext m
  have hm : ⇑(c • f) ∘ m = fun i ↦ c • (f ∘ m) i := funext fun _ ↦ rfl
  simp only [LinearMap.compAlternatingMap_apply, map_apply_ιMulti, LinearMap.smul_apply, hm,
    AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Bijective

/-! ### Antisymmetrization of flat modules -/

section Antisymmetrization

variable [CommRing R]

/-- Pairing with a pure exterior product of linear forms factors through the
antisymmetrization into the tensor power. -/
theorem pairingDual_ιMulti_apply [AddCommGroup M] [Module R M] {n : ℕ}
    (g : Fin n → Module.Dual R M) (x : ⋀[R]^n M) :
    pairingDual R M n (ιMulti R n g) x =
      TensorPower.multilinearMapToDual R M n g (toTensorPower R M n x) := by
  simp [pairingDual, alternatingMapToDual]

private theorem toTensorPower_injective_fin {k n : ℕ} :
    Function.Injective (toTensorPower R (Fin k → R) n) := by
  intro x y h
  apply ((Pi.basisFun R (Fin k)).exteriorPower n).repr.injective
  ext s
  rw [basis_repr_apply, basis_repr_apply]
  simp only [ιMultiDual, ιMulti_family, pairingDual_ιMulti_apply, h]

/-- Antisymmetrization embeds every exterior power of a flat module into its tensor power, over
any commutative ring, without requiring the factorial to be invertible. -/
theorem toTensorPower_injective_of_flat [AddCommGroup M] [Module R M] [Module.Flat R M] {n : ℕ} :
    Function.Injective (toTensorPower R M n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨W, _, xW, rfl⟩ := exists_finite_mem_range_map x
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R W
  obtain ⟨x₀, rfl⟩ := map_surjective (n := n) hg xW
  set f : (Fin k → R) →ₗ[R] M := W.subtype ∘ₗ g
  have hfx : PiTensorProduct.map (fun _ : Fin n ↦ f) (toTensorPower R (Fin k → R) n x₀) = 0 := by
    have hcomp := LinearMap.congr_fun (toTensorPower_comp_map n f) x₀
    simp only [LinearMap.comp_apply, f, map_comp] at hcomp
    rw [← hcomp, hx]
  obtain ⟨l, a, f', hf', ha⟩ :=
    Module.Flat.exists_factorization_of_tensorPower_map_eq_zero f _ hfx
  have ha0 : map n a x₀ = 0 := toTensorPower_injective_fin <| by
    have hcomp := LinearMap.congr_fun (toTensorPower_comp_map n a) x₀
    simp only [LinearMap.comp_apply, ha] at hcomp
    rw [hcomp, map_zero]
  have hmap := LinearMap.congr_fun (map_comp (n := n) a f') x₀
  simp only [LinearMap.comp_apply, hf', f, map_comp, ha0, map_zero] at hmap
  exact hmap

end Antisymmetrization

/-! ### Exterior powers of equal degree -/

section OfEq

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior powers of equal degree are equal, and the identification renumbers the factors of an
exterior product. -/
theorem ofEq_ιMulti {n m : ℕ} (h : n = m) (v : Fin n → M) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) h) (ιMulti R n v) =
      ιMulti R m (v ∘ Fin.cast h.symm) := by
  subst h
  rfl

/-- In the exterior algebra, an exterior product renumbered along {name}`Fin.cast` is the exterior
product of the original family. This places an exterior product of {lean}`m` vectors in
$`\bigwedge^n M` for $`n = m` not definitionally. -/
theorem coe_ιMulti_comp_cast {n m : ℕ} (h : n = m) (v : Fin m → M) :
    (ιMulti R n (v ∘ Fin.cast h) : ExteriorAlgebra R M) = ExteriorAlgebra.ιMulti R m v := by
  subst h
  rfl

end OfEq

/-- A degree-zero exterior vector is the scalar empty product in the exterior algebra. -/
theorem coe_eq_algebraMap_zeroEquiv {K : Type*} [CommRing K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (a : ⋀[K]^0 V) :
    (a : ExteriorAlgebra K V) =
      algebraMap K (ExteriorAlgebra K V) (exteriorPower.zeroEquiv K V a) := by
  obtain ⟨r, rfl⟩ := (exteriorPower.zeroEquiv K V).symm.surjective a
  simp only [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul_of_tower,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
    map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one,
    Algebra.algebraMap_eq_smul_one]

/-- Applying {name}`ExteriorAlgebra.ι` to {lean}`exteriorPower.oneEquiv R M x` recovers {lean}`x`
inside {lean}`ExteriorAlgebra R M`. -/
@[simp]
theorem ι_oneEquiv [CommRing R] [AddCommGroup M] [Module R M] (x : ⋀[R]^1 M) :
    _root_.ExteriorAlgebra.ι R (oneEquiv R M x) = (x : _root_.ExteriorAlgebra R M) := by
  obtain ⟨m, rfl⟩ := (oneEquiv R M).symm.surjective x
  simp [oneEquiv_symm_apply, _root_.ExteriorAlgebra.ιMulti_apply]

end exteriorPower

/-! ### Exterior powers of linear equivalences -/

namespace LinearEquiv

variable [CommRing R] [AddCommGroup M] [Module R M] {N P : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- A linear equivalence $`e : M \simeq N` induces an equivalence
$`\bigwedge^n M \simeq \bigwedge^n N` of every exterior power, sending $`m_1 \land \cdots \land m_n`
to $`e m_1 \land \cdots \land e m_n` ({forward}`LinearEquiv.exteriorPower_apply_ιMulti`). The
inverse is the map induced by {lean}`e.symm`, so {forward}`LinearEquiv.exteriorPower_symm` holds by
definition. -/
@[expose] noncomputable def exteriorPower (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  .ofLinearMap (_root_.exteriorPower.map n e.toLinearMap)
    (_root_.exteriorPower.map n e.symm.toLinearMap)
    (by rw [← _root_.exteriorPower.map_comp]; simp)
    (by rw [← _root_.exteriorPower.map_comp]; simp)

/-- The underlying linear map is the map induced on exterior powers. -/
@[simp]
theorem exteriorPower_toLinearMap (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).toLinearMap = _root_.exteriorPower.map n e.toLinearMap :=
  (rfl)

@[simp]
theorem exteriorPower_apply_ιMulti (e : M ≃ₗ[R] N) (n : ℕ) (m : Fin n → M) :
    e.exteriorPower n (_root_.exteriorPower.ιMulti R n m) =
      _root_.exteriorPower.ιMulti R n (e ∘ m) :=
  _root_.exteriorPower.map_apply_ιMulti e.toLinearMap m

@[simp]
theorem exteriorPower_symm (e : M ≃ₗ[R] N) (n : ℕ) :
    (e.exteriorPower n).symm = e.symm.exteriorPower n :=
  (rfl)

/-- The map induced by a linear equivalence {lean}`e` inverts the map induced by {lean}`e.symm`: the
inverse law of {name}`LinearEquiv.exteriorPower`, stated for the underlying maps. -/
@[simp]
theorem _root_.exteriorPower.map_map_symm {n : ℕ} (e : M ≃ₗ[R] N) (x : ⋀[R]^n N) :
    _root_.exteriorPower.map n e.toLinearMap (_root_.exteriorPower.map n e.symm.toLinearMap x) =
      x :=
  (e.exteriorPower n).apply_symm_apply x

/-- The map induced by {lean}`e.symm` inverts the map induced by a linear equivalence {lean}`e`: the
inverse law of {name}`LinearEquiv.exteriorPower`, stated for the underlying maps. -/
@[simp]
theorem _root_.exteriorPower.map_symm_map {n : ℕ} (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    _root_.exteriorPower.map n e.symm.toLinearMap (_root_.exteriorPower.map n e.toLinearMap x) =
      x :=
  (e.exteriorPower n).symm_apply_apply x

@[simp]
theorem exteriorPower_refl (n : ℕ) :
    (LinearEquiv.refl R M).exteriorPower n = LinearEquiv.refl R _ :=
  toLinearMap_injective <| by simp

@[simp]
theorem exteriorPower_trans (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) (n : ℕ) :
    (e.trans e').exteriorPower n = (e.exteriorPower n).trans (e'.exteriorPower n) :=
  toLinearMap_injective <| by
    simp only [coe_trans, exteriorPower_toLinearMap, _root_.exteriorPower.map_comp]

/-- The induced equivalence of exterior powers acts by the exterior-algebra map. -/
@[simp]
theorem coe_exteriorPower_apply {R : Type u} [CommRing R]
    {U : Type w₁} [AddCommGroup U] [Module R U]
    {V : Type w₂} [AddCommGroup V] [Module R V]
    (e : U ≃ₗ[R] V) (n : ℕ) (a : ⋀[R]^n U) :
    (e.exteriorPower n a : ExteriorAlgebra R V) = ExteriorAlgebra.map e.toLinearMap a := by
  have h : e.exteriorPower n a = exteriorPower.map n e.toLinearMap a := by
    simpa only [LinearEquiv.coe_toLinearMap] using
      LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) a
  exact (congrArg (fun v : ⋀[R]^n V ↦ (v : ExteriorAlgebra R V)) h).trans
    (exteriorPower.coe_map _ _)

end LinearEquiv



/-! ### Exterior products with factors in a submodule -/

namespace Submodule

variable [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- An exterior product vanishes as soon as more of its factors than the rank of a finitely
generated submodule lie in that submodule, provided the exterior power is torsion-free, as it is
over a field or for a free module over a domain. -/
theorem ιMulti_eq_zero_of_finrank_lt {n : ℕ} [Module.IsTorsionFree R (⋀[R]^n M)]
    {x : Fin n → M} (P : Submodule R M) [Module.Finite R P] (s : Finset (Fin n))
    (hs : Module.finrank R P < s.card) (hx : ∀ i ∈ s, x i ∈ P) :
    exteriorPower.ιMulti R n x = 0 := by
  refine (exteriorPower.ιMulti R n).map_linearDependent x fun hli ↦ hs.not_ge ?_
  have hli' : LinearIndependent R (fun i : s ↦ (⟨x i, hx i i.property⟩ : P)) :=
    LinearIndependent.of_comp P.subtype (hli.comp _ Subtype.val_injective)
  simpa using hli'.fintype_card_le_finrank

/-- Let {lean}`P` be a finitely generated submodule and {lean}`s` a set of at least
$`\operatorname{rank} P` indices at which the factors of an exterior product lie in {lean}`P`, where
the exterior power is torsion-free. Then moving the factors at the other indices by vectors of
{lean}`P` does not change the product. -/
theorem ιMulti_eq_of_sub_mem {n : ℕ} [Module.IsTorsionFree R (⋀[R]^n M)] {x x' : Fin n → M}
    (P : Submodule R M) [Module.Finite R P] (s : Finset (Fin n))
    (hs : Module.finrank R P ≤ s.card) (hx : ∀ i ∈ s, x i ∈ P) (heq : ∀ i ∈ s, x' i = x i)
    (hsub : ∀ i ∉ s, x i - x' i ∈ P) :
    exteriorPower.ιMulti R n x = exteriorPower.ιMulti R n x' := by
  classical
  -- Replace the factors of `x` by those of `x'` one index at a time.
  suffices ∀ t : Finset (Fin n),
      exteriorPower.ιMulti R n (t.piecewise x' x) = exteriorPower.ιMulti R n x by
    simpa using (this Finset.univ).symm
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    set y := t.piecewise x' x
    have hyj : y j = x j := Finset.piecewise_eq_of_notMem _ _ _ hj
    rw [Finset.piecewise_insert, ← ih]
    by_cases hjs : j ∈ s
    · rw [heq j hjs, ← hyj, Function.update_eq_self]
    -- The factors at `s` and the factor `x j - x' j` at `j` are `card s + 1` vectors of `P`.
    have hzero : exteriorPower.ιMulti R n (Function.update y j (x j - x' j)) = 0 := by
      refine P.ιMulti_eq_zero_of_finrank_lt (insert j s) ?_ fun i hi ↦ ?_
      · rw [Finset.card_insert_of_notMem hjs]
        omega
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hsub i hjs
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hjs)]
          by_cases hit : i ∈ t <;> simp [y, hit, heq i hi, hx i hi]
    rw [AlternatingMap.map_update_sub, sub_eq_zero, ← hyj, Function.update_eq_self] at hzero
    exact hzero.symm

end Submodule

namespace TauCeti

namespace ExteriorAlgebra

variable [CommRing R] [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- An exterior product in the exterior algebra is unchanged by renumbering its factors along
{name}`Fin.cast`. -/
@[simp]
theorem ιMulti_comp_cast {n m : ℕ} (h : n = m) (v : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R n (v ∘ Fin.cast h) = _root_.ExteriorAlgebra.ιMulti R m v := by
  subst h
  rfl

/-- An exterior product with a number of factors equal to zero, but not definitionally $`0`, is the
empty product $`1`. -/
theorem ιMulti_of_eq_zero {n : ℕ} (h : n = 0) (v : Fin n → M) :
    _root_.ExteriorAlgebra.ιMulti R n v = 1 := by
  subst h
  exact _root_.ExteriorAlgebra.ιMulti_zero_apply v

/-- The exterior product of an appended family whose first part is empty is the exterior product
of the second part. -/
theorem ιMulti_append_of_eq_zero_left {n m : ℕ} (hn : n = 0) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R m b := by
  rw [← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_of_eq_zero hn, one_mul]

/-- The exterior product of an appended family whose second part is empty is the exterior product
of the first part. -/
theorem ιMulti_append_of_eq_zero_right {n m : ℕ} (hm : m = 0) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R n a := by
  rw [← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_of_eq_zero hm, mul_one]

/-- The exterior product of the image of an appended family under a linear map splits as the
product of the exterior products of the images of the two parts. -/
theorem ιMulti_comp_append {n m : ℕ} (f : M →ₗ[R] N) (a : Fin n → M) (b : Fin m → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + m) (f ∘ Fin.append a b) =
      _root_.ExteriorAlgebra.ιMulti R n (f ∘ a) * _root_.ExteriorAlgebra.ιMulti R m (f ∘ b) := by
  rw [← _root_.ExteriorAlgebra.map_apply_ιMulti, ← _root_.ExteriorAlgebra.ιMulti_mul_ιMulti,
    map_mul, _root_.ExteriorAlgebra.map_apply_ιMulti, _root_.ExteriorAlgebra.map_apply_ιMulti]

/-- Exterior products of two families renumbered along {name}`Fin.cast` multiply to the exterior
product of their concatenation. -/
theorem ιMulti_append_comp_cast {n₁ n₂ m₁ m₂ : ℕ} (x : Fin m₁ → M) (y : Fin m₂ → M)
    (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) :
    _root_.ExteriorAlgebra.ιMulti R (n₁ + n₂) (Fin.append (x ∘ Fin.cast h₁) (y ∘ Fin.cast h₂)) =
      _root_.ExteriorAlgebra.ιMulti R m₁ x * _root_.ExteriorAlgebra.ιMulti R m₂ y := by
  rw [← ιMulti_comp_cast h₁ x, ← ιMulti_comp_cast h₂ y, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- Renumbering both blocks of a concatenation along {name}`Fin.cast` does not change its exterior
product. -/
theorem ιMulti_append_comp_cast_eq {n₁ n₂ m₁ m₂ : ℕ} (x : Fin m₁ → M) (y : Fin m₂ → M)
    (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) :
    _root_.ExteriorAlgebra.ιMulti R (n₁ + n₂) (Fin.append (x ∘ Fin.cast h₁) (y ∘ Fin.cast h₂)) =
      _root_.ExteriorAlgebra.ιMulti R (m₁ + m₂) (Fin.append x y) := by
  rw [ιMulti_append_comp_cast, _root_.ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- Exterior products of {lean}`i` and {lean}`j` vectors commute up to the sign $`(-1)^{j \cdot i}`,
written with a scalar of the base ring rather than Mathlib's unit of $`\mathbb{Z}`
({name}`ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm`). -/
theorem ιMulti_mul_ιMulti_eq_neg_one_pow_smul {i j : ℕ} (u : Fin i → M) (v : Fin j → M) :
    _root_.ExteriorAlgebra.ιMulti R i u * _root_.ExteriorAlgebra.ιMulti R j v =
      (-1 : R) ^ (j * i) •
        (_root_.ExteriorAlgebra.ιMulti R j v * _root_.ExteriorAlgebra.ιMulti R i u) := by
  rw [_root_.ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]
  norm_num

/-- Exterior products of {lean}`i` and {lean}`j` vectors commute up to the sign $`(-1)^{j \cdot i}`
also in front of a further factor {lean}`x`:
$`u \land (v \land x) = (-1)^{j \cdot i} \cdot (v \land (u \land x))`. -/
theorem _root_.ExteriorAlgebra.ιMulti_mul_ιMulti_mul_eq_neg_one_pow_smul {i j : ℕ}
    (u : Fin i → M) (v : Fin j → M) (x : _root_.ExteriorAlgebra R M) :
    _root_.ExteriorAlgebra.ιMulti R i u * (_root_.ExteriorAlgebra.ιMulti R j v * x) =
      (-1 : R) ^ (j * i) •
        (_root_.ExteriorAlgebra.ιMulti R j v * (_root_.ExteriorAlgebra.ιMulti R i u * x)) := by
  rw [← mul_assoc, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, smul_mul_assoc,
    mul_assoc]

/-- Prepending a vector {lean}`m` to a pure wedge $`v_0 \land \cdots \land v_{n-1}` in
{lean}`ExteriorAlgebra R M` yields the pure wedge of {forward_lean}`Fin.cons m v`. -/
theorem _root_.ExteriorAlgebra.ι_mul_ιMulti (m : M) {n : ℕ} (v : Fin n → M) :
    _root_.ExteriorAlgebra.ι R m * _root_.ExteriorAlgebra.ιMulti R n v =
      _root_.ExteriorAlgebra.ιMulti R (n + 1) (Fin.cons m v) := by
  rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail, Fin.cons_comp_succ]

/-- Inside the exterior algebra, the image of the {lean}`n`th exterior power under the map induced
by {lean}`f` is the {lean}`n`th power of the degree-one image of the range of {lean}`f`. -/
theorem exteriorPower_map_map (n : ℕ) (f : M →ₗ[R] N) :
    (⋀[R]^n M).map (_root_.ExteriorAlgebra.map f).toLinearMap =
      ((LinearMap.range f).map (_root_.ExteriorAlgebra.ι R)) ^ n := by
  rw [_root_.ExteriorAlgebra.exteriorPower, Submodule.map_pow,
    _root_.ExteriorAlgebra.ι_range_map_map]

/-- The map of exterior algebras induced by a linear map preserves the exterior degree: it carries
$`\bigwedge^n M` into $`\bigwedge^n N`. -/
theorem _root_.LinearMap.exteriorAlgebra_map_mem_exteriorPower (f : M →ₗ[R] N) {n : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    _root_.ExteriorAlgebra.map f x ∈ ⋀[R]^n N := by
  simpa only [exteriorPower.coe_map] using (exteriorPower.map n f ⟨x, hx⟩).property

/-- A vector lies in the first exterior power. -/
theorem ι_mem_exteriorPower_one (m : M) : _root_.ExteriorAlgebra.ι R m ∈ ⋀[R]^1 M := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ m

/-- An element of the first exterior power is the vector {name}`ExteriorAlgebra.ιInv` reads off from
it. -/
theorem ι_ιInv_of_mem_exteriorPower_one {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^1 M) :
    _root_.ExteriorAlgebra.ι R (_root_.ExteriorAlgebra.ιInv x) = x := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_one] at hx
  obtain ⟨m, rfl⟩ := hx
  rw [_root_.ExteriorAlgebra.ι_leftInverse]

/-- *Graded commutativity of the exterior algebra.* Elements of the {lean}`i`th and {lean}`j`th
exterior powers commute up to the sign $`(-1)^{j \cdot i}`. -/
theorem mul_eq_neg_one_pow_smul_mul_of_mem {i j : ℕ} {x y : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) : x * y = (-1 : R) ^ (j * i) • (y * x) := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ιMulti_mul_ιMulti_eq_neg_one_pow_smul u v
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_mul, h, h', mul_add, smul_add]
  | add_right _ _ _ _ _ _ h h' => rw [mul_add, h, h', add_mul, smul_add]
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc, h, mul_smul_comm, smul_comm]
  | smul_right r _ _ _ _ h => rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

/-- *Elements of even exterior degree are central.* An element of $`\bigwedge^i M` with {lean}`i`
even commutes with every element of the exterior algebra. -/
theorem mem_center_of_mem_of_even {i : ℕ} {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M)
    (hi : Even i) : x ∈ Subalgebra.center R (_root_.ExteriorAlgebra R M) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using _root_.ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x
  | ι m =>
    rw [mul_eq_neg_one_pow_smul_mul_of_mem (ι_mem_exteriorPower_one m) hx,
      (hi.mul_right 1).neg_one_pow, one_smul]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

/-- Left multiplication by a vector raises the exterior degree by one: it carries the {lean}`n`-th
exterior power into the $`(n + 1)`-th. -/
theorem ι_mul_mem_exteriorPower (m : M) {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) :
    _root_.ExteriorAlgebra.ι R m * x ∈ ⋀[R]^(n + 1) M := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) hx

/-- The product $`\iota m_1 \iota m_2` of two vectors lies in the second exterior power. -/
theorem ι_mul_ι_mem_exteriorPower_two (m₁ m₂ : M) :
    _root_.ExteriorAlgebra.ι R m₁ * _root_.ExteriorAlgebra.ι R m₂ ∈ ⋀[R]^2 M :=
  ι_mul_mem_exteriorPower m₁ (ι_mem_exteriorPower_one m₂)

/-- Every basis element {lean}`b.ExteriorAlgebra S` of {lean}`ExteriorAlgebra R M` lies in the
homogeneous exterior power {lean}`⋀[R]^S.card M` of degree {lean}`S.card`. -/
theorem _root_.ExteriorAlgebra.basis_mem_exteriorPower {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (S : Finset I) :
    b.ExteriorAlgebra S ∈ ⋀[R]^S.card M := by
  rw [_root_.ExteriorAlgebra.basis_eq_coe_basis b ⟨S, rfl⟩]
  exact (b.exteriorPower S.card ⟨S, rfl⟩).property

/-- *The exterior-basis coordinates of an element of $`\bigwedge^n M`* at an index set of
cardinality {lean}`n` are its coordinates in the basis {lean}`b.exteriorPower n` of
$`\bigwedge^n M`. -/
@[simp]
theorem _root_.Module.Basis.exteriorAlgebra_repr_coe {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) {n : ℕ} (x : ⋀[R]^n M) (s : Set.powersetCard I n) :
    b.ExteriorAlgebra.repr x s = (b.exteriorPower n).repr x s := by
  -- `b.ExteriorAlgebra` is the collected basis of the components `b.exteriorPower n`,
  -- reindexed along `Set.powersetCard.prodEquiv`, which sends `⟨n, s⟩` to `s`.
  rw [Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply,
    (Set.powersetCard.prodEquiv.symm_apply_eq (x := s) (y := ⟨n, s⟩)).mpr
      (Set.powersetCard.prodEquiv_apply ⟨n, s⟩).symm,
    DirectSum.IsInternal.collectedBasis_repr_of_mem _ _ x.property, Subtype.coe_eta]

/-- *The exterior-basis coordinates of an element of $`\bigwedge^n M`* vanish at every index set
whose cardinality is not {lean}`n`. -/
theorem _root_.Module.Basis.exteriorAlgebra_repr_coe_of_card_ne {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) {n : ℕ} (x : ⋀[R]^n M) {s : Finset I} (hs : s.card ≠ n) :
    b.ExteriorAlgebra.repr x s = 0 := by
  rw [Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply,
    Set.powersetCard.prodEquiv_symm_apply]
  exact DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ hs.symm x.property

/-- An element of $`\bigwedge M` lies in $`\bigwedge^n M` exactly when its only nonzero coordinates
in the exterior basis {lean}`b.ExteriorAlgebra` are at subsets with {lean}`n` elements. -/
theorem _root_.Module.Basis.mem_exteriorPower_iff_exteriorAlgebra_repr {I : Type*}
    [LinearOrder I] (b : Module.Basis I R M) {n : ℕ} {x : _root_.ExteriorAlgebra R M} :
    x ∈ ⋀[R]^n M ↔ ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s.card = n := by
  refine ⟨fun hx s hs => by_contra fun hn => hs (b.exteriorAlgebra_repr_coe_of_card_ne ⟨x, hx⟩ hn),
    fun h => ?_⟩
  rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun s hs =>
    Submodule.smul_mem _ _ (h s hs ▸ _root_.ExteriorAlgebra.basis_mem_exteriorPower b s)

/-- Two semilinear maps out of {lean}`ExteriorAlgebra R M` that agree on all homogeneous exterior
powers $`\bigwedge_R^p M` are equal. -/
theorem linearMap_ext_exteriorPower {S P : Type*} [Semiring S] [AddCommMonoid P] [Module S P]
    {σ : R →+* S} {f g : _root_.ExteriorAlgebra R M →ₛₗ[σ] P}
    (h : ∀ {p : ℕ} (x : ⋀[R]^p M), f x = g x) : f = g := by
  refine LinearMap.ext fun s ↦ ?_
  induction s using DirectSum.Decomposition.inductionOn fun p ↦ ⋀[R]^p M with
  | zero => simp
  | add s₁ s₂ hs₁ hs₂ => simp [hs₁, hs₂]
  | @homogeneous p s => exact h s

/-- Two bilinear or sesquilinear maps
{lean}`ExteriorAlgebra R M →ₛₗ[σ₁] ExteriorAlgebra R M →ₛₗ[σ₂] P` that agree on all homogeneous
pairs $`\bigwedge_R^p M \times \bigwedge_R^q M` are equal. -/
theorem linearMap_ext₂_exteriorPower {S₁ S₂ P : Type*} [Semiring S₁] [Semiring S₂]
    [AddCommMonoid P] [Module S₁ P] [Module S₂ P] [SMulCommClass S₂ S₁ P]
    {σ₁ : R →+* S₁} {σ₂ : R →+* S₂}
    {F G : _root_.ExteriorAlgebra R M →ₛₗ[σ₁] _root_.ExteriorAlgebra R M →ₛₗ[σ₂] P}
    (h : ∀ {p q : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^q M), F x y = G x y) : F = G :=
  linearMap_ext_exteriorPower fun x ↦ linearMap_ext_exteriorPower fun y ↦ h x y

/-- Exterior multiplication $`v \mapsto m \land v` by a vector {lean}`m`, from the {lean}`n`-th
exterior power to the $`(n + 1)`-th. Mathlib's wedge product
$`\bigwedge^1 M \times \bigwedge^n M \to \bigwedge^{1+n} M` is the same product with values in
degree $`1 + n`, which is not definitionally $`n + 1`; this form composes with maps out
of $`\bigwedge^{n+1} M`. -/
def wedgeLeft (m : M) (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R m)).restrict fun _ hx ↦
    ι_mul_mem_exteriorPower m hx

/-- {lean}`wedgeLeft (R := R) m n` is left multiplication by $`\iota R m` in the exterior algebra.
-/
@[simp]
theorem coe_wedgeLeft_apply (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    (wedgeLeft m n x : _root_.ExteriorAlgebra R M) = _root_.ExteriorAlgebra.ι R m * x :=
  (rfl)

/-- {lean}`wedgeLeft (R := R) m n` prepends {lean}`m` to a wedge product of vectors:
$`m \land (v_0 \land \cdots \land v_{n-1})`. -/
@[simp]
theorem wedgeLeft_ιMulti (m : M) (n : ℕ) (v : Fin n → M) :
    wedgeLeft m n (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti R (n + 1) (Fin.cons m v) := by
  ext
  simp [_root_.ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

/-- Wedging twice with the same vector gives zero, $`m \land m \land v = 0`: exterior multiplication
by {lean}`m` is a differential on the exterior powers. -/
@[simp]
theorem wedgeLeft_comp_wedgeLeft (m : M) (n : ℕ) :
    wedgeLeft (R := R) m (n + 1) ∘ₗ wedgeLeft m n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [← mul_assoc]

variable (R M) in
/-- Exterior multiplication $`(m, v) \mapsto m \land v` as a bilinear map, linear in the vector $`m`
as well as in $`v`. -/
def wedgeLeftₗ (n : ℕ) : M →ₗ[R] ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  LinearMap.mk₂ R (fun m x ↦ wedgeLeft m n x)
    (fun _ _ _ ↦ Subtype.ext <| by simp [add_mul])
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)

@[simp]
theorem wedgeLeftₗ_apply (n : ℕ) (m : M) : wedgeLeftₗ R M n m = wedgeLeft m n :=
  (rfl)

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- *Exterior multiplication by a nonzero vector kills a nonzero $`(k + 1)`-vector* when
$`k < \dim V`: for $`v_1, \ldots, v_k` completing {lean}`x` to a linearly independent family, the
$`(k + 1)`-vector $`x \land v_1 \land \cdots \land v_k` is nonzero and
$`x \land x \land v_1 \land \cdots \land v_k = 0`. -/
theorem exists_ne_zero_wedgeLeft_eq_zero {x : V} (hx : x ≠ 0) {k : ℕ}
    (hk : k < Module.rank K V) :
    ∃ ω : ⋀[K]^(k + 1) V, ω ≠ 0 ∧ wedgeLeft x (k + 1) ω = 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_cons_of_ne_zero_of_lt_rank hx hk
  refine ⟨exteriorPower.ιMulti K (k + 1) (Fin.cons x v),
    (exteriorPower.ιMulti_ne_zero_iff _).2 hv, ?_⟩
  rw [wedgeLeft_ιMulti]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) (by simp) (by simp)

end Field

end ExteriorAlgebra

namespace exteriorPower

section

/-- A positive exterior power of an infinite-rank free module over a nontrivial commutative ring is
not finitely generated: it has a basis indexed by the {lean}`n`-element subsets of a basis index
set. -/
theorem _root_.exteriorPower.not_finite_of_not_finite {R V : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V] (hV : ¬ Module.Finite R V) {n : ℕ}
    (hn : n ≠ 0) : ¬ Module.Finite R (⋀[R]^n V) := by
  intro h
  classical
  have ⟨I, b⟩ := Module.Free.exists_basis R V
  have : Infinite I := by
    by_contra hI
    have := not_infinite_iff_finite.1 hI
    exact hV (Module.Finite.of_basis b)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have : NeZero n := ⟨hn⟩
  have := Module.Finite.finite_basis (b.exteriorPower n)
  exact not_finite (Set.powersetCard I n)

end

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Over a field, the image of the {lean}`n`th exterior power of {lean}`V` under the map induced by
an injective linear map has dimension $`\binom{\dim V}{n}`. For an infinite-dimensional {lean}`V`,
where {name}`Module.finrank` takes the junk value $`0`, both sides are $`1` in degree $`0` and $`0`
otherwise. -/
theorem finrank_range_map {f : V →ₗ[K] W} (hf : Function.Injective f) (n : ℕ) :
    Module.finrank K (LinearMap.range (_root_.exteriorPower.map n f)) =
      (Module.finrank K V).choose n := by
  rw [LinearMap.finrank_range_of_inj (_root_.exteriorPower.map_injective_field hf)]
  by_cases hV : Module.Finite K V
  · exact _root_.exteriorPower.finrank_eq K V n
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [(_root_.exteriorPower.zeroEquiv K V).finrank_eq, Module.finrank_self,
      Nat.choose_zero_right]
  · rw [Module.finrank_of_not_finite (_root_.exteriorPower.not_finite_of_not_finite hV hn.ne'),
      Module.finrank_of_not_finite hV, Nat.choose_eq_zero_of_lt hn]

/-- Over a field, a vector lies in the span of a linearly independent family of {lean}`n` vectors
exactly when its product with the exterior product of the family vanishes in the exterior algebra.
-/
theorem mem_span_range_iff_ι_mul_ιMulti_eq_zero {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) (w : V) :
    w ∈ Submodule.span K (Set.range v) ↔
      _root_.ExteriorAlgebra.ι K w * (_root_.exteriorPower.ιMulti K n v : ExteriorAlgebra K V) =
        0 := by
  have hcons : w ∈ Submodule.span K (Set.range v) ↔
      ¬LinearIndependent K (Fin.cons w v : Fin (n + 1) → V) := by
    rw [linearIndependent_finCons]
    tauto
  rw [hcons, ← _root_.exteriorPower.ιMulti_ne_zero_iff, not_not, ← ZeroMemClass.coe_eq_zero,
    _root_.exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_succ_apply,
    _root_.exteriorPower.ιMulti_apply_coe]
  simp [Matrix.vecTail, Function.comp_def]

/-- If $`v_1, \ldots, v_n` span {lean}`M`, then the wedge $`v_1 \land \cdots \land v_n` spans
$`\bigwedge^n M`. -/
theorem span_singleton_ιMulti_eq_top_of_span_eq_top [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R {_root_.exteriorPower.ιMulti R n v} = ⊤ := by
  refine eq_top_iff.2 ((_root_.exteriorPower.ιMulti_family_span_of_span R (n := n) hv).symm.le.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨s, rfl⟩
  rw [_root_.exteriorPower.ιMulti_family_eq_ιMulti]
  exact Submodule.mem_span_singleton_self _

/-- Over a field, {lean}`n` vectors of an {lean}`n`-dimensional vector space span it exactly when
their wedge spans $`\bigwedge^n V`. -/
theorem span_singleton_ιMulti_eq_top_iff [Module.Finite K V] {n : ℕ}
    (hV : Module.finrank K V = n) (v : Fin n → V) :
    Submodule.span K {_root_.exteriorPower.ιMulti K n v} = ⊤ ↔
      Submodule.span K (Set.range v) = ⊤ := by
  refine ⟨fun h ↦ ?_, span_singleton_ιMulti_eq_top_of_span_eq_top⟩
  -- `⋀ⁿ V` is nonzero: it contains the wedge of a basis
  let b := Module.finBasisOfFinrankEq K V hV
  have hne : _root_.exteriorPower.ιMulti K n v ≠ 0 := by
    intro h0
    rw [h0, Set.singleton_zero, Submodule.span_zero] at h
    exact (_root_.exteriorPower.ιMulti_ne_zero_iff (⇑b)).2 b.linearIndependent
      (Submodule.eq_bot_iff _ |>.1 h.symm _ Submodule.mem_top)
  exact ((_root_.exteriorPower.ιMulti_ne_zero_iff v).1 hne).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, hV])

end exteriorPower

end TauCeti
