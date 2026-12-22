/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import TauCeti.Algebra.Group.PowMonoidHom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.FreeModule.ModN
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal elementary-2 quotient $`G / G^2` of a commutative group

For a commutative group $`G`, the quotient by its subgroup of squares, $`G / G^2`, has every element
of order dividing $`2`, so it is a vector space over {forward_lean}`𝔽₂ = ZMod 2`. When $`G` is
finite its dimension is the *2-rank* of $`G`. This file develops that construction at the level of
an arbitrary commutative group; the genus-theory specialization to a class group lives in
{module -checked}`TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient`, and the square-class group
$`K^x / (K^x)^2` of {module -checked}`TauCeti.FieldTheory.SquareClassGroup.Basic` is the same
construction for $`G = K^x`.

⚠ This quotient is the *maximal elementary-2 quotient* of $`G`, _not_ its 2-torsion subgroup
$`\{g \mid g^2 = 1\}`. The two are different objects — a quotient and a subgroup — but for a finite
group they have the same cardinality, because the squaring endomorphism $`g \mapsto g^2` has $`G^2`
as its range and the 2-torsion as its kernel, and a finite group has the same cardinality as the
product of the range and kernel of any endomorphism. We keep the two distinct in names and
statements and record the cardinality identity as
{forward (full := TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion)}`card_elementaryTwoQuotient_eq_card_twoTorsion`.

This file uses Mathlib's additive quotient {forward_lean (ns := TauCeti)}`ModN (Additive G) 2` and
adds multiplicative-square names around it. The cardinality identity is still expressed through the
squaring homomorphism $`\operatorname{powMonoidHom}(2)` and {name}`Subgroup.index_range`.

## Main definitions and results

* {forward}`TauCeti.ElementaryTwoQuotient`: the quotient $`G / G^2`, a {lean}`ZMod 2`-module.
* {forward}`TauCeti.elementaryTwoQuotientMkAdd`, {forward}`TauCeti.elementaryTwoQuotientMk`, and
  {forward}`TauCeti.elementaryTwoQuotientMk_eq_zero_iff`: the quotient map and the class of an
  element, trivial iff the element is a square;
  {forward (full := TauCeti.elementaryTwoQuotientMk_mul)}`elementaryTwoQuotientMk_mul`,
  {forward (full := TauCeti.elementaryTwoQuotientMk_one)}`elementaryTwoQuotientMk_one`,
  {forward (full := TauCeti.elementaryTwoQuotientMk_inv)}`elementaryTwoQuotientMk_inv`,
  {forward (full := TauCeti.elementaryTwoQuotientMk_div)}`elementaryTwoQuotientMk_div`,
  {forward (full := TauCeti.elementaryTwoQuotientMk_pow)}`elementaryTwoQuotientMk_pow`,
  {forward (full := TauCeti.elementaryTwoQuotientMk_zpow)}`elementaryTwoQuotientMk_zpow`, and
  {forward (full := TauCeti.elementaryTwoQuotientMk_prod)}`elementaryTwoQuotientMk_prod` record its
  additivity.
* {forward}`TauCeti.elementaryTwoQuotientMk_surjective` and
  {forward}`TauCeti.elementaryTwoQuotientMk_eq_iff`: the class map is surjective, and two elements
  have the same class iff they differ by a square.
* {forward}`TauCeti.elementaryTwoQuotientLiftEquiv` and
  {forward}`TauCeti.elementaryTwoQuotientLinearLiftEquiv`: the universal property for maps out of
  $`G/G^2`, inherited from {name}`ModN.liftEquiv`, with
  {forward}`TauCeti.elementaryTwoQuotientLinearLiftEquiv_symm_mk` as its computation rule.
* {forward}`TauCeti.elementaryTwoQuotientMap` and {forward}`TauCeti.elementaryTwoQuotientCongr`:
  transport along homomorphisms and equivalences of commutative groups, the case $`n = 2` of
  {name}`ModN.map` and {name}`ModN.congr`.
* {forward}`TauCeti.elementaryTwoQuotientMap_apply_eq_self_of_isSquare_div`,
  {forward}`TauCeti.elementaryTwoQuotientMap_apply_eq_self_of_apply_eq_inv`, and
  {forward}`TauCeti.elementaryTwoQuotientCongr_apply_eq_self_of_apply_eq_inv`: inversion acts
  trivially on the elementary-2 quotient.
* {forward}`TauCeti.elementaryTwoQuotientEquivSquareQuotient`: the equivalence between Mathlib's
  {name}`ModN` model and the quotient by the additive form of $`G^2`.
* {forward}`TauCeti.card_elementaryTwoQuotient_eq_index_square`: the quotient cardinality as the
  index of the subgroup of squares.
* {forward}`TauCeti.card_elementaryTwoQuotientMk_fiber` and
  {forward}`TauCeti.card_elementaryTwoQuotientMk_fiber_mul_card`: every square class has $`|G^2|`
  elements, so $`|\text{fibre}| \cdot |G/G^2| = |G|`.
* {forward}`TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion`:
  $`|G/G^2| = |\{g \mid g^2 = 1\}|`.
* {forward}`TauCeti.card_le_card_elementaryTwoQuotient_of_forall_sq_eq_one` and
  {forward}`TauCeti.le_twoRank_of_card_eq_two_pow`: a subgroup of exponent dividing two bounds the
  elementary-2 quotient, hence the 2-rank, from below.
* {forward}`TauCeti.sq_eq_one_of_card_elementaryTwoQuotient_eq_card`: a finite group as large as
  $`G/G^2` has exponent dividing two.
* {forward}`TauCeti.twoRank` and {forward}`TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank`:
  the 2-rank, with $`|G/G^2| = 2^{\operatorname{twoRank}}`, and
  {forward}`TauCeti.twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow` its inversion
  ($`|G/G^2| = 2^n \to \operatorname{twoRank}(G) = n`).
* {forward}`TauCeti.card_elementaryTwoQuotient_of_odd_card` and
  {forward}`TauCeti.twoRank_of_odd_card`: a group of odd order has a single square class.
* {forward}`TauCeti.card_elementaryTwoQuotient_dvd_card` and
  {forward}`TauCeti.two_pow_twoRank_dvd_card`: the quotient cardinality and its rank form divide
  $`|G|`.
* {forward}`TauCeti.twoRank_eq_of_mulEquiv` and {forward}`TauCeti.twoRank_le_twoRank_of_surjective`:
  the 2-rank is invariant under isomorphisms and monotonic under surjections.
* {forward}`MonoidHom.ker_elementaryTwoQuotientMap_eq_range_elementaryTwoQuotientMap`: elementary-2
  quotients preserve exactness at $`G` of $`F \to G \to H \to 1`.
* {forward}`MonoidHom.twoRank_add_finrank_ker_elementaryTwoQuotientMap`: a surjection drops the
  2-rank by the dimension of the kernel of the induced map on elementary-2 quotients.
* {forward}`MonoidHom.twoRank_le_twoRank_add_of_card_ker_le_two_pow`: a surjection with a kernel of
  order at most $`2^n` drops the 2-rank by at most $`n`, via
  {forward}`MonoidHom.card_ker_elementaryTwoQuotientMap_le_card_ker`.
* {forward}`MonoidHom.twoRank_eq_twoRank_iff_ker_le_square`: a surjection keeps the 2-rank exactly
  when its kernel consists of squares.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G]

/-- *The maximal elementary-2 quotient $`G / G^2`* of a commutative group, written additively on
{lean}`Additive G`. -/
abbrev ElementaryTwoQuotient : Type _ :=
  ModN (Additive G) 2

instance [Finite G] : Finite (ElementaryTwoQuotient G) :=
  Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)

variable {G}

/--
The quotient homomorphism {lean}`Additive G →+ ElementaryTwoQuotient G` onto $`G / G^2`, exposed in
the {name}`ModN` additive form.
-/
def elementaryTwoQuotientMkAdd : Additive G →+ ElementaryTwoQuotient G :=
  ModN.mkQ 2

/-- The class of an element of {lean}`G` in the maximal elementary-2 quotient $`G / G^2`. -/
def elementaryTwoQuotientMk (g : G) : ElementaryTwoQuotient G :=
  elementaryTwoQuotientMkAdd (Additive.ofMul g)

/-- The class map $`G \to G/G^2` is the quotient map of the {name}`ModN` model: the class of
{lean}`g` is the image of {lean}`Additive.ofMul g` under the quotient by the doubling submodule.
This exposes the {name}`ModN` representative so downstream files can match $`G/G^2` against
Mathlib's quotient-by-range API. -/
theorem elementaryTwoQuotientMk_eq_mkQ (g : G) :
    elementaryTwoQuotientMk g = Submodule.Quotient.mk (Additive.ofMul g) := by
  rw [elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd, ModN.mkQ]
  rfl

/-- The class of {lean}`g` in $`G/G^2` is the image of {lean}`Additive.ofMul g` under Mathlib's
quotient map {lean}`(ModN.mkQ 2 : Additive G →+ ModN (Additive G) 2)`. -/
theorem elementaryTwoQuotientMk_eq_modNMkQ (g : G) :
    elementaryTwoQuotientMk g = ModN.mkQ 2 (Additive.ofMul g) := by
  rw [elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd]

/-- An element of {lean}`Additive G` lies in the doubling submodule
$`\operatorname{range}(\operatorname{lsmul}(\mathbb{Z}, \_, 2))` iff its multiplicative form is a
square. This is the shared core relating the {name}`ModN`/{name}`LinearMap.lsmul` model of the
quotient to the multiplicative subgroup of squares, used both by the zero-characterization and by
the subgroup identification, and is kept private to the file. -/
private theorem mem_range_lsmul_two_iff (a : Additive G) :
    a ∈ LinearMap.range (LinearMap.lsmul ℤ (Additive G) ↑(2 : ℕ)) ↔
      IsSquare (Additive.toMul a) := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Additive.toMul b, ?_⟩
    have hmul := congr_arg Additive.toMul hb
    simpa [toMul_zsmul, zpow_two, pow_two] using hmul.symm
  · rintro ⟨b, hb⟩
    refine ⟨Additive.ofMul b, ?_⟩
    apply Additive.toMul.injective
    simpa [toMul_zsmul, zpow_two, pow_two] using hb.symm

/-- An element has trivial class in $`G / G^2` iff it is a square. -/
@[simp] theorem elementaryTwoQuotientMk_eq_zero_iff (g : G) :
    elementaryTwoQuotientMk g = 0 ↔ IsSquare g := by
  -- `elementaryTwoQuotientMk g = ModN.mkQ 2 (ofMul g)` is the quotient map of `ofMul g`, so it
  -- vanishes iff `ofMul g` lies in the doubling subgroup `range (lsmul ℤ _ 2)`.
  rw [elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd, ModN.mkQ]
  simp only [AddMonoidHom.coe_ofClass, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_range_lsmul_two_iff (Additive.ofMul g)

/-- The universal property of $`G/G^2` for additive homomorphisms: maps out of the quotient are
additive homomorphisms from {lean}`Additive G` whose values are killed by $`2`. -/
protected def elementaryTwoQuotientLiftEquiv [AddMonoid M] : (ElementaryTwoQuotient G →+ M) ≃
      {φ : Additive G →+ M // ∀ g, 2 • φ g = 0} :=
  ModN.liftEquiv

/-- The universal property of $`G/G^2` for {lean}`ZMod 2`-linear maps: linear maps out of the
quotient are additive homomorphisms from {lean}`Additive G` whose values are killed by $`2`. -/
protected def elementaryTwoQuotientLinearLiftEquiv [AddCommGroup H] [Module (ZMod 2) H] :
    (ElementaryTwoQuotient G →ₗ[ZMod 2] H) ≃ {φ : Additive G →+ H // ∀ g, 2 • φ g = 0} :=
  ModN.liftEquiv'

/-- The linear map obtained from the universal property of $`G/G^2` evaluates on the class of
{lean}`g` as the original additive homomorphism evaluates on {lean}`Additive.ofMul g`. -/
@[simp] theorem elementaryTwoQuotientLinearLiftEquiv_symm_mk [AddCommGroup H]
    [Module (ZMod 2) H] (φ : Additive G →+ H) (hφ : ∀ g, 2 • φ g = 0) (g : G) :
    (TauCeti.elementaryTwoQuotientLinearLiftEquiv.symm ⟨φ, hφ⟩)
        (elementaryTwoQuotientMk g) = φ (Additive.ofMul g) := by
  rfl

/-- The class map to $`G / G^2` sends a product to the sum of the classes. -/
@[simp] theorem elementaryTwoQuotientMk_mul (g h : G) :
    elementaryTwoQuotientMk (g * h) = elementaryTwoQuotientMk g + elementaryTwoQuotientMk h := by
  simp only [elementaryTwoQuotientMk, ofMul_mul, AddMonoidHom.map_add]

/-- The class map to $`G / G^2` sends $`1` to $`0`. -/
@[simp] theorem elementaryTwoQuotientMk_one : elementaryTwoQuotientMk (1 : G) = 0 := by
  simp only [elementaryTwoQuotientMk, ofMul_one, AddMonoidHom.map_zero]

/-- The class map to $`G / G^2` sends inverses to negatives. -/
@[simp] theorem elementaryTwoQuotientMk_inv (g : G) :
    elementaryTwoQuotientMk g⁻¹ = -elementaryTwoQuotientMk g := by
  simp only [elementaryTwoQuotientMk, ofMul_inv, map_neg]

/-- The class map to $`G / G^2` sends quotients to differences. -/
@[simp] theorem elementaryTwoQuotientMk_div (g h : G) :
    elementaryTwoQuotientMk (g / h) = elementaryTwoQuotientMk g - elementaryTwoQuotientMk h := by
  simp only [elementaryTwoQuotientMk, ofMul_div, map_sub]

/-- The class map to $`G / G^2` sends powers to scalar multiples. -/
@[simp] theorem elementaryTwoQuotientMk_pow (g : G) (n : ℕ) :
    elementaryTwoQuotientMk (g ^ n) = n • elementaryTwoQuotientMk g := by
  simp only [elementaryTwoQuotientMk, ofMul_pow, map_nsmul]

/-- The class map to $`G / G^2` sends integer powers to scalar multiples. -/
@[simp] theorem elementaryTwoQuotientMk_zpow (g : G) (n : ℤ) :
    elementaryTwoQuotientMk (g ^ n) = n • elementaryTwoQuotientMk g := by
  simp only [elementaryTwoQuotientMk, ofMul_zpow, map_zsmul]

/-- The class map to $`G / G^2` sends a finite product to the sum of the classes. -/
theorem elementaryTwoQuotientMk_prod {ι : Type*} (S : Finset ι) (g : ι → G) :
    elementaryTwoQuotientMk (∏ i ∈ S, g i) = ∑ i ∈ S, elementaryTwoQuotientMk (g i) := by
  simp only [elementaryTwoQuotientMk, ofMul_prod]
  rw [map_sum]

/-- Every element of $`G / G^2` is the class of some element of {lean}`G`. -/
theorem elementaryTwoQuotientMk_surjective :
    Function.Surjective (elementaryTwoQuotientMk : G → ElementaryTwoQuotient G) := by
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Additive.toMul a, rfl⟩

/-- Two elements have the same class in $`G / G^2` iff they differ by a square. -/
theorem elementaryTwoQuotientMk_eq_iff (g h : G) :
    elementaryTwoQuotientMk g = elementaryTwoQuotientMk h ↔ IsSquare (g / h) := by
  rw [← elementaryTwoQuotientMk_eq_zero_iff, elementaryTwoQuotientMk_div, sub_eq_zero]

variable {H : Type*} [CommGroup H]

/-- A homomorphism of commutative groups induces a {lean}`ZMod 2`-linear map on maximal elementary-2
quotients. -/
noncomputable def elementaryTwoQuotientMap (f : G →* H) :
    ElementaryTwoQuotient G →ₗ[ZMod 2] ElementaryTwoQuotient H :=
  ModN.map (MonoidHom.toAdditive f) 2

/-- The induced map on $`G/G^2` sends the class of {lean}`g` to the class of {lean}`f g`. -/
@[simp] theorem elementaryTwoQuotientMap_mk (f : G →* H) (g : G) :
    elementaryTwoQuotientMap f (elementaryTwoQuotientMk g) =
      elementaryTwoQuotientMk (f g) := by
  simp [elementaryTwoQuotientMap, elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd]

/-- A surjective homomorphism of commutative groups induces a surjective map on their maximal
elementary-2 quotients. -/
theorem elementaryTwoQuotientMap_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (elementaryTwoQuotientMap f) := by
  intro y
  obtain ⟨h, rfl⟩ := elementaryTwoQuotientMk_surjective (G := H) y
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨elementaryTwoQuotientMk g, elementaryTwoQuotientMap_mk f g⟩

/-- The map induced by the identity homomorphism fixes each class in the elementary-2 quotient. -/
@[simp] theorem elementaryTwoQuotientMap_id_apply (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientMap (MonoidHom.id G) x = x := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  simp

/-- A group endomorphism induces the identity on the maximal elementary-2 quotient if it sends
each element to the same square class. -/
theorem elementaryTwoQuotientMap_apply_eq_self_of_isSquare_div (f : G →* G)
    (hf : ∀ g, IsSquare (f g / g)) (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientMap f x = x := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  rw [elementaryTwoQuotientMap_mk]
  exact (elementaryTwoQuotientMk_eq_iff _ _).2 (hf g)

/-- A group endomorphism that acts pointwise by inversion induces the identity on the maximal
elementary-2 quotient. This is the abstract step used when quadratic conjugation acts on an ideal
class group by inversion. -/
theorem elementaryTwoQuotientMap_apply_eq_self_of_apply_eq_inv (f : G →* G)
    (hf : ∀ g, f g = g⁻¹) (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientMap f x = x := by
  apply elementaryTwoQuotientMap_apply_eq_self_of_isSquare_div f _ x
  intro g
  refine ⟨g⁻¹, ?_⟩
  rw [hf, div_eq_mul_inv]

variable {K : Type*} [CommGroup K]

/-- Induced maps on elementary-2 quotients compose pointwise. -/
@[simp] theorem elementaryTwoQuotientMap_comp_apply (f : G →* H) (g : H →* K)
    (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientMap (g.comp f) x =
      elementaryTwoQuotientMap g (elementaryTwoQuotientMap f x) := by
  obtain ⟨a, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  simp

/-- A multiplicative equivalence of commutative groups induces a {lean}`ZMod 2`-linear equivalence
of their maximal elementary-2 quotients. -/
noncomputable def elementaryTwoQuotientCongr (e : G ≃* H) :
    ElementaryTwoQuotient G ≃ₗ[ZMod 2] ElementaryTwoQuotient H :=
  ModN.congr (MulEquiv.toAdditive e) 2

/-- The induced equivalence on $`G/G^2` sends the class of {lean}`g` to the class of {lean}`e g`. -/
@[simp] theorem elementaryTwoQuotientCongr_mk (e : G ≃* H) (g : G) :
    elementaryTwoQuotientCongr e (elementaryTwoQuotientMk g) = elementaryTwoQuotientMk (e g) := by
  simp [elementaryTwoQuotientCongr, elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd]

/-- The inverse induced equivalence on $`G/G^2` sends the class of {lean}`h` to the class of
{lean}`e.symm h`. -/
@[simp] theorem elementaryTwoQuotientCongr_symm_mk (e : G ≃* H) (h : H) :
    (elementaryTwoQuotientCongr e).symm (elementaryTwoQuotientMk h) =
      elementaryTwoQuotientMk (e.symm h) := by
  simp [elementaryTwoQuotientCongr, elementaryTwoQuotientMk, elementaryTwoQuotientMkAdd]

/-- The identity equivalence induces the identity equivalence on the elementary-2 quotient. -/
@[simp] theorem elementaryTwoQuotientCongr_refl_apply (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientCongr (MulEquiv.refl G) x = x := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  simp

/-- Induced equivalences on elementary-2 quotients compose functorially. -/
@[simp] theorem elementaryTwoQuotientCongr_trans_apply (e : G ≃* H) (e' : H ≃* K)
    (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientCongr (e.trans e') x =
      elementaryTwoQuotientCongr e' (elementaryTwoQuotientCongr e x) := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  simp

/-- A multiplicative automorphism that acts pointwise by inversion induces the identity on the
maximal elementary-2 quotient. In genus theory this applies to the action of quadratic
conjugation on $`\operatorname{Cl}(K)/\operatorname{Cl}(K)^2`. -/
theorem elementaryTwoQuotientCongr_apply_eq_self_of_apply_eq_inv (e : G ≃* G)
    (he : ∀ g, e g = g⁻¹) (x : ElementaryTwoQuotient G) :
    elementaryTwoQuotientCongr e x = x := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective (G := G) x
  rw [elementaryTwoQuotientCongr_mk, ← MulEquiv.coe_toMonoidHom, ← elementaryTwoQuotientMap_mk]
  exact elementaryTwoQuotientMap_apply_eq_self_of_apply_eq_inv e.toMonoidHom he _

variable (G)

/-- The doubling subgroup of {lean}`Additive G` is the additive form of the subgroup of squares of
{lean}`G`. This is the implementation detail relating the {name}`ModN`/{name}`LinearMap.lsmul` model
of the quotient to the multiplicative subgroup of squares, and is kept private to the file. -/
private theorem range_lsmul_two_toAddSubgroup_eq_square_toAddSubgroup :
    (LinearMap.range (LinearMap.lsmul ℤ (Additive G) ↑(2 : ℕ))).toAddSubgroup =
      (Subgroup.square G).toAddSubgroup := by
  ext g
  rw [Submodule.mem_toAddSubgroup, mem_range_lsmul_two_iff, Additive.mem_toAddSubgroup,
    Subgroup.mem_square]

/-- Mathlib's {lean}`ModN (Additive G) 2` model of $`G/G^2` agrees with the direct quotient by the
additive form of the square subgroup. -/
noncomputable def elementaryTwoQuotientEquivSquareQuotient :
    ElementaryTwoQuotient G ≃+ Additive G ⧸ (Subgroup.square G).toAddSubgroup :=
  QuotientAddGroup.quotientAddEquivOfEq
    (range_lsmul_two_toAddSubgroup_eq_square_toAddSubgroup G)

/-- The comparison with the direct quotient by squares sends the {name}`ModN` class of an element to
its direct quotient class. -/
@[simp] theorem elementaryTwoQuotientEquivSquareQuotient_mk (g : G) :
    elementaryTwoQuotientEquivSquareQuotient G (elementaryTwoQuotientMk g) =
      QuotientAddGroup.mk (Additive.ofMul g) :=
  QuotientAddGroup.quotientAddEquivOfEq_mk _ (Additive.ofMul g)

/-- The cardinality of $`G/G^2` is the index of the subgroup of squares. -/
theorem card_elementaryTwoQuotient_eq_index_square :
    Nat.card (ElementaryTwoQuotient G) = (Subgroup.square G).index := by
  calc
    Nat.card (ElementaryTwoQuotient G)
        = Nat.card (Additive G ⧸ (Subgroup.square G).toAddSubgroup) :=
            Nat.card_congr (elementaryTwoQuotientEquivSquareQuotient (G := G)).toEquiv
    _ = (Subgroup.square G).index := by
          rw [← AddSubgroup.index_eq_card, Subgroup.index_toAddSubgroup]

variable {G} in
/-- *Every square class has as many elements as the subgroup of squares.* The fibre of the
class map $`G \to G/G^2` over any class is a coset of $`G^2`. -/
theorem card_elementaryTwoQuotientMk_fiber (x : ElementaryTwoQuotient G) :
    Nat.card {g : G // elementaryTwoQuotientMk g = x} = Nat.card (Subgroup.square G) := by
  obtain ⟨g₀, rfl⟩ := elementaryTwoQuotientMk_surjective x
  calc Nat.card {g : G // elementaryTwoQuotientMk g = elementaryTwoQuotientMk g₀}
      = Nat.card (QuotientGroup.mk' (Subgroup.square G) ⁻¹' {QuotientGroup.mk' _ g₀}) :=
        Nat.card_congr <| Equiv.subtypeEquivRight fun g => by
          simp [elementaryTwoQuotientMk_eq_iff, QuotientGroup.eq_iff_div_mem]
    _ = Nat.card (QuotientGroup.mk' (Subgroup.square G)).ker :=
        Nat.card_congr (MonoidHom.fiberEquivKer _ g₀)
    _ = Nat.card (Subgroup.square G) := by rw [QuotientGroup.ker_mk']

variable {G} in
/-- *All square classes have the same size, $`|G| / |G/G^2|`.* For every class, the fibre of
$`G \to G/G^2` over it satisfies $`|\text{fibre}| \cdot |G/G^2| = |G|`. Cardinalities are read via
{name}`Nat.card`, so no finiteness is assumed; for an infinite {lean}`G` both sides are $`0`. -/
theorem card_elementaryTwoQuotientMk_fiber_mul_card (x : ElementaryTwoQuotient G) :
    Nat.card {g : G // elementaryTwoQuotientMk g = x} * Nat.card (ElementaryTwoQuotient G) =
      Nat.card G := by
  rw [card_elementaryTwoQuotientMk_fiber, card_elementaryTwoQuotient_eq_index_square,
    Subgroup.card_mul_index]

/-- *The maximal elementary-2 quotient and the 2-torsion subgroup have the same cardinality.*
$`|G/G^2| = |\{g \mid g^2 = 1\}|`. The squaring endomorphism $`g \mapsto g^2` has range $`G^2` and
kernel the 2-torsion; when its kernel has finite index, the index of the range equals the
cardinality of the kernel. -/
theorem card_elementaryTwoQuotient_eq_card_twoTorsion [(powMonoidHom 2 : G →* G).ker.FiniteIndex] :
    Nat.card (ElementaryTwoQuotient G) = Nat.card {g : G // g ^ 2 = 1} := by
  rw [card_elementaryTwoQuotient_eq_index_square, square_eq_range_powMonoidHom,
    Subgroup.index_range]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [MonoidHom.mem_ker])

/-- *The 2-rank of a commutative group*: the {lean}`ZMod 2`-dimension of the maximal elementary-2
quotient $`G / G^2` (zero, by convention of {name}`Module.finrank`, when the quotient is
infinite-dimensional). -/
@[expose] noncomputable def twoRank : ℕ :=
  Module.finrank (ZMod 2) (ElementaryTwoQuotient G)

/-- The 2-rank of {lean}`G` is the {lean}`ZMod 2` dimension of its maximal elementary-2 quotient
$`G / G^2`. -/
@[simp] theorem twoRank_def :
    twoRank G = Module.finrank (ZMod 2) (ElementaryTwoQuotient G) := rfl

/-- The maximal elementary-2 quotient has cardinality {lean}`2 ^ twoRank G`: it is a finite
$`\mathbb{F}_2`-vector space of dimension the 2-rank. -/
theorem card_elementaryTwoQuotient_eq_two_pow_twoRank
    [Module.Finite (ZMod 2) (ElementaryTwoQuotient G)] :
    Nat.card (ElementaryTwoQuotient G) = 2 ^ twoRank G := by
  rw [twoRank, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Reading the 2-rank off a cardinality computation: if $`G/G^2` has $`2^n` elements, the 2-rank of
{lean}`G` is {lean}`n`. This is the inversion of
{name}`TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank` used to convert each concrete counting
result into its rank form. The hypothesis already forces $`G/G^2` to be a finite
{lean}`ZMod 2`-module, so no finiteness instance need be supplied. -/
theorem twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow
    {n : ℕ} (h : Nat.card (ElementaryTwoQuotient G) = 2 ^ n) : twoRank G = n := by
  have : Finite (ElementaryTwoQuotient G) := Nat.finite_of_card_ne_zero (by simp [h])
  rw [card_elementaryTwoQuotient_eq_two_pow_twoRank] at h
  exact Nat.pow_right_injective le_rfl h

/-- *A group of odd order has a single square class.* For a finite commutative group of odd
order, squaring is bijective (the exponent $`2` is coprime to $`|G|`), so $`G/G^2` is trivial. This
is the odd-order half of the 2-rank computation — the even case genuinely needs more structure
(a cyclic factor); this half holds for any commutative group. -/
theorem card_elementaryTwoQuotient_of_odd_card (h : Odd (Nat.card G)) :
    Nat.card (ElementaryTwoQuotient G) = 1 := by
  rw [card_elementaryTwoQuotient_eq_index_square, square_eq_range_powMonoidHom]
  have hbij : Function.Surjective (powMonoidHom 2 : G →* G) :=
    (Nat.Coprime.pow_left_bijective (Nat.coprime_two_right.mpr h)).surjective
  rw [MonoidHom.range_eq_top.mpr hbij, Subgroup.index_top]

/-- A group of odd order has 2-rank zero. -/
theorem twoRank_of_odd_card (h : Odd (Nat.card G)) : twoRank G = 0 :=
  twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow G
    ((card_elementaryTwoQuotient_of_odd_card G h).trans (pow_zero 2).symm)

/-- The cardinality of the maximal elementary-2 quotient of a commutative group divides the group
cardinality. -/
theorem card_elementaryTwoQuotient_dvd_card :
    Nat.card (ElementaryTwoQuotient G) ∣ Nat.card G := by
  rw [card_elementaryTwoQuotient_eq_index_square]
  exact Subgroup.index_dvd_card (Subgroup.square G)

/-- Rank form of {name}`TauCeti.card_elementaryTwoQuotient_dvd_card`: {lean}`2 ^ TauCeti.twoRank G`
divides $`|G|`. When $`G / G^2` is an infinite-dimensional {lean}`ZMod 2`-vector space,
{lean}`twoRank G` is the junk value $`0`. -/
theorem two_pow_twoRank_dvd_card : 2 ^ twoRank G ∣ Nat.card G := by
  by_cases h : Module.Finite (ZMod 2) (ElementaryTwoQuotient G)
  · rw [← card_elementaryTwoQuotient_eq_two_pow_twoRank]
    exact card_elementaryTwoQuotient_dvd_card G
  · rw [twoRank, Module.finrank_of_not_finite h, pow_zero]
    exact one_dvd _

section FiniteCardinality

variable [Finite G]

/-- The maximal elementary-2 quotient of a finite commutative group has cardinality at most the
group cardinality. -/
theorem card_elementaryTwoQuotient_le_card :
    Nat.card (ElementaryTwoQuotient G) ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (card_elementaryTwoQuotient_dvd_card G)

/-- Rank form of {name}`TauCeti.card_elementaryTwoQuotient_le_card`: for a finite commutative group
{lean}`G`, {lean}`2 ^ TauCeti.twoRank G` is at most $`|G|`. -/
theorem two_pow_twoRank_le_card :
    2 ^ twoRank G ≤ Nat.card G := by
  rw [← card_elementaryTwoQuotient_eq_two_pow_twoRank]
  exact card_elementaryTwoQuotient_le_card G

/-- *A subgroup of exponent dividing two is no larger than the maximal elementary-2 quotient.* Such
a subgroup sits inside the 2-torsion $`\{g \mid g^2 = 1\}`, which is equinumerous with $`G / G^2`
({name}`card_elementaryTwoQuotient_eq_card_twoTorsion`). This is how an explicit family of
independent 2-torsion elements bounds the 2-rank from below. -/
theorem card_le_card_elementaryTwoQuotient_of_forall_sq_eq_one {H : Subgroup G}
    (hH : ∀ x ∈ H, x ^ 2 = 1) : Nat.card H ≤ Nat.card (ElementaryTwoQuotient G) := by
  rw [card_elementaryTwoQuotient_eq_card_twoTorsion]
  exact Nat.card_le_card_of_injective (fun x => ⟨(x : G), hH x x.property⟩)
    fun _ _ hxy => Subtype.ext (by simpa using hxy)

/-- *A subgroup of exponent dividing two and order $`2^r` forces the 2-rank to be at least
{lean}`r`.* The rank form of {name}`card_le_card_elementaryTwoQuotient_of_forall_sq_eq_one`. -/
theorem le_twoRank_of_card_eq_two_pow {H : Subgroup G} {r : ℕ} (hH : ∀ x ∈ H, x ^ 2 = 1)
    (hcard : Nat.card H = 2 ^ r) : r ≤ twoRank G := by
  have h := card_le_card_elementaryTwoQuotient_of_forall_sq_eq_one G hH
  rw [hcard, card_elementaryTwoQuotient_eq_two_pow_twoRank] at h
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp h

variable {G} in
/-- *A finite commutative group as large as its maximal elementary-2 quotient has exponent
dividing two.* The 2-torsion $`\{g \mid g^2 = 1\}` is equinumerous with $`G / G^2`
({name}`card_elementaryTwoQuotient_eq_card_twoTorsion`), so it then exhausts {lean}`G`. -/
theorem sq_eq_one_of_card_elementaryTwoQuotient_eq_card
    (h : Nat.card (ElementaryTwoQuotient G) = Nat.card G) (g : G) : g ^ 2 = 1 := by
  rw [card_elementaryTwoQuotient_eq_card_twoTorsion, ← Set.coe_ofPred, Nat.card_coe_set_eq,
    ← Set.eq_univ_iff_ncard] at h
  simpa only [Set.mem_ofPred_eq] using Set.eq_univ_iff_forall.mp h g

end FiniteCardinality

variable {G}

/-- Multiplicatively equivalent commutative groups have elementary-2 quotients with the same
{lean}`ZMod 2` finrank. -/
theorem finrank_elementaryTwoQuotient_eq_of_mulEquiv (e : G ≃* H) :
    Module.finrank (ZMod 2) (ElementaryTwoQuotient G) =
      Module.finrank (ZMod 2) (ElementaryTwoQuotient H) :=
  (elementaryTwoQuotientCongr e).finrank_eq

/-- Multiplicatively equivalent commutative groups have the same elementary-2 rank. -/
theorem twoRank_eq_of_mulEquiv (e : G ≃* H) : twoRank G = twoRank H :=
  finrank_elementaryTwoQuotient_eq_of_mulEquiv e

/-- A surjective homomorphism of commutative groups does not increase the 2-rank, provided the
source quotient $`G / G^2` is finite-dimensional over {lean}`ZMod 2` (without it {lean}`twoRank G`
is $`0` by convention). -/
theorem twoRank_le_twoRank_of_surjective [Module.Finite (ZMod 2) (ElementaryTwoQuotient G)]
    (f : G →* H) (hf : Function.Surjective f) : twoRank H ≤ twoRank G :=
  LinearMap.finrank_le_finrank_of_surjective (elementaryTwoQuotientMap_surjective f hf)

/-- *The kernel of the induced map is the image of the kernel.* If {lean}`f` is surjective and the
class of $`g` in $`G / G^2` dies in $`H / H^2`, then $`g` may be corrected by a square so as to lie
in $`\ker f` without changing its class: $`f(g)` is a square $`f(y) \cdot f(y)`, and
$`g \cdot (y^2)^{-1}` is a representative of the same class lying in $`\ker f`. -/
theorem _root_.MonoidHom.exists_mem_ker_elementaryTwoQuotientMk_eq (f : G →* H)
    (hf : Function.Surjective f)
    {x : ElementaryTwoQuotient G} (hx : elementaryTwoQuotientMap f x = 0) :
    ∃ g ∈ MonoidHom.ker f, elementaryTwoQuotientMk g = x := by
  obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective x
  rw [elementaryTwoQuotientMap_mk, elementaryTwoQuotientMk_eq_zero_iff] at hx
  obtain ⟨h, hh⟩ := hx
  obtain ⟨y, rfl⟩ := hf h
  have hy : elementaryTwoQuotientMk (y * y) = (0 : ElementaryTwoQuotient G) :=
    (elementaryTwoQuotientMk_eq_zero_iff _).2 ⟨y, rfl⟩
  refine ⟨g * (y * y)⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hh, mul_inv_cancel]
  · rw [elementaryTwoQuotientMk_mul, elementaryTwoQuotientMk_inv, hy, neg_zero, add_zero]

/-- *Elementary-2 quotients preserve exactness in the middle.* If {lean}`f : G →* H` is surjective
and the range of {lean}`g : F →* G` is the kernel of {lean}`f`, then the kernel of
$`G / G^2 \to H / H^2` is the image of $`F / F^2 \to G / G^2`: a class dying in $`H / H^2` has a
representative in $`\ker f` ({name}`MonoidHom.exists_mem_ker_elementaryTwoQuotientMk_eq`), hence in
the range of {lean}`g`. -/
theorem _root_.MonoidHom.ker_elementaryTwoQuotientMap_eq_range_elementaryTwoQuotientMap
    {F : Type*} [CommGroup F] (f : G →* H) (hf : Function.Surjective f) (g : F →* G)
    (hgf : g.range = f.ker) :
    LinearMap.ker (elementaryTwoQuotientMap f) = LinearMap.range (elementaryTwoQuotientMap g) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := f.exists_mem_ker_elementaryTwoQuotientMk_eq hf (LinearMap.mem_ker.mp hx)
    obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp (hgf.ge hy)
    exact ⟨elementaryTwoQuotientMk z, elementaryTwoQuotientMap_mk g z⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := elementaryTwoQuotientMk_surjective x
    rw [LinearMap.mem_ker, elementaryTwoQuotientMap_mk, elementaryTwoQuotientMap_mk,
      MonoidHom.mem_ker.mp (hgf.le (MonoidHom.mem_range.mpr ⟨z, rfl⟩)), elementaryTwoQuotientMk_one]

/-- *The defect of the induced map is bounded by the kernel.* For a surjective {lean}`f : G →* H`
the kernel of $`G / G^2 \to H / H^2` is the image of $`\ker f`, so it has at most $`|\ker f|`
elements. -/
theorem _root_.MonoidHom.card_ker_elementaryTwoQuotientMap_le_card_ker (f : G →* H)
    [Finite (MonoidHom.ker f)] (hf : Function.Surjective f) :
    Nat.card (LinearMap.ker (elementaryTwoQuotientMap f)) ≤ Nat.card (MonoidHom.ker f) :=
  Nat.card_le_card_of_surjective
    (fun g => ⟨elementaryTwoQuotientMk (g : G), by
      have hg : f (g : G) = 1 := g.property
      rw [LinearMap.mem_ker, elementaryTwoQuotientMap_mk, hg, elementaryTwoQuotientMk_one]⟩)
    fun x => by
      obtain ⟨g, hg, hgx⟩ := f.exists_mem_ker_elementaryTwoQuotientMk_eq hf x.property
      exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩

/-- *The 2-rank drops by the dimension of the kernel.* For a surjective {lean}`f : G →* H` with
$`G / G^2` finite-dimensional over {lean}`ZMod 2`, the 2-rank of {lean}`H` plus the dimension of the
kernel of the induced map $`G / G^2 \to H / H^2` is the 2-rank of {lean}`G`. -/
theorem _root_.MonoidHom.twoRank_add_finrank_ker_elementaryTwoQuotientMap
    [Module.Finite (ZMod 2) (ElementaryTwoQuotient G)] (f : G →* H) (hf : Function.Surjective f) :
    twoRank H + Module.finrank (ZMod 2) (LinearMap.ker (elementaryTwoQuotientMap f)) =
      twoRank G := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (elementaryTwoQuotientMap f)
  rw [LinearMap.range_eq_top.mpr (elementaryTwoQuotientMap_surjective f hf), finrank_top] at hrn
  rw [twoRank_def, twoRank_def, ← hrn]

/-- *A surjection with a small kernel barely drops the 2-rank.* If {lean}`f : G →* H` is surjective
with $`|\ker f| \le 2^n`, then {lean}`twoRank G ≤ twoRank H + n`. Together with
{name}`TauCeti.twoRank_le_twoRank_of_surjective` this pins the 2-rank of the quotient to within
{lean}`n` of the 2-rank of {lean}`G`. The rank-nullity theorem for the induced map
$`G / G^2 \to H / H^2` turns the bound on the kernel of {lean}`f` into a bound on the dimension of
the kernel of that map.

No finite-dimensionality assumption is needed for this inequality: if $`G / G^2` is
infinite-dimensional, {lean}`twoRank G` is zero by the convention for {name}`Module.finrank`. -/
theorem _root_.MonoidHom.twoRank_le_twoRank_add_of_card_ker_le_two_pow
    {n : ℕ} (f : G →* H)
    [Finite (MonoidHom.ker f)] (hf : Function.Surjective f)
    (hn : Nat.card (MonoidHom.ker f) ≤ 2 ^ n) :
    twoRank G ≤ twoRank H + n := by
  classical
  by_cases hfin : Module.Finite (ZMod 2) (ElementaryTwoQuotient G)
  · let : Module.Finite (ZMod 2) (ElementaryTwoQuotient G) := hfin
    -- The dimension of the kernel of `G / G² → H / H²` is at most `n`.
    have hker : Module.finrank (ZMod 2) (LinearMap.ker (elementaryTwoQuotientMap f)) ≤ n := by
      have hcard : Nat.card (LinearMap.ker (elementaryTwoQuotientMap f)) ≤ 2 ^ n :=
        (f.card_ker_elementaryTwoQuotientMap_le_card_ker hf).trans hn
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard
    have hrn := f.twoRank_add_finrank_ker_elementaryTwoQuotientMap hf
    omega
  · rw [twoRank_def, Module.finrank_of_not_finite hfin]
    exact Nat.zero_le _

/-- *A surjection keeps the 2-rank exactly when its kernel consists of squares.* For a surjective
{lean}`f : G →* H` with $`G / G^2` finite-dimensional over {lean}`ZMod 2`, the groups {lean}`G` and
{lean}`H` have the same 2-rank if and only if every element of $`\ker f` is a square in {lean}`G`.
-/
theorem _root_.MonoidHom.twoRank_eq_twoRank_iff_ker_le_square
    [Module.Finite (ZMod 2) (ElementaryTwoQuotient G)] (f : G →* H)
    (hf : Function.Surjective f) :
    twoRank H = twoRank G ↔ MonoidHom.ker f ≤ Subgroup.square G := by
  rw [← f.twoRank_add_finrank_ker_elementaryTwoQuotientMap hf, left_eq_add,
    Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
  constructor
  · intro h g hg
    rw [Subgroup.mem_square, ← elementaryTwoQuotientMk_eq_zero_iff]
    apply h
    rw [elementaryTwoQuotientMap_mk, MonoidHom.mem_ker.mp hg, elementaryTwoQuotientMk_one]
  · intro h x hx
    obtain ⟨g, hg, rfl⟩ := f.exists_mem_ker_elementaryTwoQuotientMk_eq hf hx
    exact (elementaryTwoQuotientMk_eq_zero_iff g).mpr (h hg)

end TauCeti
