/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.RepresentationTheory.Cyclic.Affine
public import TauCeti.RepresentationTheory.Cyclic.Restriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Tactic.Abel
import TauCeti.Data.ZMod.Torsion
import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Group cohomology of the cyclic representation of an automorphism of finite order

Let $`T` be an additive commutative group, $`m > 0`, and $`A : T \simeq_{+} T` an additive
automorphism of order dividing $`m`, that is $`A^m = id`. Then the cyclic group $`C_m` =
{forward_lean}`Multiplicative (ZMod m)` acts on $`T` with its standard generator
$`\operatorname{ofAdd}(1)` acting by $`A`; this is the integral representation
{name}`AddEquiv.cyclicRep` of $`A`, an object of {name}`Rep` $`\mathbb{Z}\ C_m`. Its norm
$`N = \sum_g \rho(g)` is the ordered sum of powers $`\sum_{j < m} A^j`
({name}`AddEquiv.cyclicRepresentation_norm_apply`).

The group cohomology of $`C_m` is computed by Mathlib's periodic resolution
({name}`Rep.FiniteCyclicGroup.groupCohomologyπOdd`,
{name}`Rep.FiniteCyclicGroup.groupCohomologyπEven`). For the cyclic representation of $`A` these
quotient maps read as follows.

* In odd degree, and so in degree one, the classes are the elements $`t` with
  $`\sum_{j < m} A^j(t) = 0`, two of them having the same class exactly when they differ by
  $`b - A(b)` for some $`b : T` ({forward}`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_iff`). The
  image of $`A - 1` is that of $`1 - A`, by negating the argument. These are the twists $`t` for
  which the affine map $`x \mapsto A x + t` has order dividing $`m`, up to conjugation by
  translations, which changes $`t` to $`t + (b - A(b))`: two norm-zero twists have the same class
  exactly when their affine maps are conjugate by a translation
  ({forward}`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_iff_exists_conj_affineEquiv`).
* In positive even degree, the classes are the fixed points of $`A`, two of them having the same
  class exactly when they differ by a norm $`\sum_{j < m} A^j(y)`
  ({forward}`AddEquiv.groupCohomologyπEven_cyclicRep_eq_iff`).

Every class arises in each case ({name}`Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective`,
{name}`Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective`). For a homomorphism
$`\chi : C_n \to C_m` sending the generator to its $`d`-th power, an additive map $`f` intertwining
$`A^d` with $`B` induces change-of-group maps on these classes. In degree one, the class of $`t`
maps to the class of $`f(\operatorname{partialNorm}(A, d, t))`; in degree two, the class of a fixed
point $`v` maps to the class of $`q \cdot f v`, where $`d \cdot n = q \cdot m`
({forward}`AddMonoidHom.map_cyclicRepResHom_groupCohomologyπOdd_one`,
{forward}`AddMonoidHom.map_cyclicRepResHom_groupCohomologyπEven_two`). Coefficient maps are the case
$`\chi = id` and $`d = q = 1`.

The representation itself is constructed in
{module}`TauCeti.RepresentationTheory.Cyclic.Automorphism`.

The second part of the file treats an exact sequence $`0 \to \Lambda \to E \to T \to 0` of abelian
groups whose maps $`i` and $`p` intertwine automorphisms $`A_\Lambda`, $`A_E`, $`A_T` of order
dividing $`m`, for instance a lattice $`\Lambda` in a real vector space $`E` with quotient torus
$`T`. It is a short exact sequence of cyclic representations
({forward}`AddMonoidHom.shortExact_cyclicRepShortComplex`), and its connecting homomorphism
$`\delta : H^1(C_m, T) \longrightarrow H^2(C_m, \Lambda)` is computed on classes: for $`t` killed by
the norm and a lift $`s : E` of $`t`, the norm $`\sum_{j < m} A_E^j(s)` is the image of a fixed
point $`v` of $`A_\Lambda` ({name}`AddMonoidHom.exists_apply_eq_sum_range_iterate`), and $`\delta`
sends the class of $`t` to the class of $`v`
({forward}`TauCeti.δ_cyclicRepShortComplex_groupCohomologyπOdd_one`). Changing $`s` by the image of
$`l : \Lambda` changes $`v` by the norm of $`l` ({name}`AddMonoidHom.sum_range_iterate_add_apply`),
which does not change its class. In particular, when multiplication by $`m` is injective on $`E` and
$`m \cdot s = i v`, the class of the image of $`s` is sent to the class of $`v`, that is
$`\delta [v / m] = [v]`
({forward}`TauCeti.δ_cyclicRepShortComplex_groupCohomologyπOdd_one_of_nsmul_eq`). When
multiplication by $`m` is bijective on $`E`, as for a real vector space, the cohomology of $`E`
vanishes in positive degrees and $`\delta` is an isomorphism
({forward}`TauCeti.cyclicConnectingEquiv`). The connecting homomorphism is natural under arbitrary
homomorphisms $`\chi : C_l \to C_m`: maps between two such sequences which intertwine the
appropriate powers of the automorphisms and commute with the sequence maps commute with $`\delta`
({forward}`TauCeti.map_δ_cyclicRepShortComplex`).

The construction is compatible with products. The cyclic representation of the product automorphism
$`A \times B` of $`T \times M` is the biproduct of those of $`A` and $`B`
({name}`AddEquiv.cyclicRepBinaryBiconeIsBilimit`), so the projections identify its cohomology with
the product of the two cohomologies
({name}`CategoryTheory.Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv`); in degrees one and
two this sends the class of $`(t, u)` to the pair of classes of $`t` and $`u`
({forward}`TauCeti.groupCohomologyProdEquiv_groupCohomologyπOdd_one`,
{forward}`TauCeti.groupCohomologyProdEquiv_groupCohomologyπEven_two`). The product of two
equivariant exact sequences is again one
({forward}`AddMonoidHom.shortExact_cyclicRepShortComplex_prodMap`), and under these identifications
its connecting homomorphism is the product of the two connecting homomorphisms
({forward}`TauCeti.groupCohomologyProdEquiv_δ_cyclicRepShortComplex_prodMap`); in particular the
connecting isomorphism of a product of tori is the product of their connecting isomorphisms
({forward}`TauCeti.groupCohomologyProdEquiv_cyclicConnectingEquiv`).

The file then specializes to the trivial action, given by the identity automorphism. Then the
odd-degree cohomology of $`C_m` is the $`m`-torsion $`T[m]`
({forward}`TauCeti.groupCohomologyOddEquivTorsionBy`) and its positive even-degree cohomology is
$`T / m T` ({forward}`TauCeti.groupCohomologyEvenEquivQuotSMulTop`). Through these identifications
the connecting homomorphism of $`0 \to \Lambda \to E \to T \to 0` becomes the snake-lemma map
{name}`TauCeti.torsionByδ` of multiplication by $`m`, which sends $`t` to the coset of $`v` when
$`m \cdot s = i v` for a lift $`s` of $`t`
({forward}`TauCeti.groupCohomologyEvenEquivQuotSMulTop_δ`). When multiplication by $`m` is bijective
on $`E`, the snake-lemma isomorphism $`T[m] \simeq \Lambda / m \Lambda` is therefore the connecting
isomorphism ({forward}`TauCeti.torsionByδEquiv_eq_trans_cyclicConnectingEquiv`). For a torus
$`E / \Lambda` this is the description of its $`m`-torsion points as
$`(1 / m) \Lambda / \Lambda \simeq \Lambda / m \Lambda`.

The last part of the file treats the action of $`C_2` by negation, given by the automorphism
$`x \mapsto -x` ({name}`AddEquiv.iterate_neg_two`). Its norm $`x + (-x)` vanishes, so the
even-degree cohomology is the fixed points of negation, the $`2`-torsion $`T[2]`
({forward}`TauCeti.groupCohomologyEvenNegEquivTorsionBy`), and the odd-degree cohomology is
$`T / 2 T` ({forward}`TauCeti.groupCohomologyOddNegEquivQuotSMulTop`). These are the cohomology
groups of $`C_2` acting on an abelian group by inversion, as in the extensions of $`C_2` by a cyclic
group with the dihedral action. For {forward_lean}`T = ZMod d` with $`d \ne 0`, the second
cohomology therefore has {forward_lean}`gcd 2 d` elements
({forward}`TauCeti.natCard_groupCohomology_two_neg_zmod`).

## Main definitions

* {forward}`AddMonoidHom.cyclicRepShortComplex`: the short complex
  $`\Lambda \longrightarrow E \longrightarrow T` of cyclic representations.
* {forward}`TauCeti.cyclicConnectingEquiv`: the connecting isomorphism
  $`H^1(C_m, T) \simeq H^2(C_m, \Lambda)` when multiplication by $`m` is bijective on $`E`.
* {forward}`TauCeti.groupCohomologyOddEquivTorsionBy`: odd-degree cohomology of the trivial action
  is $`T[m]`.
* {forward}`TauCeti.groupCohomologyEvenEquivQuotSMulTop`: positive even-degree cohomology of the
  trivial action is $`T / m T`.
* {forward}`TauCeti.groupCohomologyOddNegEquivQuotSMulTop`: odd-degree cohomology of the action of
  $`C_2` by negation is $`T / 2 T`.
* {forward}`TauCeti.groupCohomologyEvenNegEquivTorsionBy`: positive even-degree cohomology of the
  action of $`C_2` by negation is $`T[2]`.

## Main results

* {forward}`TauCeti.natCard_groupCohomology_two_neg_zmod`: for $`d \ne 0`,
  $`H^2(C_2, \operatorname{ZMod}(d))` with the action by negation has {forward_lean}`gcd 2 d`
  elements.
* {forward}`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_zero_iff`,
  {forward}`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_iff`: odd-degree classes are norm-zero
  elements modulo the image of $`1 - A`.
* {forward}`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_iff_exists_conj_affineEquiv`: two norm-zero
  twists have the same odd-degree class exactly when their affine maps are conjugate by a
  translation.
* {forward}`AddEquiv.groupCohomologyπEven_cyclicRep_eq_zero_iff`,
  {forward}`AddEquiv.groupCohomologyπEven_cyclicRep_eq_iff`: positive even-degree classes are fixed
  points of $`A` modulo the image of the norm.
* {forward}`AddMonoidHom.map_cyclicRepHom_groupCohomologyπOdd_one`,
  {forward}`AddMonoidHom.map_cyclicRepHom_groupCohomologyπEven_two`: an equivariant map acts on
  degree-$`1` and degree-$`2` classes by acting on their representatives.
* {forward}`AddMonoidHom.shortExact_cyclicRepShortComplex_iff`: a sequence of abelian groups with
  equivariant maps is exact exactly when it is a short exact sequence of cyclic representations.
* {forward}`AddMonoidHom.shortExact_cyclicRepShortComplex_prodMap`: the product of two such short
  exact sequences is short exact.

* {forward}`AddMonoidHom.map_cyclicRepResHom_groupCohomologyπOdd_one`,
  {forward}`AddMonoidHom.map_cyclicRepResHom_groupCohomologyπEven_two`: change-of-group maps act on
  degree-one twists by partial norms and on degree-two fixed points by the degree factor.
* {forward}`AddMonoidHom.shortExact_cyclicRepShortComplex`: an exact sequence of abelian groups with
  equivariant maps is a short exact sequence of cyclic representations.
* {forward}`TauCeti.δ_cyclicRepShortComplex_groupCohomologyπOdd_one`,
  {forward}`TauCeti.δ_cyclicRepShortComplex_groupCohomologyπOdd_one_of_nsmul_eq`: the connecting
  homomorphism sends the class of $`t` to the class of the norm of a lift of $`t`, and the class of
  $`v / m` to the class of $`v`.
* {forward}`TauCeti.map_δ_cyclicRepShortComplex`: naturality of the connecting homomorphism under
  maps of equivariant exact sequences.
* {forward}`TauCeti.groupCohomologyProdEquiv_groupCohomologyπOdd_one`,
  {forward}`TauCeti.groupCohomologyProdEquiv_groupCohomologyπEven_two`: the cohomology of a product
  of cyclic representations is the product of the cohomologies, computed on representatives.
* {forward}`TauCeti.groupCohomologyProdEquiv_δ_cyclicRepShortComplex_prodMap`,
  {forward}`TauCeti.groupCohomologyProdEquiv_cyclicConnectingEquiv`: the connecting homomorphism and
  the connecting isomorphism of a product of sequences are the products of those of the factors.

* {forward}`TauCeti.map_δ_cyclicRepShortComplex`: naturality of the connecting homomorphism under
  homomorphisms of cyclic groups and compatible maps of exact sequences.
* {forward}`TauCeti.groupCohomologyEvenEquivQuotSMulTop_δ`: for trivial actions, the connecting
  homomorphism is the snake-lemma map $`T[m] \to \Lambda / m \Lambda`.
* {forward}`TauCeti.torsionByδEquiv_eq_trans_cyclicConnectingEquiv`: for trivial actions and $`m`
  bijective on $`E`, the snake-lemma isomorphism $`T[m] \simeq \Lambda / m \Lambda` is the
  connecting isomorphism.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter I, §6 (the periodic resolution of a cyclic group).
* J.-P. Serre, _Local Fields_, Graduate Texts in Mathematics 67, Springer (1979), Chapter VIII,
  §4 (the cohomology of cyclic groups).
-/

public section

open CategoryTheory Rep Rep.FiniteCyclicGroup
open Multiplicative (mem_zpowers_ofAdd_one)

namespace AddEquiv

variable {T : Type} [AddCommGroup T] {m : ℕ} [NeZero m] (A : T ≃+ T) (hA : (⇑A)^[m] = id)

/-- *Odd-degree classes of the cyclic representation.* A norm-zero element {lean}`x` has zero class
in odd degree exactly when $`x = b - A(b)` for some $`b : T`. -/
theorem groupCohomologyπOdd_cyclicRep_eq_zero_iff (i : ℕ) (hi : Odd i)
    (x : LinearMap.ker (A.cyclicRep hA).norm.asHom.hom.toLinearMap) :
    groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi x = 0 ↔
      ∃ b, b - A b = (x : T) := by
  rw [groupCohomologyπOdd_eq_zero_iff, mem_range_cyclicRep_applyAsHom_sub_iff]

/-- *Odd-degree classes of the cyclic representation.* Two norm-zero elements {lean}`x` and
{lean}`y` have the same class in odd degree exactly when $`y = x + (b - A(b))` for some $`b : T`. -/
theorem groupCohomologyπOdd_cyclicRep_eq_iff (i : ℕ) (hi : Odd i)
    (x y : LinearMap.ker (A.cyclicRep hA).norm.asHom.hom.toLinearMap) :
    groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi x =
        groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi y ↔
      ∃ b, (y : T) = (x : T) + (b - A b) := by
  rw [eq_comm, groupCohomologyπOdd_eq_iff, mem_range_cyclicRep_applyAsHom_sub_iff]
  constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, ?_⟩ <;> rw [hb] <;> abel

/-- *Translation conjugacy classes of affine maps.* Two norm-zero twists {lean}`x` and {lean}`y`
have the same class in odd degree, in particular in degree one, exactly when the affine maps
$`z \mapsto A z + x` and $`z \mapsto A z + y` are conjugate by a translation of {lean}`T`. -/
theorem groupCohomologyπOdd_cyclicRep_eq_iff_exists_conj_affineEquiv (i : ℕ) (hi : Odd i)
    (x y : LinearMap.ker (A.cyclicRep hA).norm.asHom.hom.toLinearMap) :
    groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi x =
        groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi y ↔
      ∃ b, MulAut.conj (Equiv.addRight b) (A.affineEquiv x) = A.affineEquiv y := by
  rw [groupCohomologyπOdd_cyclicRep_eq_iff]
  simp_rw [conj_addRight_affineEquiv, affineEquiv_inj, true_and, eq_comm]

/-- *Even-degree classes of the cyclic representation.* A fixed point {lean}`x` of {lean}`A` has
zero class in positive even degree exactly when it is a norm $`\sum_{j < m} A^j(y)`. -/
theorem groupCohomologyπEven_cyclicRep_eq_zero_iff (i : ℕ) [NeZero i] (hi : Even i)
    (x : LinearMap.ker (applyAsHom (A.cyclicRep hA) (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    groupCohomologyπEven (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi x = 0 ↔
      ∃ y, ∑ j ∈ Finset.range m, (⇑A)^[j] y = (x : T) := by
  rw [groupCohomologyπEven_eq_zero_iff, mem_range_cyclicRep_norm_iff]

/-- *Even-degree classes of the cyclic representation.* Two fixed points {lean}`x` and {lean}`y` of
{lean}`A` have the same class in positive even degree exactly when $`y = x + \sum_{j < m} A^j(z)`
for some $`z : T`. -/
theorem groupCohomologyπEven_cyclicRep_eq_iff (i : ℕ) [NeZero i] (hi : Even i)
    (x y : LinearMap.ker (applyAsHom (A.cyclicRep hA) (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    groupCohomologyπEven (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi x =
        groupCohomologyπEven (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one i hi y ↔
      ∃ z, (y : T) = (x : T) + ∑ j ∈ Finset.range m, (⇑A)^[j] z := by
  rw [eq_comm, groupCohomologyπEven_eq_iff, mem_range_cyclicRep_norm_iff]
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩ <;> rw [hz] <;> abel

end AddEquiv

namespace AddMonoidHom

/-! ### Equivariant maps on the cohomology classes -/

section ChangeOfCyclicGroup

variable {T M : Type} [AddCommGroup T] [AddCommGroup M] {m n : ℕ} [NeZero m] [NeZero n]
  {A : T ≃+ T} {B : M ≃+ M} (f : T →+ M)
  (hA : (⇑A)^[m] = _root_.id) (hB : (⇑B)^[n] = _root_.id)
  (χ : Multiplicative (ZMod n) →* Multiplicative (ZMod m)) (d : ℕ)
  (hχ : χ (.ofAdd 1) = (.ofAdd 1) ^ d) (hf : ∀ x, f ((⇑A)^[d] x) = B (f x))

/-- Pulling back a degree-one class along a homomorphism sending the generator to its
{lean}`d`-th power replaces its twist {lean}`x` by $`f(\operatorname{partialNorm}(A, d, x))`. -/
theorem map_cyclicRepResHom_groupCohomologyπOdd_one
    (x : LinearMap.ker (A.cyclicRep hA).norm.asHom.hom.toLinearMap)
    (y : LinearMap.ker (B.cyclicRep hB).norm.asHom.hom.toLinearMap)
    (hy : (y : M) = f (A.partialNorm d x)) :
    groupCohomology.map χ (f.cyclicRepResHom hA hB χ d hχ hf) 1
        (groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one x) =
      groupCohomologyπOdd (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one y := by
  have h := map_groupCohomologyπOdd_one (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one
    χ mem_zpowers_ofAdd_one d hχ (f.cyclicRepResHom hA hB χ d hχ hf) x y
  apply h
  rw [hy, AddEquiv.partialNorm_def]
  simp only [AddMonoidHom.coe_cyclicRepResHom_hom,
    AddEquiv.cyclicRepresentation_ofAdd_one_pow_apply]

/-- Pulling back a degree-two class multiplies its fixed-point representative by {lean}`q`,
where $`d \cdot n = q \cdot m`. In particular, restriction along the standard inclusion of a cyclic
subgroup ($`m = d \cdot n`) preserves the representative. -/
theorem map_cyclicRepResHom_groupCohomologyπEven_two (q : ℕ) (hq : d * n = q * m)
    (x : LinearMap.ker (applyAsHom (A.cyclicRep hA) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (y : LinearMap.ker (applyAsHom (B.cyclicRep hB) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (hy : (y : M) = q • f x) :
    groupCohomology.map χ (f.cyclicRepResHom hA hB χ d hχ hf) 2
        (groupCohomologyπEven (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two x) =
      groupCohomologyπEven (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two y := by
  have h := map_groupCohomologyπEven_two (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one
    χ mem_zpowers_ofAdd_one d hχ (f.cyclicRepResHom hA hB χ d hχ hf) q
    (by simpa [Nat.card_eq_fintype_card] using hq) x y
  exact h (by simpa only [AddMonoidHom.coe_cyclicRepResHom_hom] using hy)

end ChangeOfCyclicGroup

/-! ### The connecting class of an equivariant short exact sequence -/

variable {Λ E T : Type} [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T] {m : ℕ} [NeZero m]
  {AΛ : Λ ≃+ Λ} {AE : E ≃+ E} {AT : T ≃+ T} (i : Λ →+ E) (p : E →+ T)

/-- The short complex $`\Lambda \longrightarrow E \longrightarrow T` of cyclic representations of
$`C_m` defined by additive maps {lean}`i : Λ →+ E` and {lean}`p : E →+ T` intertwining automorphisms
{lean}`AΛ`, {lean}`AE`, {lean}`AT` of order dividing {lean}`m`, with $`p \circ i = 0`. Its body is
exposed, so that its terms are the cyclic representations of {lean}`AΛ`, {lean}`AE` and {lean}`AT`
by definition and its connecting homomorphisms act on their cohomology. -/
@[expose]
noncomputable def cyclicRepShortComplex (hΛ : (⇑AΛ)^[m] = _root_.id)
    (hE : (⇑AE)^[m] = _root_.id) (hT : (⇑AT)^[m] = _root_.id) (hi : ∀ x, i (AΛ x) = AE (i x))
    (hp : ∀ x, p (AE x) = AT (p x)) (hpi : ∀ x, p (i x) = 0) :
    ShortComplex (Rep ℤ (Multiplicative (ZMod m))) where
  f := i.cyclicRepHom hΛ hE hi
  g := p.cyclicRepHom hE hT hp
  zero := by
    ext x
    simpa using hpi x

/-- The short complex $`\Lambda \longrightarrow E \longrightarrow T` of cyclic representations is
short exact when $`0 \to \Lambda \to E \to T \to 0` is an exact sequence of abelian groups. -/
theorem shortExact_cyclicRepShortComplex {hΛ : (⇑AΛ)^[m] = _root_.id}
    {hE : (⇑AE)^[m] = _root_.id} {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)}
    {hp : ∀ x, p (AE x) = AT (p x)} {hpi : ∀ x, p (i x) = 0} (hinj : Function.Injective i)
    (hexact : Function.Exact i p) (hsurj : Function.Surjective p) :
    (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact :=
  -- The maps of the short complex are `i` and `p` on underlying groups.
  have hf := congrFun (coe_cyclicRepHom_hom i hΛ hE hi)
  have hg := congrFun (coe_cyclicRepHom_hom p hE hT hp)
  { exact := (forget₂ (Rep ℤ (Multiplicative (ZMod m))) (ModuleCat ℤ)).reflects_exact_of_faithful
      _ <| (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
        ((hexact x).1 ((hg x).symm.trans hx)).imp fun y hy ↦ (hf y).trans hy
    mono_f := (Rep.mono_iff_injective _).2 fun x y h ↦ hinj ((hf x).symm.trans (h.trans (hf y)))
    epi_g := (Rep.epi_iff_surjective _).2 fun x ↦ (hsurj x).imp fun y hy ↦ (hg y).trans hy }

/-- The short complex $`\Lambda \longrightarrow E \longrightarrow T` of cyclic representations is
short exact exactly when $`0 \to \Lambda \to E \to T \to 0` is an exact sequence of abelian groups.
-/
theorem shortExact_cyclicRepShortComplex_iff {hΛ : (⇑AΛ)^[m] = _root_.id}
    {hE : (⇑AE)^[m] = _root_.id} {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)}
    {hp : ∀ x, p (AE x) = AT (p x)} {hpi : ∀ x, p (i x) = 0} :
    (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact ↔
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  refine ⟨fun hS ↦ ?_, fun h ↦ shortExact_cyclicRepShortComplex i p h.1 h.2.1 h.2.2⟩
  -- Read the sequence on underlying abelian groups, where its maps are `i` and `p`.
  have hF := hS.map_of_exact (forget₂ (Rep ℤ (Multiplicative (ZMod m))) (ModuleCat ℤ))
  have hf := congrFun (coe_cyclicRepHom_hom i hΛ hE hi)
  have hg := congrFun (coe_cyclicRepHom_hom p hE hT hp)
  refine ⟨fun x y h ↦ hF.moduleCat_injective_f ((hf x).trans (h.trans (hf y).symm)),
    fun x ↦ ⟨fun hx ↦ ?_, by rintro ⟨y, rfl⟩; exact hpi y⟩,
    fun x ↦ (hF.moduleCat_surjective_g x).imp fun y hy ↦ (hg y).symm.trans hy⟩
  exact ((ShortComplex.moduleCat_exact_iff _).1 hF.exact x ((hg x).trans hx)).imp
    fun y hy ↦ (hf y).symm.trans hy

variable {Λ' E' T' : Type} [AddCommGroup Λ'] [AddCommGroup E'] [AddCommGroup T']
  {AΛ' : Λ' ≃+ Λ'} {AE' : E' ≃+ E'} {AT' : T' ≃+ T'} {i' : Λ' →+ E'} {p' : E' →+ T'}

/-- The product of two short exact sequences of cyclic representations is short exact: for
equivariant exact sequences $`0 \to \Lambda \to E \to T \to 0` and
$`0 \to \Lambda' \to E' \to T' \to 0`, the sequence
$`0 \to \Lambda \times \Lambda' \to E \times E' \to T \times T' \to 0` of cyclic representations of
the product automorphisms is short exact. -/
theorem shortExact_cyclicRepShortComplex_prodMap {hΛ : (⇑AΛ)^[m] = _root_.id}
    {hE : (⇑AE)^[m] = _root_.id} {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)}
    {hp : ∀ x, p (AE x) = AT (p x)} {hpi : ∀ x, p (i x) = 0} {hΛ' : (⇑AΛ')^[m] = _root_.id}
    {hE' : (⇑AE')^[m] = _root_.id} {hT' : (⇑AT')^[m] = _root_.id}
    {hi' : ∀ x, i' (AΛ' x) = AE' (i' x)} {hp' : ∀ x, p' (AE' x) = AT' (p' x)}
    {hpi' : ∀ x, p' (i' x) = 0} (hS : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact)
    (hS' : (i'.cyclicRepShortComplex p' hΛ' hE' hT' hi' hp' hpi').ShortExact) :
    ((i.prodMap i').cyclicRepShortComplex (p.prodMap p') (AΛ.iterate_prodCongr_eq_id hΛ hΛ')
      (AE.iterate_prodCongr_eq_id hE hE') (AT.iterate_prodCongr_eq_id hT hT')
      (fun x ↦ Prod.ext (hi x.1) (hi' x.2)) (fun x ↦ Prod.ext (hp x.1) (hp' x.2))
      (fun x ↦ Prod.ext (hpi x.1) (hpi' x.2))).ShortExact := by
  obtain ⟨hinj, hexact, hsurj⟩ := (shortExact_cyclicRepShortComplex_iff i p).1 hS
  obtain ⟨hinj', hexact', hsurj'⟩ := (shortExact_cyclicRepShortComplex_iff i' p').1 hS'
  exact (shortExact_cyclicRepShortComplex_iff _ _).2 ⟨hinj.prodMap hinj',
    Function.Exact.prodMap (f₁ := i.toIntLinearMap) (g₁ := p.toIntLinearMap)
      (f₂ := i'.toIntLinearMap) (g₂ := p'.toIntLinearMap) hexact hexact',
    hsurj.prodMap hsurj'⟩

end AddMonoidHom

open groupCohomology

namespace TauCeti

variable {Λ E T : Type} [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T] {m : ℕ} [NeZero m]
  {AΛ : Λ ≃+ Λ} {AE : E ≃+ E} {AT : T ≃+ T} {i : Λ →+ E} {p : E →+ T}
  {hΛ : (⇑AΛ)^[m] = _root_.id} {hE : (⇑AE)^[m] = _root_.id}
  {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)} {hp : ∀ x, p (AE x) = AT (p x)}
  {hpi : ∀ x, p (i x) = 0} (hS : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact)

/-- *The integral connecting class.* For the short exact sequence $`0 \to \Lambda \to E \to T \to 0`
of cyclic representations, let {lean}`t` be killed by the norm $`\sum_{j < m} A_T^j`, lift it to
$`s : E`, and write the norm $`\sum_{j < m} A_E^j(s)` as the image of a fixed point {lean}`v` of
{lean}`AΛ`. Then the connecting homomorphism sends the degree-$`1` class of {lean}`t` to the
degree-$`2` class of {lean}`v`. -/
theorem δ_cyclicRepShortComplex_groupCohomologyπOdd_one
    (t : LinearMap.ker (AT.cyclicRep hT).norm.asHom.hom.toLinearMap) (s : E) (hs : p s = t)
    (v : LinearMap.ker (applyAsHom (AΛ.cyclicRep hΛ) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (hv : i v = ∑ j ∈ Finset.range m, (⇑AE)^[j] s) :
    δ hS 1 2 rfl
        (groupCohomologyπOdd (AT.cyclicRep hT) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one t) =
      groupCohomologyπEven (AΛ.cyclicRep hΛ) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two v :=
  Rep.FiniteCyclicGroup.δ_groupCohomologyπOdd_one _ _ hS t s
    ((congrFun (AddMonoidHom.coe_cyclicRepHom_hom p hE hT hp) s).trans hs) v
    ((congrFun (AddMonoidHom.coe_cyclicRepHom_hom i hΛ hE hi) v).trans
      (hv.trans (AE.cyclicRepresentation_norm_apply hE s).symm))

/-- *The connecting class of $`v / m`.* If multiplication by {lean}`m` is injective on {lean}`E` and
{lean}`m • s = i v` for a fixed point {lean}`v` of {lean}`AΛ`, then the connecting homomorphism
sends the degree-$`1` class of the image {lean}`t` of {lean}`s` in {lean}`T` to the degree-$`2`
class of {lean}`v`. -/
theorem δ_cyclicRepShortComplex_groupCohomologyπOdd_one_of_nsmul_eq
    (hm : Function.Injective fun x : E ↦ m • x)
    (t : LinearMap.ker (AT.cyclicRep hT).norm.asHom.hom.toLinearMap) (s : E) (hs : p s = t)
    (v : LinearMap.ker (applyAsHom (AΛ.cyclicRep hΛ) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (hv : m • s = i v) :
    δ hS 1 2 rfl
        (groupCohomologyπOdd (AT.cyclicRep hT) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one t) =
      groupCohomologyπEven (AΛ.cyclicRep hΛ) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two v := by
  refine δ_cyclicRepShortComplex_groupCohomologyπOdd_one hS t s hs v ?_
  -- `s` is fixed by `AE`, since `m • AE s = AE (i v) = i (AΛ v) = i v = m • s`.
  have hfix : AE s = s := hm <| by
    simp only
    rw [← map_nsmul, hv, ← hi, (AΛ.mem_ker_cyclicRep_applyAsHom_sub_iff hΛ v.val).1 v.property]
  rw [Finset.sum_congr rfl fun j _ ↦ Function.iterate_fixed hfix j, Finset.sum_const,
    Finset.card_range, hv]

/-- *The connecting isomorphism $`H^1(C_m, T) \simeq H^2(C_m, \Lambda)`.* When multiplication by
{lean}`m` is bijective on {lean}`E`, for instance when {lean}`E` is a real vector space, the
cohomology of {lean}`E` vanishes in positive degrees and the connecting homomorphism of
$`0 \to \Lambda \to E \to T \to 0` is an isomorphism. -/
noncomputable def cyclicConnectingEquiv (hm : Function.Bijective fun x : E ↦ m • x) :
    groupCohomology (AT.cyclicRep hT) 1 ≃ₗ[ℤ] groupCohomology (AΛ.cyclicRep hΛ) 2 :=
  have : IsIso (δ hS 1 2 rfl) := isIso_δ_of_bijective_nsmul hS (n := 0) <| by
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  (asIso (δ hS 1 2 rfl)).toLinearEquiv

/-- The connecting isomorphism $`H^1(C_m, T) \simeq H^2(C_m, \Lambda)` is the connecting
homomorphism. -/
@[simp]
theorem cyclicConnectingEquiv_apply (hm : Function.Bijective fun x : E ↦ m • x)
    (x : groupCohomology (AT.cyclicRep hT) 1) :
    cyclicConnectingEquiv hS hm x = δ hS 1 2 rfl x :=
  (rfl)

/-- *Naturality under homomorphisms of cyclic groups.* Suppose $`\chi : C_l \to C_m` sends the
selected generator to its {lean}`d`-th power. Maps of exact sequences intertwining the {lean}`d`-th
iterates of the source automorphisms with the target automorphisms commute with the
connecting homomorphisms. This includes restriction, inflation, and coefficient maps. -/
theorem map_δ_cyclicRepShortComplex {l : ℕ} [NeZero l]
    {Λ' E' T' : Type} [AddCommGroup Λ'] [AddCommGroup E'] [AddCommGroup T']
    {AΛ' : Λ' ≃+ Λ'} {AE' : E' ≃+ E'} {AT' : T' ≃+ T'} {i' : Λ' →+ E'}
    {p' : E' →+ T'} {hΛ' : (⇑AΛ')^[l] = _root_.id} {hE' : (⇑AE')^[l] = _root_.id}
    {hT' : (⇑AT')^[l] = _root_.id} {hi' : ∀ x, i' (AΛ' x) = AE' (i' x)}
    {hp' : ∀ x, p' (AE' x) = AT' (p' x)} {hpi' : ∀ x, p' (i' x) = 0}
    (hS' : (i'.cyclicRepShortComplex p' hΛ' hE' hT' hi' hp' hpi').ShortExact)
    (χ : Multiplicative (ZMod l) →* Multiplicative (ZMod m)) (d : ℕ)
    (hχ : χ (.ofAdd 1) = (.ofAdd 1) ^ d)
    (fΛ : Λ →+ Λ') (fE : E →+ E') (fT : T →+ T')
    (hfΛ : ∀ x, fΛ ((⇑AΛ)^[d] x) = AΛ' (fΛ x))
    (hfE : ∀ x, fE ((⇑AE)^[d] x) = AE' (fE x))
    (hfT : ∀ x, fT ((⇑AT)^[d] x) = AT' (fT x))
    (hfi : ∀ x, fE (i x) = i' (fΛ x)) (hfp : ∀ x, fT (p x) = p' (fE x))
    (n q : ℕ) (hnq : n + 1 = q) (x : groupCohomology (AT.cyclicRep hT) n) :
    map χ (fΛ.cyclicRepResHom hΛ hΛ' χ d hχ hfΛ) q (δ hS n q hnq x) =
      δ hS' n q hnq (map χ (fT.cyclicRepResHom hT hT' χ d hχ hfT) n x) := by
  let F : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).map (resFunctor χ) ⟶
      i'.cyclicRepShortComplex p' hΛ' hE' hT' hi' hp' hpi' :=
    { τ₁ := fΛ.cyclicRepResHom hΛ hΛ' χ d hχ hfΛ
      τ₂ := fE.cyclicRepResHom hE hE' χ d hχ hfE
      τ₃ := fT.cyclicRepResHom hT hT' χ d hχ hfT
      comm₁₂ := by
        ext x
        -- Extensionality exposes linear maps with restricted module instances. Express their
        -- evaluations as intertwining maps so that the characteristic evaluation lemmas match.
        change (i'.cyclicRepHom hΛ' hE' hi').hom
            ((fΛ.cyclicRepResHom hΛ hΛ' χ d hχ hfΛ).hom x) =
          (fE.cyclicRepResHom hE hE' χ d hχ hfE).hom ((i.cyclicRepHom hΛ hE hi).hom x)
        simpa only [AddMonoidHom.coe_cyclicRepResHom_hom,
          AddMonoidHom.coe_cyclicRepHom_hom] using (hfi x).symm
      comm₂₃ := by
        ext x
        -- As in the first square, use the underlying intertwining-map evaluations.
        change (p'.cyclicRepHom hE' hT' hp').hom
            ((fE.cyclicRepResHom hE hE' χ d hχ hfE).hom x) =
          (fT.cyclicRepResHom hT hT' χ d hχ hfT).hom ((p.cyclicRepHom hE hT hp).hom x)
        simpa only [AddMonoidHom.coe_cyclicRepResHom_hom,
          AddMonoidHom.coe_cyclicRepHom_hom] using (hfp x).symm }
  exact congr($(TauCeti.groupCohomology.δ_naturality χ hS hS' F n q hnq) x)

end TauCeti

/-! ### Products -/

namespace TauCeti

section Prod

variable {T M : Type} [AddCommGroup T] [AddCommGroup M] {m : ℕ} [NeZero m] {A : T ≃+ T}
  {B : M ≃+ M} (hA : (⇑A)^[m] = _root_.id) (hB : (⇑B)^[m] = _root_.id)

/-- *Degree-one classes of a product.* The identification of $`H^1(C_m, T \times M)` with
$`H^1(C_m, T) \times H^1(C_m, M)` by the projections sends the class of a norm-zero element
$`(t, u)` of $`T \times M` to the pair of the classes of $`t` and $`u`. -/
theorem groupCohomologyProdEquiv_groupCohomologyπOdd_one
    (x : LinearMap.ker
      ((A.prodCongr B).cyclicRep (A.iterate_prodCongr_eq_id hA hB)).norm.asHom.hom.toLinearMap)
    (y : LinearMap.ker (A.cyclicRep hA).norm.asHom.hom.toLinearMap)
    (z : LinearMap.ker (B.cyclicRep hB).norm.asHom.hom.toLinearMap)
    (hy : (y : T) = (x : T × M).1) (hz : (z : M) = (x : T × M).2) :
    (AddEquiv.cyclicRepBinaryBiconeIsBilimit hA hB).groupCohomologyProdEquiv 1
        (groupCohomologyπOdd _ (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one x) =
      (groupCohomologyπOdd (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one y,
        groupCohomologyπOdd (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one 1 odd_one z) := by
  rw [Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply]
  apply Prod.ext
  · apply map_groupCohomologyπOdd_one (A.cyclicRep hA) (.ofAdd 1)
      mem_zpowers_ofAdd_one (MonoidHom.id _) mem_zpowers_ofAdd_one 1 (by simp)
      (AddEquiv.cyclicRepBinaryBicone hA hB).fst x y
    simp only [Finset.sum_range_one, pow_zero, map_one,
      AddEquiv.cyclicRepBinaryBicone]
    erw [AddMonoidHom.coe_cyclicRepHom_hom]
    exact hy
  · apply map_groupCohomologyπOdd_one (B.cyclicRep hB) (.ofAdd 1)
      mem_zpowers_ofAdd_one (MonoidHom.id _) mem_zpowers_ofAdd_one 1 (by simp)
      (AddEquiv.cyclicRepBinaryBicone hA hB).snd x z
    simp only [Finset.sum_range_one, pow_zero, map_one,
      AddEquiv.cyclicRepBinaryBicone]
    erw [AddMonoidHom.coe_cyclicRepHom_hom]
    exact hz

/-- *Degree-two classes of a product.* The identification of $`H^2(C_m, T \times M)` with
$`H^2(C_m, T) \times H^2(C_m, M)` by the projections sends the class of a fixed point $`(t, u)` of
$`A \times B` to the pair of the classes of $`t` and $`u`. -/
theorem groupCohomologyProdEquiv_groupCohomologyπEven_two
    (x : LinearMap.ker (applyAsHom ((A.prodCongr B).cyclicRep (A.iterate_prodCongr_eq_id hA hB))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (y : LinearMap.ker (applyAsHom (A.cyclicRep hA) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (z : LinearMap.ker (applyAsHom (B.cyclicRep hB) (.ofAdd 1) - 𝟙 _).hom.toLinearMap)
    (hy : (y : T) = (x : T × M).1) (hz : (z : M) = (x : T × M).2) :
    (AddEquiv.cyclicRepBinaryBiconeIsBilimit hA hB).groupCohomologyProdEquiv 2
        (groupCohomologyπEven _ (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two x) =
      (groupCohomologyπEven (A.cyclicRep hA) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two y,
        groupCohomologyπEven (B.cyclicRep hB) (.ofAdd 1) mem_zpowers_ofAdd_one 2 even_two z) := by
  rw [Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply]
  apply Prod.ext
  · apply map_groupCohomologyπEven_two (A.cyclicRep hA) (.ofAdd 1)
      mem_zpowers_ofAdd_one (MonoidHom.id _) mem_zpowers_ofAdd_one 1 (by simp)
      (AddEquiv.cyclicRepBinaryBicone hA hB).fst 1 (by simp) x y
    simp only [one_smul, AddEquiv.cyclicRepBinaryBicone]
    erw [AddMonoidHom.coe_cyclicRepHom_hom]
    exact hy
  · apply map_groupCohomologyπEven_two (B.cyclicRep hB) (.ofAdd 1)
      mem_zpowers_ofAdd_one (MonoidHom.id _) mem_zpowers_ofAdd_one 1 (by simp)
      (AddEquiv.cyclicRepBinaryBicone hA hB).snd 1 (by simp) x z
    simp only [one_smul, AddEquiv.cyclicRepBinaryBicone]
    erw [AddMonoidHom.coe_cyclicRepHom_hom]
    exact hz

end Prod

section ProdShortComplex

variable {Λ E T Λ' E' T' : Type} [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T]
  [AddCommGroup Λ'] [AddCommGroup E'] [AddCommGroup T'] {m : ℕ} [NeZero m]
  {AΛ : Λ ≃+ Λ} {AE : E ≃+ E} {AT : T ≃+ T} {i : Λ →+ E} {p : E →+ T}
  {hΛ : (⇑AΛ)^[m] = _root_.id} {hE : (⇑AE)^[m] = _root_.id}
  {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)} {hp : ∀ x, p (AE x) = AT (p x)}
  {hpi : ∀ x, p (i x) = 0} (hS : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact)
  {AΛ' : Λ' ≃+ Λ'} {AE' : E' ≃+ E'} {AT' : T' ≃+ T'} {i' : Λ' →+ E'} {p' : E' →+ T'}
  {hΛ' : (⇑AΛ')^[m] = _root_.id} {hE' : (⇑AE')^[m] = _root_.id}
  {hT' : (⇑AT')^[m] = _root_.id} {hi' : ∀ x, i' (AΛ' x) = AE' (i' x)}
  {hp' : ∀ x, p' (AE' x) = AT' (p' x)} {hpi' : ∀ x, p' (i' x) = 0}
  (hS' : (i'.cyclicRepShortComplex p' hΛ' hE' hT' hi' hp' hpi').ShortExact)
  (hS₂ : ((i.prodMap i').cyclicRepShortComplex (p.prodMap p') (AΛ.iterate_prodCongr_eq_id hΛ hΛ')
    (AE.iterate_prodCongr_eq_id hE hE') (AT.iterate_prodCongr_eq_id hT hT')
    (fun x ↦ Prod.ext (hi x.1) (hi' x.2)) (fun x ↦ Prod.ext (hp x.1) (hp' x.2))
    (fun x ↦ Prod.ext (hpi x.1) (hpi' x.2))).ShortExact)

/-- Naturality of the connecting homomorphism of the product sequence along the first
projection. -/
private theorem map_fst_δ_cyclicRepShortComplex_prodMap (n q : ℕ) (hnq : n + 1 = q)
    (x : groupCohomology ((AT.prodCongr AT').cyclicRep (AT.iterate_prodCongr_eq_id hT hT')) n)
    (hi₂ : ∀ x, (i.prodMap i') ((AΛ.prodCongr AΛ') x) =
      (AE.prodCongr AE') ((i.prodMap i') x))
    (hp₂ : ∀ x, (p.prodMap p') ((AE.prodCongr AE') x) =
      (AT.prodCongr AT') ((p.prodMap p') x))
    (hpi₂ : ∀ x, (p.prodMap p') ((i.prodMap i') x) = 0) :
    map (MonoidHom.id _) (AddEquiv.cyclicRepBinaryBicone hΛ hΛ').fst q (δ hS₂ n q hnq x) =
      δ hS n q hnq (map (MonoidHom.id _) (AddEquiv.cyclicRepBinaryBicone hT hT').fst n x) := by
  let F : ((i.prodMap i').cyclicRepShortComplex (p.prodMap p')
    (AΛ.iterate_prodCongr_eq_id hΛ hΛ') (AE.iterate_prodCongr_eq_id hE hE')
    (AT.iterate_prodCongr_eq_id hT hT') hi₂ hp₂ hpi₂) ⟶
      (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi) :=
    { τ₁ := (AddEquiv.cyclicRepBinaryBicone hΛ hΛ').fst
      τ₂ := (AddEquiv.cyclicRepBinaryBicone hE hE').fst
      τ₃ := (AddEquiv.cyclicRepBinaryBicone hT hT').fst
      comm₁₂ := by
        dsimp only [AddEquiv.cyclicRepBinaryBicone, AddMonoidHom.cyclicRepShortComplex]
        erw [← AddMonoidHom.cyclicRepHom_comp, ← AddMonoidHom.cyclicRepHom_comp]
        rfl
      comm₂₃ := by
        dsimp only [AddEquiv.cyclicRepBinaryBicone, AddMonoidHom.cyclicRepShortComplex]
        erw [← AddMonoidHom.cyclicRepHom_comp, ← AddMonoidHom.cyclicRepHom_comp]
        rfl }
  exact congr($(_root_.groupCohomology.δ_naturality hS₂ hS F n q hnq) x)

/-- Naturality of the connecting homomorphism of the product sequence along the second
projection. -/
private theorem map_snd_δ_cyclicRepShortComplex_prodMap (n q : ℕ) (hnq : n + 1 = q)
    (x : groupCohomology ((AT.prodCongr AT').cyclicRep (AT.iterate_prodCongr_eq_id hT hT')) n)
    (hi₂ : ∀ x, (i.prodMap i') ((AΛ.prodCongr AΛ') x) =
      (AE.prodCongr AE') ((i.prodMap i') x))
    (hp₂ : ∀ x, (p.prodMap p') ((AE.prodCongr AE') x) =
      (AT.prodCongr AT') ((p.prodMap p') x))
    (hpi₂ : ∀ x, (p.prodMap p') ((i.prodMap i') x) = 0) :
    map (MonoidHom.id _) (AddEquiv.cyclicRepBinaryBicone hΛ hΛ').snd q (δ hS₂ n q hnq x) =
      δ hS' n q hnq (map (MonoidHom.id _) (AddEquiv.cyclicRepBinaryBicone hT hT').snd n x) := by
  let F : ((i.prodMap i').cyclicRepShortComplex (p.prodMap p')
    (AΛ.iterate_prodCongr_eq_id hΛ hΛ') (AE.iterate_prodCongr_eq_id hE hE')
    (AT.iterate_prodCongr_eq_id hT hT') hi₂ hp₂ hpi₂) ⟶
      (i'.cyclicRepShortComplex p' hΛ' hE' hT' hi' hp' hpi') :=
    { τ₁ := (AddEquiv.cyclicRepBinaryBicone hΛ hΛ').snd
      τ₂ := (AddEquiv.cyclicRepBinaryBicone hE hE').snd
      τ₃ := (AddEquiv.cyclicRepBinaryBicone hT hT').snd
      comm₁₂ := by
        dsimp only [AddEquiv.cyclicRepBinaryBicone, AddMonoidHom.cyclicRepShortComplex]
        erw [← AddMonoidHom.cyclicRepHom_comp, ← AddMonoidHom.cyclicRepHom_comp]
        rfl
      comm₂₃ := by
        dsimp only [AddEquiv.cyclicRepBinaryBicone, AddMonoidHom.cyclicRepShortComplex]
        erw [← AddMonoidHom.cyclicRepHom_comp, ← AddMonoidHom.cyclicRepHom_comp]
        rfl }
  exact congr($(_root_.groupCohomology.δ_naturality hS₂ hS' F n q hnq) x)

/-- *The connecting homomorphism of a product.* For equivariant exact sequences
$`0 \to \Lambda \to E \to T \to 0` and $`0 \to \Lambda' \to E' \to T' \to 0`, the connecting
homomorphism $`H^n(C_m, T \times T') \longrightarrow H^q(C_m, \Lambda \times \Lambda')` of the
product sequence (short exact by {name}`AddMonoidHom.shortExact_cyclicRepShortComplex_prodMap`) is
the product of the two connecting homomorphisms, once the cohomology of each product is identified
with the product of the cohomologies by the projections. -/
theorem groupCohomologyProdEquiv_δ_cyclicRepShortComplex_prodMap (n q : ℕ) (hnq : n + 1 = q)
    (x : groupCohomology ((AT.prodCongr AT').cyclicRep (AT.iterate_prodCongr_eq_id hT hT')) n) :
    (AddEquiv.cyclicRepBinaryBiconeIsBilimit hΛ hΛ').groupCohomologyProdEquiv q
        (δ hS₂ n q hnq x) =
      Prod.map (δ hS n q hnq) (δ hS' n q hnq)
        ((AddEquiv.cyclicRepBinaryBiconeIsBilimit hT hT').groupCohomologyProdEquiv n x) := by
  have hi₂ : ∀ x, (i.prodMap i') ((AΛ.prodCongr AΛ') x) =
      (AE.prodCongr AE') ((i.prodMap i') x) := fun x ↦ Prod.ext (hi x.1) (hi' x.2)
  have hp₂ : ∀ x, (p.prodMap p') ((AE.prodCongr AE') x) =
      (AT.prodCongr AT') ((p.prodMap p') x) := fun x ↦ Prod.ext (hp x.1) (hp' x.2)
  have hpi₂ : ∀ x, (p.prodMap p') ((i.prodMap i') x) = 0 :=
    fun x ↦ Prod.ext (hpi x.1) (hpi' x.2)
  -- Each component is the naturality of the connecting homomorphism along a projection.
  have h₁ := map_fst_δ_cyclicRepShortComplex_prodMap (hΛ' := hΛ') (hE' := hE') (hT' := hT')
    (hi' := hi') (hp' := hp') (hpi' := hpi') hS hS₂ n q hnq x hi₂ hp₂ hpi₂
  have h₂ := map_snd_δ_cyclicRepShortComplex_prodMap (hΛ := hΛ) (hE := hE) (hT := hT)
    (hi := hi) (hp := hp) (hpi := hpi) hS' hS₂ n q hnq x hi₂ hp₂ hpi₂
  exact Prod.ext
    ((Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply_fst _ q _).trans <| h₁.trans <|
      congrArg (δ hS n q hnq) (Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply_fst
        (AddEquiv.cyclicRepBinaryBiconeIsBilimit hT hT') n x).symm)
    ((Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply_snd _ q _).trans <| h₂.trans <|
      congrArg (δ hS' n q hnq) (Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv_apply_snd
        (AddEquiv.cyclicRepBinaryBiconeIsBilimit hT hT') n x).symm)

/-- *The connecting isomorphism of a product.* When multiplication by {lean}`m` is bijective on
{lean}`E` and on {lean}`E'`, the connecting isomorphism
$`H^1(C_m, T \times T') \simeq H^2(C_m, \Lambda \times \Lambda')` of the product sequence is the
product of the connecting isomorphisms $`H^1(C_m, T) \simeq H^2(C_m, \Lambda)` and
$`H^1(C_m, T') \simeq H^2(C_m, \Lambda')`, once the cohomology of each product is identified with
the product of the cohomologies by the projections. -/
theorem groupCohomologyProdEquiv_cyclicConnectingEquiv (hm : Function.Bijective fun x : E ↦ m • x)
    (hm' : Function.Bijective fun x : E' ↦ m • x)
    (x : groupCohomology ((AT.prodCongr AT').cyclicRep (AT.iterate_prodCongr_eq_id hT hT')) 1) :
    (AddEquiv.cyclicRepBinaryBiconeIsBilimit hΛ hΛ').groupCohomologyProdEquiv 2
        (cyclicConnectingEquiv hS₂ (hm.prodMap hm') x) =
      Prod.map (cyclicConnectingEquiv hS hm) (cyclicConnectingEquiv hS' hm')
        ((AddEquiv.cyclicRepBinaryBiconeIsBilimit hT hT').groupCohomologyProdEquiv 1 x) := by
  rw [cyclicConnectingEquiv_apply,
    groupCohomologyProdEquiv_δ_cyclicRepShortComplex_prodMap hS hS' hS₂ 1 2 rfl x]
  exact Prod.ext (cyclicConnectingEquiv_apply hS hm _).symm
    (cyclicConnectingEquiv_apply hS' hm' _).symm

end ProdShortComplex

end TauCeti

/-! ### Trivial actions -/

namespace TauCeti

open scoped Pointwise

section Trivial

variable (T : Type) [AddCommGroup T] (m : ℕ) [NeZero m]

/-- *Odd-degree cohomology of the trivial action.* When $`C_m` acts trivially on {lean}`T`, its
cohomology in odd degree is the {lean}`m`-torsion $`T[m]`: the class of a norm-zero element $`x`
corresponds to $`x` itself. -/
noncomputable def groupCohomologyOddEquivTorsionBy (i : ℕ) (hi : Odd i) :
    groupCohomology ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) i ≃ₗ[ℤ]
      Submodule.torsionBy ℤ T m :=
  let ι := (Submodule.torsionBy ℤ T m).subtype.codRestrict _ fun x ↦
    (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).2 x.property
  (LinearEquiv.ofBijective ((groupCohomologyπOdd ((AddEquiv.refl T).cyclicRep
      (AddEquiv.iterate_refl m)) (.ofAdd 1) mem_zpowers_ofAdd_one i hi).hom ∘ₗ ι)
    ⟨fun x y h ↦ by
      simp only [LinearMap.comp_apply] at h
      rw [groupCohomologyπOdd_eq_iff, AddEquiv.mem_range_cyclicRep_refl_applyAsHom_sub_iff] at h
      simpa [ι, sub_eq_zero] using h,
    fun c ↦ by
      obtain ⟨x, rfl⟩ := groupCohomologyπOdd_surjective _ _ mem_zpowers_ofAdd_one i hi c
      -- `ι` sends `⟨x, _⟩` to `x`.
      exact ⟨⟨x, (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).1 x.property⟩, rfl⟩⟩).symm

/-- The odd-degree class corresponding to $`x : T[m]` is the class of {lean}`x`. -/
theorem groupCohomologyOddEquivTorsionBy_symm_apply (i : ℕ) (hi : Odd i)
    (x : Submodule.torsionBy ℤ T m) :
    (groupCohomologyOddEquivTorsionBy T m i hi).symm x =
      groupCohomologyπOdd ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi ⟨x, (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).2 x.property⟩ :=
  (rfl)

/-- The odd-degree class of a norm-zero element {lean}`x` corresponds to {lean}`x` in $`T[m]`. -/
theorem groupCohomologyOddEquivTorsionBy_groupCohomologyπOdd (i : ℕ) (hi : Odd i)
    (x : LinearMap.ker
      ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)).norm.asHom.hom.toLinearMap) :
    groupCohomologyOddEquivTorsionBy T m i hi
      (groupCohomologyπOdd ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi x) =
      ⟨x, (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).1 x.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply, groupCohomologyOddEquivTorsionBy_symm_apply]

/-- *Even-degree cohomology of the trivial action.* When $`C_m` acts trivially on {lean}`T`, its
cohomology in positive even degree is $`T / m T`: the class of $`x` corresponds to the coset of
$`x`. -/
noncomputable def groupCohomologyEvenEquivQuotSMulTop (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) i ≃ₗ[ℤ]
      QuotSMulTop (m : ℤ) T :=
  let ι := (LinearMap.id : T →ₗ[ℤ] T).codRestrict _
    (AddEquiv.mem_ker_cyclicRep_refl_applyAsHom_sub (m := m))
  let φ := (groupCohomologyπEven ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m))
    (.ofAdd 1) mem_zpowers_ofAdd_one i hi).hom ∘ₗ ι
  have hφ : Function.Surjective φ := fun c ↦ by
    obtain ⟨x, rfl⟩ := groupCohomologyπEven_surjective _ _ mem_zpowers_ofAdd_one i hi c
    -- `ι` sends `x` to `⟨x, _⟩`.
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker φ = (m : ℤ) • (⊤ : Submodule ℤ T) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, groupCohomologyπEven_eq_zero_iff,
      AddEquiv.mem_range_cyclicRep_refl_norm_iff]
    simp [ι, Submodule.mem_smul_pointwise_iff_exists]
  ((Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)).symm

/-- The even-degree class corresponding to the coset of {lean}`x` is the class of {lean}`x`. -/
theorem groupCohomologyEvenEquivQuotSMulTop_symm_mk (i : ℕ) [NeZero i] (hi : Even i) (x : T) :
    (groupCohomologyEvenEquivQuotSMulTop T m i hi).symm (Submodule.Quotient.mk x) =
      groupCohomologyπEven ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi ⟨x, AddEquiv.mem_ker_cyclicRep_refl_applyAsHom_sub x⟩ :=
  -- Each step holds by `rfl` in Mathlib: `LinearEquiv.symm_symm`, `Submodule.quotEquivOfEq_mk`
  -- and `LinearMap.quotKerEquivOfSurjective_apply_mk`. Rewriting with them is not possible here:
  -- once the definition is unfolded, the goal is not type-correct at implicit transparency.
  (rfl)

/-- The even-degree class of {lean}`x` corresponds to the coset of {lean}`x` in $`T / m T`. -/
theorem groupCohomologyEvenEquivQuotSMulTop_groupCohomologyπEven (i : ℕ) [NeZero i]
    (hi : Even i)
    (x : LinearMap.ker (applyAsHom ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    groupCohomologyEvenEquivQuotSMulTop T m i hi
      (groupCohomologyπEven ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi x) = Submodule.Quotient.mk (x : T) := by
  have hx : (groupCohomologyEvenEquivQuotSMulTop T m i hi).symm (Submodule.Quotient.mk x) =
      groupCohomologyπEven ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi x := by
    rw [groupCohomologyEvenEquivQuotSMulTop_symm_mk]
  rw [← hx, LinearEquiv.apply_symm_apply]

end Trivial

section TrivialConnecting

variable {Λ E T : Type} [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T] {m : ℕ} [NeZero m]
  {i : Λ →ₗ[ℤ] E} {p : E →ₗ[ℤ] T}
  (hinj : Function.Injective i) (hexact : Function.Exact i p) (hsurj : Function.Surjective p)

/-- *The connecting map of trivial actions is the snake map.* For the trivial actions of $`C_m` on
an exact sequence $`0 \to \Lambda \to E \to T \to 0`, identify $`H^1(C_m, T)` with $`T[m]` and
$`H^2(C_m, \Lambda)` with $`\Lambda / m \Lambda`. Then the connecting homomorphism {name}`δ` becomes
the snake-lemma connecting map {name}`TauCeti.torsionByδ`, which sends $`t` to the coset of $`v`
when $`m \cdot s = i v` for a lift $`s` of $`t`. -/
theorem groupCohomologyEvenEquivQuotSMulTop_δ
    (x : groupCohomology ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) 1) :
    groupCohomologyEvenEquivQuotSMulTop Λ m 2 even_two
        (δ (i.toAddMonoidHom.shortExact_cyclicRepShortComplex p.toAddMonoidHom
          (hE := AddEquiv.iterate_refl m) (hi := by simp) (hp := by simp)
          (hpi := by simpa using hexact.apply_apply_eq_zero) hinj hexact hsurj) 1 2 rfl x) =
      torsionByδ (m : ℤ) hexact hinj hsurj (groupCohomologyOddEquivTorsionBy T m 1 odd_one x) := by
  -- Write `x` as the class of `t ∈ T[m]`, lift `t` to `s : E` and write `m • s = i v`.
  obtain ⟨t, rfl⟩ := (groupCohomologyOddEquivTorsionBy T m 1 odd_one).symm.surjective x
  obtain ⟨s, hs⟩ := hsurj t
  obtain ⟨v, hv⟩ := (hexact (m • s)).1 <| by
    rw [map_nsmul, hs, ← natCast_zsmul]
    exact (Submodule.mem_torsionBy_iff _ _).1 t.property
  -- `δ` sends the class of `t` to the class of `v`, and so does the snake map.
  have hδ := δ_cyclicRepShortComplex_groupCohomologyπOdd_one
    (i.toAddMonoidHom.shortExact_cyclicRepShortComplex p.toAddMonoidHom
      (hΛ := AddEquiv.iterate_refl m) (hE := AddEquiv.iterate_refl m)
      (hT := AddEquiv.iterate_refl m) (hi := by simp) (hp := by simp)
      (hpi := by simpa using hexact.apply_apply_eq_zero) hinj hexact hsurj)
    ⟨t, (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).2 t.property⟩ s (by simpa using hs)
    ⟨v, AddEquiv.mem_ker_cyclicRep_refl_applyAsHom_sub v⟩ (by simp [hv])
  rw [LinearEquiv.apply_symm_apply, groupCohomologyOddEquivTorsionBy_symm_apply, hδ,
    groupCohomologyEvenEquivQuotSMulTop_groupCohomologyπEven,
    torsionByδ_eq hexact hinj hsurj t hs (by rw [hv, natCast_zsmul])]

/-- *$`T[m] \simeq \Lambda / m \Lambda` is the connecting isomorphism.* When multiplication by
{lean}`m` is bijective on {lean}`E`, the snake-lemma isomorphism $`T[m] \simeq \Lambda / m \Lambda`
is the connecting isomorphism $`H^1(C_m, T) \simeq H^2(C_m, \Lambda)` of the trivial actions, read
through $`H^1(C_m, T) \simeq T[m]` and $`H^2(C_m, \Lambda) \simeq \Lambda / m \Lambda`. -/
theorem torsionByδEquiv_eq_trans_cyclicConnectingEquiv
    (hm : Function.Bijective fun x : E ↦ m • x) :
    torsionByδEquiv (m : ℤ) hexact hinj hsurj (by simpa only [natCast_zsmul] using hm) =
      ((groupCohomologyOddEquivTorsionBy T m 1 odd_one).symm.trans
        (cyclicConnectingEquiv (i.toAddMonoidHom.shortExact_cyclicRepShortComplex
          p.toAddMonoidHom (hE := AddEquiv.iterate_refl m) (hi := by simp)
          (hp := by simp) (hpi := by simpa using hexact.apply_apply_eq_zero) hinj hexact hsurj)
          hm)).trans (groupCohomologyEvenEquivQuotSMulTop Λ m 2 even_two) :=
  LinearEquiv.ext fun t ↦ by
    simp [groupCohomologyEvenEquivQuotSMulTop_δ hinj hexact hsurj]

end TrivialConnecting

/-! ### The action of $`C_2` by negation -/

section Negation

variable (T : Type) [AddCommGroup T]

/-- *Odd-degree cohomology of the action by negation.* When the generator of $`C_2` acts on
{lean}`T` by $`x \mapsto -x`, the norm $`x + (-x)` vanishes and the image of $`\rho(g) - 𝟙` is
$`2 T`, so the cohomology in odd degree is $`T / 2 T`: the class of $`x` corresponds to the coset of
$`x`. -/
noncomputable def groupCohomologyOddNegEquivQuotSMulTop (i : ℕ) (hi : Odd i) :
    groupCohomology ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) i ≃ₗ[ℤ]
      QuotSMulTop (2 : ℤ) T :=
  let ι := (LinearMap.id : T →ₗ[ℤ] T).codRestrict _ AddEquiv.mem_ker_cyclicRep_neg_norm
  let φ := (groupCohomologyπOdd ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T))
    (.ofAdd 1) mem_zpowers_ofAdd_one i hi).hom ∘ₗ ι
  have hφ : Function.Surjective φ := fun c ↦ by
    obtain ⟨x, rfl⟩ := groupCohomologyπOdd_surjective _ _ mem_zpowers_ofAdd_one i hi c
    -- `ι` sends `x` to `⟨x, _⟩`.
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker φ = (2 : ℤ) • (⊤ : Submodule ℤ T) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, groupCohomologyπOdd_eq_zero_iff,
      AddEquiv.mem_range_cyclicRep_neg_applyAsHom_sub_iff]
    simp [ι, Submodule.mem_smul_pointwise_iff_exists]
  ((Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)).symm

/-- The odd-degree class corresponding to the coset of {lean}`x` is the class of {lean}`x`. -/
theorem groupCohomologyOddNegEquivQuotSMulTop_symm_mk (i : ℕ) (hi : Odd i) (x : T) :
    (groupCohomologyOddNegEquivQuotSMulTop T i hi).symm (Submodule.Quotient.mk x) =
      groupCohomologyπOdd ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi ⟨x, AddEquiv.mem_ker_cyclicRep_neg_norm x⟩ :=
  -- As for `groupCohomologyEvenEquivQuotSMulTop_symm_mk`, each step holds by `rfl` in Mathlib,
  -- but rewriting with them is not possible once the definition is unfolded.
  (rfl)

/-- The odd-degree class of {lean}`x` corresponds to the coset of {lean}`x` in $`T / 2 T`. -/
theorem groupCohomologyOddNegEquivQuotSMulTop_groupCohomologyπOdd (i : ℕ) (hi : Odd i)
    (x : LinearMap.ker
      ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)).norm.asHom.hom.toLinearMap) :
    groupCohomologyOddNegEquivQuotSMulTop T i hi
      (groupCohomologyπOdd ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi x) = Submodule.Quotient.mk (x : T) := by
  rw [← LinearEquiv.eq_symm_apply, groupCohomologyOddNegEquivQuotSMulTop_symm_mk]

/-- *Even-degree cohomology of the action by negation.* When the generator of $`C_2` acts on
{lean}`T` by $`x \mapsto -x`, its fixed points are the $`2`-torsion $`T[2]` and the norm $`x + (-x)`
vanishes, so the cohomology in positive even degree is $`T[2]`: the class of $`x \in T[2]`
corresponds to $`x`. -/
noncomputable def groupCohomologyEvenNegEquivTorsionBy (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) i ≃ₗ[ℤ]
      Submodule.torsionBy ℤ T 2 :=
  let ι := (Submodule.torsionBy ℤ T 2).subtype.codRestrict _ fun x ↦
    (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).2 x.property
  (LinearEquiv.ofBijective ((groupCohomologyπEven ((AddEquiv.neg T).cyclicRep
      (AddEquiv.iterate_neg_two T)) (.ofAdd 1) mem_zpowers_ofAdd_one i hi).hom ∘ₗ ι)
    ⟨fun x y h ↦ by
      simp only [LinearMap.comp_apply] at h
      rw [groupCohomologyπEven_eq_iff, AddEquiv.mem_range_cyclicRep_neg_norm_iff] at h
      simpa [ι, sub_eq_zero] using h,
    fun c ↦ by
      obtain ⟨x, rfl⟩ := groupCohomologyπEven_surjective _ _ mem_zpowers_ofAdd_one i hi c
      -- `ι` sends `⟨x, _⟩` to `x`.
      exact ⟨⟨x, (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).1 x.property⟩, rfl⟩⟩).symm

/-- The even-degree class corresponding to $`x : T[2]` is the class of {lean}`x`. -/
theorem groupCohomologyEvenNegEquivTorsionBy_symm_apply (i : ℕ) [NeZero i] (hi : Even i)
    (x : Submodule.torsionBy ℤ T 2) :
    (groupCohomologyEvenNegEquivTorsionBy T i hi).symm x =
      groupCohomologyπEven ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi
        ⟨x, (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).2 x.property⟩ :=
  (rfl)

/-- The even-degree class of a fixed point {lean}`x` corresponds to {lean}`x` in $`T[2]`. -/
theorem groupCohomologyEvenNegEquivTorsionBy_groupCohomologyπEven (i : ℕ) [NeZero i]
    (hi : Even i)
    (x : LinearMap.ker (applyAsHom ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    groupCohomologyEvenNegEquivTorsionBy T i hi
      (groupCohomologyπEven ((AddEquiv.neg T).cyclicRep (AddEquiv.iterate_neg_two T)) (.ofAdd 1)
        mem_zpowers_ofAdd_one i hi x) =
      ⟨x, (AddEquiv.mem_ker_cyclicRep_neg_applyAsHom_sub_iff _).1 x.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply, groupCohomologyEvenNegEquivTorsionBy_symm_apply]

/-- For $`d \ne 0`, the second cohomology of $`C_2` acting on {lean}`ZMod d` by negation has
{lean}`gcd 2 d` elements: it is the $`2`-torsion of {lean}`ZMod d`. -/
theorem natCard_groupCohomology_two_neg_zmod (d : ℕ) [NeZero d] :
    Nat.card (groupCohomology ((AddEquiv.neg (ZMod d)).cyclicRep (AddEquiv.iterate_neg_two _)) 2) =
      Nat.gcd 2 d := by
  rw [Nat.card_congr (groupCohomologyEvenNegEquivTorsionBy (ZMod d) 2 even_two).toEquiv]
  -- `AddSubgroup.torsionBy` is the additive subgroup underlying `Submodule.torsionBy ℤ`.
  simpa using ZMod.card_torsionBy 2 d

end Negation

end TauCeti
