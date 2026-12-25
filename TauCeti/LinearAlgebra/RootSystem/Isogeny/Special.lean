/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Power
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.SpecialMap
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.SpecialMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The special isogenies of the pinned $`B_2`, $`G_2` and $`F_4` root data

The root data of $`B_2` and $`F_4` over a field of characteristic two, and that of $`G_2` over a
field of characteristic three, admit an isogeny with themselves which exchanges the two root
lengths. These three types are the only ones: exchanging the two lengths identifies the root system
with its dual, and among the non-simply-laced irreducible types only $`B_2`, $`F_4` and $`G_2` are
self-dual, the ratio of the two lengths then fixing the characteristic. The resulting _special
isogenies_ of the pinned Chevalley groups are the ones whose odd powers cut out the Suzuki and Ree
groups. This file constructs all three, on the pinned root data
{name}`TauCeti.DynkinType.typeBSimplyConnectedRootDatum` at rank two,
{name}`TauCeti.DynkinType.g2SimplyConnectedRootDatum` and
{name}`TauCeti.DynkinType.f4SimplyConnectedRootDatum`.

## The construction

All three are instances of {name}`TauCeti.RootPairingIsogeny.ofMatrix`, so all four pieces of data
are explicit integer tables and no carrier is chosen from an existence theorem. The character and
cocharacter lattices are $`\operatorname{Fin}(\operatorname{rank}(t)) \to \mathbb{Z}` in the
fundamental-weight and simple-coroot bases, and the whole isogeny is determined by the single matrix
acting on the character lattice: the cocharacter map is its transpose, and the index bijection and
exponents are then forced.

That matrix is itself forced by the length-exchanging permutation $`\sigma` of the Bourbaki-numbered
simple roots and by the normalised squared lengths $`\mathcal{l}` of
{name}`TauCeti.DynkinType.rootLength`. Writing $`x` for a character in the fundamental-weight basis,
it is

```
(A x) i = ℓ (σ i) * x (σ i),
```

with $`\sigma` the pinned {name}`TauCeti.lengthPermRankTwo` for $`B_2` and $`G_2` and
{name}`TauCeti.lengthPermF4` for $`F_4`. On the simple roots this reads
$`A(\alpha(\sigma(i))) = \ell(\sigma(i)) \cdot \alpha(i)`, which is the defining relation
$`f(b(\alpha)) = q(\alpha) \cdot \alpha` of a special isogeny of root data, with the isogeny
exponent $`q` at a simple root the _other_ length; squaring it gives $`A^2 = p`, since
$`\mathcal{l}` takes the two values $`1` and $`p` and $`\sigma` exchanges them.
{forward}`TauCeti.DynkinType.b2SpecialIsogeny_mul_self` and its $`G_2` and $`F_4` counterparts are
that square relation, in the form $`\tau \circ \tau = \operatorname{Frob}_p` on root data.

The index tables extend $`\sigma` from the simple roots to all eight, twelve, respectively
forty-eight, roots. They are not free choices either: $`A` is invertible over $`\mathbb{Q}`, so the
index bijection and the exponents are determined by the matrix, and the tables merely record the
resulting values so that the defining equations reduce.

All three sets of tables and their matrix equations already exist, in
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.SpecialMap`,
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.SpecialMap` and
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap`: they supply the
matrices, the index bijections, and the exponents. The $`G_2` and $`F_4` data are tabulated on the
root indices of their own pinned datum, so the squared-length tables
{name}`TauCeti.DynkinType.g2Length` and {name}`TauCeti.DynkinType.f4Length` are the exponents
outright, while the rank-two specialisation of the uniform type $`B_n` enumeration carries its own
transported exponent {name}`TauCeti.DynkinType.b2SpecialIsogenyExponent`. All this file adds is the
bundled isogeny in each case, and the relations that are statements about it.

## Main definitions

* {forward}`TauCeti.DynkinType.b2SpecialIsogeny`: the special isogeny of the pinned $`B_2` root
  datum, belonging to characteristic two.
* {forward}`TauCeti.DynkinType.g2SpecialIsogeny`: the special isogeny of the pinned $`G_2` root
  datum, belonging to characteristic three.
* {forward}`TauCeti.DynkinType.f4SpecialIsogeny`: the special isogeny of the pinned $`F_4` root
  datum, belonging to characteristic two.

## Main results

* {forward}`TauCeti.DynkinType.b2SpecialIsogeny_mul_self`,
  {forward}`TauCeti.DynkinType.g2SpecialIsogeny_mul_self` and
  {forward}`TauCeti.DynkinType.f4SpecialIsogeny_mul_self`: composing the special isogeny with itself
  gives scaling by the characteristic, which is the root-datum form of
  $`\tau^2 = \operatorname{Frob}_p`.
* {forward}`TauCeti.DynkinType.b2SpecialIsogeny_pow_mul_self`,
  {forward}`TauCeti.DynkinType.g2SpecialIsogeny_pow_mul_self` and
  {forward}`TauCeti.DynkinType.f4SpecialIsogeny_pow_mul_self`: the same relation at every power,
  which at an odd exponent is the square relation the Suzuki and Ree groups are cut out by.
* {forward}`TauCeti.DynkinType.b2SpecialIsogeny_weightMap_root_typeBSimpleIndex`,
  {forward}`TauCeti.DynkinType.g2SpecialIsogeny_weightMap_root_castLE` and
  {forward}`TauCeti.DynkinType.f4SpecialIsogeny_weightMap_root_castAdd`: the defining relation on
  the simple roots, in the form the group-scheme isogeny is pinned by.
* {forward}`TauCeti.DynkinType.b2SpecialIsogeny_exponent_typeBSimpleIndex_eq_one_iff`,
  {forward}`TauCeti.DynkinType.g2SpecialIsogeny_exponent_castLE_eq_one_iff` and its $`F_4`
  counterpart: on the simple roots the exponent is $`1` exactly at a short node, read off as
  {name}`TauCeti.DynkinType.IsLongSimpleRoot`.

## References

These are the special isogenies in characteristics two and three at the level of root data; the
group-scheme isogeny $`\tau` is built from them. A
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Index")}`TauCeti.SuzukiReeIndex` selects
$`\tau_X` and takes odd powers of it, with its exponent convention stated against
{name}`TauCeti.DynkinType.IsLongSimpleRoot` and the length permutations pinned in
{module}`TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic`. The three types here are all
there is, since
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SpecialNodePermutations")}`TauCeti.DynkinType.exists_isSpecialNodePerm_iff`
shows that no other valid Dynkin type admits a length-exchanging node permutation at all.

* R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS 80 (1968), §11.
* Schémas en groupes (SGA 3), Exposé XXI, 6.8, and Exposé XXII.
* R. W. Carter, _Simple Groups of Lie Type_, §§12.3--12.4.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

/-! ## $`B_2` in characteristic two -/

/-- *The special isogeny of the pinned $`B_2` root datum*, belonging to characteristic two. Its
character-lattice map is {name}`TauCeti.DynkinType.b2SpecialIsogenyMatrix`; the map on cocharacters
is the transposed matrix, and the two are related by the dot-product pairing of the datum. Unlike
the $`G_2` and $`F_4` cases the rescaling exponent is not a squared-length table read off the
coordinate enumeration, because the pinned type $`B_n` datum indexes its roots uniformly in the
rank: it is the transported table {name}`TauCeti.DynkinType.b2SpecialIsogenyExponent`, still $`1` on
a short root and $`2` on a long one. -/
noncomputable def b2SpecialIsogeny :
    RootPairingIsogeny (typeBSimplyConnectedRootDatum 2) (typeBSimplyConnectedRootDatum 2) :=
  RootPairingIsogeny.ofMatrix _ _ toLinearMap_typeBSimplyConnectedRootDatum
    toLinearMap_typeBSimplyConnectedRootDatum b2SpecialIsogenyMatrix b2SpecialIsogenyIndexEquiv
    b2SpecialIsogenyExponent b2SpecialIsogenyExponent_pos
    (by rw [det_b2SpecialIsogenyMatrix]; norm_num)
    b2SpecialIsogenyMatrix_mulVec_root
    b2SpecialIsogenyMatrix_transpose_mulVec_coroot

@[simp] lemma b2SpecialIsogeny_weightMap :
    b2SpecialIsogeny.weightMap = b2SpecialIsogenyMatrix.mulVecLin := by
  rw [b2SpecialIsogeny]
  simp

/-- In fundamental-weight coordinates, {lean}`b2SpecialIsogeny.weightMap` evaluates {lean}`χ` at
{lean}`lengthPermRankTwo i` and rescales by the squared root length at {lean}`lengthPermRankTwo i`.
-/
theorem b2SpecialIsogeny_weightMap_apply (χ : Fin 2 → ℤ) (i : Fin 2) :
    b2SpecialIsogeny.weightMap χ i =
      (B 2).rootLength (lengthPermRankTwo i) * χ (lengthPermRankTwo i) := by
  fin_cases i <;>
    simp [b2SpecialIsogenyMatrix_def, rootLength_B, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma b2SpecialIsogeny_coweightMap :
    b2SpecialIsogeny.coweightMap = b2SpecialIsogenyMatrixᵀ.mulVecLin := by
  rw [b2SpecialIsogeny]
  simp

@[simp] lemma b2SpecialIsogeny_indexEquiv_apply (i : Fin (2 * 2 ^ 2)) :
    b2SpecialIsogeny.indexEquiv i = b2SpecialIsogenyIndexEquiv i := by
  rw [b2SpecialIsogeny]
  simp

@[simp] lemma b2SpecialIsogeny_exponent (i : Fin (2 * 2 ^ 2)) :
    b2SpecialIsogeny.exponent i = b2SpecialIsogenyExponent i := by
  rw [b2SpecialIsogeny]
  simp

/-- *The square of the special isogeny of $`B_2` is scaling by two.* This is the root-datum form of
the relation $`\tau^2 = \operatorname{Frob}_p` that identifies the exceptional isogeny in
characteristic $`p`; the square relation is the root-datum input for constructing the exceptional
Steinberg endomorphisms used to define the Suzuki groups. -/
@[simp] theorem b2SpecialIsogeny_mul_self :
    b2SpecialIsogeny * b2SpecialIsogeny =
      RootPairingIsogeny.smulId (typeBSimplyConnectedRootDatum 2) 2 := by
  rw [RootPairingIsogeny.mul_def]
  refine RootPairingIsogeny.ext ?_ ?_ ?_ ?_
  · simpa using b2SpecialIsogenyMatrix_mulVecLin_comp_self
  · simpa using b2SpecialIsogenyMatrix_transpose_mulVecLin_comp_self
  · ext i
    simpa only [RootPairingIsogeny.comp_indexEquiv, RootPairingIsogeny.smulId_indexEquiv,
      Equiv.trans_apply, Equiv.refl_apply, b2SpecialIsogeny_indexEquiv_apply] using
      congrArg Fin.val (b2SpecialIsogenyIndexEquiv_apply_apply i)
  · funext i
    simp only [RootPairingIsogeny.comp_exponent, RootPairingIsogeny.smulId_exponent]
    have htwo : ((2 : ℕ+) : ℤ) = 2 := by norm_num
    rw [htwo]
    simpa only [b2SpecialIsogeny_exponent, b2SpecialIsogeny_indexEquiv_apply] using
      b2SpecialIsogenyExponent_mul_exponent i

/-- *The powers of the special isogeny of $`B_2` square to the powers of two.* At
$`n = 2 \cdot m + 1` this is the root-datum form of the square relation satisfied by the Steinberg
endomorphism whose fixed points are the Suzuki group $`{}^2B_2(2^{2m+1})`. -/
theorem b2SpecialIsogeny_pow_mul_self (n : ℕ) :
    b2SpecialIsogeny ^ n * b2SpecialIsogeny ^ n =
      RootPairingIsogeny.smulId (typeBSimplyConnectedRootDatum 2) (2 ^ n) :=
  RootPairingIsogeny.pow_mul_self_eq_smulId _ b2SpecialIsogeny_mul_self n

/-- *The defining relation of the special isogeny of $`B_2` on the simple roots.* The character map
carries the simple root at the length-exchanged node to the simple root at {lean}`i`, rescaled by
the squared length of that other node. This is the root-datum form of
$`\tau (x_{\alpha} (t)) = x_{\sigma(\alpha)} (t^q)` for $`\alpha` the simple root at {lean}`i`: the
character map is the pullback along $`\tau`, so the coefficient
{lean}`(B 2).rootLength (lengthPermRankTwo i)` here is $`q`, indexed by $`\alpha` and not by
$`\sigma(\alpha)`. Since $`\sigma` exchanges the two lengths, $`q` is $`1` when $`\alpha` is long
and $`2` when $`\alpha` is short. Read instead at the pullback index $`\sigma(\alpha)`, which is how
the isogeny's {name (full := TauCeti.RootPairingIsogeny.exponent)}`exponent` field is indexed, the
same table takes the value $`1` at the short node; that is
{forward}`TauCeti.DynkinType.b2SpecialIsogeny_exponent_typeBSimpleIndex_eq_one_iff`. -/
theorem b2SpecialIsogeny_weightMap_root_typeBSimpleIndex (i : Fin 2) :
    b2SpecialIsogeny.weightMap
        ((typeBSimplyConnectedRootDatum 2).root (typeBSimpleIndex 2 (lengthPermRankTwo i))) =
      (B 2).rootLength (lengthPermRankTwo i) •
        (typeBSimplyConnectedRootDatum 2).root (typeBSimpleIndex 2 i) := by
  rw [b2SpecialIsogeny.root_weightMap]
  simp only [b2SpecialIsogeny_exponent, b2SpecialIsogeny_indexEquiv_apply,
    b2SpecialIsogenyExponent_typeBSimpleIndex, b2SpecialIsogenyIndexEquiv_typeBSimpleIndex,
    lengthPermRankTwo_lengthPermRankTwo]
  simp only [Int.cast_id]

/-- The exponent of the special isogeny of $`B_2` at a simple root is $`1` exactly at the short
node. The {name (full := TauCeti.RootPairingIsogeny.exponent)}`exponent` field is indexed by the
source of the character map, which is $`\sigma(\alpha)` and not $`\alpha` in
$`\tau (x_{\alpha} (t)) = x_{\sigma(\alpha)} (t^q)`; as $`\sigma` exchanges the two lengths, the
value $`1` at the short node $`\sigma(\alpha)` is the exponent $`q = 1` at the long simple root
$`\alpha`. So this is the convention that the exceptional isogeny raises a long root parameter to
the first power and a short one to the characteristic. -/
theorem b2SpecialIsogeny_exponent_typeBSimpleIndex_eq_one_iff (i : Fin 2) :
    b2SpecialIsogeny.exponent (typeBSimpleIndex 2 i) = 1 ↔ ¬ (B 2).IsLongSimpleRoot i := by
  rw [b2SpecialIsogeny_exponent]
  exact b2SpecialIsogenyExponent_typeBSimpleIndex_eq_one_iff i

/-! ## $`G_2` in characteristic three -/

/-- The square of the transposed character-lattice special matrix of $`G_2` is three times the
identity matrix. -/
private lemma g2SpecialIsogenyMatrix_transpose_mul_self :
    g2SpecialIsogenyMatrixᵀ * g2SpecialIsogenyMatrixᵀ =
      (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [← transpose_mul, g2SpecialIsogenyMatrix_mul_self, transpose_smul, transpose_one]

private lemma g2SpecialIsogenyMatrix_mulVecLin_comp_self :
    g2SpecialIsogenyMatrix.mulVecLin ∘ₗ g2SpecialIsogenyMatrix.mulVecLin =
      (3 : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) := by
  rw [← Matrix.mulVecLin_mul, g2SpecialIsogenyMatrix_mul_self]
  ext x i
  simp

private lemma g2SpecialIsogenyMatrix_transpose_mulVecLin_comp_self :
    g2SpecialIsogenyMatrixᵀ.mulVecLin ∘ₗ g2SpecialIsogenyMatrixᵀ.mulVecLin =
      (3 : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) := by
  rw [← Matrix.mulVecLin_mul, g2SpecialIsogenyMatrix_transpose_mul_self]
  ext x i
  simp

/-- *The special isogeny of the pinned $`G_2` root datum*, belonging to characteristic three. Its
character-lattice map is {name}`TauCeti.DynkinType.g2SpecialIsogenyMatrix`; the map on cocharacters
is the transposed matrix, and the two are related by the dot-product pairing of the datum. The
rescaling exponent needs no table of its own: the pinned datum is tabulated on its own root indices,
so the squared-length table {name}`TauCeti.DynkinType.g2Length` already is it. -/
def g2SpecialIsogeny :
    RootPairingIsogeny g2SimplyConnectedRootDatum g2SimplyConnectedRootDatum :=
  RootPairingIsogeny.ofMatrix _ _ g2SimplyConnectedRootDatum_toLinearMap
    g2SimplyConnectedRootDatum_toLinearMap g2SpecialIsogenyMatrix g2SpecialIsogenyIndexEquiv
    g2Length g2Length_pos
    (by rw [det_g2SpecialIsogenyMatrix]; norm_num)
    g2SpecialIsogenyMatrix_mulVec_root
    g2SpecialIsogenyMatrix_transpose_mulVec_coroot

@[simp] lemma g2SpecialIsogeny_weightMap :
    g2SpecialIsogeny.weightMap = g2SpecialIsogenyMatrix.mulVecLin := by
  rw [g2SpecialIsogeny]
  simp

/-- In fundamental-weight coordinates, {lean}`g2SpecialIsogeny.weightMap` evaluates {lean}`χ` at
{lean}`lengthPermRankTwo i` and rescales by the squared root length at {lean}`lengthPermRankTwo i`.
-/
theorem g2SpecialIsogeny_weightMap_apply (χ : Fin 2 → ℤ) (i : Fin 2) :
    g2SpecialIsogeny.weightMap χ i =
      G2.rootLength (lengthPermRankTwo i) * χ (lengthPermRankTwo i) := by
  fin_cases i <;>
    simp [g2SpecialIsogenyMatrix_def, rootLength_G2, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma g2SpecialIsogeny_coweightMap :
    g2SpecialIsogeny.coweightMap = g2SpecialIsogenyMatrixᵀ.mulVecLin := by
  rw [g2SpecialIsogeny]
  simp

@[simp] lemma g2SpecialIsogeny_indexEquiv_apply (i : Fin 12) :
    g2SpecialIsogeny.indexEquiv i = g2SpecialIsogenyIndex i := by
  rw [g2SpecialIsogeny]
  simp

@[simp] lemma g2SpecialIsogeny_exponent (i : Fin 12) :
    g2SpecialIsogeny.exponent i = g2Length i := by
  rw [g2SpecialIsogeny]
  simp

/-- *The square of the special isogeny of $`G_2` is scaling by three.* This is the root-datum form
of the relation $`\tau^2 = \operatorname{Frob}_p` that identifies the exceptional isogeny in
characteristic $`p`. -/
@[simp] theorem g2SpecialIsogeny_mul_self :
    g2SpecialIsogeny * g2SpecialIsogeny =
      RootPairingIsogeny.smulId g2SimplyConnectedRootDatum 3 := by
  rw [RootPairingIsogeny.mul_def]
  refine RootPairingIsogeny.ext ?_ ?_ ?_ ?_
  · simpa using g2SpecialIsogenyMatrix_mulVecLin_comp_self
  · simpa using g2SpecialIsogenyMatrix_transpose_mulVecLin_comp_self
  · ext i
    simpa only [RootPairingIsogeny.comp_indexEquiv, RootPairingIsogeny.smulId_indexEquiv,
      Equiv.trans_apply, Equiv.refl_apply, g2SpecialIsogeny_indexEquiv_apply] using
      congrArg Fin.val (g2SpecialIsogenyIndex_involutive i)
  · funext i
    simp only [RootPairingIsogeny.comp_exponent, RootPairingIsogeny.smulId_exponent]
    have hthree : ((3 : ℕ+) : ℤ) = 3 := by norm_num
    rw [hthree]
    simpa only [g2SpecialIsogeny_exponent, g2SpecialIsogeny_indexEquiv_apply] using
      g2Length_mul_g2Length_g2SpecialIsogenyIndex i

/-- *The powers of the special isogeny of $`G_2` square to the powers of three.* At
$`n = 2 \cdot m + 1` this is the root-datum form of the square relation satisfied by the Steinberg
endomorphism whose fixed points are the Ree group $`{}^2G_2(3^{2m+1})`. -/
theorem g2SpecialIsogeny_pow_mul_self (n : ℕ) :
    g2SpecialIsogeny ^ n * g2SpecialIsogeny ^ n =
      RootPairingIsogeny.smulId g2SimplyConnectedRootDatum (3 ^ n) :=
  RootPairingIsogeny.pow_mul_self_eq_smulId _ g2SpecialIsogeny_mul_self n

/-- *The defining relation of the special isogeny of $`G_2` on the simple roots.* The character map
carries the simple root at the length-exchanged node to the simple root at {lean}`i`, rescaled by
the squared length of that other node. This is the root-datum form of
$`\tau (x_{\alpha} (t)) = x_{\sigma(\alpha)} (t^q)` with $`q = 1` at a long simple root and $`q = 3`
at a short one. -/
theorem g2SpecialIsogeny_weightMap_root_castLE (i : Fin 2) :
    g2SpecialIsogeny.weightMap
        (g2SimplyConnectedRootDatum.root (Fin.castLE (by omega) (lengthPermRankTwo i))) =
      G2.rootLength (lengthPermRankTwo i) •
        g2SimplyConnectedRootDatum.root (Fin.castLE (by omega) i) := by
  rw [g2SpecialIsogeny.root_weightMap]
  simp only [g2SpecialIsogeny_exponent, g2SpecialIsogeny_indexEquiv_apply, g2Length_castLE,
    g2SpecialIsogenyIndex_castLE, lengthPermRankTwo_lengthPermRankTwo]
  simp only [Int.cast_id]

/-- The exponent of the special isogeny of $`G_2` at a simple root is $`1` exactly at the short
node, which is the convention that the exceptional isogeny raises a long root parameter to the
first power and a short one to the characteristic. -/
theorem g2SpecialIsogeny_exponent_castLE_eq_one_iff (i : Fin 2) :
    g2SpecialIsogeny.exponent (Fin.castLE (by omega) i) = 1 ↔ ¬ G2.IsLongSimpleRoot i := by
  rw [g2SpecialIsogeny_exponent]
  exact g2Length_castLE_eq_one_iff i

/-! ## $`F_4` in characteristic two -/

/-- *The special isogeny of the pinned $`F_4` root datum*, belonging to characteristic two. Its
character-lattice map is {name}`TauCeti.DynkinType.f4SpecialIsogenyMatrix`; the map on cocharacters
is the transposed matrix, and the two are related by the dot-product pairing of the datum. The
rescaling exponent needs no table of its own: the pinned datum is tabulated on its own root indices,
so the squared-length table {name}`TauCeti.DynkinType.f4Length` already is it. -/
noncomputable def f4SpecialIsogeny :
    RootPairingIsogeny f4SimplyConnectedRootDatum f4SimplyConnectedRootDatum :=
  RootPairingIsogeny.ofMatrix _ _ f4SimplyConnectedRootDatum_toLinearMap_apply_apply
    f4SimplyConnectedRootDatum_toLinearMap_apply_apply f4SpecialIsogenyMatrix
    f4SpecialIsogenyIndexEquiv f4Length f4Length_pos
    (by rw [det_f4SpecialIsogenyMatrix]; norm_num)
    f4SpecialIsogenyMatrix_mulVec_root
    f4SpecialIsogenyMatrix_transpose_mulVec_coroot

@[simp] lemma f4SpecialIsogeny_weightMap :
    f4SpecialIsogeny.weightMap = f4SpecialIsogenyMatrix.mulVecLin := by
  rw [f4SpecialIsogeny]
  simp

/-- In fundamental-weight coordinates, {lean}`f4SpecialIsogeny.weightMap` evaluates {lean}`χ` at
{lean}`lengthPermF4 i` and rescales by the squared root length at {lean}`lengthPermF4 i`. -/
theorem f4SpecialIsogeny_weightMap_apply (χ : Fin 4 → ℤ) (i : Fin 4) :
    f4SpecialIsogeny.weightMap χ i =
      F4.rootLength (lengthPermF4 i) * χ (lengthPermF4 i) := by
  fin_cases i <;>
    simp [f4SpecialIsogenyMatrix_def, rootLength_F4, lengthPermF4_apply,
      Matrix.vecHead, Matrix.vecTail]

@[simp] lemma f4SpecialIsogeny_coweightMap :
    f4SpecialIsogeny.coweightMap = f4SpecialIsogenyMatrixᵀ.mulVecLin := by
  rw [f4SpecialIsogeny]
  simp

@[simp] lemma f4SpecialIsogeny_indexEquiv_apply (i : Fin 48) :
    f4SpecialIsogeny.indexEquiv i = f4SpecialIsogenyIndex i := by
  rw [f4SpecialIsogeny]
  simp

@[simp] lemma f4SpecialIsogeny_exponent (i : Fin 48) :
    f4SpecialIsogeny.exponent i = f4Length i := by
  rw [f4SpecialIsogeny]
  simp

/-- *The square of the special isogeny of $`F_4` is scaling by two.* This is the root-datum form of
the relation $`\tau^2 = \operatorname{Frob}_p` that identifies the exceptional isogeny in
characteristic $`p`. -/
@[simp] theorem f4SpecialIsogeny_mul_self :
    f4SpecialIsogeny * f4SpecialIsogeny =
      RootPairingIsogeny.smulId f4SimplyConnectedRootDatum 2 := by
  rw [RootPairingIsogeny.mul_def]
  refine RootPairingIsogeny.ext ?_ ?_ ?_ ?_
  · simpa using f4SpecialIsogenyMatrix_mulVecLin_comp_self
  · simpa using f4SpecialIsogenyMatrix_transpose_mulVecLin_comp_self
  · ext i
    simpa only [RootPairingIsogeny.comp_indexEquiv, RootPairingIsogeny.smulId_indexEquiv,
      Equiv.trans_apply, Equiv.refl_apply, f4SpecialIsogeny_indexEquiv_apply] using
      congrArg Fin.val (f4SpecialIsogenyIndex_involutive i)
  · funext i
    simp only [RootPairingIsogeny.comp_exponent, RootPairingIsogeny.smulId_exponent]
    have htwo : ((2 : ℕ+) : ℤ) = 2 := by norm_num
    rw [htwo]
    simpa only [f4SpecialIsogeny_exponent, f4SpecialIsogeny_indexEquiv_apply] using
      f4Length_mul_f4Length_specialIsogenyIndex i

/-- *The powers of the special isogeny of $`F_4` square to the powers of two.* At
$`n = 2 \cdot m + 1` this is the root-datum form of the square relation satisfied by the Steinberg
endomorphism whose fixed points are the Ree group $`{}^2F_4(2^{2m+1})`; at $`n = 1` it underlies
$`{}^2F_4(2)`, whose derived subgroup is the Tits group. -/
theorem f4SpecialIsogeny_pow_mul_self (n : ℕ) :
    f4SpecialIsogeny ^ n * f4SpecialIsogeny ^ n =
      RootPairingIsogeny.smulId f4SimplyConnectedRootDatum (2 ^ n) :=
  RootPairingIsogeny.pow_mul_self_eq_smulId _ f4SpecialIsogeny_mul_self n

/-- *The defining relation of the special isogeny of $`F_4` on the simple roots.* The character map
carries the simple root at the length-exchanged node to the simple root at {lean}`i`, rescaled by
the squared length of that other node. This is the root-datum form of
$`\tau (x_{\alpha} (t)) = x_{\sigma(\alpha)} (t^q)` with $`q = 1` at a long simple root and $`q = 2`
at a short one. -/
theorem f4SpecialIsogeny_weightMap_root_castAdd (i : Fin 4) :
    f4SpecialIsogeny.weightMap
        (f4SimplyConnectedRootDatum.root (Fin.castAdd 44 (lengthPermF4 i))) =
      F4.rootLength (lengthPermF4 i) • f4SimplyConnectedRootDatum.root (Fin.castAdd 44 i) := by
  rw [f4SpecialIsogeny.root_weightMap]
  simp only [f4SpecialIsogeny_exponent, f4SpecialIsogeny_indexEquiv_apply, f4Length_castAdd,
    f4SpecialIsogenyIndex_castAdd, lengthPermF4_lengthPermF4]
  simp only [Int.cast_id]

/-- The exponent of the special isogeny of $`F_4` at a simple root is $`1` exactly at a short node,
which is the convention that the exceptional isogeny raises a long root parameter to the first
power and a short one to the characteristic. -/
theorem f4SpecialIsogeny_exponent_castAdd_eq_one_iff (i : Fin 4) :
    f4SpecialIsogeny.exponent (Fin.castAdd 44 i) = 1 ↔ ¬ F4.IsLongSimpleRoot i := by
  rw [f4SpecialIsogeny_exponent]
  exact f4Length_castAdd_eq_one_iff i

end TauCeti.DynkinType
