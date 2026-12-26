/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.Algebra.CharP.LinearMaps
public import TauCeti.Algebra.MonoidAlgebra.TotalQuotient
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Multiplicative
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Induction
public import TauCeti.RepresentationTheory.Induction.Artin.Spanning
import TauCeti.Algebra.CharP.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonsingularity of the Cartan matrix of a finite group algebra

Let $`k` be a field and $`G` a finite group. This file proves Serre's theorem on the finiteness of
the cokernel of the Cartan map $`K_0(\operatorname{proj} k[G]) \to G_0(\operatorname{mod} k[G])`
(Serre, *Linear Representations of Finite Groups*, Theorem 35): multiplication by $`|G|` carries
$`G_0(\operatorname{mod} k[G])` into the image of the Cartan map
({forward}`TauCeti.natCard_nsmul_mem_range_cartanMap`). Consequently, for any finite exhaustive
families of pairwise nonisomorphic indecomposable projectives $`(P(i))` and simple modules $`(S(i))`
over $`k[G]`, the determinant of the Cartan matrix $`C` divides $`|G|^{|I|}`
({forward}`TauCeti.det_cartanMatrix_dvd_natCard_pow`) and is therefore nonzero
({forward}`TauCeti.det_cartanMatrix_ne_zero`).

Combined with the block factorisation of the Cartan determinant for a central element $`a` of
$`k[G]` ({name}`TauCeti.cartanMatrix_det_eq` in
{module}`TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ZBlock`), this yields the
nonsingularity of both diagonal blocks: $`\det C_z \ne 0`
({forward}`TauCeti.det_cartanZBlock_ne_zero`) and $`\det C_1 \ne 0`
({forward}`TauCeti.det_cartanOneBlock_ne_zero`).

Combining {forward}`TauCeti.det_cartanZBlock_ne_zero` with the ring-general equivalence between
nonsingularity of $`C_z` and the multiplicative-function principle
({name}`TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one` in
{module}`TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Multiplicative`) yields the
unconditional multiplicative-function theorem over a finite field
({forward}`TauCeti.eq_one_of_multiplicative_of_eq_one_of_projective`).

## Proof

1. *Modular Artin induction into the Cartan image*: over a semisimple ring $`R`,
   {name}`TauCeti.cartanMap` of $`R` is bijective
   ({name}`TauCeti.cartanMap_bijective_of_isSemisimpleRing`). In prime characteristic $`p`, every
   subgroup $`D \le G` with $`\neg p \mid |D|` has $`k[D]` semisimple by Maschke's theorem, so
   {name (full := TauCeti.cartanMap)}`cartanMap` of $`k[D]` is surjective. Since
   {forward_lean (ns := TauCeti)}`cartanMap` commutes with induction
   ({name}`Subgroup.cartanMap_comp_projIndK0`), {name}`TauCeti.indCyclicCoprimeK0` of $`k`, $`G`,
   $`p` is contained in the range of {name (full := TauCeti.cartanMap)}`cartanMap` of $`k[G]`, and
   {name}`TauCeti.modularArtin_natCard_nsmul_mem_indCyclicCoprimeK0` places $`|G| \cdot x` in the
   range of {name (full := TauCeti.cartanMap)}`cartanMap` of $`k[G]`. In characteristic zero,
   $`k[G]` is already semisimple.
2. *Nonsingularity of $`C` and $`C_z`*: lifting $`|G| \cdot [S j]` along
   {name (full := TauCeti.cartanMap)}`cartanMap` of $`k[G]` gives an integer matrix $`W` with
   $`C \cdot W = |G| \cdot 1`, so $`\det C \cdot \det W = |G|^{|I|} \ne 0`. Factoring
   $`\det C = \det C_z \cdot \det C_1` gives $`\det C_z \ne 0` and $`\det C_1 \ne 0`.
3. *Multiplicative-function principle over a finite field*: $`k[\Delta]` is finite with
   $`(\mathcal{l} : k[\Delta]) = 0` when $`k` is a finite field of characteristic $`\mathcal{l}`, so
   {name}`TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one` converts
   $`\det C_z \ne 0` into $`\varphi M = 1`.

## Main results

* {forward}`TauCeti.indCyclicCoprimeK0_le_range_cartanMap`: classes induced from cyclic subgroups of
  order prime to $`p` lie in the image of {name (full := TauCeti.cartanMap)}`cartanMap` of
  $`k[G]`.
* {forward}`TauCeti.natCard_nsmul_mem_range_cartanMap`: $`|G| \cdot x` lies in the image of
  {name (full := TauCeti.cartanMap)}`cartanMap` of $`k[G]` for every
  $`x \in G_0(\operatorname{mod} k[G])` and every field $`k`.
* {forward}`TauCeti.det_cartanMatrix_dvd_natCard_pow`, {forward}`TauCeti.det_cartanMatrix_ne_zero`:
  the Cartan determinant of $`k[G]` divides $`|G|^{|I|}` and is nonzero (Serre, Theorem 35).
* {forward}`TauCeti.det_cartanZBlock_ne_zero`, {forward}`TauCeti.det_cartanOneBlock_ne_zero`: both
  diagonal blocks of the Cartan matrix relative to a central element have nonzero determinant.
* {forward}`TauCeti.eq_one_of_multiplicative_of_eq_one_of_projective`: unconditional
  multiplicative-function vanishing principle for finite group algebras over a finite field.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Springer GTM 42 (1977), Theorem 35.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Lemma 2.10.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v

/-! ### Modular Artin induction into the image of the Cartan map -/

section CartanImage

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- *Classes induced from prime-to-{lean}`p` cyclic subgroups lie in the Cartan image.* In
characteristic {lean}`p`, every class induced from a cyclic subgroup of order coprime to {lean}`p`
lies in the range of {lean}`TauCeti.cartanMap k[G]`. -/
theorem indCyclicCoprimeK0_le_range_cartanMap (p : ℕ) [CharP k p] :
    indCyclicCoprimeK0 k G p ≤ (cartanMap k[G]).range := by
  refine (indClassesK0_le_iff k).mpr fun D hD y ↦ ?_
  have : NeZero (Nat.card D : k) :=
    ⟨(TauCeti.isUnit_natCast_of_coprime (R := k) p hD.2.symm).ne_zero⟩
  obtain ⟨z, rfl⟩ := (cartanMap_bijective_of_isSemisimpleRing k[↥D]).surjective y
  refine ⟨projIndK0 k D z, ?_⟩
  have hcomp := DFunLike.congr_fun (Subgroup.cartanMap_comp_projIndK0 (k := k) D) z
  simpa only [AddMonoidHom.comp_apply] using hcomp

/-- *Serre's theorem on the cokernel of the Cartan map.* For any field {lean}`k` and finite group
{lean}`G`, $`|G|` kills the cokernel of {lean}`TauCeti.cartanMap k[G]`: $`|G| \cdot x` lies in the
image of the Cartan map for every $`x \in G_0(\operatorname{mod} k[G])`. -/
theorem natCard_nsmul_mem_range_cartanMap
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    Nat.card G • x ∈ (cartanMap k[G]).range := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact indCyclicCoprimeK0_le_range_cartanMap p
      (modularArtin_natCard_nsmul_mem_indCyclicCoprimeK0 p x)
  · have : CharZero k := CharP.charP_to_charZero k
    have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    exact (cartanMap_bijective_of_isSemisimpleRing k[G]).surjective (Nat.card G • x)

end CartanImage

/-! ### Nonsingularity of the Cartan matrix and its $`\operatorname{Irr}_z` block -/

section Nonsingular

variable {k G : Type u} [Field k] [Group G] [Finite G]
variable {I : Type v} [Fintype I] [DecidableEq I]
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [hS : ∀ i, IsSimpleModule k[G] (S i)]
variable (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- *The Cartan determinant divides $`|G|^{|I|}`.* For any field {lean}`k` and finite group
{lean}`G`, the determinant of the Cartan matrix of $`k[G]` divides $`|G|^{|I|}`. -/
theorem det_cartanMatrix_dvd_natCard_pow :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  classical
  -- Lift `|G| • [S j]` along `cartanMap k[G]` to build `W : Matrix I I ℤ` with `C * W = |G| • 1`.
  set bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  set bS := simpleClassBasis S hSnoniso hSexhaustive
  have hlift (j : I) : ∃ y, cartanMap k[G] y = Nat.card G • bS j :=
    natCard_nsmul_mem_range_cartanMap (bS j)
  choose y hy using hlift
  let W : Matrix I I ℤ := Matrix.of fun i j ↦ bP.repr (y j) i
  have hmul : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive * W =
      (Nat.card G : ℤ) • (1 : Matrix I I ℤ) := by
    rw [cartanMatrix_eq_toMatrix]
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrepr : bS.repr (cartanMap k[G] (y j)) i =
        ∑ l : I,
          LinearMap.toMatrix bP bS (cartanMap k[G]).toIntLinearMap i l * W l j :=
      (congrFun (LinearMap.toMatrix_mulVec_repr bP bS (cartanMap k[G]).toIntLinearMap (y j)) i).symm
    rw [← hrepr, hy j, map_nsmul]
    simp [Finsupp.single_apply]
  refine ⟨W.det, ?_⟩
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact hdet.symm

/-- *Serre's Theorem 35: the Cartan matrix of a finite group algebra is nonsingular.* For any
field {lean}`k` and finite group {lean}`G`, the Cartan matrix of $`k[G]` has nonzero determinant. -/
theorem det_cartanMatrix_ne_zero :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
    (det_cartanMatrix_dvd_natCard_pow P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)

section ZBlock

variable (a : k[G]) (ha : a ∈ Set.center k[G])
variable (π : ∀ j : I, (P j).obj →ₗ[k[G]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))

include π hπ ha in
open Classical in
/-- *Nonsingularity of the $`\operatorname{Irr}_z`-block of the Cartan matrix.* For any central
element {lean}`a` of $`k[G]` and surjective covering maps $`\pi j : P j \twoheadrightarrow S j`, the
diagonal block $`C_z` at the simple modules moved by {lean}`a` has nonzero determinant. -/
theorem det_cartanZBlock_ne_zero :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  have hdet := det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [cartanMatrix_det_eq a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive π hπ ha] at hdet
  exact left_ne_zero_of_mul hdet

include π hπ ha in
open Classical in
/-- *Nonsingularity of the complementary block of the Cartan matrix.* For any central element
{lean}`a` of $`k[G]` and surjective covering maps $`\pi j : P j \twoheadrightarrow S j`, the
diagonal block $`C_1` at the simple modules fixed by {lean}`a` has nonzero determinant. -/
theorem det_cartanOneBlock_ne_zero :
    (cartanOneBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  have hdet := det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [cartanMatrix_det_eq a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive π hπ ha] at hdet
  exact right_ne_zero_of_mul hdet

end ZBlock

end Nonsingular

/-! ### Multiplicative-function vanishing principle over a finite field -/

section Multiplicative

open Classical in
/-- *Multiplicative-function vanishing principle over a finite field.* Let {lean}`k` be a finite
field of characteristic {lean}`ℓ`, {lean}`Δ` a finite group, and {lean}`a ∈ Set.center k[Δ]`. Given
finite exhaustive families of pairwise nonisomorphic indecomposable projectives $`(P(i))` and simple
$`k[\Delta]`-modules $`(S(i))` with surjective covering maps $`\pi j : P j \twoheadrightarrow S j`,
every $`\mathbb{Q}\ge0`-valued function {lean}`φ`, multiplicative in short exact sequences on finite
$`k[\Delta]`-modules on which {lean}`a` fixes no nonzero vector and equal to $`1` on projective such
modules, is identically $`1` on all such modules. -/
theorem eq_one_of_multiplicative_of_eq_one_of_projective
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Finite I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (φ : ModuleCat.{u} k[Δ] → ℚ≥0) (hmul : MultiplicativeInClass a ℓ φ)
    (hproj : ∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
      (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1)
    (M : ModuleCat.{u} k[Δ]) (hfinM : Finite M)
    (hzM : ∀ m : M, a • m = m → m = 0) :
    φ M = 1 := by
  classical
  let _ := Fintype.ofFinite I
  have : Finite k[Δ] := Module.finite_of_finite k
  have hℓ : (ℓ : k[Δ]) = 0 := by
    rw [← map_natCast (algebraMap k k[Δ]), CharP.cast_eq_zero, map_zero]
  exact (det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one hℓ ha P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive π hπ).mp
    (det_cartanZBlock_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive a ha π hπ)
    φ hmul hproj M hfinM (Module.nsmul_eq_zero_of_natCast_eq_zero hℓ) hzM

end Multiplicative

end TauCeti
