/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.RootChart
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit

import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.MonoidAlgebra.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The unity-root colimit is the group algebra of $`\mathbb{Q}/\mathbb{Z}`; invariants of the
infinite root chart

For a commutative ring $`A`, the unity-root colimit
$`H_A = C_A(1) = \operatorname{colim}_i A[h]/(h^{(i + 1)!} - 1)` ({name}`TauCeti.factorialRootChart`
applied to $`A` and $`1`) is the coordinate ring of the diagonalizable group
$`D(\mathbb{Q}/\mathbb{Z}) = \lim \mu_n`. This file makes that precise: the roots $`h_i` of $`H_A`
and the basis elements $`e_{[1/(i + 1)!]}` of the group algebra $`A[\mathbb{Q}/\mathbb{Z}]` satisfy
the same relations, so the universal property of the colimit gives the character map
$`F : H_A \to A[\mathbb{Q}/\mathbb{Z}]`, $`h_i \mapsto e_{[1/(i + 1)!]}`
({forward}`TauCeti.factorialRootChart.ratCharacter`). On every finite chart it restricts to the
finite character map $`F_n : A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]`
({name}`TauCeti.RootsOfUnityGroup.rootChartRatCharacter`), which is injective; and every basis
element $`e_{[k/n]}` is in the image of $`F_n`. Hence $`F` is an isomorphism of $`A`-algebras
$`E : H_A \simeq A[\mathbb{Q}/\mathbb{Z}]`
({forward}`TauCeti.factorialRootChart.ratCharacterEquiv`), under which the comultiplication
$`\Delta_A = \rho_1`, the augmentation $`\varepsilon_A` and the antipode $`S_A` of $`H_A` become the
comultiplication, counit and antipode of the group algebra. So $`E` is an isomorphism of bialgebras
for the bialgebra structure {name}`TauCeti.factorialRootChart.bialgebra` of $`H_A`
({forward}`TauCeti.factorialRootChart.ratCharacterBialgEquiv`).

Composing the universal coaction $`\rho_f : C_A(f) \to H_A \otimes_{A} C_A(f)` of $`H_A` on the
factorial root chart $`C_A(f)` with $`F \otimes id` gives the rational-character coaction
$`\eta_f : C_A(f) \to A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f)`,
$`u_i \mapsto e_{[1/(i + 1)!]} \otimes u_i`
({forward}`TauCeti.factorialRootChart.ratCharacterCoaction`), the $`\mathbb{Q}/\mathbb{Z}`-grading
of the infinite root chart. It is counital and coassociative for the Hopf algebra
$`A[\mathbb{Q}/\mathbb{Z}]`. Its coinvariants are exactly the constants: $`\eta_f(x) = 1 \otimes x`
if and only if $`x \in A`, and likewise for $`\rho_f`. Since $`H_A \cong A[\mathbb{Q}/\mathbb{Z}]`
is free, $`\rho_f(x) = 1 \otimes x` can be checked on a finite chart containing $`x`, where the
coinvariants are the constants by {name}`TauCeti.rootChartCoaction_eq_includeRight_iff`. So the
coefficient ring $`A` is the invariant algebra of the infinite root chart
({forward}`TauCeti.factorialRootChart.invariantEquiv`).

Nothing is assumed of $`A`: it may be the zero ring, nonreduced, or of positive characteristic, and
the nilpotents of the finite charts (for instance $`h - 1` in $`\mathbb{F}_2[h]/(h^2 - 1)`) are
kept. Here $`\mathbb{Q}/\mathbb{Z}` is {lean}`AddCircle (1 : ℚ)`.

## Main definitions

* {forward}`TauCeti.factorialRootChart.ratCharacter`: the character map
  $`F : H_A \to A[\mathbb{Q}/\mathbb{Z}]`, $`h_i \mapsto e_{[1/(i + 1)!]}`.
* {forward}`TauCeti.factorialRootChart.ratCharacterEquiv`: the $`A`-algebra isomorphism
  $`E : H_A \simeq A[\mathbb{Q}/\mathbb{Z}]` with underlying map $`F`.
* {forward}`TauCeti.factorialRootChart.ratCharacterBialgEquiv`: $`E` as an isomorphism of
  bialgebras.
* {forward}`TauCeti.factorialRootChart.ratCharacterCoaction`: the rational-character coaction
  $`\eta_f = (F \otimes id) \circ \rho_f : C_A(f) \to A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f)`.
* {forward}`TauCeti.factorialRootChart.invariantEquiv`: the isomorphism of $`A` with the equalizer
  of $`\eta_f` and $`x \mapsto 1 \otimes x`.

## Main results

* {forward}`TauCeti.factorialRootChart.ratCharacter_root_pow`: $`F(h_i^k) = e_{[k/(i + 1)!]}`.
* {forward}`TauCeti.factorialRootChart.ratCharacter_comp_ofRootChart`: for $`n \ne 0`,
  $`F \circ e_n = F_n`, where $`e_n : A[h]/(h^n - 1) \to H_A` is the extension of the $`n`th chart.
* {forward}`TauCeti.factorialRootChart.ratCharacter_injective`,
  {forward}`TauCeti.factorialRootChart.ratCharacter_surjective`: $`F` is bijective, for every $`A`.
* {forward}`TauCeti.factorialRootChart.ratCharacterEquiv_symm_single`: the inverse of $`E` sends
  $`a e_{[k/n]}` ($`k \in \mathbb{Z}/n`) to the image of $`a h^v` under $`e_n`, where
  $`v \in [0, n)` represents $`k`.
* {forward}`TauCeti.factorialRootChart.comulAlgHom_comp_ratCharacter`,
  {forward}`TauCeti.factorialRootChart.counitAlgHom_comp_ratCharacter`,
  {forward}`TauCeti.factorialRootChart.antipodeAlgHom_comp_ratCharacter`: $`F` intertwines
  $`\Delta_A`, $`\varepsilon_A` and $`S_A` with the Hopf algebra structure of
  $`A[\mathbb{Q}/\mathbb{Z}]`.
* {forward}`TauCeti.factorialRootChart.instModuleFree`: $`H_A` is a free $`A`-module.
* {forward}`TauCeti.factorialRootChart.ratCharacterCoaction_root_pow`:
  $`\eta_f(u_i^k) = e_{[k/(i + 1)!]} \otimes u_i^k`.
* {forward}`TauCeti.factorialRootChart.lid_comp_map_counitAlgHom_comp_ratCharacterCoaction`,
  {forward}`TauCeti.factorialRootChart.assoc_comp_map_comulAlgHom_comp_ratCharacterCoaction`:
  counitality and coassociativity of $`\eta_f`.
* {forward}`TauCeti.factorialRootChart.coaction_eq_includeRight_iff`: $`\rho_f(x) = 1 \otimes x` iff
  $`x \in A`.
* {forward}`TauCeti.factorialRootChart.ratCharacterCoaction_eq_includeRight_iff`: the infinite
  affine coinvariants, $`\eta_f(x) = 1 \otimes x` iff $`x \in A`, for every $`A` and $`f`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic schemes*,
  Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the infinite root chart as a colimit
  of the finite root charts, graded by $`\mathbb{Q}/\mathbb{Z}`, the character group of
  $`\lim \mu_n`, with invariant ring the coefficient ring.
-/

public section

open scoped Nat TensorProduct

namespace TauCeti.factorialRootChart

variable (A : Type*) [CommRing A]

/-- The character map $`F : C_A(1) \to A[\mathbb{Q}/\mathbb{Z}]` of the unity-root colimit: the
{lean}`A`-algebra map sending the root $`h_i` to the basis element $`e_{[1/(i + 1)!]}`. It restricts
to the character maps $`F_n : A[h]/(h^n - 1) \to A[\mathbb{Q}/\mathbb{Z}]`, $`h \mapsto e_{[1/n]}`,
of the finite charts ({forward}`TauCeti.factorialRootChart.ratCharacter_comp_ofRootChart`), and it
is an isomorphism ({forward}`TauCeti.factorialRootChart.ratCharacterEquiv`). Here
$`\mathbb{Q}/\mathbb{Z}` is {lean}`AddCircle (1 : ℚ)`. -/
noncomputable def ratCharacter :
    factorialRootChart A 1 →ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  lift (fun i => MonoidAlgebra.single
      (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1)
    (by simp [AddCircle.coe_period]) fun i => by
      -- `(i + 2) • [1/(i + 2)!] = [1/(i + 1)!]` in `ℚ/ℤ`.
      rw [MonoidAlgebra.single_ofAdd_coe_pow, one_pow, Nat.factorial_succ (i + 1)]
      congr 3
      push_cast
      field_simp
      ring

/-- The character map sends the root $`h_i` to the basis element $`e_{[1/(i + 1)!]}`. -/
@[simp]
theorem ratCharacter_root (i : ℕ) :
    ratCharacter A (root A 1 i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 :=
  lift_root _ _ i

/-- The character map sends $`h_i^k` to the basis element $`e_{[k/(i + 1)!]}`. -/
theorem ratCharacter_root_pow (i k : ℕ) :
    ratCharacter A (root A 1 i ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((k / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 := by
  rw [map_pow, ratCharacter_root, MonoidAlgebra.single_ofAdd_coe_pow, one_pow, mul_one_div]

/-- On the {lean}`i`th finite chart, the character map is the finite character map:
$`F \circ \iota_i = F_{(i + 1)!}`. -/
theorem ratCharacter_comp_of (i : ℕ) :
    (ratCharacter A).comp (of A 1 i) = RootsOfUnityGroup.rootChartRatCharacter A (i + 1)! :=
  AdjoinRoot.algHom_ext <| by simp

/-- On the {lean}`i`th finite chart, the character map is the finite character map, elementwise:
$`F(\iota_i x) = F_{(i + 1)!}(x)`. -/
@[simp]
theorem ratCharacter_of (i : ℕ) (x : rootChart A 1 (i + 1)!) :
    ratCharacter A (of A 1 i x) = RootsOfUnityGroup.rootChartRatCharacter A (i + 1)! x := by
  rw [← AlgHom.comp_apply, ratCharacter_comp_of]

/-- For $`n \ne 0`, the character map restricts along the extension
$`e_n : A[h]/(h^n - 1) \to C_A(1)` to the finite character map: $`F \circ e_n = F_n`. -/
theorem ratCharacter_comp_ofRootChart (n : ℕ) [NeZero n] :
    (ratCharacter A).comp (ofRootChart A 1 n) = RootsOfUnityGroup.rootChartRatCharacter A n := by
  rw [ofRootChart_eq_comp (n - 1) (Nat.dvd_factorial_sub_one_add_one n), ← AlgHom.comp_assoc,
    ratCharacter_comp_of, RootsOfUnityGroup.rootChartRatCharacter_comp_rootChartTransition]

/-- For $`n \ne 0`, the character map restricts along the extension $`e_n` to the finite character
map, elementwise: $`F(e_n x) = F_n(x)`. -/
@[simp]
theorem ratCharacter_ofRootChart (n : ℕ) [NeZero n] (x : rootChart A 1 n) :
    ratCharacter A (ofRootChart A 1 n x) = RootsOfUnityGroup.rootChartRatCharacter A n x := by
  rw [← AlgHom.comp_apply, ratCharacter_comp_ofRootChart]

/-- The character map $`C_A(1) \to A[\mathbb{Q}/\mathbb{Z}]` is injective, for every commutative
ring {lean}`A`: every element comes from a finite chart, on which it is the injective finite
character map. -/
theorem ratCharacter_injective : Function.Injective (ratCharacter A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨i, y, rfl⟩ := exists_of x
  rw [ratCharacter_of] at hx
  rw [RootsOfUnityGroup.rootChartRatCharacter_injective A _ (hx.trans (map_zero _).symm),
    map_zero]

/-- For $`n \ne 0` and $`k \in \mathbb{Z}/n`, the basis element $`a e_{[k/n]}` of
$`A[\mathbb{Q}/\mathbb{Z}]` is the image under the character map of $`e_n(a h^v)`, where
$`v \in [0, n)` represents {lean}`k`. -/
theorem ratCharacter_ofRootChart_smul_root_pow (n : ℕ) [NeZero n] (k : ZMod n) (a : A) :
    ratCharacter A (ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (ZMod.toRatAddCircle n k)) a := by
  rw [ratCharacter_ofRootChart, map_smul, RootsOfUnityGroup.rootChartRatCharacter_root_pow]
  simp [ZMod.toRatAddCircle_apply, MonoidAlgebra.smul_single]

/-- The character map $`C_A(1) \to A[\mathbb{Q}/\mathbb{Z}]` is surjective, for every commutative
ring {lean}`A`: every element of $`\mathbb{Q}/\mathbb{Z}` is $`k/n` for some $`n \ne 0` and
$`k \in \mathbb{Z}/n`, and $`a e_{[k/n]}` is the image of an element of the $`n`th chart. -/
theorem ratCharacter_surjective : Function.Surjective (ratCharacter A) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g a =>
    obtain ⟨n, hn, k, hk⟩ := ZMod.exists_toRatAddCircle_eq g.toAdd
    have : NeZero n := ⟨hn⟩
    refine ⟨ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val), ?_⟩
    rw [ratCharacter_ofRootChart_smul_root_pow, hk, ofAdd_toAdd]

/-- The unity-root colimit $`C_A(1) = \operatorname{colim}_i A[h]/(h^{(i + 1)!} - 1)` is the group
algebra $`A[\mathbb{Q}/\mathbb{Z}]` of the character group of $`\lim \mu_n`, for every commutative
ring {lean}`A`: the {lean}`A`-algebra isomorphism whose underlying map is the character map
{name}`TauCeti.factorialRootChart.ratCharacter`, $`h_i \mapsto e_{[1/(i + 1)!]}`. -/
noncomputable def ratCharacterEquiv :
    factorialRootChart A 1 ≃ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  AlgEquiv.ofBijective (ratCharacter A) ⟨ratCharacter_injective A, ratCharacter_surjective A⟩

/-- The underlying map of {name}`TauCeti.factorialRootChart.ratCharacterEquiv` is the character map.
-/
@[simp]
theorem ratCharacterEquiv_apply (x : factorialRootChart A 1) :
    ratCharacterEquiv A x = ratCharacter A x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The underlying algebra map of {name}`TauCeti.factorialRootChart.ratCharacterEquiv` is the
character map. -/
@[simp]
theorem toAlgHom_ratCharacterEquiv : (ratCharacterEquiv A).toAlgHom = ratCharacter A :=
  AlgHom.ext (ratCharacterEquiv_apply A)

/-- The inverse of {name}`TauCeti.factorialRootChart.ratCharacterEquiv` on basis elements: for
$`n \ne 0` and $`k \in \mathbb{Z}/n`, it sends $`a e_{[k/n]}` to $`e_n(a h^v)`, where
$`e_n : A[h]/(h^n - 1) \to C_A(1)` is the extension of the {lean}`n`th chart and $`v \in [0, n)`
represents {lean}`k`. Every element of $`\mathbb{Q}/\mathbb{Z}` has this form
({name}`ZMod.exists_toRatAddCircle_eq`), for instance a rational $`q` with
$`n = \operatorname{den}(q)` and $`k = \operatorname{num}(q) \bmod \operatorname{den}(q)`. -/
@[simp]
theorem ratCharacterEquiv_symm_single (n : ℕ) [NeZero n] (k : ZMod n) (a : A) :
    (ratCharacterEquiv A).symm
        (MonoidAlgebra.single (Multiplicative.ofAdd (ZMod.toRatAddCircle n k)) a) =
      ofRootChart A 1 n (a • AdjoinRoot.root _ ^ k.val) := by
  rw [AlgEquiv.symm_apply_eq, ratCharacterEquiv_apply, ratCharacter_ofRootChart_smul_root_pow]

/-- The character map intertwines the comultiplication $`\Delta_A = \rho_1` of the unity-root
colimit with the comultiplication of the group algebra:
$`\Delta \circ F = (F \otimes F) \circ \Delta_A`. -/
theorem comulAlgHom_comp_ratCharacter :
    (Bialgebra.comulAlgHom A _).comp (ratCharacter A) =
      (Algebra.TensorProduct.map (ratCharacter A) (ratCharacter A)).comp (coaction A 1) :=
  algHom_ext fun i => by simp

/-- The counit of the group algebra after the character map is the augmentation of the
unity-root colimit: $`\varepsilon \circ F = \varepsilon_A`. -/
theorem counitAlgHom_comp_ratCharacter :
    (Bialgebra.counitAlgHom A _).comp (ratCharacter A) = counit A :=
  algHom_ext fun i => by simp

/-- The character map intertwines the antipode $`S_A` of the unity-root colimit with the antipode
$`e_u \mapsto e_{-u}` of the group algebra: $`S \circ F = F \circ S_A`. -/
theorem antipodeAlgHom_comp_ratCharacter :
    (HopfAlgebra.antipodeAlgHom A _).comp (ratCharacter A) = (ratCharacter A).comp (antipode A) :=
  algHom_ext fun i => by
    -- Both sides are inverse to `F(hᵢ) = e_[1/(i + 1)!]`.
    refine inv_unique (x := ratCharacter A (root A 1 i)) ?_ ?_
    · simp [MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single,
        ← MonoidAlgebra.one_def]
    · rw [AlgHom.comp_apply, ← map_mul, root_mul_antipode_root, map_one]

/-- The character map intertwines the antipodes, elementwise: $`S(F x) = F(S_A x)`. -/
theorem antipode_ratCharacter (x : factorialRootChart A 1) :
    HopfAlgebra.antipode A (ratCharacter A x) = ratCharacter A (antipode A x) := by
  rw [← HopfAlgebra.antipodeAlgHom_apply, ← AlgHom.comp_apply, antipodeAlgHom_comp_ratCharacter,
    AlgHom.comp_apply]

/-- The character isomorphism {name}`TauCeti.factorialRootChart.ratCharacterEquiv` is an isomorphism
of bialgebras $`C_A(1) \simeq A[\mathbb{Q}/\mathbb{Z}]`, for the bialgebra structure
{name}`TauCeti.factorialRootChart.bialgebra` (comultiplication $`\Delta_A = \rho_1`, counit
$`\varepsilon_A`) of the unity-root colimit and the group-algebra bialgebra of
$`A[\mathbb{Q}/\mathbb{Z}]`. It also intertwines the antipodes
({name}`TauCeti.factorialRootChart.antipode_ratCharacter`), so it identifies the Hopf algebra
{name}`TauCeti.factorialRootChart.hopfAlgebra` with the group algebra $`A[\mathbb{Q}/\mathbb{Z}]`.
-/
noncomputable def ratCharacterBialgEquiv :
    letI := bialgebra A
    factorialRootChart A 1 ≃ₐc[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  letI := bialgebra A
  BialgEquiv.ofAlgEquiv (ratCharacterEquiv A)
    (by rw [toAlgHom_ratCharacterEquiv, counitAlgHom_comp_ratCharacter,
      bialgebra_counitAlgHom])
    (by rw [toAlgHom_ratCharacterEquiv, comulAlgHom_comp_ratCharacter,
      bialgebra_comulAlgHom])

/-- The underlying map of {name}`TauCeti.factorialRootChart.ratCharacterBialgEquiv` is the character
map. -/
@[simp]
theorem ratCharacterBialgEquiv_apply (x : factorialRootChart A 1) :
    letI := bialgebra A
    ratCharacterBialgEquiv A x = ratCharacter A x := by
  simp [ratCharacterBialgEquiv]

/-- The underlying algebra isomorphism of {name}`TauCeti.factorialRootChart.ratCharacterBialgEquiv`
is {name}`TauCeti.factorialRootChart.ratCharacterEquiv`. -/
@[simp]
theorem toAlgEquiv_ratCharacterBialgEquiv :
    letI := bialgebra A
    (ratCharacterBialgEquiv A : factorialRootChart A 1 ≃ₐ[A] _) = ratCharacterEquiv A :=
  AlgEquiv.ext fun x => by simp

/-- The unity-root colimit $`C_A(1)` is a free {lean}`A`-module, for every commutative ring
{lean}`A`: it is isomorphic to the group algebra $`A[\mathbb{Q}/\mathbb{Z}]`
({name}`TauCeti.factorialRootChart.ratCharacterEquiv`). -/
instance instModuleFree : Module.Free A (factorialRootChart A 1) :=
  Module.Free.of_equiv (ratCharacterEquiv A).symm.toLinearEquiv

section Coinvariants

/-! ### Coinvariants of the universal coaction -/

variable {A} {f : A}

/-- The tensor product $`\iota_i \otimes \iota_i` of the insertions of the {lean}`i`th unity-root
chart and the {lean}`i`th root chart is injective: $`C_A(1)` and $`A[t]/(t^{(i + 1)!} - f)` are
free, hence flat. -/
private theorem map_of_of_injective (i : ℕ) :
    Function.Injective (Algebra.TensorProduct.map (of A 1 i) (of A f i)) := by
  have : Module.Free A (rootChart A f (i + 1)!) :=
    (Polynomial.monic_X_pow_sub_C f (Nat.factorial_ne_zero _)).free_adjoinRoot
  exact TensorProduct.map_injective_of_flat_flat (of A 1 i).toLinearMap (of A f i).toLinearMap
    (of_injective i) (of_injective i)

/-- *Coinvariants in unity-root coordinates.* An element {lean}`x` of the factorial root chart
$`C_A(f)` is coinvariant for the universal coaction, $`\rho_f(x) = 1 \otimes x` in
$`C_A(1) \otimes_{A} C_A(f)`, if and only if it is a constant from {lean}`A`. This holds for every
commutative ring {lean}`A` and every $`f \in A`: the zero ring, nilpotent and nonunit {lean}`f`, and
positive residue characteristics are all allowed. It is an equality of universal coactions, not
invariance under points of $`\lim \mu_n`. -/
theorem coaction_eq_includeRight_iff (x : factorialRootChart A f) :
    coaction A f x = Algebra.TensorProduct.includeRight x ↔
      x ∈ (algebraMap A (factorialRootChart A f)).range := by
  -- Reduce to a finite chart, where the invariants are the constants.
  obtain ⟨i, y, rfl⟩ := exists_of x
  have h : Algebra.TensorProduct.includeRight (of A f i y) =
      Algebra.TensorProduct.map (of A 1 i) (of A f i) (Algebra.TensorProduct.includeRight y) := by
    simp
  rw [coaction_of, h, (map_of_of_injective i).eq_iff, rootChartCoaction_eq_includeRight_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, ((of A f i).commutes a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, of_injective i (by rw [AlgHom.commutes]; exact ha)⟩

end Coinvariants

section RatCharacterCoaction

/-! ### The rational-character coaction -/

variable {A} {f : A}

variable (A f) in
/-- The rational-character coaction
$`\eta_f : C_A(f) \to A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f)` on the factorial root chart: the
universal coaction $`\rho_f` ({name}`TauCeti.factorialRootChart.coaction`) followed by the character
map $`C_A(1) \to A[\mathbb{Q}/\mathbb{Z}]` on the first factor. It sends the root $`u_i` to
$`e_{[1/(i + 1)!]} \otimes u_i`, so it records the $`\mathbb{Q}/\mathbb{Z}`-grading of the infinite
root chart: it is the coordinate ring map of the action of $`D(\mathbb{Q}/\mathbb{Z}) = \lim \mu_n`,
written in the characters of $`\lim \mu_n`. -/
noncomputable def ratCharacterCoaction :
    factorialRootChart A f →ₐ[A]
      MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) ⊗[A] factorialRootChart A f :=
  (Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _)).comp (coaction A f)

/-- The rational-character coaction is the universal coaction followed by the character map on
the first factor: $`\eta_f = (F \otimes id) \circ \rho_f`. -/
theorem ratCharacterCoaction_def :
    ratCharacterCoaction A f =
      (Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _)).comp (coaction A f) :=
  (rfl)

/-- The rational-character coaction is the universal coaction followed by the character map on
the first factor, elementwise: $`\eta_f(x) = (F \otimes id)(\rho_f(x))`. -/
theorem ratCharacterCoaction_apply (x : factorialRootChart A f) :
    ratCharacterCoaction A f x =
      Algebra.TensorProduct.map (ratCharacter A) (AlgHom.id A _) (coaction A f x) :=
  (rfl)

/-- The rational-character coaction sends the root $`u_i` to $`e_{[1/(i + 1)!]} \otimes u_i`. -/
@[simp]
theorem ratCharacterCoaction_root (i : ℕ) :
    ratCharacterCoaction A f (root A f i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((1 / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 ⊗ₜ
        root A f i := by
  simp [ratCharacterCoaction_apply]

/-- The rational-character coaction sends $`u_i^k` to $`e_{[k/(i + 1)!]} \otimes u_i^k`. -/
theorem ratCharacterCoaction_root_pow (i k : ℕ) :
    ratCharacterCoaction A f (root A f i ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (((k / (i + 1)! : ℚ)) : AddCircle (1 : ℚ))) 1 ⊗ₜ
        (root A f i ^ k) := by
  rw [ratCharacterCoaction_apply, map_pow, coaction_root, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.map_tmul, ratCharacter_root_pow, AlgHom.id_apply]

/-- The rational-character coaction fixes constants: $`\eta_f(a) = 1 \otimes a`. -/
theorem ratCharacterCoaction_algebraMap (a : A) :
    ratCharacterCoaction A f (algebraMap A _ a) = 1 ⊗ₜ algebraMap A _ a := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- On the {lean}`i`th finite chart, the rational-character coaction is the root-chart coaction
followed by the finite character map and the insertion:
$`\eta_f \circ \iota_i = (F_{(i + 1)!} \otimes \iota_i) \circ \delta`. -/
theorem ratCharacterCoaction_comp_of (i : ℕ) :
    (ratCharacterCoaction A f).comp (of A f i) =
      (Algebra.TensorProduct.map (RootsOfUnityGroup.rootChartRatCharacter A (i + 1)!)
        (of A f i)).comp (rootChartCoaction A f (i + 1)!) :=
  AdjoinRoot.algHom_ext <| by simp

/-- On the {lean}`i`th finite chart, the rational-character coaction is the root-chart coaction
followed by the finite character map and the insertion, elementwise:
$`\eta_f(\iota_i y) = (F_{(i + 1)!} \otimes \iota_i)(\delta y)`. -/
@[simp]
theorem ratCharacterCoaction_of (i : ℕ) (y : rootChart A f (i + 1)!) :
    ratCharacterCoaction A f (of A f i y) =
      Algebra.TensorProduct.map (RootsOfUnityGroup.rootChartRatCharacter A (i + 1)!) (of A f i)
        (rootChartCoaction A f (i + 1)! y) := by
  rw [← AlgHom.comp_apply, ratCharacterCoaction_comp_of, AlgHom.comp_apply]

/-- *Counitality.* The counit of the group algebra $`A[\mathbb{Q}/\mathbb{Z}]` is a counit for the
rational-character coaction: the composite
$`C_A(f) \to A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f) \to A \otimes_{A} C_A(f) \simeq C_A(f)` of
$`\eta_f`, $`\varepsilon \otimes id` and the left unitor is the identity. -/
theorem lid_comp_map_counitAlgHom_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.lid A (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom A _) (AlgHom.id A _)).comp
          (ratCharacterCoaction A f)) =
      AlgHom.id A _ :=
  algHom_ext fun i => by simp

/-- *Coassociativity.* The rational-character coaction is coassociative for the comultiplication
$`\Delta` of the group algebra $`A[\mathbb{Q}/\mathbb{Z}]`: the two maps
$`C_A(f) \to A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} (A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f))`
given by $`(\Delta \otimes id) \circ \eta_f` followed by the associator, and by
$`(id \otimes \eta_f) \circ \eta_f`, agree. -/
theorem assoc_comp_map_comulAlgHom_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.assoc A A A _ _ (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom A _) (AlgHom.id A _)).comp
          (ratCharacterCoaction A f)) =
      (Algebra.TensorProduct.map (AlgHom.id A _) (ratCharacterCoaction A f)).comp
        (ratCharacterCoaction A f) :=
  algHom_ext fun i => by simp

/-- The rational-character coaction is injective, for every commutative ring {lean}`A` and every
{lean}`f`: the counit gives it a left inverse. -/
theorem ratCharacterCoaction_injective : Function.Injective (ratCharacterCoaction A f) :=
  Function.LeftInverse.injective (g := (Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom A _) (AlgHom.id A _))) fun x => by
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc,
      lid_comp_map_counitAlgHom_comp_ratCharacterCoaction, AlgHom.id_apply]

variable (A) in
/-- At $`f = 1`, transporting the second factor of $`\eta_1` along the character map gives the
comultiplication of the group algebra: $`(id \otimes F) \circ \eta_1 = \Delta \circ F`. -/
theorem map_id_ratCharacter_comp_ratCharacterCoaction :
    (Algebra.TensorProduct.map (AlgHom.id A _) (ratCharacter A)).comp
        (ratCharacterCoaction A 1) =
      (Bialgebra.comulAlgHom A _).comp (ratCharacter A) := by
  rw [comulAlgHom_comp_ratCharacter, ratCharacterCoaction_def, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]

/-- An element {lean}`x` of $`C_A(f)` is coinvariant for the rational-character coaction,
$`\eta_f(x) = 1 \otimes x`, if and only if it is coinvariant for the universal coaction,
$`\rho_f(x) = 1 \otimes x`: the character map is an isomorphism. -/
theorem ratCharacterCoaction_eq_includeRight_iff_coaction (x : factorialRootChart A f) :
    ratCharacterCoaction A f x = Algebra.TensorProduct.includeRight x ↔
      coaction A f x = Algebra.TensorProduct.includeRight x := by
  rw [ratCharacterCoaction_apply, ← (Algebra.TensorProduct.map_bijective
    (g := AlgHom.id A (factorialRootChart A f)) ⟨ratCharacter_injective A,
      ratCharacter_surjective A⟩ Function.bijective_id).injective.eq_iff]
  simp

/-- *Infinite affine coinvariants.* An element {lean}`x` of the factorial root chart $`C_A(f)` is
coinvariant for the rational-character coaction, $`\eta_f(x) = 1 \otimes x` in
$`A[\mathbb{Q}/\mathbb{Z}] \otimes_{A} C_A(f)`, if and only if it is a constant from {lean}`A`. This
holds for every commutative ring {lean}`A` and every $`f \in A`: the zero ring, nilpotent and
nonunit {lean}`f`, and positive residue characteristics are all allowed. It is an equality of
universal coactions, not invariance under points of $`\lim \mu_n`. -/
theorem ratCharacterCoaction_eq_includeRight_iff (x : factorialRootChart A f) :
    ratCharacterCoaction A f x = Algebra.TensorProduct.includeRight x ↔
      x ∈ (algebraMap A (factorialRootChart A f)).range := by
  rw [ratCharacterCoaction_eq_includeRight_iff_coaction, coaction_eq_includeRight_iff]

variable (A f) in
/-- The invariant subalgebra of the factorial root chart, the equalizer of the rational-character
coaction $`\eta_f` and $`x \mapsto 1 \otimes x`, is the subalgebra
{lean}`(⊥ : Subalgebra A (factorialRootChart A f))` of constants. -/
theorem equalizer_ratCharacterCoaction_includeRight :
    AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight = ⊥ := by
  ext x
  rw [AlgHom.mem_equalizer, ratCharacterCoaction_eq_includeRight_iff, Algebra.mem_bot,
    RingHom.mem_range, Set.mem_range]

variable (A f) in
/-- The coefficient ring {lean}`A` is isomorphic, by the structure map, to the invariant subalgebra
of the factorial root chart, the equalizer of the rational-character coaction $`\eta_f` and
$`x \mapsto 1 \otimes x`: the ring of invariants of the infinite root chart is {lean}`A`. -/
noncomputable def invariantEquiv :
    A ≃ₐ[A] AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight :=
  ((Subalgebra.equivOfEq _ _ (equalizer_ratCharacterCoaction_includeRight A f)).trans
    (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective A _))).symm

/-- The invariant attached to $`a \in A` by {name}`TauCeti.factorialRootChart.invariantEquiv` is the
constant {lean}`a`. -/
@[simp]
theorem coe_invariantEquiv_apply (a : A) :
    (invariantEquiv A f a : factorialRootChart A f) = algebraMap A _ a :=
  -- An `A`-algebra equivalence commutes with the structure maps, and `algebraMap A A a` is `a`.
  congrArg Subtype.val ((invariantEquiv A f).commutes a)

/-- An invariant element of the factorial root chart is the constant given by its coefficient
under {name}`TauCeti.factorialRootChart.invariantEquiv`. -/
@[simp]
theorem algebraMap_invariantEquiv_symm
    (x : AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight) :
    algebraMap A (factorialRootChart A f) ((invariantEquiv A f).symm x) = x := by
  rw [← coe_invariantEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The coefficient of an invariant element {lean}`x` under
{name}`TauCeti.factorialRootChart.invariantEquiv` is {lean}`a` exactly when {lean}`x` is the
constant {lean}`a`. -/
theorem invariantEquiv_symm_eq_iff
    (x : AlgHom.equalizer (ratCharacterCoaction A f) Algebra.TensorProduct.includeRight) (a : A) :
    (invariantEquiv A f).symm x = a ↔ (x : factorialRootChart A f) = algebraMap A _ a := by
  rw [AlgEquiv.symm_apply_eq, ← coe_invariantEquiv_apply, Subtype.ext_iff, eq_comm]

end RatCharacterCoaction

end TauCeti.factorialRootChart
