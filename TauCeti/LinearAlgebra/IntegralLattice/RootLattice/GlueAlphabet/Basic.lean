/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin

import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The glue alphabet of a simply-laced Dynkin type

Gluing root lattices into overlattices (Conway--Sloane, Chapter 4 §3 and Chapter 16 §1) records a
glue vector by one label per component: the label of its class in the discriminant group
$`A_Q = Q^\vee / Q` of that component's root lattice $`Q`. This file fixes, uniformly in the
simply-laced Dynkin type $`t`, the finite quadratic module $`\operatorname{glueAlphabet}(t, ht)` in
which these labels live, and identifies it with the discriminant quadratic module of the root
lattice {name}`TauCeti.DynkinType.rootLattice` of $`t` and $`ht`:

```table
| type | alphabet | generator values |
| --- | --- | --- |
| $`A_n` | $`\mathbb{Z}/(n+1)` | $`q(1) = n / (2(n+1))` |
| $`D_n`, $`n` even | $`\mathbb{Z}/2 \times \mathbb{Z}/2` | $`q(1,0) = 1/2`, $`q(0,1) = n/8`, $`q(1,1) = n/8` |
| $`D_n`, $`n` odd | $`\mathbb{Z}/4` | $`q(1) = n/8` |
| $`E_6` | $`\mathbb{Z}/3` | $`q(1) = 2/3` |
| $`E_7` | $`\mathbb{Z}/2` | $`q(1) = 3/4` |
| $`E_8` | $`\mathbb{Z}/1` | none |
```

The values are half-norms $`q(x + Q) = \langle x, x \rangle / 2 \bmod \mathbb{Z}`. The alphabets are
the presented models already identified with the discriminant forms of the family-specific lattices:
{name (full := TauCeti.IntegralLattice.typeAStandardQuadraticModule)}`typeAStandardQuadraticModule`,
{name (full := TauCeti.IntegralLattice.checkerboardStandardQuadraticModule)}`checkerboardStandardQuadraticModule`,
{name (full := TauCeti.IntegralLattice.checkerboardCyclicQuadraticModule)}`checkerboardCyclicQuadraticModule`,
{name (full := TauCeti.IntegralLattice.typeE₆StandardQuadraticModule)}`typeE₆StandardQuadraticModule`
and
{name (full := TauCeti.IntegralLattice.typeE₇StandardQuadraticModule)}`typeE₇StandardQuadraticModule`.
The point of this file is the case split _once_: an ordered list of ADE components is a list of
Dynkin types, and products of alphabets, glue words and their transport into the discriminant group
of an orthogonal sum of root lattices are formed without a further case split on each component.

The two parities of $`D_n` give non-isomorphic groups, so the type-$`D` alphabet is a dependent
{tactic}`if` on $`n` even;
{forward (full := TauCeti.DynkinType.glueAlphabet_D_of_even)}`glueAlphabet_D_of_even` and
{forward (full := TauCeti.DynkinType.glueAlphabet_D_of_odd)}`glueAlphabet_D_of_odd` identify it with
the corresponding model for a given parity. Treating both as one cyclic $`\mathbb{Z}/4` would give
the wrong group for even $`n`.

## Main declarations

* {forward}`TauCeti.DynkinType.glueAlphabet`: the glue alphabet of a simply-laced Dynkin type.
* {forward}`TauCeti.DynkinType.glueAlphabetIsometry`: for a valid simply-laced type, its isometry
  with the discriminant quadratic module of the root lattice.
* {forward}`TauCeti.DynkinType.glueAlphabetIsometry_A_apply`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry_D_apply_of_even)}`glueAlphabetIsometry_D_apply_of_even`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry_D_apply_of_odd)}`glueAlphabetIsometry_D_apply_of_odd`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry_E6_apply)}`glueAlphabetIsometry_E6_apply`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry_E7_apply)}`glueAlphabetIsometry_E7_apply`:
  the isometry agrees with the family-specific identifications.
* {forward}`TauCeti.DynkinType.typeA1GlueAlphabetZModStandardIsometry`: the $`A_1` glue alphabet is
  the binary coordinate alphabet $`\mathbb{Z}/2` with quadratic map $`x \mapsto x^2 / 4`.
* {forward}`TauCeti.DynkinType.glueAlphabet_congr`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry_ofEq)}`glueAlphabetIsometry_ofEq`: equal
  types have equal alphabets, compatibly with the glue isometries and
  {forward_lean (ns := TauCeti.DynkinType)}`rootLatticeIsometryOfEq`.
* {forward}`TauCeti.DynkinType.glueAlphabetIsometryOfIsometry`,
  {forward}`TauCeti.DynkinType.glueAlphabetIsometry_glueAlphabetIsometryOfIsometry`: a root-lattice
  isometry between valid simply-laced types functorially induces an isometry of their glue
  alphabets, compatibly with
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometry)}`glueAlphabetIsometry` and with
  self-isometry group operations.
* {forward}`TauCeti.DynkinType.glueAlphabetIsometry_unitsSMul`: unit scalar multiplication on a root
  lattice acts compatibly on the glue alphabet.
* {forward}`TauCeti.DynkinType.isNondegenerate_glueAlphabet`,
  {forward (full := TauCeti.DynkinType.natCard_glueAlphabet)}`natCard_glueAlphabet`: the alphabet is
  nondegenerate, of order $`|\det(\operatorname{cartanMatrix}(t))|`.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §§6--8,
  and Chapter 16, §1.
* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_, §1.
-/

public section

namespace TauCeti.DynkinType

open IntegralLattice

/-- *The glue alphabet of a simply-laced Dynkin type*: the finite quadratic module of glue labels
for one component, namely $`\mathbb{Z}/(n+1)` for $`A_n`, $`\mathbb{Z}/2 \times \mathbb{Z}/2` for
$`D_n` with $`n` even, $`\mathbb{Z}/4` for $`D_n` with $`n` odd, $`\mathbb{Z}/3` for $`E_6`,
$`\mathbb{Z}/2` for $`E_7` and the trivial group for $`E_8`, each with the half-norm form of the
discriminant of the root lattice ({forward}`TauCeti.DynkinType.glueAlphabetIsometry`). -/
-- Exposing the body makes the carrier of `(A n).glueAlphabet ht` definitionally `ZMod (n + 1)`
-- (and similarly for the other types and for a concrete rank of `Dₙ`), as required to write and
-- evaluate glue labels as elements of these groups.
@[expose] noncomputable def glueAlphabet :
    (t : DynkinType) → t.IsSimplyLaced → FiniteQuadraticModule
  | A n, _ => typeAStandardQuadraticModule n
  | D n, _ =>
    if hn : Even n then checkerboardStandardQuadraticModule n hn
    else checkerboardCyclicQuadraticModule n
  | E6, _ => typeE₆StandardQuadraticModule
  | E7, _ => typeE₇StandardQuadraticModule
  | E8, _ => FiniteQuadraticModule.cyclic 1 0 (smul_zero _) (smul_zero _)
  | B n, h => absurd h (not_isSimplyLaced_B n)
  | C n, h => absurd h (not_isSimplyLaced_C n)
  | F4, h => absurd h not_isSimplyLaced_F4
  | G2, h => absurd h not_isSimplyLaced_G2

/-- The glue alphabet of $`A_n` is the cyclic model $`\mathbb{Z}/(n+1)`. -/
@[simp]
theorem glueAlphabet_A (n : ℕ) (ht : (A n).IsSimplyLaced) :
    (A n).glueAlphabet ht = typeAStandardQuadraticModule n :=
  (rfl)

/-- For even {lean}`n`, the glue alphabet of $`D_n` is the Klein four model
$`\mathbb{Z}/2 \times \mathbb{Z}/2`. -/
@[simp]
theorem glueAlphabet_D_of_even (n : ℕ) (ht : (D n).IsSimplyLaced) (hn : Even n) :
    (D n).glueAlphabet ht = checkerboardStandardQuadraticModule n hn :=
  dite_eq_left hn

/-- For odd {lean}`n`, the glue alphabet of $`D_n` is the cyclic model $`\mathbb{Z}/4`. -/
@[simp]
theorem glueAlphabet_D_of_odd (n : ℕ) (ht : (D n).IsSimplyLaced) (hn : Odd n) :
    (D n).glueAlphabet ht = checkerboardCyclicQuadraticModule n :=
  dite_eq_right (Nat.not_even_iff_odd.mpr hn)

/-- The glue alphabet of $`E_6` is the cyclic model $`\mathbb{Z}/3`. -/
@[simp]
theorem glueAlphabet_E6 (ht : E6.IsSimplyLaced) :
    E6.glueAlphabet ht = typeE₆StandardQuadraticModule :=
  (rfl)

/-- The glue alphabet of $`E_7` is the cyclic model $`\mathbb{Z}/2`. -/
@[simp]
theorem glueAlphabet_E7 (ht : E7.IsSimplyLaced) :
    E7.glueAlphabet ht = typeE₇StandardQuadraticModule :=
  (rfl)

/-- The glue alphabet of $`E_8` has a single element. -/
instance (ht : E8.IsSimplyLaced) : Subsingleton (E8.glueAlphabet ht) :=
  inferInstanceAs (Subsingleton (ZMod 1))

/-- *The $`A_1` glue alphabet is the binary coordinate alphabet $`\mathbb{Z}/2`* with quadratic map
$`x \mapsto x^2 / 4`: both send the nonzero label to $`1/4`. The underlying map is the identity of
$`\mathbb{Z}/2`. -/
noncomputable def typeA1GlueAlphabetZModStandardIsometry :
    FiniteQuadraticModule.Isometry ((A 1).glueAlphabet (isSimplyLaced_A 1))
      (FiniteQuadraticModule.zmodStandard 2 even_two) :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator 2
    ((A 1).glueAlphabet (isSimplyLaced_A 1)).quadratic
    (FiniteQuadraticModule.zmodStandard 2 even_two).quadratic (AddEquiv.refl (ZMod 2)) (by
      have h := typeAStandardQuadraticModule_quadratic_intCast 1 1
      have h' := FiniteQuadraticModule.zmodStandardMap_intCast 2 even_two 1
      push_cast at h h'
      rw [AddEquiv.refl_apply, FiniteQuadraticModule.zmodStandard_quadratic, h']
      -- The glue alphabet of `A₁` is the cyclic model `typeAStandardQuadraticModule 1` on `ℤ/2`.
      refine Eq.trans ?_ h.symm
      norm_num)

/-- The identification of the $`A_1` glue alphabet with $`\mathbb{Z}/2` is the identity. -/
@[simp]
theorem typeA1GlueAlphabetZModStandardIsometry_apply
    (x : (A 1).glueAlphabet (isSimplyLaced_A 1)) :
    typeA1GlueAlphabetZModStandardIsometry x = (x : ZMod 2) :=
  FiniteQuadraticModule.cyclicIsometryOfGenerator_apply 2 _ _ _ _ x

/-! The root lattices of $`A_n`, $`E_6`, $`E_7` and $`E_8` are equal to the family-specific
simple-root lattices on {forward_lean}`Fin n → ℚ`, {lean}`Fin 6 → ℚ`, {lean}`Fin 7 → ℚ` and
{lean}`Fin 8 → ℚ` ({name}`rootLattice_A` and its analogues), whereas
{name}`TauCeti.DynkinType.rootLattice` of $`t` and $`ht` lives on
$`\operatorname{Fin}(\operatorname{rank}(t)) \to \mathbb{Q}`. Instance search does not unfold
{name}`TauCeti.DynkinType.rank` of $`t`, so the nondegeneracy instance is restated on the
family-specific ambient spaces, for use with {name}`IntegralLattice.Isometry.ofEq` in this file. -/

private theorem isNondegenerate_rootLattice_A (n : ℕ) (ht : (A n).IsSimplyLaced) :
    @IsNondegenerate (Fin n → ℚ) _ (Pi.Function.module _ _ _) ((A n).rootLattice ht) :=
  inferInstanceAs ((A n).rootLattice ht).IsNondegenerate

private theorem isNondegenerate_rootLattice_E6 (ht : E6.IsSimplyLaced) :
    @IsNondegenerate (Fin 6 → ℚ) _ (Pi.Function.module _ _ _) (E6.rootLattice ht) :=
  inferInstanceAs (E6.rootLattice ht).IsNondegenerate

private theorem isNondegenerate_rootLattice_E7 (ht : E7.IsSimplyLaced) :
    @IsNondegenerate (Fin 7 → ℚ) _ (Pi.Function.module _ _ _) (E7.rootLattice ht) :=
  inferInstanceAs (E7.rootLattice ht).IsNondegenerate

private theorem isNondegenerate_rootLattice_E8 (ht : E8.IsSimplyLaced) :
    @IsNondegenerate (Fin 8 → ℚ) _ (Pi.Function.module _ _ _) (E8.rootLattice ht) :=
  inferInstanceAs (E8.rootLattice ht).IsNondegenerate

attribute [local instance] isNondegenerate_rootLattice_A isNondegenerate_rootLattice_E6
  isNondegenerate_rootLattice_E7 isNondegenerate_rootLattice_E8

/-- *The glue alphabet is the discriminant quadratic module of the root lattice.* For a valid
simply-laced Dynkin type {lean}`t`, this is the isometry from {lean}`t.glueAlphabet ht` to the
discriminant form of {lean}`t.rootLattice ht` that carries the generator of $`\mathbb{Z}/(n+1)` for
$`A_n` to the class of the first fundamental weight, the generators of
$`\mathbb{Z}/2 \times \mathbb{Z}/2` (even $`n`) or $`\mathbb{Z}/4` (odd $`n`) for $`D_n` to the
vector and spinor classes, respectively to the spinor class, and the generators for $`E_6` and
$`E_7` to the classes of the minuscule weights $`\varpi_1` and $`\varpi_7`. -/
noncomputable def glueAlphabetIsometry :
    (t : DynkinType) → t.Valid → (ht : t.IsSimplyLaced) →
      FiniteQuadraticModule.Isometry (t.glueAlphabet ht)
        ((t.rootLattice ht).discriminantQuadraticModule (t.isEven_rootLattice ht))
  | A n, _, ht => (typeADiscriminantQuadraticIsometry n).trans
      ((Isometry.ofEq (rootLattice_A n ht).symm).discriminantQuadraticIsometry
        (isEven_typeARootLattice n))
  | D n, hv, ht =>
    haveI : NeZero n := ⟨by have := valid_D.mp hv; omega⟩
    if hn : Even n then
      (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn)).trans <|
        (checkerboardDiscriminantQuadraticIsometry n hn).trans
          ((rootLatticeIsometryCheckerboard n (valid_D.mp hv) ht).symm.discriminantQuadraticIsometry
            (isEven_checkerboardLattice n))
    else
      (FiniteQuadraticModule.Isometry.ofEq
        (glueAlphabet_D_of_odd n ht (Nat.not_even_iff_odd.mp hn))).trans <|
        (checkerboardCyclicQuadraticIsometry n (Nat.not_even_iff_odd.mp hn)).trans
          ((rootLatticeIsometryCheckerboard n (valid_D.mp hv) ht).symm.discriminantQuadraticIsometry
            (isEven_checkerboardLattice n))
  | E6, _, ht => typeE₆DiscriminantQuadraticIsometry.trans
      ((Isometry.ofEq (rootLattice_E6 ht).symm).discriminantQuadraticIsometry
        isEven_typeE₆RootLattice)
  | E7, _, ht => typeE₇DiscriminantQuadraticIsometry.trans
      ((Isometry.ofEq (rootLattice_E7 ht).symm).discriminantQuadraticIsometry
        isEven_typeE₇RootLattice)
  | E8, _, ht =>
    haveI : Subsingleton
        (typeE₈RootLattice.discriminantQuadraticModule isEven_typeE₈RootLattice) :=
      inferInstanceAs (Subsingleton typeE₈RootLattice.DiscriminantGroup)
    FiniteQuadraticModule.Isometry.ofSubsingleton.trans
      ((Isometry.ofEq (rootLattice_E8 ht).symm).discriminantQuadraticIsometry
        isEven_typeE₈RootLattice)
  | B n, _, h => absurd h (not_isSimplyLaced_B n)
  | C n, _, h => absurd h (not_isSimplyLaced_C n)
  | F4, _, h => absurd h not_isSimplyLaced_F4
  | G2, _, h => absurd h not_isSimplyLaced_G2

/-- On $`A_n`, the glue isometry is the cyclic identification {name}`typeADiscriminantGroupEquiv`,
transported along {name}`rootLattice_A`. -/
@[simp]
theorem glueAlphabetIsometry_A_apply (n : ℕ) (hv : (A n).Valid) (ht : (A n).IsSimplyLaced)
    (x : ZMod (n + 1)) :
    (A n).glueAlphabetIsometry hv ht x =
      (Isometry.ofEq (rootLattice_A n ht).symm).discriminantGroupEquiv
        (typeADiscriminantGroupEquiv n x) :=
  (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg _ (typeADiscriminantQuadraticIsometry_apply n x))

/-- On $`D_n` with {lean}`n` even, the glue isometry is the Klein four identification
{name}`zmodTwoProdAddEquivCheckerboardDiscriminantGroup`, transported along
{name}`rootLatticeIsometryCheckerboard`. -/
@[simp]
theorem glueAlphabetIsometry_D_apply_of_even (n : ℕ) (hv : (D n).Valid)
    (ht : (D n).IsSimplyLaced) (hn : Even n) (x : (D n).glueAlphabet ht) :
    haveI : NeZero n := ⟨by have := valid_D.mp hv; omega⟩
    (D n).glueAlphabetIsometry hv ht x =
      (rootLatticeIsometryCheckerboard n (valid_D.mp hv) ht).symm.discriminantGroupEquiv
        (zmodTwoProdAddEquivCheckerboardDiscriminantGroup n hn
          (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_even n ht hn) x)) := by
  have : NeZero n := ⟨by have := valid_D.mp hv; omega⟩
  simp only [glueAlphabetIsometry, dite_eq_left hn, FiniteQuadraticModule.Isometry.trans_apply]
  exact (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg _ (checkerboardDiscriminantQuadraticIsometry_apply n hn _))

/-- On $`D_n` with {lean}`n` odd, the glue isometry is the cyclic identification
{name}`zmodFourAddEquivCheckerboardDiscriminantGroup`, transported along
{name}`rootLatticeIsometryCheckerboard`. -/
@[simp]
theorem glueAlphabetIsometry_D_apply_of_odd (n : ℕ) (hv : (D n).Valid)
    (ht : (D n).IsSimplyLaced) (hn : Odd n) (x : (D n).glueAlphabet ht) :
    (D n).glueAlphabetIsometry hv ht x =
      (rootLatticeIsometryCheckerboard n (valid_D.mp hv) ht).symm.discriminantGroupEquiv
        (zmodFourAddEquivCheckerboardDiscriminantGroup n hn
          (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_D_of_odd n ht hn) x)) := by
  have : NeZero n := ⟨by have := valid_D.mp hv; omega⟩
  simp only [glueAlphabetIsometry, dite_eq_right (Nat.not_even_iff_odd.mpr hn),
    FiniteQuadraticModule.Isometry.trans_apply]
  exact (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg _ (checkerboardCyclicQuadraticIsometry_apply n hn _))

/-- On $`E_6`, the glue isometry is the cyclic identification {name}`typeE₆DiscriminantGroupEquiv`,
transported along {name}`rootLattice_E6`. -/
@[simp]
theorem glueAlphabetIsometry_E6_apply (hv : E6.Valid) (ht : E6.IsSimplyLaced) (x : ZMod 3) :
    E6.glueAlphabetIsometry hv ht x =
      (Isometry.ofEq (rootLattice_E6 ht).symm).discriminantGroupEquiv
        (typeE₆DiscriminantGroupEquiv x) :=
  (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg _ (typeE₆DiscriminantQuadraticIsometry_apply x))

/-- On $`E_7`, the glue isometry is the cyclic identification {name}`typeE₇DiscriminantGroupEquiv`,
transported along {name}`rootLattice_E7`. -/
@[simp]
theorem glueAlphabetIsometry_E7_apply (hv : E7.Valid) (ht : E7.IsSimplyLaced) (x : ZMod 2) :
    E7.glueAlphabetIsometry hv ht x =
      (Isometry.ofEq (rootLattice_E7 ht).symm).discriminantGroupEquiv
        (typeE₇DiscriminantGroupEquiv x) :=
  (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg _ (typeE₇DiscriminantQuadraticIsometry_apply x))

/-- Equal Dynkin types have equal glue alphabets. -/
theorem glueAlphabet_congr {t s : DynkinType} (h : t = s) (ht : t.IsSimplyLaced)
    (hs : s.IsSimplyLaced) : t.glueAlphabet ht = s.glueAlphabet hs := by
  subst h
  rfl

/-- *The glue isometry is natural along equal types*: identifying the glue alphabets of equal
types $`t = s` corresponds, through the glue isometries, to the discriminant isometry of
{name}`TauCeti.DynkinType.rootLatticeIsometryOfEq`. -/
theorem glueAlphabetIsometry_ofEq {t s : DynkinType} (h : t = s) (hv : t.Valid) (hvs : s.Valid)
    (ht : t.IsSimplyLaced) (hs : s.IsSimplyLaced) (x : t.glueAlphabet ht) :
    s.glueAlphabetIsometry hvs hs
        (FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_congr h ht hs) x) =
      (t.rootLatticeIsometryOfEq ht h hs).discriminantQuadraticIsometry (t.isEven_rootLattice ht)
        (t.glueAlphabetIsometry hv ht x) := by
  subst h
  rw [FiniteQuadraticModule.Isometry.ofEq_rfl, rootLatticeIsometryOfEq_rfl]
  refine Eq.trans ?_ (Isometry.discriminantQuadraticIsometry_apply _ _ _).symm
  rw [Isometry.discriminantGroupEquiv_refl]
  -- Both sides are `t.glueAlphabetIsometry hv ht x`, the validity proofs being equal.
  rfl

/-- *An isometry of root lattices induces an isometry of glue alphabets*, transporting its
discriminant quadratic isometry along {name}`TauCeti.DynkinType.glueAlphabetIsometry`. -/
noncomputable def glueAlphabetIsometryOfIsometry {t s : DynkinType} (hv : t.Valid) (hvs : s.Valid)
    {ht : t.IsSimplyLaced} {hs : s.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (s.rootLattice hs)) :
    FiniteQuadraticModule.Isometry (t.glueAlphabet ht) (s.glueAlphabet hs) :=
  (t.glueAlphabetIsometry hv ht).trans
    ((f.discriminantQuadraticIsometry (t.isEven_rootLattice ht)).trans
      (s.glueAlphabetIsometry hvs hs).symm)

/-- {name}`glueAlphabetIsometryOfIsometry` is compatible with the discriminant action of {lean}`f`
through {name}`glueAlphabetIsometry`. -/
theorem glueAlphabetIsometry_glueAlphabetIsometryOfIsometry {t s : DynkinType} (hv : t.Valid)
    (hvs : s.Valid) {ht : t.IsSimplyLaced} {hs : s.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (s.rootLattice hs))
    (x : t.glueAlphabet ht) :
    s.glueAlphabetIsometry hvs hs (glueAlphabetIsometryOfIsometry hv hvs f x) =
      f.discriminantQuadraticIsometry (t.isEven_rootLattice ht)
        (t.glueAlphabetIsometry hv ht x) := by
  rw [glueAlphabetIsometryOfIsometry, FiniteQuadraticModule.Isometry.trans_apply,
    FiniteQuadraticModule.Isometry.trans_apply]
  exact QuadraticMap.IsometryEquiv.apply_symm_apply _ _

/-- The identity root-lattice isometry induces the identity on the glue alphabet. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_refl (t : DynkinType) (hv : t.Valid)
    (ht : t.IsSimplyLaced) :
    glueAlphabetIsometryOfIsometry hv hv (IntegralLattice.Isometry.refl (t.rootLattice ht)) =
      QuadraticMap.IsometryEquiv.refl (t.glueAlphabet ht).quadratic := by
  refine DFunLike.ext _ _ fun x ↦ EquivLike.injective (t.glueAlphabetIsometry hv ht) ?_
  rw [glueAlphabetIsometry_glueAlphabetIsometryOfIsometry]
  refine (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans ?_
  rw [Isometry.discriminantGroupEquiv_refl]
  -- Both `LinearEquiv.refl` and `QuadraticMap.IsometryEquiv.refl` evaluate to `x`.
  rfl

/-- {name}`glueAlphabetIsometryOfIsometry` preserves composition of root-lattice isometries. -/
theorem glueAlphabetIsometryOfIsometry_trans {t s u : DynkinType} (hv : t.Valid)
    (hvs : s.Valid) (hvu : u.Valid) {ht : t.IsSimplyLaced} {hs : s.IsSimplyLaced}
    {hu : u.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (s.rootLattice hs))
    (g : IntegralLattice.Isometry (s.rootLattice hs) (u.rootLattice hu)) :
    glueAlphabetIsometryOfIsometry hv hvu (f.trans g) =
      (glueAlphabetIsometryOfIsometry hv hvs f).trans
        (glueAlphabetIsometryOfIsometry hvs hvu g) := by
  refine DFunLike.ext _ _ fun x ↦ EquivLike.injective (u.glueAlphabetIsometry hvu hu) ?_
  rw [FiniteQuadraticModule.Isometry.trans_apply,
    glueAlphabetIsometry_glueAlphabetIsometryOfIsometry,
    glueAlphabetIsometry_glueAlphabetIsometryOfIsometry,
    glueAlphabetIsometry_glueAlphabetIsometryOfIsometry]
  refine (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans ?_
  rw [Isometry.discriminantGroupEquiv_trans]
  exact ((Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (congrArg g.discriminantGroupEquiv
      (Isometry.discriminantQuadraticIsometry_apply _ _ _))).symm

/-- {name}`glueAlphabetIsometryOfIsometry` commutes with {tactic}`.symm`. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_symm {t s : DynkinType} (hv : t.Valid) (hvs : s.Valid)
    {ht : t.IsSimplyLaced} {hs : s.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (s.rootLattice hs)) :
    glueAlphabetIsometryOfIsometry hvs hv f.symm =
      (glueAlphabetIsometryOfIsometry hv hvs f).symm := by
  refine DFunLike.ext _ _ fun x ↦ (QuadraticMap.IsometryEquiv.eq_symm_apply _).mpr ?_
  have h := DFunLike.congr_fun
    (glueAlphabetIsometryOfIsometry_trans hvs hv hvs f.symm f).symm x
  rw [FiniteQuadraticModule.Isometry.trans_apply, Isometry.symm_trans_self,
    glueAlphabetIsometryOfIsometry_refl] at h
  exact h

/-- On {name}`rootLatticeIsometryOfEq`, {name}`glueAlphabetIsometryOfIsometry` is the equality
isometry along {name}`glueAlphabet_congr`. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_rootLatticeIsometryOfEq {t s : DynkinType} (h : t = s)
    (hv : t.Valid) (hvs : s.Valid) (ht : t.IsSimplyLaced) (hs : s.IsSimplyLaced) :
    glueAlphabetIsometryOfIsometry hv hvs (t.rootLatticeIsometryOfEq ht h hs) =
      FiniteQuadraticModule.Isometry.ofEq (glueAlphabet_congr h ht hs) := by
  refine DFunLike.ext _ _ fun x ↦ EquivLike.injective (s.glueAlphabetIsometry hvs hs) ?_
  rw [glueAlphabetIsometry_glueAlphabetIsometryOfIsometry,
    glueAlphabetIsometry_ofEq h hv hvs ht hs x]

/-- The group identity self-isometry induces the identity on the glue alphabet. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_one (t : DynkinType) (hv : t.Valid)
    (ht : t.IsSimplyLaced) :
    glueAlphabetIsometryOfIsometry hv hv
        (1 : IntegralLattice.Isometry (t.rootLattice ht) (t.rootLattice ht)) =
      QuadraticMap.IsometryEquiv.refl (t.glueAlphabet ht).quadratic := by
  rw [Isometry.one_def, glueAlphabetIsometryOfIsometry_refl]

/-- Group inversion of a root-lattice self-isometry induces {tactic}`.symm` on the glue alphabet. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_inv {t : DynkinType} (hv : t.Valid)
    {ht : t.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (t.rootLattice ht)) :
    glueAlphabetIsometryOfIsometry hv hv f⁻¹ =
      (glueAlphabetIsometryOfIsometry hv hv f).symm := by
  rw [Isometry.inv_def, glueAlphabetIsometryOfIsometry_symm]

/-- Group multiplication $`f \cdot g` of root-lattice self-isometries induces {lean}`g` followed by
{lean}`f` on the glue alphabet. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_mul {t : DynkinType} (hv : t.Valid)
    {ht : t.IsSimplyLaced}
    (f g : IntegralLattice.Isometry (t.rootLattice ht) (t.rootLattice ht)) :
    glueAlphabetIsometryOfIsometry hv hv (f * g) =
      (glueAlphabetIsometryOfIsometry hv hv g).trans
        (glueAlphabetIsometryOfIsometry hv hv f) := by
  rw [Isometry.mul_def, glueAlphabetIsometryOfIsometry_trans hv hv hv g f]

/-- Powers of a root-lattice self-isometry act on the glue alphabet as powers of the induced
$`\mathbb{Z}`-linear equivalence. -/
@[simp]
theorem toLinearEquiv_glueAlphabetIsometryOfIsometry_pow {t : DynkinType} (hv : t.Valid)
    {ht : t.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (t.rootLattice ht)) (k : ℕ) :
    (glueAlphabetIsometryOfIsometry hv hv (f ^ k) :
        t.glueAlphabet ht ≃ₗ[ℤ] t.glueAlphabet ht) =
      (glueAlphabetIsometryOfIsometry hv hv f :
        t.glueAlphabet ht ≃ₗ[ℤ] t.glueAlphabet ht) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, glueAlphabetIsometryOfIsometry_one]
    -- Both `QuadraticMap.IsometryEquiv.refl` coerced to `≃ₗ[ℤ]` and `1` are `LinearEquiv.refl`.
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, glueAlphabetIsometryOfIsometry_mul, ← ih]
    ext x
    simp

/-- Pointwise evaluation of {name}`glueAlphabetIsometryOfIsometry` on a power of a self-isometry. -/
theorem glueAlphabetIsometryOfIsometry_pow_apply {t : DynkinType} (hv : t.Valid)
    {ht : t.IsSimplyLaced}
    (f : IntegralLattice.Isometry (t.rootLattice ht) (t.rootLattice ht)) (k : ℕ)
    (x : t.glueAlphabet ht) :
    glueAlphabetIsometryOfIsometry hv hv (f ^ k) x =
      ((glueAlphabetIsometryOfIsometry hv hv f :
        t.glueAlphabet ht ≃ₗ[ℤ] t.glueAlphabet ht) ^ k) x := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
    toLinearEquiv_glueAlphabetIsometryOfIsometry_pow]

section UnitsSMul

variable {T : DynkinType} {hT : T.IsSimplyLaced} (hvT : T.Valid)

/-- *Naturality of glue labels under unit scalar multiplication on one component.* Scaling the root
lattice of a valid simply-laced Dynkin type {lean}`T` by a unit $`u : \mathbb{Z}^x` acts on its
discriminant quadratic module compatibly with scaling the glue alphabet by {lean}`u`. -/
theorem glueAlphabetIsometry_unitsSMul (u : ℤˣ) (x : T.glueAlphabet hT) :
    T.glueAlphabetIsometry hvT hT (u • x) =
      (Isometry.unitsSMul u (T.rootLattice hT)).discriminantQuadraticIsometry
        (T.isEven_rootLattice hT) (T.glueAlphabetIsometry hvT hT x) :=
  (map_zsmul (T.glueAlphabetIsometry hvT hT) (u : ℤ) x).trans
    ((Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
      (Isometry.discriminantGroupEquiv_unitsSMul_apply u _ _)).symm

end UnitsSMul

/-- *The glue alphabet of a simply-laced type is nondegenerate*, for every rank, valid or
not. -/
theorem isNondegenerate_glueAlphabet (t : DynkinType) (ht : t.IsSimplyLaced) :
    (t.glueAlphabet ht).IsNondegenerate := by
  cases t with
  | A n =>
    rw [glueAlphabet_A n ht]
    exact isNondegenerate_typeAStandardQuadraticModule n
  | D n =>
    by_cases hn : Even n
    · rw [glueAlphabet_D_of_even n ht hn]
      exact isNondegenerate_checkerboardStandardQuadraticModule n hn
    · rw [glueAlphabet_D_of_odd n ht (Nat.not_even_iff_odd.mp hn)]
      exact isNondegenerate_checkerboardCyclicQuadraticModule n (Nat.not_even_iff_odd.mp hn)
  | E6 =>
    exact (E6.glueAlphabetIsometry valid_E6 ht).isNondegenerate_iff.mpr
      (isNondegenerate_discriminantQuadraticModule _ _)
  | E7 =>
    exact (E7.glueAlphabetIsometry valid_E7 ht).isNondegenerate_iff.mpr
      (isNondegenerate_discriminantQuadraticModule _ _)
  | E8 =>
    exact (E8.glueAlphabetIsometry valid_E8 ht).isNondegenerate_iff.mpr
      (isNondegenerate_discriminantQuadraticModule _ _)
  | B n => exact absurd ht (not_isSimplyLaced_B n)
  | C n => exact absurd ht (not_isSimplyLaced_C n)
  | F4 => exact absurd ht not_isSimplyLaced_F4
  | G2 => exact absurd ht not_isSimplyLaced_G2

/-- *The glue alphabet has order $`|\det(\operatorname{cartanMatrix}(t))|`*, the discriminant of the
root lattice. -/
theorem natCard_glueAlphabet (t : DynkinType) (hv : t.Valid) (ht : t.IsSimplyLaced) :
    Nat.card (t.glueAlphabet ht) = t.cartanMatrix.det.natAbs := by
  rw [Nat.card_congr (t.glueAlphabetIsometry hv ht).toLinearEquiv.toEquiv]
  exact (natCard_discriminantGroup _).trans
    ((discriminant_def _).trans (congrArg _ (t.determinant_rootLattice ht)))

end TauCeti.DynkinType
