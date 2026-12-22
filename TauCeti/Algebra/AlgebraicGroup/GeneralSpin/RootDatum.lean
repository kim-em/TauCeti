/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.CentralExtension
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum
import TauCeti.LinearAlgebra.RootSystem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The based root data of the general spin and similitude groups

This file constructs the based root data of the split groups $`\operatorname{GSpin}_{2n+1}`,
$`\operatorname{GSpin}_{2n}`, $`\operatorname{GSp}_{2n}` and $`\operatorname{GSO}_{2n}` on the
lattices
$`X = \mathbb{Z}\varepsilon_0 \oplus \mathbb{Z}\varepsilon_1 \oplus \cdots \oplus \mathbb{Z}\varepsilon_n`
and its dual, written as $`M \times \mathbb{Z}` and $`N \times \mathbb{Z}` with
$`\varepsilon_0 = (0, 1)`. $`\operatorname{GSpin}_{2n+1}` and $`\operatorname{GSpin}_{2n}` extend
the root data of $`\operatorname{SO}_{2n+1}` and $`\operatorname{SO}_{2n}` by the central
cocharacter $`\varepsilon_0\lor` ({name}`RootPairing.extendCoroot`), and $`\operatorname{GSp}_{2n}`
and $`\operatorname{GSO}_{2n}` extend those of $`\operatorname{Sp}_{2n}` and
$`\operatorname{SO}_{2n}` by the multiplier $`\varepsilon_0` ({name}`RootPairing.extendRoot`):

* $`\operatorname{GSpin}_{2n+1}` ({forward}`TauCeti.gspinOddRootDatum`): roots
  $`\varepsilon_i - \varepsilon_j`, $`\pm(\varepsilon_i + \varepsilon_j)`, $`\pm\varepsilon_i`,
  those of $`\operatorname{SO}_{2n+1}`, and coroots $`\varepsilon_i\lor - \varepsilon_j\lor`,
  $`\pm(\varepsilon_i\lor + \varepsilon_j\lor - \varepsilon_0\lor)`,
  $`\pm(2\varepsilon_i\lor - \varepsilon_0\lor)`. The simple roots are
  $`\varepsilon_i - \varepsilon_{i+1}` and $`\varepsilon_n`, with simple coroots
  $`\varepsilon_i\lor - \varepsilon_{i+1}\lor` and $`2\varepsilon_n\lor - \varepsilon_0\lor`.
* $`\operatorname{GSp}_{2n}` ({forward}`TauCeti.gspRootDatum`): roots
  $`\varepsilon_i - \varepsilon_j`, $`\pm(\varepsilon_i + \varepsilon_j - \varepsilon_0)`,
  $`\pm(2\varepsilon_i - \varepsilon_0)`, and coroots $`\varepsilon_i\lor - \varepsilon_j\lor`,
  $`\pm(\varepsilon_i\lor + \varepsilon_j\lor)`, $`\pm\varepsilon_i\lor`, those of
  $`\operatorname{Sp}_{2n}`.
* $`\operatorname{GSpin}_{2n}` ({forward}`TauCeti.gspinEvenRootDatum`): roots
  $`\pm\varepsilon_i \pm \varepsilon_j`, those of $`\operatorname{SO}_{2n}`, and coroots
  $`\varepsilon_i\lor - \varepsilon_j\lor`,
  $`\pm(\varepsilon_i\lor + \varepsilon_j\lor - \varepsilon_0\lor)`; the simple roots are
  $`\varepsilon_i - \varepsilon_{i+1}` and $`\varepsilon_{n-1} + \varepsilon_n`, with simple coroots
  $`\varepsilon_i\lor - \varepsilon_{i+1}\lor` and
  $`\varepsilon_{n-1}\lor + \varepsilon_n\lor - \varepsilon_0\lor`.
* $`\operatorname{GSO}_{2n}` ({forward}`TauCeti.gsoRootDatum`): roots
  $`\varepsilon_i - \varepsilon_j`, $`\pm(\varepsilon_i + \varepsilon_j - \varepsilon_0)`, and
  coroots $`\pm\varepsilon_i\lor \pm \varepsilon_j\lor`.

The general spin data are those of Asgari and of Cai–Friedberg–Kaplan §1. An index
{forward_lean (ns := TauCeti)}`(i : Fin n)` stands for the coordinate $`\varepsilon_{i+1}`, so
$`\varepsilon_0` always denotes the multiplier. In both, $`\varepsilon_0\lor` is central, it pairs
to zero with every root, and the character
$`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` (the Clifford norm $`\nu`)
pairs to zero with every coroot and to $`2` with $`\varepsilon_0\lor`. Dividing out
$`\varepsilon_0\lor`, that is, restricting to the characters orthogonal to $`\varepsilon_0\lor` and
projecting the coroots to $`N`, returns the root datum of $`\operatorname{SO}_{2n+1}`, respectively
$`\operatorname{SO}_{2n}`.

The dualities of root data hold as follows:

* $`\operatorname{GSpin}_{2n+1}^\vee = \operatorname{GSp}_{2n}`
  ({forward}`TauCeti.flip_gspinOddRootDatum`), by construction;
* $`\operatorname{GSpin}_{2n}^\vee = \operatorname{GSO}_{2n}`
  ({forward}`TauCeti.flip_gspinEvenRootDatum`), with $`\varepsilon_0\lor` dual to the multiplier
  $`\varepsilon_0`, because $`\operatorname{SO}_{2n}` is self-dual
  ({name}`TauCeti.DynkinType.flip_typeDClassicalRootDatum`);
* $`\operatorname{Sp}_{2n}^\vee = \operatorname{SO}_{2n+1}`
  ({name}`TauCeti.Symplectic.flip_diagonalRootDatum`): the root datum of $`\operatorname{SO}_{2n+1}`
  ({name}`TauCeti.soOddRootDatum`) is the dual of {name}`TauCeti.Symplectic.diagonalRootDatum`.

The bases of $`\operatorname{GSpin}_{2n+1}` and $`\operatorname{GSp}_{2n}` come from the base
{name}`TauCeti.soOddBase` of $`\operatorname{SO}_{2n+1}`, the dual of
{name}`TauCeti.Symplectic.diagonalRootBase`, those of $`\operatorname{GSpin}_{2n}` and
$`\operatorname{GSO}_{2n}` from {name}`TauCeti.DynkinType.typeDClassicalBase`, for $`2 \le n`.

## Main declarations

* {forward}`TauCeti.gspinOddRootDatum`, {forward}`TauCeti.gspRootDatum`,
  {forward}`TauCeti.gspinEvenRootDatum` and {forward}`TauCeti.gsoRootDatum`: the root data.
* {forward}`TauCeti.gspinOddBase`, {forward}`TauCeti.gspBase`, {forward}`TauCeti.gspinEvenBase` and
  {forward}`TauCeti.gsoBase`: their bases.
* {forward}`TauCeti.gspinOddUpsilon` and {forward}`TauCeti.gspinEvenUpsilon`: the character
  $`\Upsilon`.
* {forward}`TauCeti.gspinOddRootDatum_toLinearMap_root_inr` and
  {forward}`TauCeti.gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coroot`: $`\varepsilon_0\lor` is
  central and $`\Upsilon` is orthogonal to the coroots, with their counterparts for
  $`\operatorname{GSpin}_{2n}`.
* {forward}`TauCeti.gspinOddRootDatum_coreflection_fst` and
  {forward}`TauCeti.gspinEvenRootDatum_coreflection_fst`: on the first factor, the coreflections of
  $`\operatorname{GSpin}` are those of $`\operatorname{SO}`.
* {forward}`TauCeti.gspRootDatum_reflection_fst` and {forward}`TauCeti.gsoRootDatum_reflection_fst`:
  on the first factor, the reflections of $`\operatorname{GSp}_{2n}` and $`\operatorname{GSO}_{2n}`
  are those of $`\operatorname{Sp}_{2n}` and $`\operatorname{SO}_{2n}`, and the reflections of
  $`\operatorname{GSp}_{2n}` permute the roots as those of $`\operatorname{Sp}_{2n}` do
  ({forward}`TauCeti.gspRootDatum_reflectionPerm`,
  {forward}`TauCeti.gspRootDatum_reflectionPerm_eq_iff`).
* {forward}`TauCeti.instIsReducedGspRootDatum`: the root datum of $`\operatorname{GSp}_{2n}` is
  reduced.
* {forward}`TauCeti.gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coreflection` and its counterpart
  for $`\operatorname{GSpin}_{2n}`: the coreflections preserve the pairing with $`\Upsilon`.

## References

* M. Asgari, _Local L-functions for split spinor groups_, Canad. J. Math. 54 (2002), §2.
* M. Asgari, F. Shahidi, _Generic transfer for general spin groups_, Duke Math. J. 132 (2006),
  Definition 2.1.
* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1.
-/

public section

open Function Matrix

namespace TauCeti

universe u

/-! ### The odd general spin group and the general symplectic group -/

section Odd

variable (n : ℕ)

namespace GeneralSpin

/-- The linear form $`x \mapsto -(x_1 + \cdots + x_n)` on the characters of the diagonal torus of
$`\operatorname{Sp}_{2n}`. -/
noncomputable def negCharacterSum : (ULift.{u} (Fin n) →₀ ℤ) →ₗ[ℤ] ℤ :=
  -SplitTorus.dotPairing.flip fun _ => 1

@[simp]
theorem negCharacterSum_apply (x : ULift.{u} (Fin n) →₀ ℤ) :
    negCharacterSum n x = -SplitTorus.dotPairing x fun _ => 1 :=
  (rfl)

/-- The $`\varepsilon_0`-coordinate of the roots of $`\operatorname{GSp}_{2n}`, and the
$`\varepsilon_0\lor`-coordinate of the coroots of $`\operatorname{GSpin}_{2n+1}`: minus half the
coordinate sum of the corresponding root of $`\operatorname{Sp}_{2n}`.
-/
def multiplierCoordinate {n : ℕ} : GLSymplecticFin.RootSubgroupIndex n → ℤ
  | .positiveLong _ => -1
  | .negativeLong _ => 1
  | .difference _ _ _ => 0
  | .positiveSum _ _ _ => -1
  | .negativeSum _ _ _ => 1

section MultiplierCoordinate

variable {n}

/-- The root $`2\varepsilon_{i+1} - \varepsilon_0` of $`\operatorname{GSp}_{2n}` has
$`\varepsilon_0`-coordinate $`-1`.
-/
@[simp]
theorem multiplierCoordinate_positiveLong (i : Fin n) :
    multiplierCoordinate (.positiveLong i : GLSymplecticFin.RootSubgroupIndex n) = -1 :=
  (rfl)

/-- The root $`\varepsilon_0 - 2\varepsilon_{i+1}` of $`\operatorname{GSp}_{2n}` has
$`\varepsilon_0`-coordinate $`1`.
-/
@[simp]
theorem multiplierCoordinate_negativeLong (i : Fin n) :
    multiplierCoordinate (.negativeLong i : GLSymplecticFin.RootSubgroupIndex n) = 1 :=
  (rfl)

/-- The root $`\varepsilon_{i+1} - \varepsilon_{j+1}` of $`\operatorname{GSp}_{2n}` has
$`\varepsilon_0`-coordinate $`0`. -/
@[simp]
theorem multiplierCoordinate_difference {i j : Fin n} (hij : i ≠ j) :
    multiplierCoordinate (.difference i j hij : GLSymplecticFin.RootSubgroupIndex n) = 0 :=
  (rfl)

/-- The root $`\varepsilon_{i+1} + \varepsilon_{j+1} - \varepsilon_0` of $`\operatorname{GSp}_{2n}`
has $`\varepsilon_0`-coordinate $`-1`. -/
@[simp]
theorem multiplierCoordinate_positiveSum {i j : Fin n} (hij : i < j) :
    multiplierCoordinate (.positiveSum i j hij : GLSymplecticFin.RootSubgroupIndex n) = -1 :=
  (rfl)

/-- The root $`\varepsilon_0 - \varepsilon_{i+1} - \varepsilon_{j+1}` of $`\operatorname{GSp}_{2n}`
has $`\varepsilon_0`-coordinate $`1`. -/
@[simp]
theorem multiplierCoordinate_negativeSum {i j : Fin n} (hij : i < j) :
    multiplierCoordinate (.negativeSum i j hij : GLSymplecticFin.RootSubgroupIndex n) = 1 :=
  (rfl)

end MultiplierCoordinate

theorem two_mul_multiplierCoordinate (i : GLSymplecticFin.RootSubgroupIndex n) :
    2 * multiplierCoordinate i =
      negCharacterSum.{u} n ((Symplectic.diagonalRootDatum.{u} n).root i) := by
  cases i <;>
  simp [Symplectic.diagonalRootDatum_root_positiveLong,
    Symplectic.diagonalRootDatum_root_negativeLong, Symplectic.diagonalRootDatum_root_difference,
    Symplectic.diagonalRootDatum_root_positiveSum, Symplectic.diagonalRootDatum_root_negativeSum]

end GeneralSpin

open GeneralSpin

/-- The character $`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n+1}`, the Clifford norm $`\nu`. -/
def gspinOddUpsilon : (ULift.{u} (Fin n) → ℤ) × ℤ :=
  (fun _ => 1, 2)

@[simp]
theorem gspinOddUpsilon_fst : (gspinOddUpsilon.{u} n).1 = fun _ => 1 :=
  (rfl)

@[simp]
theorem gspinOddUpsilon_snd : (gspinOddUpsilon.{u} n).2 = 2 :=
  (rfl)

/-- *The root datum of $`\operatorname{GSpin}_{2n+1}`* on $`X` = {lean}`(ULift (Fin n) → ℤ) × ℤ`,
the second factor being $`\mathbb{Z}\varepsilon_0`: the root datum of $`\operatorname{SO}_{2n+1}`
extended by the central cocharacter $`\varepsilon_0\lor`. Its roots are those of
$`\operatorname{SO}_{2n+1}` and its coroots are $`\varepsilon_i\lor - \varepsilon_j\lor`,
$`\pm(\varepsilon_i\lor + \varepsilon_j\lor - \varepsilon_0\lor)`,
$`\pm(2\varepsilon_i\lor - \varepsilon_0\lor)`. -/
noncomputable def gspinOddRootDatum :
    RootDatum (GLSymplecticFin.RootSubgroupIndex n) ((ULift.{u} (Fin n) → ℤ) × ℤ)
      ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) :=
  (soOddRootDatum.{u} n).extendCoroot (negCharacterSum n) multiplierCoordinate fun i => by
    rw [soOddRootDatum_coroot]
    exact two_mul_multiplierCoordinate n i

/-- *The root datum of $`\operatorname{GSp}_{2n}`* on $`X` = {lean}`(ULift (Fin n) →₀ ℤ) × ℤ`: the
root datum of $`\operatorname{Sp}_{2n}` extended by the multiplier $`\varepsilon_0`. Its roots are
$`\varepsilon_i - \varepsilon_j`, $`\pm(\varepsilon_i + \varepsilon_j - \varepsilon_0)`,
$`\pm(2\varepsilon_i - \varepsilon_0)` and its coroots are those of $`\operatorname{Sp}_{2n}`. It is
the extension {name}`RootPairing.extendRoot` of the root datum of $`\operatorname{Sp}_{2n}`
({forward}`gspRootDatum_eq_extendRoot`), defined as the dual of the root datum of
$`\operatorname{GSpin}_{2n+1}`. -/
noncomputable def gspRootDatum :
    RootDatum (GLSymplecticFin.RootSubgroupIndex n) ((ULift.{u} (Fin n) →₀ ℤ) × ℤ)
      ((ULift.{u} (Fin n) → ℤ) × ℤ) :=
  (gspinOddRootDatum n).flip

/-- *$`\operatorname{GSpin}_{2n+1}^\vee = \operatorname{GSp}_{2n}`*: the dual of the root datum of
$`\operatorname{GSpin}_{2n+1}` is the root datum of $`\operatorname{GSp}_{2n}`, with
$`\varepsilon_0\lor` dual to the multiplier $`\varepsilon_0`. -/
theorem flip_gspinOddRootDatum : (gspinOddRootDatum.{u} n).flip = gspRootDatum.{u} n :=
  (rfl)

/-- *$`\operatorname{GSp}_{2n}^\vee = \operatorname{GSpin}_{2n+1}`.* -/
theorem flip_gspRootDatum : (gspRootDatum.{u} n).flip = gspinOddRootDatum.{u} n :=
  (gspinOddRootDatum.{u} n).flip_flip

/-- The root datum of $`\operatorname{GSp}_{2n}` is the extension of the root datum of
$`\operatorname{Sp}_{2n}` by the multiplier $`\varepsilon_0`, with roots
{forward_lean}`(αᵢ, multiplierCoordinate i)` and the coroots of $`\operatorname{Sp}_{2n}`.
-/
theorem gspRootDatum_eq_extendRoot :
    gspRootDatum.{u} n = (Symplectic.diagonalRootDatum.{u} n).extendRoot (negCharacterSum n)
      multiplierCoordinate (two_mul_multiplierCoordinate n) := by
  rw [gspRootDatum, gspinOddRootDatum, RootPairing.flip_extendCoroot]
  congr 1
  exact flip_soOddRootDatum n

/-- The pairing of $`\operatorname{GSpin}_{2n+1}`: the dot product on the first factors plus the
product of the $`\varepsilon_0`-coordinates. -/
@[simp]
theorem gspinOddRootDatum_toLinearMap_apply (x : (ULift.{u} (Fin n) → ℤ) × ℤ)
    (y : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    (gspinOddRootDatum.{u} n).toLinearMap x y = SplitTorus.dotPairing y.1 x.1 + x.2 * y.2 := by
  rw [gspinOddRootDatum, RootPairing.extendCoroot_toLinearMap, RootPairing.extendPairing_apply,
    soOddRootDatum_toLinearMap_apply]

/-- The pairing of $`\operatorname{GSp}_{2n}`: the dot product on the first factors plus the product
of the $`\varepsilon_0`-coordinates. -/
@[simp]
theorem gspRootDatum_toLinearMap_apply (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ)
    (y : (ULift.{u} (Fin n) → ℤ) × ℤ) :
    (gspRootDatum.{u} n).toLinearMap x y = SplitTorus.dotPairing x.1 y.1 + x.2 * y.2 := by
  rw [gspRootDatum_eq_extendRoot, RootPairing.extendRoot_toLinearMap_apply,
    Symplectic.diagonalRootDatum_toLinearMap]

/-- The roots of $`\operatorname{GSpin}_{2n+1}` are the roots of $`\operatorname{SO}_{2n+1}`, with
$`\varepsilon_0`-coordinate zero. -/
@[simp]
theorem gspinOddRootDatum_root (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspinOddRootDatum.{u} n).root i = ((soOddRootDatum.{u} n).root i, 0) := by
  rw [gspinOddRootDatum, RootPairing.extendCoroot_root]

/-- The coroots of $`\operatorname{GSpin}_{2n+1}` project to the coroots of
$`\operatorname{SO}_{2n+1}`; their $`\varepsilon_0\lor`-coordinate is {name}`multiplierCoordinate`.
-/
@[simp]
theorem gspinOddRootDatum_coroot (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspinOddRootDatum.{u} n).coroot i =
      ((soOddRootDatum.{u} n).coroot i, multiplierCoordinate i) := by
  rw [gspinOddRootDatum, RootPairing.extendCoroot_coroot]

/-- The roots of $`\operatorname{GSp}_{2n}` project to the roots of $`\operatorname{Sp}_{2n}`; their
$`\varepsilon_0`-coordinate is {name}`multiplierCoordinate`. -/
@[simp]
theorem gspRootDatum_root (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspRootDatum.{u} n).root i =
      ((Symplectic.diagonalRootDatum.{u} n).root i, multiplierCoordinate i) := by
  rw [gspRootDatum_eq_extendRoot, RootPairing.extendRoot_root]

/-- The coroots of $`\operatorname{GSp}_{2n}` are the coroots of $`\operatorname{Sp}_{2n}`, with
$`\varepsilon_0\lor`-coordinate zero. -/
@[simp]
theorem gspRootDatum_coroot (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspRootDatum.{u} n).coroot i = ((Symplectic.diagonalRootDatum.{u} n).coroot i, 0) := by
  rw [gspRootDatum_eq_extendRoot, RootPairing.extendRoot_coroot]

/-- The coroot of the short root $`\varepsilon_{i+1}` of $`\operatorname{GSpin}_{2n+1}` is
$`2\varepsilon_{i+1}\lor - \varepsilon_0\lor`. -/
theorem gspinOddRootDatum_coroot_positiveLong (i : Fin n) :
    (gspinOddRootDatum.{u} n).coroot (.positiveLong i) = (Finsupp.single (ULift.up i) 2, -1) := by
  rw [gspinOddRootDatum_coroot, soOddRootDatum_coroot,
    Symplectic.diagonalRootDatum_root_positiveLong]
  rfl

/-- For $`i < j`, the coroot of $`\varepsilon_{i+1} + \varepsilon_{j+1}` in
$`\operatorname{GSpin}_{2n+1}` is
$`\varepsilon_{i+1}\lor + \varepsilon_{j+1}\lor - \varepsilon_0\lor`. -/
theorem gspinOddRootDatum_coroot_positiveSum {i j : Fin n} (hij : i < j) :
    (gspinOddRootDatum.{u} n).coroot (.positiveSum i j hij) =
      (Finsupp.single (ULift.up i) 1 + Finsupp.single (ULift.up j) 1, -1) := by
  rw [gspinOddRootDatum_coroot, soOddRootDatum_coroot,
    Symplectic.diagonalRootDatum_root_positiveSum]
  rfl

/-- The short root $`\varepsilon_{i+1}` of $`\operatorname{GSpin}_{2n+1}`. -/
theorem gspinOddRootDatum_root_positiveLong (i : Fin n) :
    (gspinOddRootDatum.{u} n).root (.positiveLong i) = (Pi.single (ULift.up i) 1, 0) := by
  rw [gspinOddRootDatum_root, soOddRootDatum_root,
    Symplectic.diagonalRootDatum_coroot_positiveLong]

/-- The long root $`2\varepsilon_{i+1} - \varepsilon_0` of $`\operatorname{GSp}_{2n}`. -/
theorem gspRootDatum_root_positiveLong (i : Fin n) :
    (gspRootDatum.{u} n).root (.positiveLong i) = (Finsupp.single (ULift.up i) 2, -1) := by
  rw [← flip_gspinOddRootDatum, RootPairing.flip_root, gspinOddRootDatum_coroot_positiveLong]

/-- For $`i \ne j`, the root $`\varepsilon_{i+1} - \varepsilon_{j+1}` of $`\operatorname{GSp}_{2n}`,
with $`\varepsilon_0`-coordinate zero. -/
theorem gspRootDatum_root_difference {i j : Fin n} (hij : i ≠ j) :
    (gspRootDatum.{u} n).root (.difference i j hij) =
      (Finsupp.single (ULift.up i) 1 - Finsupp.single (ULift.up j) 1, 0) := by
  rw [gspRootDatum_root, Symplectic.diagonalRootDatum_root_difference,
    multiplierCoordinate_difference]

/-- The long root $`\varepsilon_0 - 2\varepsilon_{i+1}` of $`\operatorname{GSp}_{2n}`. -/
theorem gspRootDatum_root_negativeLong (i : Fin n) :
    (gspRootDatum.{u} n).root (.negativeLong i) = (-Finsupp.single (ULift.up i) 2, 1) := by
  rw [gspRootDatum_root, Symplectic.diagonalRootDatum_root_negativeLong,
    multiplierCoordinate_negativeLong]

/-- For $`i < j`, the root $`\varepsilon_{i+1} + \varepsilon_{j+1} - \varepsilon_0` of
$`\operatorname{GSp}_{2n}`. -/
theorem gspRootDatum_root_positiveSum {i j : Fin n} (hij : i < j) :
    (gspRootDatum.{u} n).root (.positiveSum i j hij) =
      (Finsupp.single (ULift.up i) 1 + Finsupp.single (ULift.up j) 1, -1) := by
  rw [← flip_gspinOddRootDatum, RootPairing.flip_root, gspinOddRootDatum_coroot_positiveSum]

/-- The coroot $`\varepsilon_{i+1}\lor` of the long root $`2\varepsilon_{i+1} - \varepsilon_0` of
$`\operatorname{GSp}_{2n}`. -/
theorem gspRootDatum_coroot_positiveLong (i : Fin n) :
    (gspRootDatum.{u} n).coroot (.positiveLong i) = (Pi.single (ULift.up i) 1, 0) := by
  rw [← flip_gspinOddRootDatum, RootPairing.flip_coroot, gspinOddRootDatum_root_positiveLong]

/-- *$`\varepsilon_0\lor` is central in $`\operatorname{GSpin}_{2n+1}`*: it pairs to zero with every
root. -/
theorem gspinOddRootDatum_toLinearMap_root_inr (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspinOddRootDatum.{u} n).toLinearMap ((gspinOddRootDatum.{u} n).root i) (0, 1) = 0 :=
  RootPairing.extendCoroot_toLinearMap_root_inr _ _ _ _ i

/-- *The Clifford norm $`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n+1}`* pairs to zero with every coroot. -/
theorem gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coroot
    (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n)
      ((gspinOddRootDatum.{u} n).coroot i) = 0 :=
  RootPairing.extendCoroot_toLinearMap_coroot_of_eq_neg _ _ _ _ (fun y => by
    rw [soOddRootDatum_toLinearMap_apply, negCharacterSum_apply, neg_neg]) i

/-- $`\Upsilon` pairs with $`\varepsilon_0\lor` to $`2`. -/
theorem gspinOddRootDatum_toLinearMap_gspinOddUpsilon_inr :
    (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) (0, 1) = 2 :=
  RootPairing.extendCoroot_toLinearMap_inr _ _ _ _ _

/-- $`\Upsilon` pairs with a cocharacter $`(y, m)` of $`\operatorname{GSpin}_{2n+1}` to
$`y_1 + \cdots + y_n + 2m`.
-/
theorem gspinOddRootDatum_toLinearMap_gspinOddUpsilon (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) x = ∑ a, x.1 a + 2 * x.2 := by
  rw [gspinOddRootDatum_toLinearMap_apply, gspinOddUpsilon_fst, gspinOddUpsilon_snd,
    SplitTorus.dotPairing_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp

/-- On the first factor, the coreflections of $`\operatorname{GSpin}_{2n+1}` are those of
$`\operatorname{SO}_{2n+1}`. -/
@[simp]
theorem gspinOddRootDatum_coreflection_fst (i : GLSymplecticFin.RootSubgroupIndex n)
    (y : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    ((gspinOddRootDatum.{u} n).coreflection i y).1 =
      (soOddRootDatum.{u} n).coreflection i y.1 := by
  rw [gspinOddRootDatum, RootPairing.extendCoroot_coreflection_fst]

/-- On the first factor, the reflections of $`\operatorname{GSp}_{2n}` are those of
$`\operatorname{Sp}_{2n}`. -/
@[simp]
theorem gspRootDatum_reflection_fst (i : GLSymplecticFin.RootSubgroupIndex n)
    (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    ((gspRootDatum.{u} n).reflection i x).1 =
      (Symplectic.diagonalRootDatum.{u} n).reflection i x.1 := by
  rw [← flip_gspinOddRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinOddRootDatum_coreflection_fst, RootPairing.coreflection_eq_flip_reflection,
    flip_soOddRootDatum]

/-- The reflections of $`\operatorname{GSp}_{2n}` permute the roots as those of
$`\operatorname{Sp}_{2n}` do. -/
@[simp]
theorem gspRootDatum_reflectionPerm (i : GLSymplecticFin.RootSubgroupIndex n) :
    (gspRootDatum.{u} n).reflectionPerm i =
      (Symplectic.diagonalRootDatum.{u} n).reflectionPerm i := by
  rw [gspRootDatum_eq_extendRoot, RootPairing.extendRoot_reflectionPerm]

/-- The reflection of $`\operatorname{GSp}_{2n}` in the root {lean}`p` sends the root {lean}`q` to
the root {lean}`r` exactly when the reflection of $`\operatorname{Sp}_{2n}` in {lean}`p` sends the
root {lean}`q` of $`\operatorname{Sp}_{2n}` to its root {lean}`r`. -/
theorem gspRootDatum_reflectionPerm_eq_iff {p q r : GLSymplecticFin.RootSubgroupIndex n} :
    (gspRootDatum.{u} n).reflectionPerm p q = r ↔
      (Symplectic.diagonalRootDatum.{u} n).root r =
        (Symplectic.diagonalRootDatum.{u} n).reflection p
          ((Symplectic.diagonalRootDatum.{u} n).root q) := by
  rw [gspRootDatum_reflectionPerm, Symplectic.diagonalRootDatum_reflectionPerm,
    Symplectic.diagonalReflectionIndex_eq_iff]

/-- *The root datum of $`\operatorname{GSp}_{2n}` is reduced*, as the extension on the roots of the
reduced root datum of $`\operatorname{Sp}_{2n}`. -/
instance instIsReducedGspRootDatum : (gspRootDatum.{u} n).IsReduced := by
  rw [gspRootDatum_eq_extendRoot]
  infer_instance

/-- The coreflections of $`\operatorname{GSpin}_{2n+1}` preserve the pairing with $`\Upsilon`, which
is orthogonal to the coroots. -/
theorem gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coreflection
    (i : GLSymplecticFin.RootSubgroupIndex n) (y : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n)
        ((gspinOddRootDatum.{u} n).coreflection i y) =
      (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) y :=
  RootPairing.toLinearMap_coreflection_of_mem_corootKer
    (RootPairing.mem_corootKer.2 (gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coroot n)) i y

/-- *The base of $`\operatorname{GSpin}_{2n+1}`*: simple roots $`\varepsilon_i - \varepsilon_{i+1}`
and $`\varepsilon_n`, with simple coroots $`\varepsilon_i\lor - \varepsilon_{i+1}\lor` and
$`2\varepsilon_n\lor - \varepsilon_0\lor`: the extension of the base {name}`TauCeti.soOddBase` of
$`\operatorname{SO}_{2n+1}`. -/
noncomputable def gspinOddBase : (gspinOddRootDatum.{u} n).Base :=
  (soOddBase.{u} n).extendCoroot _ _ _

/-- *The base of $`\operatorname{GSp}_{2n}`*: simple roots $`\varepsilon_i - \varepsilon_{i+1}` and
$`2\varepsilon_n - \varepsilon_0`. -/
noncomputable def gspBase : (gspRootDatum.{u} n).Base :=
  (gspinOddBase n).flip

/-- The simple roots of $`\operatorname{GSpin}_{2n+1}` are indexed by
{name}`TauCeti.Symplectic.diagonalSimpleRootIndex`.
-/
theorem mem_gspinOddBase_support (p : GLSymplecticFin.RootSubgroupIndex n) :
    p ∈ (gspinOddBase.{u} n).support ↔ ∃ i, Symplectic.diagonalSimpleRootIndex n i = p := by
  rw [gspinOddBase, RootPairing.Base.extendCoroot_support, mem_soOddBase_support]

/-- The simple roots of $`\operatorname{GSp}_{2n}` are indexed by
{name}`TauCeti.Symplectic.diagonalSimpleRootIndex`.
-/
theorem mem_gspBase_support (p : GLSymplecticFin.RootSubgroupIndex n) :
    p ∈ (gspBase.{u} n).support ↔ ∃ i, Symplectic.diagonalSimpleRootIndex n i = p := by
  rw [gspBase, RootPairing.Base.flip_support]
  exact mem_gspinOddBase_support n p

/-- The nodes biject onto the simple roots of $`\operatorname{GSp}_{2n}` via
{name}`TauCeti.Symplectic.diagonalSimpleRootIndex`. -/
theorem bijOn_diagonalSimpleRootIndex_gspBase :
    Set.BijOn (Symplectic.diagonalSimpleRootIndex n) Set.univ (gspBase.{u} n).support :=
  ⟨fun i _ ↦ (mem_gspBase_support n _).mpr ⟨i, rfl⟩,
    (Symplectic.diagonalSimpleRootIndex_injective n).injOn,
    fun p hp ↦ by
      obtain ⟨i, rfl⟩ := (mem_gspBase_support n p).mp hp
      exact ⟨i, trivial, rfl⟩⟩

end Odd

/-! ### The even general spin group and the general special orthogonal group -/

section Even

open DynkinType

variable (n : ℕ)

namespace GeneralSpin

/-- The linear form $`y \mapsto -(y_1 + \cdots + y_n)` on $`\mathbb{Z}^n`. -/
noncomputable def negCoordinateSum : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
  -dotProductEquiv ℤ (Fin n) 1

@[simp]
theorem negCoordinateSum_apply (y : Fin n → ℤ) : negCoordinateSum n y = -(1 ⬝ᵥ y) :=
  (rfl)

/-- The $`\varepsilon_0\lor`-coordinate of the coroots of $`\operatorname{GSpin}_{2n}`, and the
$`\varepsilon_0`-coordinate of the roots of $`\operatorname{GSO}_{2n}`: minus half the coordinate
sum of the root $`\pm\varepsilon_i \pm \varepsilon_j`. -/
def halfNegCoordinateSum {n : ℕ} (x : TypeDRoot n) : ℤ :=
  -(∑ i, x.val i) / 2

theorem two_mul_halfNegCoordinateSum (x : TypeDRoot n) :
    2 * halfNegCoordinateSum x = negCoordinateSum n x.val := by
  obtain ⟨k, hk⟩ := even_sum_typeDRoot x
  rw [halfNegCoordinateSum, negCoordinateSum_apply, one_dotProduct, hk, ← two_mul, ← mul_neg,
    Int.mul_ediv_cancel_left _ two_ne_zero]

end GeneralSpin

open GeneralSpin

/-- The character $`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n}`, the Clifford norm $`\nu`. -/
def gspinEvenUpsilon : (Fin n → ℤ) × ℤ :=
  (1, 2)

@[simp]
theorem gspinEvenUpsilon_fst : (gspinEvenUpsilon n).1 = 1 :=
  (rfl)

@[simp]
theorem gspinEvenUpsilon_snd : (gspinEvenUpsilon n).2 = 2 :=
  (rfl)

/-- *The root datum of $`\operatorname{GSpin}_{2n}`* on $`X` = {lean}`(Fin n → ℤ) × ℤ`: the root
datum of $`\operatorname{SO}_{2n}` extended by the central cocharacter $`\varepsilon_0\lor`. Its
roots are $`\pm\varepsilon_i \pm \varepsilon_j` and its coroots are
$`\varepsilon_i\lor - \varepsilon_j\lor` and
$`\pm(\varepsilon_i\lor + \varepsilon_j\lor - \varepsilon_0\lor)`. -/
noncomputable def gspinEvenRootDatum :
    RootDatum (TypeDRoot n) ((Fin n → ℤ) × ℤ) ((Fin n → ℤ) × ℤ) :=
  (typeDClassicalRootDatum n).extendCoroot (negCoordinateSum n) halfNegCoordinateSum fun x => by
    rw [typeDClassicalRootDatum_coroot]
    exact two_mul_halfNegCoordinateSum n x

/-- *The root datum of $`\operatorname{GSO}_{2n}`* on $`X` = {lean}`(Fin n → ℤ) × ℤ`: the root datum
of $`\operatorname{SO}_{2n}` extended by the multiplier $`\varepsilon_0`. Its roots are
$`\varepsilon_i - \varepsilon_j` and $`\pm(\varepsilon_i + \varepsilon_j - \varepsilon_0)` and its
coroots are $`\pm\varepsilon_i\lor \pm \varepsilon_j\lor`. -/
noncomputable def gsoRootDatum : RootDatum (TypeDRoot n) ((Fin n → ℤ) × ℤ) ((Fin n → ℤ) × ℤ) :=
  (typeDClassicalRootDatum n).extendRoot (negCoordinateSum n) halfNegCoordinateSum fun x => by
    rw [typeDClassicalRootDatum_root]
    exact two_mul_halfNegCoordinateSum n x

/-- The roots of $`\operatorname{GSpin}_{2n}` are the roots $`\pm\varepsilon_i \pm \varepsilon_j` of
$`\operatorname{SO}_{2n}`, with $`\varepsilon_0`-coordinate zero. -/
@[simp]
theorem gspinEvenRootDatum_root (x : TypeDRoot n) :
    (gspinEvenRootDatum n).root x = (x.val, 0) := by
  rw [gspinEvenRootDatum, RootPairing.extendCoroot_root, typeDClassicalRootDatum_root]

/-- The coroots of $`\operatorname{GSpin}_{2n}` project to the coroots of $`\operatorname{SO}_{2n}`.
-/
@[simp]
theorem gspinEvenRootDatum_coroot (x : TypeDRoot n) :
    (gspinEvenRootDatum n).coroot x = (x.val, halfNegCoordinateSum x) := by
  rw [gspinEvenRootDatum, RootPairing.extendCoroot_coroot, typeDClassicalRootDatum_coroot]

@[simp]
theorem gsoRootDatum_root (x : TypeDRoot n) :
    (gsoRootDatum n).root x = (x.val, halfNegCoordinateSum x) := by
  rw [gsoRootDatum, RootPairing.extendRoot_root, typeDClassicalRootDatum_root]

@[simp]
theorem gsoRootDatum_coroot (x : TypeDRoot n) : (gsoRootDatum n).coroot x = (x.val, 0) := by
  rw [gsoRootDatum, RootPairing.extendRoot_coroot, typeDClassicalRootDatum_coroot]

/-- The pairing of $`\operatorname{GSpin}_{2n}`: the dot product on the first factors plus the
product of the $`\varepsilon_0`-coordinates. -/
@[simp]
theorem gspinEvenRootDatum_toLinearMap_apply (x y : (Fin n → ℤ) × ℤ) :
    (gspinEvenRootDatum n).toLinearMap x y = x.1 ⬝ᵥ y.1 + x.2 * y.2 := by
  rw [gspinEvenRootDatum, RootPairing.extendCoroot_toLinearMap, RootPairing.extendPairing_apply,
    typeDClassicalRootDatum_toLinearMap_apply]

/-- The pairing of $`\operatorname{GSO}_{2n}`: the dot product on the first factors plus the product
of the $`\varepsilon_0`-coordinates. -/
@[simp]
theorem gsoRootDatum_toLinearMap_apply (x y : (Fin n → ℤ) × ℤ) :
    (gsoRootDatum n).toLinearMap x y = x.1 ⬝ᵥ y.1 + x.2 * y.2 := by
  rw [gsoRootDatum, RootPairing.extendRoot_toLinearMap_apply,
    typeDClassicalRootDatum_toLinearMap_apply]

/-- *$`\operatorname{GSpin}_{2n}^\vee = \operatorname{GSO}_{2n}`*: the dual of the root datum of
$`\operatorname{GSpin}_{2n}` is the root datum of $`\operatorname{GSO}_{2n}`, with
$`\varepsilon_0\lor` dual to the multiplier $`\varepsilon_0`. -/
theorem flip_gspinEvenRootDatum : (gspinEvenRootDatum n).flip = gsoRootDatum n :=
  (RootPairing.flip_extendCoroot _ _ _ _).trans <| by
    rw [gsoRootDatum]
    congr 1
    exact flip_typeDClassicalRootDatum

/-- *$`\varepsilon_0\lor` is central in $`\operatorname{GSpin}_{2n}`*: it pairs to zero with every
root. -/
theorem gspinEvenRootDatum_toLinearMap_root_inr (x : TypeDRoot n) :
    (gspinEvenRootDatum n).toLinearMap ((gspinEvenRootDatum n).root x) (0, 1) = 0 :=
  RootPairing.extendCoroot_toLinearMap_root_inr _ _ _ _ x

/-- *The Clifford norm $`\Upsilon = 2\varepsilon_0 + \varepsilon_1 + \cdots + \varepsilon_n` of
$`\operatorname{GSpin}_{2n}`* pairs to zero with every coroot. -/
theorem gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coroot (x : TypeDRoot n) :
    (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) ((gspinEvenRootDatum n).coroot x) =
      0 :=
  RootPairing.extendCoroot_toLinearMap_coroot_of_eq_neg _ _ _ _ (fun y => by
    rw [typeDClassicalRootDatum_toLinearMap_apply, negCoordinateSum_apply, neg_neg]) x

/-- $`\Upsilon` pairs with $`\varepsilon_0\lor` to $`2`. -/
theorem gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_inr :
    (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) (0, 1) = 2 :=
  RootPairing.extendCoroot_toLinearMap_inr _ _ _ _ _

/-- $`\Upsilon` pairs with a cocharacter $`(y, m)` of $`\operatorname{GSpin}_{2n}` to
$`y_1 + \cdots + y_n + 2m`. -/
theorem gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon (x : (Fin n → ℤ) × ℤ) :
    (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) x = ∑ a, x.1 a + 2 * x.2 := by
  rw [gspinEvenRootDatum_toLinearMap_apply, gspinEvenUpsilon_fst, gspinEvenUpsilon_snd,
    one_dotProduct]

/-- On the first factor, the coreflections of $`\operatorname{GSpin}_{2n}` are those of
$`\operatorname{SO}_{2n}`.
-/
@[simp]
theorem gspinEvenRootDatum_coreflection_fst (x : TypeDRoot n) (y : (Fin n → ℤ) × ℤ) :
    ((gspinEvenRootDatum n).coreflection x y).1 =
      (typeDClassicalRootDatum n).coreflection x y.1 := by
  rw [gspinEvenRootDatum, RootPairing.extendCoroot_coreflection_fst]

/-- On the first factor, the reflections of $`\operatorname{GSO}_{2n}` are those of
$`\operatorname{SO}_{2n}`. -/
@[simp]
theorem gsoRootDatum_reflection_fst (x : TypeDRoot n) (y : (Fin n → ℤ) × ℤ) :
    ((gsoRootDatum n).reflection x y).1 =
      (typeDClassicalRootDatum n).reflection x y.1 := by
  rw [← flip_gspinEvenRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinEvenRootDatum_coreflection_fst, RootPairing.coreflection_eq_flip_reflection,
    flip_typeDClassicalRootDatum]

/-- The coreflections of $`\operatorname{GSpin}_{2n}` preserve the pairing with $`\Upsilon`, which
is orthogonal to the coroots. -/
theorem gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coreflection (x : TypeDRoot n)
    (y : (Fin n → ℤ) × ℤ) :
    (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n)
        ((gspinEvenRootDatum n).coreflection x y) =
      (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) y :=
  RootPairing.toLinearMap_coreflection_of_mem_corootKer
    (RootPairing.mem_corootKer.2 (gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coroot n)) x y

variable {n} (hn : 2 ≤ n)

/-- *The base of $`\operatorname{GSpin}_{2n}`*, for $`2 \le n`: simple roots
$`\varepsilon_i - \varepsilon_{i+1}` and $`\varepsilon_{n-1} + \varepsilon_n`, with simple coroots
$`\varepsilon_i\lor - \varepsilon_{i+1}\lor` and
$`\varepsilon_{n-1}\lor + \varepsilon_n\lor - \varepsilon_0\lor`. -/
noncomputable def gspinEvenBase : (gspinEvenRootDatum n).Base :=
  (typeDClassicalBase hn).extendCoroot _ _ _

/-- *The base of $`\operatorname{GSO}_{2n}`*, for $`2 \le n`: simple roots
$`\varepsilon_i - \varepsilon_{i+1}` and $`\varepsilon_{n-1} + \varepsilon_n - \varepsilon_0`. -/
noncomputable def gsoBase : (gsoRootDatum n).Base :=
  (typeDClassicalBase hn).extendRoot _ _ _

/-- The simple roots of $`\operatorname{GSpin}_{2n}` are the simple roots of type $`D_n`. -/
theorem mem_gspinEvenBase_support {x : TypeDRoot n} :
    x ∈ (gspinEvenBase hn).support ↔ ∃ i, typeDClassicalSimpleIndex hn i = x := by
  rw [gspinEvenBase, RootPairing.Base.extendCoroot_support]
  exact mem_typeDClassicalBase_support hn

/-- The simple roots of $`\operatorname{GSO}_{2n}` are the simple roots of type $`D_n`. -/
theorem mem_gsoBase_support {x : TypeDRoot n} :
    x ∈ (gsoBase hn).support ↔ ∃ i, typeDClassicalSimpleIndex hn i = x := by
  rw [gsoBase, RootPairing.Base.extendRoot_support]
  exact mem_typeDClassicalBase_support hn

/-- The coroot of the fork simple root $`\varepsilon_{n-1} + \varepsilon_n` of
$`\operatorname{GSpin}_{2n}`, at node $`0` in the numbering of {name}`CartanMatrix.D`, is
$`\varepsilon_{n-1}\lor + \varepsilon_n\lor - \varepsilon_0\lor`. -/
theorem gspinEvenRootDatum_coroot_typeDClassicalSimpleIndex_zero :
    (gspinEvenRootDatum n).coroot (typeDClassicalSimpleIndex hn ⟨0, by omega⟩) =
      (Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1, -1) := by
  rw [gspinEvenRootDatum_coroot, typeDClassicalSimpleIndex_val,
    typeDSimpleRoot_zero hn]
  congr 1
  rw [halfNegCoordinateSum, typeDClassicalSimpleIndex_val,
    typeDSimpleRoot_zero hn]
  simp [Finset.sum_add_distrib]

end Even

/-! ### Checks -/

/-- `GSpin₁` and `GSp₀` have no roots. -/
example : IsEmpty (GLSymplecticFin.RootSubgroupIndex 0) := inferInstance

/-- `GSpin₂` has no roots: there are no roots of type `D₁`. -/
example : IsEmpty (DynkinType.TypeDRoot 1) := inferInstance

/-- `GSpin₄` and `GSpin₆` have bases, of types `A₁ × A₁` and `A₃`, with two and three simple
roots. -/
example : (gspinEvenBase (n := 2) le_rfl).support.card = 2 ∧
    (gspinEvenBase (n := 3) (by norm_num)).support.card = 3 := by
  simp only [gspinEvenBase, RootPairing.Base.extendCoroot_support,
    DynkinType.card_typeDClassicalBase_support, and_self]

/-- In `GSp₄`, the coroot of the long root `2ε₁ - ε₀` is `ε₁∨`: it pairs to `0` with `ε₀` and to
`2` with `2ε₁ - ε₀`. -/
example :
    (gspRootDatum.{0} 2).toLinearMap (0, 1) ((gspRootDatum.{0} 2).coroot (.positiveLong 0)) = 0 ∧
      (gspRootDatum.{0} 2).toLinearMap ((gspRootDatum.{0} 2).root (.positiveLong 0))
        ((gspRootDatum.{0} 2).coroot (.positiveLong 0)) = 2 := by
  refine ⟨?_, (gspRootDatum.{0} 2).root_coroot_two _⟩
  simp [Symplectic.diagonalRootDatum_coroot_positiveLong]

end TauCeti
