/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Staircase
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Summand
public import TauCeti.Algebra.Matrix.Grading
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LowDimTopology.Bordered.Torus.Grading
import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of the type $`D` structures of knot complements

The type $`D` structure {name}`TauCeti.SimplifiedKnotComplex.typeD` of a knot complement with
framing $`n` is built from simplified arrow data of the shape of the knot Floer complex
$`\operatorname{CFK}^-(K)`: a vertically simplified basis $`\xi`, a horizontally simplified basis
$`\eta`, their arrows, the distinguished elements $`\xi_0` and $`\eta_0` and an integer $`\tau`.
This file grades it, in the sense of Lipshitz, Ozsváth and Thurston, by a set $`T` with an action of
the grading group
{forward_lean (ns := TauCeti.SimplifiedKnotComplex.Grading)}`G = StrandGradingGroup (Fin 4)` of the
torus algebra: every coefficient $`\delta^1 x \ni a \otimes y` satisfies
$`\operatorname{gr}(a) \cdot \operatorname{gr}(y) = \lambda^{-1} \cdot \operatorname{gr}(x)`, so
that $`\delta^1` is homogeneous of degree $`\lambda^{-1}`. The input is a choice of Maslov and
Alexander gradings of the two bases with the conventions of $`\operatorname{CFK}^-(K)`
({forward}`TauCeti.SimplifiedKnotComplex.Grading`): vertical arrows of length $`\mathcal{l}` lower
$`(M, A)` by $`(1, \mathcal{l})`, horizontal arrows of length $`\mathcal{l}` raise them by
$`(2\mathcal{l} - 1, \mathcal{l})`, $`\xi_0` has gradings $`(0, \tau)`, $`\eta_0` has gradings
$`(-2\tau, -\tau)`, and the change of basis between $`\xi` and $`\eta` preserves the gradings.

*The degrees.* A generator $`\xi a` of gradings $`(M, A)` has degree $`gr(M, A) \cdot t` for a base
point $`t \in T`, where
$`\operatorname{gr}(M, A) = \lambda^{M - A} (\lambda \operatorname{gr}(\rho_{23}))^{-A}` has Maslov
component $`M - 3A / 2` and boundary $`A([1] - [3])`
({forward}`TauCeti.SimplifiedKnotComplex.generatorGrading`,
{forward}`TauCeti.SimplifiedKnotComplex.generatorGrading_eq_lambda_zpow_mul_zpow`). The generators
of the chains of the arrows and of the unstable chain have the degrees forced by their arrows,
starting from $`\xi s`, $`\eta s` and $`\xi_0`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.typeDGrading`). The arrows at the far ends of the
chains of a vertical or horizontal arrow are then homogeneous exactly because of the changes of
$`(M, A)` along it: in $`G`,

$`\lambda \operatorname{gr}(\rho_{123}) (\lambda \operatorname{gr}(\rho_{23}))^{\ell-1} (\lambda \operatorname{gr}(\rho_1))^{-1} \operatorname{gr}(M, A) = \operatorname{gr}(M - 1, A - \ell)`
and
$`\lambda \operatorname{gr}(\rho_3) (\lambda \operatorname{gr}(\rho_{23}))^{\ell-1} \lambda \operatorname{gr}(\rho_2) \operatorname{gr}(M + 2\ell - 1, A + \ell) = \operatorname{gr}(M, A)`.

*The framing element.* The unstable chain from $`\xi_0` to $`\eta_0` closes a loop of arrows, which
is homogeneous only up to an element of $`G` fixing $`t`. In all three cases $`n < 2\tau`,
$`n = 2\tau` and $`n > 2\tau` this element is the same, the *framing element*

$`P_n = (-(n + 1) / 2, [0] + n [1] - [2] - n [3])`

({forward}`TauCeti.SimplifiedKnotComplex.framingGrading`), which depends on the framing $`n` but not
on $`\tau`. So when $`P_n \cdot t = t`, the type $`D` structure is graded by
$`\operatorname{typeDGrading}(n, t)`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.coeff_typeD_mem_homogeneousMatrices`). The
canonical choice is the set $`G / \langle P_n\rangle` of left cosets with the coset of $`1`, which
$`P_n` fixes ({forward}`TauCeti.SimplifiedKnotComplex.framingGrading_smul_coe_one`) and whose
stabilizer is exactly $`\langle P_n\rangle` ({name}`MulAction.stabilizer_quotient`): the grading set
of the knot complement is a set of cosets of a cyclic subgroup, as for the solid tori. At the
framings $`-(n + 1)` and $`0`, where the unknot complement is the chain
$`\operatorname{torusChainTypeD}(n)` and the structure $`\delta^1 x = \rho_{12} \otimes x`, the
framing element is the element of $`G` whose fixed points grade those solid-torus structures
({forward}`TauCeti.SimplifiedKnotComplex.framingGrading_neg_natCast_sub_one`,
{forward}`TauCeti.SimplifiedKnotComplex.framingGrading_zero`).

*The grading is faithful.* If the stabilizer of $`t` lies in $`\langle P_n\rangle`, the degrees of
two elements $`\xi a` and $`\xi b` differ by $`\lambda^k` exactly when $`A(a) = A(b)` and
$`M(a) = M(b) + k`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_typeDGrading_inl_eq_iff`): the
orbits of the powers of $`\lambda` separate the Alexander gradings, and within an orbit the exponent
of $`\lambda` is the relative Maslov grading. The proof reads the boundary of
$`\operatorname{gr}(\xi a)^{-1} \lambda^k \operatorname{gr}(\xi b) \in \langle P_n\rangle` at the
point $`0`, where only $`P_n` has a nonzero coefficient.

*Examples.* The unknot ({forward}`TauCeti.SimplifiedKnotComplex.unknotGrading`) and every staircase
({forward}`TauCeti.SimplifiedKnotComplex.staircaseGrading`), in particular the right-handed trefoil,
carry such gradings.

The change of basis preserves gradings, and so does its inverse
({forward}`TauCeti.SimplifiedKnotComplex.Grading.basisChange_inv_eq_zero`, by
{name}`Matrix.units_inv_apply_eq_zero_of_apply_eq_zero`); this is what makes the coefficients
written in the basis $`\xi` through the change of basis homogeneous. These are gradings of the
algebraic type $`D` structures: identifying them with the gradings of the type $`D` structures of
knot complements defined by holomorphic curves, and the orbits of $`\lambda` with $`\mathrm{Spin}^c`
structures, is not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex.Grading`: Maslov and Alexander gradings of simplified
  arrow data.
* {forward}`TauCeti.SimplifiedKnotComplex.generatorGrading`: the element $`\operatorname{gr}(M, A)`
  of the grading group.
* {forward}`TauCeti.SimplifiedKnotComplex.framingGrading`: the framing element $`P_n`.
* {forward}`TauCeti.SimplifiedKnotComplex.Grading.typeDGrading`: the degrees of the generators of
  the type $`D` structure with framing $`n`.
* {forward}`TauCeti.SimplifiedKnotComplex.unknotGrading`,
  {forward}`TauCeti.SimplifiedKnotComplex.staircaseGrading`: the gradings of the unknot and of the
  staircases.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.Grading.coeff_typeD_mem_homogeneousMatrices`: the type
  $`D` structure is graded by $`\operatorname{typeDGrading}(n, t)` whenever $`P_n \cdot t = t`.
* {forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_typeDGrading_inl_eq_iff`: the
  grading recovers the Maslov and Alexander gradings of the knot complex.
* {forward}`TauCeti.SimplifiedKnotComplex.framingGrading_neg_natCast_sub_one`,
  {forward}`TauCeti.SimplifiedKnotComplex.framingGrading_zero`: agreement with the gradings of the
  solid-torus structures.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by $`G`-sets), §3.3 (the grading of the algebra), Chapter 11 and Appendix A,
  Theorem A.11 (the type $`D` structures of knot complements).
* J. Hom, _Bordered Heegaard Floer homology and the tau-invariant of cable knots_, J. Topol. *7*
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4 (the conventions for the
  simplified bases and their gradings followed here).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra StrandDiagram StrandGradingGroup

namespace SimplifiedKnotComplex

/-- *The grading of a generator* of the knot complex of Maslov grading {lean}`M` and Alexander
grading {lean}`A`: the element of Maslov component $`M - 3A / 2` and boundary $`A([1] - [3])`, which
is $`\lambda^{M - A} (\lambda \operatorname{gr}(\rho_{23}))^{-A}`
({forward}`generatorGrading_eq_lambda_zpow_mul_zpow`). -/
def generatorGrading (M A : ℤ) : StrandGradingGroup (Fin 4) :=
  StrandGradingGroup.mk ((M : ℚ) - 3 * A / 2) (A • (Pi.single 1 1 - Pi.single 3 1))

/-- *The framing element* of the framing {lean}`n`: the element of Maslov component $`-(n + 1) / 2`
and boundary $`[0] + n[1] - [2] - n[3]`. The unstable chain of the type $`D` structure of a knot
complement with framing {lean}`n` is homogeneous exactly up to this element, whatever $`\tau` is. -/
def framingGrading (n : ℤ) : StrandGradingGroup (Fin 4) :=
  StrandGradingGroup.mk (-((n : ℚ) + 1) / 2)
    (Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1)

@[simp]
theorem generatorGrading_maslov (M A : ℤ) : (generatorGrading M A).maslov = M - 3 * A / 2 := by
  simp [generatorGrading]

@[simp]
theorem generatorGrading_boundary (M A : ℤ) :
    (generatorGrading M A).boundary = A • (Pi.single 1 1 - Pi.single 3 1) := by
  simp [generatorGrading]

@[simp]
theorem framingGrading_maslov (n : ℤ) : (framingGrading n).maslov = -((n : ℚ) + 1) / 2 := by
  simp [framingGrading]

@[simp]
theorem framingGrading_boundary (n : ℤ) :
    (framingGrading n).boundary =
      Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1 := by
  simp [framingGrading]

/-- *The canonical base point*: the framing element fixes the coset of $`1` in the set of left
cosets of the subgroup it generates, whose stabilizer is exactly that subgroup
({name}`MulAction.stabilizer_quotient`). -/
theorem framingGrading_smul_coe_one (n : ℤ) :
    framingGrading n • ((1 : StrandGradingGroup (Fin 4)) :
        StrandGradingGroup (Fin 4) ⧸ Subgroup.zpowers (framingGrading n)) =
      ((1 : StrandGradingGroup (Fin 4)) :
        StrandGradingGroup (Fin 4) ⧸ Subgroup.zpowers (framingGrading n)) :=
  MulAction.mem_stabilizer_iff.1
    ((MulAction.stabilizer_quotient _).ge (Subgroup.mem_zpowers _))

/-- The gradings of generators determine their Maslov and Alexander gradings. -/
@[simp]
theorem generatorGrading_inj {M A M' A' : ℤ} :
    generatorGrading M A = generatorGrading M' A' ↔ M = M' ∧ A = A' := by
  refine ⟨fun h ↦ ?_, fun ⟨hM, hA⟩ ↦ hM ▸ hA ▸ rfl⟩
  have hA : A = A' := by simpa using congrFun (congrArg StrandGradingGroup.boundary h) 1
  subst hA
  have hM := congrArg StrandGradingGroup.maslov h
  simp only [generatorGrading_maslov, sub_left_inj, Int.cast_inj] at hM
  exact ⟨hM, rfl⟩

/-- Multiplying by $`\lambda^k` shifts the Maslov grading by {lean}`k`. -/
theorem lambda_zpow_mul_generatorGrading (k M A : ℤ) :
    lambda ^ k * generatorGrading M A = generatorGrading (M + k) A := by
  rw [lambda_zpow_mul]
  ext <;> simp [generatorGrading]
  ring

/-- The generators of gradings $`(0, 0)` have trivial grading element. -/
@[simp]
theorem generatorGrading_zero_zero : generatorGrading 0 0 = 1 := by
  ext <;> simp

/-- The grading elements multiply by adding the gradings. -/
@[simp]
theorem generatorGrading_mul (M A M' A' : ℤ) :
    generatorGrading M A * generatorGrading M' A' = generatorGrading (M + M') (A + A') := by
  ext i
  · simp [linking_fin_four]
    ring
  · simp
    ring

/-- The inverse of a grading element negates the gradings. -/
@[simp]
theorem generatorGrading_inv (M A : ℤ) :
    (generatorGrading M A)⁻¹ = generatorGrading (-M) (-A) :=
  inv_eq_of_mul_eq_one_right (by
    rw [generatorGrading_mul, add_neg_cancel, add_neg_cancel, generatorGrading_zero_zero])

/-- The powers of a grading element multiply the gradings. -/
@[simp]
theorem generatorGrading_zpow (M A z : ℤ) :
    generatorGrading M A ^ z = generatorGrading (z * M) (z * A) := by
  ext i
  · simp [generatorGrading, linking_fin_four]
    ring
  · simp [generatorGrading, mul_smul]

/-- The powers of the framing element: $`P_n^j` has Maslov component $`-j(n + 1) / 2` and boundary
{lean}`j` times that of $`P_n`. -/
theorem framingGrading_zpow (n j : ℤ) :
    framingGrading n ^ j = StrandGradingGroup.mk (-(j * (n + 1)) / 2)
      (j • (Pi.single 0 1 + n • Pi.single 1 1 - Pi.single 2 1 - n • Pi.single 3 1)) := by
  ext i
  · simp [framingGrading, linking_fin_four]
    ring
  · simp [framingGrading]

/-- The powers of $`\lambda \operatorname{gr}(\rho_{23})` are grading elements:
$`(\lambda \operatorname{gr}(\rho_{23}))^z = \operatorname{gr}(-z, -z)`. -/
theorem lambda_mul_grading_one_three_zpow_eq_generatorGrading (z : ℤ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ z =
      generatorGrading (-z) (-z) := by
  -- `λ gr(ρ₂₃)` itself is `gr(-1, -1)`, whose powers are given by `generatorGrading_zpow`.
  have h : (lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading =
      generatorGrading (-1) (-1) := by
    rw [grading_single (by decide)]
    ext i
    · simp [generatorGrading]
      ring
    · fin_cases i <;> simp [generatorGrading]
  simp [h]

/-- *The grading of a generator* of Maslov grading {lean}`M` and Alexander grading {lean}`A` is
$`\lambda^{M - A} (\lambda \operatorname{gr}(\rho_{23}))^{-A}`. -/
theorem generatorGrading_eq_lambda_zpow_mul_zpow (M A : ℤ) :
    generatorGrading M A = lambda ^ (M - A) *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (-A) := by
  rw [lambda_mul_grading_one_three_zpow_eq_generatorGrading, lambda_zpow_mul_generatorGrading]
  simp

-- The far end of the chain of a vertical arrow of length `k + 1`.
private theorem vert_identity (k : ℕ) (M A : ℤ) :
    (single (0 : Fin 4) 3 (by decide)).grading *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹ * generatorGrading M A =
      lambda⁻¹ * generatorGrading (M - 1) (A - (k + 1)) := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [generatorGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading] <;> ring

-- The far end of the chain of a horizontal arrow of length `k + 1`.
private theorem horiz_identity (k : ℕ) (M A : ℤ) :
    (lambda * (single (2 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (1 : Fin 4) 2 (by decide)).grading) *
        generatorGrading (M + 2 * (k + 1) - 1) (A + (k + 1)) =
      generatorGrading M A := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [generatorGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading] <;> ring

-- The unstable chain closes up to the framing element below `2τ`.
private theorem neg_identity (k : ℕ) (n τ : ℤ) (h : (k : ℤ) + 1 = 2 * τ - n) :
    (lambda * (single (2 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹ * generatorGrading 0 τ =
      generatorGrading (-2 * τ) (-τ) * framingGrading n := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide)]
  have h' : (k : ℚ) = 2 * τ - n - 1 := by exact_mod_cast (by omega : (k : ℤ) = 2 * τ - n - 1)
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four, h']
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> omega

-- The unstable chain closes up to the framing element above `2τ`.
private theorem pos_identity (k : ℕ) (n τ : ℤ) (h : (k : ℤ) + 1 = n - 2 * τ) :
    (lambda * (single (0 : Fin 4) 3 (by decide)).grading) *
        ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (1 : Fin 4) 2 (by decide)).grading) *
        generatorGrading (-2 * τ) (-τ) * framingGrading n =
      generatorGrading 0 τ := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide)]
  have h' : (k : ℚ) = n - 2 * τ - 1 := by exact_mod_cast (by omega : (k : ℤ) = n - 2 * τ - 1)
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four, h']
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> omega

-- The arrow `ξ₀ → ρ₁₂ ⊗ η₀` at the framing `2τ` is homogeneous up to the framing element.
private theorem zero_identity (τ : ℤ) :
    (lambda : StrandGradingGroup (Fin 4)) * (single (0 : Fin 4) 2 (by decide)).grading *
        generatorGrading (-2 * τ) (-τ) * framingGrading (2 * τ) =
      generatorGrading 0 τ := by
  rw [grading_single (by decide)]
  ext i
  · simp [generatorGrading, framingGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [generatorGrading, framingGrading] <;> ring


/-- At the framing $`-(n + 1)` the framing element is
$`\operatorname{gr}(\rho_3) (\lambda \operatorname{gr}(\rho_{23}))^n \operatorname{gr}(\rho_1)^{-1}`,
whose fixed points grade the solid-torus chain $`\operatorname{torusChainTypeD}(n)`
({name}`TauCeti.StrandsAlgebra.coeff_torusChainTypeD_mem_homogeneousMatrices`), the type $`D`
structure of the unknot complement with this framing. -/
theorem framingGrading_neg_natCast_sub_one (n : ℕ) :
    framingGrading (-n - 1) = (single (2 : Fin 4) 3 (by decide)).grading *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
        (single (0 : Fin 4) 1 (by decide)).grading⁻¹ := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [framingGrading, linking_fin_four]
    ring
  · fin_cases i <;> simp [framingGrading]
    ring

/-- At the framing $`0` the framing element is $`(\lambda \operatorname{gr}(\rho_{12}))^{-1}`, whose
fixed points are those of $`\lambda \operatorname{gr}(\rho_{12})`, which grade the type $`D`
structure $`\delta^1 x = \rho_{12} \otimes x`
({name}`TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`) of the unknot
complement with this framing. -/
theorem framingGrading_zero :
    framingGrading 0 = (lambda * (single (0 : Fin 4) 2 (by decide)).grading)⁻¹ := by
  rw [grading_single (by decide)]
  ext i
  · simp [framingGrading, linking_fin_four]
    norm_num
  · fin_cases i <;> simp [framingGrading]

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G]
  (C : SimplifiedKnotComplex R G V H)
  {T : Type*} [MulAction (StrandGradingGroup (Fin 4)) T]

/-- *Maslov and Alexander gradings* of simplified arrow data, with the conventions of the knot Floer
complex $`\operatorname{CFK}^-(K)`: gradings $`(M, A)` of the vertically simplified basis $`\xi` and
$`(M', A')` of the horizontally simplified basis $`\eta`. A vertical arrow $`\xi s \to \xi t` of
length $`\mathcal{l}` lowers $`M` by one and $`A` by $`\mathcal{l}`; a horizontal arrow
$`\eta s \to \eta t` of length $`\mathcal{l}`, a term $`U^{\mathcal{l}} \eta t` of the differential
of $`\eta s`, raises $`A'` by $`\mathcal{l}` and $`M'` by $`2\mathcal{l} - 1`. The element $`\xi_0`
has gradings $`(0, \tau)` and $`\eta_0` has gradings $`(-2\tau, -\tau)`, and the change of basis
only relates elements of the same gradings. -/
structure Grading where
  /-- The Maslov grading of the vertically simplified basis $`\xi`. -/
  maslov : G → ℤ
  /-- The Alexander grading of the vertically simplified basis $`\xi`. -/
  alexander : G → ℤ
  /-- The Maslov grading of the horizontally simplified basis $`\eta`. -/
  horizMaslov : G → ℤ
  /-- The Alexander grading of the horizontally simplified basis $`\eta`. -/
  horizAlexander : G → ℤ
  /-- A vertical arrow lowers the Maslov grading by one. -/
  maslov_vertTarget (v : V) : maslov (C.vertTarget v) = maslov (C.vertSource v) - 1
  /-- A vertical arrow of length $`\mathcal{l}` lowers the Alexander grading by $`\mathcal{l}`. -/
  alexander_vertTarget (v : V) :
    alexander (C.vertTarget v) = alexander (C.vertSource v) - C.vertLength v
  /-- A horizontal arrow of length $`\mathcal{l}` raises the Maslov grading by $`2\mathcal{l} - 1`.
-/
  horizMaslov_horizTarget (h : H) :
    horizMaslov (C.horizTarget h) = horizMaslov (C.horizSource h) + 2 * C.horizLength h - 1
  /-- A horizontal arrow of length $`\mathcal{l}` raises the Alexander grading by $`\mathcal{l}`. -/
  horizAlexander_horizTarget (h : H) :
    horizAlexander (C.horizTarget h) = horizAlexander (C.horizSource h) + C.horizLength h
  /-- The element $`\xi_0` has Maslov grading $`0`. -/
  maslov_vertUnpaired : maslov C.vertUnpaired = 0
  /-- The element $`\xi_0` has Alexander grading $`\tau`. -/
  alexander_vertUnpaired : alexander C.vertUnpaired = C.tau
  /-- The element $`\eta_0` has Maslov grading $`-2\tau`. -/
  horizMaslov_horizUnpaired : horizMaslov C.horizUnpaired = -2 * C.tau
  /-- The element $`\eta_0` has Alexander grading $`-\tau`. -/
  horizAlexander_horizUnpaired : horizAlexander C.horizUnpaired = -C.tau
  /-- The change of basis only relates elements with the same gradings. -/
  basisChange_eq_zero (c b : G) :
    (horizMaslov c, horizAlexander c) ≠ (maslov b, alexander b) →
      (C.basisChange : Matrix G G R) c b = 0

namespace Grading

variable {C} (𝔤 : C.Grading)

/-- The inverse of the change of basis only relates elements with the same gradings. -/
theorem basisChange_inv_eq_zero (b c : G)
    (h : (𝔤.maslov b, 𝔤.alexander b) ≠ (𝔤.horizMaslov c, 𝔤.horizAlexander c)) :
    (↑C.basisChange⁻¹ : Matrix G G R) b c = 0 :=
  Matrix.units_inv_apply_eq_zero_of_apply_eq_zero 𝔤.basisChange_eq_zero h

/-- The grading of a generator of the type $`D` structure with framing {lean}`n` in a {lean}`G`-set
{lean}`T`, for a base point {lean}`t`: $`\xi a` has degree $`\operatorname{gr}(M(a), A(a)) \cdot t`
({name}`TauCeti.SimplifiedKnotComplex.generatorGrading`), the chains of the arrows and the unstable
chain have the degrees forced by their arrows, starting from $`\xi s`, $`\eta s` and $`\xi_0`. -/
def typeDGrading (n : ℤ) (t : T) : C.Gen n → T
  | .inl a => generatorGrading (𝔤.maslov a) (𝔤.alexander a) • t
  | .inr (.inl ⟨v, k⟩) =>
    (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (k : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
      generatorGrading (𝔤.maslov (C.vertSource v)) (𝔤.alexander (C.vertSource v)) • t
  | .inr (.inr (.inl ⟨h, k⟩)) =>
    ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (k : ℕ))⁻¹ * (lambda * (single (2 : Fin 4) 3 (by decide)).grading)⁻¹) •
      generatorGrading (𝔤.horizMaslov (C.horizSource h)) (𝔤.horizAlexander (C.horizSource h)) • t
  | .inr (.inr (.inr j)) =>
    (if n < 2 * C.tau then
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (j : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹
    else
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
        (j : ℕ))⁻¹ * (lambda * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹) •
      generatorGrading 0 C.tau • t

/-- The element $`\xi a` has degree $`gr(M a, A a) \cdot t`. -/
@[simp]
theorem typeDGrading_inl (n : ℤ) (t : T) (a : G) :
    𝔤.typeDGrading n t (.inl a) = generatorGrading (𝔤.maslov a) (𝔤.alexander a) • t :=
  (rfl)

/-- The generator $`\kappa_k` of the chain of a vertical arrow $`\xi s \to \xi t` has degree
$`(\lambda \operatorname{gr}(\rho_{23}))^k (\lambda \operatorname{gr}(\rho_1))^{-1} \operatorname{gr}(\xi s)`.
-/
@[simp]
theorem typeDGrading_vertChain (n : ℤ) (t : T) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.typeDGrading n t (.inr (.inl ⟨v, k⟩)) =
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (k : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
        generatorGrading (𝔤.maslov (C.vertSource v)) (𝔤.alexander (C.vertSource v)) • t :=
  (rfl)

/-- The generator $`\lambda_k` of the chain of a horizontal arrow $`\eta s \to \eta t` has degree
$`(\lambda \operatorname{gr}(\rho_{23}))^{-k} (\lambda \operatorname{gr}(\rho_3))^{-1} \operatorname{gr}(\eta s)`.
-/
@[simp]
theorem typeDGrading_horizChain (n : ℤ) (t : T) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.typeDGrading n t (.inr (.inr (.inl ⟨h, k⟩))) =
      ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (k : ℕ))⁻¹ * (lambda * (single (2 : Fin 4) 3 (by decide)).grading)⁻¹) •
        generatorGrading (𝔤.horizMaslov (C.horizSource h)) (𝔤.horizAlexander (C.horizSource h)) •
          t :=
  (rfl)

/-- Below the framing $`2\tau`, the generator $`\mu_j` of the unstable chain has degree
$`(\lambda \operatorname{gr}(\rho_{23}))^j (\lambda \operatorname{gr}(\rho_1))^{-1} \operatorname{gr}(\xi_0)`.
-/
theorem typeDGrading_unstableChain_of_lt {n : ℤ} (hn : n < 2 * C.tau) (t : T)
    (j : Fin (n - 2 * C.tau).natAbs) :
    𝔤.typeDGrading n t (.inr (.inr (.inr j))) =
      (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (j : ℕ) * (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹) •
        generatorGrading 0 C.tau • t := by
  simp [typeDGrading, hn]

/-- From the framing $`2\tau` on, the generator $`\mu_j` of the unstable chain has degree
$`(\lambda \operatorname{gr}(\rho_{23}))^{-j} (\lambda \operatorname{gr}(\rho_{123}))^{-1} \operatorname{gr}(\xi_0)`.
-/
theorem typeDGrading_unstableChain_of_le {n : ℤ} (hn : 2 * C.tau ≤ n) (t : T)
    (j : Fin (n - 2 * C.tau).natAbs) :
    𝔤.typeDGrading n t (.inr (.inr (.inr j))) =
      ((((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^
          (j : ℕ))⁻¹ * (lambda * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹) •
        generatorGrading 0 C.tau • t := by
  simp [typeDGrading, not_lt.2 hn]

/-- The grading of $`\xi_0`. -/
private theorem typeDGrading_vertUnpaired (n : ℤ) (t : T) :
    𝔤.typeDGrading n t (.inl C.vertUnpaired) = generatorGrading 0 C.tau • t := by
  rw [typeDGrading_inl, 𝔤.maslov_vertUnpaired, 𝔤.alexander_vertUnpaired]

/-- An element $`\xi b` related by the change of basis to $`\eta c` has the grading of $`\eta c`. -/
private theorem generatorGrading_of_basisChange_ne_zero {c b : G}
    (hcb : (C.basisChange : Matrix G G R) c b ≠ 0) :
    generatorGrading (𝔤.maslov b) (𝔤.alexander b) =
      generatorGrading (𝔤.horizMaslov c) (𝔤.horizAlexander c) := by
  obtain ⟨hM, hA⟩ := Prod.ext_iff.1 (not_imp_comm.1 (𝔤.basisChange_eq_zero c b) hcb)
  dsimp only at hM hA
  rw [← hM, ← hA]

/-- An element $`\xi b` related by the inverse change of basis to $`\eta c` has the grading of
$`\eta c`. -/
private theorem generatorGrading_of_basisChange_inv_ne_zero {b c : G}
    (hbc : (↑C.basisChange⁻¹ : Matrix G G R) b c ≠ 0) :
    generatorGrading (𝔤.maslov b) (𝔤.alexander b) =
      generatorGrading (𝔤.horizMaslov c) (𝔤.horizAlexander c) := by
  obtain ⟨hM, hA⟩ := Prod.ext_iff.1 (not_imp_comm.1 (𝔤.basisChange_inv_eq_zero b c) hbc)
  dsimp only at hM hA
  rw [hM, hA]

/-- *The grading recovers the Maslov and Alexander gradings.* In a {lean}`G`-set in which the
stabilizer of the base point {lean}`t` lies in the subgroup generated by the framing element, as for
the cosets of that subgroup, the degrees of two generators $`\xi a` and $`\xi b` of the knot complex
differ by $`\lambda^k` exactly when their Alexander gradings agree and their Maslov gradings differ
by {lean}`k`. -/
theorem lambda_zpow_smul_typeDGrading_inl_eq_iff {n : ℤ} {t : T}
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n)) (a b : G) (k : ℤ) :
    (lambda ^ k : StrandGradingGroup (Fin 4)) • 𝔤.typeDGrading n t (.inl b) =
        𝔤.typeDGrading n t (.inl a) ↔
      𝔤.maslov a = 𝔤.maslov b + k ∧ 𝔤.alexander a = 𝔤.alexander b := by
  rw [typeDGrading_inl, typeDGrading_inl, smul_smul, lambda_zpow_mul_generatorGrading]
  refine ⟨fun h ↦ ?_, fun ⟨hM, hA⟩ ↦ by rw [hM, hA]⟩
  -- `gr(ξ a)⁻¹ λᵏ gr(ξ b)` fixes `t`, so it is a power of the framing element; comparing the
  -- boundaries at the point `0`, where only the framing element has a nonzero coefficient, it is
  -- trivial.
  have hmem : (generatorGrading (𝔤.maslov a) (𝔤.alexander a))⁻¹ *
      generatorGrading (𝔤.maslov b + k) (𝔤.alexander b) ∈
        MulAction.stabilizer (StrandGradingGroup (Fin 4)) t := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (ht hmem)
  have h0 : j = 0 := by
    simpa using congrFun (congrArg StrandGradingGroup.boundary hj) 0
  rw [h0, zpow_zero, eq_comm, inv_mul_eq_one] at hj
  exact generatorGrading_inj.1 hj

section TypeD

variable [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

variable {n : ℤ} {t : T}

/-- The coefficient from {lean}`x` to {lean}`y` is homogeneous of degree $`\lambda^{-1}` for
$`\operatorname{typeDGrading}(n, t)`. -/
private abbrev CoeffMem (n : ℤ) (t : T) (x y : C.Gen n) : Prop :=
  (C.typeD n).coeff x y ∈ ⨆ g : {g : StrandGradingGroup (Fin 4) //
      g • 𝔤.typeDGrading n t y = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • 𝔤.typeDGrading n t x},
    matchedSummandGradedPart R genusOne.pair 1 g.val

/-- The arrow $`\xi_0 \to \rho_{12} \otimes \eta_0` at the framing $`2\tau`. -/
private theorem coeffMem_inl_inl (ht : framingGrading n • t = t) (a b : G) :
    𝔤.CoeffMem n t (.inl a) (.inl b) := by
  rw [CoeffMem, typeD_coeff_inl_inl]
  split_ifs with hab
  · obtain ⟨hn, rfl⟩ := hab
    refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    rw [typeDGrading_vertUnpaired, typeDGrading_inl, 𝔤.generatorGrading_of_basisChange_ne_zero hP,
      𝔤.horizMaslov_horizUnpaired, 𝔤.horizAlexander_horizUnpaired]
    conv_lhs => rw [← ht]
    simp only [smul_smul]
    congr 1
    rw [hn, ← zero_identity C.tau]
    group
  · exact zero_mem _

/-- The arrows $`\xi s \to \rho_1 \otimes \kappa_0` and
$`\xi t \to \rho_{123} \otimes \kappa_{\mathcal{l}-1}` into the chain of a vertical arrow. -/
private theorem coeffMem_inl_vertChain (a : G) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inl ⟨v, k⟩)) := by
  rw [CoeffMem, typeD_coeff_inl_vertChain]
  refine add_mem ?_ ?_ <;> split_ifs with hab
  · obtain ⟨rfl, hk⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    simp only [typeDGrading_vertChain, typeDGrading_inl, hk, pow_zero, one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _
  · obtain ⟨rfl, hk⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    simp only [typeDGrading_vertChain, typeDGrading_inl, smul_smul]
    rw [𝔤.maslov_vertTarget, 𝔤.alexander_vertTarget]
    congr 1
    have hℓ : (C.vertLength v : ℤ) = (k : ℕ) + 1 := by omega
    rw [hℓ, ← vert_identity]
    group
  · exact zero_mem _

/-- The arrow $`\xi a \to \rho_3 \otimes \lambda_0` into the chain of a horizontal arrow
$`\eta s \to \eta t`, for $`\xi a` related to $`\eta s` by the inverse change of basis. -/
private theorem coeffMem_inl_horizChain (a : G) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inr (.inl ⟨h, k⟩))) := by
  rw [CoeffMem, typeD_coeff_inl_horizChain]
  split_ifs with hk
  · refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    simp only [typeDGrading_horizChain, typeDGrading_inl, hk, pow_zero, inv_one, one_mul,
      smul_smul, 𝔤.generatorGrading_of_basisChange_inv_ne_zero hP]
    congr 1
    group
  · exact zero_mem _

/-- The arrows $`\xi_0 \to \rho_1 \otimes \mu_0` and $`\eta_0 \to \rho_3 \otimes \mu_{m-1}` into the
unstable chain below $`2\tau`, and $`\xi_0 \to \rho_{123} \otimes \mu_0` above. -/
private theorem coeffMem_inl_unstableChain (ht : framingGrading n • t = t) (a : G)
    (j' : Fin (n - 2 * C.tau).natAbs) :
    𝔤.CoeffMem n t (.inl a) (.inr (.inr (.inr j'))) := by
  rw [CoeffMem, typeD_coeff_inl_unstableChain]
  refine add_mem (add_mem ?_ ?_) ?_ <;> split_ifs with hab
  · obtain ⟨hn, rfl, hj⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_vertUnpaired, hj, pow_zero,
      one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _
  · obtain ⟨hn, hj⟩ := hab
    refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
    rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_inl,
      𝔤.generatorGrading_of_basisChange_inv_ne_zero hP, 𝔤.horizMaslov_horizUnpaired,
      𝔤.horizAlexander_horizUnpaired]
    conv_rhs => rw [← ht]
    simp only [smul_smul]
    congr 1
    rw [← mul_assoc, ← neg_identity j' n C.tau (by omega)]
    group
  · exact zero_mem _
  · obtain ⟨hn, rfl, hj⟩ := hab
    refine oneStrandChord_mem_iSup R _ ?_
    rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_vertUnpaired, hj, pow_zero,
      inv_one, one_mul, smul_smul]
    congr 1
    group
  · exact zero_mem _

/-- The arrows out of the chain of a vertical arrow, $`\kappa_{k+1} \to \rho_{23} \otimes \kappa_k`.
-/
private theorem coeffMem_vertChain (v : V) (k : Fin (C.vertLength v)) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inl ⟨v, k⟩)) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · simp
  · rw [typeD_coeff_vertChain_vertChain]
    split_ifs with hvk
    · obtain ⟨rfl, hk⟩ := hvk
      refine oneStrandChord_mem_iSup R _ ?_
      rw [typeDGrading_vertChain, typeDGrading_vertChain, hk, pow_succ']
      simp only [smul_smul, mul_assoc, inv_mul_cancel_left]
    · exact zero_mem _
  all_goals simp

/-- The arrows out of the chain of a horizontal arrow:
$`\lambda_k \to \rho_{23} \otimes \lambda_{k+1}`, and $`\lambda_{\ell-1} \to \rho_2 \otimes \eta t`,
for $`\xi b` related to $`\eta t` by the change of basis. -/
private theorem coeffMem_horizChain (h : H) (k : Fin (C.horizLength h)) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inr (.inl ⟨h, k⟩))) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · rw [typeD_coeff_horizChain_inl]
    split_ifs with hk
    · refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
      have hℓ : (C.horizLength h : ℤ) = (k : ℕ) + 1 := by omega
      rw [typeDGrading_horizChain, typeDGrading_inl, 𝔤.generatorGrading_of_basisChange_ne_zero hP,
        𝔤.horizMaslov_horizTarget, 𝔤.horizAlexander_horizTarget, hℓ, smul_smul, smul_smul,
        smul_smul]
      congr 1
      rw [← horiz_identity k (𝔤.horizMaslov (C.horizSource h))
        (𝔤.horizAlexander (C.horizSource h))]
      group
    · exact zero_mem _
  · simp
  · rw [typeD_coeff_horizChain_horizChain]
    split_ifs with hhk
    · obtain ⟨rfl, hk⟩ := hhk
      refine oneStrandChord_mem_iSup R _ ?_
      rw [typeDGrading_horizChain, typeDGrading_horizChain, hk, pow_succ]
      simp only [smul_smul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    · exact zero_mem _
  · simp

/-- The arrows out of the unstable chain: $`\mu_{j+1} \to \rho_{23} \otimes \mu_j` below $`2\tau`,
and $`\mu_j \to \rho_{23} \otimes \mu_{j+1}` and $`\mu_{m-1} \to \rho_2 \otimes \eta_0` above. -/
private theorem coeffMem_unstableChain (ht : framingGrading n • t = t)
    (j : Fin (n - 2 * C.tau).natAbs) (y : C.Gen n) :
    𝔤.CoeffMem n t (.inr (.inr (.inr j))) y := by
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> rw [CoeffMem]
  · rw [typeD_coeff_unstableChain_inl]
    split_ifs with hj
    · obtain ⟨hn, hj⟩ := hj
      refine smul_oneStrandChord_mem_iSup R _ _ fun hP ↦ ?_
      rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_inl,
        𝔤.generatorGrading_of_basisChange_ne_zero hP, 𝔤.horizMaslov_horizUnpaired,
        𝔤.horizAlexander_horizUnpaired]
      conv_lhs => rw [← ht]
      simp only [smul_smul]
      congr 1
      rw [← pos_identity j n C.tau (by omega)]
      group
    · exact zero_mem _
  · simp
  · simp
  · rw [typeD_coeff_unstableChain_unstableChain]
    split_ifs with hjj
    · refine oneStrandChord_mem_iSup R _ ?_
      rcases hjj with ⟨hn, hj⟩ | ⟨hn, hj⟩
      · rw [typeDGrading_unstableChain_of_lt _ hn, typeDGrading_unstableChain_of_lt _ hn, hj,
          pow_succ']
        simp only [smul_smul, mul_assoc, inv_mul_cancel_left]
      · rw [typeDGrading_unstableChain_of_le _ hn.le, typeDGrading_unstableChain_of_le _ hn.le,
          hj, pow_succ]
        simp only [smul_smul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    · exact zero_mem _

/-- *The type $`D` structure of a knot complement is graded.* For gradings of the arrow data and a
base point {lean}`t` fixed by the framing element $`P_n`, the type $`D` structure with framing
{lean}`n` is graded by $`\operatorname{typeDGrading}(n, t)`: its coefficients are homogeneous of
degree $`\lambda^{-1}`. -/
theorem coeff_typeD_mem_homogeneousMatrices (n : ℤ) {t : T} (ht : framingGrading n • t = t) :
    (C.typeD n).coeff ∈ homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
      (𝔤.typeDGrading n t) (𝔤.typeDGrading n t) lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · exact 𝔤.coeffMem_inl_inl ht a b
    · exact 𝔤.coeffMem_inl_vertChain a v' k'
    · exact 𝔤.coeffMem_inl_horizChain a h' k'
    · exact 𝔤.coeffMem_inl_unstableChain ht a j'
  · exact 𝔤.coeffMem_vertChain v k y
  · exact 𝔤.coeffMem_horizChain h k y
  · exact 𝔤.coeffMem_unstableChain ht j y

end TypeD

end Grading

/-! ### Examples -/

variable (R) in
/-- The gradings of the knot Floer complex of the unknot: its single generator has Maslov and
Alexander gradings $`0`. -/
def unknotGrading : (unknot R).Grading where
  maslov _ := 0
  alexander _ := 0
  horizMaslov _ := 0
  horizAlexander _ := 0
  maslov_vertTarget v := v.elim
  alexander_vertTarget v := v.elim
  horizMaslov_horizTarget h := h.elim
  horizAlexander_horizTarget h := h.elim
  maslov_vertUnpaired := rfl
  alexander_vertUnpaired := by simp
  horizMaslov_horizUnpaired := by simp
  horizAlexander_horizUnpaired := by simp
  basisChange_eq_zero c b h := absurd rfl h

/-- The generator of the unknot has Maslov grading $`0`. -/
@[simp]
theorem unknotGrading_maslov (u : Unit) : (unknotGrading R).maslov u = 0 :=
  (rfl)

/-- The generator of the unknot has Alexander grading $`0`. -/
@[simp]
theorem unknotGrading_alexander (u : Unit) : (unknotGrading R).alexander u = 0 :=
  (rfl)

/-- The generator of the unknot has horizontal Maslov grading $`0`. -/
@[simp]
theorem unknotGrading_horizMaslov (u : Unit) : (unknotGrading R).horizMaslov u = 0 :=
  (rfl)

/-- The generator of the unknot has horizontal Alexander grading $`0`. -/
@[simp]
theorem unknotGrading_horizAlexander (u : Unit) : (unknotGrading R).horizAlexander u = 0 :=
  (rfl)

section Staircase

variable {m : ℕ} (s : Fin m → ℕ+)

/-- The Maslov grading of $`x_j` in the staircase: $`-2 (s_0 + \cdots + s_{i-1})` for $`j = 2i`, and
$`-2 (s_0 + \cdots + s_i) + 1` for $`j = 2i + 1`. -/
private def staircaseMaslov (j : ℕ) : ℤ :=
  -2 * prefixSum ((j + 1) / 2) (fun l ↦ ((s l : ℕ) : ℤ)) + (j % 2 : ℕ)

/-- The Alexander grading of $`x_j` in the staircase: $`g` minus the lengths of the horizontal steps
$`s_0, \ldots, s_{\lceil j/2\rceil-1}` and of the vertical steps
$`s_{m-1}, \ldots, s_{m-\lfloor j/2\rfloor}` before it, for $`g = s_0 + \cdots + s_{m-1}`. -/
private def staircaseAlexander (j : ℕ) : ℤ :=
  ∑ i, ((s i : ℕ) : ℤ) - prefixSum ((j + 1) / 2) (fun l ↦ ((s l : ℕ) : ℤ)) -
    prefixSum (j / 2) (fun l ↦ ((s l.rev : ℕ) : ℤ))

/-- The Maslov grading of $`x_{2i}` in the staircase. -/
private theorem staircaseMaslov_two_mul (i : ℕ) :
    staircaseMaslov s (2 * i) = -2 * prefixSum i (fun l ↦ ((s l : ℕ) : ℤ)) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [staircaseMaslov, hdiv]

/-- The Maslov grading of $`x_{2i+1}` in the staircase. -/
private theorem staircaseMaslov_two_mul_add_one (i : ℕ) :
    staircaseMaslov s (2 * i + 1) = -2 * prefixSum (i + 1) (fun l ↦ ((s l : ℕ) : ℤ)) + 1 := by
  have hdiv : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  rw [staircaseMaslov, hdiv, hmod, Nat.cast_one]

/-- The Alexander grading of $`x_{2i}` in the staircase. -/
private theorem staircaseAlexander_two_mul (i : ℕ) :
    staircaseAlexander s (2 * i) = ∑ k, ((s k : ℕ) : ℤ) -
      prefixSum i (fun l ↦ ((s l : ℕ) : ℤ)) - prefixSum i (fun l ↦ ((s l.rev : ℕ) : ℤ)) := by
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [staircaseAlexander, hdiv]

/-- The Alexander grading of $`x_{2i+1}` in the staircase. -/
private theorem staircaseAlexander_two_mul_add_one (i : ℕ) :
    staircaseAlexander s (2 * i + 1) = ∑ k, ((s k : ℕ) : ℤ) -
      prefixSum (i + 1) (fun l ↦ ((s l : ℕ) : ℤ)) - prefixSum i (fun l ↦ ((s l.rev : ℕ) : ℤ)) := by
  have hdiv₁ : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have hdiv₂ : (2 * i + 1) / 2 = i := by omega
  rw [staircaseAlexander, hdiv₁, hdiv₂]

variable (R) in
/-- *The gradings of a staircase*: $`x_0` has gradings $`(0, g)`, each horizontal step
$`x_{2i+1} \to x_{2i}` of length $`s_i` and each vertical step $`x_{2i+1} \to x_{2i+2}` of length
$`s_{m-1-i}` change them as for a knot Floer complex, and $`x_{2m}` has gradings $`(-2g, -g)`, for
$`g = s_0 + \cdots + s_{m-1}`. For the step lengths of an L-space knot these are the gradings of its
knot Floer complex. -/
def staircaseGrading : (staircase R s).Grading where
  maslov j := staircaseMaslov s j
  alexander j := staircaseAlexander s j
  horizMaslov j := staircaseMaslov s j
  horizAlexander j := staircaseAlexander s j
  maslov_vertTarget i := by
    simp only [val_staircase_vertTarget, val_staircase_vertSource, ← mul_add_one,
      staircaseMaslov_two_mul, staircaseMaslov_two_mul_add_one]
    ring
  alexander_vertTarget i := by
    simp only [val_staircase_vertTarget, val_staircase_vertSource, staircase_vertLength,
      ← mul_add_one, staircaseAlexander_two_mul, staircaseAlexander_two_mul_add_one,
      prefixSum_succ i.isLt, Fin.eta]
    ring
  horizMaslov_horizTarget i := by
    simp only [val_staircase_horizTarget, val_staircase_horizSource, staircase_horizLength,
      staircaseMaslov_two_mul, staircaseMaslov_two_mul_add_one, prefixSum_succ i.isLt, Fin.eta]
    ring
  horizAlexander_horizTarget i := by
    simp only [val_staircase_horizTarget, val_staircase_horizSource, staircase_horizLength,
      staircaseAlexander_two_mul, staircaseAlexander_two_mul_add_one, prefixSum_succ i.isLt,
      Fin.eta]
    ring
  maslov_vertUnpaired := by simp [staircaseMaslov]
  alexander_vertUnpaired := by simp [staircaseAlexander]
  horizMaslov_horizUnpaired := by
    simp [staircase_horizUnpaired, staircaseMaslov_two_mul, prefixSum_of_le le_rfl]
  horizAlexander_horizUnpaired := by
    have hrev : ∑ l : Fin m, ((s l.rev : ℕ) : ℤ) = ∑ l, ((s l : ℕ) : ℤ) :=
      Equiv.sum_comp Fin.revPerm fun l ↦ ((s l : ℕ) : ℤ)
    simp only [staircase_horizUnpaired, Fin.val_last, staircase_tau, staircaseAlexander_two_mul,
      prefixSum_of_le le_rfl, hrev]
    ring
  basisChange_eq_zero c b h := by
    rw [staircase_basisChange, Units.val_one]
    exact Matrix.one_apply_ne fun hcb ↦ h (hcb ▸ rfl)

/-- The Maslov grading of $`x_{2i}` in a staircase is $`-2 (s_0 + \cdots + s_{i-1})`. -/
@[simp]
theorem staircaseGrading_maslov_two_mul (i : ℕ) (hi : 2 * i < 2 * m + 1) :
    (staircaseGrading R s).maslov ⟨2 * i, hi⟩ =
      -2 * ∑ l : Fin m with Fin.val l < i, ((s l : ℕ) : ℤ) :=
  (staircaseMaslov_two_mul s i).trans (by rw [prefixSum_def])

/-- The Maslov grading of $`x_{2i+1}` in a staircase is $`-2 (s_0 + \cdots + s_{i-1}) - (2s_i - 1)`.
-/
@[simp]
theorem staircaseGrading_maslov_two_mul_add_one (i : ℕ) (hi : 2 * i + 1 < 2 * m + 1) :
    (staircaseGrading R s).maslov ⟨2 * i + 1, hi⟩ =
      -2 * ∑ l : Fin m with Fin.val l < i, ((s l : ℕ) : ℤ) -
        (2 * ((s ⟨i, by omega⟩ : ℕ) : ℤ) - 1) :=
  (staircaseMaslov_two_mul_add_one s i).trans
    (by rw [prefixSum_succ (by omega), prefixSum_def]; ring)

/-- The Alexander grading of $`x_{2i}` in a staircase is $`g` minus the lengths of the {lean}`i`
horizontal steps $`s_0, \ldots, s_{i-1}` and of the {lean}`i` vertical steps
$`s_{m-1}, \ldots, s_{m-i}` before it, for $`g = s_0 + \cdots + s_{m-1}`. -/
@[simp]
theorem staircaseGrading_alexander_two_mul (i : ℕ) (hi : 2 * i < 2 * m + 1) :
    (staircaseGrading R s).alexander ⟨2 * i, hi⟩ =
      ∑ k, ((s k : ℕ) : ℤ) -
        ∑ l : Fin m with Fin.val l < i, (((s l : ℕ) : ℤ) + ((s l.rev : ℕ) : ℤ)) :=
  (staircaseAlexander_two_mul s i).trans
    (by rw [Finset.sum_add_distrib, prefixSum_def, prefixSum_def]; ring)

/-- The Alexander grading of $`x_{2i+1}` in a staircase is that of $`x_{2i}` minus $`s_i`. -/
@[simp]
theorem staircaseGrading_alexander_two_mul_add_one (i : ℕ) (hi : 2 * i + 1 < 2 * m + 1) :
    (staircaseGrading R s).alexander ⟨2 * i + 1, hi⟩ =
      ∑ k, ((s k : ℕ) : ℤ) -
        ∑ l : Fin m with Fin.val l < i, (((s l : ℕ) : ℤ) + ((s l.rev : ℕ) : ℤ)) -
          ((s ⟨i, by omega⟩ : ℕ) : ℤ) :=
  (staircaseAlexander_two_mul_add_one s i).trans (by
    rw [prefixSum_succ (by omega), Finset.sum_add_distrib, prefixSum_def, prefixSum_def]; ring)

/-- The horizontally simplified basis of a staircase is the vertically simplified one, with the
same Maslov gradings. -/
@[simp]
theorem staircaseGrading_horizMaslov (j : Fin (2 * m + 1)) :
    (staircaseGrading R s).horizMaslov j = (staircaseGrading R s).maslov j :=
  (rfl)

/-- The horizontally simplified basis of a staircase is the vertically simplified one, with the
same Alexander gradings. -/
@[simp]
theorem staircaseGrading_horizAlexander (j : Fin (2 * m + 1)) :
    (staircaseGrading R s).horizAlexander j = (staircaseGrading R s).alexander j :=
  (rfl)

end Staircase

end SimplifiedKnotComplex

end TauCeti
