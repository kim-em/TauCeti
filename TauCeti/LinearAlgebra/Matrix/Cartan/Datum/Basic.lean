/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetrizable Cartan data on full lattices

A Cartan datum in the sense of Lusztig is the lattice-level input of a quantized enveloping algebra
$`U_v(A, X, Y)`: a weight lattice $`X` and a coweight lattice $`Y` in perfect duality, simple roots
$`\alpha_i \in X` and simple coroots $`h_i \in Y`, each family linearly independent, whose pairings
$`a_{ij} = \langle\alpha_j, h_i\rangle` form a generalized Cartan matrix, together with a chosen
positive symmetrizer $`d_i a_{ij} = d_j a_{ji}`.

Unlike a Mathlib {name}`RootPairing`, only the simple roots are recorded, and the matrix may be of
any symmetrizable type, finite, affine or indefinite. Unlike a realization of a Cartan matrix over a
field, $`Y` is the full coweight lattice: it is not replaced by the coroot lattice, and central and
isogeny directions of $`Y` (vectors annihilated by every root, or a lattice strictly between the
coroot lattice and its saturation) are part of the datum. The quantum group has a toral generator
$`K_y` for every $`y \in Y`, so these directions matter.

The perfect pairing is recorded as a bilinear map with {name}`LinearMap.IsPerfPair`, as for
{name (scope := "Mathlib.LinearAlgebra.Matrix.Cartan.Realisation")}`CartanMatrix.Realisation`. No
finiteness or freeness of $`X` and $`Y` is imposed: nothing below uses it, and the lattices of root
data are the case of free $`\mathbb{Z}`-modules of finite rank.

## Main definitions

* {forward_lean}`TauCeti.CartanDatum ι X Y`: a symmetrizable Cartan datum with index type
  $`\iota`, weight lattice $`X` and coweight lattice $`Y`.
* {forward}`TauCeti.CartanDatum.cartan`: its generalized Cartan matrix,
  $`\operatorname{cartan}(i, j) = \langle\alpha_j, h_i\rangle`.
* {forward}`TauCeti.CartanDatum.coreflection`: the simple reflection
  $`y \mapsto y - \langle\alpha_i, y\rangle h_i` of $`Y`, and
  {forward}`TauCeti.CartanDatum.reflection`: the simple reflection
  $`\lambda \mapsto \lambda - \langle\lambda, h_i\rangle \alpha_i` of $`X`, both Mathlib's
  {name}`Module.reflection`; {forward}`TauCeti.CartanDatum.rootLatticeReflection`: the simple
  reflection of the root lattice {forward_lean}`ι →₀ ℤ`.
* {forward}`TauCeti.CartanDatum.simpleTorus`: the toral direction $`d_i h_i \in Y`.
* {name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom`: a
  morphism of Cartan data, a linear map of coweight lattices carrying coroots to coroots and
  compatible with the roots, such as the one induced by a central isogeny.

## Main results

* {forward}`TauCeti.CartanDatum.cartan_eq_zero_iff`: the zero pattern of the Cartan matrix is
  symmetric.
* {forward}`TauCeti.CartanDatum.ne_of_cartan_ne_two`: an entry other than $`2` is off the diagonal.
* {forward}`TauCeti.CartanDatum.cartan_pair_cases_of_mul_lt_four`: the six pairs $`(a_{ij}, a_{ji})`
  with $`a_{ij} a_{ji} < 4`.
* {forward}`TauCeti.CartanDatum.pairing_reflection_coreflection`: the two reflections preserve the
  pairing.
* {forward}`TauCeti.CartanDatum.coreflection_simpleTorus`:
  $`s_i(d_j h_j) = d_j h_j - a_{ij} d_i h_i`, by symmetrizability.
* {forward}`TauCeti.CartanDatum.coxeterMatrixOfGeneralizedCartanMatrix_cartan_apply_eq_zero_iff`:
  the length of the braid relation between two distinct nodes, an entry of
  {name}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix`, is one of $`2, 3, 4, 6` exactly when their
  Cartan product $`a_{ij} a_{ji}` is at most $`3`.
* {name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom.weightMap`:
  the induced map of weight lattices, the transpose of a morphism, which carries roots to roots
  ({name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom.weightMap_root`).
* {name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom.cartan_eq`,
  {name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom.map_coreflection`
  and
  {name (scope := "TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom")}`TauCeti.CartanDatum.Hom.weightMap_reflection`:
  morphisms preserve the Cartan matrix and intertwine the reflections.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1 (Cartan data) and §2.2 (root data).
* V. G. Kac, _Infinite Dimensional Lie Algebras_, 3rd ed., Cambridge University Press, 1990,
  §1.1 and §2.1 (generalized Cartan matrices and symmetrizers).
-/

public section

namespace TauCeti

open Module

/-- A *symmetrizable Cartan datum* on full lattices: a perfect pairing
$`\langle-, -\rangle : X \times Y \to \mathbb{Z}`, linearly independent simple roots
$`\alpha_i \in X` and simple coroots $`h_i \in Y` such that the matrix
$`a_{ij} = \langle\alpha_j, h_i\rangle` is a generalized Cartan matrix ($`a_{ii} = 2`,
$`a_{ij} \le 0` for $`i \ne j`), and a positive symmetrizer $`d` with $`d_i a_{ij} = d_j a_{ji}`.
The symmetry of the zero pattern of the matrix follows from the symmetrizer
({forward}`TauCeti.CartanDatum.cartan_eq_zero_iff`). -/
structure CartanDatum (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  /-- The pairing $`\langle -, - \rangle` between weights and coweights. -/
  pairing : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ
  [isPerfPair_pairing : pairing.IsPerfPair]
  /-- The simple roots $`\alpha_i \in X`. -/
  root : ι → X
  /-- The simple coroots $`h_i \in Y`. -/
  coroot : ι → Y
  linearIndependent_root : LinearIndependent ℤ root
  linearIndependent_coroot : LinearIndependent ℤ coroot
  pairing_root_coroot_self (i : ι) : pairing (root i) (coroot i) = 2
  pairing_root_coroot_nonpos {i j : ι} (hij : i ≠ j) : pairing (root j) (coroot i) ≤ 0
  /-- The symmetrizer $`d_i`. -/
  symmetrizer : ι → ℕ
  symmetrizer_pos (i : ι) : 0 < symmetrizer i
  symmetrizer_mul_pairing (i j : ι) :
    (symmetrizer i : ℤ) * pairing (root j) (coroot i) = symmetrizer j * pairing (root i) (coroot j)

attribute [instance] CartanDatum.isPerfPair_pairing

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-! ### The Cartan matrix -/

/-- The generalized Cartan matrix of the datum, in the row convention
$`a_{ij} = \langle\alpha_j, h_i\rangle`. -/
def cartan : Matrix ι ι ℤ :=
  .of fun i j ↦ D.pairing (D.root j) (D.coroot i)

-- `(rfl)`, not `rfl`: the body of `cartan` is not exposed, and the parenthesised form keeps this
-- proof out of the exported definitional-equality check.
lemma cartan_apply (i j : ι) : D.cartan i j = D.pairing (D.root j) (D.coroot i) := (rfl)

@[simp]
lemma pairing_root_coroot (i j : ι) : D.pairing (D.root j) (D.coroot i) = D.cartan i j :=
  (D.cartan_apply i j).symm

@[simp]
lemma cartan_apply_self (i : ι) : D.cartan i i = 2 := by
  rw [cartan_apply, D.pairing_root_coroot_self]

/-- Adding the simple root $`\alpha_i` raises the pairing with $`h_i` by $`2`. -/
lemma pairing_add_root_coroot_self (x : X) (i : ι) :
    D.pairing (x + D.root i) (D.coroot i) = D.pairing x (D.coroot i) + 2 := by
  rw [map_add, LinearMap.add_apply, D.pairing_root_coroot_self]

/-- The pairing of $`x + n\alpha_i` with $`h_i` is $`\langle x, h_i\rangle + 2n`. -/
lemma pairing_add_nsmul_root_coroot_self (x : X) (i : ι) (n : ℕ) :
    D.pairing (x + n • D.root i) (D.coroot i) = D.pairing x (D.coroot i) + 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

/-- The pairing of $`x - n\alpha_i` with $`h_i` is $`\langle x, h_i\rangle - 2n`. -/
lemma pairing_sub_nsmul_root_coroot_self (x : X) (i : ι) (n : ℕ) :
    D.pairing (x - n • D.root i) (D.coroot i) = D.pairing x (D.coroot i) - 2 * n := by
  simp [D.pairing_root_coroot, mul_comm]

lemma cartan_nonpos {i j : ι} (hij : i ≠ j) : D.cartan i j ≤ 0 := by
  rw [cartan_apply]
  exact D.pairing_root_coroot_nonpos hij

lemma symmetrizer_mul_cartan (i j : ι) :
    (D.symmetrizer i : ℤ) * D.cartan i j = D.symmetrizer j * D.cartan j i := by
  simpa only [cartan_apply] using D.symmetrizer_mul_pairing i j

/-- The zero pattern of the Cartan matrix is symmetric: $`a_{ij} = 0 \leftrightarrow a_{ji} = 0`. -/
lemma cartan_eq_zero_iff (i j : ι) : D.cartan i j = 0 ↔ D.cartan j i = 0 := by
  have hi : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  have hj : (D.symmetrizer j : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos j).ne'
  have h := D.symmetrizer_mul_cartan i j
  constructor <;> intro h₀
  · rw [h₀, mul_zero, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hj
  · rw [h₀, mul_zero, mul_eq_zero] at h
    exact h.resolve_left hi

/-- The Cartan product $`a_{ij} a_{ji}` of two nodes is nonnegative. -/
lemma cartan_mul_cartan_nonneg (i j : ι) : 0 ≤ D.cartan i j * D.cartan j i := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos (D.cartan_nonpos hij) (D.cartan_nonpos hij.symm)

/-- An entry $`a_{ij} \ne 2` of the Cartan matrix is off the diagonal, since $`a_{ii} = 2`. -/
theorem ne_of_cartan_ne_two {i j : ι} (h : D.cartan i j ≠ 2) : i ≠ j := by
  rintro rfl; exact h (D.cartan_apply_self i)

/-- The pairs $`(a_{ij}, a_{ji})` of off-diagonal Cartan entries with $`a_{ij} a_{ji} < 4`: the
types $`A_1 \times A_1`, $`A_2`, $`B_2` (both ways round) and $`G_2` (both ways round). -/
theorem cartan_pair_cases_of_mul_lt_four {i j : ι} (h4 : D.cartan i j * D.cartan j i < 4) :
    (D.cartan i j = 0 ∧ D.cartan j i = 0) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -1) ∨
      (D.cartan i j = -2 ∧ D.cartan j i = -1) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -2) ∨
      (D.cartan i j = -3 ∧ D.cartan j i = -1) ∨ (D.cartan i j = -1 ∧ D.cartan j i = -3) := by
  have hij : i ≠ j := by rintro rfl; rw [D.cartan_apply_self] at h4; omega
  have hz := D.cartan_eq_zero_iff i j
  have h1 := D.cartan_nonpos hij
  have h2 := D.cartan_nonpos hij.symm
  generalize D.cartan i j = a at *
  generalize D.cartan j i = b at *
  by_cases ha : a = 0
  · exact Or.inl ⟨ha, hz.mp ha⟩
  have hb : b ≠ 0 := fun hb => ha (hz.mpr hb)
  have ha' : a ≤ -1 := by omega
  have hb' : b ≤ -1 := by omega
  have : -3 ≤ a := by nlinarith
  have : -3 ≤ b := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-! ### Simple reflections -/

/-- The simple reflection $`s_i y = y - \langle\alpha_i, y\rangle h_i` of the coweight lattice. -/
def coreflection (i : ι) : Y ≃ₗ[ℤ] Y :=
  Module.reflection (D.pairing_root_coroot_self i)

/-- The simple reflection $`s_i(\lambda) = \lambda - \langle\lambda, h_i\rangle \alpha_i` of the
weight lattice. -/
def reflection (i : ι) : X ≃ₗ[ℤ] X :=
  Module.reflection (f := D.pairing.flip (D.coroot i)) (x := D.root i) <| by
    rw [LinearMap.flip_apply, D.pairing_root_coroot_self]

lemma coreflection_apply (i : ι) (y : Y) :
    D.coreflection i y = y - D.pairing (D.root i) y • D.coroot i :=
  Module.reflection_apply _ _

lemma reflection_apply (i : ι) (x : X) :
    D.reflection i x = x - D.pairing x (D.coroot i) • D.root i :=
  Module.reflection_apply _ _

/-- The simple reflection of {lean}`Y` is Mathlib's {name}`Module.reflection` along $`h_i` for the
form $`\alpha_i`. -/
lemma coreflection_eq_reflection (i : ι) :
    D.coreflection i = Module.reflection (D.pairing_root_coroot_self i) :=
  (rfl)

/-- The simple reflection of {lean}`X` is Mathlib's {name}`Module.reflection` along $`\alpha_i` for
the form $`h_i`. -/
lemma reflection_eq_reflection (i : ι) :
    D.reflection i = Module.reflection (f := D.pairing.flip (D.coroot i)) (x := D.root i)
      (by rw [LinearMap.flip_apply, D.pairing_root_coroot_self]) :=
  (rfl)

lemma coreflection_coroot (i j : ι) :
    D.coreflection i (D.coroot j) = D.coroot j - D.cartan j i • D.coroot i := by
  rw [coreflection_apply, pairing_root_coroot]

lemma reflection_root (i j : ι) :
    D.reflection i (D.root j) = D.root j - D.cartan i j • D.root i := by
  rw [reflection_apply, pairing_root_coroot]

@[simp]
lemma coreflection_coroot_self (i : ι) : D.coreflection i (D.coroot i) = -D.coroot i :=
  Module.reflection_apply_self _

@[simp]
lemma reflection_root_self (i : ι) : D.reflection i (D.root i) = -D.root i :=
  Module.reflection_apply_self _

@[simp]
lemma coreflection_coreflection (i : ι) (y : Y) : D.coreflection i (D.coreflection i y) = y :=
  Module.involutive_reflection _ y

@[simp]
lemma reflection_reflection (i : ι) (x : X) : D.reflection i (D.reflection i x) = x :=
  Module.involutive_reflection _ x

@[simp]
lemma coreflection_symm (i : ι) : (D.coreflection i).symm = D.coreflection i :=
  Module.reflection_symm _

@[simp]
lemma reflection_symm (i : ι) : (D.reflection i).symm = D.reflection i :=
  Module.reflection_symm _

/-- A coweight annihilated by $`\alpha_i` is fixed by $`s_i`. -/
lemma coreflection_of_pairing_eq_zero {i : ι} {y : Y} (h : D.pairing (D.root i) y = 0) :
    D.coreflection i y = y := by
  rw [coreflection_apply, h, zero_smul, sub_zero]

/-- A weight annihilated by $`h_i` is fixed by $`s_i`. -/
lemma reflection_of_pairing_eq_zero {i : ι} {x : X} (h : D.pairing x (D.coroot i) = 0) :
    D.reflection i x = x := by
  rw [reflection_apply, h, zero_smul, sub_zero]

/-- The simple reflection $`s_i` of the root lattice {lean}`ι →₀ ℤ`:
$`s_i c = c - \langle c, h_i\rangle \varepsilon_i`, where
$`\langle\varepsilon_j, h_i\rangle = a_{ij}` and {forward_lean}`εᵢ = Finsupp.single i 1`. It is
Mathlib's {name}`Module.reflection`. -/
noncomputable def rootLatticeReflection (i : ι) : (ι →₀ ℤ) ≃ₗ[ℤ] (ι →₀ ℤ) :=
  Module.reflection (f := Finsupp.linearCombination ℤ (D.cartan i)) (x := Finsupp.single i 1)
    (by simp)

lemma rootLatticeReflection_apply (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i c =
      c - Finsupp.linearCombination ℤ (D.cartan i) c • Finsupp.single i 1 :=
  Module.reflection_apply c _

@[simp]
lemma rootLatticeReflection_single (i j : ι) :
    D.rootLatticeReflection i (Finsupp.single j 1) =
      Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1 := by
  simp [rootLatticeReflection_apply]

@[simp]
lemma rootLatticeReflection_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i (D.rootLatticeReflection i c) = c :=
  Module.involutive_reflection _ c

/-- The two simple reflections at a node are adjoint for the pairing. -/
lemma pairing_reflection (i : ι) (x : X) (y : Y) :
    D.pairing (D.reflection i x) y = D.pairing x (D.coreflection i y) := by
  simp only [reflection_apply, coreflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The simple reflections preserve the pairing:
$`\langle s_i\lambda, s_i y\rangle = \langle\lambda, y\rangle`. -/
@[simp]
lemma pairing_reflection_coreflection (i : ι) (x : X) (y : Y) :
    D.pairing (D.reflection i x) (D.coreflection i y) = D.pairing x y := by
  rw [pairing_reflection, coreflection_coreflection]

/-! ### Integral combinations of simple roots -/

/-- The pairing of an integral combination $`\Sigma_j c_j \alpha_j` of simple roots with the coroot
$`h_i` is $`\Sigma_j c_j a_{ij}`. -/
theorem pairing_linearCombination_root_coroot (c : ι →₀ ℤ) (i : ι) :
    D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) =
      Finsupp.linearCombination ℤ (fun j ↦ D.cartan i j) c := by
  rw [← LinearMap.flip_apply, Finsupp.apply_linearCombination]
  simp only [Function.comp_def, LinearMap.flip_apply, pairing_root_coroot]

/-- The simple reflection $`s_i` of {lean}`X` on an integral combination of the simple roots changes
the coefficient of $`\alpha_i` by $`-\Sigma_j c_j a_{ij}`. -/
theorem reflection_linearCombination_root (i : ι) (c : ι →₀ ℤ) :
    D.reflection i (Finsupp.linearCombination ℤ D.root c) =
      Finsupp.linearCombination ℤ D.root
        (c - Finsupp.linearCombination ℤ (fun j ↦ D.cartan i j) c • Finsupp.single i 1) := by
  rw [CartanDatum.reflection_apply, pairing_linearCombination_root_coroot, map_sub, map_zsmul,
    Finsupp.linearCombination_single, one_smul]

/-! ### Toral directions -/

/-- The toral direction $`d_i h_i \in Y`, whose toral generator is $`K_i = K_{d_i h_i}` in the
quantized enveloping algebra. -/
def simpleTorus (i : ι) : Y :=
  D.symmetrizer i • D.coroot i

lemma simpleTorus_def (i : ι) : D.simpleTorus i = D.symmetrizer i • D.coroot i := (rfl)

/-- $`\langle\alpha_i, d_j h_j\rangle = d_j a_{ji} = d_i a_{ij}`. -/
lemma pairing_root_simpleTorus (i j : ι) :
    D.pairing (D.root i) (D.simpleTorus j) = D.symmetrizer i * D.cartan i j := by
  rw [simpleTorus_def, map_nsmul, pairing_root_coroot, nsmul_eq_mul, D.symmetrizer_mul_cartan]

@[simp]
lemma pairing_root_simpleTorus_self (i : ι) :
    D.pairing (D.root i) (D.simpleTorus i) = 2 * D.symmetrizer i := by
  rw [pairing_root_simpleTorus, cartan_apply_self, mul_comm]

/-- The toral direction $`\kappa(\nu) = \Sigma \nu_i d_i h_i` of a positive degree {lean}`ν`. -/
noncomputable def degreeTorus (ν : ι →₀ ℕ) : Y :=
  Finsupp.linearCombination ℕ D.simpleTorus ν

lemma degreeTorus_def (ν : ι →₀ ℕ) :
    D.degreeTorus ν = Finsupp.linearCombination ℕ D.simpleTorus ν := (rfl)

@[simp]
lemma degreeTorus_zero : D.degreeTorus 0 = 0 :=
  map_zero _

@[simp]
lemma degreeTorus_add (μ ν : ι →₀ ℕ) : D.degreeTorus (μ + ν) = D.degreeTorus μ + D.degreeTorus ν :=
  map_add _ _ _

@[simp]
lemma degreeTorus_single (i : ι) (n : ℕ) :
    D.degreeTorus (Finsupp.single i n) = n • D.simpleTorus i :=
  Finsupp.linearCombination_single _ _ _

/-- The toral direction $`d_i h_i` has infinite order: $`n \mapsto n \cdot d_i h_i` is injective,
since $`\langle\alpha_i, n d_i h_i\rangle = 2 d_i n`. -/
lemma zsmul_simpleTorus_injective (i : ι) :
    Function.Injective fun n : ℤ => n • D.simpleTorus i := by
  intro m n h
  have h' := congrArg (D.pairing (D.root i)) h
  simp only [map_zsmul, pairing_root_simpleTorus_self, smul_eq_mul] at h'
  have : (2 * D.symmetrizer i : ℤ) ≠ 0 := by have := D.symmetrizer_pos i; positivity
  exact mul_right_cancel₀ this h'

/-- $`s_i(d_j h_j) = d_j h_j - a_{ij} (d_i h_i)`: by symmetrizability the reflections permute the
toral directions up to multiples of one another. -/
lemma coreflection_simpleTorus (i j : ι) :
    D.coreflection i (D.simpleTorus j) = D.simpleTorus j - D.cartan i j • D.simpleTorus i := by
  rw [coreflection_apply, pairing_root_simpleTorus, simpleTorus_def D i, smul_comm, ← natCast_zsmul,
    smul_smul]

@[simp]
lemma coreflection_simpleTorus_self (i : ι) :
    D.coreflection i (D.simpleTorus i) = -D.simpleTorus i := by
  rw [simpleTorus_def, map_nsmul, coreflection_coroot_self, smul_neg]

/-! ### Serre lengths -/

/-- The Serre exponent $`\operatorname{toNat}(1 - a_{ij})`: equal to $`1 - a_{ij} \ge 1` for
$`i \ne j` and $`0` on the diagonal $`a_{ii} = 2`. -/
def serreLength (i j : ι) : ℕ := (1 - D.cartan i j).toNat

lemma serreLength_def (i j : ι) : D.serreLength i j = (1 - D.cartan i j).toNat := (rfl)

@[simp] lemma serreLength_self (i : ι) : D.serreLength i i = 0 := by simp [serreLength_def]

lemma one_le_serreLength {i j : ι} (hij : i ≠ j) : 1 ≤ D.serreLength i j := by
  have := D.cartan_nonpos hij; rw [serreLength_def]; omega

lemma serreLength_ne_zero {i j : ι} (hij : i ≠ j) : D.serreLength i j ≠ 0 :=
  Nat.ne_of_gt (D.one_le_serreLength hij)

lemma natCast_serreLength {i j : ι} (hij : i ≠ j) :
    (D.serreLength i j : ℤ) = 1 - D.cartan i j := by
  have := D.cartan_nonpos hij; rw [serreLength_def]; omega

/-- For $`i \ne j`, {forward_lean}`n = (-aᵢⱼ).toNat` satisfies $`(n : \mathbb{Z}) = -a_{ij}`. -/
lemma natCast_toNat_neg_cartan {i j : ι} (hij : i ≠ j) :
    ((-D.cartan i j).toNat : ℤ) = -D.cartan i j :=
  Int.toNat_of_nonneg (neg_nonneg.mpr (D.cartan_nonpos hij))

/-- For $`i \ne j`, the Serre length is $`-a_{ij} + 1`. -/
lemma serreLength_eq_toNat_add_one {i j : ι} (hij : i ≠ j) :
    D.serreLength i j = (-D.cartan i j).toNat + 1 := by
  have := D.natCast_serreLength hij; have := D.natCast_toNat_neg_cartan hij; omega

lemma serreLength_of_cartan_eq_zero {i j : ι} (h : D.cartan i j = 0) : D.serreLength i j = 1 := by
  simp [serreLength_def, h]

/-! ### Braid lengths -/

variable [DecidableEq ι]

/-- The length of the braid relation between two distinct nodes, the entry of the Coxeter matrix
{name}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` of the Cartan matrix, is one of $`2, 3, 4, 6`
exactly when their Cartan product $`a_{ij} a_{ji}` is at most $`3`, and $`0`, an infinite order,
otherwise. For two distinct nodes the Cartan product $`4` means an affine pair such as $`A_1^1`,
where no braid relation holds. -/
lemma coxeterMatrixOfGeneralizedCartanMatrix_cartan_apply_eq_zero_iff {i j : ι} (hij : i ≠ j) :
    coxeterMatrixOfGeneralizedCartanMatrix D.cartan i j = 0 ↔
      3 < D.cartan i j * D.cartan j i := by
  refine ⟨fun h ↦ not_le.mp fun hle ↦ ?_, fun h ↦
    coxeterMatrixOfGeneralizedCartanMatrix_apply_of_four_le _ hij (by omega)⟩
  have hmem := mem_zero_one_two_three_iff.mpr ⟨D.cartan_mul_cartan_nonneg i j, by omega⟩
  have := two_le_coxeterOrder hmem
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four _ hij (by omega)] at h
  omega

end CartanDatum

end TauCeti
