/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
public import TauCeti.NumberTheory.HeckeRing.GL2.Delta0
public import TauCeti.NumberTheory.HeckeRing.GLn.OfIntMatrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.SlashActionRat

import Mathlib.Data.ZMod.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The monoid $`\Sigma_0(N)` of integral matrices

For a natural number $`N`, $`\Sigma_0(N)` is the submonoid of {lean}`Matrix (Fin 2) (Fin 2) ℤ` of
matrices {forward_lean}`!![a, b; c, d]` with $`ad - bc \ne 0`, $`N \mid c` and $`a` a unit modulo
$`N` (that is, $`\gcd(a, N) = 1`). It contains $`\Gamma_0(N)`, every {forward_lean}`!![1, b; 0, ℓ]`
with $`\mathcal{l} \ne 0`, and {forward_lean}`!![ℓ, 0; 0, 1]` exactly when $`\mathcal{l}` is coprime
to $`N`. For $`N = p` prime it is the monoid $`S_0(p)` of Pollack and Stevens.

$`\Sigma_0(N)` is the monoid that acts on the coefficients of modular symbols of level
$`\Gamma_0(N)` when Hecke operators are defined: the operators $`T_{\mathcal{l}}` for
$`\mathcal{l} \nmid N` and $`U_q` for $`q \mid N` are sums of slashes by matrices of $`\Sigma_0(N)`,
and $`\Sigma_0(p)` acts on spaces of $`p`-adic distributions with the weight-$`k` action. It differs
from the semigroup {forward_lean}`HeckeRing.GL2.Delta0 N` of the Hecke rings in two ways. Its
elements are integral matrices rather than elements of $`\operatorname{GL}_2(\mathbb{Q})`, so that
it can act on modules over rings in which $`\det` is not invertible. And it admits negative
determinants: the involution {forward_lean}`ι = !![-1, 0; 0, 1]`, which splits modular symbols into
their plus and minus parts, lies in $`\Sigma_0(N)` but not in $`\Delta_0(N)`. The two are related by
{forward}`HeckeRing.GL2.mem_Delta0_iff_exists_Sigma0`: $`\Delta_0(N)` is the image in
$`\operatorname{GL}_2(\mathbb{Q})` of the positive-determinant part of $`\Sigma_0(N)`.

## Main definitions

* {forward_lean}`HeckeRing.GL2.Sigma0 N`: the submonoid $`\Sigma_0(N)` of
  {lean}`Matrix (Fin 2) (Fin 2) ℤ`.
* {forward_lean}`HeckeRing.GL2.gamma0ToSigma0 N`: the inclusion (a monoid homomorphism from
  $`\Gamma_0(N)` to $`\Sigma_0(N)`).
* {forward_lean}`HeckeRing.GL2.Sigma0.toGL N`: the monoid map (a monoid homomorphism from
  $`\Sigma_0(N)` to $`\operatorname{GL}_2(\mathbb{Q})`), through which $`\Sigma_0(N)` acts on the
  cusps.
* {forward_lean}`HeckeRing.GL2.Sigma0.upperTri N p b`, {forward}`HeckeRing.GL2.Sigma0.scale`: the
  elements {forward_lean}`!![1, b; 0, p]` ($`b < p`) and {forward_lean}`!![p, 0; 0, 1]` ($`p > 0`
  coprime to $`N`) of the Hecke operators.
* {forward_lean}`HeckeRing.GL2.Sigma0.iota N`: the involution {forward_lean}`ι = !![-1, 0; 0, 1]`.

## Main results

* {forward}`HeckeRing.GL2.mem_Sigma0_iff`, {forward}`HeckeRing.GL2.mem_Sigma0_iff_gcd`: membership,
  with the upper-left condition as a unit of {forward_lean}`ZMod N` and as $`\gcd(a, N) = 1`.
* {forward}`HeckeRing.GL2.coe_mem_Sigma0_of_mem_Gamma0`: $`\Gamma_0(N) \subseteq \Sigma_0(N)`.
* {forward}`HeckeRing.GL2.upperTriangular_mem_Sigma0_iff`: membership of upper-triangular matrices,
  with the special cases {forward}`HeckeRing.GL2.one_upperTriangular_mem_Sigma0`,
  {forward}`HeckeRing.GL2.diagonal_mem_Sigma0_iff` and {forward}`HeckeRing.GL2.iota_mem_Sigma0` for
  the matrices of the Hecke operators and of the involution.
* {forward}`HeckeRing.GL2.Sigma0.coe_toGL`, {forward}`HeckeRing.GL2.Sigma0.toGL_injective`,
  {forward}`HeckeRing.GL2.Sigma0.toGL_gamma0ToSigma0`: the map to $`\operatorname{GL}_2(\mathbb{Q})`
  is the entrywise cast, is injective, and restricts to $`\operatorname{mapGL}(\mathbb{Q})` on
  $`\Gamma_0(N)`.
* {forward}`HeckeRing.GL2.Sigma0.toGL_upperTri`, {forward}`HeckeRing.GL2.Sigma0.toGL_scale`: the
  images of the elements {forward_lean}`!![1, b; 0, p]` and {forward_lean}`!![p, 0; 0, 1]` of
  $`\Sigma_0(N)` are the representatives
  {forward_lean (ns := HeckeRing.GL2.Sigma0)}`upperTriRep p b` and
  {forward_lean (ns := HeckeRing.GL2.Sigma0)}`scaleRep p` of the right cosets of the Hecke double
  cosets.
* {forward}`HeckeRing.GL2.Sigma0.upperTri_mul_upperTri`,
  {forward}`HeckeRing.GL2.Sigma0.commute_scale_scale`,
  {forward}`HeckeRing.GL2.Sigma0.exists_scale_mul_upperTri_eq`: the products of the elements of the
  Hecke operators. The products {forward_lean}`!![1, a; 0, p] * !![1, b; 0, q]` are the elements
  {forward_lean}`!![1, c; 0, p * q]`, the diagonal elements commute, and for $`p` coprime to $`q`
  conjugation by {forward_lean}`!![p, 0; 0, 1]` permutes the right cosets of $`\Gamma_0(N)` of the
  elements {forward_lean}`!![1, b; 0, q]`.
* {forward}`HeckeRing.GL2.Sigma0.iota_mul_iota`,
  {forward}`HeckeRing.GL2.Sigma0.coe_iota_mul_mul_iota`: $`\iota^2 = 1`, and conjugation by $`\iota`
  negates the off-diagonal entries; on $`\Gamma_0(N)` it is {name}`Matrix.SpecialLinearGroup.conjJ`
  ({forward}`HeckeRing.GL2.Sigma0.coe_iota_mul_gamma0ToSigma0_mul_iota`), so
  $`\iota(\gamma) = \operatorname{conjJ}(\gamma, \iota)`
  ({forward}`HeckeRing.GL2.Sigma0.iota_mul_gamma0ToSigma0`).
* {forward}`HeckeRing.GL2.Sigma0.toGL_iota`: the image of $`\iota` in
  $`\operatorname{GL}_2(\mathbb{Q})` is the rational reflection {name}`TauCeti.UpperHalfPlane.ratJ`,
  the lift of {name}`UpperHalfPlane.J` by which the slash of a form is its conjugate form, and so
  ({forward}`HeckeRing.GL2.Sigma0.toGL_iota_smul_infty`,
  {forward}`HeckeRing.GL2.Sigma0.toGL_iota_smul_coe`) $`\iota` fixes $`\infty` and acts on the
  rational cusps by $`x \mapsto -x`.
* {forward}`HeckeRing.GL2.Sigma0.commute_iota_scale`,
  {forward}`HeckeRing.GL2.Sigma0.exists_upperTri_mul_iota_eq`: $`\iota` commutes with
  {forward_lean}`!![p, 0; 0, 1]`, and {forward_lean}`!![1, b; 0, p] ι` lies in the right coset of
  $`\Gamma_0(N)` of $`\iota \begin{pmatrix}1 & -b \\ 0 & p\end{pmatrix}`, so conjugation by $`\iota`
  permutes the right cosets of the Hecke operators.
* {forward}`HeckeRing.GL2.Sigma0.toGL_mem_Delta0_iff`,
  {forward}`HeckeRing.GL2.mem_Delta0_iff_exists_Sigma0`: the comparison with $`\Delta_0(N)`.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and p-adic L-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1--42, §2.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn

open scoped MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ)

/-- *The monoid $`\Sigma_0(N)`*: integral matrices {forward_lean}`!![a, b; c, d]` of nonzero
determinant with $`N \mid c` and $`a` a unit modulo {lean}`N`. -/
def Sigma0 : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ IsUnit (A 0 0 : ZMod N)}
  one_mem' := ⟨by simp, by simp, by simp⟩
  mul_mem' {A B} := by
    rintro ⟨hA, hAN, hAu⟩ ⟨hB, hBN, hBu⟩
    refine ⟨by simpa [det_mul] using mul_ne_zero hA hB, ?_, ?_⟩
    · exact dvd_mul_apply_one_zero hAN hBN
    · rw [intCast_mul_apply_zero_zero hBN]
      exact hAu.mul hBu

variable {N}

/-- Membership in $`\Sigma_0(N)`, unfolded. -/
@[simp]
theorem mem_Sigma0_iff {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ Sigma0 N ↔ A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ IsUnit (A 0 0 : ZMod N) :=
  (Iff.rfl)

/-- Membership in $`\Sigma_0(N)` with the upper-left condition stated as $`\gcd(a, N) = 1`. -/
theorem mem_Sigma0_iff_gcd {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ Sigma0 N ↔ A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ Int.gcd (A 0 0) N = 1 := by
  rw [mem_Sigma0_iff, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]

/-- An element of $`\Sigma_0(N)` has nonzero determinant. -/
theorem det_ne_zero_of_mem_Sigma0 {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A ∈ Sigma0 N) :
    A.det ≠ 0 :=
  (mem_Sigma0_iff.mp hA).1

/-- *$`\Gamma_0(N) \subseteq \Sigma_0(N)`.* -/
theorem coe_mem_Sigma0_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈ Sigma0 N :=
  ⟨by simp, mem_Gamma0_iff_dvd.mp hγ, isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hγ⟩

variable (N) in
/-- The inclusion (a monoid homomorphism from $`\Gamma_0(N)` to $`\Sigma_0(N)`) of
{name}`HeckeRing.GL2.coe_mem_Sigma0_of_mem_Gamma0`, sending $`\gamma` to its underlying integral
matrix. -/
def gamma0ToSigma0 : Gamma0 N →* Sigma0 N where
  toFun γ := ⟨γ.val, coe_mem_Sigma0_of_mem_Gamma0 γ.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The matrix of the image of $`\gamma \in \Gamma_0(N)` in $`\Sigma_0(N)` is the matrix of
{lean}`γ`. -/
@[simp]
theorem coe_gamma0ToSigma0 (γ : Gamma0 N) :
    (gamma0ToSigma0 N γ : Matrix (Fin 2) (Fin 2) ℤ) = ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
  (rfl)

/-- The inclusion (a monoid homomorphism from $`\Gamma_0(N)` to $`\Sigma_0(N)`) is injective. -/
theorem gamma0ToSigma0_injective : Function.Injective (gamma0ToSigma0 N) := fun γ δ h ↦
  Subtype.ext <| Subtype.ext <| by
    simpa only [coe_gamma0ToSigma0] using congrArg Subtype.val h

/-- An upper-triangular integral matrix {lean}`!![a, b; 0, d]` lies in $`\Sigma_0(N)` exactly when
$`ad \ne 0` and {lean}`a` is coprime to {lean}`N`. -/
theorem upperTriangular_mem_Sigma0_iff {a b d : ℤ} :
    !![a, b; 0, d] ∈ Sigma0 N ↔ a * d ≠ 0 ∧ Int.gcd a N = 1 := by
  rw [mem_Sigma0_iff_gcd]
  simp

/-- The matrices {lean}`!![1, b; 0, ℓ]` with $`\mathcal{l} \ne 0`, which appear in the Hecke
operators $`T_{\mathcal{l}}` and $`U_{\mathcal{l}}`, lie in $`\Sigma_0(N)` for every {lean}`N`. -/
theorem one_upperTriangular_mem_Sigma0 (b : ℤ) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    !![1, b; 0, ℓ] ∈ Sigma0 N :=
  upperTriangular_mem_Sigma0_iff.mpr ⟨by simpa using hℓ, Int.gcd_one_left _⟩

/-- The diagonal matrix {lean}`!![ℓ, 0; 0, 1]` with $`\mathcal{l} \ne 0`, which appears in the Hecke
operator $`T_{\mathcal{l}}`, lies in $`\Sigma_0(N)` exactly when {lean}`ℓ` is coprime to {lean}`N`.
-/
theorem diagonal_mem_Sigma0_iff {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    !![ℓ, 0; 0, 1] ∈ Sigma0 N ↔ Int.gcd ℓ N = 1 := by
  rw [upperTriangular_mem_Sigma0_iff]
  simp [hℓ]

/-- The involution {forward_lean}`ι = !![-1, 0; 0, 1]` lies in $`\Sigma_0(N)` for every {lean}`N`.
-/
theorem iota_mem_Sigma0 : !![-1, 0; 0, 1] ∈ Sigma0 N :=
  upperTriangular_mem_Sigma0_iff.mpr ⟨by simp, by simp⟩

namespace Sigma0

variable (N) in
/-- *The map (a monoid homomorphism from $`\Sigma_0(N)` to $`\operatorname{GL}_2(\mathbb{Q})`)*,
sending an integral matrix of nonzero determinant to its entrywise cast. This is the restriction of
{lean}`HeckeRing.GLn.ofIntMatrix 2` to $`\Sigma_0(N)`, where it is multiplicative. -/
noncomputable def toGL : Sigma0 N →* GL (Fin 2) ℚ where
  toFun A := ofIntMatrix 2 A
  map_one' := ofIntMatrix_one
  map_mul' A B := ofIntMatrix_mul (det_ne_zero_of_mem_Sigma0 A.property)
      (det_ne_zero_of_mem_Sigma0 B.property)

/-- {lean}`Sigma0.toGL N` is {lean}`HeckeRing.GLn.ofIntMatrix 2` on the underlying matrix. -/
theorem toGL_apply (A : Sigma0 N) : toGL N A = ofIntMatrix 2 A :=
  (rfl)

/-- The matrix of {lean}`Sigma0.toGL N A` is the entrywise cast of {lean}`A`. -/
@[simp]
theorem coe_toGL (A : Sigma0 N) :
    (toGL N A : Matrix (Fin 2) (Fin 2) ℚ) = (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) :=
  coe_ofIntMatrix (det_ne_zero_of_mem_Sigma0 A.property)

/-- The map (a monoid homomorphism from $`\Sigma_0(N)` to $`\operatorname{GL}_2(\mathbb{Q})`) is
injective. -/
theorem toGL_injective : Function.Injective (toGL N) := fun A B h ↦
  Subtype.ext <| ofIntMatrix_injOn (det_ne_zero_of_mem_Sigma0 A.property)
    (det_ne_zero_of_mem_Sigma0 B.property) h

/-- On $`\Gamma_0(N)` the map (a monoid homomorphism from $`\Sigma_0(N)` to
$`\operatorname{GL}_2(\mathbb{Q})`) is the inclusion $`\operatorname{mapGL}(\mathbb{Q})` of
$`\operatorname{SL}_2(\mathbb{Z})`. -/
@[simp]
theorem toGL_gamma0ToSigma0 (γ : Gamma0 N) :
    toGL N (gamma0ToSigma0 N γ) = mapGL ℚ (γ : SL(2, ℤ)) := by
  rw [toGL_apply, coe_gamma0ToSigma0, ofIntMatrix_coe_SL]

variable (N) in
/-- The element {forward_lean}`!![1, b; 0, p]` of $`\Sigma_0(N)` for {lean}`b : Fin p`, whose image
in $`\operatorname{GL}_2(\mathbb{Q})` is the upper-triangular representative {lean}`upperTriRep p b`
({forward}`toGL_upperTri`). -/
def upperTri (p : ℕ) (b : Fin p) : Sigma0 N :=
  ⟨!![1, (b : ℤ); 0, (p : ℤ)], one_upperTriangular_mem_Sigma0 _ (by have := b.pos; omega)⟩

/-- The matrix of {lean}`upperTri N p b` is {forward_lean}`!![1, b; 0, p]`. -/
@[simp]
theorem coe_upperTri (p : ℕ) (b : Fin p) :
    (upperTri N p b : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (b : ℤ); 0, (p : ℤ)] :=
  (rfl)

/-- The image in $`\operatorname{GL}_2(\mathbb{Q})` of
$`\begin{pmatrix}1 & b \\ 0 & p\end{pmatrix} \in \Sigma_0(N)` is the upper-triangular representative
{lean}`upperTriRep p b`. -/
@[simp]
theorem toGL_upperTri (p : ℕ) (b : Fin p) : toGL N (upperTri N p b) = upperTriRep p b := by
  ext i j
  rw [coe_toGL, coe_upperTri, coe_upperTriRep]
  fin_cases i <;> fin_cases j <;> simp

variable (N) in
/-- The element {lean}`!![p, 0; 0, 1]` of $`\Sigma_0(N)` for {lean}`p` positive and coprime to
{lean}`N`, whose image in $`\operatorname{GL}_2(\mathbb{Q})` is the scaling representative
{lean}`scaleRep p` ({forward}`toGL_scale`). -/
def scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) : Sigma0 N :=
  ⟨!![(p : ℤ), 0; 0, 1], (diagonal_mem_Sigma0_iff (by omega)).mpr (by simpa using hpN)⟩

/-- The matrix of {lean}`scale N p hp hpN` is {lean}`!![p, 0; 0, 1]`. -/
@[simp]
theorem coe_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    (scale N p hp hpN : Matrix (Fin 2) (Fin 2) ℤ) = !![(p : ℤ), 0; 0, 1] :=
  (rfl)

/-- The image in $`\operatorname{GL}_2(\mathbb{Q})` of
$`\begin{pmatrix}p & 0 \\ 0 & 1\end{pmatrix} \in \Sigma_0(N)` is the scaling representative
{lean}`scaleRep p`. -/
@[simp]
theorem toGL_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    toGL N (scale N p hp hpN) = scaleRep p := by
  ext i j
  rw [coe_toGL, coe_scale, coe_scaleRep p hp]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Products of the elements of the Hecke operators -/

/-- {lean}`!![1, 0; 0, 1]` is the only element {lean}`upperTri N 1 b`. -/
@[simp]
theorem upperTri_one (b : Fin 1) : upperTri N 1 b = 1 :=
  Subtype.ext <| by simp [Fin.fin_one_eq_zero b, Matrix.one_fin_two]

/-- *{lean}`(!![1, (a : ℤ); 0, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (b : ℤ); 0, (q : ℤ)] =
  !![1, (b : ℤ) + (q : ℤ) * (a : ℤ); 0, (p : ℤ) * (q : ℤ)]`*:
the products of the elements of $`U_p` and of $`U_q` are the elements of $`U_{p q}`, each obtained
once, through the mixed-radix bijection {lean}`(finProdFinEquiv : Fin p × Fin q ≃ Fin (p * q))`,
$`(a, b) \mapsto b + q a`. -/
theorem upperTri_mul_upperTri (p q : ℕ) (a : Fin p) (b : Fin q) :
    upperTri N p a * upperTri N q b = upperTri N (p * q) (finProdFinEquiv (a, b)) :=
  toGL_injective <| by simp only [map_mul, toGL_upperTri, upperTriRep_mul_upperTriRep]

/-- The diagonal elements {lean}`!![p, 0; 0, 1]` and {lean}`!![q, 0; 0, 1]` of $`\Sigma_0(N)`
commute. -/
theorem commute_scale_scale (p q : ℕ) (hp : 0 < p) (hpN : p.Coprime N) (hq : 0 < q)
    (hqN : q.Coprime N) : Commute (scale N p hp hpN) (scale N q hq hqN) :=
  Subtype.ext <| by simp [mul_comm]

/-- *{lean}`(!![(p : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (b : ℤ); 0, (q : ℤ)]` and
$`\begin{pmatrix}1 & p b \bmod q \\ 0 & q\end{pmatrix}\begin{pmatrix}p & 0 \\ 0 & 1\end{pmatrix}`
lie in the same right coset of $`\Gamma_0(N)`*: the two matrices
{lean}`(!![(p : ℤ), (p : ℤ) * (b : ℤ); 0, (q : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ)` and
$`\begin{pmatrix}p & p b \bmod q \\ 0 & q\end{pmatrix}` differ by a power of
{forward_lean}`T = !![1, 1; 0, 1]` on the left. When {lean}`p` is coprime to {lean}`q`,
$`b \mapsto p b \bmod q` is a permutation of {lean}`Fin q`, so conjugation by {lean}`!![p, 0; 0, 1]`
permutes the right cosets of $`U_q`. -/
theorem exists_scale_mul_upperTri_eq (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) {q : ℕ}
    (b : Fin q) :
    ∃ γ : Gamma0 N, scale N p hp hpN * upperTri N q b =
      gamma0ToSigma0 N γ * (upperTri N q ⟨p * b % q, Nat.mod_lt _ b.pos⟩ * scale N p hp hpN) := by
  have hT : (ModularGroup.T ^ ((p * b / q : ℕ) : ℤ) : SL(2, ℤ)) ∈ Gamma0 N := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  refine ⟨⟨_, hT⟩, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_gamma0ToSigma0,
    ModularGroup.coe_T_zpow, coe_scale, coe_upperTri, coe_upperTri]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · -- The upper-right entry: `p b = (p b mod q) + (p b / q) q`.
    have h : ((p * b : ℕ) : ℤ) = ((p * b % q : ℕ) : ℤ) + ((p * b / q : ℕ) : ℤ) * q := by
      rw [mul_comm _ (q : ℤ)]
      exact_mod_cast (Nat.mod_add_div _ _).symm
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  · simp
  · simp

variable (N) in
/-- *The involution {forward_lean}`ι = !![-1, 0; 0, 1]`* as an element of $`\Sigma_0(N)`. It has
determinant $`-1` ({forward}`det_iota`) and square $`1` ({forward}`iota_mul_iota`), and conjugation
by it negates the off-diagonal entries ({forward}`coe_iota_mul_mul_iota`). -/
def iota : Sigma0 N :=
  ⟨!![-1, 0; 0, 1], iota_mem_Sigma0⟩

/-- The matrix of {lean}`iota N` is {lean}`!![-1, 0; 0, 1]`. -/
@[simp]
theorem coe_iota : (iota N : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] :=
  (rfl)

/-- $`\iota` has determinant $`-1`, so it does not come from $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem det_iota : (iota N : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  simp [det_fin_two_of]

/-- *$`\iota^2 = 1`.* -/
@[simp]
theorem iota_mul_iota : iota N * iota N = 1 :=
  Subtype.ext <| by simp [one_fin_two]

/-- *Conjugation by $`\iota` negates the off-diagonal entries*:
$`\iota A \iota = \begin{pmatrix}a & -b \\ -c & d\end{pmatrix}` for
{forward_lean}`A = !![a, b; c, d]`. -/
theorem coe_iota_mul_mul_iota (A : Sigma0 N) :
    ((iota N * A * iota N : Sigma0 N) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(A : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(A : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
        -(A : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1] := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_iota,
    eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)]
  simp

/-- On $`\Gamma_0(N)`, conjugation by $`\iota` is {name}`Matrix.SpecialLinearGroup.conjJ`,
conjugation by $`\operatorname{diag}(-1, 1)`. -/
theorem coe_iota_mul_gamma0ToSigma0_mul_iota (γ : Gamma0 N) :
    ((iota N * gamma0ToSigma0 N γ * iota N : Sigma0 N) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((conjJ (γ : SL(2, ℤ)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_iota_mul_mul_iota, coe_gamma0ToSigma0, coe_conjJ]

/-- *$`\iota(\gamma) = \operatorname{conjJ}(\gamma, \iota)`* for $`\gamma \in \Gamma_0(N)`:
conjugation by $`\iota` is {name}`Matrix.SpecialLinearGroup.conjJ` on $`\Gamma_0(N)`, and
$`\iota^2 = 1`. -/
theorem iota_mul_gamma0ToSigma0 (γ : Gamma0 N) :
    iota N * gamma0ToSigma0 N γ =
      gamma0ToSigma0 N ⟨conjJ (γ : SL(2, ℤ)), TauCeti.conjJ_mem_Gamma0 γ.property⟩ * iota N := by
  rw [← mul_one (iota N * _), ← iota_mul_iota (N := N), ← mul_assoc]
  congr 1
  exact Subtype.ext <| by rw [coe_iota_mul_gamma0ToSigma0_mul_iota, coe_gamma0ToSigma0]

/-- The image of $`\iota` in $`\operatorname{GL}_2(\mathbb{Q})` is the rational reflection
{name}`TauCeti.UpperHalfPlane.ratJ`, the lift of {name}`UpperHalfPlane.J`: so $`\iota` acts on
$`\mathbb{H}` by $`\tau \mapsto -\operatorname{conj}(\tau)`, and the slash by it is the conjugate
form ({name}`TauCeti.UpperHalfPlane.slash_ratJ_apply`). -/
theorem toGL_iota : toGL N (iota N) = TauCeti.UpperHalfPlane.ratJ :=
  TauCeti.UpperHalfPlane.eq_ratJ_iff.mpr <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- $`\iota` fixes the cusp $`\infty`. -/
@[simp]
theorem toGL_iota_smul_infty :
    toGL N (iota N) • (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
  rw [toGL_iota, TauCeti.UpperHalfPlane.ratJ_smul_infty]

/-- $`\iota` acts on the rational cusps by $`x \mapsto -x`. -/
@[simp]
theorem toGL_iota_smul_coe (x : ℚ) :
    toGL N (iota N) • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [toGL_iota, TauCeti.UpperHalfPlane.ratJ_smul_coe]

/-- $`\iota` commutes with the diagonal matrix {lean}`!![p, 0; 0, 1]`. -/
theorem commute_iota_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    Commute (iota N) (scale N p hp hpN) :=
  Subtype.ext <| by simp

/-- *{forward_lean}`!![1, b; 0, p] ι` and $`\iota \begin{pmatrix}1 & -b \\ 0 & p\end{pmatrix}` lie
in the same right coset of $`\Gamma_0(N)`*, where $`-b` is the negative of {lean}`b` modulo
{lean}`p`: the two matrices {forward_lean}`!![-1, b; 0, p]` and
$`\begin{pmatrix}-1 & -(-b \bmod p) \\ 0 & p\end{pmatrix}` differ by a power of
{forward_lean}`T = !![1, 1; 0, 1]` on the left. -/
theorem exists_upperTri_mul_iota_eq (p : ℕ) (b : Fin p) :
    ∃ γ : Gamma0 N,
      upperTri N p b * iota N = gamma0ToSigma0 N γ * (iota N * upperTri N p (-b)) := by
  have : NeZero p := ⟨fun hp ↦ (hp ▸ b).elim0⟩
  -- `b + (-b mod p)` is a multiple `p m` of `p`, since `b + (-b) = 0` in `Fin p`.
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ (b : ℕ) + ((-b : Fin p) : ℕ) := by
    have h := congrArg Fin.val (add_neg_cancel b)
    rw [Fin.val_add, Fin.val_zero] at h
    exact_mod_cast Nat.dvd_of_mod_eq_zero h
  have hT : (ModularGroup.T ^ m : SL(2, ℤ)) ∈ Gamma0 N := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  refine ⟨⟨_, hT⟩, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_gamma0ToSigma0,
    ModularGroup.coe_T_zpow, coe_iota, coe_upperTri, coe_upperTri]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · -- The upper-right entry: `b = -(-b mod p) + m p`.
    have h : ((b : ℕ) : ℤ) = -(((-b : Fin p) : ℕ) : ℤ) + m * p := by linear_combination hm
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  · simp
  · simp

/-- The image of $`\Sigma_0(N)` in $`\operatorname{GL}_2(\mathbb{Q})` has integer entries. -/
theorem toGL_mem_intEntries (A : Sigma0 N) : toGL N A ∈ intEntries 2 :=
  ofIntMatrix_mem_intEntries _

/-- The integral matrix of the image of $`A \in \Sigma_0(N)` in $`\operatorname{GL}_2(\mathbb{Q})`
is {lean}`A`. -/
@[simp]
theorem intMatrix_toGL (A : Sigma0 N) :
    intMatrix 2 ⟨toGL N A, toGL_mem_intEntries A⟩ = A :=
  intMatrix_ofIntMatrix (det_ne_zero_of_mem_Sigma0 A.property)

/-- The image of $`A \in \Sigma_0(N)` lies in $`\Delta_0(N)` exactly when $`\det A > 0`. -/
theorem toGL_mem_Delta0_iff (A : Sigma0 N) :
    toGL N A ∈ Delta0 N ↔ 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
  obtain ⟨-, hAN, hAu⟩ := A.property
  rw [mem_Delta0_iff, coe_toGL, ← Int.cast_det, Int.cast_pos]
  refine ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨A, rfl, h, hAN, hAu⟩⟩

end Sigma0

/-- *$`\Delta_0(N)` is the image of the positive-determinant part of $`\Sigma_0(N)`.* -/
theorem mem_Delta0_iff_exists_Sigma0 {g : GL (Fin 2) ℚ} :
    g ∈ Delta0 N ↔
      ∃ A : Sigma0 N, 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det ∧ Sigma0.toGL N A = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨A, hA, hAg⟩ ↦ hAg ▸ (Sigma0.toGL_mem_Delta0_iff A).mpr hA⟩
  obtain ⟨A, hgA, hdet, hAN, hAu⟩ := (mem_Delta0_iff N).mp hg
  have hdetA : 0 < A.det := by rwa [hgA, ← Int.cast_det, Int.cast_pos] at hdet
  exact ⟨⟨A, hdetA.ne', hAN, hAu⟩, hdetA, Units.ext <| by rw [Sigma0.coe_toGL, hgA]⟩

/-- {forward_lean}`ι = !![-1, 0; 0, 1]` has determinant $`-1`, so its image in
$`\operatorname{GL}_2(\mathbb{Q})` is not in $`\Delta_0(N)`: $`\Sigma_0(N)` is strictly larger than
the integral form of $`\Delta_0(N)`. -/
theorem toGL_iota_notMem_Delta0 : Sigma0.toGL N (Sigma0.iota N) ∉ Delta0 N := by
  rw [Sigma0.toGL_mem_Delta0_iff, Sigma0.det_iota]
  decide

end HeckeRing.GL2
