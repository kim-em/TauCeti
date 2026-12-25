/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# $`U_q` on the image of the two degeneracy maps

Let $`q` be a prime and let $`M`, $`N` be levels with $`q \cdot M \mid N`. The two degeneracy maps
from level $`M` to level $`N` combine into the map

$`\delta (f, g) = V_1 f + q^{k - 1} \cdot V_q g`

({forward}`TauCeti.CuspForm.degeneracyPair`); the factor $`q^{k - 1}` makes the second component the
slash by $`\operatorname{diag}(q, 1)`. At level $`N` the Hecke operator at $`q` is $`U_q`, and on
the image of $`\delta` it is given by a matrix of level-$`M` operators:

$`U_q (\delta (f, g)) = \delta (T_q f + q^{k - 1} \cdot g, -\langle q\rangle f)`

({forward}`HeckeRing.GL2.heckeTCuspNat_degeneracyPair`). For a form $`f` with $`T_q f = t \cdot f`
and $`\langle q\rangle f = e \cdot f`, the operator $`U_q` therefore preserves the image of the
plane $`\{(x f, y f)\}` and acts on the coordinates $`(x, y)` through the matrix

{forward_lean}`TauCeti.degeneracyHeckeMatrix t (q ^ (k - 1)) e = !![t, q ^ (k - 1); -e, 0]`,

whose characteristic polynomial is the Hecke polynomial $`X^2 - t X + e q^{k - 1}`. The first
coordinate vector goes to $`(t, -e)` and the second to $`(q^{k - 1}, 0)`. In weight two with trivial
character the matrix is Ribet's $`\begin{pmatrix} T_q & q \\ -1 & 0 \end{pmatrix}`; on contravariant
objects, such as the torus character groups in Ribet's argument, one uses its transpose
({forward}`TauCeti.transpose_degeneracyHeckeMatrix`).

The matrix identities hold over any commutative ring. Level raising at $`q` uses the operator
$`\eta = U_q^2 - s` with $`s = q^{k - 2} e`, so that $`q s` is the determinant $`e q^{k - 1}` of the
matrix. On the plane its determinant is $`s ((q + 1)^2 s - t^2)`
({forward}`TauCeti.det_degeneracyHeckeMatrix_sq_sub_smul_one_of_mul_eq`). In weight two with trivial
character $`\eta = U^2 - 1` factors as {forward_lean}`!![-1, t; 0, -1] * !![q + 1, t; t, q + 1]`
({forward}`TauCeti.degeneracyHeckeMatrix_sq_sub_one`); in Ribet's argument the second factor is the
matrix of the degeneracy maps of Jacobians followed by their adjoints, the norm maps.

The determinant of $`\eta` detects Diamond's level-raising condition. A $`2 \times 2` matrix $`A`
over a field, of determinant $`q s` with $`q \ne 0`, has characteristic polynomial
$`(X - a) (X - q a)` for some $`a` exactly when {tactic}`trace A ^ 2 = (q + 1) ^ 2 s` and $`s` is a
square
({name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo")}`Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two`).
The determinant formula above holds for every $`2 \times 2` matrix of determinant $`q s`
({name}`Matrix.det_sq_sub_smul_one_fin_two_of_det_eq`), so for $`s \ne 0` the first condition is the
singularity of $`A^2 - s \cdot 1`, or equally of $`\eta` on the plane when $`U` has the trace and
determinant of $`A`
({name}`Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_sq_sub_smul_one_eq_zero_fin_two`);
the square condition is automatic over an algebraically closed field and, unless $`q = -1`, follows
from the first. For $`A` the residual Frobenius at $`q` of an eigenform of weight $`k` and character
$`\varepsilon`, the condition reads $`a_q^2 = \varepsilon(q) q^{k - 2} (q + 1)^2` in the residue
field.

## Main definitions

* {forward_lean}`TauCeti.degeneracyHeckeMatrix t c e`: the matrix {forward_lean}`!![t, c; -e, 0]`.
* {forward}`TauCeti.CuspForm.degeneracyPair` applied to $`k` and $`h`: the map
  $`\delta (f, g) = V_1 f + q^{k - 1} \cdot V_q g` from pairs of forms of level $`M` to forms of
  level $`N`, for $`h : q \cdot M \mid N`.

## Main results

* {forward}`HeckeRing.GL2.heckeTCuspNat_degeneracyPair`:
  $`U_q \delta (f, g) = \delta (T_q f + q^{k - 1} g, -\langle q\rangle f)`.
* {forward}`HeckeRing.GL2.heckeTCuspNat_degeneracyPair_smul`,
  {forward}`HeckeRing.GL2.heckeTCuspNat_pow_degeneracyPair_smul`: on the plane of a $`T_q`- and
  $`\langle q\rangle`-eigenform, $`U_q` and its powers act through
  {forward (full := TauCeti.degeneracyHeckeMatrix)}`degeneracyHeckeMatrix` and its powers.
* {forward}`HeckeRing.GL2.heckeTCuspNat_sq_sub_smul_one_degeneracyPair_smul`: the operator
  $`U_q^2 - s` acts on that plane through
  {forward_lean}`TauCeti.degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ 2 - (s : ℂ) • 1`.
* {forward}`TauCeti.det_degeneracyHeckeMatrix_sq_sub_smul_one`: the determinant of
  {forward_lean (ns := TauCeti)}`degeneracyHeckeMatrix (t : ℂ) c e ^ 2 - (s : ℂ) • 1` is
  $`(c e + s)^2 - s t^2`.
* {forward}`TauCeti.degeneracyHeckeMatrix_sq_sub_one`: Ribet's factorization of $`\eta` in weight
  two.

## References

* K. A. Ribet, _Report on mod ℓ representations of Gal(Q-bar/Q)_, in _Motives_ (Seattle, 1991),
  Proc. Sympos. Pure Math. 55, Part 2, Amer. Math. Soc., 1994, §5 (Theorem 5.1 and its proof)
  and §6 (Theorem 6.1), {url}`https://math.berkeley.edu/~ribet/Articles/motives.pdf`.
* F. Diamond, _Congruence primes for cusp forms of weight $`k \ge 2`_, Astérisque 196–197 (1991),
  205–213.
-/

public section

open Matrix Matrix.SpecialLinearGroup Polynomial UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

section HeckeMatrix

variable {R : Type*}

/-- The matrix {lean}`!![t, c; -e, 0]` through which $`U_q` acts on the image of the two degeneracy
maps: with {lean}`t` the eigenvalue of $`T_q`, $`c = q^{k - 1}` and {lean}`e` the eigenvalue of
$`\langle q\rangle`, it sends the first coordinate vector to $`(t, -e)` and the second to $`(c, 0)`.
Its characteristic polynomial is the Hecke polynomial $`X^2 - t X + c e`. -/
def degeneracyHeckeMatrix [Zero R] [Neg R] (t c e : R) : Matrix (Fin 2) (Fin 2) R :=
  !![t, c; -e, 0]

theorem degeneracyHeckeMatrix_def [Zero R] [Neg R] (t c e : R) :
    degeneracyHeckeMatrix t c e = !![t, c; -e, 0] :=
  (rfl)

section Entries

variable [Zero R] [Neg R] (t c e : R)

@[simp]
theorem degeneracyHeckeMatrix_apply_zero_zero : degeneracyHeckeMatrix t c e 0 0 = t :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_zero_one : degeneracyHeckeMatrix t c e 0 1 = c :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_one_zero : degeneracyHeckeMatrix t c e 1 0 = -e :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_one_one : degeneracyHeckeMatrix t c e 1 1 = 0 :=
  (rfl)

end Entries

variable [CommRing R] (t c e : R)

/-- {forward_lean}`U = !![t, c; -e, 0]` sends the first coordinate vector to $`(t, -e)` and the
second to $`(c, 0)`. -/
theorem degeneracyHeckeMatrix_mulVec (v : Fin 2 → R) :
    degeneracyHeckeMatrix t c e *ᵥ v = ![t * v 0 + c * v 1, -(e * v 0)] := by
  ext i
  fin_cases i <;> simp [degeneracyHeckeMatrix_def, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem trace_degeneracyHeckeMatrix : (degeneracyHeckeMatrix t c e).trace = t := by
  simp [degeneracyHeckeMatrix_def, trace_fin_two]

@[simp]
theorem det_degeneracyHeckeMatrix : (degeneracyHeckeMatrix t c e).det = c * e := by
  simp [degeneracyHeckeMatrix_def, det_fin_two_of]

@[simp]
theorem charpoly_degeneracyHeckeMatrix [Nontrivial R] :
    (degeneracyHeckeMatrix t c e).charpoly = X ^ 2 - C t * X + C (c * e) := by
  rw [charpoly_fin_two, trace_degeneracyHeckeMatrix, det_degeneracyHeckeMatrix]

@[simp]
theorem transpose_degeneracyHeckeMatrix :
    (degeneracyHeckeMatrix t c e)ᵀ = !![t, -e; c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyHeckeMatrix_def]

@[simp]
theorem map_degeneracyHeckeMatrix {S : Type*} [CommRing S] (f : R →+* S) :
    (degeneracyHeckeMatrix t c e).map f = degeneracyHeckeMatrix (f t) (f c) (f e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyHeckeMatrix_def]

/-- The entries of $`\eta = U^2 - s` for the matrix {forward_lean}`U = !![t, c; -e, 0]`. -/
theorem degeneracyHeckeMatrix_sq_sub_smul_one (s : R) :
    degeneracyHeckeMatrix t c e ^ 2 - s • 1 =
      !![t ^ 2 - c * e - s, c * t; -(e * t), -(c * e) - s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [degeneracyHeckeMatrix_def, sq] <;> ring

/-- The determinant of $`\eta = U^2 - s` for the matrix {forward_lean}`U = !![t, c; -e, 0]`. -/
theorem det_degeneracyHeckeMatrix_sq_sub_smul_one (s : R) :
    (degeneracyHeckeMatrix t c e ^ 2 - s • 1).det = (c * e + s) ^ 2 - s * t ^ 2 := by
  rw [det_sq_sub_smul_one_fin_two, det_degeneracyHeckeMatrix, trace_degeneracyHeckeMatrix]

/-- *The determinant of $`\eta` in level raising.* When the determinant $`c e` of
{forward_lean}`U = !![t, c; -e, 0]` is $`q s`, the determinant of $`U^2 - s` is
$`s ((q + 1)^2 s - t^2)`. For $`c = q^{k - 1}` and $`s = q^{k - 2} e` this is
$`-s (t^2 - e q^{k - 2} (q + 1)^2)`. -/
theorem det_degeneracyHeckeMatrix_sq_sub_smul_one_of_mul_eq {q s : R} (h : c * e = q * s) :
    (degeneracyHeckeMatrix t c e ^ 2 - s • 1).det = s * ((q + 1) ^ 2 * s - t ^ 2) := by
  rw [det_sq_sub_smul_one_fin_two_of_det_eq _ (by rwa [det_degeneracyHeckeMatrix]),
    trace_degeneracyHeckeMatrix]

/-- *Ribet's factorization of $`\eta` in weight two.* For {forward_lean}`U = !![t, q; -1, 0]`,
{forward_lean}`U ^ 2 - 1 = !![-1, t; 0, -1] * !![q + 1, t; t, q + 1]`. -/
theorem degeneracyHeckeMatrix_sq_sub_one (q : R) :
    degeneracyHeckeMatrix t q 1 ^ 2 - 1 = !![-1, t; 0, -1] * !![q + 1, t; t, q + 1] := by
  have h := degeneracyHeckeMatrix_sq_sub_smul_one t q 1 1
  rw [one_smul] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end HeckeMatrix

end TauCeti

namespace TauCeti.CuspForm

variable (k : ℤ) {M N q : ℕ} [NeZero q]

/-- The two degeneracy maps from level {lean}`M` to level {lean}`N`, for $`q \cdot M \mid N`,
combined into $`\delta (f, g) = V_1 f + q^{k - 1} \cdot V_q g`. The second component is the slash of
$`g` by $`\operatorname{diag}(q, 1)`. -/
noncomputable def degeneracyPair (h : q * M ∣ N) :
    CuspForm ((Gamma1 M).map (mapGL ℝ)) k × CuspForm ((Gamma1 M).map (mapGL ℝ)) k →ₗ[ℂ]
      CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  (levelRaiseₗ 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
      (by rw [one_mul]; exact dvd_of_mul_left_dvd h))).coprod
    ((q : ℂ) ^ (k - 1) • levelRaiseₗ q (Gamma1_map_le_conjAct_scaleGL_of_dvd h))

@[simp]
theorem degeneracyPair_apply (h : q * M ∣ N)
    (x : CuspForm ((Gamma1 M).map (mapGL ℝ)) k × CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    degeneracyPair k h x =
      levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
          (by rw [one_mul]; exact dvd_of_mul_left_dvd h)) x.1 +
        (q : ℂ) ^ (k - 1) • levelRaise q (Gamma1_map_le_conjAct_scaleGL_of_dvd h) x.2 := by
  simp [degeneracyPair]

end TauCeti.CuspForm

namespace HeckeRing.GL2

open TauCeti TauCeti.CuspForm

variable (k : ℤ) {M N q : ℕ} [NeZero N]

/-- *$`U_q` on the image of the two degeneracy maps.* For a prime {lean}`q` with
$`q \cdot M \mid N`,
$`U_q (\delta (f, g)) = \delta (T_q f + q^{k - 1} \cdot g, -\langle q\rangle f)`, where $`U_q` acts
at level {lean}`N` and $`T_q`, $`\langle q\rangle` act at level {lean}`M`. When $`q \mid M` the
diamond term vanishes and $`T_q` is $`U_q` at level {lean}`M`. -/
theorem heckeTCuspNat_degeneracyPair (hq : q.Prime) (h : q * M ∣ N)
    (f g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
    heckeTCuspNat k q (degeneracyPair k h (f, g)) =
      degeneracyPair k h
        (heckeTCuspNat k q f + (q : ℂ) ^ (k - 1) • g, -diamondOpCuspNat k q f) := by
  have e1 := heckeTCuspNat_levelRaise_eq_sub k hq (Nat.coprime_one_right q)
    (by rwa [one_mul] : 1 * q * M ∣ N) f
  have e2 := heckeTCuspNat_levelRaise_mul k (n := q) (e := 1) (by rwa [mul_one] : q * 1 * M ∣ N) g
  simp only [one_mul, mul_one] at e1 e2
  rw [degeneracyPair_apply, degeneracyPair_apply, map_add, map_smul, e1, e2]
  simp only [← levelRaiseₗ_apply, map_add, map_smul, map_neg]
  module

/-- *$`U_q` on the plane of an eigenform.* If $`T_q f = t \cdot f` and
$`\langle q\rangle f = e \cdot f` at level {lean}`M`, then $`U_q` maps $`\delta (x f, y f)` to
$`\delta (x' f, y' f)`, where $`(x', y')` is the image of $`(x, y)` under
{lean}`degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    heckeTCuspNat k q (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e *ᵥ v) 0 • f,
          (degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e *ᵥ v) 1 • f) := by
  rw [heckeTCuspNat_degeneracyPair k hq h, degeneracyHeckeMatrix_mulVec]
  simp only [map_smul, ht, he, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 2 <;> module

/-- The powers of $`U_q` on the plane of an eigenform act through the powers of
{lean}`degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_pow_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (n : ℕ) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (heckeTCuspNat k q ^ n) (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ n *ᵥ v) 0 • f,
          (degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ n *ᵥ v) 1 • f) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, heckeTCuspNat_degeneracyPair_smul k hq h ht he,
      mulVec_mulVec, ← pow_succ']

/-- *The level-raising operator $`\eta` on the plane of an eigenform.* For a scalar {lean}`s`, the
operator $`U_q^2 - s` maps $`\delta (x f, y f)` to $`\delta (x' f, y' f)`, where $`(x', y')` is the
image of $`(x, y)` under $`U^2 - s \cdot 1` for
{forward_lean}`U = degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_sq_sub_smul_one_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (s : ℂ) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (heckeTCuspNat k q ^ 2 - s • 1 : Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))
        (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        (((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ 2 - s • 1) *ᵥ v) 0 • f,
          ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ 2 - s • 1) *ᵥ v) 1 • f) := by
  rw [LinearMap.sub_apply, heckeTCuspNat_pow_degeneracyPair_smul k hq h ht he, LinearMap.smul_apply,
    one_apply_eq_self, ← map_smul, ← map_sub]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_smul, mul_smul, Prod.smul_mk, Prod.mk_sub_mk]

end HeckeRing.GL2
