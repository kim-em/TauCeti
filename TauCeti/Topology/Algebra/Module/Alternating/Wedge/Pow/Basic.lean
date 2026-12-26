/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedge powers of real alternating forms

For a real continuous alternating form $`\varphi` of degree $`k`, the wedge power
{forward}`ContinuousAlternatingMap.wedgePow` of $`\varphi` with exponent $`m` is the form
$`\varphi \land \cdots \land \varphi` of degree $`k \cdot m`, with $`m` factors, for the real
wedge {name}`ContinuousAlternatingMap.pairedWedge` along multiplication. The empty power is the
constant $`0`-form $`1`.

For a two-form $`\omega`, inserting a vector into a wedge power obeys the power rule

$`\iota_v (\omega^{m + 1}) = (m + 1) \cdot (\iota_v \omega \land \omega^m)`

({forward}`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons`), which follows from the
antiderivation rule of the interior product together with associativity and graded commutativity of
the wedge. It computes the top power of $`\omega` on a standard family: if vectors $`q_i, p_i`
satisfy $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}`, then $`\omega^m` takes the
value $`m!` on $`(q_0, p_0, q_1, p_1, \ldots)`
({forward}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`). Applied to a Darboux basis
this is the classical normalization of the symplectic volume form $`\omega^n / n!`. More generally,
if $`\omega(q_i, p_j) = c_i \delta_{ij}`, the value is $`m! \prod_i c_i`
({forward}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`). Both are the case
of no further vectors of the splitting rule: if the $`m` pairs are followed by $`2 n` further
vectors $`w` with $`\omega(q_i, w_k) = 0`, then
$`\omega^{n + m}(q_0, p_0, \ldots, q_{m-1}, p_{m-1}, w) = \frac{(n + m)!}{n!} \left(\prod_i c_i\right) \omega^n(w)`
({forward}`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv_eq_mul_prod`). For standard
pairs ({forward}`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`), dividing by
$`(n + m)!`, the symplectic volume form $`\omega^{n + m} / (n + m)!` takes the value
$`\omega^n (w) / n!`
({forward}`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`).

The same identity is also stated for $`m` pairs followed by an arbitrary block of vectors
$`k_1, \ldots, k_{2r}` with $`\omega(q_i, k_l) = 0`, glued by {name}`Fin.append` rather than read as
further pairs,

$`\omega^{r + m}(q_0, p_0, \ldots, k_1, \ldots, k_{2r}) = \frac{(r + m)!}{r!} \left(\prod_i c_i\right) \omega^r(k_1, \ldots, k_{2r})`

({forward}`ContinuousAlternatingMap.wedgePow_add_apply_append_eq_mul_prod`), proved by induction on
$`m`, splitting off the first pair ({name}`TauCeti.comp_finProdFinEquiv_symm_succ`) with
{forward}`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons_vecCons`. For standard pairs,
$`c_i = 1`, the factor is $`(r + m)! / r!`
({forward}`ContinuousAlternatingMap.wedgePow_add_apply_append`), so the normalized powers
$`\omega^{r + m} / (r + m)!` and $`\omega^r / r!` agree
({forward}`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`). Nothing is
assumed about the pairings $`\omega(p_i, p_j)` and $`\omega(p_i, k_l)`. This is the pointwise
content of the symplectic volume in coordinates adapted to a Hamiltonian torus action: the orbit
directions $`q_i` are isotropic, pair with the directions $`p_i` of a section of the moment map by
$`\delta_{ij}`, and vanish against the directions $`k_l` along a level, so the symplectic volume
factors as the volume of the angle–action pairs times the reduced volume of the $`k_l`.

## Main definitions

* {forward}`ContinuousAlternatingMap.wedgePow`: the $`m`-th wedge power of a real alternating
  form $`\varphi`.

## Main results

* {forward}`ContinuousAlternatingMap.wedgePow_one_apply`: the first power of a form is the form
  itself.
* {forward}`ContinuousAlternatingMap.wedgePow_compContinuousLinearMap`: wedge powers commute with
  pullback along continuous linear maps.
* {forward}`ContinuousAlternatingMap.wedgePow_smul`: $`(c \varphi)^m = c^m \varphi^m`.
* {forward}`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons`: the power rule for inserting a
  vector into a wedge power of a two-form.
* {forward}`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons_vecCons`: splitting off a pair
  $`(x, y)` with $`\omega(x, \cdot)` vanishing on the remaining vectors.
* {forward}`ContinuousAlternatingMap.pairedWedge_curryLeftTopological_wedgePow_succ_apply`:
  inserting a vector $`q` into $`\varphi^{k + 1}` and wedging with $`\psi` gives
  $`(k + 1) \varphi(q, p) (\varphi^k \land \psi)(R)` on $`(p, R)` when $`\varphi(q, \cdot)` kills
  $`R`.
* {forward}`ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero`: a vector in the
  kernel of a two-form lies in the kernel of each of its positive powers.
* {forward}`ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall`: for a vector
  $`v` in the kernel of a two-form $`\omega` and a covector $`a`,
  $`\iota_v (a \land \omega^m) = a(v) \omega^m`.
* {forward}`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv_eq_mul_prod`: the value of
  $`\omega^{n + m}` on $`m` diagonal pairs followed by $`n` further pairs of vectors.
* {forward}`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`: the value of
  $`\omega^{n + m}` on $`m` standard pairs followed by $`n` further pairs of vectors.
* {forward}`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`: the same
  for the normalized powers $`\omega^k / k!`.
* {forward}`ContinuousAlternatingMap.wedgePow_add_apply_append_eq_mul_prod`: the $`(r + m)`-th power
  of a two-form on $`m` pairs with $`\omega(q_i, p_j) = c_i \delta_{ij}` followed by $`2r` vectors
  on which the $`q_i` vanish takes the value
  $`\frac{(r + m)!}{r!} \left(\prod_i c_i\right) \omega^r(k)`.
* {forward}`ContinuousAlternatingMap.wedgePow_add_apply_append`: the value of $`\omega^{r + m}` on
  $`m` standard pairs followed by $`2r` vectors on which the $`q_i` vanish.
* {forward}`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`: the same for the
  normalized powers.
* {forward}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`: the $`m`-th power
  of a two-form takes the value $`m! \prod_i c_i` on a family of $`m` pairs with
  $`\omega(q_i, p_j) = c_i \delta_{ij}`.
* {forward}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`: the $`m`-th power of a
  two-form takes the value $`m!` on a family of $`m` standard pairs.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product and Lemma 14.13 on interior products).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Chapter 3 (the volume form $`\omega^n / n!`).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (the symplectic volume near a regular level of a torus moment map).
-/

public section

noncomputable section

open TauCeti

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-! ### Wedge powers -/

/-- The {lean}`m`-th wedge power $`\varphi \land \cdots \land \varphi` of a real alternating form
{lean}`φ` of degree {lean}`k`, a form of degree $`k \cdot m`. The empty power is the constant
$`0`-form $`1`, and $`\varphi^{m + 1} = \varphi^m \land \varphi`. -/
def wedgePow {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) : (m : ℕ) → E [⋀^Fin (k * m)]→L[ℝ] ℝ
  | 0 => constOfIsEmpty ℝ E (Fin 0) 1
  | m + 1 => pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (wedgePow φ m) φ

variable {k : ℕ}

/-- The empty wedge power is the constant $`0`-form $`1`. -/
@[simp]
theorem wedgePow_zero_apply (φ : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin 0 → E) :
    DFunLike.coe (F := E [⋀^Fin 0]→L[ℝ] ℝ) (wedgePow φ 0) v = 1 := (rfl)

/-- The successor wedge power is the previous power wedged with the form. -/
theorem wedgePow_succ (φ : E [⋀^Fin k]→L[ℝ] ℝ) (m : ℕ) :
    wedgePow φ (m + 1) = pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (wedgePow φ m) φ := (rfl)

/-- The first wedge power of a form {lean}`φ` of degree {lean}`k` evaluates as {lean}`φ` itself,
once the input family is reindexed along $`k \cdot 1 = k`. -/
@[simp]
theorem wedgePow_one_apply (φ : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k * 1) → E) :
    wedgePow φ 1 v = φ (v ∘ Fin.cast (Nat.mul_one k).symm) := by
  rw [wedgePow_succ, pairedWedge_apply_zero_left, wedgePow_zero_apply,
    ContinuousLinearMap.mul_apply', one_mul]

/-- Wedge powers commute with pullback along continuous linear maps. -/
@[simp]
theorem wedgePow_compContinuousLinearMap {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (φ : E [⋀^Fin k]→L[ℝ] ℝ) (f : E' →L[ℝ] E) (m : ℕ) :
    (wedgePow φ m).compContinuousLinearMap f = wedgePow (φ.compContinuousLinearMap f) m := by
  induction m with
  | zero => ext v; rfl
  | succ m ih => rw [wedgePow_succ, wedgePow_succ, pairedWedge_compContinuousLinearMap, ih]

/-- Scalars come out of a wedge power raised to the number of factors:
$`(c \varphi)^m = c^m \varphi^m`. -/
@[simp]
theorem wedgePow_smul (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ) (m : ℕ) :
    wedgePow (c • φ) m = (c ^ m) • wedgePow φ m := by
  induction m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [wedgePow_succ, wedgePow_succ, ih, pairedWedge_smul_left, pairedWedge_smul_right, smul_smul,
      pow_succ]

/-! ### The power rule for two-forms -/

/-- *The power rule for interior products.* Inserting a vector {lean}`v` into the $`(m + 1)`-th
wedge power of a two-form {lean}`ω` gives $`(m + 1) \cdot (\iota_v \omega \land \omega^m)`:
$`\omega^{m + 1}(v, w) = (m + 1) (\iota_v \omega \land \omega^m)(w)`. -/
theorem wedgePow_succ_apply_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) (v : E)
    (w : Fin (2 * m + 1) → E) :
    wedgePow ω (m + 1) (Matrix.vecCons v w) =
      (m + 1) * pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (curryLeftTopological (n := 1) ω v)
        (wedgePow ω m) (w ∘ Fin.cast (Nat.add_comm 1 (2 * m))) := by
  induction m with
  | zero =>
    rw [wedgePow_succ, pairedWedge_apply_zero_left, pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply', curryLeftTopological_apply_apply,
      wedgePow_zero_apply, Nat.cast_zero, zero_add, one_mul, mul_one]
    -- The two tuples differ only by value-preserving `Fin.cast`s.
    congr 1
  | succ m ih =>
    rw [wedgePow_succ, ← curryLeftTopological_apply_apply (n := 2 * m + 1 + 1 + 1),
      curryLeftTopological_pairedWedge (k := 2 * m + 1) (l := 1),
      pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * m)) ((m : ℝ) + 1)
        (fun w ↦ by rw [curryLeftTopological_apply_apply, ih, smul_eq_mul]),
      pairedWedge_mul_assoc,
      pairedWedge_comm _ (fun a b ↦ mul_comm a b) (wedgePow ω (m + 1))]
    have h₁ : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    have h₂ : (-1 : ℝ) ^ (2 * (m + 1) * 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    simp only [h₁, h₂, ← wedgePow_succ, Function.comp_def, Fin.cast_cast, one_smul]
    -- The remaining summands agree up to the definitional equality `2 * m + 2 = 2 * (m + 1)` of
    -- the degree of `ω ^ (m + 1)`, which `ring` does not see through.
    have key (a b : ℝ) (hab : a = b) : ((m : ℝ) + 1) * a + b = ((m + 1 : ℕ) + 1 : ℝ) * b := by
      subst hab
      push_cast
      ring
    exact key _ _ rfl

/-- *Splitting off a pair.* If $`\omega(x, q_i) = 0` for every $`i`, then the $`(m + 1)`-th wedge
power of a two-form {lean}`ω` takes the value $`(m + 1) \omega(x, y) \omega^m (q)` on
$`(x, y, q_0, q_1, \ldots)`. -/
theorem wedgePow_succ_apply_vecCons_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {x : E} (y : E)
    {q : Fin (2 * m) → E} (hq : ∀ i, ω ![x, q i] = 0) :
    wedgePow ω (m + 1) (Matrix.vecCons x (Matrix.vecCons y q)) =
      (m + 1) * (ω ![x, y] * wedgePow ω m q) := by
  rw [wedgePow_succ_apply_vecCons, pairedWedge_apply_vecCons_of_forall _ _ _ _ _ _ fun i ↦ by
      rw [curryLeftTopological_apply_apply, hq], curryLeftTopological_apply_apply,
    ContinuousLinearMap.mul_apply']

/-- *Inserting a vector into a power and wedging.* For a two-form {lean}`φ`, a form {lean}`ψ` of
degree {lean}`d` and vectors {lean}`q`, {lean}`p`, {lean}`R` such that $`\varphi(q, R_i) = 0` for
every $`i`, the interior product of {lean}`q` with $`\varphi^{k + 1}`, wedged with {lean}`ψ`, takes
the value $`(k + 1) \varphi(q, p) (\varphi^k \land \psi)(R)` on $`(p, R)`. The tuple {lean}`R` may
be indexed by any {lean}`Fin n` with {lean}`n = 2 * k + d`. -/
theorem pairedWedge_curryLeftTopological_wedgePow_succ_apply (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ)
    {d n : ℕ} (ψ : E [⋀^Fin d]→L[ℝ] ℝ) (q p : E) (R : Fin n → E) (h : 2 * k + 1 + d = n + 1)
    (hqR : ∀ i, φ ![q, R i] = 0) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (curryLeftTopological (n := 2 * k + 1) (wedgePow φ (k + 1)) q) ψ
        (Matrix.vecCons p R ∘ Fin.cast h) =
      (k + 1) * (φ ![q, p] * pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (wedgePow φ k) ψ (R ∘ Fin.cast (by omega))) := by
  obtain rfl : n = 2 * k + d := by omega
  rw [pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * k)) ((k : ℝ) + 1)
    (fun w ↦ by rw [curryLeftTopological_apply_apply, wedgePow_succ_apply_vecCons, smul_eq_mul]),
    smul_eq_mul, pairedWedge_mul_assoc, Fin.cast_refl, Function.comp_id]
  congr 1
  rw [Fin.comp_cast_comp_cast, Fin.comp_cast_comp_cast,
    pairedWedge_apply_vecCons_of_forall _ _ _ _ _ _ fun i ↦ by
      rw [curryLeftTopological_apply_apply]
      simpa using hqR i,
    curryLeftTopological_apply_apply, ContinuousLinearMap.mul_apply']

/-- If $`\omega(v, w) = 0` for every $`w`, then the interior product of {lean}`v` with every
positive power of {lean}`ω` vanishes. -/
theorem curryLeftTopological_wedgePow_succ_eq_zero (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {v : E}
    (hv : ∀ w, ω ![v, w] = 0) :
    curryLeftTopological (n := 2 * m + 1) (ω.wedgePow (m + 1)) v = 0 := by
  have h₀ : curryLeftTopological (n := 1) ω v = 0 := by
    ext u
    rw [curryLeftTopological_apply_apply, FunLike.coe_zero, Pi.zero_apply, ← hv (u 0)]
    congr 1
    ext i
    fin_cases i <;> rfl
  ext w
  rw [curryLeftTopological_apply_apply, FunLike.coe_zero, Pi.zero_apply]
  refine (wedgePow_succ_apply_vecCons ω m v w).trans ?_
  rw [h₀, pairedWedge_zero_left, FunLike.coe_zero, Pi.zero_apply, mul_zero]

/-- *Inserting a kernel vector into $`a \land \omega^m`.* If $`\omega(v, w) = 0` for every
{lean}`w`, then for every covector {lean}`a` the interior product of {lean}`v` with
$`a \land \omega^m` is $`a(v) \omega^m`: $`(a \land \omega^m)(v, w) = a(v) \omega^m(w)`. For a
contact form $`\alpha` and its Reeb field {lean}`v`, this says that
$`\iota_v (\alpha \land (d\alpha)^m) = (d\alpha)^m`. -/
theorem pairedWedge_wedgePow_apply_vecCons_of_forall (a : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {v : E} (hv : ∀ w, ω ![v, w] = 0) (w : Fin (2 * m) → E) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (ω.wedgePow m) (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 (2 * m))) =
      a ![v] * ω.wedgePow m w := by
  cases m with
  | zero =>
    rw [pairedWedge_apply_zero_right, wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
      mul_one, wedgePow_zero_apply, mul_one]
    congr 1
    ext i
    fin_cases i
    rfl
  | succ m =>
    -- The antiderivation rule: `ι_v (a ∧ ψ) = a(v) ψ - a ∧ ι_v ψ` with `ψ = ωᵐ⁺¹`, whose
    -- interior product with `v` vanishes.
    have h := curryLeftTopological_pairedWedge (k := 0) (l := 2 * m + 1)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      (ω.wedgePow (m + 1)) v (w ∘ Fin.cast (show 0 + 1 + (2 * m + 1) = 2 * (m + 1) by omega))
    rw [curryLeftTopological_apply_apply, curryLeftTopological_wedgePow_succ_eq_zero ω m hv,
      pairedWedge_zero_right, FunLike.coe_zero, Pi.zero_apply, smul_zero, add_zero,
      pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply',
      curryLeftTopological_apply_apply] at h
    -- The remaining tuples agree up to value-preserving `Fin.cast`s.
    have hw : Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 (2 * (m + 1))) =
        Matrix.vecCons v (w ∘ Fin.cast (show 0 + 1 + (2 * m + 1) = 2 * (m + 1) by omega)) := by
      funext i
      exact Fin.cases rfl (fun j ↦ rfl) i
    have h₀ : (Matrix.vecCons v 0 : Fin (0 + 1) → E) = ![v] := by
      funext i
      exact Fin.cases rfl (fun j ↦ j.elim0) i
    rw [hw, h, h₀]
    -- `((w ∘ Fin.cast _) ∘ Fin.cast _) ∘ Fin.cast _` is `w` up to value-preserving casts.
    rfl

/-! ### The value on standard pairs -/

/-- *The first one-form kills the later pairs.* If the vectors $`q_i = b (i, 0)` and
$`p_i = b (i, 1)` satisfy $`\varphi(q_i, q_j) = 0` and $`\varphi(q_i, p_j) = c_i \delta_{ij}`, then
$`\varphi(q_0, \cdot)` vanishes on the pairs with index $`i \ge 1`. -/
theorem apply_zero_comp_succ_eq_zero (φ : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin (m + 1) × Fin 2 → E) (c : Fin (m + 1) → ℝ) (h₀₀ : ∀ i j, φ ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, φ ![b (i, 0), b (j, 1)] = if i = j then c i else 0) (ij : Fin m × Fin 2) :
    φ ![b (0, 0), (b ∘ Prod.map Fin.succ id) ij] = 0 := by
  obtain ⟨j, k⟩ := ij
  fin_cases k
  · exact h₀₀ 0 j.succ
  · simpa [(Fin.succ_ne_zero j).symm] using h₀₁ 0 j.succ

/-- *Splitting diagonal pairs off a wedge power.* Let {lean}`b` be a family of $`n + m` pairs of
vectors $`q_i = b (i, 0)`, $`p_i = b (i, 1)` whose first {lean}`m` pairs are diagonal against all
pairs: $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = c_i \delta_{ij}` for $`i < m`. Then the
$`(n + m)`-th power of {lean}`ω` takes on $`(q_0, p_0, q_1, p_1, \ldots)` the value
$`\frac{(n + m)!}{n!} \prod_i c_i` times the value of $`\omega^n` on the last {lean}`n` pairs. The
case $`n = 0` is {forward}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`. -/
theorem wedgePow_add_apply_finProdFinEquiv_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E) (c : Fin m → ℝ)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (hi : (i : ℕ) < m) →
      ω ![b (i, 0), b (j, 1)] = if i = j then c ⟨i, hi⟩ else 0) :
    wedgePow ω (n + m) (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n + m).descFactorial m * (∏ i, c i) * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  induction m with
  | zero =>
    -- With no diagonal pairs the two families agree: `⟨0 + j, _⟩ = j`.
    simp only [Nat.descFactorial_zero, Nat.cast_one, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul]
    congr 1
    funext r
    congr 1
    exact Prod.ext (Fin.ext (by simp)) rfl
  | succ m ih =>
    -- Split off the first pair `(q₀, p₀)`: `ω(q₀, ·)` kills every other vector.
    have hq (ij : Fin (n + m) × Fin 2) :
        ω ![b (0, 0), (b ∘ Prod.map Fin.succ id) ij] = 0 := by
      obtain ⟨j, k⟩ := ij
      fin_cases k
      · exact h₀₀ 0 j.succ (by simp)
      · simpa [(Fin.succ_ne_zero j).symm] using h₀₁ 0 j.succ (by simp)
    -- `n + (m + 1)` is definitionally `n + m + 1`, the index of the pair-splitting lemma.
    have hsplit := comp_finProdFinEquiv_symm_succ (m := n + m) b
    refine (congrArg (wedgePow ω (n + m + 1)) hsplit).trans ?_
    rw [wedgePow_succ_apply_vecCons_vecCons ω (n + m) _ fun r ↦ hq _,
      ih (b ∘ Prod.map Fin.succ id) (c ∘ Fin.succ)
        (fun i j hi ↦ h₀₀ i.succ j.succ (by simpa using hi))
        (fun i j hi ↦ by simpa using h₀₁ i.succ j.succ (by simpa using hi)),
      show ω ![b (0, 0), b (0, 1)] = c 0 by simpa using h₀₁ 0 0 (by simp)]
    have htail : (fun r : Fin (2 * n) ↦ (b ∘ Prod.map Fin.succ id) (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) =
        fun r ↦ b (Prod.map (fun j : Fin n ↦ (⟨m + 1 + j, by omega⟩ : Fin (n + (m + 1)))) id
          (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))) := by
      funext r
      exact congrArg b (Prod.ext (Fin.ext (by simp; omega)) rfl)
    have hd : ((n + (m + 1)).descFactorial (m + 1) : ℝ) =
        ((n + m : ℕ) + 1) * (n + m).descFactorial m := by
      exact_mod_cast Nat.succ_descFactorial_succ (n + m) m
    rw [htail, hd, Fin.prod_univ_succ]
    simp only [Function.comp_apply]
    ring

/-- *Splitting standard pairs off a wedge power.* Let {lean}`b` be a family of $`n + m` pairs of
vectors $`q_i = b (i, 0)`, $`p_i = b (i, 1)` whose first {lean}`m` pairs are standard against all
pairs: $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}` for $`i < m`. Then the
$`(n + m)`-th power of {lean}`ω` takes on $`(q_0, p_0, q_1, p_1, \ldots)` the value $`(n + m)! / n!`
times the value of $`\omega^n` on the last {lean}`n` pairs. -/
theorem wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    wedgePow ω (n + m) (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n + m).descFactorial m * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  simpa using wedgePow_add_apply_finProdFinEquiv_eq_mul_prod ω b 1 h₀₀ (by simpa using h₀₁)

/-- *The normalized power on standard pairs followed by further pairs.* Under the hypotheses of
{name}`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`, the volume form
$`\omega^{n + m} / (n + m)!` takes on all the pairs the value of $`\omega^n / n!` on the last
{lean}`n` pairs. -/
theorem inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    ((n + m).factorial : ℝ)⁻¹ * wedgePow ω (n + m)
        (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n.factorial : ℝ)⁻¹ * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  rw [wedgePow_add_apply_finProdFinEquiv ω b h₀₀ h₀₁, ← mul_assoc]
  congr 1
  -- `(n + m)! = (n + m)! / n! * n!`, read as `descFactorial`.
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← h]
  push_cast
  field_simp

/-- *The power of a two-form on diagonal pairs followed by a block.* If vectors $`q_i = b (i, 0)`
and $`p_i = b (i, 1)` satisfy $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = c_i \delta_{ij}`, and
$`\omega(q_i, k_l) = 0` for vectors $`k_1, \ldots, k_{2r}`, then the $`(r + m)`-th wedge power of
{lean}`ω` takes the value $`\frac{(r + m)!}{r!} \left(\prod_i c_i\right) \omega^r(k)` on
$`(q_0, p_0, \ldots, q_{m-1}, p_{m-1}, k_1, \ldots, k_{2r})`. -/
theorem wedgePow_add_apply_append_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (c : Fin m → ℝ) (k : Fin (2 * r) → E)
    (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then c i else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r + m).descFactorial m * (∏ i, c i) * wedgePow ω r k := by
  induction m with
  | zero =>
    -- With no pairs, the family is the block itself.
    rw [show (fun t : Fin (2 * (r + 0)) ↦ Fin.append
        (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 0) t'))) k
        (Fin.cast (by omega) t)) = k from funext fun t ↦ by
      rw [show Fin.cast _ t = Fin.natAdd (2 * 0) t from Fin.ext (by simp), Fin.append_right]]
    simp
  | succ m ih =>
    have hm : 2 * (r + m) = 2 * m + 2 * r := by omega
    -- Appending the block commutes with prepending the first pair.
    have happ (x y : E) (P : Fin (2 * m) → E) :
        (fun t ↦ Fin.append (Matrix.vecCons x (Matrix.vecCons y P) : Fin (2 * (m + 1)) → E) k
          (Fin.cast (by omega : 2 * (r + (m + 1)) = 2 * (m + 1) + 2 * r) t)) =
          Matrix.vecCons x (Matrix.vecCons y
            (fun t ↦ Fin.append P k (Fin.cast (by omega : 2 * (r + m) = 2 * m + 2 * r) t))) := by
      funext t
      refine Fin.cases rfl (fun t ↦ Fin.cases rfl (fun t ↦ ?_) t) t
      simp only [Matrix.cons_val_succ]
      obtain ⟨u, rfl⟩ : ∃ u, Fin.cast hm.symm u = t := ⟨Fin.cast hm t, by simp⟩
      rw [Fin.cast_cast, Fin.cast_eq_self]
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · rw [show Fin.cast _ (Fin.cast hm.symm (Fin.castAdd (2 * r) i)).succ.succ =
          Fin.castAdd (2 * r) (i.succ.succ : Fin (2 * (m + 1))) from Fin.ext (by simp),
          Fin.append_left, Fin.append_left]
        -- Both sides are `P i`, read through `Matrix.vecCons` at the index `i + 2`.
        rfl
      · rw [show Fin.cast _ (Fin.cast hm.symm (Fin.natAdd (2 * m) i)).succ.succ =
          Fin.natAdd (2 * (m + 1)) i from Fin.ext (by simp; omega), Fin.append_right]
        exact Fin.append_right (m := 2 * (m + 1)) _ _ i
    rw [comp_finProdFinEquiv_symm_succ, happ]
    refine (wedgePow_succ_apply_vecCons_vecCons ω (r + m) _ fun t ↦ ?_).trans ?_
    · -- The vector `q₀` pairs to zero with the later pairs and with the block.
      generalize Fin.cast _ t = u
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · rw [Fin.append_left]
        exact apply_zero_comp_succ_eq_zero ω b c h₀₀ h₀₁ _
      · rw [Fin.append_right]
        exact hk 0 i
    · rw [ih (b ∘ Prod.map Fin.succ id) (c ∘ Fin.succ) (fun i j ↦ h₀₀ _ _)
        (fun i j ↦ by simpa using h₀₁ i.succ j.succ) (fun i l ↦ hk _ _), h₀₁,
        show (r + (m + 1)).descFactorial (m + 1) = (r + m + 1) * (r + m).descFactorial m from
          Nat.succ_descFactorial_succ _ _, Fin.prod_univ_succ]
      simp only [↓reduceIte, Function.comp_apply]
      push_cast
      ring

/-- *The power of a two-form on standard pairs followed by a block.* If vectors $`q_i = b (i, 0)`
and $`p_i = b (i, 1)` satisfy $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}`, and
$`\omega(q_i, k_l) = 0` for vectors $`k_1, \ldots, k_{2r}`, then the $`(r + m)`-th wedge power of
{lean}`ω` takes the value $`((r + m)! / r!) \omega^r (k)` on
$`(q_0, p_0, \ldots, q_{m-1}, p_{m-1}, k_1, \ldots, k_{2r})`. -/
theorem wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r + m).descFactorial m * wedgePow ω r k := by
  simpa using wedgePow_add_apply_append_eq_mul_prod ω b 1 k h₀₀ (by simpa using h₀₁) hk

/-- *The normalized power of a two-form on standard pairs followed by a block.* Under the
hypotheses of {name}`ContinuousAlternatingMap.wedgePow_add_apply_append`, the normalized power
$`\omega^{r + m} / (r + m)!` takes the value $`\omega^r (k) / r!` on
$`(q_0, p_0, \ldots, q_{m-1}, p_{m-1}, k_1, \ldots, k_{2r})`. -/
theorem inv_factorial_mul_wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    ((r + m).factorial : ℝ)⁻¹ * wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r.factorial : ℝ)⁻¹ * wedgePow ω r k := by
  rw [wedgePow_add_apply_append ω b k h₀₀ h₀₁ hk, ← mul_assoc]
  congr 1
  -- `(r + m)! = r! · (r + m)! / r!`, the descending factorial of `r + m` with `m` factors.
  have hfac : ((r + m).factorial : ℝ) = r.factorial * (r + m).descFactorial m := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m r)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h.symm
  have hD : ((r + m).descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ by simp [Nat.descFactorial_eq_zero_iff_lt] at h
  rw [hfac, mul_inv, mul_assoc, inv_mul_cancel₀ hD, mul_one]

/-- *The value of the top power on diagonal pairs.* If vectors $`q_i = b (i, 0)` and
$`p_i = b (i, 1)` satisfy $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = c_i \delta_{ij}`, then
the {lean}`m`-th wedge power of {lean}`ω` takes the value $`m! \prod_i c_i` on
$`(q_0, p_0, q_1, p_1, \ldots)`. -/
theorem wedgePow_apply_finProdFinEquiv_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin m × Fin 2 → E) (c : Fin m → ℝ) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then c i else 0) :
    wedgePow ω m (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) =
      m.factorial * ∏ i, c i := by
  -- Read `m` as `0 + m`: this is the case of no further pairs.
  obtain ⟨k, rfl⟩ : ∃ k, m = 0 + k := ⟨m, (zero_add m).symm⟩
  rw [wedgePow_add_apply_finProdFinEquiv_eq_mul_prod ω b (fun i ↦ c (Fin.cast (zero_add k).symm i))
    (fun i j _ ↦ h₀₀ i j) (fun i j _ ↦ h₀₁ i j), wedgePow_zero_apply, mul_one]
  have hd : (0 + k).descFactorial k = (0 + k).factorial := by
    rw [zero_add, Nat.descFactorial_self]
  rw [hd]
  exact congrArg _ (Fintype.prod_equiv (finCongr (zero_add k).symm) _ _ fun _ ↦ rfl)

/-- *The value of the top power on standard pairs.* If vectors $`q_i = b (i, 0)` and
$`p_i = b (i, 1)` satisfy $`\omega(q_i, q_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}`, then the
{lean}`m`-th wedge power of {lean}`ω` takes the value $`m!` on $`(q_0, p_0, q_1, p_1, \ldots)`. -/
theorem wedgePow_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin m × Fin 2 → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    wedgePow ω m (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) =
      m.factorial := by
  simpa using wedgePow_apply_finProdFinEquiv_eq_mul_prod ω b 1 h₀₀ (by simpa using h₀₁)

end ContinuousAlternatingMap
