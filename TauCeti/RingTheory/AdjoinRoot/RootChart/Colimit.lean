/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Data.Nat.Factorial.Basic
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic
import TauCeti.GroupTheory.Divisible.FactorialRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The factorial colimit of affine root charts

For a commutative ring $`A`, an element $`f \in A` and $`n \in \mathbb{N}`, write
$`B_n = A[t]/(t^n - f)` for the affine root chart ({name}`TauCeti.rootChart`), and for $`n \mid N`
write $`B_n \to B_N`, $`t_n \mapsto t_N^{N / n}`, for the injective divisibility transition
({name}`TauCeti.rootChartTransition`).

Along the factorials $`d_i = (i + 1)!`, every positive integer divides some $`d_i`, so the direct
limit $`C_A(f) = \operatorname{colim}_i B_{d_i}` ({forward}`TauCeti.factorialRootChart`) is the
coordinate ring of the infinite root chart: it carries a compatible system of roots $`u_i` with
$`u_0 = f` and $`u_{i+1}^{i + 2} = u_i`, hence $`u_i^{d_i} = f`, and it is universal for such
systems ({forward}`TauCeti.factorialRootChart.lift`). Every finite chart $`B_n`, $`n \ne 0`, and the
coefficient ring $`A` embed into $`C_A(f)`: $`B_n` through the chart of any factorial multiple of
$`n`, independently of the multiple ({forward}`TauCeti.factorialRootChart.ofRootChart`). Nothing is
assumed of $`A` or $`f`: the zero ring, nonunit and nilpotent $`f`, and exponents divisible by a
residue characteristic are all allowed, and nilpotents of the finite charts survive in the colimit.

At $`f = 1` the colimit $`H_A = C_A(1)`, with roots $`h_i`, is the coordinate ring of the
diagonalizable group $`\lim \mu_n`, and its roots assemble the finite root-chart coactions
{name}`TauCeti.rootChartCoaction` into the universal coaction
$`\rho_f : C_A(f) \to H_A \otimes_{A} C_A(f)`, $`u_i \mapsto h_i \otimes u_i`
({forward}`TauCeti.factorialRootChart.coaction`), the coordinate ring map of the action of
$`\lim \mu_n` on the infinite root chart. Its value $`\Delta_A = \rho_1` at $`f = 1`, the
augmentation $`\varepsilon_A : H_A \to A`, $`h_i \mapsto 1`, and the antipode $`S_A : H_A \to H_A`,
$`h_i \mapsto h_i^{-1}`, satisfy the Hopf algebra laws, stated as equalities of $`A`-algebra maps,
and $`\rho_f` is counital and coassociative for them. Again nothing is assumed of $`A` or $`f`.
These laws assemble into a cocommutative Hopf algebra structure on $`H_A`
({forward}`TauCeti.factorialRootChart.hopfAlgebra`), a named value that callers install locally.

## Main definitions

* {forward}`TauCeti.factorialRootChartTransition`: the transitions $`B_{d_i} \to B_{d_j}` for
  $`i \le j`.
* {forward}`TauCeti.factorialRootChart`: the direct limit $`C_A(f)` of the factorial root charts.
* {forward}`TauCeti.factorialRootChart.of`: the insertion $`B_{d_i} \to C_A(f)`.
* {forward}`TauCeti.factorialRootChart.root`: the root $`u_i`, the image of $`t_{d_i}`.
* {forward}`TauCeti.factorialRootChart.ofRootChart`: the extension $`e_n : B_n \to C_A(f)` for
  $`n \ne 0`.
* {forward}`TauCeti.factorialRootChart.lift`: the $`A`-algebra map out of $`C_A(f)` attached to a
  compatible system of roots of $`f`.
* {forward}`TauCeti.factorialRootChart.coaction`: the universal coaction
  $`\rho_f : C_A(f) \to H_A \otimes_{A} C_A(f)`.
* {forward}`TauCeti.factorialRootChart.counit`: the augmentation $`\varepsilon_A : H_A \to A`.
* {forward}`TauCeti.factorialRootChart.antipode`: the antipode $`S_A : H_A \to H_A`.
* {forward}`TauCeti.factorialRootChart.bialgebra`,
  {forward}`TauCeti.factorialRootChart.hopfAlgebra`: the bialgebra $`(H_A, \Delta_A, \varepsilon_A)`
  and the Hopf algebra $`(H_A, \Delta_A, \varepsilon_A, S_A)`.

## Main results

* {forward}`TauCeti.factorialRootChart.root_pow_factorial`: $`u_i^{i + 1}! = f`.
* {forward}`TauCeti.factorialRootChart.root_pow_factorial_div`: $`u_j^{(j + 1)! / (i + 1)!} = u_i`
  for $`i \le j`.
* {forward}`TauCeti.factorialRootChart.algHom_ext`: algebra maps out of $`C_A(f)` agreeing on every
  $`u_i` are equal.
* {forward}`TauCeti.factorialRootChart.lift_root`, {forward}`TauCeti.factorialRootChart.eq_lift`:
  the universal property of $`C_A(f)` for compatible systems of roots.
* {forward}`TauCeti.factorialRootChart.of_injective`: every finite chart embeds into $`C_A(f)`.
* {forward}`TauCeti.factorialRootChart.ofRootChart_eq_comp`,
  {forward}`TauCeti.factorialRootChart.ofRootChart_factorial`,
  {forward}`TauCeti.factorialRootChart.ofRootChart_comp_rootChartTransition`:
  $`e_n = \iota_i \circ j_n,d_i` for every $`n \mid d_i`, $`e_{d_i} = \iota_i`, and
  $`e_N \circ j_n,N = e_n` for $`n \mid N`.
* {forward}`TauCeti.factorialRootChart.ofRootChart_injective`: every finite chart $`B_n`,
  $`n \ne 0`, embeds.
* {forward}`TauCeti.factorialRootChart.instFaithfulSMul`: the coefficient map $`A \to C_A(f)` is
  injective.
* {forward}`TauCeti.factorialRootChart.coaction_comp_of`: $`\rho_f` restricts to the root-chart
  coaction on every finite chart.
* {forward}`TauCeti.factorialRootChart.lid_comp_map_counit_comp_coaction`,
  {forward}`TauCeti.factorialRootChart.rid_comp_map_id_counit_comp_coaction`: counitality of
  $`\rho_f` and of $`\Delta_A`.
* {forward}`TauCeti.factorialRootChart.assoc_comp_map_coaction_comp_coaction`: coassociativity,
  $`(\Delta_A \otimes id) \circ \rho_f = (id \otimes \rho_f) \circ \rho_f`.
* {forward}`TauCeti.factorialRootChart.coaction_injective`: $`\rho_f` is injective.
* {forward}`TauCeti.factorialRootChart.lmul'_comp_map_antipode_id_comp_coaction`,
  {forward}`TauCeti.factorialRootChart.lmul'_comp_map_id_antipode_comp_coaction`: the antipode laws.
* {forward}`TauCeti.factorialRootChart.antipode_comp_antipode`: $`S_A` is an involution.
* {forward}`TauCeti.factorialRootChart.comm_comp_coaction`,
  {forward}`TauCeti.factorialRootChart.isCocomm_bialgebra`: $`\Delta_A` is cocommutative.
* {forward}`TauCeti.factorialRootChart.convMul_apply_root`,
  {forward}`TauCeti.factorialRootChart.convOne_apply_root`: the convolution monoid of $`B`-points of
  $`\lim \mu_n` multiplies root values, and its identity takes the value $`1` on every root.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic schemes*,
  Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the colimit of the root charts
  $`A[t]/(t^n - f)` along the divisibility transitions, the local model of the infinite root stack;
  the grading of the infinite root chart by $`\mathbb{Q}/\mathbb{Z}`, that is, the coaction of the
  coordinate ring of $`\lim \mu_n`.
-/

public section

open Polynomial
open scoped Nat TensorProduct

namespace TauCeti

variable (A : Type*) [CommRing A] (f : A)

section Factorial

/-! ### The factorial root chart colimit -/

/-- The transition $`A[t]/(t^{(i + 1)!} - f) \to A[t]/(t^{(j + 1)!} - f)` for $`i \le j`: the
divisibility transition {name}`TauCeti.rootChartTransition` along $`(i + 1)! \mid (j + 1)!`. -/
noncomputable def factorialRootChartTransition (i j : ℕ) (h : i ≤ j) :
    rootChart A f (i + 1)! →ₐ[A] rootChart A f (j + 1)! :=
  rootChartTransition A f (Nat.factorial_dvd_factorial (Nat.succ_le_succ h))

/-- The factorial transition is the divisibility transition along $`(i + 1)! \mid (j + 1)!`. -/
theorem factorialRootChartTransition_def (i j : ℕ) (h : i ≤ j) :
    factorialRootChartTransition A f i j h =
      rootChartTransition A f (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)) :=
  (rfl)

variable {A f} in
/-- The factorial transition sends the root $`t_{d_i}` to $`t_{d_j}^{(j + 1)! / (i + 1)!}`. -/
@[simp]
theorem factorialRootChartTransition_root {i j : ℕ} (h : i ≤ j) :
    factorialRootChartTransition A f i j h (AdjoinRoot.root _) =
      AdjoinRoot.root _ ^ ((j + 1)! / (i + 1)!) :=
  rootChartTransition_root _

variable {A f} in
/-- The factorial transition fixes constants. -/
@[simp]
theorem factorialRootChartTransition_of {i j : ℕ} (h : i ≤ j) (a : A) :
    factorialRootChartTransition A f i j h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  rootChartTransition_of _ a

/-- The factorial transitions form a directed system: they are the identity for $`i = j` and
compose. -/
instance : DirectedSystem (fun i : ℕ => rootChart A f (i + 1)!)
    (factorialRootChartTransition A f · · ·) where
  map_self i x := by
    rw [factorialRootChartTransition_def, rootChartTransition_self, AlgHom.id_apply]
  map_map _ _ _ _ _ x := by
    simp only [factorialRootChartTransition_def, rootChartTransition_rootChartTransition]

/-- The factorial root chart $`C_A(f) = \operatorname{colim}_i A[t]/(t^{(i + 1)!} - f)`, the direct
limit of the affine root charts along the factorial divisibility transitions. It is the coordinate
ring of the infinite root chart of {lean}`f` over $`\operatorname{Spec} A`: an {lean}`A`-algebra map
$`C_A(f) \to S` is a compatible system of roots of {lean}`f` in $`S` of every positive order
({forward}`TauCeti.factorialRootChart.lift`). -/
abbrev factorialRootChart : Type _ :=
  DirectLimit (fun i : ℕ => rootChart A f (i + 1)!) (factorialRootChartTransition A f)

namespace factorialRootChart

/-- The insertion $`\iota_i : A[t]/(t^{(i + 1)!} - f) \to C_A(f)` of the {lean}`i`th finite root
chart. -/
noncomputable def of (i : ℕ) : rootChart A f (i + 1)! →ₐ[A] factorialRootChart A f :=
  DirectLimit.Algebra.of (fun i : ℕ => rootChart A f (i + 1)!) (factorialRootChartTransition A f) i

/-- The root $`u_i \in C_A(f)`, the image of the root of $`A[t]/(t^{(i + 1)!} - f)`. -/
noncomputable def root (i : ℕ) : factorialRootChart A f :=
  of A f i (AdjoinRoot.root _)

variable {A f}

/-- The insertion of the {lean}`i`th chart sends its root to $`u_i`. -/
@[simp]
theorem of_root (i : ℕ) : of A f i (AdjoinRoot.root _) = root A f i :=
  (rfl)

/-- The insertion of the {lean}`i`th chart fixes constants: $`\iota_i a = a` for $`a \in A`. -/
@[simp]
theorem of_of (i : ℕ) (a : A) : of A f i (AdjoinRoot.of _ a) = algebraMap A _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (of A f i).commutes a

/-- The insertions are compatible with the transitions: $`\iota_j \circ j_{ij} = \iota_i`. -/
@[simp]
theorem of_factorialRootChartTransition {i j : ℕ} (h : i ≤ j) (x : rootChart A f (i + 1)!) :
    of A f j (factorialRootChartTransition A f i j h x) = of A f i x :=
  DirectLimit.Algebra.of_f (G := fun i : ℕ => rootChart A f (i + 1)!)
    (f := factorialRootChartTransition A f) h x

/-- The insertion $`\iota_i` sends {lean}`y` to its class
{lean}`(⟦⟨i, y⟩⟧ : factorialRootChart A f)` in the direct limit. -/
theorem of_apply (i : ℕ) (y : rootChart A f (i + 1)!) : of A f i y = ⟦⟨i, y⟩⟧ :=
  DirectLimit.Algebra.of_apply (fun i : ℕ => rootChart A f (i + 1)!)
    (factorialRootChartTransition A f) i y

/-- Every element of $`C_A(f)` comes from a finite root chart. -/
theorem exists_of (x : factorialRootChart A f) : ∃ i y, of A f i y = x := by
  obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨i, y, of_apply i y⟩

/-- The roots are compatible: for $`i \le j`, $`u_j^{(j + 1)! / (i + 1)!} = u_i`. -/
theorem root_pow_factorial_div {i j : ℕ} (h : i ≤ j) :
    root A f j ^ ((j + 1)! / (i + 1)!) = root A f i := by
  rw [← of_root, ← of_root, ← of_factorialRootChartTransition h, factorialRootChartTransition_root,
    map_pow]

/-- Consecutive roots: $`u_{i+1}^{i + 2} = u_i`. -/
@[simp]
theorem root_succ_pow (i : ℕ) : root A f (i + 1) ^ (i + 2) = root A f i := by
  simpa [Nat.factorial_succ (i + 1), Nat.mul_div_cancel _ (Nat.factorial_pos (i + 1))] using
    root_pow_factorial_div (A := A) (f := f) (Nat.le_succ i)

/-- The root $`u_i` is a $`(i + 1)!`th root of {lean}`f`: $`u_i^{i + 1}! = f`. -/
@[simp]
theorem root_pow_factorial (i : ℕ) : root A f i ^ (i + 1)! = algebraMap A _ f := by
  rw [← of_root, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes]

/-- The first root is {lean}`f` itself: $`u_0 = f`, since $`(0 + 1)! = 1`. -/
@[simp]
theorem root_zero : root A f 0 = algebraMap A _ f := by
  simpa using root_pow_factorial (A := A) (f := f) 0

/-- *Extensionality.* Two {lean}`A`-algebra maps out of $`C_A(f)` agreeing on every root $`u_i` are
equal. -/
@[ext]
theorem algHom_ext {S : Type*} [Semiring S] [Algebra A S]
    {g₁ g₂ : factorialRootChart A f →ₐ[A] S} (h : ∀ i, g₁ (root A f i) = g₂ (root A f i)) :
    g₁ = g₂ :=
  DirectLimit.Algebra.hom_ext _ fun i => AdjoinRoot.algHom_ext (h i)

/-- The finite charts embed into $`C_A(f)`: every insertion $`\iota_i` is injective, so nilpotents
of the finite charts survive in the colimit. -/
theorem of_injective (i : ℕ) : Function.Injective (of A f i) := fun x y hxy =>
  DirectLimit.mk_injective (factorialRootChartTransition A f) (fun i j h => by
    rw [factorialRootChartTransition_def]
    exact rootChartTransition_injective _) i (by rwa [of_apply, of_apply] at hxy)

/-- The coefficient map $`A \to C_A(f)` is injective, for every commutative ring {lean}`A` and every
{lean}`f`. It factors through the first chart $`A[t]/(t - f)`. -/
instance instFaithfulSMul : FaithfulSMul A (factorialRootChart A f) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [← (of A f 0).comp_algebraMap]
    exact (of_injective 0).comp (FaithfulSMul.algebraMap_injective A _)

section OfRootChart

/-! ### Every finite root chart in the factorial colimit -/

/-- For $`n \mid (i + 1)!` and $`i \le j`, the powers $`u_i^{(i + 1)! / n}` and
$`u_j^{(j + 1)! / n}` agree: both are the image of the root of $`A[t]/(t^n - f)`. -/
private theorem root_pow_factorial_div_of_le {n i j : ℕ} (hn : n ∣ (i + 1)!)
    (hij : i ≤ j) : root A f j ^ ((j + 1)! / n) = root A f i ^ ((i + 1)! / n) := by
  rw [← root_pow_factorial_div hij, ← pow_mul,
    Nat.div_mul_div (Nat.factorial_dvd_factorial (Nat.succ_le_succ hij)) hn]

/-- For $`n \mid (i + 1)!` and $`n \mid (j + 1)!`, the powers $`u_i^{(i + 1)! / n}` and
$`u_j^{(j + 1)! / n}` agree. -/
private theorem root_pow_factorial_div_eq {n i j : ℕ} (hi : n ∣ (i + 1)!)
    (hj : n ∣ (j + 1)!) : root A f i ^ ((i + 1)! / n) = root A f j ^ ((j + 1)! / n) := by
  rcases le_total i j with hij | hji
  · exact (root_pow_factorial_div_of_le hi hij).symm
  · exact root_pow_factorial_div_of_le hj hji

variable (A f) in
/-- For $`n \ne 0`, the extension $`e_n : A[t]/(t^n - f) \to C_A(f)` of the {lean}`n`th root chart
into the factorial root chart: the divisibility transition to the chart of exponent
$`n! = (n - 1 + 1)!` followed by its insertion. It does not depend on the chosen factorial multiple
of {lean}`n` ({forward}`TauCeti.factorialRootChart.ofRootChart_eq_comp`), and at the factorial
exponents it is the insertion $`\iota_i`
({forward}`TauCeti.factorialRootChart.ofRootChart_factorial`). -/
noncomputable def ofRootChart (n : ℕ) [NeZero n] : rootChart A f n →ₐ[A] factorialRootChart A f :=
  (of A f (n - 1)).comp (rootChartTransition A f (Nat.dvd_factorial_sub_one_add_one n))

/-- For $`n \mid (i + 1)!`, the extension $`e_n` sends the root of $`A[t]/(t^n - f)` to
$`u_i^{(i + 1)! / n}`. -/
theorem ofRootChart_root {n : ℕ} [NeZero n] (i : ℕ) (h : n ∣ (i + 1)!) :
    ofRootChart A f n (AdjoinRoot.root _) = root A f i ^ ((i + 1)! / n) := by
  rw [ofRootChart, AlgHom.comp_apply, rootChartTransition_root, map_pow, of_root,
    root_pow_factorial_div_eq (Nat.dvd_factorial_sub_one_add_one n) h]

/-- The extension $`e_n` fixes constants: $`e_n a = a` for $`a \in A`. -/
@[simp]
theorem ofRootChart_of (n : ℕ) [NeZero n] (a : A) :
    ofRootChart A f n (AdjoinRoot.of _ a) = algebraMap A _ a :=
  (ofRootChart A f n).commutes a

/-- The extension $`e_n` is the insertion of any factorial chart of exponent divisible by {lean}`n`:
$`e_n = \iota_i \circ j_{n,(i+1)!}` whenever $`n \mid (i + 1)!`. -/
theorem ofRootChart_eq_comp {n : ℕ} [NeZero n] (i : ℕ) (h : n ∣ (i + 1)!) :
    ofRootChart A f n = (of A f i).comp (rootChartTransition A f h) :=
  AdjoinRoot.algHom_ext <| by
    rw [ofRootChart_root i h, AlgHom.comp_apply, rootChartTransition_root, map_pow, of_root]

/-- At the factorial exponent $`(i + 1)!`, the extension is the insertion: $`e_{(i+1)!} = \iota_i`.
-/
@[simp]
theorem ofRootChart_factorial (i : ℕ) : ofRootChart A f (i + 1)! = of A f i := by
  rw [ofRootChart_eq_comp i dvd_rfl, rootChartTransition_self, AlgHom.comp_id]

/-- The extensions are compatible with the divisibility transitions: $`e_N \circ j_n,N = e_n` for
$`n \mid N`. -/
theorem ofRootChart_comp_rootChartTransition {n N : ℕ} [NeZero n] [NeZero N] (h : n ∣ N) :
    (ofRootChart A f N).comp (rootChartTransition A f h) = ofRootChart A f n := by
  rw [ofRootChart_eq_comp (N - 1) (Nat.dvd_factorial_sub_one_add_one N),
    AlgHom.comp_assoc, rootChartTransition_comp_rootChartTransition, ← ofRootChart_eq_comp]

/-- The extensions are compatible with the divisibility transitions, elementwise. -/
@[simp]
theorem ofRootChart_rootChartTransition {n N : ℕ} [NeZero n] [NeZero N] (h : n ∣ N)
    (x : rootChart A f n) :
    ofRootChart A f N (rootChartTransition A f h x) = ofRootChart A f n x := by
  rw [← AlgHom.comp_apply, ofRootChart_comp_rootChartTransition]

/-- Every finite root chart $`A[t]/(t^n - f)`, $`n \ne 0`, embeds into $`C_A(f)`. -/
theorem ofRootChart_injective (n : ℕ) [NeZero n] : Function.Injective (ofRootChart A f n) := by
  rw [ofRootChart, AlgHom.coe_comp]
  exact (of_injective _).comp (rootChartTransition_injective _)

end OfRootChart

section Lift

variable {S : Type*} [Ring S] [Algebra A S] {r : ℕ → S}

/-- The {lean}`A`-algebra map out of the {lean}`i`th chart sending its root to $`r_i`. -/
private noncomputable def liftLevel (h0 : r 0 = algebraMap A S f)
    (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) : rootChart A f (i + 1)! →ₐ[A] S :=
  (AdjoinRoot.algHomEquiv S _).symm ⟨r i, by
    rw [map_sub, aeval_X_pow, aeval_C, pow_succ_factorial_eq h0 hr i, sub_self]⟩

private theorem liftLevel_root (h0 : r 0 = algebraMap A S f)
    (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) :
    liftLevel h0 hr i (AdjoinRoot.root _) = r i :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

variable (r) in
/-- *The universal property of $`C_A(f)`.* A system $`r_i` in an {lean}`A`-algebra {lean}`S` with
$`r_0 = f` and $`r_{i+1}^{i + 2} = r_i` (so that $`r_i^{i + 1}! = f`) defines the {lean}`A`-algebra
map $`C_A(f) \to S` sending each root $`u_i` to $`r_i`. -/
noncomputable def lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) :
    factorialRootChart A f →ₐ[A] S :=
  DirectLimit.Algebra.lift _ _ S (liftLevel h0 hr) fun i j h =>
    DFunLike.congr_fun (AdjoinRoot.algHom_ext
      (g₁ := (liftLevel h0 hr j).comp (factorialRootChartTransition A f i j h))
      (g₂ := liftLevel h0 hr i) (by
        rw [AlgHom.comp_apply, factorialRootChartTransition_root, map_pow, liftLevel_root,
          liftLevel_root, pow_succ_factorial_div_succ_factorial_eq hr h]))

/-- The universal map sends the root $`u_i` to $`r_i`. -/
@[simp]
theorem lift_root (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i) (i : ℕ) :
    lift r h0 hr (root A f i) = r i :=
  (DirectLimit.Algebra.lift_of _ _ _ i _).trans (liftLevel_root h0 hr i)

/-- *Uniqueness.* An {lean}`A`-algebra map $`C_A(f) \to S` sending every root $`u_i` to $`r_i` is
the universal map. -/
theorem eq_lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i)
    {g : factorialRootChart A f →ₐ[A] S} (hg : ∀ i, g (root A f i) = r i) :
    g = lift r h0 hr :=
  algHom_ext fun i => by rw [hg, lift_root]

/-- Postcomposing the universal map with an {lean}`A`-algebra map $`k : S \to T` gives the universal
map of the system $`k \circ r`. -/
theorem comp_lift (h0 : r 0 = algebraMap A S f) (hr : ∀ i, r (i + 1) ^ (i + 2) = r i)
    {T : Type*} [Ring T] [Algebra A T] (k : S →ₐ[A] T) :
    k.comp (lift r h0 hr) =
      lift (k ∘ r) (by simp [h0]) (fun i => by simp [← map_pow, hr]) :=
  eq_lift _ _ fun i => by rw [AlgHom.comp_apply, lift_root, Function.comp_apply]

end Lift

section Coaction

/-! ### The universal coaction of the unity-root colimit -/

variable (A f)

/-- The universal coaction $`\rho_f : C_A(f) \to C_A(1) \otimes_{A} C_A(f)` of the unity-root
colimit $`H_A = C_A(1)` on the factorial root chart: the {lean}`A`-algebra map with
$`\rho_f(u_i) = h_i \otimes u_i`, where $`h_i` are the roots of $`C_A(1)`. It is the colimit of the
finite root-chart coactions {name}`TauCeti.rootChartCoaction`
({forward}`TauCeti.factorialRootChart.coaction_of`), the coordinate ring map of the action of
$`\lim \mu_n` on the infinite root chart scaling every root. At $`f = 1` it is the comultiplication
of $`H_A`. -/
noncomputable def coaction :
    factorialRootChart A f →ₐ[A] factorialRootChart A 1 ⊗[A] factorialRootChart A f :=
  lift (fun i => root A 1 i ⊗ₜ root A f i)
    (by simp only [root_zero, map_one, Algebra.TensorProduct.algebraMap_apply'])
    (fun i => by rw [Algebra.TensorProduct.tmul_pow, root_succ_pow, root_succ_pow])

/-- The augmentation $`\varepsilon_A : C_A(1) \to A` of the unity-root colimit: the
{lean}`A`-algebra map sending every root $`h_i` to $`1`, the coordinate ring map of the unit point
of $`\lim \mu_n`. It is the counit of the universal coaction
{name}`TauCeti.factorialRootChart.coaction`. -/
noncomputable def counit : factorialRootChart A 1 →ₐ[A] A :=
  lift (fun _ => 1) (map_one _).symm fun _ => one_pow _

variable {A f}

/-- The universal coaction sends the root $`u_i` to $`h_i \otimes u_i`. -/
@[simp]
theorem coaction_root (i : ℕ) : coaction A f (root A f i) = root A 1 i ⊗ₜ root A f i :=
  lift_root _ _ i

/-- The universal coaction fixes constants: $`\rho_f(a) = 1 \otimes a`. -/
theorem coaction_algebraMap (a : A) :
    coaction A f (algebraMap A _ a) = 1 ⊗ₜ algebraMap A _ a := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- The universal coaction restricts on the {lean}`i`th finite chart to the root-chart coaction
$`\delta : A[t]/(t^{(i + 1)!} - f) \to A[h]/(h^{(i + 1)!} - 1) \otimes_{A} A[t]/(t^{(i + 1)!} - f)`:
$`\rho_f \circ \iota_i = (\iota_i \otimes \iota_i) \circ \delta`. -/
theorem coaction_comp_of (i : ℕ) :
    (coaction A f).comp (of A f i) =
      (Algebra.TensorProduct.map (of A 1 i) (of A f i)).comp (rootChartCoaction A f (i + 1)!) :=
  AdjoinRoot.algHom_ext <| by simp

/-- The universal coaction restricts on the {lean}`i`th finite chart to the root-chart coaction,
elementwise: $`\rho_f(\iota_i x) = (\iota_i \otimes \iota_i)(\delta x)`. -/
theorem coaction_of (i : ℕ) (x : rootChart A f (i + 1)!) :
    coaction A f (of A f i x) =
      Algebra.TensorProduct.map (of A 1 i) (of A f i) (rootChartCoaction A f (i + 1)! x) := by
  rw [← AlgHom.comp_apply, coaction_comp_of, AlgHom.comp_apply]

variable (A) in
/-- The augmentation sends every root $`h_i` of the unity-root colimit to $`1`. -/
@[simp]
theorem counit_root (i : ℕ) : counit A (root A 1 i) = 1 :=
  lift_root _ _ i

variable (A) in
/-- The augmentation $`C_A(1) \to A` is surjective, for every commutative ring {lean}`A`: it is a
retraction of the coefficient map. -/
theorem counit_surjective : Function.Surjective (counit A) :=
  fun a => ⟨algebraMap A _ a, (counit A).commutes a⟩

/-- *Counitality.* The augmentation is a counit for the universal coaction: the composite
$`C_A(f) \to C_A(1) \otimes_{A} C_A(f) \to A \otimes_{A} C_A(f) \simeq C_A(f)` of $`\rho_f`,
$`\varepsilon_A \otimes id` and the left unitor is the identity. -/
theorem lid_comp_map_counit_comp_coaction :
    (Algebra.TensorProduct.lid A (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (counit A) (AlgHom.id A _)).comp (coaction A f)) =
      AlgHom.id A _ :=
  algHom_ext fun i => by simp

/-- The universal coaction is injective, for every commutative ring {lean}`A` and every {lean}`f`:
the counit gives it a left inverse. -/
theorem coaction_injective : Function.Injective (coaction A f) :=
  Function.LeftInverse.injective (g := (Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map (counit A) (AlgHom.id A _))) fun x => by
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc, lid_comp_map_counit_comp_coaction,
      AlgHom.id_apply]

variable (A) in
/-- *Right counitality* of the comultiplication $`\Delta_A = \rho_1` of the unity-root colimit: the
composite $`C_A(1) \to C_A(1) \otimes_{A} C_A(1) \to C_A(1) \otimes_{A} A \simeq C_A(1)` of
$`\Delta_A`, $`id \otimes \varepsilon_A` and the right unitor is the identity. -/
theorem rid_comp_map_id_counit_comp_coaction :
    (Algebra.TensorProduct.rid A A (factorialRootChart A (1 : A))).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id A _) (counit A)).comp (coaction A 1)) =
      AlgHom.id A _ :=
  algHom_ext fun i => by simp

/-- *Coassociativity.* The universal coaction is coassociative for the comultiplication
$`\Delta_A = \rho_1` of the unity-root colimit: the two maps
$`C_A(f) \to C_A(1) \otimes_{A} (C_A(1) \otimes_{A} C_A(f))` given by
$`(\Delta_A \otimes id) \circ \rho_f` followed by the associator, and by
$`(id \otimes \rho_f) \circ \rho_f`, agree. -/
theorem assoc_comp_map_coaction_comp_coaction :
    (Algebra.TensorProduct.assoc A A A _ _ (factorialRootChart A f)).toAlgHom.comp
        ((Algebra.TensorProduct.map (coaction A 1) (AlgHom.id A _)).comp (coaction A f)) =
      (Algebra.TensorProduct.map (AlgHom.id A _) (coaction A f)).comp (coaction A f) :=
  algHom_ext fun i => by simp

end Coaction

section Antipode

/-! ### The antipode of the unity-root colimit -/

variable (A) in
/-- Every root $`h_i` of the unity-root colimit $`C_A(1)` is a unit, with inverse
$`h_i^{(i + 1)! - 1}`. -/
@[simp]
theorem root_mul_root_pow_factorial_sub_one (i : ℕ) :
    root A 1 i * root A 1 i ^ ((i + 1)! - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (Nat.factorial_pos _), root_pow_factorial, map_one]

variable (A) in
/-- Every root $`h_i` of the unity-root colimit $`C_A(1)` is a unit, with inverse
$`h_i^{(i + 1)! - 1}`; commuted form of {name}`root_mul_root_pow_factorial_sub_one`. -/
@[simp]
theorem root_pow_factorial_sub_one_mul_root (i : ℕ) :
    root A 1 i ^ ((i + 1)! - 1) * root A 1 i = 1 := by
  rw [mul_comm, root_mul_root_pow_factorial_sub_one]

/-- The inverses $`h_i^{-1} = h_i^{(i + 1)! - 1}` form a compatible system of roots of $`1`. -/
private theorem root_pow_factorial_sub_one_succ_pow (i : ℕ) :
    (root A 1 (i + 1) ^ ((i + 2)! - 1)) ^ (i + 2) = root A 1 i ^ ((i + 1)! - 1) := by
  refine inv_unique ?_ (root_mul_root_pow_factorial_sub_one A i)
  rw [← root_succ_pow, ← mul_pow, root_mul_root_pow_factorial_sub_one, one_pow]

variable (A) in
/-- The antipode $`S_A : C_A(1) \to C_A(1)` of the unity-root colimit: the {lean}`A`-algebra map
inverting every root, $`S_A(h_i) = h_i^{-1} = h_i^{(i + 1)! - 1}`. It is the coordinate ring map of
inversion on $`\lim \mu_n`. -/
noncomputable def antipode : factorialRootChart A 1 →ₐ[A] factorialRootChart A 1 :=
  lift (fun i => root A 1 i ^ ((i + 1)! - 1)) (by simp) root_pow_factorial_sub_one_succ_pow

variable (A) in
/-- The antipode sends the root $`h_i` to $`h_i^{(i + 1)! - 1}`. -/
@[simp]
theorem antipode_root (i : ℕ) : antipode A (root A 1 i) = root A 1 i ^ ((i + 1)! - 1) :=
  lift_root _ _ i

variable (A) in
/-- The antipode sends the root $`h_i` to its inverse: $`h_i S_A(h_i) = 1`. -/
theorem root_mul_antipode_root (i : ℕ) : root A 1 i * antipode A (root A 1 i) = 1 := by
  rw [antipode_root, root_mul_root_pow_factorial_sub_one]

variable (A) in
/-- *Left antipode law.* Multiplication after $`(S_A \otimes id) \circ \Delta_A` is the coefficient
map after the augmentation: $`m \circ (S_A \otimes id) \circ \Delta_A = \eta \circ \varepsilon_A` as
{lean}`A`-algebra maps $`C_A(1) \to C_A(1)`. -/
theorem lmul'_comp_map_antipode_id_comp_coaction :
    (Algebra.TensorProduct.lmul' A).comp
        ((Algebra.TensorProduct.map (antipode A) (AlgHom.id A _)).comp (coaction A 1)) =
      (Algebra.ofId A (factorialRootChart A (1 : A))).comp (counit A) :=
  algHom_ext fun i => by simp

variable (A) in
/-- *Right antipode law.* Multiplication after $`(id \otimes S_A) \circ \Delta_A` is the coefficient
map after the augmentation: $`m \circ (id \otimes S_A) \circ \Delta_A = \eta \circ \varepsilon_A` as
{lean}`A`-algebra maps $`C_A(1) \to C_A(1)`. -/
theorem lmul'_comp_map_id_antipode_comp_coaction :
    (Algebra.TensorProduct.lmul' A).comp
        ((Algebra.TensorProduct.map (AlgHom.id A _) (antipode A)).comp (coaction A 1)) =
      (Algebra.ofId A (factorialRootChart A (1 : A))).comp (counit A) :=
  algHom_ext fun i => by simp

variable (A) in
/-- The antipode is an involution: $`S_A \circ S_A = id`. -/
theorem antipode_comp_antipode : (antipode A).comp (antipode A) = AlgHom.id A _ :=
  algHom_ext fun i => by
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    -- Both `S_A (S_A hᵢ)` and `hᵢ` are inverse to `S_A hᵢ`.
    refine inv_unique (x := antipode A (root A 1 i)) ?_ ?_
    · rw [← map_mul, root_mul_antipode_root, map_one]
    · rw [mul_comm, root_mul_antipode_root]

/-- The antipode is an involution, elementwise: $`S_A(S_A(x)) = x`. -/
@[simp]
theorem antipode_antipode (x : factorialRootChart A 1) : antipode A (antipode A x) = x := by
  rw [← AlgHom.comp_apply, antipode_comp_antipode, AlgHom.id_apply]

end Antipode

section HopfAlgebra

/-! ### The Hopf algebra structure of the unity-root colimit -/

variable (A) in
/-- *Cocommutativity* of the comultiplication $`\Delta_A = \rho_1` of the unity-root colimit: the
tensor symmetry of $`C_A(1) \otimes_{A} C_A(1)` fixes $`\Delta_A`, since every root $`h_i` is sent
to $`h_i \otimes h_i`. -/
theorem comm_comp_coaction :
    (Algebra.TensorProduct.comm A _ _).toAlgHom.comp (coaction A 1) = coaction A (1 : A) :=
  algHom_ext fun i => by simp

variable (A) in
/-- The bialgebra structure on the unity-root colimit $`H_A = C_A(1)`, the coordinate ring of
$`\lim \mu_n`: its comultiplication is $`\Delta_A = \rho_1`
({name}`TauCeti.factorialRootChart.coaction`) and its counit is the augmentation $`\varepsilon_A`
({name}`TauCeti.factorialRootChart.counit`), on the algebra structure of $`C_A(1)`.

This is a named value, not a global instance: $`C_A(1)` is also the root chart $`C_A(f)` at
$`f = 1`, used throughout as a ring with no coalgebra structure, so callers install it with
{tactic}`letI` or {lit}`attribute [local instance]`. Its body is exposed so that the algebra
structure it stores is definitionally that of $`C_A(1)` for importers, as the convolution product on
{lean}`A`-algebra maps out of $`C_A(1)` requires. -/
@[expose, instance_reducible]
noncomputable def bialgebra : Bialgebra A (factorialRootChart A (1 : A)) :=
  Bialgebra.ofAlgHom (coaction A 1) (counit A) assoc_comp_map_coaction_comp_coaction
    (algHom_ext fun i => by simp) (algHom_ext fun i => by simp)

variable (A) in
/-- The comultiplication of {name}`TauCeti.factorialRootChart.bialgebra` is $`\Delta_A = \rho_1`, as
an {lean}`A`-algebra map. -/
theorem bialgebra_comulAlgHom :
    letI := bialgebra A
    Bialgebra.comulAlgHom A (factorialRootChart A (1 : A)) = coaction A 1 :=
  rfl

variable (A) in
/-- The counit of {name}`TauCeti.factorialRootChart.bialgebra` is the augmentation $`\varepsilon_A`,
as an {lean}`A`-algebra map. -/
theorem bialgebra_counitAlgHom :
    letI := bialgebra A
    Bialgebra.counitAlgHom A (factorialRootChart A (1 : A)) = counit A :=
  rfl

/-- The comultiplication of {name}`TauCeti.factorialRootChart.bialgebra` is $`\Delta_A = \rho_1`,
elementwise. -/
@[simp]
theorem bialgebra_comul_apply (x : factorialRootChart A 1) :
    letI := bialgebra A
    Coalgebra.comul (R := A) x = coaction A 1 x :=
  rfl

/-- The counit of {name}`TauCeti.factorialRootChart.bialgebra` is the augmentation $`\varepsilon_A`,
elementwise. -/
@[simp]
theorem bialgebra_counit_apply (x : factorialRootChart A 1) :
    letI := bialgebra A
    Coalgebra.counit (R := A) x = counit A x :=
  rfl

variable (A) in
/-- The unity-root colimit is a cocommutative coalgebra for
{name}`TauCeti.factorialRootChart.bialgebra`
({name}`TauCeti.factorialRootChart.comm_comp_coaction`). -/
theorem isCocomm_bialgebra :
    letI := bialgebra A
    Coalgebra.IsCocomm A (factorialRootChart A (1 : A)) :=
  letI := bialgebra A
  ⟨LinearMap.ext fun x => by
    simpa [← Algebra.TensorProduct.comm_toLinearEquiv] using congr($(comm_comp_coaction A) x)⟩

/-- For the bialgebra {name}`TauCeti.factorialRootChart.bialgebra`, the convolution product of two
{lean}`B`-points $`p, q : C_A(1) \to B` of $`\lim \mu_n` multiplies their values on every root:
$`(p * q)(h_i) = p(h_i) q(h_i)`, since $`\Delta_A(h_i) = h_i \otimes h_i`. -/
@[simp]
theorem convMul_apply_root {B : Type*} [CommSemiring B] [Algebra A B]
    (p q : WithConv (factorialRootChart A 1 →ₐ[A] B)) (i : ℕ) :
    letI := bialgebra A
    (p * q) (root A 1 i) = p (root A 1 i) * q (root A 1 i) := by
  let := bialgebra A
  simp [AlgHom.convMul_apply]

/-- For the bialgebra {name}`TauCeti.factorialRootChart.bialgebra`, the convolution identity, the
{lean}`B`-point $`\eta_B \circ \varepsilon_A` of $`\lim \mu_n`, takes the value $`1` on every root
$`h_i`. -/
@[simp]
theorem convOne_apply_root {B : Type*} [CommSemiring B] [Algebra A B] (i : ℕ) :
    letI := bialgebra A
    (1 : WithConv (factorialRootChart A 1 →ₐ[A] B)) (root A 1 i) = 1 := by
  let := bialgebra A
  simp

variable (A) in
/-- The Hopf algebra structure on the unity-root colimit $`H_A = C_A(1)`, the coordinate ring of the
group scheme $`\lim \mu_n`: the bialgebra {name}`TauCeti.factorialRootChart.bialgebra`, with
antipode $`S_A` ({name}`TauCeti.factorialRootChart.antipode`) inverting every root.

Like {name}`TauCeti.factorialRootChart.bialgebra`, this is a named value, not a global instance. -/
@[expose, instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra A (factorialRootChart A (1 : A)) :=
  letI := bialgebra A
  HopfAlgebra.ofAlgHom (antipode A)
    (by rw [← Algebra.TensorProduct.lmul'_comp_map, AlgHom.comp_assoc, bialgebra_comulAlgHom,
          bialgebra_counitAlgHom]
        exact lmul'_comp_map_antipode_id_comp_coaction A)
    (by rw [← Algebra.TensorProduct.lmul'_comp_map, AlgHom.comp_assoc, bialgebra_comulAlgHom,
          bialgebra_counitAlgHom]
        exact lmul'_comp_map_id_antipode_comp_coaction A)

variable (A) in
/-- The underlying bialgebra of {name}`TauCeti.factorialRootChart.hopfAlgebra` is
{name}`TauCeti.factorialRootChart.bialgebra`. -/
theorem hopfAlgebra_toBialgebra : (hopfAlgebra A).toBialgebra = bialgebra A :=
  rfl

variable (A) in
/-- The antipode of {name}`TauCeti.factorialRootChart.hopfAlgebra` is the linear map underlying
$`S_A`. -/
theorem hopfAlgebra_antipode :
    letI := hopfAlgebra A
    HopfAlgebra.antipode A = (antipode A).toLinearMap :=
  rfl

/-- The antipode of {name}`TauCeti.factorialRootChart.hopfAlgebra` is $`S_A`, elementwise. -/
@[simp]
theorem hopfAlgebra_antipode_apply (x : factorialRootChart A 1) :
    letI := hopfAlgebra A
    HopfAlgebra.antipode A x = antipode A x :=
  rfl

end HopfAlgebra

end factorialRootChart

end Factorial

end TauCeti
