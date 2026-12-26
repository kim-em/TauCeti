/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.RootChart.Colimit
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The divisibility colimit of affine root charts

For a commutative ring $`A`, an element $`f \in A` and $`n \in \mathbb{N}`, write
$`B_n = A[t]/(t^n - f)` for the affine root chart ({name}`TauCeti.rootChart`), and for $`n \mid N`
write $`j_n,N : B_n \to B_N`, $`t_n \mapsto t_N^{N / n}`, for the divisibility transition
({name}`TauCeti.rootChartTransition`).

The positive integers ordered by divisibility ({name}`TauCeti.RamificationIndex`) form a directed
partial order, and the root charts with the divisibility transitions form a directed system over it.
Its direct limit $`D_A(f) = \operatorname{colim}_{n \mid N} B_n`
({forward}`TauCeti.divisibilityRootChart`) is the coordinate ring of the infinite root chart indexed
by all positive exponents: it carries roots $`v_n` with $`v_n^n = f` and $`v_N^{N / n} = v_n` for
$`n \mid N`, every finite chart embeds into it, and algebra maps out of it are determined by their
values on the roots. Nothing is assumed of $`A` or $`f`: the zero ring, nonunit and nilpotent $`f`,
and exponents divisible by a residue characteristic are all allowed, and nilpotents of the finite
charts survive in the colimit.

Since every positive integer divides a factorial, the factorial exponents $`(i + 1)!` are cofinal,
and $`D_A(f)` is canonically isomorphic to the factorial root chart
$`C_A(f) = \operatorname{colim}_i B_{(i + 1)!}` ({name}`TauCeti.factorialRootChart`): the
isomorphism {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart` sends the $`n`th chart
into $`C_A(f)` by the extension {name}`TauCeti.factorialRootChart.ofRootChart`, and its inverse
sends the $`i`th factorial chart into the chart of any exponent divisible by $`(i + 1)!`. The
factorial model is convenient for constructions along $`\mathbb{N}`, while the divisibility model
keeps every finite chart and every transition visible.

## Main definitions

* {forward}`TauCeti.divisibilityRootChartTransition`: the transitions $`B_n \to B_N` for
  $`n \mid N`.
* {forward}`TauCeti.divisibilityRootChart`: the direct limit $`D_A(f)` of all positive root charts.
* {forward}`TauCeti.divisibilityRootChart.of`: the insertion $`\kappa_n : B_n \to D_A(f)`.
* {forward}`TauCeti.divisibilityRootChart.root`: the root $`v_n`, the image of $`t_n`.
* {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart`: the isomorphism
  $`D_A(f) \simeq C_A(f)`.

## Main results

* {forward}`TauCeti.divisibilityRootChart.root_pow_exponent`: $`v_n^n = f`.
* {forward}`TauCeti.divisibilityRootChart.root_pow_exponent_div`: $`v_N^{N / n} = v_n` for
  $`n \mid N`.
* {forward}`TauCeti.divisibilityRootChart.algHom_ext`: algebra maps out of $`D_A(f)` agreeing on
  every $`v_n` are equal.
* {forward}`TauCeti.divisibilityRootChart.of_injective`: every finite chart embeds into $`D_A(f)`.
* {forward}`TauCeti.divisibilityRootChart.instFaithfulSMul`: the coefficient map $`A \to D_A(f)` is
  injective.
* {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart_of`,
  {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart_of_of_dvd`,
  {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart_symm_of`: the isomorphism on the
  finite charts, $`\kappa_n(x) \mapsto e_n(x) = \iota_i(j_{n,(i+1)!}(x))` for $`n \mid (i + 1)!`,
  and $`\iota_i(x) \mapsto \kappa_n(j_{(i+1)!,n}(x))` for $`(i + 1)! \mid n`.
* {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart_root`,
  {forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart_symm_root`:
  $`v_n \mapsto u_i^{(i + 1)! / n}` for $`n \mid (i + 1)!`, and $`u_i \mapsto v_{(i + 1)!}`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, Proposition 3.5, Remark 3.6
  and §3.1: the colimit of the root charts $`A[t]/(t^n - f)` over the positive integers ordered by
  divisibility, the local model of the infinite root stack.
-/

public section

open Polynomial
open scoped Nat

namespace TauCeti

variable (A : Type*) [CommRing A] (f : A)

/-! ### The divisibility root chart colimit -/

/-- The transition $`A[t]/(t^n - f) \to A[t]/(t^N - f)` for indices $`n \le N`, that is,
$`n \mid N`: the divisibility transition {name}`TauCeti.rootChartTransition`. -/
noncomputable def divisibilityRootChartTransition (n N : RamificationIndex) (h : n ≤ N) :
    rootChart A f n.toPNat →ₐ[A] rootChart A f N.toPNat :=
  rootChartTransition A f (PNat.dvd_iff.1 (RamificationIndex.le_iff_dvd.1 h))

/-- The transition along $`n \le N` is the divisibility transition along $`n \mid N`. -/
theorem divisibilityRootChartTransition_def (n N : RamificationIndex) (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h =
      rootChartTransition A f (PNat.dvd_iff.1 (RamificationIndex.le_iff_dvd.1 h)) :=
  (rfl)

variable {A f} in
/-- The transition along $`n \le N` sends the root $`t_n` to $`t_N^{N / n}`. -/
@[simp]
theorem divisibilityRootChartTransition_root {n N : RamificationIndex} (h : n ≤ N) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.root _) =
      AdjoinRoot.root _ ^ ((N.toPNat : ℕ) / n.toPNat) :=
  rootChartTransition_root _

variable {A f} in
/-- The transitions fix constants. -/
@[simp]
theorem divisibilityRootChartTransition_of {n N : RamificationIndex} (h : n ≤ N) (a : A) :
    divisibilityRootChartTransition A f n N h (AdjoinRoot.of _ a) = AdjoinRoot.of _ a :=
  rootChartTransition_of _ a

/-- The divisibility transitions form a directed system: they are the identity for $`n = N` and
compose. -/
instance : DirectedSystem (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f · · ·) where
  map_self n x := by
    rw [divisibilityRootChartTransition_def, rootChartTransition_self, AlgHom.id_apply]
  map_map _ _ _ _ _ x := by
    simp only [divisibilityRootChartTransition_def, rootChartTransition_rootChartTransition]

/-- The divisibility root chart $`D_A(f) = \operatorname{colim}_{n \mid N} A[t]/(t^n - f)`, the
direct limit of the affine root charts of all positive exponents along the divisibility transitions.
Like the factorial root chart {name}`TauCeti.factorialRootChart`, to which it is isomorphic
({forward}`TauCeti.divisibilityRootChart.equivFactorialRootChart`), it is the coordinate ring of the
infinite root chart of {lean}`f` over $`\operatorname{Spec} A`. -/
abbrev divisibilityRootChart : Type _ :=
  DirectLimit (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f)

namespace divisibilityRootChart

/-- The insertion $`\kappa_n : A[t]/(t^n - f) \to D_A(f)` of the root chart of exponent {lean}`n`.
-/
noncomputable def of (n : RamificationIndex) :
    rootChart A f n.toPNat →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.of (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f) n

/-- The root $`v_n \in D_A(f)`, the image of the root of $`A[t]/(t^n - f)`. -/
noncomputable def root (n : RamificationIndex) : divisibilityRootChart A f :=
  of A f n (AdjoinRoot.root _)

variable {A f}

/-- The insertion of the chart of exponent {lean}`n` sends its root to $`v_n`. -/
@[simp]
theorem of_root (n : RamificationIndex) : of A f n (AdjoinRoot.root _) = root A f n :=
  (rfl)

/-- The insertions fix constants: $`\kappa_n a = a` for $`a \in A`. -/
@[simp]
theorem of_of (n : RamificationIndex) (a : A) : of A f n (AdjoinRoot.of _ a) = algebraMap A _ a :=
  -- `AdjoinRoot.of` is `algebraMap` by definition (`AdjoinRoot.algebraMap_eq`).
  (of A f n).commutes a

/-- The insertions are compatible with the transitions: $`\kappa_N \circ j_n,N = \kappa_n` for
$`n \mid N`. -/
@[simp]
theorem of_divisibilityRootChartTransition {n N : RamificationIndex} (h : n ≤ N)
    (x : rootChart A f n.toPNat) :
    of A f N (divisibilityRootChartTransition A f n N h x) = of A f n x :=
  DirectLimit.Algebra.of_f (G := fun n : RamificationIndex => rootChart A f n.toPNat)
    (f := divisibilityRootChartTransition A f) h x

/-- The insertions are compatible with the divisibility transitions
{name}`TauCeti.rootChartTransition`: $`\kappa_N \circ j_n,N = \kappa_n` for $`n \mid N`. -/
@[simp]
theorem of_rootChartTransition {n N : RamificationIndex} (h : (n.toPNat : ℕ) ∣ N.toPNat)
    (x : rootChart A f n.toPNat) :
    of A f N (rootChartTransition A f h x) = of A f n x :=
  of_divisibilityRootChartTransition (RamificationIndex.le_iff_dvd.2 (PNat.dvd_iff.2 h)) x

/-- The insertion $`\kappa_n` sends {lean}`y` to its class
{lean}`(⟦⟨n, y⟩⟧ : divisibilityRootChart A f)` in the direct limit. -/
theorem of_apply (n : RamificationIndex) (y : rootChart A f n.toPNat) : of A f n y = ⟦⟨n, y⟩⟧ :=
  DirectLimit.Algebra.of_apply (fun n : RamificationIndex => rootChart A f n.toPNat)
    (divisibilityRootChartTransition A f) n y

/-- Every element of $`D_A(f)` comes from a finite root chart. -/
theorem exists_of (x : divisibilityRootChart A f) : ∃ n y, of A f n y = x := by
  obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, y, of_apply n y⟩

/-- The roots are compatible: for $`n \mid N`, $`v_N^{N / n} = v_n`. -/
theorem root_pow_exponent_div {n N : RamificationIndex} (h : n ≤ N) :
    root A f N ^ ((N.toPNat : ℕ) / n.toPNat) = root A f n := by
  rw [← of_root, ← of_root, ← of_divisibilityRootChartTransition h,
    divisibilityRootChartTransition_root, map_pow]

/-- The root $`v_n` is an {lean}`n`th root of {lean}`f`: $`v_n^n = f`. -/
@[simp]
theorem root_pow_exponent (n : RamificationIndex) :
    root A f n ^ (n.toPNat : ℕ) = algebraMap A _ f := by
  rw [← of_root, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes]

/-- The root of exponent $`1` is {lean}`f` itself: $`v_1 = f`. -/
@[simp]
theorem root_bot : root A f ⊥ = algebraMap A _ f := by
  simpa using root_pow_exponent (A := A) (f := f) ⊥

/-- *Extensionality.* Two {lean}`A`-algebra maps out of $`D_A(f)` agreeing on every root $`v_n` are
equal. -/
@[ext]
theorem algHom_ext {S : Type*} [Semiring S] [Algebra A S]
    {g₁ g₂ : divisibilityRootChart A f →ₐ[A] S} (h : ∀ n, g₁ (root A f n) = g₂ (root A f n)) :
    g₁ = g₂ :=
  DirectLimit.Algebra.hom_ext _ fun n => AdjoinRoot.algHom_ext (h n)

/-- The finite charts embed into $`D_A(f)`: every insertion $`\kappa_n` is injective, so nilpotents
of the finite charts survive in the colimit. -/
theorem of_injective (n : RamificationIndex) : Function.Injective (of A f n) := fun x y hxy =>
  DirectLimit.mk_injective (divisibilityRootChartTransition A f) (fun n N h => by
    rw [divisibilityRootChartTransition_def]
    exact rootChartTransition_injective _) n (by rwa [of_apply, of_apply] at hxy)

/-- The coefficient map $`A \to D_A(f)` is injective, for every commutative ring {lean}`A` and every
{lean}`f`. It factors through the chart $`A[t]/(t - f)` of exponent $`1`. -/
instance instFaithfulSMul : FaithfulSMul A (divisibilityRootChart A f) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [← (of A f ⊥).comp_algebraMap]
    exact (of_injective ⊥).comp (FaithfulSMul.algebraMap_injective A _)

/-! ### Comparison with the factorial root chart -/

variable (A f)

/-- The {lean}`A`-algebra map $`D_A(f) \to C_A(f)` restricting on the chart of exponent $`n` to the
extension {name}`TauCeti.factorialRootChart.ofRootChart` of that chart into the factorial root
chart. -/
private noncomputable def toFactorialRootChart :
    divisibilityRootChart A f →ₐ[A] factorialRootChart A f :=
  DirectLimit.Algebra.lift _ _ _ (fun n => factorialRootChart.ofRootChart A f n.toPNat)
    fun _ _ h x => by
      rw [divisibilityRootChartTransition_def, factorialRootChart.ofRootChart_rootChartTransition]

/-- The {lean}`A`-algebra map $`C_A(f) \to D_A(f)` restricting on the $`i`th factorial chart to the
insertion of the chart of exponent $`(i + 1)!`. -/
private noncomputable def ofFactorialRootChart :
    factorialRootChart A f →ₐ[A] divisibilityRootChart A f :=
  DirectLimit.Algebra.lift _ _ _
    (fun i => (of A f (RamificationIndex.factorial i)).comp
      (rootChartTransition A f (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i).symm)))
    fun i j h x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, factorialRootChartTransition_def,
        rootChartTransition_rootChartTransition,
        ← of_rootChartTransition (PNat.dvd_iff.1 (RamificationIndex.monotone_factorial h)),
        rootChartTransition_rootChartTransition]

private theorem toFactorialRootChart_of (n : RamificationIndex) (x : rootChart A f n.toPNat) :
    toFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.toPNat x :=
  DirectLimit.Algebra.lift_of _ _ _ _ _

private theorem ofFactorialRootChart_of (i : ℕ) {n : RamificationIndex} (h : (i + 1)! ∣ n.toPNat)
    (x : rootChart A f (i + 1)!) :
    ofFactorialRootChart A f (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) := by
  -- `factorialRootChart.of` is the direct-limit insertion, which `lift_of` evaluates.
  rw [factorialRootChart.of_apply, ← DirectLimit.Algebra.of_apply, ofFactorialRootChart,
    DirectLimit.Algebra.lift_of, AlgHom.comp_apply,
    ← of_rootChartTransition (N := n) (by rwa [RamificationIndex.coe_toPNat_factorial]),
    rootChartTransition_rootChartTransition]

/-- For $`n \mid (i + 1)!`, the map $`D_A(f) \to C_A(f)` sends $`v_n` to $`u_i^{(i + 1)! / n}`. -/
private theorem toFactorialRootChart_root {n : RamificationIndex} (i : ℕ)
    (h : (n.toPNat : ℕ) ∣ (i + 1)!) :
    toFactorialRootChart A f (root A f n) = factorialRootChart.root A f i ^ ((i + 1)! / n.toPNat) :=
  (toFactorialRootChart_of A f n _).trans (factorialRootChart.ofRootChart_root i h)

/-- The map $`D_A(f) \to C_A(f)` sends $`v_{(i + 1)!}` to $`u_i`. -/
private theorem toFactorialRootChart_root_factorial (i : ℕ) :
    toFactorialRootChart A f (root A f (RamificationIndex.factorial i)) =
      factorialRootChart.root A f i := by
  rw [toFactorialRootChart_root A f i (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i)),
    RamificationIndex.coe_toPNat_factorial, Nat.div_self (Nat.factorial_pos _), pow_one]

/-- The map $`C_A(f) \to D_A(f)` sends $`u_i` to $`v_{(i + 1)!}`. -/
private theorem ofFactorialRootChart_root (i : ℕ) :
    ofFactorialRootChart A f (factorialRootChart.root A f i) =
      root A f (RamificationIndex.factorial i) := by
  rw [← factorialRootChart.of_root, ofFactorialRootChart_of A f i
      (dvd_of_eq (RamificationIndex.coe_toPNat_factorial i).symm), rootChartTransition_root,
    map_pow, of_root, RamificationIndex.coe_toPNat_factorial, Nat.div_self (Nat.factorial_pos _),
    pow_one]

/-- The isomorphism $`D_A(f) \simeq C_A(f)` of the divisibility and factorial root charts, which
exists because the factorial exponents $`(i + 1)!` are cofinal among the positive integers ordered
by divisibility. It sends the chart of exponent $`n` into $`C_A(f)` by the extension
{name}`TauCeti.factorialRootChart.ofRootChart` ({forward}`equivFactorialRootChart_of`), and its
inverse sends the $`i`th factorial chart into the chart of any exponent divisible by $`(i + 1)!`
({forward}`equivFactorialRootChart_symm_of`). -/
noncomputable def equivFactorialRootChart :
    divisibilityRootChart A f ≃ₐ[A] factorialRootChart A f :=
  AlgEquiv.ofAlgHom (toFactorialRootChart A f) (ofFactorialRootChart A f)
    (factorialRootChart.algHom_ext fun i => by
      rw [AlgHom.comp_apply, ofFactorialRootChart_root, toFactorialRootChart_root_factorial,
        AlgHom.id_apply])
    (algHom_ext fun n => by
      -- The root `vₙ` goes to `uᵢ ^ (n! / n)` for `n! = (i + 1)!`, which comes back to
      -- `v_{n!} ^ (n! / n) = vₙ`.
      rw [AlgHom.comp_apply, toFactorialRootChart_root A f _
          (Nat.dvd_factorial_sub_one_add_one (n.toPNat : ℕ)), map_pow, ofFactorialRootChart_root,
        AlgHom.id_apply, ← RamificationIndex.coe_toPNat_factorial]
      exact root_pow_exponent_div (RamificationIndex.le_factorial_coe_toPNat_sub_one n))

variable {A f}

/-- The isomorphism $`D_A(f) \simeq C_A(f)` restricts on the chart of exponent {lean}`n` to the
extension $`e_n : A[t]/(t^n - f) \to C_A(f)`. -/
@[simp]
theorem equivFactorialRootChart_of (n : RamificationIndex) (x : rootChart A f n.toPNat) :
    equivFactorialRootChart A f (of A f n x) = factorialRootChart.ofRootChart A f n.toPNat x :=
  toFactorialRootChart_of A f n x

/-- For $`n \mid (i + 1)!`, the isomorphism $`D_A(f) \simeq C_A(f)` sends the chart of exponent
{lean}`n` into the {lean}`i`th factorial chart: $`\kappa_n(x) \mapsto \iota_i(j_{n,(i+1)!}(x))`. -/
theorem equivFactorialRootChart_of_of_dvd {n : RamificationIndex} (i : ℕ)
    (h : (n.toPNat : ℕ) ∣ (i + 1)!) (x : rootChart A f n.toPNat) :
    equivFactorialRootChart A f (of A f n x) =
      factorialRootChart.of A f i (rootChartTransition A f h x) := by
  rw [equivFactorialRootChart_of, factorialRootChart.ofRootChart_eq_comp i h, AlgHom.comp_apply]

/-- For $`(i + 1)! \mid n`, the inverse isomorphism $`C_A(f) \simeq D_A(f)` sends the {lean}`i`th
factorial chart into the chart of exponent {lean}`n`:
$`\iota_i(x) \mapsto \kappa_n(j_{(i+1)!,n}(x))`. -/
theorem equivFactorialRootChart_symm_of (i : ℕ) {n : RamificationIndex}
    (h : (i + 1)! ∣ n.toPNat) (x : rootChart A f (i + 1)!) :
    (equivFactorialRootChart A f).symm (factorialRootChart.of A f i x) =
      of A f n (rootChartTransition A f h x) :=
  ofFactorialRootChart_of A f i h x

/-- For $`n \mid (i + 1)!`, the isomorphism $`D_A(f) \simeq C_A(f)` sends the root $`v_n` to
$`u_i^{(i + 1)! / n}`. -/
theorem equivFactorialRootChart_root {n : RamificationIndex} (i : ℕ)
    (h : (n.toPNat : ℕ) ∣ (i + 1)!) :
    equivFactorialRootChart A f (root A f n) =
      factorialRootChart.root A f i ^ ((i + 1)! / n.toPNat) :=
  toFactorialRootChart_root A f i h

/-- The isomorphism $`D_A(f) \simeq C_A(f)` sends the root $`v_{(i + 1)!}` to $`u_i`. -/
@[simp]
theorem equivFactorialRootChart_root_factorial (i : ℕ) :
    equivFactorialRootChart A f (root A f (RamificationIndex.factorial i)) =
      factorialRootChart.root A f i :=
  toFactorialRootChart_root_factorial A f i

/-- The inverse isomorphism $`C_A(f) \simeq D_A(f)` sends the root $`u_i` to $`v_{(i + 1)!}`. -/
@[simp]
theorem equivFactorialRootChart_symm_root (i : ℕ) :
    (equivFactorialRootChart A f).symm (factorialRootChart.root A f i) =
      root A f (RamificationIndex.factorial i) :=
  ofFactorialRootChart_root A f i

end divisibilityRootChart

end TauCeti
