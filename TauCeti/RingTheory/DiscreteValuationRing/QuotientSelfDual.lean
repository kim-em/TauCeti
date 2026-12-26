/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatlisDuality.Basic
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficient rings $`O / (a)` are Matlis self-dual

Let $`O` be a domain with fraction field $`K`, let $`a \ne 0` and $`A = O / (a)`. Division by $`a`
({name}`TauCeti.divQuotient`) identifies $`A` with the elements of $`K/O` killed by $`a`. This file
upgrades that identification to an isomorphism of $`A`-modules between $`A` and its Matlis dual
$`\operatorname{Hom}_O(A, K/O)`, sending $`x` to $`y \mapsto yx/a \bmod O`. Consequently, for every
$`A`-module $`N`, the $`A`-linear dual $`\operatorname{Hom}_A(N, A)` is the Matlis dual
$`\operatorname{Hom}_O(N, K/O)`, through $`f \mapsto (x \mapsto f(x)/a \bmod O)`, naturally in $`N`
and compatibly with the two actions of $`A`.

For a discrete valuation ring $`O` with uniformizer $`\varpi` these are the coefficient rings
$`A_n = O / (\varpi^n)` of finite-coefficient coherent duality. A duality statement phrased with the
$`A_n`-linear dual of a cohomology module is thereby a statement about its $`O`-linear Matlis dual
into $`K/O`, which is how coherent homology with $`A_n` coefficients is defined. The identification
depends on the chosen generator $`a`: replacing $`a` by $`ua` for a unit $`u` multiplies it by
$`u^{-1}`. Over a ramified $`O` it differs from Pontryagin duality into
$`\mathbb{Q}_p/\mathbb{Z}_p`, which needs a trace character and the inverse different.

## Main definitions

* {forward}`TauCeti.IsDiscreteValuationRing.quotientEquivMatlisDual`: the $`A`-linear isomorphism
  $`A \cong \operatorname{Hom}_O(A, K/O)`, $`x \mapsto (y \mapsto yx/a \bmod O)`.
* {forward}`TauCeti.IsDiscreteValuationRing.dualEquivMatlisDual`: the $`O`-linear isomorphism
  $`\operatorname{Hom}_A(N, A) \cong \operatorname{Hom}_O(N, K/O)`,
  $`f \mapsto (x \mapsto f(x)/a \bmod O)`, for an $`A`-module $`N`.

## Main results

* {forward}`TauCeti.IsDiscreteValuationRing.map_factor_quotientEquivMatlisDual`: compatibility with
  change of level; the Matlis dual of the reduction $`O / (ab) \to O / (a)` is multiplication by
  $`b`.
* {forward}`TauCeti.IsDiscreteValuationRing.dualEquivMatlisDual_comp`: naturality in $`N`;
  precomposition with an $`A`-linear map $`g` corresponds to the Matlis dual
  {name}`TauCeti.MatlisDual.map` applied to $`g`.
* {forward}`TauCeti.IsDiscreteValuationRing.dualEquivMatlisDual_smul`: the action of $`A` on values
  of $`A`-linear functionals corresponds to its action on arguments of Matlis functionals.

## References

* \[C. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018)\], Section 7.2, for coherent homology with coefficients in $`O / \varpi^n` defined by
  Matlis duality into $`K/O`.
* E. Matlis, _Injective modules over Noetherian rings_, Pacific J. Math. 8 (1958).
-/

public section

open LinearMap MulOpposite TauCeti

namespace TauCeti.IsDiscreteValuationRing

universe u v w

variable {O : Type u} {K : Type v} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {a : O}

/-- *Matlis self-duality of $`O / (a)`.* For $`a \ne 0`, the quotient $`A = O / (a)` is isomorphic,
as an $`A`-module, to its Matlis dual $`\operatorname{Hom}_O(A, K/O)`: the class $`x` goes to the
functional $`y \mapsto yx/a \bmod O`, that is, to $`x` acting on the functional
$`\operatorname{divQuotient}(a)`. -/
noncomputable def quotientEquivMatlisDual (ha : a ≠ 0) :
    (O ⧸ Ideal.span {a}) ≃ₗ[O ⧸ Ideal.span {a}]
      MatlisDual O (K ⧸ range (Algebra.linearMap O K)) (O ⧸ Ideal.span {a}) :=
  LinearEquiv.ofBijective
    (toSpanSingleton _ _ ((MatlisDual.equivLinearMap _ _ _).symm (divQuotient a))) <| by
    -- Evaluation at `1` turns the map into `quotientEquivTorsionBySet`, and is itself bijective.
    let ev := (MatlisDual.equivLinearMap O (K ⧸ range (Algebra.linearMap O K))
      (O ⧸ Ideal.span {a})).trans ((Ideal.span {a}).quotientLinearMapEquivTorsionBySet _)
    refine (Function.Bijective.of_comp_iff' ev.bijective _).mp ?_
    convert (quotientEquivTorsionBySet (K := K) ha).bijective using 1
    funext x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Subtype.ext ?_
    simpa [ev] using congr(t • $(divQuotient_mk (K := K) a 1))

@[simp]
theorem quotientEquivMatlisDual_apply_apply (ha : a ≠ 0) (x y : O ⧸ Ideal.span {a}) :
    MatlisDual.equivLinearMap _ _ _ (quotientEquivMatlisDual (K := K) ha x) y =
      divQuotient a (y * x) := by
  simp [quotientEquivMatlisDual, MatlisDual.smul_apply]

/-- The inverse of {name}`quotientEquivMatlisDual` is characterized by evaluation at $`1`. -/
@[simp]
theorem divQuotient_quotientEquivMatlisDual_symm_apply (ha : a ≠ 0)
    (φ : MatlisDual O (K ⧸ range (Algebra.linearMap O K)) (O ⧸ Ideal.span {a})) :
    divQuotient a ((quotientEquivMatlisDual ha).symm φ) = MatlisDual.equivLinearMap _ _ _ φ 1 := by
  conv_rhs => rw [← (quotientEquivMatlisDual ha).apply_symm_apply φ]
  rw [quotientEquivMatlisDual_apply_apply, one_mul]

/-- *Self-duality and reduction.* For $`ab \ne 0`, the Matlis dual of the reduction
$`O / (ab) \to O / (a)` corresponds, under {name}`quotientEquivMatlisDual` at {lean}`a` and at
$`ab`, to multiplication by {lean}`b`. For $`a = \varpi^m` and $`b = \varpi^{n-m}` the transpose of
the reduction $`A_n \to A_m` is multiplication by $`\varpi^{n-m}` from $`A_m` to $`A_n`. -/
theorem map_factor_quotientEquivMatlisDual {b : O} (hab : a * b ≠ 0) (t : O) :
    MatlisDual.map
        (Submodule.factor (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right a b)))
        (quotientEquivMatlisDual (K := K) (left_ne_zero_of_mul hab) (Ideal.Quotient.mk _ t)) =
      quotientEquivMatlisDual hab (Ideal.Quotient.mk _ (b * t)) := by
  ext y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [MatlisDual.map_apply, quotientEquivMatlisDual_apply_apply,
    Submodule.factor_eq_factor, Ideal.Quotient.factor_mk, ← map_mul, mul_left_comm s b t,
    divQuotient_mul_mk_mul (right_ne_zero_of_mul hab)]

variable (N : Type w) [AddCommGroup N] [Module O N] [Module (O ⧸ Ideal.span {a}) N]
  [IsScalarTower O (O ⧸ Ideal.span {a}) N]

/-- *The $`O / (a)`-linear dual is the Matlis dual into $`K/O`.* For $`a \ne 0` and a module
{lean}`N` over $`A = O / (a)`, a functional $`f : N \to A` goes to the {lean}`O`-linear functional
$`x \mapsto f(x)/a \bmod O` with values in $`K/O`. It is the composite of
{name}`quotientEquivMatlisDual` with the Hom-tensor adjunction
{name}`MatlisDual.equivLinearMapDualRegular`. -/
noncomputable def dualEquivMatlisDual (ha : a ≠ 0) :
    Module.Dual (O ⧸ Ideal.span {a}) N ≃ₗ[O] MatlisDual O (K ⧸ range (Algebra.linearMap O K)) N :=
  ((quotientEquivMatlisDual ha).congrRight.restrictScalars O).trans
    MatlisDual.equivLinearMapDualRegular.symm

@[simp]
theorem dualEquivMatlisDual_apply_apply (ha : a ≠ 0) (f : Module.Dual (O ⧸ Ideal.span {a}) N)
    (x : N) :
    MatlisDual.equivLinearMap _ _ _ (dualEquivMatlisDual (K := K) N ha f) x =
      divQuotient a (f x) := by
  simp [dualEquivMatlisDual]

/-- The inverse of {name}`dualEquivMatlisDual` is characterized by dividing its values by {lean}`a`.
-/
@[simp]
theorem divQuotient_dualEquivMatlisDual_symm_apply (ha : a ≠ 0)
    (φ : MatlisDual O (K ⧸ range (Algebra.linearMap O K)) N) (x : N) :
    divQuotient a ((dualEquivMatlisDual N ha).symm φ x) = MatlisDual.equivLinearMap _ _ _ φ x := by
  conv_rhs => rw [← (dualEquivMatlisDual N ha).apply_symm_apply φ]
  rw [dualEquivMatlisDual_apply_apply]

/-- *Naturality of {name}`dualEquivMatlisDual`.* Precomposing an $`O / (a)`-linear functional with
an $`O / (a)`-linear map {lean}`g` corresponds to applying the Matlis dual {name}`MatlisDual.map`
applied to $`g`. -/
@[simp]
theorem dualEquivMatlisDual_comp (ha : a ≠ 0) {N' : Type*} [AddCommGroup N'] [Module O N']
    [Module (O ⧸ Ideal.span {a}) N'] [IsScalarTower O (O ⧸ Ideal.span {a}) N']
    (g : N →ₗ[O ⧸ Ideal.span {a}] N') (f : Module.Dual (O ⧸ Ideal.span {a}) N') :
    dualEquivMatlisDual (K := K) N ha (f ∘ₗ g) =
      MatlisDual.map g (dualEquivMatlisDual N' ha f) := by
  ext x
  simp [MatlisDual.map_apply]

/-- *{name}`dualEquivMatlisDual` is $`O / (a)`-linear.* Multiplying the values of a functional by
{lean}`c` corresponds to the right action of {lean}`c` on Matlis functionals, precomposition with
$`c \cdot \cdot`. -/
@[simp]
theorem dualEquivMatlisDual_smul (ha : a ≠ 0) (c : O ⧸ Ideal.span {a})
    (f : Module.Dual (O ⧸ Ideal.span {a}) N) :
    dualEquivMatlisDual (K := K) N ha (c • f) = op c • dualEquivMatlisDual N ha f := by
  ext x
  simp [MatlisDual.smul_op_apply, mul_comm c]

end TauCeti.IsDiscreteValuationRing
