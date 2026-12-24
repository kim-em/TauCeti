/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.RingTheory.Kaehler.UnramifiedBase

set_option doc.verso true

/-!
# Examples of the base-change map of relative differentials

Let $`R \to R'` be a ring map, $`X` a scheme over $`R` and $`X' = X \times_R R'`, with projection
$`g'`. Over an affine chart $`X = \operatorname{Spec} A`, $`X' = \operatorname{Spec} B` with
$`B = R' \otimes_R A`, the comparison map $`c_{g'} : g'^* \Omega_{X/R} \to \Omega_{X'/R}` is
{name}`KaehlerDifferential.mapBaseChange` for $`R`, $`A`, $`B`
({name (scope := "TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback")}`TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv`),
the map $`e : \Omega_{X'/R} \to \Omega_{X'/R'}` is {name}`KaehlerDifferential.map` for $`R`, $`R'`,
$`B`, $`B`, and the base-change map $`b_{g'} = e \circ c_{g'}` is Mathlib's isomorphism
{name}`KaehlerDifferential.tensorKaehlerEquiv`
({name}`TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv`); on schemes it is
{name (scope := "TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback")}`TauCeti.AlgebraicGeometry.relativeDifferentialsBaseChangeIso`.
These examples check the ring forms of two of these maps:

* for a field $`k` and the rational function field $`k(s)`, with $`X = \operatorname{Spec} k`: the
  comparison map $`k(s) \otimes_k \Omega_{k/k} \to \Omega_{k(s)/k}` is not surjective, since
  $`\Omega_{k/k} = 0` while $`ds \ne 0` ({name}`TauCeti.RatFunc.D_X_ne_zero`); $`e` kills $`ds`; and
  $`b = e \circ c` is bijective. So a base-change map with target the differentials over $`R` would
  not be an isomorphism;
* for $`\mathbb{Z} \to \mathbb{F}_2` and $`X = \mathbb{A}^1_{\mathbb{Z}}`: $`b` sends
  $`1 \otimes dT` to $`dT`, and $`e` is already bijective, as
  $`\Omega_{\mathbb{F}_2/\mathbb{Z}} = 0`.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0) (Morphisms,
  Lemma 29.33.10): $`b_{g'}` is an isomorphism.
-/

public section

open KaehlerDifferential Polynomial TensorProduct

namespace TauCeti.NashBlowups

section RationalFunctionField

variable (k : Type*) [Field k]

/-- For $`X = \operatorname{Spec} k` and $`X' = \operatorname{Spec} k(s)`, the comparison map
$`c_{g'} : k(s) \otimes_k \Omega_{k/k} \to \Omega_{k(s)/k}` is not surjective: its source vanishes,
while $`ds \ne 0`. -/
theorem not_surjective_mapBaseChange_ratFunc :
    ¬ Function.Surjective (mapBaseChange k k (RatFunc k)) := by
  intro h
  obtain ⟨x, hx⟩ := h (D k (RatFunc k) RatFunc.X)
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact RatFunc.D_X_ne_zero k hx.symm

/-- The map $`e : \Omega_{k(s)/k} \to \Omega_{k(s)/k(s)}` kills $`ds`, as $`\Omega_{k(s)/k(s)} = 0`.
-/
theorem map_D_X_ratFunc_eq_zero :
    map k (RatFunc k) (RatFunc k) (RatFunc k) (D k (RatFunc k) RatFunc.X) = 0 :=
  Subsingleton.elim _ _

/-- For $`X = \operatorname{Spec} k` and $`X' = \operatorname{Spec} k(s)`, the base-change map
$`b_{g'} = e \circ c_{g'}` from $`k(s) \otimes_k \Omega_{k/k}` to $`\Omega_{k(s)/k(s)}` is
bijective, although $`c_{g'}` is not surjective
({name}`TauCeti.NashBlowups.not_surjective_mapBaseChange_ratFunc`). -/
theorem bijective_map_comp_mapBaseChange_ratFunc :
    Function.Bijective
      ((map k (RatFunc k) (RatFunc k) (RatFunc k)).comp (mapBaseChange k k (RatFunc k))) := by
  rw [map_comp_mapBaseChange_eq_tensorKaehlerEquiv]
  exact LinearEquiv.bijective _

end RationalFunctionField

section IntegersModTwo

attribute [local instance] Polynomial.algebra

/-- For $`\mathbb{Z} \to \mathbb{F}_2` and $`X = \mathbb{A}^1_{\mathbb{Z}}`, the base-change map
$`\mathbb{F}_2[T] \otimes_{\mathbb{Z}[T]} \Omega_{\mathbb{Z}[T]/\mathbb{Z}} \cong \Omega_{\mathbb{F}_2[T]/\mathbb{F}_2}`
sends $`1 \otimes dT` to $`dT`. -/
theorem tensorKaehlerEquiv_one_tmul_D_X_zmod_two :
    tensorKaehlerEquiv ℤ (ZMod 2) ℤ[X] (ZMod 2)[X] (1 ⊗ₜ D ℤ ℤ[X] X) =
      D (ZMod 2) (ZMod 2)[X] X := by
  simp

/-- For $`\mathbb{Z} \to \mathbb{F}_2` and $`X = \mathbb{A}^1_{\mathbb{Z}}`, the map
$`e : \Omega_{\mathbb{F}_2[T]/\mathbb{Z}} \to \Omega_{\mathbb{F}_2[T]/\mathbb{F}_2}` is already
bijective, since $`\Omega_{\mathbb{F}_2/\mathbb{Z}} = 0`. -/
theorem bijective_map_zmod_two :
    Function.Bijective (map ℤ (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) := by
  have : Algebra.FormallyUnramified ℤ (ZMod 2) :=
    ⟨subsingleton_of_surjective ℤ (ZMod 2) ZMod.intCast_surjective⟩
  exact map_bijective_of_formallyUnramified_base ℤ (ZMod 2) (ZMod 2)[X]

end IntegersModTwo

end TauCeti.NashBlowups
