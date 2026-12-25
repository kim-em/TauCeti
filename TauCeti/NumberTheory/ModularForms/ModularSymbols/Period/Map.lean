/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The period map

Let $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` be a subgroup of finite index, $`R` a commutative
ring with an algebra map to $`\mathbb{C}` (typically $`\mathbb{Z}`), and $`f` a cusp form of weight
$`k = w + 2` on $`\Gamma`. The raw period pairing {name}`TauCeti.ModularSymbols.rawPairing` applied
to $`R` and $`f` sends $`([\alpha] - [\beta]) \otimes P` in
$`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)` to the period
$`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`. This file shows that it is invariant under the diagonal
action of $`\Gamma`, and hence descends to the module of modular symbols $`\mathbb{M}_w(\Gamma; R)`,
the $`\Gamma`-coinvariants. The invariance is the substitution $`z \mapsto \gamma z` in the period
integral together with the slash invariance $`f \mid[k] \gamma = f` for $`\gamma \in \Gamma`
({name}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_mapGL_smul_of_mem`).

The descended functionals are $`\mathbb{C}`-linear in $`f`, so they assemble into the *period map*
$`S_k(\Gamma) \to_{\mathbb{C}} (\mathbb{M}_w(\Gamma; R) \to_R \mathbb{C})`. It sends a cusp form to
an $`R`-linear functional on the modular symbols, rather than a form to a symbol: symbols are
cycles and forms are integrated over them, so for $`R = \mathbb{Z}` the integral structure stays
on the source of the functionals. On the symbol $`\{\alpha, \beta\} \otimes P` the functional of
$`f` is the period $`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`.

## Main definitions

* {forward}`TauCeti.ModularSymbols.periodMap` applied to R, Γ and hk: the period map
  $`S_k(\Gamma) \to_{\mathbb{C}} (\mathbb{M}_w(\Gamma; R) \to_R \mathbb{C})`, for $`k = w + 2`.

## Main results

* {forward}`TauCeti.ModularSymbols.rawPairing_comp_symbolRep`: the raw pairing of a cusp form on
  $`\Gamma` is invariant under the diagonal action of $`\Gamma` on
  $`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)`.
* {forward}`TauCeti.ModularSymbols.periodMap_mk`: on the class of $`x`, the functional of $`f` is
  the raw pairing of $`f` with $`x`.
* {forward}`TauCeti.ModularSymbols.periodMap_symbol`: on the symbol $`\{\alpha, \beta\} \otimes P`,
  the functional of $`f` is the period $`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`.
* {forward}`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`: in weight two the
  period of $`f` vanishes on $`(D - \gamma D) \otimes P` for $`\gamma \in \Gamma`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §8.2, (8.2.15)–(8.2.16).
* Y. I. Manin, _Parabolic points and zeta functions of modular curves_, Izv. Akad. Nauk SSSR
  Ser. Mat. *36* (1972), 19–66, §1.
* W. Stein, _Modular Forms: A Computational Approach_, Graduate Studies in Mathematics *79*,
  American Mathematical Society, 2007, §8.5.
-/

public noncomputable section

open Matrix.SpecialLinearGroup MonoidAlgebra MvPolynomial OnePoint Representation TensorProduct
open scoped MatrixGroups ModularForm

namespace TauCeti.ModularSymbols

variable {R : Type*} [CommRing R] [Algebra R ℂ]
variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {w : ℕ}

/-- *Invariance of the raw pairing.* For a cusp form {lean}`f` of weight $`w + 2` on {lean}`Γ` and
$`\gamma \in \Gamma`, the raw pairing of {lean}`f` is invariant under the diagonal action of
{lean}`γ` on $`\operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)`:
$`\langle\!\langle f, \{\gamma\alpha, \gamma\beta\} \otimes (P \mid \gamma^{-1}) \rangle\!\rangle = \langle\!\langle f, \{\alpha, \beta\} \otimes P \rangle\!\rangle`.
-/
theorem rawPairing_comp_symbolRep {F : Type*} [FunLike F UpperHalfPlane ℂ]
    [CuspFormClass F (Γ.map (mapGL ℝ)) k] (f : F) (hk : k = w + 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    rawPairing R f hk ∘ₗ symbolRep R w γ = rawPairing R f hk := by
  refine hom_ext_unimodular fun g P ↦ ?_
  rw [LinearMap.comp_apply, symbolRep_tmul, degreeZeroRep_apply,
    degreeZeroGLRep_divisor, rawPairing_divisor_tmul,
    rawPairing_divisor_tmul, cuspIntegral_periodIntegrand_mapGL_smul_of_mem f hk _ hγ,
    binaryFormRep_binaryFormSLRep]

/-- The descent of the raw pairing of {lean}`f` to $`\mathbb{M}_w(\Gamma; R)`, the underlying
function of the period map. -/
private def periodFunctional (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ModularSymbols R Γ w →ₗ[R] ℂ :=
  Coinvariants.lift _ (rawPairing R f hk) fun γ ↦ by
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, rawPairing_comp_symbolRep f hk γ.property]

-- Stated through `periodFunctional` so that it can be rewritten with: the linear maps produced by
-- `Coinvariants.lift` carry the additive structure of `ℂ` as an `AddCommGroup`, which does not
-- match `rawPairing` up to reducible defeq.
private theorem periodFunctional_mk (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    periodFunctional hk f (Coinvariants.mk _ x) = rawPairing R f hk x :=
  Coinvariants.lift_mk _ _ _ x

variable (R Γ) in
/-- The *period map* $`S_k(\Gamma) \to_{\mathbb{C}} (\mathbb{M}_w(\Gamma; R) \to_R \mathbb{C})` for
$`k = w + 2`: a cusp form $`f` on {lean}`Γ` is sent to the {lean}`R`-linear functional on the
modular symbols induced by its raw period pairing, so that
$`\{\alpha, \beta\} \otimes P \mapsto \int_{\beta}^{\alpha} f(z) P(z, 1) dz`. For $`R = \mathbb{Z}`
this is the pairing of cusp forms with the integral modular symbols. -/
def periodMap (hk : k = w + 2) :
    CuspForm (Γ.map (mapGL ℝ)) k →ₗ[ℂ] ModularSymbols R Γ w →ₗ[R] ℂ where
  toFun := periodFunctional hk
  map_add' f g := Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, periodFunctional_mk,
      periodFunctional_mk, periodFunctional_mk, rawPairing_add, LinearMap.add_apply]
  map_smul' c f := Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
      periodFunctional_mk, periodFunctional_mk, rawPairing_smul, LinearMap.smul_apply]

/-- On the class of
$`x \in \operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q})) \otimes \operatorname{Sym}^w(R^2)`, the
period map is the raw pairing. -/
@[simp]
theorem periodMap_mk (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (x : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :
    periodMap R Γ hk f (Coinvariants.mk _ x) = rawPairing R f hk x :=
  periodFunctional_mk hk f x

/-- On the symbol $`\{\alpha, \beta\} \otimes P`, the period map is the period
$`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`. -/
theorem periodMap_symbol (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    periodMap R Γ hk f (symbol Γ α β P) = cuspIntegral (periodIntegrand f P) β α := by
  rw [symbol_apply, periodMap_mk, rawPairing_divisor_tmul]

/-- In weight two a period vanishes on $`(D - \gamma D) \otimes P` for $`\gamma \in \Gamma`, since
the class of $`(D - \gamma D) \otimes P` in $`\mathbb{M}_0(\Gamma; R)` is zero
({name}`TauCeti.ModularSymbols.mk_sub_degreeZeroRep_tmul_eq_zero`). In higher weight that class is
the class of $`D \otimes (P - P \mid \gamma)`
({name}`TauCeti.ModularSymbols.mk_sub_degreeZeroRep_tmul`), on which a period need not vanish. -/
theorem periodMap_mk_sub_degreeZeroRep_tmul_eq_zero (hk : k = (0 : ℕ) + 2)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (D : degreeZero R)
    (P : homogeneousSubmodule (Fin 2) R 0) :
    periodMap R Γ hk f (Coinvariants.mk _ ((D - degreeZeroRep R γ D) ⊗ₜ P)) = 0 := by
  rw [mk_sub_degreeZeroRep_tmul_eq_zero hγ, map_zero]

end TauCeti.ModularSymbols

end
