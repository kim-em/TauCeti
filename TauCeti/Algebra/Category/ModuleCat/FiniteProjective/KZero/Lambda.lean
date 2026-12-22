/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ExteriorPower
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.StalkRank
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior pre-λ structure on projective $`K_0`

Let $`R` be a commutative ring and $`K_0(R)` the split Grothendieck group of finitely generated
projective $`R`-modules, a commutative ring under the tensor product. The exterior powers of a
finitely generated projective module are finitely generated projective, and the exterior powers
of a direct sum are given by the sum formula

```
⋀ⁿ (P ⊕ Q) ≅ ⨁ i + j = n, ⋀ⁱ P ⊗ ⋀ʲ Q
```

({name}`TauCeti.exteriorPower.prodEquivTensor`). In $`K_0(R)` this says that the series
$`\lambda_t [P] = \sum_n [\bigwedge^n P] t^n`, whose constant coefficient is
$`[\bigwedge^0 P] = [R] = 1`, turns direct sums into products:
$`\lambda_t [P \oplus Q] = \lambda_t [P] \, \lambda_t [Q]`. It therefore extends from the classes of
modules to a homomorphism from the additive group of $`K_0(R)` to the multiplicative group of power
series with constant coefficient $`1`, whose coefficients are the operations $`\lambda^n` of a pre-λ
structure on $`K_0(R)`, the exterior pre-λ structure. On a virtual class it is given by the formal
inverse, $`\lambda_t ([P] - [Q]) = \lambda_t [P] / \lambda_t [Q]`
({name}`TauCeti.PreLambdaStructure.totalSeries_sub`), and, when $`R` is nonzero, the operations
$`\lambda^n`, $`n \ge 2`, are not additive.

The exterior powers of $`P` vanish above its rank at every prime, so the class of a module of rank
at most one at every prime, for instance an invertible module or $`R` itself, is a line element:
$`\lambda_t [L] = 1 + [L] \, t`. As $`1 = [R]` is a line element, $`\lambda^n m = \binom{m}{n}` for
every integer $`m` ({name}`TauCeti.PreLambdaStructure.lambda_intCast_of_isLine_one`): for instance
$`\lambda^2 (2) = 1` although $`\lambda^2 (1) = 0`, and $`\lambda_t (-1) = 1 - t + t^2 - \cdots`.

The structure is natural. Extension of scalars along a ring homomorphism $`R \to S` is a morphism of
exterior pre-λ structures, because exterior powers commute with base change
({name}`RingHom.balancedExtensionExteriorPowerEquiv`). The rank (a ring homomorphism)
$`K_0(R) \to H(R)`, valued in the locally constant integer functions on $`\operatorname{Spec} R`, is
a morphism to the pointwise binomial structure, because the rank of $`\bigwedge^n P` at a prime
$`\mathfrak{p}` is $`\binom{\operatorname{rank}_{\mathfrak{p}} P}{n}`
({name}`exteriorPower.rankAtStalk_eq_choose`).

The rank section (a ring homomorphism) $`H(R) \to K_0(R)`, which sends the characteristic function
$`\chi_U` of a clopen set $`U` to the class of the projective module $`P_U`, is a morphism in the
other direction, so it is a λ-section of the rank. The characteristic functions generate $`H(R)`
additively, and $`\chi_U` and $`[P_U]` are line elements: $`\chi_U` takes the values $`0` and $`1`,
and $`P_U` has rank at most one at every prime. The Adams operations $`\psi^k`, $`k \ge 1`, of the
pointwise binomial structure are the identity, so $`\psi^k` fixes every class in the image of the
rank section: this image has Adams weight zero.

## Main definitions

* {forward}`TauCeti.FiniteProjectiveModules.exteriorLambda` $`R`: the exterior pre-λ structure on
  $`K_0(R)`.
* {forward}`TauCeti.FiniteProjectiveModules.rankLambdaHom` $`R`: the rank, as a morphism from the
  exterior pre-λ structure to the pointwise binomial structure on {name}`LocallyConstant`
  ({name}`PrimeSpectrum` $`R`) ℤ.
* {forward}`TauCeti.FiniteProjectiveModules.rankSectionLambdaHom` $`R`: the rank section, as a
  morphism from the pointwise binomial structure to the exterior pre-λ structure.
* {forward}`RingHom.finiteProjectiveModulesExteriorLambdaHom` $`f`: extension of scalars along
  a ring homomorphism $`f \colon R \to S`, as a morphism of exterior pre-λ structures.

## Main results

* {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_exteriorPower_zero` and
  {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_exteriorPower_one`: $`[\bigwedge^0 P] = 1`
  and $`[\bigwedge^1 P] = [P]`.
* {forward}`TauCeti.FiniteProjectiveModules.exteriorLambda_lambda_of`:
  $`\lambda^n [P] = [\bigwedge^n P]`, and
  {forward}`TauCeti.FiniteProjectiveModules.totalSeries_exteriorLambda_of`:
  $`\lambda_t [P] = \sum_n [\bigwedge^n P] t^n`.
* {forward}`TauCeti.FiniteProjectiveModules.eq_exteriorLambda`: the exterior pre-λ structure is the
  only pre-λ structure on $`K_0(R)` with $`\lambda^n [P] = [\bigwedge^n P]`.
* {forward}`TauCeti.FiniteProjectiveModules.exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt`:
  $`\lambda^n [P] = 0` when $`n` exceeds the rank of $`P` at every prime.
* {forward}`TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_of_rankAtStalk_le_one`: the class
  of a module of rank at most one at every prime is a line element; so are the class of an
  invertible module ({forward}`TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_of_invertible`)
  and $`1` ({forward}`TauCeti.FiniteProjectiveModules.isLine_exteriorLambda_one`).
* {forward}`TauCeti.FiniteProjectiveModules.rankLambdaHom_comp_rankSectionLambdaHom`: the rank
  section is a λ-section of the rank.
* {forward}`TauCeti.FiniteProjectiveModules.adams_rankSection`:
  $`\psi^k(\operatorname{rankSection}(f)) = \operatorname{rankSection}(f)` for $`k \ge 1`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, §4, Example 4.1.2 and
  Exercise 4.1.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory PowerSeries

namespace TauCeti

namespace FiniteProjectiveModules

universe u

variable (R : Type u) [CommRing R]

/-! ### Classes of exterior powers -/

variable {R} in
/-- The class of the zeroth exterior power is $`1 = [R]`. -/
@[simp]
theorem splitK0_of_exteriorPower_zero (P : (finiteProjectiveModules R).FullSubcategory) :
    SplitK0.of.{u} (exteriorPower P 0) = 1 := by
  rw [← splitK0_of_self R]
  exact SplitK0.of_congr
    (ObjectProperty.isoMk _ (_root_.exteriorPower.zeroEquiv R P.obj).toModuleIso)

variable {R} in
/-- The class of the first exterior power is the class of the module. -/
@[simp]
theorem splitK0_of_exteriorPower_one (P : (finiteProjectiveModules R).FullSubcategory) :
    SplitK0.of.{u} (exteriorPower P 1) = SplitK0.of.{u} P :=
  SplitK0.of_congr (ObjectProperty.isoMk _ (_root_.exteriorPower.oneEquiv R P.obj).toModuleIso)

/-! ### The total exterior operation on classes of modules -/

/-- The series $`\sum_n [\bigwedge^n P] t^n` of the classes of the exterior powers of {lean}`P`. -/
private def exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ :=
  PowerSeries.mk fun n ↦ SplitK0.of.{u} (exteriorPower P n)

private theorem constantCoeff_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    constantCoeff (exteriorSeries R P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exteriorSeries, coeff_mk, splitK0_of_exteriorPower_zero]

private theorem coeff_one_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    coeff 1 (exteriorSeries R P) = SplitK0.of.{u} P := by
  rw [exteriorSeries, coeff_mk, splitK0_of_exteriorPower_one]

/-- The sum formula:
$`\sum_n [\bigwedge^n (P \oplus Q)] t^n = \left(\sum_n [\bigwedge^n P] t^n\right) \left(\sum_n [\bigwedge^n Q] t^n\right)`.
-/
private theorem exteriorSeries_biprod (P Q : (finiteProjectiveModules R).FullSubcategory) :
    exteriorSeries R (P ⊞ Q) = exteriorSeries R P * exteriorSeries R Q := by
  refine PowerSeries.ext fun n ↦ ?_
  -- `⋀ⁿ (P × Q) ≃ ⨁ i ≤ n, ⋀ⁱ P ⊗ ⋀ⁿ⁻ⁱ Q`, and the class of the sum is the sum of the classes.
  let e : (exteriorPower (P ⊞ Q) n).obj ≃ₗ[R]
      ∀ i : Fin (n + 1), (exteriorPower P i ⊗ exteriorPower Q (n - i)).obj :=
    ((biprodLinearEquiv P Q).exteriorPower n).trans
      ((TauCeti.exteriorPower.prodEquivTensor R P.obj Q.obj n).trans
        (DirectSum.linearEquivFunOnFintype R _ _))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (exteriorSeries R P) * coeff j (exteriorSeries R Q)),
    ← Fin.sum_univ_eq_sum_range]
  simp only [exteriorSeries, coeff_mk]
  rw [SplitK0.of_eq_sum_of_linearEquiv_pi _ e]
  simp [SplitK0.of_mul_of]

private theorem isUnit_exteriorSeries (P : (finiteProjectiveModules R).FullSubcategory) :
    IsUnit (exteriorSeries R P) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_exteriorSeries]; exact isUnit_one)

/-- The total exterior operation on the classes of modules, as a biproduct-additive invariant
with values in the units of $`K_0(R)[[t]]`, written additively. -/
private def exteriorInvariant :
    SplitK0.AdditiveInvariant (finiteProjectiveModules R).FullSubcategory
      (Additive (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ˣ) where
  obj P := Additive.ofMul (isUnit_exteriorSeries R P).unit
  map_iso P Q e := by
    refine congrArg Additive.ofMul (Units.ext (PowerSeries.ext fun n ↦ ?_))
    simp only [IsUnit.unit_spec, exteriorSeries, coeff_mk]
    exact SplitK0.of_congr (ObjectProperty.isoMk _
      ((((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv.exteriorPower n).toModuleIso))
  map_biprod P Q := by
    rw [← ofMul_mul]
    exact congrArg Additive.ofMul (Units.ext (exteriorSeries_biprod R P Q))

/-- The total exterior operation $`x \mapsto \lambda_t x` on $`K_0(R)`, as a monoid homomorphism
from the additive group of $`K_0(R)`, written multiplicatively. -/
private def exteriorTotalHom :
    Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) →*
      (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)⟦X⟧ :=
  (Units.coeHom _).comp
    (AddMonoidHom.toMultiplicativeLeft (SplitK0.lift.{u} (exteriorInvariant R)))

private theorem exteriorTotalHom_of (P : (finiteProjectiveModules R).FullSubcategory) :
    exteriorTotalHom R (Multiplicative.ofAdd (SplitK0.of.{u} P)) = exteriorSeries R P := by
  simp [exteriorTotalHom, exteriorInvariant]

private theorem constantCoeff_exteriorTotalHom
    (x : Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)) :
    constantCoeff (exteriorTotalHom R x) = 1 := by
  -- The constant coefficient of the total operation is a homomorphism, trivial on generators.
  have h : (constantCoeff.toMonoidHom.comp (exteriorTotalHom R)).toAdditiveRight = 0 :=
    SplitK0.hom_ext fun P ↦ by simp [exteriorTotalHom_of, constantCoeff_exteriorSeries]
  exact congrArg Additive.toMul (DFunLike.congr_fun h x.toAdd)

private theorem coeff_one_exteriorTotalHom
    (x : Multiplicative (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)) :
    coeff 1 (exteriorTotalHom R x) = x.toAdd := by
  -- Both sides are additive in `x`, since the series have constant coefficient `1`.
  let c : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
      SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
    AddMonoidHom.mk' (fun x ↦ coeff 1 (exteriorTotalHom R (.ofAdd x))) fun a b ↦ by
      rw [ofAdd_add, map_mul, coeff_one_mul, constantCoeff_exteriorTotalHom,
        constantCoeff_exteriorTotalHom, mul_one, mul_one, add_comm]
  have hc : c = AddMonoidHom.id _ := SplitK0.hom_ext fun P ↦ by
    simp [c, exteriorTotalHom_of, coeff_one_exteriorSeries]
  exact DFunLike.congr_fun hc x.toAdd

/-! ### The exterior pre-λ structure -/

/-- *The exterior pre-λ structure on projective $`K_0`*: $`\lambda^n [P] = [\bigwedge^n P]` on the
class of a finitely generated projective module $`P`, extended to virtual classes by the sum law
$`\lambda_t (x + y) = \lambda_t x \, \lambda_t y`. -/
def exteriorLambda : PreLambdaStructure (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :=
  PreLambdaStructure.ofTotalHom (exteriorTotalHom R) (constantCoeff_exteriorTotalHom R)
    (coeff_one_exteriorTotalHom R)

/-- The exterior operations on the class of a module are the classes of its exterior powers. -/
@[simp]
theorem exteriorLambda_lambda_of (n : ℕ) (P : (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).lambda n (SplitK0.of.{u} P) = SplitK0.of.{u} (exteriorPower P n) := by
  simp [exteriorLambda, exteriorTotalHom_of, exteriorSeries]

/-- The total exterior operation on the class of a module:
$`\lambda_t [P] = \sum_n [\bigwedge^n P] t^n`. -/
theorem totalSeries_exteriorLambda_of (P : (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).totalSeries (SplitK0.of.{u} P) =
      PowerSeries.mk fun n ↦ SplitK0.of.{u} (exteriorPower P n) := by
  ext n
  simp

/-- The exterior pre-λ structure is the only pre-λ structure on $`K_0(R)` whose operations on the
class of every finitely generated projective module are the classes of its exterior powers. -/
theorem eq_exteriorLambda
    {Λ : PreLambdaStructure (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)}
    (h : ∀ n (P : (finiteProjectiveModules R).FullSubcategory),
      Λ.lambda n (SplitK0.of.{u} P) = SplitK0.of.{u} (exteriorPower P n)) :
    Λ = exteriorLambda R := by
  refine PreLambdaStructure.ext_of_closure SplitK0.closure_range_of ?_
  rintro _ ⟨P, rfl⟩
  ext n
  simp [h]

variable {R}

/-- The exterior operations vanish above the rank: $`\lambda^n [P] = 0` when {lean}`n` exceeds the
rank of {lean}`P` at every prime. -/
theorem exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt {n : ℕ}
    {P : (finiteProjectiveModules R).FullSubcategory}
    (hn : ∀ p, Module.rankAtStalk (R := R) P.obj p < n) :
    (exteriorLambda R).lambda n (SplitK0.of.{u} P) = 0 := by
  have := _root_.exteriorPower.subsingleton_of_rankAtStalk_lt hn
  rw [exteriorLambda_lambda_of]
  exact SplitK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (finiteProjectiveModules R).ι _ (ModuleCat.isZero_of_subsingleton (.of R (⋀[R]^n P.obj))))

/-- The class of a finitely generated projective module of rank at most one at every prime is a
line element: $`\lambda_t [P] = 1 + [P] \, t`. -/
theorem isLine_exteriorLambda_of_rankAtStalk_le_one
    {P : (finiteProjectiveModules R).FullSubcategory}
    (h : ∀ p, Module.rankAtStalk (R := R) P.obj p ≤ 1) :
    (exteriorLambda R).IsLine (SplitK0.of.{u} P) :=
  (PreLambdaStructure.isLine_iff _).2 fun _ hn ↦
    exteriorLambda_lambda_of_eq_zero_of_rankAtStalk_lt fun p ↦ (h p).trans_lt hn

/-- The class of an invertible module, a line bundle on $`\operatorname{Spec} R`, is a line element:
$`\lambda_t [L] = 1 + [L] \, t`. -/
theorem isLine_exteriorLambda_of_invertible {L : (finiteProjectiveModules R).FullSubcategory}
    [Module.Invertible R L.obj] : (exteriorLambda R).IsLine (SplitK0.of.{u} L) :=
  isLine_exteriorLambda_of_rankAtStalk_le_one fun p ↦
    (Module.Invertible.rankAtStalk_eq_one p).le

variable (R)

/-- $`1 = [R]` is a line element of the exterior structure: $`\lambda_t 1 = 1 + t`. -/
@[simp]
theorem isLine_exteriorLambda_one : (exteriorLambda R).IsLine 1 := by
  rw [← splitK0_of_self]
  refine isLine_exteriorLambda_of_rankAtStalk_le_one fun p ↦ ?_
  have := p.nontrivial
  exact (congrFun Module.rankAtStalk_self p).le

/-! ### The rank -/

/-- *The pointwise binomial rank formula.* The rank (a ring homomorphism) $`K_0(R) \to H(R)`, valued
in the locally constant integer functions on $`\operatorname{Spec} R`, is a morphism from the
exterior pre-λ structure to the pointwise binomial structure: the rank of $`\lambda^n x` at a prime
$`\mathfrak{p}` is $`\binom{\operatorname{rank}_{\mathfrak{p}} x}{n}`. -/
def rankLambdaHom : PreLambdaHom (exteriorLambda R)
    ((PreLambdaStructure.binomial ℤ).locallyConstant (PrimeSpectrum R)) :=
  PreLambdaHom.ofClosure (rank R) SplitK0.closure_range_of <| by
    rintro _ ⟨P, rfl⟩
    ext n p
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, exteriorLambda_lambda_of, rank_of,
      PreLambdaStructure.locallyConstant_lambda_apply, PreLambdaStructure.binomial_lambda,
      Ring.choose_natCast, Nat.cast_inj]
    exact _root_.exteriorPower.rankAtStalk_eq_choose n p

@[simp]
theorem coe_rankLambdaHom : ⇑(rankLambdaHom R) = rank R :=
  PreLambdaHom.coe_ofClosure _ _ _

/-! ### The rank section -/

/-- *The rank section is a λ-section.* The rank section (a ring homomorphism) $`H(R) \to K_0(R)`,
which sends the characteristic function of a clopen set $`U` to the class of the projective module
$`P_U`, is a morphism from the pointwise binomial structure to the exterior pre-λ structure. The
characteristic functions generate $`H(R)` additively, and $`\chi_U` and $`[P_U]` are line elements.
-/
def rankSectionLambdaHom :
    PreLambdaHom ((PreLambdaStructure.binomial ℤ).locallyConstant (PrimeSpectrum R))
      (exteriorLambda R) :=
  PreLambdaHom.ofClosure (rankSection R) LocallyConstant.closure_range_charFn <| by
    rintro _ ⟨U, rfl⟩
    -- `P_U` has rank `χ_U`, which is at most one at every prime.
    have hP (p : PrimeSpectrum R) :
        Module.rankAtStalk (R := R) (clopenProjective R U).obj p ≤ 1 := by
      have h := LocallyConstant.congr_fun (rank_of_clopenProjective R U) p
      rw [rank_of, LocallyConstant.coe_charFn] at h
      by_cases hp : p ∈ (U : Set (PrimeSpectrum R)) <;> simp [hp] at h <;> omega
    rw [(PreLambdaStructure.isLine_locallyConstant_charFn PreLambdaStructure.isLine_binomial_one
        U.isClopen).totalSeries_eq, rankSection_charFn,
      (isLine_exteriorLambda_of_rankAtStalk_le_one hP).totalSeries_eq]
    simp [rankSection_charFn]

@[simp]
theorem coe_rankSectionLambdaHom : ⇑(rankSectionLambdaHom R) = rankSection R :=
  PreLambdaHom.coe_ofClosure _ _ _

/-- The rank section is a section of the rank, as morphisms of pre-λ structures. -/
theorem rankLambdaHom_comp_rankSectionLambdaHom :
    (rankLambdaHom R).comp (rankSectionLambdaHom R) = PreLambdaHom.id _ :=
  PreLambdaHom.ext fun f ↦ by simp

/-- *The rank section has Adams weight zero.* For $`k \ge 1`, the Adams operation $`\psi^k` of the
exterior structure fixes $`\operatorname{rankSection}(f)`, because $`\psi^k` is the identity of the
pointwise binomial structure. -/
@[simp]
theorem adams_rankSection {k : ℕ} (hk : k ≠ 0) (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    (exteriorLambda R).adams k (rankSection R f) = rankSection R f := by
  rw [← coe_rankSectionLambdaHom, ← PreLambdaHom.map_adams,
    PreLambdaStructure.binomial_locallyConstant_adams_apply hk]

end FiniteProjectiveModules

end TauCeti

/-! ### Extension of scalars -/

namespace RingHom

open TauCeti FiniteProjectiveModules

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- *Extension of scalars is a morphism of exterior pre-λ structures.* Along a ring homomorphism
{lean}`f : R →+* S`, the ring homomorphism $`K_0(R) \to K_0(S)` induced by extension of scalars
commutes with every $`\lambda^n`, since
$`S \otimes_R \bigwedge^n P \cong \bigwedge^n (S \otimes_R P)`. -/
def finiteProjectiveModulesExteriorLambdaHom (f : R →+* S) :
    PreLambdaHom (exteriorLambda R) (exteriorLambda S) :=
  PreLambdaHom.ofClosure f.finiteProjectiveModulesSplitK0Extend SplitK0.closure_range_of <| by
    rintro _ ⟨P, rfl⟩
    ext n
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, exteriorLambda_lambda_of,
      finiteProjectiveModulesSplitK0Extend_of]
    exact SplitK0.of_extendScalars_obj (f.balancedExtensionExteriorPowerEquiv P n)

@[simp]
theorem coe_finiteProjectiveModulesExteriorLambdaHom (f : R →+* S) :
    ⇑f.finiteProjectiveModulesExteriorLambdaHom = f.finiteProjectiveModulesSplitK0Extend :=
  PreLambdaHom.coe_ofClosure _ _ _

end RingHom
