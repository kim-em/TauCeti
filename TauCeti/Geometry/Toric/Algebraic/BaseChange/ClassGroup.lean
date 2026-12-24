/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.CharacterDivisor
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Factorial
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ClassGroup
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import scripts.DocRoles

set_option doc.verso true

/-!
# The divisor class group and Picard group of a toric scheme

Let $`\Phi` be a nonempty finite fan in a lattice $`N`, and let $`X = X_{\Phi,R}` be its toric
scheme over a Noetherian domain $`R`. The map $`a \mapsto \sum_{\rho} a_{\rho} D_{\rho}` sends
integer ray coefficients to invariant Weil divisors
({name}`TauCeti.Toric.Fan.invariantWeilDivisor`), and since the principal divisor of $`\chi^m` is
$`\sum_{\rho} m(v_{\rho}) D_{\rho}`
({name}`TauCeti.Toric.Fan.principalDivisor_functionFieldCharacter`), it descends to a group
homomorphism from {name}`TauCeti.Toric.Fan.ClassGroup` of $`\Phi` to $`\operatorname{Cl}(X)`
({forward}`TauCeti.Toric.Fan.classGroupToSchemeClassGroup`).

When $`R` is integrally closed, a rational function regular and invertible on the dense torus is a
unit of $`R` times a character, so $`M \to \mathbb{Z}^{\Sigma(1)} \to \operatorname{Cl}(X)` is exact
({forward}`TauCeti.Toric.Fan.exact_characterDivisor_divisorClass_invariantWeilDivisor`) and the map
from the combinatorial class group of $`\Phi` to $`\operatorname{Cl}(X)` is injective
({forward}`TauCeti.Toric.Fan.classGroupToSchemeClassGroup_injective`). When $`R` is a Noetherian
unique factorization domain (in particular any field), the coordinate ring $`R[M]` of the dense
torus is factorial, so every Weil divisor on $`X` is linearly equivalent to an invariant divisor
({forward}`TauCeti.Toric.Fan.exists_linearlyEquivalent_invariantWeilDivisor`). This gives the
canonical presentation

  $`M \to \mathbb{Z}^{\Sigma(1)} \to \operatorname{Cl}(X_{\Phi,R}) \to 0`,

identifying the combinatorial class group of $`\Phi` with $`\operatorname{Cl}(X_{\Phi,R})` as
additive groups ({forward}`TauCeti.Toric.Fan.classGroupAddEquivSchemeClassGroup`) and canonically
identifying the divisor class groups
$`\operatorname{Cl}(X_{\Phi,R}) \simeq_{+} \operatorname{Cl}(X_{\Phi,S})` across all Noetherian UFD
coefficient rings ({forward}`TauCeti.Toric.Fan.schemeClassGroupChangeCoeffAddEquiv`).

When the fan $`\Phi` is regular, every local ring of $`X_{\Phi,R}` is factorial
({name}`TauCeti.Toric.Fan.IsRegular.uniqueFactorizationMonoid_stalk`), so the Weil–Cartier–Picard
equivalence identifies the combinatorial class group of $`\Phi` with
$`\operatorname{Pic}(X_{\Phi,R})` as additive groups
({forward}`TauCeti.Toric.Fan.IsRegular.classGroupAddEquivLineBundleClass`) and
$`\operatorname{Pic}(X_{\Phi,R}) \simeq_{+} \operatorname{Pic}(X_{\Phi,S})`
({forward}`TauCeti.Toric.Fan.IsRegular.lineBundleClassChangeCoeffAddEquiv`), agreeing with pullback
along base change
({forward}`TauCeti.Toric.Fan.IsRegular.lineBundleClassChangeCoeffAddEquiv_eq_pullback`). If some
regular cone spans the ambient space, $`\operatorname{Cl}(X_{\Phi,R})` (and
$`\operatorname{Pic}(X_{\Phi,R})` when $`\Phi` is regular) is torsion-free and free abelian; if the
character divisor map of $`\Phi` is injective, both satisfy the rank formula
$`\operatorname{rank} + \operatorname{rank} N = \#\operatorname{Ray}(\Phi)`; both apply in
particular to complete regular fans. For the scheme of a single regular cone (in particular the
split torus), both groups are trivial.

## References

* W. Fulton, _Introduction to Toric Varieties_, §§3.3–3.4.
* D. Cox, J. Little and H. Schenck, _Toric Varieties_, Theorem 4.1.3 and Proposition 4.2.5.
* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4
  and Proposition 8.7.
-/

public section

open AlgebraicGeometry AddMonoidAlgebra CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-! ### Invariant divisor representatives -/

section InvariantRepresentative

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones]

/-- Every Weil divisor on $`X_{\Phi,R}` over a Noetherian unique factorization domain differs from
an invariant Weil divisor by a principal divisor. -/
theorem exists_sub_principalDivisor_eq_invariantWeilDivisor
    (D : SchemeWeilDivisor (Φ.finiteFanScheme R)) :
    ∃ (g : Additive (Φ.finiteFanScheme R).functionFieldˣ) (a : Φ.Ray → ℤ),
      D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor g =
        Φ.invariantWeilDivisor R a := by
  have h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  let j := Φ.affineChartι R ⟨⊥, h₀⟩
  let T := affineChart R Φ.lattice ⊥
  have : IsNoetherianRing (affineChartRing R Φ.lattice ⊥) :=
    have := (Φ.isToricCone h₀).fg_dualSemigroup Φ.lattice
    Algebra.FiniteType.isNoetherianRing R _
  let D_T := WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) D
  have hcl : (WeilDivisor.OrderSystem.ofScheme T).divisorClass D_T = 0 :=
    Subsingleton.elim _ _
  rw [WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    WeilDivisor.OrderSystem.mem_principalSubgroup] at hcl
  obtain ⟨gT, hgT⟩ := hcl
  let g : (Φ.finiteFanScheme R).functionFieldˣ :=
    Units.map j.functionFieldEquiv.symm.toMonoidHom gT.toMul
  have hjg : Units.map j.functionFieldMap.hom.toMonoidHom g = gT.toMul := by
    ext
    simp [g]
  have hpull : WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)
      (D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
        (Additive.ofMul g)) = 0 := by
    rw [map_sub, Scheme.Hom.pullback_principalDivisor_of_isOpenImmersion j (Additive.ofMul g),
      toMul_ofMul, hjg, ofMul_toMul, hgT, sub_self]
  have hmem : D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
      (Additive.ofMul g) ∈ Set.range (Φ.invariantWeilDivisor R) := by
    refine (Φ.mem_range_invariantWeilDivisor_iff R h₀ _).2 fun x hx ↦ ?_
    rw [← CodimensionOnePoint.mem_range_mapOfIsOpenImmersion j] at hx
    obtain ⟨y, rfl⟩ := hx
    exact (WeilDivisor.coeff_pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) _
      y).symm.trans (by rw [hpull, WeilDivisor.coeff_zero])
  obtain ⟨a, ha⟩ := hmem
  exact ⟨Additive.ofMul g, a, ha.symm⟩

/-- *Invariant divisor representatives.* Over a Noetherian unique factorization domain {lean}`R`,
every Weil divisor on $`X_{\Phi,R}` is linearly equivalent to an invariant Weil divisor. -/
theorem exists_linearlyEquivalent_invariantWeilDivisor
    (D : SchemeWeilDivisor (Φ.finiteFanScheme R)) :
    ∃ a : Φ.Ray → ℤ, (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).LinearlyEquivalent D
      (Φ.invariantWeilDivisor R a) := by
  obtain ⟨g, a, hga⟩ := Φ.exists_sub_principalDivisor_eq_invariantWeilDivisor R D
  have hlin := (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R))
    |>.linearlyEquivalent_sub_principalDivisor D g
  rw [hga] at hlin
  exact ⟨a, hlin.symm⟩

end InvariantRepresentative

/-! ### The divisor class group presentation -/

section ClassGroup

variable [IsDomain R] [IsNoetherianRing R] [Nonempty Φ.cones]

/-- The canonical homomorphism from {lean}`Φ.ClassGroup` to $`\operatorname{Cl}(X_{\Phi,R})` sending
the combinatorial class of $`a` in {lean}`Φ.Ray → ℤ` to the Weil divisor class of
$`\sum_{\rho} a_{\rho} D_{\rho}`. -/
noncomputable def classGroupToSchemeClassGroup :
    Φ.ClassGroup →+ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup :=
  (ClassGroup.lift
    ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass.comp
      (Φ.invariantWeilDivisor R)).toIntLinearMap fun u ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      ← Φ.principalDivisor_functionFieldCharacter R u]
    exact WeilDivisor.OrderSystem.divisorClass_principalDivisor _ _).toAddMonoidHom

/-- The class-group homomorphism sends the combinatorial class of {lean}`a` to the Weil divisor
class of {lean}`Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem classGroupToSchemeClassGroup_divisorClass (a : Φ.Ray → ℤ) :
    Φ.classGroupToSchemeClassGroup R (Φ.divisorClass a) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
        (Φ.invariantWeilDivisor R a) := by
  dsimp only [classGroupToSchemeClassGroup, LinearMap.toAddMonoidHom_coe]
  exact ClassGroup.lift_divisorClass _ _ a

/-- {name}`classGroupToSchemeClassGroup` composed with {lean}`Φ.divisorClass` agrees with the scheme
Weil divisor class of {lean}`Φ.invariantWeilDivisor R`. -/
theorem classGroupToSchemeClassGroup_comp_divisorClass :
    (Φ.classGroupToSchemeClassGroup R).comp Φ.divisorClass.toAddMonoidHom =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass.comp
        (Φ.invariantWeilDivisor R) :=
  AddMonoidHom.ext (Φ.classGroupToSchemeClassGroup_divisorClass R)

/-- Over a Noetherian integrally closed domain, the presentation
$`M \to \mathbb{Z}^{\Sigma(1)} \to \operatorname{Cl}(X_{\Phi,R})` is exact at
$`\mathbb{Z}^{\Sigma(1)}`: an invariant Weil divisor has trivial class exactly when its coefficient
vector is the divisor of a character. -/
theorem exact_characterDivisor_divisorClass_invariantWeilDivisor [IsIntegrallyClosed R] :
    Function.Exact Φ.characterDivisor
      ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass.comp
        (Φ.invariantWeilDivisor R)) := fun a ↦ by
  rw [AddMonoidHom.comp_apply, WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    Φ.invariantWeilDivisor_mem_principalSubgroup_iff R]
  rfl

/-- Over a Noetherian integrally closed domain, the canonical map from {lean}`Φ.ClassGroup` to
$`\operatorname{Cl}(X_{\Phi,R})` is injective. -/
theorem classGroupToSchemeClassGroup_injective [IsIntegrallyClosed R] :
    Function.Injective (Φ.classGroupToSchemeClassGroup R) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := divisorClass_surjective x
  rw [classGroupToSchemeClassGroup_divisorClass,
    WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
    invariantWeilDivisor_mem_principalSubgroup_iff] at hx
  exact divisorClass_eq_zero_iff.2 hx

variable [UniqueFactorizationMonoid R]

/-- Over a Noetherian unique factorization domain, the canonical map from {lean}`Φ.ClassGroup` to
$`\operatorname{Cl}(X_{\Phi,R})` is surjective. -/
theorem classGroupToSchemeClassGroup_surjective :
    Function.Surjective (Φ.classGroupToSchemeClassGroup R) := by
  intro x
  obtain ⟨D, rfl⟩ :=
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass_surjective x
  obtain ⟨a, ha⟩ := Φ.exists_linearlyEquivalent_invariantWeilDivisor R D
  exact ⟨Φ.divisorClass a, by
    rw [classGroupToSchemeClassGroup_divisorClass]
    exact (WeilDivisor.OrderSystem.divisorClass_eq_iff _).2 ha.symm⟩

/-- Over a Noetherian unique factorization domain, every Weil divisor class on $`X_{\Phi,R}` is the
class of an invariant Weil divisor. -/
theorem surjective_divisorClass_invariantWeilDivisor :
    Function.Surjective
      ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass.comp
        (Φ.invariantWeilDivisor R)) := by
  intro x
  obtain ⟨y, rfl⟩ := Φ.classGroupToSchemeClassGroup_surjective R x
  obtain ⟨a, rfl⟩ := divisorClass_surjective y
  exact ⟨a, (Φ.classGroupToSchemeClassGroup_divisorClass R a).symm⟩

/-- *The class group presentation of a toric scheme.* Over a Noetherian unique factorization domain
{lean}`R` (in particular any field), the combinatorial class group {lean}`Φ.ClassGroup` of the fan
is canonically isomorphic to the Weil divisor class group $`\operatorname{Cl}(X_{\Phi,R})`. -/
noncomputable def classGroupAddEquivSchemeClassGroup :
    Φ.ClassGroup ≃+ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup :=
  AddEquiv.ofBijective (Φ.classGroupToSchemeClassGroup R)
    ⟨Φ.classGroupToSchemeClassGroup_injective R, Φ.classGroupToSchemeClassGroup_surjective R⟩

/-- {name}`classGroupAddEquivSchemeClassGroup` sends the combinatorial class of {lean}`a` to the
Weil divisor class of {lean}`Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem classGroupAddEquivSchemeClassGroup_divisorClass (a : Φ.Ray → ℤ) :
    Φ.classGroupAddEquivSchemeClassGroup R (Φ.divisorClass a) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
        (Φ.invariantWeilDivisor R a) :=
  Φ.classGroupToSchemeClassGroup_divisorClass R a

/-- The underlying homomorphism of {name}`classGroupAddEquivSchemeClassGroup` is
{name}`classGroupToSchemeClassGroup`. -/
theorem classGroupAddEquivSchemeClassGroup_toAddMonoidHom :
    (Φ.classGroupAddEquivSchemeClassGroup R).toAddMonoidHom =
      Φ.classGroupToSchemeClassGroup R := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := divisorClass_surjective x
  rw [AddEquiv.coe_toAddMonoidHom,
    Φ.classGroupAddEquivSchemeClassGroup_divisorClass R a,
    Φ.classGroupToSchemeClassGroup_divisorClass R a]

/-- The inverse of {name}`classGroupAddEquivSchemeClassGroup` sends the Weil divisor class of
{lean}`Φ.invariantWeilDivisor R a` to the combinatorial class of {lean}`a`. -/
@[simp]
theorem classGroupAddEquivSchemeClassGroup_symm_divisorClass_invariantWeilDivisor (a : Φ.Ray → ℤ) :
    (Φ.classGroupAddEquivSchemeClassGroup R).symm
        ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
          (Φ.invariantWeilDivisor R a)) =
      Φ.divisorClass a := by
  rw [← Φ.classGroupAddEquivSchemeClassGroup_divisorClass R a, AddEquiv.symm_apply_apply]

/-- Over any two Noetherian unique factorization domains {lean}`R` and {lean}`S`, the divisor class
groups $`\operatorname{Cl}(X_{\Phi,R})` and $`\operatorname{Cl}(X_{\Phi,S})` are canonically
isomorphic via {lean}`Φ.ClassGroup`. -/
noncomputable def schemeClassGroupChangeCoeffAddEquiv (S : Type u) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] :
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme S)).ClassGroup :=
  (Φ.classGroupAddEquivSchemeClassGroup R).symm.trans (Φ.classGroupAddEquivSchemeClassGroup S)

/-- Changing coefficients sends the class of {lean}`Φ.invariantWeilDivisor R a` to the class of
{lean}`Φ.invariantWeilDivisor S a`. -/
@[simp]
theorem schemeClassGroupChangeCoeffAddEquiv_divisorClass_invariantWeilDivisor (S : Type u)
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] (a : Φ.Ray → ℤ) :
    Φ.schemeClassGroupChangeCoeffAddEquiv R S
        ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
          (Φ.invariantWeilDivisor R a)) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme S)).divisorClass
        (Φ.invariantWeilDivisor S a) := by
  simp [schemeClassGroupChangeCoeffAddEquiv]

/-- Changing coefficients from {lean}`R` to {lean}`R` is the identity on
$`\operatorname{Cl}(X_{\Phi,R})`. -/
@[simp]
theorem schemeClassGroupChangeCoeffAddEquiv_self :
    Φ.schemeClassGroupChangeCoeffAddEquiv R R = AddEquiv.refl _ := by
  ext x
  simp [schemeClassGroupChangeCoeffAddEquiv]

/-- The inverse of changing coefficients from {lean}`R` to {lean}`S` changes coefficients from
{lean}`S` to {lean}`R`. -/
@[simp]
theorem schemeClassGroupChangeCoeffAddEquiv_symm (S : Type u) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] :
    (Φ.schemeClassGroupChangeCoeffAddEquiv R S).symm =
      Φ.schemeClassGroupChangeCoeffAddEquiv S R := by
  ext x
  simp [schemeClassGroupChangeCoeffAddEquiv, AddEquiv.symm_trans_apply]

/-- Changing coefficients successively from {lean}`R` to {lean}`S` to {lean}`T` agrees with changing
from {lean}`R` to {lean}`T`. -/
@[simp]
theorem schemeClassGroupChangeCoeffAddEquiv_trans (S T : Type u) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] [CommRing T] [IsDomain T]
    [IsNoetherianRing T] [UniqueFactorizationMonoid T] :
    (Φ.schemeClassGroupChangeCoeffAddEquiv R S).trans
        (Φ.schemeClassGroupChangeCoeffAddEquiv S T) =
      Φ.schemeClassGroupChangeCoeffAddEquiv R T := by
  ext x
  simp [schemeClassGroupChangeCoeffAddEquiv]

/-- Applying coefficient change from {lean}`R` to {lean}`S` and then from {lean}`S` to {lean}`T` is
changing from {lean}`R` to {lean}`T`. -/
@[simp]
theorem schemeClassGroupChangeCoeffAddEquiv_schemeClassGroupChangeCoeffAddEquiv (S T : Type u)
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] [CommRing T]
    [IsDomain T] [IsNoetherianRing T] [UniqueFactorizationMonoid T]
    (x : (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup) :
    Φ.schemeClassGroupChangeCoeffAddEquiv S T (Φ.schemeClassGroupChangeCoeffAddEquiv R S x) =
      Φ.schemeClassGroupChangeCoeffAddEquiv R T x :=
  congrFun (congrArg DFunLike.coe (Φ.schemeClassGroupChangeCoeffAddEquiv_trans R S T)) x

end ClassGroup

/-! ### Regular fans, Picard groups, and complete regular fans -/

section Regular

variable {Φ}

/-- *Picard group presentation of a regular toric scheme.* On a regular nonempty finite fan over a
Noetherian unique factorization domain {lean}`R` (in particular any field), {lean}`Φ.ClassGroup` is
canonically isomorphic to $`\operatorname{Pic}(X_{\Phi,R})`. -/
noncomputable def IsRegular.classGroupAddEquivLineBundleClass (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones] :
    Φ.ClassGroup ≃+ Additive (LineBundleClass (Φ.finiteFanScheme R)) :=
  letI := hreg.uniqueFactorizationMonoid_stalk R
  (Φ.classGroupAddEquivSchemeClassGroup R).trans
    (SchemeWeilDivisor.classGroupAddEquivLineBundleClassOfUniqueFactorizationMonoid
      (Φ.finiteFanScheme R))

/-- {name}`IsRegular.classGroupAddEquivLineBundleClass` sends the class of {lean}`a` to the
line-bundle class of the Cartier divisor associated to {lean}`Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem IsRegular.classGroupAddEquivLineBundleClass_divisorClass (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones]
    (a : Φ.Ray → ℤ) :
    hreg.classGroupAddEquivLineBundleClass R (Φ.divisorClass a) =
      letI := hreg.uniqueFactorizationMonoid_stalk R
      Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
        (Φ.invariantWeilDivisor R a)).toLineBundleClass := by
  simp [IsRegular.classGroupAddEquivLineBundleClass]

/-- The inverse of {name}`IsRegular.classGroupAddEquivLineBundleClass` sends the line-bundle class
of the Cartier divisor of {lean}`Φ.invariantWeilDivisor R a` back to the combinatorial class of
{lean}`a`. -/
@[simp]
theorem IsRegular.classGroupAddEquivLineBundleClass_symm_toLineBundleClass_invariantWeilDivisor
    (hreg : Φ.IsRegular) [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Nonempty Φ.cones] (a : Φ.Ray → ℤ) :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    (hreg.classGroupAddEquivLineBundleClass R).symm
        (Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
          (Φ.invariantWeilDivisor R a)).toLineBundleClass) =
      Φ.divisorClass a := by
  rw [← hreg.classGroupAddEquivLineBundleClass_divisorClass R a, AddEquiv.symm_apply_apply]

/-- {name}`IsRegular.classGroupAddEquivLineBundleClass` composed with {lean}`Φ.divisorClass` factors
the composite of {name}`Scheme.CartierDivisor.weilToLineBundleClassHom` with
{lean}`Φ.invariantWeilDivisor R` through {lean}`Φ.ClassGroup`. -/
theorem IsRegular.classGroupAddEquivLineBundleClass_comp_divisorClass (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones] :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    (hreg.classGroupAddEquivLineBundleClass R).toAddMonoidHom.comp Φ.divisorClass.toAddMonoidHom =
      (Scheme.CartierDivisor.weilToLineBundleClassHom (Φ.finiteFanScheme R)).comp
        (Φ.invariantWeilDivisor R) := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  refine AddMonoidHom.ext fun a ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe, hreg.classGroupAddEquivLineBundleClass_divisorClass R a]
  simpa only [SchemeWeilDivisor.toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid]
    using (Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor
      (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
        (Φ.invariantWeilDivisor R a))).symm

open SchemeWeilDivisor in
/-- {name}`IsRegular.classGroupAddEquivLineBundleClass` sends the class of
{lean}`(Pi.single ρ 1 : Φ.Ray → ℤ)` to the inverse of the line-bundle class of the ideal sheaf of
$`D_{\rho}`. -/
theorem IsRegular.classGroupAddEquivLineBundleClass_divisorClass_pi_single (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones]
    (ρ : Φ.Ray) :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    hreg.classGroupAddEquivLineBundleClass R (Φ.divisorClass (Pi.single ρ 1)) =
      Additive.ofMul (LineBundleClass.mk
        (Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton
          (Φ.rayGenericPoint R ρ).property).toInvertibleSheaf)⁻¹ := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  rw [IsRegular.classGroupAddEquivLineBundleClass, AddEquiv.trans_apply,
    classGroupAddEquivSchemeClassGroup_divisorClass,
    invariantWeilDivisor_pi_single, WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul,
    classGroupAddEquivLineBundleClassOfUniqueFactorizationMonoid_divisorClass_ofPoint]

/-- On a regular nonempty finite fan over a Noetherian unique factorization domain, the presentation
$`M \to \mathbb{Z}^{\Sigma(1)} \to \operatorname{Pic}(X_{\Phi,R})` is exact at
$`\mathbb{Z}^{\Sigma(1)}`. -/
theorem IsRegular.exact_characterDivisor_weilToLineBundleClassHom_invariantWeilDivisor
    (hreg : Φ.IsRegular) [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Nonempty Φ.cones] :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    Function.Exact Φ.characterDivisor
      ((Scheme.CartierDivisor.weilToLineBundleClassHom (Φ.finiteFanScheme R)).comp
        (Φ.invariantWeilDivisor R)) := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  intro a
  rw [AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker,
    Scheme.CartierDivisor.ker_weilToLineBundleClassHom,
    Φ.invariantWeilDivisor_mem_principalSubgroup_iff R]
  rfl

/-- On a regular nonempty finite fan over a Noetherian unique factorization domain, every
line-bundle class on $`X_{\Phi,R}` comes from an invariant Weil divisor. -/
theorem IsRegular.surjective_weilToLineBundleClassHom_invariantWeilDivisor
    (hreg : Φ.IsRegular) [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Nonempty Φ.cones] :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    Function.Surjective
      ((Scheme.CartierDivisor.weilToLineBundleClassHom (Φ.finiteFanScheme R)).comp
        (Φ.invariantWeilDivisor R)) := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  intro x
  obtain ⟨D, rfl⟩ :=
    Scheme.CartierDivisor.weilToLineBundleClassHom_surjective (X := Φ.finiteFanScheme R) x
  obtain ⟨g, a, hga⟩ := Φ.exists_sub_principalDivisor_eq_invariantWeilDivisor R D
  exact ⟨a, by
    rw [AddMonoidHom.comp_apply, ← hga, map_sub,
      Scheme.CartierDivisor.weilToLineBundleClassHom_principalDivisor, sub_zero]⟩

/-- On a regular nonempty finite fan, the Picard groups $`\operatorname{Pic}(X_{\Phi,R})` and
$`\operatorname{Pic}(X_{\Phi,S})` over any two Noetherian unique factorization domains {lean}`R` and
{lean}`S` are canonically isomorphic via {lean}`Φ.ClassGroup`. -/
noncomputable def IsRegular.lineBundleClassChangeCoeffAddEquiv (hreg : Φ.IsRegular) (S : Type u)
    [CommRing S] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] [Nonempty Φ.cones] :
    Additive (LineBundleClass (Φ.finiteFanScheme R)) ≃+
      Additive (LineBundleClass (Φ.finiteFanScheme S)) :=
  (hreg.classGroupAddEquivLineBundleClass R).symm.trans
    (hreg.classGroupAddEquivLineBundleClass S)

/-- Changing coefficients sends the line-bundle class of the Cartier divisor of
{lean}`Φ.invariantWeilDivisor R a` to that of {lean}`Φ.invariantWeilDivisor S a`. -/
@[simp]
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_toLineBundleClass_invariantWeilDivisor
    (hreg : Φ.IsRegular) (S : Type u) [CommRing S] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [Nonempty Φ.cones] (a : Φ.Ray → ℤ) :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    letI := hreg.uniqueFactorizationMonoid_stalk S
    hreg.lineBundleClassChangeCoeffAddEquiv R S
        (Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
          (Φ.invariantWeilDivisor R a)).toLineBundleClass) =
      Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
        (Φ.invariantWeilDivisor S a)).toLineBundleClass := by
  simp [IsRegular.lineBundleClassChangeCoeffAddEquiv]

/-- Changing coefficients from {lean}`R` to {lean}`R` is the identity on
$`\operatorname{Pic}(X_{\Phi,R})`. -/
@[simp]
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_self (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones] :
    hreg.lineBundleClassChangeCoeffAddEquiv R R = AddEquiv.refl _ := by
  ext x
  simp [IsRegular.lineBundleClassChangeCoeffAddEquiv]

/-- The inverse of changing coefficients from {lean}`R` to {lean}`S` on Picard groups changes from
{lean}`S` to {lean}`R`. -/
@[simp]
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_symm (hreg : Φ.IsRegular) (S : Type u)
    [CommRing S] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] [Nonempty Φ.cones] :
    (hreg.lineBundleClassChangeCoeffAddEquiv R S).symm =
      hreg.lineBundleClassChangeCoeffAddEquiv S R := by
  ext x
  simp [IsRegular.lineBundleClassChangeCoeffAddEquiv, AddEquiv.symm_trans_apply]

/-- Changing coefficients successively from {lean}`R` to {lean}`S` to {lean}`T` on Picard groups
agrees with changing from {lean}`R` to {lean}`T`. -/
@[simp]
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_trans (hreg : Φ.IsRegular) (S T : Type u)
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [CommRing T] [IsDomain T] [IsNoetherianRing T] [UniqueFactorizationMonoid T]
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones] :
    (hreg.lineBundleClassChangeCoeffAddEquiv R S).trans
        (hreg.lineBundleClassChangeCoeffAddEquiv S T) =
      hreg.lineBundleClassChangeCoeffAddEquiv R T := by
  ext x
  simp [IsRegular.lineBundleClassChangeCoeffAddEquiv]

/-- Applying Picard coefficient change from {lean}`R` to {lean}`S` and then from {lean}`S` to
{lean}`T` is changing from {lean}`R` to {lean}`T`. -/
@[simp]
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_lineBundleClassChangeCoeffAddEquiv
    (hreg : Φ.IsRegular) (S T : Type u) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [UniqueFactorizationMonoid S] [CommRing T] [IsDomain T] [IsNoetherianRing T]
    [UniqueFactorizationMonoid T] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Nonempty Φ.cones] (x : Additive (LineBundleClass (Φ.finiteFanScheme R))) :
    hreg.lineBundleClassChangeCoeffAddEquiv S T (hreg.lineBundleClassChangeCoeffAddEquiv R S x) =
      hreg.lineBundleClassChangeCoeffAddEquiv R T x :=
  congrFun (congrArg DFunLike.coe (hreg.lineBundleClassChangeCoeffAddEquiv_trans R S T)) x

private theorem lineBundleClassChangeCoeffAddEquiv_single_eq_pullback (hreg : Φ.IsRegular)
    (S : Type u) [CommRing S] [Algebra R S] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [Nonempty Φ.cones] (ρ : Φ.Ray) :
    hreg.lineBundleClassChangeCoeffAddEquiv R S
        (hreg.classGroupAddEquivLineBundleClass R (Φ.divisorClass (Pi.single ρ 1))) =
      Additive.ofMul (LineBundleClass.pullback (Φ.finiteFanSchemeMap R S)
        (hreg.classGroupAddEquivLineBundleClass R (Φ.divisorClass (Pi.single ρ 1))).toMul) := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  let := hreg.uniqueFactorizationMonoid_stalk S
  rw [IsRegular.lineBundleClassChangeCoeffAddEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply,
    hreg.classGroupAddEquivLineBundleClass_divisorClass_pi_single S ρ,
    hreg.classGroupAddEquivLineBundleClass_divisorClass_pi_single R ρ,
    toMul_ofMul, LineBundleClass.pullback_inv]
  have hIR := Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton
    (Φ.rayGenericPoint R ρ).property
  have hIS := Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton
    (Φ.rayGenericPoint S ρ).property
  have hIS' : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩).comap
      (Φ.finiteFanSchemeMap R S)).IsEffectiveCartier := by
    rw [Φ.comap_vanishingIdeal_rayGenericPoint R S ρ]
    exact hIS
  rw [hIR.pullback_mk_toInvertibleSheaf hIS',
    LineBundleClass.mk_toInvertibleSheaf_congr hIS' hIS
      (Φ.comap_vanishingIdeal_rayGenericPoint R S ρ)]

/-- On a regular nonempty finite fan over an {lean}`R`-algebra {lean}`S` of Noetherian unique
factorization domains, {name}`IsRegular.lineBundleClassChangeCoeffAddEquiv` agrees with
{name}`LineBundleClass.pullback` along {lean}`Φ.finiteFanSchemeMap R S`. -/
theorem IsRegular.lineBundleClassChangeCoeffAddEquiv_eq_pullback (hreg : Φ.IsRegular)
    (S : Type u) [CommRing S] [Algebra R S] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [Nonempty Φ.cones] (x : Additive (LineBundleClass (Φ.finiteFanScheme R))) :
    hreg.lineBundleClassChangeCoeffAddEquiv R S x =
      Additive.ofMul (LineBundleClass.pullback (Φ.finiteFanSchemeMap R S) x.toMul) := by
  let := hreg.uniqueFactorizationMonoid_stalk R
  let := hreg.uniqueFactorizationMonoid_stalk S
  obtain ⟨y, rfl⟩ := (hreg.classGroupAddEquivLineBundleClass R).surjective x
  obtain ⟨a, rfl⟩ := divisorClass_surjective y
  have := Fintype.ofFinite Φ.Ray
  have ha : a = ∑ ρ : Φ.Ray, a ρ • Pi.single ρ 1 := by
    ext ρ'
    simp [Pi.single_apply]
  have hpb (z : Additive (LineBundleClass (Φ.finiteFanScheme R))) :
      (LineBundleClass.pullbackHom (Φ.finiteFanSchemeMap R S)).toAdditive z =
        Additive.ofMul (LineBundleClass.pullback (Φ.finiteFanSchemeMap R S) z.toMul) := by
    simp
  rw [← hpb, ha]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun ρ _ ↦ congrArg (a ρ • ·) ?_
  rw [hpb]
  exact Φ.lineBundleClassChangeCoeffAddEquiv_single_eq_pullback R hreg S ρ

section Complete

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

/-- If a fan has a regular cone spanning the ambient space, the Weil divisor class group
$`\operatorname{Cl}(X_{\Phi,R})` over a Noetherian unique factorization domain is torsion-free. -/
theorem isTorsionFree_schemeClassGroup_of_isRegularCone {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hregσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    letI : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
    Module.IsTorsionFree ℤ
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  let : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
  have := isTorsionFree_classGroup_of_isRegularCone hσ hregσ hspan
  exact (Φ.classGroupAddEquivSchemeClassGroup R).toIntLinearEquiv.symm.injective.moduleIsTorsionFree
    (R := ℤ) _ (fun r m ↦ map_zsmul _ r m)

/-- If a fan has a regular cone spanning the ambient space, the Weil divisor class group
$`\operatorname{Cl}(X_{\Phi,R})` over a Noetherian unique factorization domain is a free abelian
group. -/
theorem free_schemeClassGroup_of_isRegularCone {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hregσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    letI : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
    Module.Free ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  let : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
  have := free_classGroup_of_isRegularCone hσ hregσ hspan
  exact Module.Free.of_equiv (Φ.classGroupAddEquivSchemeClassGroup R).toIntLinearEquiv

/-- When the character divisor map of {lean}`Φ` is injective,
$`\operatorname{rank} \operatorname{Cl}(X_{\Phi,R}) + \operatorname{rank} N = \#\operatorname{Ray}(\Phi)`.
-/
theorem finrank_schemeClassGroup_add_finrank_of_injective [Nonempty Φ.cones]
    (hinj : Function.Injective Φ.characterDivisor) :
    Module.finrank ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup +
        Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  rw [← (Φ.classGroupAddEquivSchemeClassGroup R).toIntLinearEquiv.finrank_eq]
  exact finrank_classGroup_add_finrank_of_injective hinj

/-- On a regular fan with a cone spanning the ambient space, the Picard group
$`\operatorname{Pic}(X_{\Phi,R})` over a Noetherian unique factorization domain is torsion-free. -/
theorem IsRegular.isTorsionFree_lineBundleClass_of_span_eq_top (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Module.IsTorsionFree ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  have : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
  have := isTorsionFree_classGroup_of_isRegularCone hσ (isRegular_iff.1 hreg σ hσ) hspan
  exact (hreg.classGroupAddEquivLineBundleClass R).toIntLinearEquiv.symm.injective
    |>.moduleIsTorsionFree (R := ℤ) _ (fun r m ↦ map_zsmul _ r m)

/-- On a regular fan with a cone spanning the ambient space, the Picard group
$`\operatorname{Pic}(X_{\Phi,R})` over a Noetherian unique factorization domain is a free abelian
group. -/
theorem IsRegular.free_lineBundleClass_of_span_eq_top (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Module.Free ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  have : Nonempty Φ.cones := ⟨⟨σ, hσ⟩⟩
  have := free_classGroup_of_isRegularCone hσ (isRegular_iff.1 hreg σ hσ) hspan
  exact Module.Free.of_equiv (hreg.classGroupAddEquivLineBundleClass R).toIntLinearEquiv

/-- On a regular nonempty finite fan whose character divisor map is injective,
$`\operatorname{rank} \operatorname{Pic}(X_{\Phi,R}) + \operatorname{rank} N = \#\operatorname{Ray}(\Phi)`.
-/
theorem IsRegular.finrank_lineBundleClass_add_finrank_of_injective (hreg : Φ.IsRegular)
    [Nonempty Φ.cones] (hinj : Function.Injective Φ.characterDivisor) :
    Module.finrank ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) + Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  rw [← (hreg.classGroupAddEquivLineBundleClass R).toIntLinearEquiv.finrank_eq]
  exact finrank_classGroup_add_finrank_of_injective hinj

/-- For a complete regular fan over a Noetherian unique factorization domain, the Weil divisor
class group $`\operatorname{Cl}(X_{\Phi,R})` is torsion-free. -/
theorem IsComplete.isTorsionFree_schemeClassGroup (hcomp : Φ.IsComplete)
    (hreg : Φ.IsRegular) :
    letI := hcomp.nonempty_cones
    Module.IsTorsionFree ℤ
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  obtain ⟨σ, hσ, hspan⟩ := hcomp.exists_mem_cones_span_eq_top
  exact isTorsionFree_schemeClassGroup_of_isRegularCone R hσ (isRegular_iff.1 hreg σ hσ) hspan

/-- For a complete regular fan over a Noetherian unique factorization domain, the Weil divisor
class group $`\operatorname{Cl}(X_{\Phi,R})` is a free abelian group. -/
theorem IsComplete.free_schemeClassGroup (hcomp : Φ.IsComplete)
    (hreg : Φ.IsRegular) :
    letI := hcomp.nonempty_cones
    Module.Free ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  obtain ⟨σ, hσ, hspan⟩ := hcomp.exists_mem_cones_span_eq_top
  exact free_schemeClassGroup_of_isRegularCone R hσ (isRegular_iff.1 hreg σ hσ) hspan

/-- For a complete fan over a Noetherian unique factorization domain,
$`\operatorname{rank} \operatorname{Cl}(X_{\Phi,R}) + \operatorname{rank} N = \#\operatorname{Ray}(\Phi)`.
-/
theorem IsComplete.finrank_schemeClassGroup_add_finrank (hcomp : Φ.IsComplete) :
    letI := hcomp.nonempty_cones
    Module.finrank ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup +
        Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  let := hcomp.nonempty_cones
  exact finrank_schemeClassGroup_add_finrank_of_injective R hcomp.characterDivisor_injective

/-- For a complete regular fan over a Noetherian unique factorization domain, the Picard group
$`\operatorname{Pic}(X_{\Phi,R})` is torsion-free. -/
theorem IsComplete.isTorsionFree_lineBundleClass (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.IsTorsionFree ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  obtain ⟨σ, hσ, hspan⟩ := hcomp.exists_mem_cones_span_eq_top
  exact hreg.isTorsionFree_lineBundleClass_of_span_eq_top R hσ hspan

/-- For a complete regular fan over a Noetherian unique factorization domain, the Picard group
$`\operatorname{Pic}(X_{\Phi,R})` is a free abelian group. -/
theorem IsComplete.free_lineBundleClass (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.Free ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  obtain ⟨σ, hσ, hspan⟩ := hcomp.exists_mem_cones_span_eq_top
  exact hreg.free_lineBundleClass_of_span_eq_top R hσ hspan

/-- For a complete regular fan over a Noetherian unique factorization domain,
$`\operatorname{rank} \operatorname{Pic}(X_{\Phi,R}) + \operatorname{rank} N = \#\operatorname{Ray}(\Phi)`.
-/
theorem IsComplete.finrank_lineBundleClass_add_finrank (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.finrank ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) + Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  have := hcomp.nonempty_cones
  exact hreg.finrank_lineBundleClass_add_finrank_of_injective R hcomp.characterDivisor_injective

end Complete

end Regular

/-! ### Regular affine charts and the split torus -/

section Checks

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

omit Φ in
/-- The Weil divisor class group of the toric scheme of a single regular cone over a Noetherian
unique factorization domain is trivial. -/
theorem subsingleton_schemeClassGroup_ofCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) :
    Subsingleton
      (WeilDivisor.OrderSystem.ofScheme
        ((ofCone hi hσ.toIsToricCone).finiteFanScheme R)).ClassGroup :=
  have := subsingleton_classGroup_ofCone hi hσ
  ((ofCone hi hσ.toIsToricCone).classGroupAddEquivSchemeClassGroup R).symm.toEquiv.subsingleton

omit Φ in
/-- The Picard group of the toric scheme of a single regular cone over a Noetherian unique
factorization domain is trivial. -/
theorem subsingleton_lineBundleClass_ofCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) :
    Subsingleton
      (LineBundleClass ((ofCone hi hσ.toIsToricCone).finiteFanScheme R)) :=
  have := subsingleton_classGroup_ofCone hi hσ
  let e := (isRegular_ofCone hi hσ).classGroupAddEquivLineBundleClass R
  (e.toEquiv.trans Additive.toMul).symm.subsingleton

omit Φ in
/-- The Weil divisor class group of the split torus (the fan of the zero cone) over a Noetherian
unique factorization domain is trivial. -/
instance subsingleton_schemeClassGroup_ofCone_bot (hi : IsIntegralLattice i) :
    Subsingleton
      (WeilDivisor.OrderSystem.ofScheme
        ((ofCone hi (isRegularCone_bot hi).toIsToricCone).finiteFanScheme R)).ClassGroup :=
  subsingleton_schemeClassGroup_ofCone R hi (isRegularCone_bot hi)

omit Φ in
/-- The Picard group of the split torus (the fan of the zero cone) over a Noetherian unique
factorization domain is trivial. -/
instance subsingleton_lineBundleClass_ofCone_bot (hi : IsIntegralLattice i) :
    Subsingleton
      (LineBundleClass
        ((ofCone hi (isRegularCone_bot hi).toIsToricCone).finiteFanScheme R)) :=
  subsingleton_lineBundleClass_ofCone R hi (isRegularCone_bot hi)

end Checks

end TauCeti.Toric.Fan
