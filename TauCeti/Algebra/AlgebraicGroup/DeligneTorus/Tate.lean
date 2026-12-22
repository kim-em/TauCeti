/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm character and the Tate comodules of the Deligne torus

The norm $`\operatorname{Nm} : S \to \mathbb{G}_m` of the Deligne torus
$`S = \operatorname{Res}_{\mathbb{C}/\mathbb{R}} \mathbb{G}_m` is a character, so it is a group-like
element of the coordinate Hopf algebra $`S`: by the Yoneda lemma it is the norm of the universal
point of $`S`. A group-like element $`\chi` makes every real vector space $`M` a comodule, with
coaction $`v \mapsto v \otimes \chi` ({name}`TauCeti.Comodule.groupLike`). For
$`\chi = \operatorname{Nm}^m` this is the Tate comodule $`\mathbb{R}(m)`, on which a point $`g` of
$`S` acts by the scalar $`\operatorname{Nm}(g)^m`. On real points
$`z \in S(\mathbb{R}) = \mathbb{C}^x` this is $`|z|^{2 m} = z^m \cdot \overline{z}^m`, so in the
homology convention of {name}`TauCeti.DeligneTorus.hodgeComponent` the Tate comodule has the single
Hodge type $`(-m, -m)` and is pure of weight $`-2 \cdot m`, matching the Tate Hodge structure
{name (scope := "TauCeti.Geometry.Hodge.Tate.Basic")}`TauCeti.Hodge.tate`.

Over a complex algebra $`R`, where $`S(R) \simeq R^x \times R^x`
({name}`TauCeti.DeligneTorus.complexSplitting`), the norm of a point with coordinates $`(z_1, z_2)`
is $`z_1 \cdot z_2`, the character $`(1, 1)` ({name}`TauCeti.DeligneTorus.norm_eq_characterGroup`).
This is what pins the Hodge type.

## Main definitions

* {forward}`TauCeti.DeligneTorus.normUnit`: the norm character, as a unit of $`S`.
* {forward}`TauCeti.DeligneTorus.normGroupLike`: the norm character, as a group-like element of
  $`S`.
* {forward}`TauCeti.DeligneTorus.tateComodule` $`M` $`m`: the comodule structure
  $`v \mapsto v \otimes \operatorname{Nm}^m` on a real vector space $`M`; for $`M = \mathbb{R}` it
  is the one-dimensional Tate comodule $`\mathbb{R}(m)`.

## Main results

* {forward}`TauCeti.DeligneTorus.normHom_T_one`: the norm morphism
  {lean}`TauCeti.NormTorus.normHom ℝ ℂ` sends the coordinate $`T` of $`\mathbb{G}_m` to the norm
  character.
* {forward}`TauCeti.DeligneTorus.apply_normUnit`: a point $`g` of $`S` sends the norm character to
  $`\operatorname{Nm}(g)`.
* {forward}`TauCeti.DeligneTorus.val_normGroupLike_ne_one`: the norm character is not trivial.
* {forward}`TauCeti.DeligneTorus.endOfPoint_tateComodule`: a point $`g` acts on $`\mathbb{R}(m)` by
  $`\operatorname{Nm}(g)^m`.
* {forward}`TauCeti.DeligneTorus.hodgeComponent_tateComodule`: the Tate comodule has the single
  Hodge type $`(-m, -m)`.
* {forward}`TauCeti.DeligneTorus.isHodgeDecomposition_tateComodule`: its Hodge components form a
  Hodge decomposition of weight $`-2 \cdot m`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, *Hodge structures as representations of
  $`S`*, pp. 26–27.
* P. Deligne, _Travaux de Shimura_, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open WithConv TauCeti.Algebra
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-! ### The norm character -/

/-- *The norm character* $`\operatorname{Nm} : S \to \mathbb{G}_m`, as a unit of the coordinate ring
{name}`S`: the norm of the universal point of {name}`S`. A point $`g` of {name}`S` sends it to
$`\operatorname{Nm}(g)` ({forward}`apply_normUnit`). -/
noncomputable def normUnit : Sˣ :=
  norm S (toConv (AlgHom.id ℝ S))

/-- A point {lean}`g` of {name}`S` sends the image under {lean}`TauCeti.NormTorus.normHom ℝ ℂ` of
the coordinate $`T` of $`\mathbb{G}_m` to the norm $`\operatorname{Nm}(g)`:
{name}`TauCeti.NormTorus.pointsMulEquiv_comp_normHom` evaluated at $`T`. The public form is
{forward}`apply_normUnit`. -/
private theorem apply_normHom_T_one {R : Type*} [CommRing R] [Algebra ℝ R]
    (g : WithConv (S →ₐ[ℝ] R)) :
    g.ofConv (NormTorus.normHom ℝ ℂ (LaurentPolynomial.T 1)) = (norm R g : R) := by
  have hg : WeilRestriction.multiplicativeGroupPoints ℝ ℂ R g = pointsMulEquiv R g :=
    Units.ext (by rw [WeilRestriction.multiplicativeGroupPoints_apply, coe_pointsMulEquiv])
  simpa [MultiplicativeGroup.pointsMulEquiv_apply, hg, norm_apply] using
    congrArg Units.val (NormTorus.pointsMulEquiv_comp_normHom g)

/-- The norm morphism {lean}`TauCeti.NormTorus.normHom ℝ ℂ` sends the coordinate $`T` of
$`\mathbb{G}_m` to the norm character. -/
@[simp]
theorem normHom_T_one : NormTorus.normHom ℝ ℂ (LaurentPolynomial.T 1) = (normUnit : S) := by
  rw [normUnit, ← apply_normHom_T_one, ofConv_toConv, AlgHom.id_apply]

/-- *A point of {name}`S` sends the norm character to its norm.* -/
@[simp]
theorem apply_normUnit {R : Type*} [CommRing R] [Algebra ℝ R] (g : WithConv (S →ₐ[ℝ] R)) :
    g.ofConv (normUnit : S) = (norm R g : R) := by
  rw [← normHom_T_one, apply_normHom_T_one]

/-- *The norm character is group-like*: $`\varepsilon(\operatorname{Nm}) = 1` and
$`\Delta(\operatorname{Nm}) = \operatorname{Nm} \otimes \operatorname{Nm}`. -/
theorem isGroupLikeElem_normUnit : IsGroupLikeElem ℝ (normUnit : S) where
  counit_eq_one := by
    simpa [TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom] using apply_normUnit (R := ℝ) 1
  comul_eq_tmul_self := by
    -- `Δ` is the point `comulAlgHom` of `S`, the product of the two inclusions of `S` in `S ⊗ S`
    have h := apply_normUnit (toConv (Bialgebra.comulAlgHom ℝ S))
    rw [ofConv_toConv, Bialgebra.comulAlgHom_apply, TauCeti.Bialgebra.comulPoint_eq_include_mul,
      map_mul, Units.val_mul, ← apply_normUnit, ← apply_normUnit] at h
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using h

/-- *The norm character* $`\operatorname{Nm} : S \to \mathbb{G}_m`, as a group-like element of the
coordinate Hopf algebra {name}`S`. -/
noncomputable def normGroupLike : GroupLike ℝ S :=
  ⟨normUnit, isGroupLikeElem_normUnit⟩

@[simp]
theorem val_normGroupLike : (normGroupLike : S) = normUnit :=
  (rfl)

/-- The unit underlying a power of the norm character is the power of {name}`normUnit`. -/
theorem val_normGroupLike_zpow (m : ℤ) :
    ((normGroupLike ^ m : GroupLike ℝ S) : S) = ((normUnit ^ m : Sˣ) : S) := by
  have h : GroupLike.toUnits ℝ normGroupLike = normUnit :=
    Units.ext (by rw [GroupLike.val_toUnits_apply, val_normGroupLike])
  rw [← h, ← map_zpow, GroupLike.val_toUnits_apply]

/-- *A point of {name}`S` sends $`\operatorname{Nm}^m` to the {lean}`m`-th power of its norm.* -/
@[simp]
theorem apply_normGroupLike_zpow {R : Type*} [CommRing R] [Algebra ℝ R]
    (g : WithConv (S →ₐ[ℝ] R)) (m : ℤ) :
    g.ofConv ((normGroupLike ^ m : GroupLike ℝ S) : S) = ((norm R g ^ m : Rˣ) : R) := by
  have h : Units.map (g.ofConv : S →* R) normUnit = norm R g :=
    Units.ext (by rw [Units.coe_map, MonoidHom.coe_ofClass, apply_normUnit])
  rw [val_normGroupLike_zpow, ← h, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- *The norm character is not trivial*: $`\operatorname{Nm} \ne 1` in $`O(S)`, since it takes the
value $`2` at the complex point of {name}`S` with split coordinates $`(2, 1)`. -/
theorem val_normGroupLike_ne_one : ((normGroupLike : GroupLike ℝ S) : S) ≠ 1 := by
  intro h
  let p : WithConv (S →ₐ[ℝ] ℂ) := (complexSplitting ℂ).symm (Units.mk0 2 two_ne_zero, 1)
  have hp : (norm ℂ p : ℂ) = 2 := by
    rw [coe_norm_eq_mul, MulEquiv.apply_symm_apply]
    simp
  have := congr(p.ofConv $h)
  norm_num [hp] at this

/-- The coordinate point {name}`splittingPoint` of {name}`S` sends $`\operatorname{Nm}^m` to
$`X^{(m,m)}`. -/
theorem splittingPoint_normGroupLike_zpow (m : ℤ) :
    splittingPoint.ofConv ((normGroupLike ^ m : GroupLike ℝ S) : S) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m, m)) (1 : ℂ) := by
  rw [apply_normGroupLike_zpow, norm_zpow_eq_characterGroup, characterGroup_splittingPoint]

/-! ### The Tate comodules -/

section Comodule

variable (M : Type*) [AddCommMonoid M] [Module ℝ M]

/-- *The Tate comodule* $`\mathbb{R}(m)`: the comodule structure on a real vector space {lean}`M`
with coaction $`v \mapsto v \otimes \operatorname{Nm}^m`, for the norm character
$`\operatorname{Nm}`. A point $`g` of {name}`S` acts on it by $`\operatorname{Nm}(g)^m`
({forward}`endOfPoint_tateComodule`), and it has the single Hodge type $`(-m, -m)`
({forward}`hodgeComponent_tateComodule`). For $`M = \mathbb{R}` it is the one-dimensional Tate
comodule. -/
noncomputable abbrev tateComodule (m : ℤ) : Comodule ℝ S M :=
  Comodule.groupLike (R := ℝ) (C := S) (M := M) (normGroupLike ^ m)

variable {M}

/-- The coaction of the Tate comodule $`\mathbb{R}(m)` is
$`v \mapsto v \otimes \operatorname{Nm}^m`. -/
@[simp]
theorem tateComodule_coact_apply (m : ℤ) (v : M) :
    (tateComodule M m).coact v =
      v ⊗ₜ[ℝ] ((normGroupLike ^ m : GroupLike ℝ S) : S) :=
  Comodule.groupLike_coact_apply _ v

/-- *A point of {name}`S` acts on $`\mathbb{R}(m)` by the {lean}`m`-th power of its norm.* -/
theorem endOfPoint_tateComodule {R : Type*} [CommRing R] [Algebra ℝ R]
    (g : WithConv (S →ₐ[ℝ] R)) (m : ℤ) :
    letI := tateComodule M m
    Comodule.endOfPoint M g.ofConv = ((norm R g ^ m : Rˣ) : R) • LinearMap.id := by
  rw [Comodule.endOfPoint_groupLike, apply_normGroupLike_zpow]

/-- *A real point $`z \in S(\mathbb{R}) = \mathbb{C}^x` acts on $`\mathbb{R}(m)` by
$`|z|^{2 \cdot m}`*, the {lean}`m`-th power of the squared modulus. -/
theorem endOfPoint_real_tateComodule (f : WithConv (S →ₐ[ℝ] ℝ)) (m : ℤ) :
    letI := tateComodule M m
    Comodule.endOfPoint M f.ofConv =
      (Complex.normSq (realPointsMulEquiv f) ^ m : ℝ) • LinearMap.id := by
  rw [endOfPoint_tateComodule, Units.val_zpow_eq_zpow_val, coe_norm_real]

end Comodule

/-! ### The Hodge type of the Tate comodules -/

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Every vector of the complexified Tate comodule $`\mathbb{C} \otimes \mathbb{R}(m)` has Hodge
type $`(-m, -m)`. -/
private theorem hodgeComponent_tateComodule_neg (m : ℤ) :
    letI := tateComodule M m
    hodgeComponent M (-m) (-m) = ⊤ := by
  let _ := tateComodule M m
  refine eq_top_iff.2 fun v _ ↦ mem_hodgeComponent_iff.2 ?_
  rw [Comodule.endOfPoint_groupLike, splittingPoint_normGroupLike_zpow, neg_neg,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Every Hodge component of $`\mathbb{C} \otimes \mathbb{R}(m)` other than $`V^{-m,-m}` vanishes.
-/
private theorem hodgeComponent_tateComodule_of_ne {m p q : ℤ} (h : ¬(p = -m ∧ q = -m)) :
    letI := tateComodule M m
    hodgeComponent M p q = ⊥ := by
  let _ := tateComodule M m
  have hne : (p, q) ≠ (-m, -m) := fun h' ↦ h (Prod.mk.inj h')
  have hdisj := (isInternal_hodgeComponent M).submodule_iSupIndep.pairwiseDisjoint hne
  simp only [Function.onFun, hodgeComponent_tateComodule_neg] at hdisj
  exact disjoint_top.1 hdisj

/-- *The Hodge type of the Tate comodule*: $`\mathbb{C} \otimes \mathbb{R}(m)` is its own Hodge
component $`V^{-m,-m}`, and every other Hodge component vanishes. -/
theorem hodgeComponent_tateComodule (m p q : ℤ) :
    letI := tateComodule M m
    hodgeComponent M p q = if p = -m ∧ q = -m then ⊤ else ⊥ := by
  let _ := tateComodule M m
  split_ifs with h
  · rw [h.1, h.2, hodgeComponent_tateComodule_neg]
  · exact hodgeComponent_tateComodule_of_ne h

/-- *The Tate comodule is pure of weight $`-2 \cdot m`*: the components $`p \mapsto V^{p, -2m - p}`
form a Hodge decomposition of weight $`-2 \cdot m`. With $`M = \mathbb{R}` this is the Hodge
structure $`\mathbb{R}(m)`. -/
theorem isHodgeDecomposition_tateComodule (m : ℤ) :
    letI := tateComodule M m
    Hodge.IsHodgeDecomposition (Hodge.complexificationConjugation M) (-2 * m)
      fun p ↦ hodgeComponent M p (-2 * m - p) := by
  let _ := tateComodule M m
  refine ⟨?_, fun p ↦ by rw [map_conj_hodgeComponent, sub_sub_cancel],
    ⟨-m, fun p hp ↦ hodgeComponent_tateComodule_of_ne (by omega)⟩⟩
  exact isInternal_hodgeComponent_of_pure fun p q hpq ↦ hodgeComponent_tateComodule_of_ne (by omega)

end TauCeti.DeligneTorus
