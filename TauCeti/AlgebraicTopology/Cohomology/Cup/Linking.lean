/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cup.Bockstein
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion linking pairing of integral cohomology

Let $`X` be a space, write $`H^n(X; \mathbb{Z})` for its integral cohomology
{name}`TopCat.integralCohomology` and $`H^n(X; \mathbb{Q}/\mathbb{Z})` for its cohomology with
values in the rational circle $`\mathbb{Q}/\mathbb{Z}`, that is {lean}`AddCircle (1 : ℚ)`, and let
$`\beta : H^p(X; \mathbb{Q}/\mathbb{Z}) \longrightarrow H^{p+1}(X; \mathbb{Z})` be the Bockstein
homomorphism of the coefficient sequence
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z} \longrightarrow 0`
({name}`ModuleCat.ratAddCircleShortComplex`). For an integral homology class
$`z \in H_n(X; \mathbb{Z})` and $`p + q = n`, the *torsion linking pairing* against $`z`
({forward}`TopCat.torsionLinkingPairing`) is the biadditive map

$`\operatorname{Tors} H^{p+1}(X; \mathbb{Z}) \times \operatorname{Tors} H^q(X; \mathbb{Z}) \longrightarrow \mathbb{Q}/\mathbb{Z}`,
$`(\alpha, b) \mapsto \langle u \smile b, z\rangle` for any $`u` with $`\beta u = \alpha`,

where $`u \smile b \in H^n(X; \mathbb{Q}/\mathbb{Z})` is the cup product along the action of
$`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}` and $`\langle-, z\rangle` is the Kronecker pairing. For a
closed connected oriented $`n`-manifold and $`z` its fundamental class, this is the Bockstein
description of the linking form on the torsion of its homology, transported along Poincaré duality
(Conway–Friedl–Herrmann, Section 2).

Two facts make this well defined, both resting on the fact that $`H^k(X; \mathbb{Q})` has no
torsion, since multiplication by a nonzero integer is bijective on it
({name}`TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology_rat`):

* every torsion class $`\alpha` is a Bockstein: its image in $`H^{p+1}(X; \mathbb{Q})` is torsion,
  hence zero, so $`\alpha` lies in the image of $`\beta` by exactness of the coefficient sequence
  ({forward}`TopCat.exists_singularCohomologyBockstein_eq_of_mem_torsion`);
* the product $`u \smile b` does not depend on the choice of $`u` when $`b` is torsion: two choices
  differ by the reduction of a rational class $`r`, and $`r \smile b \in H^n(X; \mathbb{Q})` is
  torsion, hence zero ({forward}`TopCat.singularCup_eq_of_singularCohomologyBockstein_eq`).

The pairing is natural in the space ({forward}`TopCat.torsionLinkingPairing_naturality`), and it
satisfies the *symmetry law* ({forward}`TopCat.torsionLinkingPairing_symm`): for torsion classes
$`\alpha \in H^{p+1}(X; \mathbb{Z})` and $`b \in H^{q+1}(X; \mathbb{Z})` with $`p + q + 1 = n`,

$`L(\alpha, b) = (-1)^{(p + 1)(q + 1)} L(b, \alpha)`.

Indeed, for Bockstein lifts $`\beta u = \alpha` and $`\beta v = b`, the mixed-coefficient Bockstein
identity $`\beta u \smile v = (-1)^{p + 1} u \smile \beta v`
({name}`TopCat.singularCup_singularCohomologyBockstein_eq_zsmul`, for the pairing
{name}`ModuleCat.ratAddCircleMul` of $`\mathbb{Q}` with itself) and graded commutativity
$`v \smile \alpha = (-1)^{(p + 1) q} \alpha \smile v` ({name}`TopCat.singularCup_gradedComm`)
combine to $`u \smile b = (-1)^{(p + 1)(q + 1)} v \smile \alpha` in
$`H^n(X; \mathbb{Q}/\mathbb{Z})`.

## Main definitions and results

* {forward}`TopCat.torsionLinkingPairing`: the torsion linking pairing against an integral homology
  class, with {forward}`TopCat.torsionLinkingPairing_apply` its value through any Bockstein lift.
* {forward}`TopCat.exists_singularCohomologyBockstein_eq_of_mem_torsion`: a torsion class of
  integral cohomology is the Bockstein of a class with values in $`\mathbb{Q}/\mathbb{Z}`.
* {forward}`TopCat.singularCup_eq_of_singularCohomologyBockstein_eq`: classes with values in
  $`\mathbb{Q}/\mathbb{Z}` with the same Bockstein have the same cup product with a torsion integral
  class.
* {forward}`TopCat.torsionLinkingPairing_naturality`: naturality along continuous maps.
* {forward}`TopCat.torsionLinkingPairing_symm`: the symmetry law.

## References

* A. Conway, S. Friedl and G. Herrmann, _Linking forms revisited_, Pure Appl. Math. Q. 12 (2016),
  Section 2, equation (2.2) and Lemma 2.6.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti ModuleCat

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopCat

variable {X : TopCat.{0}}

/-- *Torsion integral classes are Bocksteins*: a torsion class $`\alpha \in H^{p+1}(X; \mathbb{Z})`
is the Bockstein $`\beta u` of a class $`u \in H^p(X; \mathbb{Q}/\mathbb{Z})`, for the coefficient
sequence
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z} \longrightarrow 0`.
-/
theorem exists_singularCohomologyBockstein_eq_of_mem_torsion {p : ℕ}
    {α : X.integralCohomology (p + 1)}
    (hα : α ∈ AddCommGroup.torsion (X.integralCohomology (p + 1))) :
    ∃ u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p,
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α := by
  -- The image of `α` in `Hᵖ⁺¹(X; ℚ)` is torsion, hence zero.
  exact (ShortComplex.moduleCat_exact_iff _).1 (X.singularCohomology_exact_coefficient₁
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact p (p + 1) rfl) α <|
    eq_zero_of_isOfFinAddOrder_singularCohomology_rat <| (AddCommGroup.mem_torsion _).1 <|
      AddSubgroup.mem_comap.1 <|
        AddCommGroup.le_comap_torsion (ModuleCat.Hom.hom _).toAddMonoidHom hα

/-- *The cup product with a torsion class only sees the Bockstein*: if
$`u, u' \in H^p(X; \mathbb{Q}/\mathbb{Z})` have the same Bockstein in $`H^{p+1}(X; \mathbb{Z})` and
$`b \in H^q(X; \mathbb{Z})` is torsion, then $`u \smile b = u' \smile b` in
$`H^n(X; \mathbb{Q}/\mathbb{Z})`, $`p + q = n`, the cup products being taken along the action of
$`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}`. -/
theorem singularCup_eq_of_singularCohomologyBockstein_eq {p q n : ℕ} (h : p + q = n)
    {u u' : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p}
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u =
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u')
    {b : X.integralCohomology q} (hb : b ∈ AddCommGroup.torsion (X.integralCohomology q)) :
    X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b =
      X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u'
        b := by
  -- `u - u'` is the reduction of a rational class `r`, by exactness of the coefficient sequence.
  obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 (X.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact p (p + 1) rfl) (u - u')
    (by rw [map_sub, hu, sub_self])
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  dsimp only at hr
  -- The reduction of `r` cupped with `b` is the reduction of the rational class `r ⌣ b`.
  rw [← hr, singularCup_homologyMap_linearYonedaObjMap_left,
    MonoidalCategory.rightUnitor_naturality, ← homologyMap_linearYonedaObjMap_singularCup]
  suffices hz : X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ ℚ)).hom p q n h r b = 0 by
    rw [hz, map_zero]
  -- `r ⌣ b` is torsion, hence zero.
  exact eq_zero_of_isOfFinAddOrder_singularCohomology_rat <| (AddCommGroup.mem_torsion _).1 <|
    AddSubgroup.mem_comap.1 <| AddCommGroup.le_comap_torsion (X.singularCup ℤ integralCoeffComul
      (ρ_ (ModuleCat.of ℤ ℚ)).hom p q n h r).toAddMonoidHom hb

/-- The value $`\langle u \smile b, z\rangle` of the torsion linking pairing, for the chosen
Bockstein lift $`u` of {lean}`α`. -/
private def torsionLinkingValue (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1))) (b : X.integralCohomology q) :
    AddCircle (1 : ℚ) :=
  (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
    (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h
    (exists_singularCohomologyBockstein_eq_of_mem_torsion α.property).choose b)).hom z

/-- The value of the torsion linking pairing can be computed with any Bockstein lift. -/
private lemma torsionLinkingValue_eq (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1))) {b : X.integralCohomology q}
    (hb : b ∈ AddCommGroup.torsion (X.integralCohomology q))
    (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
    torsionLinkingValue p q n h z α b =
      (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
        (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b)).hom z := by
  rw [torsionLinkingValue, singularCup_eq_of_singularCohomologyBockstein_eq h (u' := u) _ hb]
  rw [(exists_singularCohomologyBockstein_eq_of_mem_torsion α.property).choose_spec, hu]

/-- *The torsion linking pairing* of the integral cohomology of {lean}`X` against an integral
homology class $`z \in H_n(X; \mathbb{Z})`, for $`p + q = n`: the biadditive map
$`\operatorname{Tors} H^{p+1}(X; \mathbb{Z}) \times \operatorname{Tors} H^q(X; \mathbb{Z}) \longrightarrow \mathbb{Q}/\mathbb{Z}`
sending $`(\alpha, b)` to $`\langle u \smile b, z\rangle` for any
$`u \in H^p(X; \mathbb{Q}/\mathbb{Z})` whose Bockstein is $`\alpha`
({forward}`TopCat.torsionLinkingPairing_apply`). -/
def torsionLinkingPairing (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    AddCommGroup.torsion (X.integralCohomology (p + 1)) →+
      AddCommGroup.torsion (X.integralCohomology q) →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk'
    (fun α ↦ AddMonoidHom.mk' (fun b ↦ torsionLinkingValue p q n h z α b) (fun b b' ↦ by
      rw [torsionLinkingValue, torsionLinkingValue, torsionLinkingValue]
      simp only [AddSubgroup.coe_add, map_add, ModuleCat.hom_add, LinearMap.add_apply]))
    (fun α α' ↦ AddMonoidHom.ext fun b ↦ by
      -- Compute all three values with the sum of the chosen lifts of `α` and `α'`.
      obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
      obtain ⟨u', hu'⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α'.property
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [torsionLinkingValue_eq p q n h z _ b.property (u + u')
          (by rw [map_add, hu, hu', AddSubgroup.coe_add]),
        torsionLinkingValue_eq p q n h z α b.property u hu,
        torsionLinkingValue_eq p q n h z α' b.property u' hu']
      simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply])

/-- *The value of the torsion linking pairing*: if $`u \in H^p(X; \mathbb{Q}/\mathbb{Z})` has
Bockstein {lean}`α`, then the torsion linking pairing of {lean}`α` and {lean}`b` against {lean}`z`
is $`\langle u \smile b, z\rangle`. -/
theorem torsionLinkingPairing_apply (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (X.integralCohomology q))
    (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
    X.torsionLinkingPairing p q n h z α b =
      (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
        (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b)).hom z :=
  torsionLinkingValue_eq p q n h z α b.property u hu

/-- *Naturality of the torsion linking pairing*: for a continuous map $`f : X \longrightarrow Y`,
the pairing of the pullbacks $`f^* \alpha` and $`f^* b` against {lean}`z` is the pairing of
{lean}`α` and {lean}`b` against $`f_* z`. -/
theorem torsionLinkingPairing_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (Y.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (Y.integralCohomology q)) :
    X.torsionLinkingPairing p q n h z
        ⟨TopCat.singularCohomologyMap f (p + 1) α, AddSubgroup.mem_comap.1 <|
          AddCommGroup.le_comap_torsion (TopCat.singularCohomologyMap f (p + 1)).hom.toAddMonoidHom
            α.property⟩
        ⟨TopCat.singularCohomologyMap f q b, AddSubgroup.mem_comap.1 <|
          AddCommGroup.le_comap_torsion (TopCat.singularCohomologyMap f q).hom.toAddMonoidHom
            b.property⟩ =
      Y.torsionLinkingPairing p q n h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map f z) α b := by
  obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
  rw [Y.torsionLinkingPairing_apply p q n h _ α b u hu,
    X.torsionLinkingPairing_apply p q n h z _ _ (TopCat.singularCohomologyMap f p u) (by
      rw [← ConcreteCategory.comp_apply, ← singularCohomologyBockstein_naturality
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact f p (p + 1) rfl,
        ConcreteCategory.comp_apply, hu])]
  -- Pull the cup product back along `f`, then push the homology class forward.
  refine (congrArg (fun c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) n ↦ (X.singularKronecker ℤ n c).hom z)
    (singularCup_naturality f ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom
      p q n h u (b : Y.integralCohomology q))).trans ?_
  rw [singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- *Symmetry of the torsion linking pairing*: for torsion classes
$`\alpha \in H^{p+1}(X; \mathbb{Z})` and $`b \in H^{q+1}(X; \mathbb{Z})` and an integral homology
class $`z \in H_n(X; \mathbb{Z})`, $`n = p + q + 1`,

$`L(\alpha, b) = (-1)^{(p + 1)(q + 1)} L(b, \alpha)`. -/
theorem torsionLinkingPairing_symm (p q n : ℕ) (h : p + (q + 1) = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (X.integralCohomology (q + 1))) :
    X.torsionLinkingPairing p (q + 1) n h z α b =
      ((-1 : ℤ) ^ ((p + 1) * (q + 1))) • X.torsionLinkingPairing q (p + 1) n (by omega) z b α := by
  obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
  obtain ⟨v, hv⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion b.property
  rw [X.torsionLinkingPairing_apply p (q + 1) n h z α b u hu,
    X.torsionLinkingPairing_apply q (p + 1) n (by omega) z b α v hv]
  -- `β u ⌣ v = (-1)^(p + 1) u ⌣ β v`, by the mixed-coefficient Bockstein identity.
  have hB := X.singularCup_singularCohomologyBockstein_eq_zsmul ℤ integralCoeffComul
    ratAddCircleShortComplex_shortExact ratAddCircleShortComplex_shortExact ratAddCircleMul
    (λ_ _).hom (ρ_ _).hom whiskerRight_ratAddCircleShortComplex_f_comp_ratAddCircleMul
    whiskerLeft_ratAddCircleShortComplex_f_comp_ratAddCircleMul p q (p + 1) (q + 1) n rfl rfl
    (by omega) h u v
  -- `v ⌣ β u = (-1)^((p + 1) q) β u ⌣ v`, by graded commutativity.
  have hC := X.singularCup_gradedComm ℤ integralCoeffComul_comm (braiding_rightUnitor _)
    (by omega : (p + 1) + q = n) (α : X.integralCohomology (p + 1)) v
  rw [hu, hv] at hB
  -- The two signs combine to `(-1)^((p + 1)(q + 1))` squared, which is `1`.
  have hsign : ((-1 : ℤ) ^ ((p + 1) * (q + 1)) * ((-1) ^ ((p + 1) * q) * (-1) ^ (p + 1))) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨(p + 1) * (q + 1), by ring⟩
  rw [hC, hB]
  simp [smul_smul, hsign]

end TopCat
