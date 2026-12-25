/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Character
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.CharacterCarry
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Character classes for the Artin map of a finite normal layer

Let $`\Gamma = U / V` be the Galois group of a finite normal layer. A character
$`\chi : \Gamma^{\mathrm{ab}} \to \mathbb{Q}/\mathbb{Z}` is a homomorphism
$`\Gamma \to \mathbb{Q}/\mathbb{Z}`, which is a class in $`H^1(\Gamma, \mathbb{Q}/\mathbb{Z})` for
the trivial action. The connecting map of the sequence
$`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0` of trivial $`\Gamma`-modules
sends it to a class $`\delta\chi \in H^2(\Gamma, \mathbb{Z})`, which is read in the Tate group of
degree $`2`. This is the class through which Artin and Tate characterize the Artin map:
$`\chi(\operatorname{artinMap}(a))` is the invariant of the cup product of the degree-zero class of
$`a` with $`\delta\chi`.

As elsewhere in this development, $`\mathbb{Q}/\mathbb{Z}` is the rational circle
{lean}`AddCircle (1 : ℚ)`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass`: the connecting class
  $`\delta\chi \in H^2(\Gamma, \mathbb{Z})` of a character
  $`\chi : \Gamma^{\mathrm{ab}} \to \mathbb{Q}/\mathbb{Z}`, in the Tate group of degree $`2`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup`: the class
  $`a_0 \cup \delta\chi` in $`H^2(\Gamma, A^V)` used in the character formula for the Artin map.

## Main results

* {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass_def`: $`\delta\chi` is the
  connecting class {name}`TauCeti.TateCohomology.characterConnectingClass` of the finite group
  $`\Gamma`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass_add`,
  {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass_zero`,
  {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass_neg`,
  {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterConnectingClass_sub`: $`\delta\chi` is
  additive in $`\chi`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup_apply`: the Artin character cup
  is the Tate cup product transported through the right unitor and the positive-degree comparison.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup_groundLevelEquiv`: for the
  ground-level element attached to an invariant $`x`, the Artin character cup is the image of
  $`\delta\chi` under the coefficient map $`\mathbb{Z} \to A^V`, $`n \mapsto n \cdot x`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup_groundLevelEquiv_eq_H2π`: for the
  same element, the Artin character cup is the class of the carry cocycle of $`\chi` and $`x`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup_eq_zero_of_mem_normSubgroup`: the
  cup vanishes when its ground-level argument is a norm.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.characterCarry_galOfOpenNormalEquiv_symm`: on the
  layer $`V \trianglelefteq G` of an open normal subgroup, the carry of a character of the layer is
  the carry of the same character read on $`G`.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §3.
* J.-P. Serre, _Local Fields_, Chapter XI, §3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G)

/-- The *connecting class* $`\delta\chi \in H^2(\Gamma, \mathbb{Z})` of a character
$`\chi : \Gamma^{\mathrm{ab}} \to \mathbb{Q}/\mathbb{Z}` of the Galois group $`\Gamma` of a finite
normal layer, in the Tate group of degree $`2`: the image of {lean}`χ`, as a class in
$`H^1(\Gamma, \mathbb{Q}/\mathbb{Z})` for the trivial action, under the connecting map of
$`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0`. This is
{name}`TauCeti.TateCohomology.characterConnectingClass` for the finite group $`\Gamma`. -/
def characterConnectingClass (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.TrivialTateH 2 :=
  TateCohomology.characterConnectingClass L.Gal χ

/-- The connecting class of a character of a layer is the connecting class of the character of
its Galois group. -/
theorem characterConnectingClass_def (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 :
    ℚ)) :
    L.characterConnectingClass χ = TateCohomology.characterConnectingClass L.Gal χ :=
  (rfl)

/-- The connecting class is additive in the character. -/
@[simp]
theorem characterConnectingClass_add
    (χ₁ χ₂ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.characterConnectingClass (χ₁ + χ₂) =
      L.characterConnectingClass χ₁ + L.characterConnectingClass χ₂ := by
  simp only [characterConnectingClass_def, map_add]

/-- The connecting class of the trivial character vanishes. -/
@[simp]
theorem characterConnectingClass_zero : L.characterConnectingClass 0 = 0 := by
  simp only [characterConnectingClass_def, map_zero]

/-- The connecting class of the negated character is the negated class. -/
@[simp]
theorem characterConnectingClass_neg (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 :
    ℚ)) :
    L.characterConnectingClass (-χ) = -L.characterConnectingClass χ := by
  simp only [characterConnectingClass_def, map_neg]

/-- The connecting class of a difference of characters is the difference of their classes. -/
@[simp]
theorem characterConnectingClass_sub
    (χ₁ χ₂ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.characterConnectingClass (χ₁ - χ₂) =
      L.characterConnectingClass χ₁ - L.characterConnectingClass χ₂ := by
  simp only [characterConnectingClass_def, map_sub]

section Formation

variable (F : Formation G)

/-- The class $`a_0 \cup \delta\chi \in H^2(\Gamma, A^V)` used in the character formula for the
Artin map, where $`a_0` is the degree-zero Tate class of $`a` and $`\delta\chi` is the connecting
class of the character $`\chi`. The cup product lands in the cohomology of
$`A^V \otimes \mathbb{Z}`; the right unitor identifies this coefficient representation with $`A^V`,
and positive Tate cohomology is then identified with ordinary group cohomology. -/
def artinCharacterCup :
    F.level L.ground →+
      (Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) →+ L.H F 2 where
  toFun a :=
    { toFun := fun χ =>
        (L.tateHIsoH F 2).hom <|
          (tateCohomologyFunctor 2).map (ρ_ (L.rep F)).hom <|
            TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (zero_add 2)
              (L.zeroTateClass F a) (L.characterConnectingClass χ)
      map_zero' := by simp
      map_add' := by intros; simp }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The Artin character cup evaluates as the Tate cup product of $`a_0` with $`\delta\chi`,
transported through the right unitor and the comparison between positive Tate and ordinary
cohomology. -/
theorem artinCharacterCup_apply (a : F.level L.ground)
    (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F a χ =
      (L.tateHIsoH F 2).hom
        ((tateCohomologyFunctor 2).map (ρ_ (L.rep F)).hom
          (TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (zero_add 2)
            (L.zeroTateClass F a) (L.characterConnectingClass χ))) :=
  by simp [artinCharacterCup]

/-- For the ground-level element attached to an invariant $`x \in (A^V)^{U/V}`, the Artin character
cup $`a_0 \cup \delta\chi` is the image of $`\delta\chi` under the map of coefficients
$`\mathbb{Z} \to A^V`, $`n \mapsto n \cdot x`, written as
$`n \mapsto n \otimes x \mapsto x \otimes n \mapsto n \cdot x`.
-/
theorem artinCharacterCup_groundLevelEquiv (x : (L.rep F).ρ.invariants)
    (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F (L.groundLevelEquiv F x) χ =
      (L.tateHIsoH F 2).hom ((tateCohomologyFunctor 2).map
        (Rep.tensorInvariant (Rep.trivial ℤ L.Gal ℤ) x ≫ (β_ _ (L.rep F)).hom ≫
          (ρ_ (L.rep F)).hom) (L.characterConnectingClass χ)) := by
  rw [artinCharacterCup_apply, zeroTateClass_groundLevelEquiv, TateCohomology.cup_zero_left,
    TateCohomology.cup0H_H0π]
  simp only [Functor.map_comp, ModuleCat.comp_apply]

/-- *The Artin character cup is the carry class.* For an invariant {lean}`x` of the coefficient
module of the layer and a character {lean}`χ` of its abelianized Galois group, the class
$`a_0 \cup \delta\chi` of the character formula, for the ground-level element $`a` corresponding to
{lean}`x`, is the class of the carry cocycle
$`(g, h) \mapsto \lfloor\chi'(g) + \chi'(h)\rfloor \cdot x`. -/
theorem artinCharacterCup_groundLevelEquiv_eq_H2π (x : (L.rep F).ρ.invariants)
    (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F (L.groundLevelEquiv F x) χ =
      groupCohomology.H2π (L.rep F) (TauCeti.groupCohomology.characterCarryCocycles₂
        (χ.comp Group.Abelianization.of.toAdditive) (L.rep F) x) := by
  rw [artinCharacterCup_apply, zeroTateClass_groundLevelEquiv, characterConnectingClass_def,
    TateCohomology.cup_characterConnectingClass_eq_H2π, ← Iso.app_inv, ← tateHIsoH_def]
  exact (L.tateHIsoH F 2).inv_hom_id_apply _

/-- The Artin character cup vanishes on the norm subgroup. -/
theorem artinCharacterCup_eq_zero_of_mem_normSubgroup (a : F.level L.ground)
    (χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ))
    (ha : a ∈ L.normSubgroup F) :
    L.artinCharacterCup F a χ = 0 := by
  rw [← L.zeroTateClass_eq_zero_iff F a] at ha
  rw [artinCharacterCup_apply, ha]
  simp

end Formation

section OpenNormal

variable (V : OpenNormalSubgroup G)

/-- *The carry of a character of the layer $`V \trianglelefteq G`, read on {lean}`G`.* If
$`\psi : G \to \mathbb{Q}/\mathbb{Z}` reads a character {lean}`χ` of the abelianized Galois group of
the layer $`V \trianglelefteq G` through the projection $`G \to G / V`, then the carry of {lean}`χ`
at the images of $`g, h \in G` is the carry of {lean}`ψ` at $`g, h`. -/
theorem characterCarry_galOfOpenNormalEquiv_symm
    (χ : Additive (Group.Abelianization (ofOpenNormal V).Gal) →+ AddCircle (1 : ℚ))
    (ψ : Additive G →+ AddCircle (1 : ℚ))
    (hχψ : ∀ g : G, ψ (.ofMul g) =
      χ (.ofMul (Group.Abelianization.of ((galOfOpenNormalEquiv V).symm (g : G ⧸ V.toSubgroup)))))
    (g h : G) :
    ContCohomology.characterCarry (χ.comp Group.Abelianization.of.toAdditive)
        ((galOfOpenNormalEquiv V).symm (g : G ⧸ V.toSubgroup))
        ((galOfOpenNormalEquiv V).symm (h : G ⧸ V.toSubgroup)) =
      ContCohomology.characterCarry ψ g h := by
  have hψ' : ψ = (χ.comp Group.Abelianization.of.toAdditive).comp (MonoidHom.toAdditive
      ((galOfOpenNormalEquiv V).symm.toMonoidHom.comp (QuotientGroup.mk' V.toSubgroup))) :=
    AddMonoidHom.ext fun g ↦ hχψ g.toMul
  simp only [hψ', ContCohomology.characterCarry_comp, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]

end OpenNormal

end TauCeti.ClassFieldTheory.NormalLayer
