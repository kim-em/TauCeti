/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.FirstChernClass
public import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Associated.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern classes of the lines of characters

Let $`P \to B` be a principal $`G`-bundle for a topological group $`G`, and let $`\chi : G \to U(1)`
be a continuous character. The group $`G` acts on $`\mathbb{C}` through $`\chi`, by
$`g \cdot w = \chi(g) w`; this is the model {forward}`TauCeti.CharacterLine` of χ, and the
associated bundle

$`P \times_\chi \mathbb{C}` = {forward_lean (ns := TauCeti)}`AssociatedBundle G P (CharacterLine χ)`

is a complex line bundle over $`B`. Its first Chern class is the element
{forward}`TauCeti.PrincipalBundle.characterFirstChernClass` of $`P` and $`\chi` in
$`H^2(B; \mathbb{Z})`. For instance, when $`G` is a
torus and $`P` is a finite stage $`ET_n \to BT_n` of the universal torus bundle,
$`P \times_\chi \mathbb{C}` is the line over $`BT_n` given by $`\chi`, the Borel construction of the
weight line $`\mathbb{C}_{\chi}` over a point. Whether its Euler class is $`+` or $`-` the
corresponding sum of coordinate classes depends on the convention for the action of the torus on
$`ET_n`; nothing in this file depends on that convention. For the finite models
$`(S^{2n+1})^\iota \to (\mathrm{CP}^n)^\iota` of Tau Ceti these classes are computed in
{module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character`.

This file shows that the first Chern class of the line of a character is additive in the
character:

$`c_1(P \times_{\chi \psi} \mathbb{C}) = c_1(P \times_\chi \mathbb{C}) + c_1(P \times_\psi \mathbb{C})`

({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_mul`). So
$`\chi \mapsto c_1(P \times_\chi \mathbb{C})` is a homomorphism from the character group of
continuous homomorphisms from $`G` to $`U(1)`, written additively, to $`H^2(B; \mathbb{Z})`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClassHom`). In particular the trivial
character has a line of first Chern class zero, the inverse character has the negative class, and
the $`k`-th power of a character has $`k` times its class
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_zpow`).

*The proof.* The line $`P \times_\chi \mathbb{C}` is the line
$`(P \times_\chi U(1)) \times_{U(1)} \mathbb{C}` of the principal $`U(1)`-bundle obtained by
extending the structure group along $`\chi`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_eq_extend`). The extension
$`P \times_{\chi \psi} U(1)` is the tensor product
$`(P \times_\chi U(1)) \otimes (P \times_\psi U(1))`
({name}`TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor`). The first Chern class of a tensor
product of circle bundles is the sum of their classes
({name}`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`). Equivalent principal $`U(1)`-bundles
have isomorphic lines, hence equal first Chern classes
({name}`TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`).

For a principal $`U(1)`-bundle $`P`, the identity character gives back the line of $`P`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_id`), so the line of weight $`k`, the
character $`z \mapsto z^k`, has first Chern class $`k \, c_1(P \times_{U(1)} \mathbb{C})`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_id_zpow`).

*Naturality.* The class of the line of a character is natural under pullback,
$`c_1(f^* P \times_\chi \mathbb{C}) = f^* c_1(P \times_\chi \mathbb{C})`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_pullback`). A continuous fibrewise map
$`\varphi : P \to Q` to a principal $`H`-bundle over the same base with
$`\varphi (p \cdot g) = \varphi p \cdot \rho g`, for a continuous homomorphism $`\rho : G \to H`,
identifies $`P \times_\rho H` with $`Q`. So the line of $`\psi \circ \rho` on $`P` and the line of
$`\psi` on $`Q` have the same class
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_comp_of_equivariant`). When $`Q` is a
principal $`U(1)`-bundle, the line of $`\rho` on $`P` has the class of the line
$`Q \times_{U(1)} \mathbb{C}`
({forward}`TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_equivariant`).

## Main definitions

* {forward}`TauCeti.CharacterLine` of χ: the line $`\mathbb{C}` on which $`G` acts through the
  character $`\chi`.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass` applied to P and χ: the first Chern
  class of $`P \times_\chi \mathbb{C}`.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClassHom` applied to P: the homomorphism
  $`\chi \mapsto c_1(P \times_\chi \mathbb{C})` from the additive character group.

## Main results

* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_eq_extend`: the line of $`\chi` is the
  line of the extension of $`P` along $`\chi`.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_mul`: $`c_1` is additive in the
  character.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_zpow`: the line of $`\chi^k` has first
  Chern class $`k \, c_1(P \times_\chi \mathbb{C})`.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_prod`: the product of finitely many
  characters has the line of the sum of their classes.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_id_zpow`: the line of weight $`k` of a
  principal $`U(1)`-bundle has $`k` times the first Chern class of its line.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_pullback`: the class of the line of a
  character is natural under pullback.
* {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_comp_of_equivariant`,
  {forward}`TauCeti.PrincipalBundle.characterFirstChernClass_eq_of_equivariant`: lines of characters
  along equivariant maps of principal bundles.

## References

* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the first Chern class of line bundles and tensor products).
* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes of weight lines).
-/

public section

noncomputable section

open Bundle Module MulOpposite

namespace TauCeti

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The *line of a character*: the complex line $`\mathbb{C}`, on which a topological group
{lean}`G` acts through a continuous character $`\chi : G \to U(1)`, by $`g \cdot w = \chi(g) w`
({forward}`TauCeti.CharacterLine.toComplex_smul`). -/
def CharacterLine (_χ : G →ₜ* Circle) : Type := ℂ

namespace CharacterLine

variable (χ : G →ₜ* Circle)

instance instNormedAddCommGroup : NormedAddCommGroup (CharacterLine χ) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance instNormedSpaceComplex : NormedSpace ℂ (CharacterLine χ) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

instance instNormedSpaceReal : NormedSpace ℝ (CharacterLine χ) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

instance instIsScalarTower : IsScalarTower ℝ ℂ (CharacterLine χ) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance instFiniteDimensional : FiniteDimensional ℂ (CharacterLine χ) :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- {lean}`G` acts on the line of {lean}`χ` through {lean}`χ`. -/
instance instDistribMulAction : DistribMulAction G (CharacterLine χ) :=
  DistribMulAction.compHom (CharacterLine χ) (Circle.coeHom.comp (χ : G →* Circle))

variable {χ} in
/-- {lean}`g` acts on the line of {lean}`χ` as the scalar {lean}`χ g`. -/
theorem smul_def (g : G) (w : CharacterLine χ) : g • w = (χ g : ℂ) • w :=
  (rfl)

instance instSMulCommClass : SMulCommClass G ℂ (CharacterLine χ) where
  smul_comm g c w := by rw [smul_def, smul_def, smul_comm]

instance instContinuousSMul : ContinuousSMul G (CharacterLine χ) where
  continuous_smul := by
    simp only [smul_def]
    exact (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_fst)).smul
      continuous_snd

/-- The line of {lean}`χ` as $`\mathbb{C}`. -/
def toComplex : CharacterLine χ ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ

variable {χ} in
/-- {lean}`g` acts on the line of {lean}`χ` by multiplication by {lean}`χ g`. -/
@[simp]
theorem toComplex_smul (g : G) (w : CharacterLine χ) :
    toComplex χ (g • w) = χ g • toComplex χ w := by
  rw [smul_def, map_smul, Circle.smul_def]

/-- The line of a character has complex dimension one. -/
theorem finrank_eq_one : finrank ℂ (CharacterLine χ) = 1 :=
  finrank_self ℂ

end CharacterLine

namespace PrincipalBundle

variable {B : Type} [TopologicalSpace B]

variable (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- The *first Chern class of the line of a character*: for a principal {lean}`G`-bundle $`P \to B`
and a continuous character $`\chi : G \to U(1)`, the class
$`c_1(P \times_\chi \mathbb{C}) \in H^2(B; \mathbb{Z})` of the complex line bundle associated to
{lean}`P` by the action of {lean}`G` on $`\mathbb{C}` through {lean}`χ`. -/
def characterFirstChernClass (χ : G →ₜ* Circle) :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
    (CharacterLine.finrank_eq_one χ)

/-- The first Chern class of the line of a character is that of the associated line bundle. -/
theorem characterFirstChernClass_def (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ =
      lineFirstChernClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
        (CharacterLine.finrank_eq_one χ) :=
  (rfl)

/-- *The line of a character is the line of the extension along it*: $`P \times_\chi \mathbb{C}` is
isomorphic to the line $`(P \times_\chi U(1)) \times_{U(1)} \mathbb{C}`, by
$`[p, w] \mapsto [[p, 1], w]`, so the two have the same first Chern class. -/
theorem characterFirstChernClass_eq_extend (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ =
      lineFirstChernClass ℂ
        (AssociatedBundle Circle (Extend P (χ : G →* Circle) (map_continuous χ)) ℂ)
        (finrank_self ℂ) := by
  rw [characterFirstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (CharacterLine.finrank_eq_one χ)
    (Extend.continuous_associatedEquivOfEquivariant (P := P) (χ : G →* Circle) (map_continuous χ)
      (CharacterLine.toComplex χ) CharacterLine.toComplex_smul)

/-- *The first Chern class of the line of a character is additive in the character*:
$`c_1(P \times_{\chi \psi} \mathbb{C}) = c_1(P \times_\chi \mathbb{C}) + c_1(P \times_\psi \mathbb{C})`.
-/
@[simp]
theorem characterFirstChernClass_mul (χ ψ : G →ₜ* Circle) :
    characterFirstChernClass P (χ * ψ) =
      characterFirstChernClass P χ + characterFirstChernClass P ψ := by
  rw [characterFirstChernClass_eq_extend, characterFirstChernClass_eq_extend,
    characterFirstChernClass_eq_extend, ← lineFirstChernClass_tensor]
  exact (Extend.mulPrincipalEquivTensor P χ ψ).lineFirstChernClass_eq

/-- *The trivial character has a line of first Chern class zero.* -/
@[simp]
theorem characterFirstChernClass_one : characterFirstChernClass P (1 : G →ₜ* Circle) = 0 := by
  have h := characterFirstChernClass_mul P (1 : G →ₜ* Circle) 1
  rw [mul_one] at h
  exact left_eq_add.1 h

/-- The *first Chern class of the line of a character*, as a homomorphism
$`\chi \mapsto c_1(P \times_\chi \mathbb{C})` from the group of continuous characters of continuous
homomorphisms from $`G` to $`U(1)`, written additively, to $`H^2(B; \mathbb{Z})`. -/
def characterFirstChernClassHom :
    Additive (G →ₜ* Circle) →+
      (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 where
  toFun χ := characterFirstChernClass P χ.toMul
  map_zero' := characterFirstChernClass_one P
  map_add' χ ψ := characterFirstChernClass_mul P χ.toMul ψ.toMul

@[simp]
theorem characterFirstChernClassHom_apply (χ : Additive (G →ₜ* Circle)) :
    characterFirstChernClassHom P χ = characterFirstChernClass P χ.toMul :=
  (rfl)

/-- The inverse character has a line of the negative first Chern class. -/
@[simp]
theorem characterFirstChernClass_inv (χ : G →ₜ* Circle) :
    characterFirstChernClass P χ⁻¹ = -characterFirstChernClass P χ :=
  map_neg (characterFirstChernClassHom P) (Additive.ofMul χ)

/-- The {lean}`k`-th power of a character has a line of {lean}`k` times its first Chern class. -/
@[simp]
theorem characterFirstChernClass_zpow (χ : G →ₜ* Circle) (k : ℤ) :
    characterFirstChernClass P (χ ^ k) = k • characterFirstChernClass P χ :=
  map_zsmul (characterFirstChernClassHom P) k (Additive.ofMul χ)

/-- The {lean}`n`-th power of a character has a line of {lean}`n` times its first Chern class. -/
@[simp]
theorem characterFirstChernClass_pow (χ : G →ₜ* Circle) (n : ℕ) :
    characterFirstChernClass P (χ ^ n) = n • characterFirstChernClass P χ :=
  map_nsmul (characterFirstChernClassHom P) n (Additive.ofMul χ)

/-- The product of a finite family of characters has a line of the sum of their first Chern
classes. -/
@[simp]
theorem characterFirstChernClass_prod {ι : Type*} (s : Finset ι) (χ : ι → G →ₜ* Circle) :
    characterFirstChernClass P (∏ i ∈ s, χ i) = ∑ i ∈ s, characterFirstChernClass P (χ i) :=
  map_prod (characterFirstChernClassHom P).toMultiplicative χ s

/-- The quotient of two characters has a line of the difference of their first Chern classes. -/
@[simp]
theorem characterFirstChernClass_div (χ ψ : G →ₜ* Circle) :
    characterFirstChernClass P (χ / ψ) =
      characterFirstChernClass P χ - characterFirstChernClass P ψ :=
  map_sub (characterFirstChernClassHom P) (Additive.ofMul χ) (Additive.ofMul ψ)

section Circle

variable (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]

/-- *The identity character of a principal $`U(1)`-bundle gives back its line*: the line of the
identity character of $`U(1)` has the first Chern class of $`Q \times_{U(1)} \mathbb{C}`. -/
@[simp]
theorem characterFirstChernClass_id :
    characterFirstChernClass Q (ContinuousMonoidHom.id Circle) =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_eq_extend]
  exact (Extend.principalEquivOfEquivariant (P := Q)
    ((ContinuousMonoidHom.id Circle : Circle →ₜ* Circle) : Circle →* Circle)
    (map_continuous (ContinuousMonoidHom.id Circle)) (fun _ q ↦ q)
    (fun _ _ _ ↦ by rw [MonoidHom.coe_ofClass, ContinuousMonoidHom.coe_id, id_eq])
    (continuous_id.congr fun _ ↦ rfl)).lineFirstChernClass_eq

/-- *The line of weight {lean}`k` of a principal $`U(1)`-bundle*, associated by the character
$`z \mapsto z^k`, has {lean}`k` times the first Chern class of the line
$`Q \times_{U(1)} \mathbb{C}`. -/
theorem characterFirstChernClass_id_zpow (k : ℤ) :
    characterFirstChernClass Q (ContinuousMonoidHom.id Circle ^ k) =
      k • lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_zpow, characterFirstChernClass_id]

end Circle

section Naturality

/-- *Lines of characters along an equivariant map.* Let $`\rho : G \to H` be a continuous
homomorphism of topological groups, let {lean}`Q` be a principal {lean}`H`-bundle over the same base
as {lean}`P`, and let $`\varphi : P \to Q` be a continuous fibrewise map with
$`\varphi (p \cdot g) = \varphi p \cdot \rho g`. Then for every character {lean}`ψ` of {lean}`H`,
the line of $`\psi \circ \rho` on {lean}`P` and the line of {lean}`ψ` on {lean}`Q` have the same
first Chern class, $`c_1(P \times_{\psi \circ \rho} \mathbb{C}) = c_1(Q \times_\psi \mathbb{C})`:
the map {lean}`φ` identifies $`P \times_\rho H` with {lean}`Q`. -/
theorem characterFirstChernClass_comp_of_equivariant {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (Q : B → Type) [TopologicalSpace (TotalSpace H Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
    [PrincipalBundle H Q] (ρ : G →ₜ* H) (ψ : H →ₜ* Circle) (φ : ∀ b, P b → Q b)
    (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' H x.proj (φ x.proj x.snd)) :
    characterFirstChernClass P (ψ.comp ρ) = characterFirstChernClass Q ψ := by
  rw [characterFirstChernClass_eq_extend, characterFirstChernClass_eq_extend]
  exact ((Extend.compPrincipalEquiv (P := P) (ρ : G →* H) (map_continuous ρ) (ψ : H →* Circle)
    (map_continuous ψ)).symm.trans ((Extend.principalEquivOfEquivariant (ρ : G →* H)
      (map_continuous ρ) φ hφ hφc).extend (ψ : H →* Circle)
        (map_continuous ψ))).lineFirstChernClass_eq

/-- *The line of a character along an equivariant map to a circle bundle.* If $`\varphi : P \to Q`
is a continuous fibrewise map to a principal $`U(1)`-bundle {lean}`Q` with
$`\varphi (p \cdot g) = \varphi p \cdot \rho g` for a continuous character {lean}`ρ` of {lean}`G`,
then the line of {lean}`ρ` on {lean}`P` has the first Chern class of the line
$`Q \times_{U(1)} \mathbb{C}`. -/
theorem characterFirstChernClass_eq_of_equivariant (Q : B → Type)
    [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q]
    [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q] (ρ : G →ₜ* Circle)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' Circle x.proj (φ x.proj x.snd)) :
    characterFirstChernClass P ρ =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [characterFirstChernClass_eq_extend]
  exact (Extend.principalEquivOfEquivariant (ρ : G →* Circle) (map_continuous ρ) φ hφ
    hφc).lineFirstChernClass_eq

/-- *Naturality of the line of a character*: for a continuous map $`f : B' \to B`, the line of
{lean}`χ` on the pullback $`f^* P` has first Chern class $`f^* c_1(P \times_\chi \mathbb{C})`. -/
theorem characterFirstChernClass_pullback [∀ b, Nonempty (P b)] {B' : Type} [TopologicalSpace B']
    (f : C(B', B)) (χ : G →ₜ* Circle) :
    characterFirstChernClass ((f : B' → B) *ᵖ P) χ =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (characterFirstChernClass P χ) := by
  rw [characterFirstChernClass_def, characterFirstChernClass_def, lineFirstChernClass_def,
    lineFirstChernClass_def]
  refine complexEulerClass_eq_singularCohomologyMap_of_fiberwise (F := CharacterLine χ)
    (E := AssociatedBundle G P (CharacterLine χ)) (F' := CharacterLine χ)
    (E' := AssociatedBundle G ((f : B' → B) *ᵖ P) (CharacterLine χ)) (g := f)
    (CharacterLine.finrank_eq_one χ) (CharacterLine.finrank_eq_one χ)
    (φ := fun y ↦ AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y) ?_
  have h := (Pullback.continuous_lift (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ))
    f).comp
      (AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := CharacterLine χ) f).continuous
  refine h.congr fun v ↦ ?_
  rw [Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
  exact (Pullback.lift_mk (F := CharacterLine χ) _ _ _).trans (congrArg (TotalSpace.mk _)
    (AssociatedBundle.pullbackContinuousLinearEquiv_apply f v.proj v.snd).symm)

end Naturality

end PrincipalBundle

end TauCeti
