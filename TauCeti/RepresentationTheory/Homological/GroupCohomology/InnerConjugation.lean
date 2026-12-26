/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Conjugation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import TauCeti.RepresentationTheory.Induction.DimensionShift
import TauCeti.RepresentationTheory.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner automorphisms act trivially on group cohomology

Let $`A` be a representation of a group $`G` and $`g : G`. The inner automorphism
$`x \mapsto g^{-1} \cdot x \cdot g` of $`G` and the action {name}`Rep.ρ` of $`A` at $`g` on the
coefficients form a compatible pair, and so induce an endomorphism of $`H^n(G, A)`. This file proves
that it is the identity in every degree ({forward}`TauCeti.groupCohomology.map_eq_id_of_inner`).

In degree zero the endomorphism is {name}`Rep.ρ` of $`A` at $`g` on the invariants, which is the
identity there. The higher degrees follow by dimension shifting along
$`0 \longrightarrow A \longrightarrow \operatorname{Coind}_{\bot}^{G}(A) \longrightarrow \operatorname{dimensionShiftUp}(A) \longrightarrow 0`:
the inner pair acts on all three terms compatibly, the connecting map
$`H^n(G, \operatorname{dimensionShiftUp}(A)) \longrightarrow H^{n+1}(G, A)` is surjective since the
middle term is acyclic, and it commutes with the endomorphisms
({name}`TauCeti.groupCohomology.δ_naturality`).

For a normal subgroup $`N`, the conjugation action of $`G` on $`H^n(N, A)`
({name}`TauCeti.groupCohomology.conjNormalMap`) therefore has two basic properties. Elements of $`N`
act trivially ({forward}`TauCeti.groupCohomology.conjNormalMap_eq_id_of_mem`), so
{name (full := TauCeti.groupCohomology.conjNormalMap)}`conjNormalMap` depends only on the coset of
its argument ({forward}`TauCeti.groupCohomology.conjNormalMap_mul_of_mem`) and the representation
{name}`TauCeti.groupCohomology.conjNormalRepresentation` of $`N`, $`A` and $`n` factors through a
representation
{forward}`TauCeti.groupCohomology.quotientConjNormalRepresentation` of $`N`, $`A` and $`n`
on $`G / N`, with the same invariants. And the restriction of a class of $`H^n(G, A)` to $`N` is
fixed by every $`g : G` ({forward}`TauCeti.groupCohomology.map_subtype_comp_conjNormalMap`), so
restriction lands in the $`G`-invariants, equivalently the $`G / N`-invariants, of $`H^n(N, A)`.

For a subgroup $`H` and $`g \in H`, the conjugation map $`c_g : H^n(H, A) \to H^n(gHg^{-1}, A)` is
therefore the identity once $`gHg^{-1}` is identified with $`H`
({forward}`Subgroup.groupCohomologyConj_of_mem`).

## Main definitions

* {forward}`TauCeti.groupCohomology.innerConjCoeff`: the coefficient morphism $`\rho(g)` of the
  inner pair, from the pullback of $`A` along $`x \mapsto g^{-1} \cdot x \cdot g` to $`A`.
* {forward}`TauCeti.groupCohomology.quotientConjNormalRepresentation`: the representation of
  $`G / N` on $`H^n(N, A)` by conjugation.

## Main results

* {forward}`TauCeti.groupCohomology.map_eq_id_of_inner`: inner automorphisms act trivially on
  $`H^n(G, A)`.
* {forward}`TauCeti.groupCohomology.conjNormalMap_eq_id_of_mem`: elements of a normal subgroup $`N`
  act trivially on $`H^n(N, A)`.
* {forward}`TauCeti.groupCohomology.conjNormalMap_mul_of_mem`: the action of $`g \cdot n` on
  $`H^n(N, A)` is that of $`g` when $`n \in N`.
* {forward}`TauCeti.groupCohomology.invariants_quotientConjNormalRepresentation`: the
  $`G / N`-invariants of $`H^n(N, A)` are its $`G`-invariants.
* {forward}`TauCeti.groupCohomology.map_subtype_comp_conjNormalMap`: restriction to $`N` followed by
  the action of any $`g : G` is restriction.
* {forward}`Subgroup.groupCohomologyConj_of_mem`: conjugation by an element of $`H` is the identity
  of $`H^n(H, A)`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §8, Proposition 8.3.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), Chapter I, §5, for the conjugation
  maps $`g_*`.
-/

public section

open CategoryTheory Limits Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

section Inner

variable (g : G) (φ : G →* G) (hφ : ∀ x, φ x = g⁻¹ * x * g)

include hφ in
/-- The coefficient morphism of the inner pair: the action of {lean}`g`, from the pullback of
{lean}`A` along an endomorphism {lean}`φ` of {lean}`G` with $`\varphi(x) = g^{-1} \cdot x \cdot g`
to {lean}`A`. -/
def innerConjCoeff (A : Rep k G) : res φ A ⟶ A :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    simp only [MonoidHom.comp_apply, hφ, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the inner coefficient morphism is {lean}`A.ρ g`. -/
@[simp]
theorem innerConjCoeff_hom_toLinearMap (A : Rep k G) :
    (innerConjCoeff g φ hφ A).hom.toLinearMap = A.ρ g :=
  (rfl)

/-- The inner coefficient morphism acts by {lean}`A.ρ g`. -/
@[simp]
theorem innerConjCoeff_hom_apply (A : Rep k G) (a : A) :
    (innerConjCoeff g φ hφ A).hom a = A.ρ g a :=
  (rfl)

/-- The inner coefficient morphisms are natural: they assemble into a morphism from the pullback
along {lean}`φ` of a short complex to itself. -/
private def innerConjCoeffShortComplex (X : ShortComplex (Rep k G)) :
    X.map (resFunctor φ) ⟶ X where
  τ₁ := innerConjCoeff g φ hφ X.X₁
  τ₂ := innerConjCoeff g φ hφ X.X₂
  τ₃ := innerConjCoeff g φ hφ X.X₃
  comm₁₂ := by
    ext a
    simp only [ShortComplex.map_X₁, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply,
      ShortComplex.map_X₂, ShortComplex.map_f, resMap_hom_toLinearMap]
    rw [innerConjCoeff_hom_apply, innerConjCoeff_hom_apply]
    exact hom_comm_apply X.f g a
  comm₂₃ := by
    ext a
    simp only [ShortComplex.map_X₂, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply,
      ShortComplex.map_X₃, ShortComplex.map_g, resMap_hom_toLinearMap]
    rw [innerConjCoeff_hom_apply, innerConjCoeff_hom_apply]
    exact hom_comm_apply X.g g a

/-- The inner pair acts as the identity on $`H^0(G, A)`: it is {lean}`A.ρ g` on the invariants. -/
private theorem map_innerConjCoeff_zero (A : Rep k G) :
    map φ (innerConjCoeff g φ hφ A) 0 = 𝟙 _ := by
  rw [← cancel_mono ((H0Iso A).hom ≫ (shortComplexH0 A).f), map_H0Iso_hom_f, Category.id_comp]
  ext x
  exact ((H0Iso A).hom x).property g

/-- The inner pair acts as the identity on $`H^n(G, A)`, by dimension shifting from degree zero. -/
private theorem map_innerConjCoeff (n : ℕ) :
    ∀ A : Rep k G, map φ (innerConjCoeff g φ hφ A) n = 𝟙 _ := by
  induction n with
  | zero => exact map_innerConjCoeff_zero g φ hφ
  | succ n ih =>
    intro A
    let X := dimensionShiftUpSES A
    have hX : X.ShortExact := dimensionShiftUpSES_shortExact A
    -- The connecting map into `Hⁿ⁺¹(G, A)` is surjective because `Coind_⊥^G A` is acyclic.
    have : Epi (δ hX n (n + 1) rfl) := epi_δ_of_isZero hX n (isZero_coindBot_succ A.V n)
    rw [← cancel_epi (δ hX n (n + 1) rfl)]
    calc δ hX n (n + 1) rfl ≫ map φ (innerConjCoeff g φ hφ A) (n + 1)
        = map φ (innerConjCoeff g φ hφ X.X₃) n ≫ δ hX n (n + 1) rfl :=
          δ_naturality φ hX hX (innerConjCoeffShortComplex g φ hφ X) n (n + 1) rfl
      _ = δ hX n (n + 1) rfl ≫ 𝟙 _ := by rw [ih, Category.id_comp, Category.comp_id]

include hφ in
/-- *Inner automorphisms act trivially on group cohomology.* For $`g : G`, the compatible pair
consisting of the inner automorphism $`x \mapsto g^{-1} \cdot x \cdot g` of {lean}`G` and the action
of {lean}`g` on the coefficients induces the identity of $`H^n(G, A)` in every degree. The
homomorphism and the coefficient map are taken as hypotheses on their values, so that the statement
applies to any presentation of the pair. -/
theorem map_eq_id_of_inner (A : Rep k G) (f : res φ A ⟶ A) (hf : ∀ a, f.hom a = A.ρ g a)
    (n : ℕ) : map φ f n = 𝟙 _ := by
  have : f = innerConjCoeff g φ hφ A := by
    ext a
    exact hf a
  rw [this]
  exact map_innerConjCoeff g φ hφ n A

end Inner

section Normal

variable (N : Subgroup G) [N.Normal] (A : Rep k G)

/-- *Elements of a normal subgroup act trivially on its cohomology*: for $`x \in N`, the conjugation
action of {lean}`x` on $`H^n(N, A)` is the identity, being induced by an inner automorphism of
{lean}`N`. -/
theorem conjNormalMap_eq_id_of_mem {x : G} (hx : x ∈ N) (n : ℕ) :
    conjNormalMap N A x n = 𝟙 _ := by
  rw [conjNormalMap_def]
  exact map_eq_id_of_inner ⟨x, hx⟩ _ (fun m ↦ Subtype.ext (by simp [mul_assoc])) _ _
    (fun a ↦ conjNormalCoeff_hom_apply N A x a) n

/-- The conjugation action of $`g \cdot x` on $`H^n(N, A)` is that of {lean}`g` when $`x \in N`: the
action factors through $`G / N`. -/
theorem conjNormalMap_mul_of_mem (g : G) {x : G} (hx : x ∈ N) (n : ℕ) :
    conjNormalMap N A (g * x) n = conjNormalMap N A g n := by
  apply ModuleCat.hom_ext
  rw [← conjNormalRepresentation_apply, map_mul, Module.End.mul_eq_comp,
    conjNormalRepresentation_apply, conjNormalRepresentation_apply,
    conjNormalMap_eq_id_of_mem N A hx, ModuleCat.hom_id, LinearMap.comp_id]

/-- Elements of {lean}`N` act trivially on $`H^n(N, A)`, so the conjugation representation of
{lean}`G` is trivial on {lean}`N`. -/
instance isTrivial_conjNormalRepresentation_comp_subtype (n : ℕ) :
    Representation.IsTrivial ((conjNormalRepresentation N A n).comp N.subtype) where
  out x := by
    rw [MonoidHom.comp_apply, conjNormalRepresentation_apply, Subgroup.coe_subtype,
      conjNormalMap_eq_id_of_mem N A x.property, ModuleCat.hom_id]

/-- The representation of $`G / N` on $`H^n(N, A)` by conjugation: the conjugation representation
of {lean}`G` factored through $`G / N` ({name}`Representation.ofQuotient`). -/
noncomputable def quotientConjNormalRepresentation (n : ℕ) :
    Representation k (G ⧸ N) (groupCohomology (res N.subtype A) n) :=
  (conjNormalRepresentation N A n).ofQuotient N

/-- The coset of {lean}`g` acts on $`H^n(N, A)` as {lean}`g`. -/
@[simp]
theorem quotientConjNormalRepresentation_mk (n : ℕ) (g : G) :
    quotientConjNormalRepresentation N A n (g : G ⧸ N) = conjNormalRepresentation N A n g :=
  (rfl)

/-- The $`G / N`-invariants of $`H^n(N, A)` are its {lean}`G`-invariants. -/
@[simp]
theorem invariants_quotientConjNormalRepresentation (n : ℕ) :
    (quotientConjNormalRepresentation N A n).invariants =
      (conjNormalRepresentation N A n).invariants :=
  Representation.invariants_ofQuotient _ N

/-- *Restricted classes are invariant under conjugation*: restriction
$`H^n(G, A) \longrightarrow H^n(N, A)` followed by the conjugation action of any $`g : G` on
$`H^n(N, A)` is restriction. -/
@[reassoc (attr := simp)]
theorem map_subtype_comp_conjNormalMap (g : G) (n : ℕ) :
    map N.subtype (𝟙 (res N.subtype A)) n ≫ conjNormalMap N A g n =
      map N.subtype (𝟙 (res N.subtype A)) n := by
  have hinner : map (MulAut.conj g⁻¹).toMonoidHom (innerConjCoeff g (MulAut.conj g⁻¹).toMonoidHom
      (fun x ↦ by simp) A) n = 𝟙 _ := map_innerConjCoeff g _ _ n A
  rw [conjNormalMap_def, ← map_comp]
  conv_rhs => rw [← Category.id_comp (map N.subtype _ n), ← hinner, ← map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext m
    simp
  · ext a
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp,
      Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply, resMap_hom_toLinearMap,
      Category.comp_id]
    rw [conjNormalCoeff_hom_apply, innerConjCoeff_hom_apply]
    exact congrArg (A.ρ g) (Rep.id_apply (A := res N.subtype A) a)

end Normal

section ConjugationRestriction

variable {B : Type u} [Group B] (M : Rep k G) (A : Subgroup G)
  (β : B →* G) (g : G) (h : ∀ b, g⁻¹ * β b * g ∈ A)

/-- Multiplying the conjugating element on the right by an element of {lean}`A` does not change
conjugation and restriction: the additional inner conjugation acts trivially on $`H^n(A, M)`.
This holds for arbitrary coefficient representations and for homomorphisms with a kernel. -/
public theorem conjRes_mul_of_mem (a : A) (n : ℕ) :
    conjRes M A β (g * a)
        (fun b ↦ by
          simpa [mul_assoc] using A.mul_mem (A.mul_mem (A.inv_mem a.property) (h b)) a.property) n =
      conjRes M A β g h n := by
  let α := (MulAut.conj a⁻¹).toMonoidHom
  have hα : ∀ x : A, α x = a⁻¹ * x * a := by intro x; simp [α]
  let ι := innerConjCoeff a α hα (res A.subtype M)
  have hi : map α ι n = 𝟙 _ :=
    map_eq_id_of_inner a α hα (res A.subtype M) ι (fun _ ↦ rfl) n
  calc
    _ = map α ι n ≫ conjRes M A β g h n := by
      rw [conjRes_def, conjRes_def, ← map_comp]
      refine map_congr (MonoidHom.ext fun b ↦ Subtype.ext (by simp [α, mul_assoc]))
        ?_ n
      ext x
      simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        conjResCoeff_hom_toLinearMap, LinearMap.comp_apply]
      dsimp only [ι]
      rw [Representation.IntertwiningMap.toLinearMap_apply, innerConjCoeff_hom_apply]
      simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      rfl
    _ = _ := by rw [hi, Category.id_comp]

end ConjugationRestriction

end TauCeti.groupCohomology

namespace Subgroup

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) (A : Rep k G)

/-- *Inner conjugation is trivial on group cohomology.* For $`g \in H`, conjugation by {lean}`g` is
the identity of $`H^n(H, A)` after identifying $`gHg^{-1}` with {lean}`H`. -/
@[reassoc]
theorem groupCohomologyConj_of_mem {g : G} (hg : g ∈ H) (n : ℕ) :
    groupCohomologyConj H A g n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupCohomology (res U.subtype A) n)
        (conj_smul_eq_self_of_mem hg)) = 𝟙 _ := by
  let a : H := ⟨g, hg⟩
  let φ := (MulAut.conj a⁻¹).toMonoidHom
  have hφ : ∀ x, φ x = a⁻¹ * x * a := fun x ↦ by simp [φ]
  rw [groupCohomologyConj_eq_map, TauCeti.groupCohomology.map_comp_eqToHom_subgroup
    (conj_smul_eq_self_of_mem hg) (g := φ)
    (ψ := TauCeti.groupCohomology.innerConjCoeff a φ hφ (res H.subtype A))
    (fun s t hst ↦ Subtype.ext (by simp [φ, a, equivSMul_conj_symm_apply_coe, hst]))
    (by rw [groupCohomologyConjCoeff_hom_toLinearMap]; simp [a]) n]
  exact TauCeti.groupCohomology.map_eq_id_of_inner a φ hφ _ _
    (TauCeti.groupCohomology.innerConjCoeff_hom_apply a φ hφ (res H.subtype A)) n

end Subgroup
