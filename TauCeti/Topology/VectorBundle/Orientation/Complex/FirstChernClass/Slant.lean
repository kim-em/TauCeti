/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import scripts.DocRoles

set_option doc.verso true

/-!
# Slant products of first Chern classes on a product

Let $`D` be a complex vector bundle over a product $`X \times Y`. The slant products of its first
Chern class $`c_1(D) \in H^2(X \times Y; \mathbb{Z})` by the homology classes of $`X` are the
classes $`c_1(D) / x \in H^q(Y; \mathbb{Z})`, $`x \in H_p(X)`, $`p + q = 2`: the slant by the class
$`[x_0]` of a point has degree two, the slant by a loop degree one. For a universal line bundle over
$`X` times a parameter space, such as a moduli space of solutions of an equation on $`X`, these are
the point and loop classes of the parameter space.

This file computes these slant products.

* *A line twisted by a pulled-back line.* If $`D \cong g^* E \otimes U` for lines $`E` over $`X`,
  $`U` over $`B` and a continuous map $`g : B \to X`, then $`c_1(D) = g^* c_1(E) + c_1(U)`
  ({name}`TauCeti.firstChernClass_eq_singularCohomologyMap_add`). On $`B = X \times Y` with $`g` the
  first projection, the class $`\operatorname{pr}_1^* c_1(E)` contributes nothing to the slant
  products of degree $`q \ne 0`, so $`c_1(D) / x = c_1(U) / x` for every class $`x` of degree $`0`
  or $`1`
  ({forward}`TauCeti.singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct`).
  Twisting a universal line by a fixed line $`E` over $`X` changes neither its point class nor its
  loop classes, with no factor of two or division by a multiplicity; by contrast
  $`c_1(U \otimes U) = 2 c_1(U)` doubles them.
* *Points.* The slant product of $`c_1(D)` by the class of a point $`x_0` of $`X` is the first Chern
  class of the restriction of $`D` to the slice $`\{x_0\} \times Y`, the pullback of $`D` along
  $`y \mapsto (x_0, y)` ({forward}`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`).
* *Naturality.* For continuous maps $`f : X' \to X` and $`g : Y' \to Y`,
  $`c_1((f \times g)^* D) / x = g^* (c_1(D) / f_* x)`
  ({forward}`TauCeti.singularSlant_firstChernClass_pullback_prodMap`): the slant products of a
  family pulled back along a change of parameter space are pulled back.

Slant products are stated over an arbitrary commutative ring and so, for $`\mathbb{Z}`, are taken
with the $`\mathbb{Z}`-linear structure {name}`ModuleCat.instLinear` of a category of modules, while
first Chern classes carry the structure
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`Linear.preadditiveIntLinear` of a
preadditive category. The first Chern classes are carried to the former by
{name}`CategoryTheory.eqToHom` along the uniqueness of the $`\mathbb{Z}`-linear structure
({name}`CategoryTheory.Linear.subsingletonInt`), which commutes with the maps induced by continuous
maps ({name}`TopCat.singularCohomologyMap_comp_eqToHom`).

## Main results

* {forward}`TauCeti.singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct`:
  $`c_1(D) / x = c_1(U) / x` for $`D \cong \operatorname{pr}_1^* E \otimes U` and $`x` of degree
  $`0` or $`1`.
* {forward}`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`: $`c_1(D) / [x_0]` is
  the first Chern class of the restriction of $`D` to $`\{x_0\} \times Y`.
* {forward}`TauCeti.singularSlant_firstChernClass_pullback_prodMap`: naturality in both factors.

## References

* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6 (the slant product).
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology
open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {R S : ModuleCat.{0} ℤ}

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category, which first
Chern classes carry. -/
attribute [local instance 1100] ModuleCat.instLinear

section Twist

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E]
  [VectorBundle ℂ F₁ E]
  {U : X × Y → Type} [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
  [∀ p, TopologicalSpace (U p)] [TopologicalSpace (TotalSpace F₂ U)] [FiberBundle F₂ U]
  [VectorBundle ℂ F₂ U]
  [∀ p, TopologicalSpace ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
  [∀ p, IsModuleTopology ℂ ((⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p)]
  {φ : ∀ p, D p ≃L[ℂ] (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p}

/-- *Twisting by a line pulled back from the first factor does not change the slant products of
degree zero and one.* For complex line bundles {lean}`E` over {lean}`X` and {lean}`U` over
$`X \times Y`, and a fibrewise complex-linear isomorphism
$`\varphi(p) : D(p) \cong E(p_1) \otimes U(p)`, continuous on total spaces, the slant products of
$`c_1(D)` and $`c_1(U)` by every homology class $`x \in H_p(X; R)` with $`p + q = 2` and $`q \ne 0`
agree: $`c_1(D) / x = c_1(U) / x`. For the class of a point ($`p = 0`) these are classes of degree
two on {lean}`Y`, for a loop ($`p = 1`) classes of degree one. -/
theorem singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1)
    (hφ : Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ F₂)
      (E := fun p ↦ (⇑(ContinuousMap.fst : C(X × Y, X)) *ᵖ E) p ⊗[ℂ] U p) v.proj
      (φ v.proj v.snd))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2) (hq : q ≠ 0)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h x
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2
        h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F₂ U)) := by
  -- Split `c₁(D) = pr₁^* c₁(E) + c₁(U)` under the change of `ℤ`-linear structure. The sum lives
  -- on `TopCat.of (X × Y)` and the `eqToHom` on `TopCat.of X ⊗ TopCat.of Y`, so `rw [map_add]`
  -- does not see it.
  rw [firstChernClass_eq_singularCohomologyMap_add hF₁ hF₂ hφ]
  refine (congrArg _ (map_add _ _ _)).trans ?_
  rw [map_add, add_eq_right]
  -- The class pulled back from `X` has no slant products in positive codegree. Here
  -- `CartesianMonoidalCategory.fst` is `TopCat.ofHom ContinuousMap.fst`.
  exact (congrArg _ (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _
    Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _)
    (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)) 2 _)).trans
    (TopCat.singularSlant_singularCohomologyMap_fst_eq_zero (hq := hq) ..)

end Twist

/-- *The slant product of $`c_1(D)` by a point is the first Chern class of the slice.* For a complex
vector bundle {lean}`D` over $`X \times Y` and the class $`[x_0] \in H_0(X; R)` of a point
{lean}`x₀` with coefficient {lean}`r`, along a coefficient map {lean}`u` with
$`u (r \otimes s) = s`, the slant product $`c_1(D) / [x_0]` is the first Chern class of the
restriction of {lean}`D` to the slice $`\{x_0\} \times Y`, its pullback along $`y \mapsto (x_0, y)`.
-/
theorem singularSlant_singularHomology₀Section_firstChernClass
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (x₀ : X) (r : R)
    (hu : ∀ s, u (r ⊗ₜ s) = s) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u 0 2 2
        (zero_add 2) (singularHomology₀Section R x₀ r)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
        (firstChernClass F (⇑((ContinuousMap.const Y x₀).prodMk (ContinuousMap.id Y)) *ᵖ D)) := by
  rw [TopCat.singularSlant_singularHomology₀Section (hu := hu), firstChernClass_pullback]
  -- The slice inclusion `y ↦ (x₀, y)` is `CartesianMonoidalCategory.lift` of the constant map
  -- and the identity.
  exact (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _ Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _)
    (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const (TopCat.of Y) x₀))
      (𝟙 (TopCat.of Y))) 2 (firstChernClass F D)).symm

/-- *Naturality of the slant products of $`c_1`.* For a complex vector bundle {lean}`D` over
$`X \times Y`, continuous maps $`f : X' \to X` and $`g : Y' \to Y`, and $`x \in H_p(X'; R)`,
$`c_1((f \times g)^* D) / x = g^* (c_1(D) / f_* x)`. In particular the slant products of a family
pulled back along a change {lean}`g` of parameter space are the pullbacks of those of the family. -/
theorem singularSlant_firstChernClass_pullback_prodMap
    {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X', X)) (g : C(Y', Y))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X')) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X') (TopCat.of Y') u p q 2 h
        x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X' ⊗ TopCat.of Y') 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F (⇑(f.prodMap g) *ᵖ D))) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) := by
  rw [firstChernClass_pullback, ← TopCat.singularSlant_naturality]
  -- `f × g` is the tensor product `TopCat.ofHom f ⊗ₘ TopCat.ofHom g` of `TopCat`.
  exact congrArg _ (TopCat.singularCohomologyMap_comp_eqToHom_apply _ _ Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _) (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) 2
    (firstChernClass F D))

end TauCeti
