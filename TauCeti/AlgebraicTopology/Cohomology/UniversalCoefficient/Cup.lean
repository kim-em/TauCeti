/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Divisible
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of coefficients and the cup product

Let $`k` be a commutative ring and $`A` a $`k`-algebra, for instance $`\mathbb{R}` over
$`k = \mathbb{Z}`. Write $`H^n(X; R, M)` for the singular cohomology of a space $`X` with chains
over $`R` and values in $`M`. Extension of coefficients
$`H^n(X; R, k) \otimes_{k} A \to H^n(X; R, A)`, $`c \otimes a \mapsto c \cdot a`
({name}`TopCat.singularCohomologyTensorMap`), is a bijection for $`A = \mathbb{R}` and
$`k = \mathbb{Z}` when the integral homology is finitely generated
({name}`TopCat.singularCohomologyTensorMap_bijective`). This file shows that it is compatible with
cup products and with evaluation on homology classes, so that the $`A`-valued cup pairing of
extended classes is the scalar extension of the cup pairing with values in $`k`. The cup product
with values in $`A` is taken along the multiplication $`A \otimes_{k} A \to A`.

* *Cup products.* $`(c \cdot a) \smile (d \cdot b) = (c \smile d) \cdot (a b)`
  ({forward}`TopCat.singularCup_singularCohomologyTensorMap_tmul`), for any diagonal
  $`u : T \longrightarrow R \otimes S` of the chain coefficients.
* *Evaluation.* $`\langle c \cdot v, x\rangle = \langle c, x\rangle v` for $`v` in any $`k`-module
  ({forward}`TopCat.singularKronecker_singularCohomologyTensorMap_tmul`).
* *The cup pairing.* On a homology class $`x`,
  $`\langle (c \cdot a) \smile (d \cdot b), x\rangle = \langle c \smile d, x\rangle a b`
  ({forward}`TopCat.singularKronecker_singularCup_singularCohomologyTensorMap_tmul`). In degrees
  $`p + p = n` this says that the $`A`-valued cup pairing of the classes extended from
  $`A \otimes_{k} H^p(X; k)` is the base change {name}`LinearMap.BilinForm.baseChange` to $`A` of
  the cup pairing {name}`TopCat.singularCupPairing` with values in $`k`
  ({forward}`TopCat.singularKronecker_singularCup_singularCohomologyTensorMap_comm_eq_baseChange`).

For $`k = \mathbb{Z}`, $`A = \mathbb{R}` and $`x` a fundamental class of a closed oriented
four-manifold, the last statement says that the real cup pairing on the classes extended from
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z})` is the real extension of the integral
intersection form. When the integral homology of $`X` is finitely generated these extended classes
are all of $`H^2(X; \mathbb{R})`, computed from integral chains
({name}`TopCat.singularCohomologyTensorEquiv`), so the real cup pairing read through that
equivalence is the real extension of the integral form and has its indices of inertia.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (Theorem 3.2 and Corollary 3.3) and Section 3.2 (the cup product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- *Evaluation of an extended class*: on a homology class {lean}`x`, the class $`c \cdot v`
extended from $`c \in H^n(X; R, k)` and $`v \in V` evaluates to $`\langle c, x\rangle v`. -/
theorem singularKronecker_singularCohomologyTensorMap_tmul {R V : ModuleCat.{w} k} {n : ℕ}
    (c : X.singularCohomology R k (ModuleCat.of k k) n) (v : V)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) :
    (X.singularKronecker k n (X.singularCohomologyTensorMap R V n (c ⊗ₜ v))).hom x =
      (X.singularKronecker k n c).hom x • v := by
  rw [singularCohomologyTensorMap_tmul, singularKronecker_coefficient_naturality,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply]

section Ring

variable {A : Type w} [Ring A] [Algebra k A]

/-- *Extension of coefficients is multiplicative*: for classes $`c \in H^p(X; R, k)`,
$`d \in H^q(X; S, k)` and $`a, b \in A`, the cup product of $`c \cdot a` and $`d \cdot b`, with
values multiplied in {lean}`A`, is $`(c \smile d) \cdot (a b)`. Both cup products are taken along
the same diagonal $`u : T \longrightarrow R \otimes S` of the chain coefficients. -/
theorem singularCup_singularCohomologyTensorMap_tmul {R S T : ModuleCat.{w} k}
    (u : T ⟶ R ⊗ S) {p q n : ℕ} (h : p + q = n)
    (c : X.singularCohomology R k (ModuleCat.of k k) p)
    (d : X.singularCohomology S k (ModuleCat.of k k) q) (a b : A) :
    X.singularCup k u (ModuleCat.ofHom (LinearMap.mul' k A)) p q n h
        (X.singularCohomologyTensorMap R (ModuleCat.of k A) p (c ⊗ₜ a))
        (X.singularCohomologyTensorMap S (ModuleCat.of k A) q (d ⊗ₜ b)) =
      X.singularCohomologyTensorMap T (ModuleCat.of k A) n
        (X.singularCup k u (λ_ (𝟙_ (ModuleCat.{w} k))).hom p q n h c d ⊗ₜ (a * b)) := by
  rw [singularCohomologyTensorMap_tmul, singularCohomologyTensorMap_tmul,
    singularCohomologyTensorMap_tmul, singularCup_homologyMap_linearYonedaObjMap_left,
    singularCup_homologyMap_linearYonedaObjMap_right, homologyMap_linearYonedaObjMap_singularCup]
  -- The two changes of values followed by the multiplication of `A` are the pairing `k ⊗ k → k`
  -- followed by the change of values along `1 ↦ a b`.
  have hμ : ModuleCat.of k k ◁ ModuleCat.ofHom (LinearMap.toSpanSingleton k A b) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k A a) ▷ ModuleCat.of k A ≫
          ModuleCat.ofHom (LinearMap.mul' k A) =
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k A (a * b)) := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft,
      ModuleCat.hom_whiskerRight, ModuleCat.hom_hom_leftUnitor, ModuleCat.hom_ofHom]
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, LinearMap.toSpanSingleton_apply,
      LinearMap.toSpanSingleton_apply]
    -- The right side is `toSpanSingleton k A (a * b)` at `x • y` in the module `ModuleCat.of k k`,
    -- whose scalar action is the multiplication of `k`; it unfolds to `(x * y) • (a * b)`, but
    -- `LinearMap.toSpanSingleton_apply` does not match it syntactically through that instance.
    exact smul_mul_smul_comm x a y b
  rw [hμ]

/-- *The cup pairing of extended classes*: on a homology class $`x \in H_n(X; k)`, the
{lean}`A`-valued cup pairing of $`c \cdot a` and $`d \cdot b` is
$`\langle c \smile d, x\rangle a b`, where $`\langle c \smile d, x\rangle` is the cup pairing
{name}`TopCat.singularCupPairing` with values in {lean}`k`. -/
theorem singularKronecker_singularCup_singularCohomologyTensorMap_tmul {p q n : ℕ}
    (h : p + q = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (d : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) (a b : A) :
    (X.singularKronecker k n (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
        (ModuleCat.ofHom (LinearMap.mul' k A)) p q n h
        (X.singularCohomologyTensorMap _ (ModuleCat.of k A) p (c ⊗ₜ a))
        (X.singularCohomologyTensorMap _ (ModuleCat.of k A) q (d ⊗ₜ b)))).hom x =
      X.singularCupPairing k h x c d • (a * b) := by
  rw [singularCup_singularCohomologyTensorMap_tmul,
    singularKronecker_singularCohomologyTensorMap_tmul, singularCupPairing_apply]

end Ring

variable {A : Type w} [CommRing A] [Algebra k A]

/-- *The cup pairing with values in {lean}`A` is the base change of the cup pairing with values in
{lean}`k`*: for $`p + p = n` and a homology class $`x \in H_n(X; k)`, evaluating on {lean}`x` the
{lean}`A`-valued cup product of the classes extended from $`y, z \in A \otimes_{k} H^p(X; k)` gives
the base change to {lean}`A` of the cup pairing $`(c, d) \mapsto \langle c \smile d, x\rangle` on
$`H^p(X; k)`. For $`k = \mathbb{Z}` and $`A = \mathbb{R}` this carries the real extension of an
integral intersection form to the real cup pairing. -/
theorem singularKronecker_singularCup_singularCohomologyTensorMap_comm_eq_baseChange {p n : ℕ}
    (h : p + p = n)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (y z : A ⊗[k] X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    (X.singularKronecker k n (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
        (ModuleCat.ofHom (LinearMap.mul' k A)) p p n h
        (X.singularCohomologyTensorMap _ (ModuleCat.of k A) p (TensorProduct.comm k _ _ y))
        (X.singularCohomologyTensorMap _ (ModuleCat.of k A) p
          (TensorProduct.comm k _ _ z)))).hom x =
      LinearMap.BilinForm.baseChange A (X.singularCupPairing k h x) y z := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, ModuleCat.hom_add, hy, hy']
  | tmul a c =>
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply, hz, hz']
    | tmul b d =>
      rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        singularKronecker_singularCup_singularCohomologyTensorMap_tmul,
        LinearMap.BilinForm.baseChange_tmul]

end TopCat
