/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Cohomology.Torus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of cross products of degree-one classes and their slant coordinates

Let $`X` and $`T` be spaces, $`k` a commutative ring, and let $`\alpha_j \in H^1(X; k)` and
$`\nu_j \in H^1(T; k)` be two families of classes of degree one indexed by a finite type. Their
*cross sum* is

$`c(\alpha, \nu) = \sum_j \operatorname{pr}_1^* \alpha_j \smile \operatorname{pr}_2^* \nu_j \in H^2(X \times T; k)`

({forward}`TopCat.singularCrossSum`), the image of $`\sum_j \alpha_j \otimes \nu_j` under the cross
product. When $`\alpha` is a basis of $`H^1(X; \mathbb{Z})` and $`T` is the Picard torus
$`H^1(X; \mathbb{R}) / H^1(X; \mathbb{Z})` of $`X` with the dual coordinate classes $`\nu`, this is
the Künneth component of type $`(1, 1)` of the first Chern class of the universal flat line bundle
over $`X \times T` (the Poincaré line), which carries the loop classes of the wall-crossing formula
for Seiberg–Witten invariants. Only the class is constructed here, not a bundle, and the classes
$`\nu` are arbitrary.

Slant products with the homology of $`X` turn a class on $`X \times T` into classes on $`T`. For a
line bundle $`U` over $`X \times T` the slant $`c_1(U) / \gamma` by a loop $`\gamma \in H_1(X)` is
the loop class $`\nu(\gamma) \in H^1(T)`, and the slant by the class of a point is the point class
$`\mu \in H^2(T)`. For the cross sum these are computed by the Kronecker pairing:

* $`c(\alpha, \nu) / \gamma = \sum_j \langle\alpha_j, \gamma\rangle \nu_j` for $`\gamma \in H_1(X)`
  ({forward}`TopCat.singularSlant_singularCrossSum`): the slant coordinates of $`\gamma` in the
  classes $`\nu` are its periods $`\langle\alpha_j, \gamma\rangle`;
* the slant by a class of any other degree vanishes
  ({forward}`TopCat.singularSlant_singularCrossSum_of_ne`), in particular the slant by the class of
  a point ({forward}`TopCat.singularSlant_singularHomology₀Section_singularCrossSum`): the cross sum
  contributes no point class.

On the two-torus $`T^2 = S^1 \times S^1` with its coordinate classes
$`\nu = (\operatorname{pr}_1^* \theta, \operatorname{pr}_2^* \theta)`
({name}`TauCeti.singularCohomologyTorusFst`, {name}`TauCeti.singularCohomologyTorusSnd`), the loop
class of $`\gamma` is the class with coordinates
$`(\langle\alpha_0, \gamma\rangle, \langle\alpha_1, \gamma\rangle)`
({forward}`TopCat.singularSlant_singularCrossSum_torus`), and the cup product of two loop classes is
the determinant of the periods of the two loops,

$`\nu(\gamma_0) \smile \nu(\gamma_1) = \det (\langle\alpha_j, \gamma_i\rangle)_{ij} \cdot (\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* \theta)`

({forward}`TopCat.singularCup_singularSlant_singularCrossSum_torus`). This is the component of
degree two (the coefficient of the generator
$`\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* \theta` of $`H^2(T^2; k)`) of the
products of loop classes that enter the wall-crossing formula for Seiberg–Witten invariants with
loop insertions when $`b_1(X) = 2`, as for $`X = S^1 \times Y_{\varphi}` with
$`b_1(Y_{\varphi}) = 1` and $`\alpha = ([ds], [dt])`
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct")}`TauCeti.MappingTorus.basisAddCircleProd`).

## Main definitions

* {forward}`TopCat.singularCrossSum`: the class
  $`\sum_j \operatorname{pr}_1^* \alpha_j \smile \operatorname{pr}_2^* \nu_j \in H^2(X \times T; k)`.

## Main results

* {forward}`TopCat.singularSlant_singularCrossSum`:
  $`c(\alpha, \nu) / \gamma = \sum_j \langle\alpha_j, \gamma\rangle \nu_j`.
* {forward}`TopCat.singularSlant_singularCrossSum_of_ne`: the slant products in degrees other than
  one vanish.
* {forward}`TopCat.singularCup_singularSlant_singularCrossSum_torus`: on $`X \times T^2`, the cup
  product of the loop classes of $`\gamma_0` and $`\gamma_1` is
  $`\det (\langle\alpha_j, \gamma_i\rangle)` times the generator of $`H^2(T^2; k)`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with $`b_+ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6 (the slant product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology

universe w

namespace TopCat

variable {k : Type w} [CommRing k] {ι : Type*} [Fintype ι]

section CrossSum

variable (X T : TopCat.{w})

/-- *The cross sum* of two families $`\alpha_j \in H^1(X; k)` and $`\nu_j \in H^1(T; k)` of classes
of degree one:
$`\sum_j \operatorname{pr}_1^* \alpha_j \smile \operatorname{pr}_2^* \nu_j \in H^2(X \times T; k)`.
For a basis {lean}`α` of $`H^1(X; \mathbb{Z})` and the dual coordinate classes {lean}`ν` of the
Picard torus {lean}`T` of {lean}`X`, it is the Künneth component of type $`(1, 1)` of the first
Chern class of the universal flat line bundle (the Poincaré line) over $`X \times T`. -/
def singularCrossSum
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    (X ⊗ T).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2 :=
  ∑ j, (X ⊗ T).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
    (TopCat.singularCohomologyMap (fst X T) 1 (α j))
    (TopCat.singularCohomologyMap (snd X T) 1 (ν j))

variable {X T}

/-- The cross sum is the sum of the cup products
$`\operatorname{pr}_1^* \alpha_j \smile \operatorname{pr}_2^* \nu_j`. -/
lemma singularCrossSum_def
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    singularCrossSum X T α ν = ∑ j, (X ⊗ T).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
      (TopCat.singularCohomologyMap (fst X T) 1 (α j))
      (TopCat.singularCohomologyMap (snd X T) 1 (ν j)) :=
  (rfl)

/-- *The slant coordinates of a loop*: the slant product of the cross sum $`c(\alpha, \nu)` by a
class $`\gamma \in H_1(X; k)` is $`\sum_j \langle\alpha_j, \gamma\rangle \nu_j`. For the first Chern
class of a line bundle over $`X \times T` this slant is the loop class $`\nu(\gamma) \in H^1(T; k)`.
-/
@[simp]
theorem singularSlant_singularCrossSum
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl γ
        (singularCrossSum X T α ν) =
      ∑ j, (X.singularKronecker k 1 (α j) γ : k) • ν j := by
  simp only [singularCrossSum_def, map_sum, singularSlant_singularCup_singularCohomologyMap_fst_snd,
    singularSlant_singularCross_leftUnitor]

/-- The slant product of the cross sum $`c(\alpha, \nu) \in H^2(X \times T; k)` by a homology class
of {lean}`X` of degree other than one vanishes. -/
theorem singularSlant_singularCrossSum_of_ne
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    {p q : ℕ} (h : p + q = 2) (hp : p ≠ 1)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom p q 2 h x
        (singularCrossSum X T α ν) = 0 := by
  simp only [singularCrossSum_def, map_sum, singularSlant_singularCup_singularCohomologyMap_fst_snd,
    singularSlant_singularCross_of_ne _ _ _ _ _ _ hp, Finset.sum_const_zero]

/-- *The cross sum has no point class*: its slant product by the class $`[x] \in H_0(X; k)` of a
point vanishes. -/
@[simp]
theorem singularSlant_singularHomology₀Section_singularCrossSum
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) (x : X)
    (r : k) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 2 2 (zero_add 2)
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x r) (singularCrossSum X T α ν) =
      0 :=
  singularSlant_singularCrossSum_of_ne α ν (zero_add 2) zero_ne_one _

end CrossSum

section Torus

variable {X : TopCat.{w}}

/-- *The loop classes of the cross sum on $`X \times T^2`*: for two classes
$`\alpha_0, \alpha_1 \in H^1(X; k)` and the coordinate classes
$`(\operatorname{pr}_1^* \theta, \operatorname{pr}_2^* \theta)` of the torus
$`T^2 = S^1 \times S^1`, the slant product of their cross sum by $`\gamma \in H_1(X; k)` is the
class with coordinates $`(\langle\alpha_0, \gamma\rangle, \langle\alpha_1, \gamma\rangle)`. -/
theorem singularSlant_singularCrossSum_torus
    (α : Fin 2 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl γ
        (singularCrossSum X _ α
          ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k]) =
      TauCeti.singularCohomologyTorusOneEquiv k
        ((X.singularKronecker k 1 (α 0) γ : k), (X.singularKronecker k 1 (α 1) γ : k)) := by
  rw [singularSlant_singularCrossSum, Fin.sum_univ_two,
    TauCeti.singularCohomologyTorusOneEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero]

/-- *The product of two loop classes is the determinant of their periods.* For two classes
$`\alpha_0, \alpha_1 \in H^1(X; k)` and the coordinate classes
$`(\operatorname{pr}_1^* \theta, \operatorname{pr}_2^* \theta)` of the torus
$`T^2 = S^1 \times S^1`, the cup product of the slant products of their cross sum by two classes
$`\gamma_0, \gamma_1 \in H_1(X; k)` is $`\det (\langle\alpha_j, \gamma_i\rangle)_{ij}` times the
generator $`\operatorname{pr}_1^* \theta \smile \operatorname{pr}_2^* \theta` of $`H^2(T^2; k)`
({name}`TauCeti.singularCohomologyTorusTwoEquiv`). -/
theorem singularCup_singularSlant_singularCrossSum_torus
    (α : Fin 2 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : Fin 2 → ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj
      (𝟙_ (ModuleCat.{w} k))).obj X) :
    (sphere.{w} 1 ⊗ sphere.{w} 1).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
        (singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl (γ 0)
          (singularCrossSum X _ α
            ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k]))
        (singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl (γ 1)
          (singularCrossSum X _ α
            ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k])) =
      TauCeti.singularCohomologyTorusTwoEquiv k
        (Matrix.of fun i j ↦ (X.singularKronecker k 1 (α j) (γ i) : k)).det := by
  rw [singularSlant_singularCrossSum_torus, singularSlant_singularCrossSum_torus,
    TauCeti.singularCup_singularCohomologyTorusOneEquiv, Matrix.det_fin_two]
  simp only [Matrix.of_apply]

end Torus

end TopCat
