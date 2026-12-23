/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.Topology.Category.TopCat.MonObj
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pontryagin product in singular homology

Let $`G` be a monoid object in {name}`TopCat`, for instance a topological monoid or a topological
group, with multiplication $`\mu_G : G \times G \longrightarrow G`, and let $`R` be a monoid object
of the coefficient category, with multiplication $`\mu_R : R \otimes R \longrightarrow R`, for
instance the unit $`𝟙_C`, which is the ring $`k` in {name}`ModuleCat` $`k`. The *Pontryagin product*
is the morphism

$`H_p(G; R) \otimes H_q(G; R) \longrightarrow H_n(G; R)`, for $`p + q = n`,

sending $`a \otimes b` to $`(\mu_G)_*(a \times b)`, the homology cross product followed by the maps
induced by the two multiplications. This file proves:

* naturality in morphisms of monoid objects $`G \longrightarrow G'`, for instance continuous monoid
  homomorphisms ({forward}`TopCat.pontryaginProduct_naturality`), and in morphisms of monoid objects
  of coefficients ({forward}`TopCat.pontryaginProduct_coefficient_naturality`);
* associativity, $`(a \cdot b) \cdot c = a \cdot (b \cdot c)` with no sign
  ({forward}`TopCat.pontryaginProduct_assoc`), from the associativity of the cross product
  ({name}`TopCat.singularHomologyCross_assoc`) and of the two multiplications;
* graded commutativity, $`a \cdot b = (-1)^{p \cdot q} b \cdot a` for a commutative monoid object
  $`G` and commutative coefficients in a braided category
  ({forward}`TopCat.pontryaginProduct_comm`), from the graded commutativity of the cross product
  ({name}`TopCat.singularHomologyCross_comp_map_braiding`).

As for {name}`TopCat.singularHomologyCross`, the definition and the naturality and commutativity
statements only assume that tensoring preserves the cokernels the cross product uses, while
associativity assumes that tensoring with any object preserves cokernels, as in {name}`ModuleCat`.

## Main definitions and results

* {forward}`TopCat.pontryaginProduct`: the Pontryagin product
  $`H_p(G; R) \otimes H_q(G; R) \longrightarrow H_n(G; R)`.
* {forward}`TopCat.homologyπ_tensorHom_pontryaginProduct`: its value on classes of cycles.
* {forward}`TopCat.pontryaginProduct_naturality`,
  {forward}`TopCat.pontryaginProduct_coefficient_naturality`: naturality in the monoid object and in
  the coefficients.
* {forward}`TopCat.pontryaginProduct_assoc`: associativity.
* {forward}`TopCat.pontryaginProduct_comm`: graded commutativity.
* {forward}`TopCat.pontryaginMul`: with coefficients in a commutative ring $`k`, the Pontryagin
  product as a bilinear map $`H_p(G; k) \to H_q(G; k) \to H_n(G; k)`, with its associativity
  ({forward}`TopCat.pontryaginMul_assoc`), graded commutativity
  ({forward}`TopCat.pontryaginMul_comm`) and naturality
  ({forward}`TopCat.singularHomologyFunctor_map_pontryaginMul`).
* {forward}`TopCat.pontryaginMul_map_map`: the Pontryagin product of classes pushed forward along
  $`f : A \longrightarrow G` and $`g : B \longrightarrow G` is the image of their cross product
  under $`(x, y) \mapsto f(x) \cdot g(y)`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.C, the Pontryagin product on the homology of an H-space.
* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex MonObj

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section Product

variable (G : TopCat.{w}) [MonObj G] (R : C) [MonObj R] (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).X ((ComplexShape.down ℕ).prev q)))]

/-- *The Pontryagin product* $`H_p(G; R) \otimes H_q(G; R) \longrightarrow H_n(G; R)` for
$`p + q = n`, on the singular homology of a monoid object {lean}`G` of {name}`TopCat` with
coefficients in a monoid object {lean}`R`: the homology cross product followed by the maps induced
by the multiplications of the coefficients and of {lean}`G`. -/
def pontryaginProduct :
    ((singularHomologyFunctor C p).obj R).obj G ⊗ ((singularHomologyFunctor C q).obj R).obj G ⟶
      ((singularHomologyFunctor C n).obj R).obj G :=
  singularHomologyCross G G R R p q n h ≫ ((singularHomologyFunctor C n).map μ[R]).app (G ⊗ G) ≫
    ((singularHomologyFunctor C n).obj R).map μ[G]

/-- The Pontryagin product is the homology cross product followed by the maps induced by the
multiplications of the coefficients and of {lean}`G`. -/
lemma pontryaginProduct_def :
    pontryaginProduct G R p q n h =
      singularHomologyCross G G R R p q n h ≫
        ((singularHomologyFunctor C n).map μ[R]).app (G ⊗ G) ≫
          ((singularHomologyFunctor C n).obj R).map μ[G] :=
  (rfl)

/-- The Pontryagin product of the classes of two singular cycles is the class of the image of
their shuffle product under the chain maps induced by the two multiplications. -/
@[simp, reassoc]
lemma homologyπ_tensorHom_pontryaginProduct :
    (((toSSet.obj G).chainComplex R).homologyπ p ⊗ₘ ((toSSet.obj G).chainComplex R).homologyπ q) ≫
        pontryaginProduct G R p q n h =
      cyclesCross ((toSSet.obj G).chainComplex R) ((toSSet.obj G).chainComplex R) p q n h ≫
        cyclesMap (shuffle G G R R ≫
          ((SSet.chainComplexFunctor C).map μ[R]).app (toSSet.obj (G ⊗ G)) ≫
            SSet.chainComplexMap (toSSet.map μ[G]) R) n ≫
          ((toSSet.obj G).chainComplex R).homologyπ n := by
  -- the singular homology maps are by definition those of the induced chain maps
  refine ((Category.assoc _ _ _).symm.trans
    (homologyπ_tensorHom_singularHomologyCross G G R R p q n h =≫ _)).trans ?_
  refine (Category.assoc _ _ _).trans (_ ≫= (Category.assoc _ _ _).trans ?_)
  rw [cyclesMap_comp_assoc, cyclesMap_comp_assoc]
  exact _ ≫= ((homologyπ_naturality_assoc _ n _).trans (_ ≫= homologyπ_naturality _ n))

end Product

section Naturality

variable {G G' : TopCat.{w}} [MonObj G] [MonObj G'] (f : G ⟶ G') [IsMonHom f]
  (R : C) [MonObj R] (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).X ((ComplexShape.down ℕ).prev q)))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G').chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G').chainComplex R).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G').chainComplex R).X ((ComplexShape.down ℕ).prev q)))]

/-- *Naturality of the Pontryagin product* in the monoid object: a morphism of monoid objects
$`f : G \longrightarrow G'`, for instance a continuous monoid homomorphism, satisfies
$`f_*(a) \cdot f_*(b) = f_*(a \cdot b)`. -/
@[reassoc]
lemma pontryaginProduct_naturality :
    (((singularHomologyFunctor C p).obj R).map f ⊗ₘ ((singularHomologyFunctor C q).obj R).map f) ≫
        pontryaginProduct G' R p q n h =
      pontryaginProduct G R p q n h ≫ ((singularHomologyFunctor C n).obj R).map f := by
  rw [pontryaginProduct_def, pontryaginProduct_def, singularHomologyCross_naturality_assoc,
    NatTrans.naturality_assoc, ← Functor.map_comp, ← IsMonHom.mul_hom, Functor.map_comp]
  simp only [Category.assoc]

end Naturality

section CoefficientNaturality

variable (G : TopCat.{w}) [MonObj G] {R R' : C} [MonObj R] [MonObj R'] (φ : R ⟶ R') [IsMonHom φ]
  (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).X ((ComplexShape.down ℕ).prev q)))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R').homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R').cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R').X ((ComplexShape.down ℕ).prev q)))]

/-- *Naturality of the Pontryagin product* in the coefficients: a morphism of monoid objects
$`\varphi : R \longrightarrow R'` satisfies
$`\varphi_*(a) \cdot \varphi_*(b) = \varphi_*(a \cdot b)`. -/
@[reassoc]
lemma pontryaginProduct_coefficient_naturality :
    (((singularHomologyFunctor C p).map φ).app G ⊗ₘ ((singularHomologyFunctor C q).map φ).app G) ≫
        pontryaginProduct G R' p q n h =
      pontryaginProduct G R p q n h ≫ ((singularHomologyFunctor C n).map φ).app G := by
  rw [pontryaginProduct_def, pontryaginProduct_def,
    singularHomologyCross_coefficient_naturality_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, ← IsMonHom.mul_hom, Functor.map_comp, NatTrans.comp_app_assoc]
  simp only [Category.assoc, NatTrans.naturality]

end CoefficientNaturality

section Associativity

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

variable (G : TopCat.{w}) [MonObj G] (R : C) [MonObj R] (p q r pq qr n : ℕ)
  (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)

/-- *Associativity of the Pontryagin product*: $`(a \cdot b) \cdot c = a \cdot (b \cdot c)`, with no
sign. -/
@[reassoc]
lemma pontryaginProduct_assoc :
    pontryaginProduct G R p q pq hpq ▷ ((singularHomologyFunctor C r).obj R).obj G ≫
        pontryaginProduct G R pq r n hn =
      (α_ _ _ _).hom ≫ ((singularHomologyFunctor C p).obj R).obj G ◁
          pontryaginProduct G R q r qr hqr ≫
        pontryaginProduct G R p qr n hn' := by
  -- move the inner multiplications past the outer cross product
  have hL : pontryaginProduct G R p q pq hpq ▷ ((singularHomologyFunctor C r).obj R).obj G ≫
      singularHomologyCross G G R R pq r n hn =
      singularHomologyCross G G R R p q pq hpq ▷ ((singularHomologyFunctor C r).obj R).obj G ≫
        singularHomologyCross (G ⊗ G) G (R ⊗ R) R pq r n hn ≫
          ((singularHomologyFunctor C n).map (μ[R] ▷ R)).app ((G ⊗ G) ⊗ G) ≫
            ((singularHomologyFunctor C n).obj (R ⊗ R)).map (μ[G] ▷ G) := by
    have h1 := singularHomologyCross_coefficient_naturality (G ⊗ G) G μ[R] (𝟙 R) pq r n hn
    have h2 := singularHomologyCross_naturality μ[G] (𝟙 G) R R pq r n hn
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id] at h1 h2
    rw [pontryaginProduct_def, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      h2, reassoc_of% h1]
  have hR : ((singularHomologyFunctor C p).obj R).obj G ◁ pontryaginProduct G R q r qr hqr ≫
      singularHomologyCross G G R R p qr n hn' =
      ((singularHomologyFunctor C p).obj R).obj G ◁ singularHomologyCross G G R R q r qr hqr ≫
        singularHomologyCross G (G ⊗ G) R (R ⊗ R) p qr n hn' ≫
          ((singularHomologyFunctor C n).map (R ◁ μ[R])).app (G ⊗ (G ⊗ G)) ≫
            ((singularHomologyFunctor C n).obj (R ⊗ R)).map (G ◁ μ[G]) := by
    have h1 := singularHomologyCross_coefficient_naturality G (G ⊗ G) (𝟙 R) μ[R] p qr n hn'
    have h2 := singularHomologyCross_naturality (𝟙 G) μ[G] R R p qr n hn'
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom] at h1 h2
    rw [pontryaginProduct_def, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      h2, reassoc_of% h1]
  -- then combine the multiplications of the coefficients and of `G`
  have hmul {S : C} {X : TopCat.{w}} (a : S ⟶ R ⊗ R) (f : X ⟶ G ⊗ G) :
      ((singularHomologyFunctor C n).map a).app X ≫
          ((singularHomologyFunctor C n).obj (R ⊗ R)).map f ≫
            ((singularHomologyFunctor C n).map μ[R]).app (G ⊗ G) ≫
              ((singularHomologyFunctor C n).obj R).map μ[G] =
        ((singularHomologyFunctor C n).map (a ≫ μ[R])).app X ≫
          ((singularHomologyFunctor C n).obj R).map (f ≫ μ[G]) := by
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp]
  rw [pontryaginProduct_def G R pq r n hn, pontryaginProduct_def G R p qr n hn', reassoc_of% hL,
    reassoc_of% hR, hmul, hmul, MonObj.mul_assoc R, MonObj.mul_assoc G,
    (singularHomologyFunctor C n).map_comp (α_ R R R).hom, NatTrans.comp_app,
    ((singularHomologyFunctor C n).obj R).map_comp (α_ G G G).hom, Category.assoc,
    ← NatTrans.naturality_assoc, singularHomologyCross_assoc_assoc]

end Associativity

section Commutativity

variable [BraidedCategory C]

variable (G : TopCat.{w}) [MonObj G] [IsCommMonObj G] (R : C) [MonObj R] [IsCommMonObj R]
  (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).X ((ComplexShape.down ℕ).prev q)))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj G).chainComplex R).homology q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).cycles p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj G).chainComplex R).X ((ComplexShape.down ℕ).prev p)))]

/-- *Graded commutativity of the Pontryagin product*: for a commutative monoid object {lean}`G` and
commutative coefficients, $`a \cdot b = (-1)^{p \cdot q} b \cdot a` for $`a \in H_p(G; R)` and
$`b \in H_q(G; R)`. -/
lemma pontryaginProduct_comm :
    pontryaginProduct G R p q n h =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫ pontryaginProduct G R q p n (by omega)) := by
  -- both multiplications are invariant under the braiding, which then moves to the cross product
  have hR : (singularHomologyFunctor C n).map μ[R] =
      (singularHomologyFunctor C n).map (β_ R R).hom ≫ (singularHomologyFunctor C n).map μ[R] := by
    rw [← Functor.map_comp, IsCommMonObj.mul_comm]
  have hG : ((singularHomologyFunctor C n).obj R).map μ[G] =
      ((singularHomologyFunctor C n).obj R).map (β_ G G).hom ≫
        ((singularHomologyFunctor C n).obj R).map μ[G] := by
    rw [← Functor.map_comp, IsCommMonObj.mul_comm]
  rw [pontryaginProduct_def, pontryaginProduct_def]
  conv_lhs => rw [hR, hG]
  rw [NatTrans.comp_app, Category.assoc, ← NatTrans.naturality_assoc,
    singularHomologyCross_comp_map_braiding_assoc, Preadditive.zsmul_comp, Category.assoc]

end Commutativity

end TopCat

/-! ### The Pontryagin product with coefficients in a commutative ring, as a bilinear map -/

namespace TopCat

open TensorProduct

variable (k : Type w) [CommRing k] (G : TopCat.{w}) [MonObj G]

/-- *The Pontryagin product* on the singular homology of a monoid object {lean}`G` of {name}`TopCat`
with coefficients in a commutative ring {lean}`k`, as a bilinear map
$`H_p(G; k) \to H_q(G; k) \to H_n(G; k)` for $`p + q = n`. -/
def pontryaginMul (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj G →ₗ[k]
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).obj G :=
  TensorProduct.curry (pontryaginProduct G (𝟙_ (ModuleCat.{w} k)) p q n h).hom

variable {k G}

/-- The bilinear Pontryagin product of {lean}`a` and {lean}`b` is the Pontryagin product of
$`a \otimes b`. -/
lemma pontryaginMul_apply (p q n : ℕ) (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj G) :
    pontryaginMul k G p q n h a b = pontryaginProduct G (𝟙_ (ModuleCat.{w} k)) p q n h (a ⊗ₜ b) :=
  (rfl)

/-- *Associativity of the bilinear Pontryagin product*:
$`(a \cdot b) \cdot c = a \cdot (b \cdot c)`. -/
theorem pontryaginMul_assoc (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n)
    (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj G)
    (c : ((singularHomologyFunctor (ModuleCat.{w} k) r).obj (𝟙_ _)).obj G) :
    pontryaginMul k G pq r n hn (pontryaginMul k G p q pq hpq a b) c =
      pontryaginMul k G p qr n hn' a (pontryaginMul k G q r qr hqr b c) := by
  have := congrArg (fun f ↦ f ((a ⊗ₜ b) ⊗ₜ c))
    (pontryaginProduct_assoc G (𝟙_ (ModuleCat.{w} k)) p q r pq qr n hpq hqr hn hn')
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at this
  exact this

/-- *Graded commutativity of the bilinear Pontryagin product*: for a commutative monoid object
{lean}`G`, $`a \cdot b = (-1)^{p \cdot q} b \cdot a` for $`a \in H_p(G; k)` and $`b \in H_q(G; k)`.
-/
theorem pontryaginMul_comm [IsCommMonObj G] (p q n : ℕ) (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj G) :
    pontryaginMul k G p q n h a b =
      ((-1 : ℤ) ^ (p * q)) • pontryaginMul k G q p n (by omega) b a := by
  have := congrArg (fun f ↦ f (a ⊗ₜ b))
    (pontryaginProduct_comm G (𝟙_ (ModuleCat.{w} k)) p q n h)
  simpa [pontryaginMul_apply] using this

/-- *Naturality of the bilinear Pontryagin product*: a morphism of monoid objects
$`f : G \longrightarrow G'` satisfies $`f_*(a \cdot b) = f_*(a) \cdot f_*(b)`. -/
theorem singularHomologyFunctor_map_pontryaginMul {G' : TopCat.{w}} [MonObj G'] (f : G ⟶ G')
    [IsMonHom f] (p q n : ℕ) (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj G) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map f
        (pontryaginMul k G p q n h a b) =
      pontryaginMul k G' p q n h
        (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).map f a)
        (((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map f b) :=
  (congrArg (fun g ↦ g (a ⊗ₜ b))
    (pontryaginProduct_naturality f (𝟙_ (ModuleCat.{w} k)) p q n h)).symm

/-- *The Pontryagin product of pushed-forward classes*: for maps $`f : A \longrightarrow G` and
$`g : B \longrightarrow G` into a monoid object {lean}`G`, $`f_*(a) \cdot g_*(b)` is the image of
the cross product $`a \times b` under the map $`A \times B \longrightarrow G`,
$`(x, y) \mapsto f(x) \cdot g(y)`. -/
theorem pontryaginMul_map_map {A B : TopCat.{w}} (f : A ⟶ G) (g : B ⟶ G) (p q n : ℕ)
    (h : p + q = n) (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj A)
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj B) :
    pontryaginMul k G p q n h (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).map f a)
        (((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).map g b) =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map ((f ⊗ₘ g) ≫ μ[G])
        (((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (A ⊗ B)
          (singularHomologyCross A B (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h (a ⊗ₜ b))) := by
  rw [pontryaginMul_apply, ← ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← CategoryTheory.comp_apply, pontryaginProduct_def, singularHomologyCross_naturality_assoc,
    NatTrans.naturality_assoc, ← Functor.map_comp, CategoryTheory.comp_apply,
    CategoryTheory.comp_apply]
  -- the multiplication of the unit `𝟙_ (ModuleCat k)` is its left unitor
  rfl

end TopCat
