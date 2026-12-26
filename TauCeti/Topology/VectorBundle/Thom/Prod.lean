/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Product
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of Thom pair classes of direct sums

Let $`E_1` and $`E_2` be real vector bundles over a common base $`B`, with model fibres $`F_1` and
$`F_2`, and let $`E_1 \oplus E_2` be their fibrewise direct sum $`E_1 \times^b E_2`, with model
fibre $`F_1 \times F_2`. A nonzero vector of $`E_1 \oplus E_2` has a nonzero first or second
component, so the Thom pair $`(E_1 \oplus E_2, (E_1 \oplus E_2)_0)` receives the relative cup
product ({name}`TopCat.singularRelativeCupPullback`) of classes pulled back along the two
projections $`p_1 : E_1 \oplus E_2 \to E_1` and $`p_2 : E_1 \oplus E_2 \to E_2`:

$`H^p(E_1, E_{10}) \times H^q(E_2, E_{20}) \longrightarrow {H^{p+}}^q(E_1 \oplus E_2, (E_1 \oplus E_2)_0)`,
$`(a, b) \mapsto p_1^* a \smile p_2^* b`

({forward}`TauCeti.thomPairCup`). On the fibre over a point $`b` it is the same product for the
vector spaces $`{E_1}_b` and $`{E_2}_b`
({forward}`TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup`), and its Euler class is the
cup product of the Euler classes ({forward}`TauCeti.eulerClass_thomPairCup`): the zero section of
$`E_1 \oplus E_2` followed by $`p_i` is the zero section of $`E_i`. For fibres with closed points,
the restriction of {forward}`TauCeti.thomPairCup` to the fibre over $`b` is the product
{name}`TauCeti.complZeroPairCross` of local classes for $`{E_1}_b` and $`{E_2}_b`
({forward}`TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup_eq_complZeroPairCross`). No
orientation is involved; the oriented form is in
{module -checked}`TauCeti.Topology.VectorBundle.Orientation.Whitney`. These hold in any abelian
monoidal category of coefficients.

With coefficients in a commutative ring $`K`, the product of generators of the local cohomology of
two vector spaces at the origin is a generator ({name}`TauCeti.span_complZeroPairCross_eq_top`), so
the product of Thom classes of $`E_1` and $`E_2` is a Thom class of $`E_1 \oplus E_2`
({forward}`TauCeti.IsThomClass.thomPairCup`). When $`1` is the only unit of $`K`, as for
{lean}`ZMod 2`, Thom classes are unique, and this is the Whitney product formula
$`U(E_1 \oplus E_2) = p_1^* U(E_1) \smile p_2^* U(E_2)`
({forward}`TauCeti.IsThomClass.eq_thomPairCup_of_subsingleton_units`), with its Euler class form
$`e(E_1 \oplus E_2) = e(E_1) \smile e(E_2)`
({forward}`TauCeti.IsThomClass.eulerClass_eq_singularCup_of_subsingleton_units`).

## Main definitions

* {forward}`TauCeti.totalSpaceProdFst`, {forward}`TauCeti.totalSpaceProdSnd`: the projections of the
  total space of $`E_1 \oplus E_2` onto those of $`E_1` and $`E_2`.
* {forward}`TauCeti.thomPairCup`: the product of classes of the Thom pairs of $`E_1` and $`E_2`, a
  class of the Thom pair of $`E_1 \oplus E_2`.

## Main results

* {forward}`TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup` and
  {forward}`TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup_eq_complZeroPairCross`: the
  restriction of the product to a fibre.
* {forward}`TauCeti.eulerClass_thomPairCup`: the Euler class of the product is the cup product of
  the Euler classes.
* {forward}`TauCeti.IsThomClass.thomPairCup`: the product of Thom classes is a Thom class of the
  direct sum.
* {forward}`TauCeti.IsThomClass.eq_thomPairCup_of_subsingleton_units`,
  {forward}`TauCeti.IsThomClass.eulerClass_eq_singularCup_of_subsingleton_units`: the Whitney
  product formulas for Thom and Euler classes with coefficients whose only unit is $`1`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9, the product formula for Thom classes used in the proof of Property 9.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set

universe w v u

namespace TauCeti

section Prod

variable {B : Type w} [TopologicalSpace B]
  (F₁ : Type w) [TopologicalSpace F₁] (E₁ : B → Type w) [TopologicalSpace (TotalSpace F₁ E₁)]
  (F₂ : Type w) [TopologicalSpace F₂] (E₂ : B → Type w) [TopologicalSpace (TotalSpace F₂ E₂)]

/-- The projection of the total space of the direct sum $`E_1 \oplus E_2` onto the total space of
{lean}`E₁`. -/
def totalSpaceProdFst :
    TopCat.of (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) ⟶ TopCat.of (TotalSpace F₁ E₁) :=
  TopCat.ofHom ⟨fun v ↦ ⟨v.proj, v.snd.1⟩,
    continuous_fst.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩

/-- The projection of the total space of the direct sum $`E_1 \oplus E_2` onto the total space of
{lean}`E₂`. -/
def totalSpaceProdSnd :
    TopCat.of (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) ⟶ TopCat.of (TotalSpace F₂ E₂) :=
  TopCat.ofHom ⟨fun v ↦ ⟨v.proj, v.snd.2⟩,
    continuous_snd.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
@[simp]
theorem totalSpaceProdFst_apply (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    totalSpaceProdFst F₁ E₁ F₂ E₂ v = ⟨v.proj, v.snd.1⟩ :=
  (rfl)

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
@[simp]
theorem totalSpaceProdSnd_apply (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    totalSpaceProdSnd F₁ E₁ F₂ E₂ v = ⟨v.proj, v.snd.2⟩ :=
  (rfl)

variable [∀ b, Zero (E₁ b)] [∀ b, Zero (E₂ b)]

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
/-- If a vector of the direct sum is nonzero, then one of its components is nonzero: the nonzero
vectors of $`E_1 \oplus E_2` lie in the union of the preimages of the nonzero vectors of {lean}`E₁`
and {lean}`E₂`. -/
theorem zeroSectionCompl_prod_subset :
    zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) ⊆
      totalSpaceProdFst F₁ E₁ F₂ E₂ ⁻¹' zeroSectionCompl F₁ E₁ ∪
        totalSpaceProdSnd F₁ E₁ F₂ E₂ ⁻¹' zeroSectionCompl F₂ E₂ := by
  intro v hv
  by_contra hc
  simp only [mem_union, mem_preimage, mem_zeroSectionCompl, not_or, not_not] at hc
  exact mem_zeroSectionCompl.1 hv (Prod.ext hc.1 hc.2)

end Prod

section ThomPairCup

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C]

variable {B : Type w} [TopologicalSpace B]
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

variable (F₁ E₁ F₂ E₂) in
/-- *The product of classes of two Thom pairs.* For real vector bundles {lean}`E₁` and {lean}`E₂`
over a common base, this is the pairing
$`H^p(E_1, E_{10}; R, M) \times H^q(E_2, E_{20}; S, N) \longrightarrow H^n(E_1 \oplus E_2, (E_1 \oplus E_2)_0; T, L)`,
$`p + q = n`, sending $`(a, b)` to the relative cup product $`p_1^* a \smile p_2^* b` of the
pull-backs along the projections $`p_1` and $`p_2` of the direct sum, restricted to the Thom pair of
the direct sum ({name}`TopCat.singularRelativeCupPullback`). -/
def thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    (thomPair F₁ E₁).singularCohomology R k M p →ₗ[k]
      (thomPair F₂ E₂).singularCohomology S k N q →ₗ[k]
        (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology T k L n :=
  TopCat.singularRelativeCupPullback k u μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
    (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
    (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h

variable (F₁ E₁ F₂ E₂) in
theorem thomPairCup_def (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h =
      TopCat.singularRelativeCupPullback k u μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
        (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
        (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h :=
  (rfl)

/-- *The product of Thom pair classes on a fibre.* Restricted to the fibre pair over {lean}`b`, the
product of {lean}`a` and {lean}`a'` is the product, for the vector spaces $`{E_1}_b` and $`{E_2}_b`,
of the restrictions of {lean}`a` and {lean}`a'` to the fibre pairs over {lean}`b`: the relative cup
product of their pull-backs along the two projections of $`{E_1}_b \times {E_2}_b`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) (b : B) (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (fiberThomPairMap (F₁ × F₂) (E₁ ×ᵇ E₂) b) n
        (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') =
      TopCat.singularRelativeCupPullback k u μ
        (TopCat.ofHom (ContinuousMap.fst : C(E₁ b × E₂ b, E₁ b)))
        (TopCat.ofHom (ContinuousMap.snd : C(E₁ b × E₂ b, E₂ b)))
        (isOpen_compl_zero_fiber F₁ b) (isOpen_compl_zero_fiber F₂ b)
        (compl_zero_prod_subset (E₁ b) (E₂ b)) p q n h
        (TopPair.singularCohomologyMap (fiberThomPairMap F₁ E₁ b) p a)
        (TopPair.singularCohomologyMap (fiberThomPairMap F₂ E₂ b) q a') := by
  -- A nonzero vector of `E₁_b × E₂_b` has a nonzero component, a nonzero vector of `E₁` or `E₂`.
  have hZ (x : E₁ b × E₂ b) (hx : x ≠ 0) :
      (⟨b, x.1⟩ : TotalSpace F₁ E₁) ∈ zeroSectionCompl F₁ E₁ ∨
        (⟨b, x.2⟩ : TotalSpace F₂ E₂) ∈ zeroSectionCompl F₂ E₂ :=
    (compl_zero_prod_subset (E₁ b) (E₂ b) hx).imp mem_zeroSectionCompl.2 mem_zeroSectionCompl.2
  rw [thomPairCup_def, fiberThomPairMap_eq_ofSubsetMap (F := F₁ × F₂) (E := E₁ ×ᵇ E₂)]
  refine (TopCat.singularCohomologyMap_singularRelativeCupPullback k u μ _ _ _ _ _ _ _
    ?hZ₁ p q n h a a').trans ?_
  case hZ₁ => exact fun x hx ↦ hZ x hx
  rw [fiberThomPairMap_eq_ofSubsetMap (F := F₁) (E := E₁),
    fiberThomPairMap_eq_ofSubsetMap (F := F₂) (E := E₂)]
  refine Eq.trans ?_ (TopCat.singularRelativeCupPullback_singularCohomologyMap k u μ _ _ _ _
    (isOpen_zeroSectionCompl F₁ E₁) (isOpen_zeroSectionCompl F₂ E₂) _ _ _ _ _
    ?hZ₂ p q n h a a').symm
  case hZ₂ => exact fun x hx ↦ hZ x hx
  have h₁ : (TopCat.ofHom ⟨@TotalSpace.mk B (F₁ × F₂) (E₁ ×ᵇ E₂) b,
      FiberBundle.continuous_totalSpaceMk (F₁ × F₂) (E₁ ×ᵇ E₂) b⟩ ≫
        totalSpaceProdFst F₁ E₁ F₂ E₂ : TopCat.of (E₁ b × E₂ b) ⟶ _) =
      TopCat.ofHom ContinuousMap.fst ≫
        TopCat.ofHom ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F₁ E₁ b⟩ :=
    TopCat.ext fun _ ↦ rfl
  have h₂ : (TopCat.ofHom ⟨@TotalSpace.mk B (F₁ × F₂) (E₁ ×ᵇ E₂) b,
      FiberBundle.continuous_totalSpaceMk (F₁ × F₂) (E₁ ×ᵇ E₂) b⟩ ≫
        totalSpaceProdSnd F₁ E₁ F₂ E₂ : TopCat.of (E₁ b × E₂ b) ⟶ _) =
      TopCat.ofHom ContinuousMap.snd ≫
        TopCat.ofHom ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F₂ E₂ b⟩ :=
    TopCat.ext fun _ ↦ rfl
  simp only [h₁, h₂]

/-- *The product of Thom pair classes on a fibre with closed points.* When the fibres over {lean}`b`
are T1 spaces, the restriction of the product of {lean}`a` and {lean}`a'` to the fibre pair over
{lean}`b` is the product {name}`complZeroPairCross` of the restrictions of {lean}`a` and {lean}`a'`
to the fibre pairs over {lean}`b`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomPairCup_eq_complZeroPairCross
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) (b : B) [T1Space (E₁ b)]
    [T1Space (E₂ b)] (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (fiberThomPairMap (F₁ × F₂) (E₁ ×ᵇ E₂) b) n
        (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') =
      complZeroPairCross k (E₁ b) (E₂ b) u μ p q n h
        (TopPair.singularCohomologyMap (fiberThomPairMap F₁ E₁ b) p a)
        (TopPair.singularCohomologyMap (fiberThomPairMap F₂ E₂ b) q a') := by
  rw [complZeroPairCross_def]
  exact singularCohomologyMap_fiberThomPairMap_thomPairCup k u μ p q n h b a a'

variable (F₁ E₁ F₂ E₂) in
/-- The zero section of $`E_1 \oplus E_2` followed by the projection onto {lean}`E₁` is the zero
section of {lean}`E₁`. -/
@[simp, reassoc]
theorem zeroSectionHom_comp_totalSpaceProdFst :
    zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) ≫ totalSpaceProdFst F₁ E₁ F₂ E₂ = zeroSectionHom F₁ E₁ :=
  TopCat.ext fun b ↦ by
    -- Neither `ConcreteCategory.comp_apply` nor `TopCat.comp_app` rewrites this composite, so
    -- evaluate it by `change`.
    change totalSpaceProdFst F₁ E₁ F₂ E₂ (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) b) =
      zeroSectionHom F₁ E₁ b
    rw [zeroSectionHom_apply, zeroSectionHom_apply, totalSpaceProdFst_apply]
    simp [zeroSection]

variable (F₁ E₁ F₂ E₂) in
/-- The zero section of $`E_1 \oplus E_2` followed by the projection onto {lean}`E₂` is the zero
section of {lean}`E₂`. -/
@[simp, reassoc]
theorem zeroSectionHom_comp_totalSpaceProdSnd :
    zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) ≫ totalSpaceProdSnd F₁ E₁ F₂ E₂ = zeroSectionHom F₂ E₂ :=
  TopCat.ext fun b ↦ by
    -- Neither `ConcreteCategory.comp_apply` nor `TopCat.comp_app` rewrites this composite, so
    -- evaluate it by `change`.
    change totalSpaceProdSnd F₁ E₁ F₂ E₂ (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) b) =
      zeroSectionHom F₂ E₂ b
    rw [zeroSectionHom_apply, zeroSectionHom_apply, totalSpaceProdSnd_apply]
    simp [zeroSection]

variable (F₁ E₁ F₂ E₂) in
/-- *The Euler class of a product of Thom pair classes is the cup product of the Euler classes*: the
Euler class of {name (full := TauCeti.thomPairCup)}`thomPairCup` applied to {lean}`a` and {lean}`a'`
is the cup product of the Euler classes of {lean}`a` and {lean}`a'`. -/
@[simp]
theorem eulerClass_thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    eulerClass T k L (F₁ × F₂) (E₁ ×ᵇ E₂) n (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') =
      (TopCat.of B).singularCup k u μ p q n h (eulerClass R k M F₁ E₁ p a)
        (eulerClass S k N F₂ E₂ q a') := by
  rw [eulerClass_def, ConcreteCategory.comp_apply, thomPairCup_def,
    TopCat.singularCohomologyπ_singularRelativeCupPullback]
  refine (TopCat.singularCup_naturality _ k u μ p q n h _ _).symm.trans ?_
  rw [eulerClass_def, eulerClass_def]
  -- The zero section of `E₁ ⊕ E₂` followed by the projection onto `Eᵢ` is the zero section of `Eᵢ`.
  refine congrArg₂ (fun x y ↦ (TopCat.of B).singularCup k u μ p q n h x y) ?_ ?_
  · rw [← zeroSectionHom_comp_totalSpaceProdFst F₁ E₁ F₂ E₂]
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := R) (k := k)
      (M := M) (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂)) (totalSpaceProdFst F₁ E₁ F₂ E₂) p) _).symm
  · rw [← zeroSectionHom_comp_totalSpaceProdSnd F₁ E₁ F₂ E₂]
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := S) (k := k)
      (M := N) (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂)) (totalSpaceProdSnd F₁ E₁ F₂ E₂) q) _).symm

end ThomPairCup

section IsThomClass

variable {K : Type w} [CommRing K] {B : Type w} [TopologicalSpace B]
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  {u₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F₁)}
  {u₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F₂)}

/-- *The product of Thom classes is a Thom class of the direct sum.* If {lean}`u₁` and {lean}`u₂`
are Thom classes of real vector bundles {lean}`E₁` and {lean}`E₂` over a common base, with
coefficients in a commutative ring {lean}`K`, then $`p_1^* u_1 \smile p_2^* u_2`
({name}`TauCeti.thomPairCup`) is a Thom class of $`E_1 \oplus E_2`: on each fibre it is the product
of generators of the local cohomology of $`{E_1}_b` and $`{E_2}_b` at the origin, a generator
({name}`TauCeti.span_complZeroPairCross_eq_top_of_continuousLinearEquiv`). No orientation is
involved. -/
theorem IsThomClass.thomPairCup (hu₁ : IsThomClass F₁ E₁ u₁) (hu₂ : IsThomClass F₂ E₂ u₂) :
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂) (TauCeti.thomPairCup K F₁ E₁ F₂ E₂
      (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom _ _ _
      Module.finrank_prod.symm u₁ u₂) := by
  refine isThomClass_iff.2 ⟨inferInstance, fun b ↦ ?_⟩
  have hb₁ : b ∈ (trivializationAt F₁ E₁ b).baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hb₂ : b ∈ (trivializationAt F₂ E₂ b).baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  -- The fibres are `T₁`, being homeomorphic to the model fibres.
  have : T1Space (E₁ b) :=
    ((trivializationAt F₁ E₁ b).continuousLinearEquivAt ℝ b hb₁).toHomeomorph.isEmbedding.t1Space
  have : T1Space (E₂ b) :=
    ((trivializationAt F₂ E₂ b).continuousLinearEquivAt ℝ b hb₂).toHomeomorph.isEmbedding.t1Space
  rw [singularCohomologyMap_fiberThomPairMap_thomPairCup_eq_complZeroPairCross]
  exact span_complZeroPairCross_eq_top_of_continuousLinearEquiv
    ((trivializationAt F₁ E₁ b).continuousLinearEquivAt ℝ b hb₁)
    ((trivializationAt F₂ E₂ b).continuousLinearEquivAt ℝ b hb₂) ((isThomClass_iff.1 hu₁).2 b)
    ((isThomClass_iff.1 hu₂).2 b)

variable [Subsingleton Kˣ]

/-- *The Whitney product formula for Thom classes with coefficients whose only unit is $`1`*, such
as {lean}`ZMod 2`: the unique Thom class {lean}`u` of $`E_1 \oplus E_2`
({name}`TauCeti.existsUnique_isThomClass_of_subsingleton_units`) is the product
$`p_1^* u_1 \smile p_2^* u_2` of the Thom classes of {lean}`E₁` and {lean}`E₂`. -/
theorem IsThomClass.eq_thomPairCup_of_subsingleton_units (hu₁ : IsThomClass F₁ E₁ u₁)
    (hu₂ : IsThomClass F₂ E₂ u₂)
    {u : (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ (F₁ × F₂))}
    (hu : IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂) u) :
    u = TauCeti.thomPairCup K F₁ E₁ F₂ E₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom _ _ _ Module.finrank_prod.symm u₁ u₂ :=
  (existsUnique_isThomClass_of_subsingleton_units (F := F₁ × F₂) (E := E₁ ×ᵇ E₂) K).unique hu
    (hu₁.thomPairCup hu₂)

/-- *The Whitney product formula for Euler classes with coefficients whose only unit is $`1`*,
such as {lean}`ZMod 2`: the Euler class of the Thom class of $`E_1 \oplus E_2` is the cup product
$`e(E_1) \smile e(E_2)` of the Euler classes of the Thom classes of {lean}`E₁` and {lean}`E₂`. -/
theorem IsThomClass.eulerClass_eq_singularCup_of_subsingleton_units (hu₁ : IsThomClass F₁ E₁ u₁)
    (hu₂ : IsThomClass F₂ E₂ u₂)
    {u : (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ (F₁ × F₂))}
    (hu : IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂) u) :
    eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (F₁ × F₂) (E₁ ×ᵇ E₂) _ u =
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
        (λ_ (𝟙_ (ModuleCat.{w} K))).hom _ _ _ Module.finrank_prod.symm
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F₁ E₁ _ u₁)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F₂ E₂ _ u₂) := by
  rw [hu₁.eq_thomPairCup_of_subsingleton_units hu₂ hu, eulerClass_thomPairCup]
  -- The two sides differ only in writing the coefficients as `𝟙_ (ModuleCat K)` or as
  -- `ModuleCat.of K K`, which is its definition.
  rfl

end IsThomClass

end TauCeti
