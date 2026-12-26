/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.Ideals
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-unital star-algebra homomorphisms on $`C_0(X, A)`

Mathlib defines {name}`ZeroAtInftyContinuousMap.compNonUnitalAlgHom` (a non-unital $`\Bbbk`-algebra
homomorphism from $`C_0(Y, A)` to $`C_0(X, A)`) along a cocompact map, and
{module}`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic` provides
{name}`ContinuousMap.liftZeroAtInftyStarAlgEquiv` and
{name}`ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv`. This file supplies the remaining non-unital
$`\star`-algebra homomorphisms on $`C_0(X, A)` needed for C⋆-algebras of functions vanishing at
infinity:

* {forward}`ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom`: precomposition as a non-unital
  $`\star`-algebra homomorphism over $`\Bbbk` from $`C_0(Y, A)` to $`C_0(X, A)` along a cocompact
  map $`X \to co Y`.
* {forward}`ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom`: evaluation as a non-unital
  $`\star`-algebra homomorphism over $`\Bbbk` from $`C_0(X, A)` to $`A` at $`x : X`, and
  {forward}`ZeroAtInftyContinuousMap.unitization_ext`: for nonempty $`X`, elements of the
  unitization of $`C_0(X, A)` are determined by their evaluations at the points of $`X`.
* {forward}`ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom`: postcomposition as a non-unital
  $`\star`-algebra homomorphism over $`\Bbbk` from $`C_0(X, A)` to $`C_0(X, B)` with a continuous
  non-unital $`\star`-algebra homomorphism $`\varphi` over $`\Bbbk` from $`A` to $`B`.
* {forward}`ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra` and
  {forward}`ZeroAtInftyContinuousMap.extendZeroStarAlgEquiv`: for an open embedding $`e : X \to Y`
  into an $`R_1` space $`Y`, the non-unital $`\star`-subalgebra of $`C_0(Y, A)` vanishing outside
  {forward_lean}`Set.range e` and the $`\star`-algebra isomorphism over $`S` from $`C_0(X, A)`
  onto this subalgebra.
* {forward}`ContinuousMap.evalKerStarAlgEquivZeroOnComplRange`: for a compact space $`Y` and a map
  $`e : X \to Y` omitting only $`y_0`, the $`\star`-algebra isomorphism over $`S` from the
  subalgebra {name}`ContinuousMap.evalKerSubalgebra` for $`S`, $`A` and $`y_0` onto the subalgebra
  {forward}`ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra` for $`S`, $`A` and $`e` given by
  {forward_lean (ns := ContinuousMap)}`liftZeroAtInftyStarAlgEquiv`.
* {forward}`ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton`: $`\star`-algebra isomorphism
  over $`S` from the subalgebra {name}`ContinuousMap.evalKerSubalgebra` for $`S`, $`A` and $`y_0`
  onto $`C_0(X, A)`, for a compact $`R_1` space $`Y` and an open embedding
  $`e : X \to Y` omitting only $`y_0`, the composite of
  {forward (full := ContinuousMap.evalKerStarAlgEquivZeroOnComplRange)}`evalKerStarAlgEquivZeroOnComplRange`
  with the inverse of
  {forward (full := ZeroAtInftyContinuousMap.extendZeroStarAlgEquiv)}`extendZeroStarAlgEquiv`.
* {forward}`ZeroAtInftyContinuousMap.uncurryStarAlgEquiv`: for a normed star ring $`B`, uncurrying
  {name}`ZeroAtInftyContinuousMap.uncurry` as the isometric star isomorphism
  over $`S` from $`C_0(X, C_0(Y, B))` onto $`C_0(X \times Y, B)`.
-/

public section

open Filter Set Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

local notation α " →co " β => CocompactMap α β

section Precomp

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Precomposition with a cocompact map $`g : X \to co Y` as a non-unital $`\star`-algebra
homomorphism {lean}`C₀(Y, A) →⋆ₙₐ[𝕜] C₀(X, A)`. -/
def compNonUnitalStarAlgHom (g : X →co Y) : C₀(Y, A) →⋆ₙₐ[𝕜] C₀(X, A) where
  toFun f := f.comp g
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem compNonUnitalStarAlgHom_apply (g : X →co Y) (f : C₀(Y, A)) :
    compNonUnitalStarAlgHom 𝕜 A g f = f.comp g := (rfl)

@[simp] theorem compNonUnitalStarAlgHom_id :
    compNonUnitalStarAlgHom 𝕜 A (CocompactMap.id X) = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext comp_id

theorem compNonUnitalStarAlgHom_comp (h : Y →co Z) (g : X →co Y) :
    compNonUnitalStarAlgHom 𝕜 A (h.comp g) =
      (compNonUnitalStarAlgHom 𝕜 A g).comp (compNonUnitalStarAlgHom 𝕜 A h) := (rfl)

end Precomp

section Eval

variable {X : Type*} [TopologicalSpace X]
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Evaluation at $`x : X` as a non-unital $`\star`-algebra homomorphism {lean}`C₀(X, A) →⋆ₙₐ[𝕜] A`.
-/
def evalNonUnitalStarAlgHom (x : X) : C₀(X, A) →⋆ₙₐ[𝕜] A where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem evalNonUnitalStarAlgHom_apply (x : X) (f : C₀(X, A)) :
    evalNonUnitalStarAlgHom 𝕜 A x f = f x := (rfl)

end Eval

section UnitizationExt

variable {X R A : Type*} [TopologicalSpace X] [Nonempty X] [CommSemiring R] [StarRing R]
  [TopologicalSpace A] [NonUnitalSemiring A] [IsTopologicalSemiring A] [StarRing A]
  [ContinuousStar A] [Module R A] [ContinuousConstSMul R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [StarModule R A]

/-- Two elements of the unitization of $`C_0(X, A)`, for a nonempty space {lean}`X`, are equal when
their evaluations at every point of {lean}`X` agree. -/
theorem unitization_ext {x y : Unitization R C₀(X, A)}
    (h : ∀ t : X, Unitization.starMap (evalNonUnitalStarAlgHom R A t) x =
      Unitization.starMap (evalNonUnitalStarAlgHom R A t) y) :
    x = y := by
  refine Unitization.ext ?_ (ext fun t ↦ ?_)
  · simpa using congrArg (fun a ↦ a.fst) (h (Classical.arbitrary X))
  · simpa using congrArg (fun a ↦ a.snd) (h t)

end UnitizationExt

section Postcomp

variable (X : Type*) {𝕜 A B : Type*} [TopologicalSpace X] [Monoid 𝕜]
variable [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
variable [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [StarAddMonoid B] [ContinuousStar B]

/-- Postcomposition with a continuous {lean}`φ : A →⋆ₙₐ[𝕜] B` as a non-unital $`\star`-algebra
homomorphism {lean}`C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B)`. Vanishing at infinity is preserved because
{lean}`φ 0 = 0` and {lean}`φ` is continuous at $`0`. -/
def compLeftNonUnitalStarAlgHom (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    C₀(X, A) →⋆ₙₐ[𝕜] C₀(X, B) where
  toFun f :=
    { toFun x := φ (f x)
      continuous_toFun := hφ.comp f.continuous
      zero_at_infty' := by
        simpa only [map_zero, Function.comp_def] using (hφ.tendsto (0 : A)).comp (zero_at_infty f) }
  map_smul' r f := ext fun x => map_smul φ r (f x)
  map_zero' := ext fun _ => map_zero φ
  map_add' f g := ext fun x => map_add φ (f x) (g x)
  map_mul' f g := ext fun x => map_mul φ (f x) (g x)
  map_star' f := ext fun x => map_star φ (f x)

@[simp]
theorem compLeftNonUnitalStarAlgHom_apply (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) (f : C₀(X, A))
    (x : X) : compLeftNonUnitalStarAlgHom X φ hφ f x = φ (f x) := (rfl)

@[simp] theorem compLeftNonUnitalStarAlgHom_id :
    compLeftNonUnitalStarAlgHom X (.id 𝕜 A) continuous_id = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

theorem compLeftNonUnitalStarAlgHom_comp {C : Type*} [TopologicalSpace C]
    [NonUnitalNonAssocSemiring C] [IsTopologicalSemiring C] [DistribMulAction 𝕜 C]
    [ContinuousConstSMul 𝕜 C] [StarAddMonoid C] [ContinuousStar C]
    (φ : A →⋆ₙₐ[𝕜] B) (ψ : B →⋆ₙₐ[𝕜] C) (hφ : Continuous φ) (hψ : Continuous ψ) :
    compLeftNonUnitalStarAlgHom X (ψ.comp φ) (hψ.comp hφ) =
      (compLeftNonUnitalStarAlgHom X ψ hψ).comp (compLeftNonUnitalStarAlgHom X φ hφ) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

end Postcomp

section ExtendZero

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [StarAddMonoid A] [ContinuousStar A]

/-- Extension by $`0` outside {lean}`Set.range e` along an open embedding $`e : X \to Y` into an
$`R_1` space {lean}`Y`, bundled as a non-unital $`\star`-algebra homomorphism
{lean}`C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A)`. -/
noncomputable def extendZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    C₀(X, A) →⋆ₙₐ[𝕜] C₀(Y, A) where
  toFun := extendZero he
  map_smul' := extendZero_smul he
  map_zero' := extendZero_zero he
  map_add' := extendZero_add he
  map_mul' := extendZero_mul he
  map_star' := extendZero_star he

@[simp] theorem coe_extendZeroNonUnitalStarAlgHom (he : IsOpenEmbedding e) :
    ⇑(extendZeroNonUnitalStarAlgHom 𝕜 A he) = extendZero he := (rfl)

/-- Extending by zero along the identity open embedding {name}`id` is the identity
$`\star`-homomorphism on $`C_0(X, A)`. -/
@[simp] theorem extendZeroNonUnitalStarAlgHom_id [R1Space X] :
    extendZeroNonUnitalStarAlgHom 𝕜 A (Topology.IsOpenEmbedding.id (X := X)) = .id 𝕜 C₀(X, A) :=
  NonUnitalStarAlgHom.ext extendZero_id

/-- Extending by zero along a composite open embedding $`e_2 \circ e_1` equals the composite of the
bundled zero-extension $`\star`-homomorphisms along {lean}`e₁` and {lean}`e₂`. -/
theorem extendZeroNonUnitalStarAlgHom_comp {Z : Type*} [TopologicalSpace Z] [R1Space Z]
    {e₁ : X → Y} {e₂ : Y → Z} (he₂ : IsOpenEmbedding e₂) (he₁ : IsOpenEmbedding e₁) :
    extendZeroNonUnitalStarAlgHom 𝕜 A (he₂.comp he₁) =
      (extendZeroNonUnitalStarAlgHom 𝕜 A he₂).comp (extendZeroNonUnitalStarAlgHom 𝕜 A he₁) :=
  NonUnitalStarAlgHom.ext (extendZero_comp he₂ he₁)

end ExtendZero

section ExtendZeroPostcomp

variable {X Y 𝕜 A B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y] {e : X → Y}
  [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
  [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [StarAddMonoid B] [ContinuousStar B]

/-- Postcomposition with a continuous $`\star`-homomorphism {lean}`φ : A →⋆ₙₐ[𝕜] B` commutes with
extension by zero along an open embedding $`e : X \to Y`. -/
theorem compLeftNonUnitalStarAlgHom_comp_extendZeroNonUnitalStarAlgHom
    (he : IsOpenEmbedding e) (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    (compLeftNonUnitalStarAlgHom Y φ hφ).comp (extendZeroNonUnitalStarAlgHom 𝕜 A he) =
      (extendZeroNonUnitalStarAlgHom 𝕜 B he).comp (compLeftNonUnitalStarAlgHom X φ hφ) := by
  ext f : 1
  exact eq_of_apply_eq_of_zero_on_compl_range e (fun x => by simp)
    (fun y hy => by simp [hy]) (fun y hy => by simp [hy])

end ExtendZeroPostcomp

section ZeroOnComplRangeSubalgebra

variable {X Y S A : Type*} [TopologicalSpace Y] {e : X → Y}
variable [CommSemiring S] [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
  [ContinuousConstSMul S A]

variable (S A) in
/-- The non-unital $`\star`-subalgebra {lean}`{g : C₀(Y, A) | ∀ y ∉ Set.range e, g y = 0}` of
functions vanishing outside {lean}`Set.range e`. -/
def zeroOnComplRangeSubalgebra (e : X → Y) : NonUnitalStarSubalgebra S C₀(Y, A) where
  carrier := {g : C₀(Y, A) | ∀ y ∉ range e, g y = 0}
  mul_mem' {f g} hf hg y hy := by simp [hf y hy, hg y hy]
  add_mem' {f g} hf hg y hy := by simp [hf y hy, hg y hy]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf y hy := by simp [hf y hy]
  star_mem' {f} hf y hy := by simp [hf y hy]

/-- Membership in {lean}`zeroOnComplRangeSubalgebra S A e` means vanishing outside
{lean}`Set.range e`. -/
@[simp]
theorem mem_zeroOnComplRangeSubalgebra {g : C₀(Y, A)} :
    g ∈ zeroOnComplRangeSubalgebra S A e ↔ ∀ y ∉ range e, g y = 0 := Iff.rfl

/-- The underlying set of {lean}`zeroOnComplRangeSubalgebra S A e` is
{lean}`{g : C₀(Y, A) | ∀ y ∉ Set.range e, g y = 0}`. -/
@[simp, norm_cast]
theorem coe_zeroOnComplRangeSubalgebra :
    (zeroOnComplRangeSubalgebra S A e : Set C₀(Y, A)) =
      {g : C₀(Y, A) | ∀ y ∉ range e, g y = 0} := (rfl)

variable (S A) in
/-- Extension by zero along an open embedding $`e : X \to Y` into an $`R_1` space {lean}`Y` is a
$`\star`-algebra isomorphism from $`C_0(X, A)` onto {lean}`zeroOnComplRangeSubalgebra S A e`, with
inverse given by {name}`restrictOfZeroOnComplRange`. -/
noncomputable def extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) :
    C₀(X, A) ≃⋆ₐ[S] zeroOnComplRangeSubalgebra S A e where
  toFun f := ⟨extendZero he f, fun _ hy => extendZero_apply_of_notMem_range he f hy⟩
  invFun g := restrictOfZeroOnComplRange he.isInducing g.val g.property
  left_inv f := restrictOfZeroOnComplRange_extendZero he f
  right_inv g := Subtype.ext (extendZero_restrictOfZeroOnComplRange he g.val g.property)
  map_mul' f₁ f₂ := Subtype.ext (extendZero_mul he f₁ f₂)
  map_add' f₁ f₂ := Subtype.ext (extendZero_add he f₁ f₂)
  map_smul' c f := Subtype.ext (extendZero_smul he c f)
  map_star' f := Subtype.ext (extendZero_star he f)

@[simp]
theorem coe_extendZeroStarAlgEquiv_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (f : C₀(X, A)) :
    ((extendZeroStarAlgEquiv S A he f : zeroOnComplRangeSubalgebra S A e) : C₀(Y, A)) =
      extendZero he f := (rfl)

@[simp]
theorem extendZeroStarAlgEquiv_symm_apply [TopologicalSpace X] [R1Space Y]
    (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S A e) (x : X) :
    (extendZeroStarAlgEquiv S A he).symm g x = (g : C₀(Y, A)) (e x) :=
  restrictOfZeroOnComplRange_apply he.isInducing g.val g.property x

/-- {name}`extendZeroStarAlgEquiv` is an isometry. -/
theorem isometry_extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendZeroStarAlgEquiv S E he) :=
  Isometry.of_dist_eq fun f g => by
    rw [Subtype.dist_eq, coe_extendZeroStarAlgEquiv_apply, coe_extendZeroStarAlgEquiv_apply]
    exact (isometry_extendZero (β := E) he).dist_eq f g

/-- {lean}`(extendZeroStarAlgEquiv S E he).symm` is an isometry. -/
theorem isometry_extendZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    (he : IsOpenEmbedding e) :
    Isometry (extendZeroStarAlgEquiv S E he).symm :=
  (isometry_extendZeroStarAlgEquiv he).right_inv (extendZeroStarAlgEquiv S E he).apply_symm_apply

/-- {name}`extendZeroStarAlgEquiv` preserves the supremum norm. -/
theorem norm_extendZeroStarAlgEquiv [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    ‖(extendZeroStarAlgEquiv S E he f : C₀(Y, E))‖ = ‖f‖ :=
  norm_extendZero he f

/-- {lean}`(extendZeroStarAlgEquiv S E he).symm` preserves the ambient supremum norm. -/
@[simp]
theorem norm_extendZeroStarAlgEquiv_symm [TopologicalSpace X] [R1Space Y] {E : Type*}
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] (he : IsOpenEmbedding e) (g : zeroOnComplRangeSubalgebra S E e) :
    ‖(extendZeroStarAlgEquiv S E he).symm g‖ = ‖(g : C₀(Y, E))‖ :=
  norm_restrictOfZeroOnComplRange he.isInducing g.val g.property

end ZeroOnComplRangeSubalgebra

section Uncurry

variable (S X Y B : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CommSemiring S]
  [NonUnitalNormedRing B] [StarRing B] [NormedStarGroup B] [Module S B] [ContinuousConstSMul S B]

/-- *$`C_0(X, C_0(Y, B)) \cong C_0(X \times Y, B)`*: uncurrying
{name}`ZeroAtInftyContinuousMap.uncurry` as a star isomorphism. -/
def uncurryStarAlgEquiv : C₀(X, C₀(Y, B)) ≃⋆ₐ[S] C₀(X × Y, B) where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_star' _ := by ext; simp

variable {S X Y B}

@[simp] theorem uncurryStarAlgEquiv_apply (F : C₀(X, C₀(Y, B))) (p : X × Y) :
    uncurryStarAlgEquiv S X Y B F p = F p.1 p.2 :=
  uncurry_apply F p

@[simp] theorem uncurryStarAlgEquiv_symm_apply_apply (G : C₀(X × Y, B)) (x : X) (y : Y) :
    (uncurryStarAlgEquiv S X Y B).symm G x y = G (x, y) :=
  curry_apply_apply G x y

theorem isometry_uncurryStarAlgEquiv : Isometry (uncurryStarAlgEquiv S X Y B) :=
  AddMonoidHomClass.isometry_of_norm (uncurryStarAlgEquiv S X Y B) norm_uncurry

end Uncurry

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section RestrictOfRangeComplSingleton

variable {X Y S A E : Type*} [TopologicalSpace Y] [CompactSpace Y]

section EvalKer

variable [CommSemiring S] [NonUnitalNonAssocSemiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [Module S A]
  [ContinuousConstSMul S A] {e : X → Y} {y₀ : Y}

variable (S A) in
/-- On a compact space {lean}`Y`, if $`e : X \to Y` omits only {lean}`y₀`, then the continuous
functions vanishing at {lean}`y₀` are $`\star`-isomorphic, through
{name}`liftZeroAtInftyStarAlgEquiv`, to the functions in $`C_0(Y, A)` vanishing outside
{lean}`Set.range e`. -/
noncomputable def evalKerStarAlgEquivZeroOnComplRange (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    evalKerSubalgebra S A y₀ ≃⋆ₐ[S] ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra S A e where
  toFun F :=
    ⟨liftZeroAtInftyStarAlgEquiv S Y A F.val, fun y hy => by
      simpa [(hcompl y).mp hy] using mem_evalKerSubalgebra.mp F.property⟩
  invFun g :=
    ⟨(liftZeroAtInftyStarAlgEquiv S Y A).symm g.val, mem_evalKerSubalgebra.mpr <| by
      simpa using g.property y₀ ((hcompl y₀).mpr rfl)⟩
  left_inv F := Subtype.ext ((liftZeroAtInftyStarAlgEquiv S Y A).left_inv F.val)
  right_inv g := Subtype.ext ((liftZeroAtInftyStarAlgEquiv S Y A).right_inv g.val)
  map_mul' F₁ F₂ := Subtype.ext (map_mul (liftZeroAtInftyStarAlgEquiv S Y A) F₁.val F₂.val)
  map_add' F₁ F₂ := Subtype.ext (map_add (liftZeroAtInftyStarAlgEquiv S Y A) F₁.val F₂.val)
  map_smul' c F := Subtype.ext (map_smul (liftZeroAtInftyStarAlgEquiv S Y A) c F.val)
  map_star' F := Subtype.ext (map_star (liftZeroAtInftyStarAlgEquiv S Y A) F.val)

@[simp]
theorem coe_evalKerStarAlgEquivZeroOnComplRange_apply
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) (F : evalKerSubalgebra S A y₀) :
    (evalKerStarAlgEquivZeroOnComplRange S A hcompl F : C₀(Y, A)) =
      liftZeroAtInftyStarAlgEquiv S Y A F.val := (rfl)

@[simp]
theorem coe_evalKerStarAlgEquivZeroOnComplRange_symm_apply
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (g : ZeroAtInftyContinuousMap.zeroOnComplRangeSubalgebra S A e) :
    ((evalKerStarAlgEquivZeroOnComplRange S A hcompl).symm g : C(Y, A)) =
      (liftZeroAtInftyStarAlgEquiv S Y A).symm g := (rfl)

end EvalKer

/-- {name}`evalKerStarAlgEquivZeroOnComplRange` is an isometry. -/
theorem isometry_evalKerStarAlgEquivZeroOnComplRange [CommSemiring S]
    [NonUnitalNonAssocSemiring E] [PseudoMetricSpace E] [IsTopologicalSemiring E]
    [StarAddMonoid E] [ContinuousStar E] [Module S E] [ContinuousConstSMul S E]
    {e : X → Y} {y₀ : Y} (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    Isometry (evalKerStarAlgEquivZeroOnComplRange S E hcompl) :=
  Isometry.of_dist_eq fun F G => by
    simp [Subtype.dist_eq, isometry_liftZeroAtInfty.dist_eq]

variable [TopologicalSpace X] [R1Space Y]

variable (S A) in
/-- Restriction along an open embedding $`e : X \to Y` into a compact $`R_1` space omitting only
{lean}`y₀` is a $`\star`-algebra isomorphism from {lean}`evalKerSubalgebra S A y₀` onto
$`C_0(X, A)`, with inverse given by extension by zero. -/
noncomputable def restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    evalKerSubalgebra S A y₀ ≃⋆ₐ[S] C₀(X, A) :=
  (evalKerStarAlgEquivZeroOnComplRange S A hcompl).trans
    (ZeroAtInftyContinuousMap.extendZeroStarAlgEquiv S A he).symm

@[simp]
theorem restrictStarAlgEquivOfRangeComplSingleton_apply [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (F : evalKerSubalgebra S A y₀) (x : X) :
    restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F x = F.val (e x) := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

@[simp]
theorem coe_restrictStarAlgEquivOfRangeComplSingleton_symm_apply [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (g : C₀(X, A)) :
    ((restrictStarAlgEquivOfRangeComplSingleton S A he hcompl).symm g : C(Y, A)) =
      (ZeroAtInftyContinuousMap.extendZero he g).toContinuousMap := by
  simp [restrictStarAlgEquivOfRangeComplSingleton]

/-- Extending {lean}`restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F` by zero recovers
{lean}`F`. -/
@[simp]
theorem toContinuousMap_extendZero_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀)
    (F : evalKerSubalgebra S A y₀) :
    (ZeroAtInftyContinuousMap.extendZero he
      (restrictStarAlgEquivOfRangeComplSingleton S A he hcompl F)).toContinuousMap = F.val := by
  rw [← coe_restrictStarAlgEquivOfRangeComplSingleton_symm_apply (S := S) he hcompl,
    StarAlgEquiv.symm_apply_apply]

/-- {name}`restrictStarAlgEquivOfRangeComplSingleton` preserves the supremum distance between
{lean}`evalKerSubalgebra S A y₀` and $`C_0(X, A)`, and is therefore an isometry. -/
theorem isometry_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalNonAssocSemiring A] [PseudoMetricSpace A] [IsTopologicalSemiring A]
    [StarAddMonoid A] [ContinuousStar A] [Module S A] [ContinuousConstSMul S A]
    {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) :
    Isometry (restrictStarAlgEquivOfRangeComplSingleton S A he hcompl) := by
  rw [restrictStarAlgEquivOfRangeComplSingleton, StarAlgEquiv.coe_trans]
  exact (ZeroAtInftyContinuousMap.isometry_extendZeroStarAlgEquiv_symm he).comp
    (isometry_evalKerStarAlgEquivZeroOnComplRange hcompl)

/-- {name}`restrictStarAlgEquivOfRangeComplSingleton` preserves the ambient supremum norm
{lean}`‖F.val‖` from {lean}`evalKerSubalgebra S E y₀` to $`C_0(X, E)`. -/
theorem norm_restrictStarAlgEquivOfRangeComplSingleton [CommSemiring S]
    [NonUnitalSeminormedRing E] [StarAddMonoid E] [ContinuousStar E] [Module S E]
    [ContinuousConstSMul S E] {e : X → Y} {y₀ : Y} (he : IsOpenEmbedding e)
    (hcompl : ∀ y, y ∉ Set.range e ↔ y = y₀) (F : evalKerSubalgebra S E y₀) :
    ‖restrictStarAlgEquivOfRangeComplSingleton S E he hcompl F‖ = ‖F.val‖ := by
  simpa [Subtype.dist_eq] using
    (isometry_restrictStarAlgEquivOfRangeComplSingleton (S := S) he hcompl).dist_eq F 0

end RestrictOfRangeComplSingleton

end ContinuousMap
