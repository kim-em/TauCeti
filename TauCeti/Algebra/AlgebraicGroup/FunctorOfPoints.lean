/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.HopfAlgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolution groups of algebra homomorphisms out of a Hopf algebra

For an arbitrary Hopf algebra $`H` over $`R` and a commutative $`R`-algebra $`A`, the convolution
monoid of $`R`-algebra homomorphisms from $`H` to $`A` is a *group*, with inverse
$`f \mapsto f \circ S`, where $`S` is the antipode of $`H`. The source $`H` need only be a Hopf
algebra; it is _not_ required to be commutative.

Mathlib already constructs the convolution {name}`Monoid` on {name}`WithConv` applied to
$`\operatorname{Hom}_{R\text{-alg}}(H, A)` for $`H` a bialgebra
({module}`Mathlib.RingTheory.Bialgebra.Convolution`): multiplication is the
convolution product $`(f * g)(h) = \sum f(h_{(1)}) \cdot g(h_{(2)})` and the unit is
{name}`algebraMap` composed with the counit ε.
What is added here is the *inverse* and hence the *group* structure, available exactly
when $`H` carries an antipode $`S`: the inverse of $`f` is $`f \circ S`.
Mathlib's {name}`AlgHom.convInv` and {name}`AlgHom.convGroup` additionally assume that the source is
commutative and the value algebra is a bialgebra; the constructions here remove those requirements.

The construction is functorial in the value algebra: post-composition with an $`R`-algebra
homomorphism $`\varphi` from $`A` to $`B` gives a monoid homomorphism {forward}`AlgHom.mapValue` φ
between the convolution monoids, preserving identities and composition. This part needs only the
bialgebra structure on $`H` (the convolution monoid), so it lives in its own {name}`Bialgebra`
section.

## Application: affine group schemes

When $`H` is moreover _commutative_, $`\operatorname{Spec} H` is an affine group scheme, and the
above is the group structure on its functor of points
$`A \mapsto \operatorname{Hom}_{R\text{-alg}}(H, A)`, with functoriality in $`A` realizing the
$`R\text{-Alg} \to \text{Grp}` structure, where the counit is the identity and $`f \circ S` is the
inverse.

## Main results

* {forward}`WithConv.algHom_inv_apply`: pointwise, the convolution inverse of $`f` sends $`h` to
  $`f(S(h))`.
* {forward}`AlgHom.convGroupOfSemiring`, {forward}`AlgHom.convCommGroupOfSemiring`: for $`H` a Hopf
  algebra over $`R` and $`A` a commutative $`R`-algebra, {name}`WithConv` applied to
  $`\operatorname{Hom}_{R\text{-alg}}(H, A)` is a group, commutative when $`H` is cocommutative.
* {forward}`WithConv.algHom_toConv_mul_toConv_inv`,
  {forward}`WithConv.algHom_toConv_inv_mul_toConv`: a point and its inverse are convolution inverses
  as linear maps.
* {forward}`AlgHom.mapValue`: post-composition with $`\varphi` from $`A` to $`B` as a monoid
  homomorphism of convolution monoids, with {forward}`AlgHom.ofConv_comp_mapValue` describing it on
  underlying homomorphisms, {forward}`AlgHom.mapValue_id`, {forward}`AlgHom.mapValue_comp` and
  {forward}`AlgHom.mapValue_mapValue` recording its functoriality in the value algebra,
  {forward}`AlgHom.mapValue_injective` recording that it loses no information when $`\varphi` does
  not, and {forward}`AlgHom.range_mapValue` describing its image.
* {forward}`AlgHom.mem_mrange_mapValue_iff_mapValue_eq_mapValue`: points preserve equalizers; when
  an injective $`\varphi` maps onto the equalizer of $`\psi_1` and $`\psi_2`, the points coming from
  the source of $`\varphi` are those on which {forward}`AlgHom.mapValue` ψ₁ and
  {forward}`AlgHom.mapValue` ψ₂ agree.
* {forward}`AlgHom.mem_mrange_mapValue_iff_mapValue_eq`: when the image of an injective $`\varphi`
  is the fixed ring of an endomorphism $`\tau`, the points coming from the source of $`\varphi` are
  those fixed by {forward}`AlgHom.mapValue` τ.
* {forward}`AlgEquiv.mapValueMulEquiv`: an isomorphism of value algebras induces an isomorphism of
  convolution monoids.
* {forward}`AlgHom.piValueMulEquiv`: points valued in a product of commutative algebras are families
  of points valued in the factors.
* {forward}`AlgHom.mapValue_mapValue_ofId`: extending a base-valued point to $`A` and then mapping
  it along $`\varphi` from $`A` to $`B` extends it to $`B`.

## References

The convolution monoid on algebra homomorphisms builds on Mathlib's convolution monoid of
Yaël Dillies and Michał Mrugała, and the Hopf convolution algebra developed by
Yaël Dillies, Michał Mrugała, and Yunzhou Xie.
-/

public section

open _root_.Coalgebra HopfAlgebra TensorProduct WithConv

namespace AlgHom

variable {R H A : Type*} [CommSemiring R]

section Hopf

variable [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]

/-- Precomposition of an algebra homomorphism {lean}`f : H →ₐ[R] A` with the antipode $`S` of
{lean}`H`, as an {lean}`R`-algebra homomorphism {lean}`H →ₐ[R] A`. Its underlying linear map is
{lean}`f.toLinearMap ∘ₗ HopfAlgebra.antipode R`. This is well-defined even when {lean}`H` is
noncommutative: $`S` is an antihomomorphism ({name}`HopfAlgebra.antipode_mul_antidistrib`), and
{lean}`A` is commutative, so $`f \circ S` is a homomorphism. The construction composes
{name}`HopfAlgebra.antipodeAlgHomOp` with {name}`AlgHom.fromOpposite`. -/
noncomputable def antipodeComp (f : H →ₐ[R] A) : H →ₐ[R] A :=
  (f.fromOpposite fun x y => Commute.all (f x) (f y)).comp (HopfAlgebra.antipodeAlgHomOp R H)

/-- Evaluation of {lean}`antipodeComp f` at an element $`h : H` is $`f(S(h))`. -/
@[simp]
lemma antipodeComp_apply (f : H →ₐ[R] A) (h : H) :
    antipodeComp f h = f (antipode R h) := (rfl)

/-- The underlying linear map of {lean}`antipodeComp f` is {lean}`f.toLinearMap ∘ₗ antipode R`. -/
@[simp]
lemma toLinearMap_antipodeComp (f : H →ₐ[R] A) :
    (antipodeComp f).toLinearMap = f.toLinearMap ∘ₗ antipode R :=
  LinearMap.ext (antipodeComp_apply f)

/-- The convolution inverse of an {lean}`R`-algebra homomorphism $`f` of type {lean}`H →ₐ[R] A` out
of a Hopf algebra is $`f \circ S`, where $`S` is the antipode. The source need only be a semiring,
so it can be noncommutative, and the commutative value algebra {lean}`A` need not be a bialgebra. -/
noncomputable instance convInvOfSemiring : Inv (WithConv (H →ₐ[R] A)) where
  inv f := toConv (antipodeComp f.ofConv)

/-- The convolution inverse of {lean}`f` is $`f \circ S`, where $`S` is the antipode:
{lean}`f⁻¹ = toConv (antipodeComp f.ofConv)`. -/
lemma _root_.WithConv.algHom_inv_def (f : WithConv (H →ₐ[R] A)) :
    f⁻¹ = toConv (antipodeComp f.ofConv) := rfl

/-- Pointwise, the convolution inverse of {lean}`f` sends {lean}`h` to $`f(S(h))`, where $`S` is the
antipode. -/
@[simp]
lemma _root_.WithConv.algHom_inv_apply (f : WithConv (H →ₐ[R] A)) (h : H) :
    f⁻¹ h = f.ofConv (antipode R h) := by
  -- `algHom_inv_def` exposes `toConv (antipodeComp f.ofConv)`; under the coercion from `WithConv`,
  -- `(toConv g) h` evaluates as `g h`.
  rw [WithConv.algHom_inv_def, AlgHom.antipodeComp_apply]

/-- For a Hopf algebra {lean}`H` over {lean}`R` and a commutative {lean}`R`-algebra {lean}`A`, the
convolution monoid of {lean}`R`-algebra homomorphisms {lean}`H →ₐ[R] A` is a group, with inverse
$`f \mapsto f \circ S`. When {lean}`H` is moreover commutative, $`\operatorname{Spec} H` is an
affine group scheme and this is the group structure on its functor of points evaluated at {lean}`A`.
-/
noncomputable instance convGroupOfSemiring : Group (WithConv (H →ₐ[R] A)) where
  inv_mul_cancel f := by
    -- Pass to linear maps to use the Sweedler formula for convolution.
    refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (WithConv.toConv_injective ?_))
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne, algHom_inv_def, toConv_ofConv,
      AlgHom.toLinearMap_antipodeComp]
    ext h
    rw [(ℛ R h).convMul_apply]
    simp only [LinearMap.comp_apply, AlgHom.coe_toLinearMap, LinearMap.convOne_apply,
      ← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes]

/-- A point convolved with its inverse, as linear maps, is the convolution unit. -/
lemma _root_.WithConv.algHom_toConv_mul_toConv_inv (f : WithConv (H →ₐ[R] A)) :
    toConv f.ofConv.toLinearMap * toConv (f⁻¹).ofConv.toLinearMap = 1 := by
  rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]

/-- The inverse of a point convolved with the point, as linear maps, is the convolution unit. -/
lemma _root_.WithConv.algHom_toConv_inv_mul_toConv (f : WithConv (H →ₐ[R] A)) :
    toConv (f⁻¹).ofConv.toLinearMap * toConv f.ofConv.toLinearMap = 1 := by
  rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne]

/-- Precomposing an algebra homomorphism into a commutative algebra twice with the antipode gives it
back: $`f \circ S^2 = f`, since $`f \circ S` is the convolution inverse of {lean}`f` and inversion
in the convolution group is involutive. The antipode itself need not be involutive. -/
@[simp]
lemma antipodeComp_antipodeComp (f : H →ₐ[R] A) : antipodeComp (antipodeComp f) = f := by
  simpa only [WithConv.algHom_inv_def, ofConv_toConv] using
    congrArg WithConv.ofConv (inv_inv (toConv f))

/-- Pointwise form of {name}`antipodeComp_antipodeComp`: an algebra homomorphism into a commutative
algebra is invariant under the square of the antipode, $`f(S(S(h))) = f(h)`. -/
@[simp]
lemma apply_antipode_antipode (f : H →ₐ[R] A) (h : H) :
    f (antipode R (antipode R h)) = f h := by
  simpa only [antipodeComp_apply] using DFunLike.congr_fun (antipodeComp_antipodeComp f) h

end Hopf

section Bialgebra

variable [Semiring H] [_root_.Bialgebra R H] [CommSemiring A] [Algebra R A]
variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Functoriality of $`A \mapsto \operatorname{Hom}_{R\text{-alg}}(H, A)` in the value algebra: an
{lean}`R`-algebra homomorphism {lean}`φ : A →ₐ[R] B` induces, by post-composition, a monoid
homomorphism between the convolution monoids. This needs only the bialgebra structure on {lean}`H`.
When {lean}`H` is moreover a Hopf algebra, these convolution monoids are the convolution groups
({name}`convGroupOfSemiring`); a {name}`MonoidHom` between groups is automatically a group
homomorphism, so no separate construction is needed there. -/
noncomputable def mapValue (φ : A →ₐ[R] B) :
    WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] B) where
  toFun f := toConv (φ.comp f.ofConv)
  map_one' := by simp [AlgHom.convOne_def, ← AlgHom.comp_assoc]
  map_mul' f g := by simp [AlgHom.comp_convMul_distrib]

/-- {forward}`AlgHom.mapValue` φ acts pointwise by post-composition: {lean}`(mapValue φ f) = φ ∘ f`.
-/
@[simp]
lemma mapValue_apply (φ : A →ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    mapValue φ f = toConv (φ.comp f.ofConv) := (rfl)

/-- On underlying homomorphisms, {forward}`AlgHom.mapValue` φ is post-composition with {lean}`φ`, as
functions. -/
lemma ofConv_comp_mapValue (φ : A →ₐ[R] B) :
    ofConv ∘ mapValue (H := H) φ = (fun f : H →ₐ[R] A ↦ φ.comp f) ∘ ofConv := by
  ext f h
  simp

/-- {name}`mapValue` preserves the identity: $`\operatorname{mapValue}(\mathbb{1}_A)` is the
identity monoid homomorphism.
-/
@[simp]
lemma mapValue_id :
    mapValue (H := H) (AlgHom.id R A) = MonoidHom.id (WithConv (H →ₐ[R] A)) := by
  ext f : 1
  simp

/-- An injective homomorphism of value algebras induces an injective map on points: a point is
determined by its values. -/
lemma mapValue_injective {φ : A →ₐ[R] B} (hφ : Function.Injective φ) :
    Function.Injective (mapValue (H := H) φ) := by
  intro f g hfg
  rw [mapValue_apply, mapValue_apply] at hfg
  refine WithConv.ofConv_injective (AlgHom.ext fun h => hφ ?_)
  exact DFunLike.congr_fun (WithConv.toConv_injective hfg) h

/-- The image of {forward}`AlgHom.mapValue` φ consists of the points whose underlying homomorphisms
factor through {lean}`φ`. -/
lemma range_mapValue (φ : A →ₐ[R] B) :
    Set.range (mapValue (H := H) φ) = ofConv ⁻¹' Set.range fun f : H →ₐ[R] A ↦ φ.comp f := by
  ext f
  refine ⟨?_, fun ⟨g, hg⟩ => ⟨toConv g, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.ofConv, by simp⟩
  · simp [hg]

/-- For an injective homomorphism {lean}`φ` of value algebras, a point comes from a point valued in
the source of {lean}`φ` exactly when each of its values lies in the range of {lean}`φ`. -/
lemma mem_mrange_mapValue_iff {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ ∀ h, f.ofConv h ∈ φ.range := by
  refine ⟨?_, fun hf => ?_⟩
  · rintro ⟨g, rfl⟩ h
    rw [mapValue_apply, ofConv_toConv]
    exact φ.mem_range_self _
  · -- The values lie in the range of `φ`; invert `φ` there.
    refine ⟨toConv ((AlgEquiv.ofInjective φ hφ).symm.toAlgHom.comp (f.ofConv.codRestrict _ hf)),
      WithConv.ofConv_injective (AlgHom.ext fun h => ?_)⟩
    simp [← AlgEquiv.ofInjective_apply _ hφ]

variable {C : Type*} [CommSemiring C] [Algebra R C]

/-- *Points preserve equalizers.* When an injective {lean}`φ : A →ₐ[R] B` maps onto the equalizer of
$`\psi_1` and $`\psi_2` from $`B` to $`C`, a point comes from a point valued in {lean}`A` exactly
when its two images under {forward}`AlgHom.mapValue` ψ₁ and {forward}`AlgHom.mapValue` ψ₂ agree. -/
lemma mem_mrange_mapValue_iff_mapValue_eq_mapValue {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {ψ₁ ψ₂ : B →ₐ[R] C} (hψ : {b | ψ₁ b = ψ₂ b} = Set.range φ) {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ mapValue ψ₁ f = mapValue ψ₂ f := by
  simp [mem_mrange_mapValue_iff hφ, AlgHom.ext_iff, ← SetLike.mem_coe, ← hψ]

/-- When the image of an injective {lean}`φ : A →ₐ[R] B` is exactly the set of fixed points of an
endomorphism {lean}`τ` of {lean}`B`, a point comes from a point valued in {lean}`A` exactly when it
is fixed by {forward}`AlgHom.mapValue` τ: descent of points along an extension of coefficients whose
fixed ring is the base. -/
lemma mem_mrange_mapValue_iff_mapValue_eq {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {τ : B →ₐ[R] B} (hτ : {b | τ b = b} = Set.range φ) {f : WithConv (H →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (mapValue (H := H) φ) ↔ mapValue τ f = f := by
  rw [mem_mrange_mapValue_iff_mapValue_eq_mapValue hφ (ψ₂ := AlgHom.id R B) hτ, mapValue_id,
    MonoidHom.id_apply]

/-- {name}`mapValue` preserves composition:
$`\operatorname{mapValue}(\psi \circ \varphi) = \operatorname{mapValue}(\psi) \circ \operatorname{mapValue}(\varphi)`.
-/
lemma mapValue_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) :
    mapValue (H := H) (ψ.comp φ) = (mapValue ψ).comp (mapValue φ) := by
  ext f : 1
  simp [AlgHom.comp_assoc]

/-- Mapping a point along {lean}`φ` and then along {lean}`ψ` maps it along $`\psi \circ \varphi`. -/
lemma mapValue_mapValue (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    mapValue ψ (mapValue φ f) = mapValue (ψ.comp φ) f := by
  rw [mapValue_comp, MonoidHom.comp_apply]

/-- Extending a base-valued point to {lean}`A` and then mapping it along {lean}`φ : A →ₐ[R] B`
extends it to {lean}`B`. -/
lemma mapValue_mapValue_ofId (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] R)) :
    mapValue φ (mapValue (Algebra.ofId R A) g) = mapValue (Algebra.ofId R B) g := by
  rw [← MonoidHom.comp_apply, ← mapValue_comp, Algebra.comp_ofId]

/-- An isomorphism {lean}`e : A ≃ₐ[R] B` of value algebras induces, by post-composition, an
isomorphism of convolution monoids, with inverse induced by {lean}`e.symm`. -/
noncomputable def _root_.AlgEquiv.mapValueMulEquiv (e : A ≃ₐ[R] B) :
    WithConv (H →ₐ[R] A) ≃* WithConv (H →ₐ[R] B) where
  toFun := mapValue (e : A →ₐ[R] B)
  invFun := mapValue (e.symm : B →ₐ[R] A)
  left_inv f := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, AlgEquiv.symm_comp, mapValue_id,
      MonoidHom.id_apply]
  right_inv f := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, AlgEquiv.comp_symm, mapValue_id,
      MonoidHom.id_apply]
  map_mul' := map_mul _

@[simp]
lemma _root_.AlgEquiv.mapValueMulEquiv_apply (e : A ≃ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    e.mapValueMulEquiv f = mapValue (e : A →ₐ[R] B) f := (rfl)

@[simp]
lemma _root_.AlgEquiv.mapValueMulEquiv_symm_apply (e : A ≃ₐ[R] B) (f : WithConv (H →ₐ[R] B)) :
    e.mapValueMulEquiv.symm f = mapValue (e.symm : B →ₐ[R] A) f := (rfl)

end Bialgebra

section Pi

variable [Semiring H] [_root_.Bialgebra R H] {ι : Type*} {B : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, Algebra R (B i)]

/-- *Points valued in a product.* A point valued in a product {lean}`∀ i, B i` of commutative
algebras is the family of its components, as an isomorphism of convolution monoids. Its inverse
is Mathlib's {name}`AlgHom.pi`. -/
noncomputable def piValueMulEquiv :
    WithConv (H →ₐ[R] ∀ i, B i) ≃* ∀ i, WithConv (H →ₐ[R] B i) where
  toFun f i := mapValue (Pi.evalAlgHom R B i) f
  invFun g := toConv (AlgHom.pi fun i ↦ (g i).ofConv)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := funext fun i ↦ map_mul (mapValue (Pi.evalAlgHom R B i)) f g

@[simp]
lemma piValueMulEquiv_apply (f : WithConv (H →ₐ[R] ∀ i, B i)) (i : ι) (h : H) :
    (piValueMulEquiv f i).ofConv h = f.ofConv h i := (rfl)

@[simp]
lemma piValueMulEquiv_symm_apply (g : ∀ i, WithConv (H →ₐ[R] B i)) (h : H) (i : ι) :
    (piValueMulEquiv.symm g).ofConv h i = (g i).ofConv h := (rfl)

end Pi

section CommHopf

variable [Semiring H] [_root_.HopfAlgebra R H] [IsCocomm R H] [CommSemiring A] [Algebra R A]

/-- When {lean}`H` is moreover cocommutative, the convolution group of {lean}`R`-algebra
homomorphisms {lean}`H →ₐ[R] A` is abelian. -/
noncomputable instance convCommGroupOfSemiring : CommGroup (WithConv (H →ₐ[R] A)) where
  mul_comm := mul_comm

end CommHopf

end AlgHom
