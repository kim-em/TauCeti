/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Genus
public import TauCeti.FieldTheory.Kummer.Dihedral

set_option doc.verso true

/-!
# The dihedral symmetry of an elliptic cyclic cover

Let $`W` be an elliptic curve over a field $`F`, let $`R` be a rational point and $`n` an integer,
and put $`S = n \cdot R`, assumed distinct from $`-S`, $`R` and $`-R`. Let $`f` be the normalized
cover function, with divisor $`(S) - (-S) - n(R) + n(-R)`
({name}`WeierstrassCurve.Affine.coverFunction`), and let $`L = F(W)(y)` with $`y^m = f`. This is
the function field of the cyclic cover $`Y^m = f` of the curve, of degree $`m` over $`F(W)`
({name}`WeierstrassCurve.Affine.finrank_eq_of_pow_eq_coverFunction`).
The cover carries two kinds of automorphisms.

* For an $`m`-th root of unity $`\zeta` of $`F`, the _rotation_ $`u_\zeta(P, Y) = (P, \zeta Y)` is
  the $`F(W)`-automorphism of $`L` with $`y \mapsto \zeta y`
  ({forward}`WeierstrassCurve.Affine.coverRotation`). Distinct roots of unity give distinct
  rotations, and when $`F` contains a primitive $`m`-th root of unity the rotations are all the
  automorphisms of $`L` over $`F(W)`.
* Pullback by negation of the curve takes $`f` to $`f^{-1}`
  ({name}`WeierstrassCurve.Affine.fieldPullback_negIsogeny_coverFunction`). So the _reflection_
  $`w(P, Y) = (-P, Y^{-1})` is an $`F`-automorphism of $`L`: it acts on $`F(W)` as negation and
  sends $`y` to $`y^{-1}` ({forward}`WeierstrassCurve.Affine.coverReflection`).

They satisfy $`w^2 = 1` and $`w u_\zeta w = u_{\zeta^{-1}}`, the dihedral relations. The reflection
is defined over $`F`, while a rotation needs $`\zeta \in F`. So when the curve is defined over a
smaller field $`k` not containing the $`m`-th roots of unity, its cover has rotations only over
$`F = k(\mu_m)`. Twisting the cover by the cocycle that sends a Galois element $`g` to $`w` or
$`1`, according as $`g` inverts or fixes the roots of unity, makes the rotations rational over the
real subfield $`k(\zeta + \zeta^{-1})`. This is the reflection twist.

## Main definitions

* {forward}`WeierstrassCurve.Affine.coverRotation`: the rotations $`u_\zeta`, as a homomorphism
  from the $`m`-th roots of unity of $`F` to $`\operatorname{Aut}_{F(W)}(L)`.
* {forward}`WeierstrassCurve.Affine.coverReflection`: the reflection $`w`.

## Main results

* {forward}`WeierstrassCurve.Affine.coverRotation_injective` and
  {forward}`WeierstrassCurve.Affine.coverRotation_surjective`: the rotations form a group
  isomorphic to the $`m`-th roots of unity of $`F`, and every automorphism over $`F(W)` is a
  rotation if $`F` contains a primitive $`m`-th root of unity.
* {forward}`WeierstrassCurve.Affine.coverReflection_mul_self`: $`w \cdot w = 1`.
* {forward}`WeierstrassCurve.Affine.coverReflection_mul_coverRotation_mul_coverReflection`:
  $`w \cdot u_\zeta \cdot w = u_{\zeta^{-1}}`.

## References

* OpenAI, [_Modularity of elliptic curves over imaginary quadratic fields_][OpenAI-paper],
  Lemma 3.1.
* B. V. Le Hung, _A geometric prime switch for elliptic curves over totally real and CM fields_,
  §3.2, for the reflection twist.

[OpenAI-paper]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf
-/

public section

open TauCeti

open scoped IntermediateField

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)

section Rotation

omit [Algebra F L] [IsScalarTower F W.FunctionField L]

include hy hS hR hnegR in
/-- The degree of the cover is nonzero, as an instance argument. -/
private theorem neZero_of_pow_eq_coverFunction : NeZero m :=
  ⟨ne_zero_of_pow_eq_coverFunction hy hS hR hnegR⟩

/-- *The rotations of the cyclic cover.* For an {lean}`m`-th root of unity $`\zeta` of {lean}`F`,
the rotation $`u_{\zeta}` is the $`F(W)`-automorphism of the function field of the cover $`y^m = f`
with $`y \mapsto \zeta y`. -/
noncomputable def coverRotation : rootsOfUnity m F →* (L ≃ₐ[W.FunctionField] L) :=
  haveI := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  (kummerRotation hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)).comp
    (restrictRootsOfUnity (algebraMap F W.FunctionField) m)

/-- The rotation by {lean}`ζ` multiplies the generator by {lean}`ζ`. -/
@[simp]
theorem coverRotation_apply_gen (ζ : rootsOfUnity m F) :
    coverRotation hgen hy hS hR hnegR ζ y = algebraMap F W.FunctionField ((ζ : Fˣ) : F) • y := by
  simp [coverRotation]

/-- An automorphism of the function field of the cover over $`F(W)` is the rotation by {lean}`ζ`
exactly when it multiplies the generator by {lean}`ζ`. -/
theorem eq_coverRotation_iff (τ : L ≃ₐ[W.FunctionField] L) (ζ : rootsOfUnity m F) :
    τ = coverRotation hgen hy hS hR hnegR ζ ↔
      τ y = algebraMap F W.FunctionField ((ζ : Fˣ) : F) • y := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact eq_kummerRotation_iff hy hgen _ τ _

/-- *Distinct roots of unity give distinct rotations.* -/
theorem coverRotation_injective : Function.Injective (coverRotation hgen hy hS hR hnegR) := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  refine (kummerRotation_injective hy hgen _).comp fun ζ η h ↦ ?_
  ext
  have := congr(((($h : W.FunctionFieldˣ)) : W.FunctionField))
  simp only [restrictRootsOfUnity_coe_apply] at this
  exact (algebraMap F W.FunctionField).injective this

/-- *The rotations are all the automorphisms over $`F(W)`* when {lean}`F` contains a primitive
{lean}`m`-th root of unity. With {name}`WeierstrassCurve.Affine.coverRotation_injective`, the
automorphism group of the cover over $`F(W)` is then isomorphic to the {lean}`m`-th roots of unity
of {lean}`F`. -/
theorem coverRotation_surjective {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Function.Surjective (coverRotation hgen hy hS hR hnegR) := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  have hζ' := hζ.map_of_injective (algebraMap F W.FunctionField).injective
  intro τ
  obtain ⟨η, rfl⟩ := kummerRotation_surjective hy hgen
    (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) hζ' τ
  -- Every `m`-th root of unity of `F(W)` is a power of the image of `ζ`, hence comes from `F`.
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := ((η : W.FunctionFieldˣ) : W.FunctionField))
    (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 η.property, Units.val_one])
  refine ⟨rootsOfUnity.mkOfPowEq (ζ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
    one_pow]), ((eq_coverRotation_iff hgen hy hS hR hnegR _ _).2 ?_).symm⟩
  rw [kummerRotation_apply_gen, ← hi]
  simp

end Rotation

section Reflection

/-- *The reflection of the cyclic cover.* The reflection $`w(P, Y) = (-P, Y^{-1})` is the
{lean}`F`-automorphism of the function field of the cover $`y^m = f` that acts on $`F(W)` as
negation of the curve and sends {lean}`y` to $`y^{-1}`. -/
noncomputable def coverReflection : L ≃ₐ[F] L :=
  haveI := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  kummerReflection hy hgen (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR)
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv_coverFunction n R)

/-- The reflection acts on the function field of the curve as negation. -/
@[simp]
theorem coverReflection_algebraMap (g : W.FunctionField) :
    coverReflection hgen hy hS hR hnegR (algebraMap W.FunctionField L g) =
      algebraMap W.FunctionField L (W.negFunctionFieldEquiv g) := by
  simp [coverReflection]

/-- The reflection inverts the generator. -/
@[simp]
theorem coverReflection_apply_gen : coverReflection hgen hy hS hR hnegR y = y⁻¹ := by
  simp [coverReflection]

/-- An {lean}`F`-automorphism of the function field of the cover is the reflection exactly when it
acts on $`F(W)` as negation and inverts the generator. -/
theorem eq_coverReflection_iff (τ : L ≃ₐ[F] L) :
    τ = coverReflection hgen hy hS hR hnegR ↔
      (∀ g : W.FunctionField, τ (algebraMap W.FunctionField L g) =
        algebraMap W.FunctionField L (W.negFunctionFieldEquiv g)) ∧ τ y = y⁻¹ := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact eq_kummerReflection_iff hy hgen _ _ _ τ

/-- *The reflection is an involution*: $`w \cdot w = 1`. -/
theorem coverReflection_mul_self :
    coverReflection hgen hy hS hR hnegR * coverReflection hgen hy hS hR hnegR = 1 := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  exact kummerReflection_mul_self hy hgen _ _ _ W.negFunctionFieldEquiv_apply_apply

/-- *The dihedral relation* $`w \cdot u_{\zeta} \cdot w = u_{\zeta^{-1}}`: the reflection conjugates
each rotation to its inverse. -/
theorem coverReflection_mul_coverRotation_mul_coverReflection (ζ : rootsOfUnity m F) :
    coverReflection hgen hy hS hR hnegR * (coverRotation hgen hy hS hR hnegR ζ).restrictScalars F *
        coverReflection hgen hy hS hR hnegR =
      (coverRotation hgen hy hS hR hnegR ζ⁻¹).restrictScalars F := by
  have := neZero_of_pow_eq_coverFunction hy hS hR hnegR
  simp only [coverReflection, coverRotation, MonoidHom.comp_apply,
    map_inv (restrictRootsOfUnity (algebraMap F W.FunctionField) m)]
  refine kummerReflection_mul_kummerRotation_mul_kummerReflection hy hgen _ _ _
    W.negFunctionFieldEquiv_apply_apply _ ?_
  rw [restrictRootsOfUnity_coe_apply]
  exact AlgEquiv.commutes _ _

end Reflection

end WeierstrassCurve.Affine
