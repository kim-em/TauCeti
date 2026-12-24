/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Cotangent
import scripts.DocRoles

set_option doc.verso true

/-!
# The cotangent relation of the covering $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}`

For a positive period $`p`, such as $`p = 2\pi`, the quotient map $`\pi` from $`\mathbb{R}` to
{name}`AddCircle` $`p` is a smooth covering map with derivative the identity of $`\mathbb{R}` in the
charts of {name}`AddCircle` $`p` ({name}`AddCircle.mfderiv_coe`). Its cotangent relation
({name}`TauCeti.CotangentBundle.cotangentRel`) relates a covector $`(t, a)` of $`\mathbb{R}` to a
covector $`(\theta, b)` of the circle exactly when $`\theta = [t]` and $`a = b`
({forward}`AddCircle.cotangentRel_coe_iff`).

Since $`\pi` is a local diffeomorphism, this relation is the graph of its cotangent map
$`(t, a) \mapsto ([t], a)` ({forward}`AddCircle.cotangent_coe_apply`), which is a surjective local
diffeomorphism and a local symplectomorphism for the canonical forms
({name}`IsLocalDiffeomorph.isLocalDiffeomorph_cotangent`,
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift")}`IsLocalDiffeomorph.mpullback_cotangent_symplecticForm`).
It has no global inverse: it is not injective ({forward}`AddCircle.not_injective_cotangent_coe`),
and the transposed relation is the graph of no map, since a covector of the circle is related to the
covectors at all the lifts $`t + kp` of its base point
({forward}`AddCircle.not_exists_forall_cotangentRel_coe_iff`). Thus the cotangent relation of a
covering is locally, but not globally, invertible.

## Main results

* {forward}`AddCircle.cotangentRel_coe_iff`: the cotangent relation of
  $`\mathbb{R} \to \operatorname{AddCircle}(p)`.
* {forward}`AddCircle.cotangent_coe_apply`: its cotangent map is $`(t, a) \mapsto ([t], a)`.
* {forward}`AddCircle.cotangent_coe_surjective`, {forward}`AddCircle.not_injective_cotangent_coe`:
  the cotangent map is surjective and not injective.
* {forward}`AddCircle.not_exists_forall_cotangentRel_coe_iff`: the transposed relation is not the
  graph of a map.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapters 4 and 11.
-/

public section

open Bundle Function TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- *The cotangent relation of $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}`.* A covector $`a` at
$`t \in \mathbb{R}` is related to a covector $`b` at $`\theta` in {lean}`AddCircle p` exactly when
$`\theta` is the class of $`t` and $`a = b`, both read as linear forms on $`\mathbb{R}`. -/
theorem cotangentRel_coe_iff (z : CotangentBundle 𝓘(ℝ) ℝ)
    (w : CotangentBundle 𝓘(ℝ) (AddCircle p)) :
    cotangentRel 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) z w ↔
      (z.proj : AddCircle p) = w.proj ∧ z.snd = w.snd := by
  rw [cotangentRel_iff, mfderiv_coe]
  -- Composing with the identity of `ℝ` does not change the covector `w.2`, whose domain is the
  -- tangent line of the circle, only definitionally `ℝ`.
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v,
      fun h ↦ ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v⟩

/-- The cotangent map of $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}` sends a covector $`a` at $`t` to
the same linear form $`a` at the class of $`t`. -/
@[simp]
theorem cotangent_coe_apply (z : CotangentBundle 𝓘(ℝ) ℝ) :
    (isLocalDiffeomorph_coe p ∞).cotangent z = TotalSpace.mk' (ℝ →L[ℝ] ℝ)
      (E := fun θ : AddCircle p ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) (z.proj : AddCircle p) z.snd :=
  ((cotangentRel_iff_of_isLocalDiffeomorph _ z _).1 ((cotangentRel_coe_iff z _).2 ⟨rfl, rfl⟩))

/-- The cotangent map of $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}` is surjective. -/
theorem cotangent_coe_surjective : Surjective (isLocalDiffeomorph_coe p ∞).cotangent :=
  (isLocalDiffeomorph_coe p ∞).cotangent_surjective_iff.2
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples p))

/-- The cotangent map of $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}` is not injective: it identifies
a covector at $`t` with the same covector at $`t + p`. -/
theorem not_injective_cotangent_coe : ¬ Injective (isLocalDiffeomorph_coe p ∞).cotangent :=
  fun h ↦ (Fact.out : 0 < p).ne'
    ((isLocalDiffeomorph_coe p ∞).cotangent_injective_iff.1 h (by simp))

/-- *The transposed cotangent relation of $`\mathbb{R} \to \mathbb{R} / p\mathbb{Z}` is not the
graph of a map.* No map $`g` from covectors of the circle to covectors of $`\mathbb{R}` has the
cotangent relation as its transposed graph: the zero covector at $`0` of the circle is related to
the zero covectors at $`0` and at {lean}`p`. -/
theorem not_exists_forall_cotangentRel_coe_iff :
    ¬ ∃ g : CotangentBundle 𝓘(ℝ) (AddCircle p) → CotangentBundle 𝓘(ℝ) ℝ,
      ∀ z w, cotangentRel 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) z w ↔ z = g w := by
  rintro ⟨g, hg⟩
  let w := zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle p ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) 0
  have h (t : ℝ) (ht : (t : AddCircle p) = 0) :
      zeroSection (ℝ →L[ℝ] ℝ) (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ) t = g w :=
    (hg _ w).1 ((cotangentRel_coe_iff _ w).2 ⟨ht, rfl⟩)
  have h0 := congrArg TotalSpace.proj ((h 0 (by simp)).trans (h p (by simp)).symm)
  simp only [zeroSection_proj] at h0
  exact (Fact.out : 0 < p).ne h0

end AddCircle
