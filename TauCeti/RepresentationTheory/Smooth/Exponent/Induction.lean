/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Induction.Coinvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison between exponents and maps into smooth parabolic induction

Let $`G` be a topological group with separately continuous multiplication, $`B \le G` a subgroup,
$`N \trianglelefteq B` a normal subgroup, $`C \le G` a compact subgroup of invertible pro-order
($`\operatorname{HasUnitProOrder}(A, C)`), and $`T` a submonoid of $`G` with a homomorphism $`\iota`
from $`T` to $`B / N` whose image generates $`B / N`. Let $`H_1 \trianglelefteq B / N` be a compact
normal subgroup of invertible pro-order.

For a smooth representation $`X` of $`G` whose $`C`-invariants map via $`pr_N` isomorphically onto
the $`H_1`-invariants of the $`N`-coinvariants $`(X|_B)_N` while intertwining $`U_t` with
$`\rho_N(\iota(t))`, and a smooth representation $`Z` of $`B / N` on which $`B / N` acts by a
character $`\xi` from $`B / N` to $`A` trivial on $`H_1`, composing Frobenius reciprocity through
coinvariants ({name}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv`) with the Jacquet-exponent
comparison ({name}`Representation.exponentEquiv`) yields a bijection

```
(X ⟶ Ind_B^G (Inf_{B ⧸ N}^B Z)) ≃ {ℓ : X.obj →ₗ[A] Z.obj // IsExponent X.obj.ρ C hC T (ξ.comp ι) ℓ}
```

sending a $`G`-equivariant map $`\Upsilon` to the exponent $`x \mapsto \Upsilon(e_C(x))(1)`. On
$`C`-invariant vectors this simplifies to $`x \mapsto (\Upsilon x) 1`. In particular, $`X` admits a
nonzero exponent for $`\xi \circ \iota` if and only if it admits a nonzero $`G`-equivariant map into
$`\operatorname{Ind}_B^G(\operatorname{Inf}_{B / N}^B Z)`.

## Main definitions

* {forward}`TauCeti.SmoothRep.indHomEquivExponent`: the bijection
  $`\Upsilon \mapsto (x \mapsto \Upsilon(e_C(x))(1))` from $`G`-equivariant maps
  $`X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf} Z)` onto exponents of $`X` for
  $`(C, T, \xi \circ \iota)`.

## Main results

* {forward}`TauCeti.SmoothRep.indHomEquivExponent_apply_val_apply`: explicit evaluation formula
  $`\operatorname{indHomEquivExponent}(\ldots, \Upsilon)(x) = \Upsilon(e_C(x))(1)`.
* {forward}`TauCeti.SmoothRep.indHomEquivExponent_apply_val_apply_of_mem_invariants`: on
  $`C`-invariant vectors $`x \in X^C`,
  $`\operatorname{indHomEquivExponent}(\ldots, \Upsilon)(x) = \Upsilon(x)(1)`.
* {forward}`TauCeti.SmoothRep.indHomEquivExponent_symm_apply_hom_hom_apply_val_val`: explicit
  evaluation formula for the inverse $`\operatorname{indHomEquivExponent}(\ldots)^{-1}(\ell)`.
* {forward}`TauCeti.SmoothRep.indHomEquivExponent_zero`,
  {forward}`TauCeti.SmoothRep.indHomEquivExponent_eq_zero_iff`:
  {forward (full := TauCeti.SmoothRep.indHomEquivExponent)}`indHomEquivExponent` sends $`0` to $`0`
  and reflects vanishing.
* {forward}`TauCeti.SmoothRep.exists_ne_zero_isExponent_iff_exists_ne_zero_indHom`: existence of a
  nonzero exponent for $`\xi \circ \iota` is equivalent to existence of a nonzero $`G`-equivariant
  map $`X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf} Z)`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups. I. The spherical function_,
  Compositio Math. *40* (1980), Propositions 2.4 and 2.5, pp. 395–396.
* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995), §3.2.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v w

section PrincipalSeries

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {B : Subgroup G} (N : Subgroup B) [N.Normal]
  [SeparatelyContinuousMul (B ⧸ N)]
  {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ι : T →* B ⧸ N}
  {H₁ : Subgroup (B ⧸ N)} [H₁.Normal] [CompactSpace H₁]
  [IsSmooth ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ]

/-- *Principal-series comparison for exponents.* Composing Frobenius reciprocity through
coinvariants ({name}`quotientToCoinvariantsIndHomEquiv`) with {name}`Representation.exponentEquiv`
gives a bijection from {lean}`G`-equivariant maps
$`\Upsilon : X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf}_{B / N}^B Z)` onto
exponents of {lean}`X` for $`(C, T, \xi \circ \iota)`, sending $`\Upsilon` to
$`x \mapsto \Upsilon(e_C(x))(1)`. -/
noncomputable def indHomEquivExponent (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1) :
    (X ⟶ (indFunctor A B).obj
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) ≃
      {ℓ : X.obj →ₗ[A] Z.obj // IsExponent X.obj.ρ C hC T (ξ.comp ι) ℓ} :=
  ((quotientToCoinvariantsIndHomEquiv N).symm.trans
    { toFun := fun f ↦ ⟨f.hom.toLinearMap, fun h u ↦
        (congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' h)) u).trans (hZ h (f.hom u))⟩
      invFun := fun ℓ ↦ Rep.ofHom
        ⟨ℓ.val, fun h ↦ LinearMap.ext fun u ↦ (ℓ.property h u).trans (hZ h (ℓ.val u)).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).trans
    (Representation.exponentEquiv hH₁ (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype))
      e he hpr hgen ξ hξ)

/-- Evaluation formula for {name}`indHomEquivExponent`: {lean}`Υ` maps to
$`x \mapsto \Upsilon(e_C(x))(1)`. -/
@[simp]
theorem indHomEquivExponent_apply_val_apply (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1)
    (Υ : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) (x : X.obj) :
    (indHomEquivExponent N hH₁ e he hpr hgen ξ hZ hξ Υ).val x =
      (Υ.hom.hom (smoothAverage (X.obj.ρ.comp C.subtype) hC x)).val.val 1 := by
  simp only [indHomEquivExponent, Equiv.trans_apply, exponentEquiv_apply_val,
    LinearMap.comp_apply, Equiv.coe_fn_mk]
  exact quotientToCoinvariantsIndHomEquiv_symm_apply_hom_mk N Υ
    (smoothAverage (X.obj.ρ.comp C.subtype) hC x)

/-- On {lean}`C`-invariant vectors $`x \in X^C`, the exponent attached to {lean}`Υ` evaluates as
$`(\Upsilon x) 1`. -/
theorem indHomEquivExponent_apply_val_apply_of_mem_invariants (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1)
    (Υ : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z))
    {x : X.obj} (hx : x ∈ invariants (X.obj.ρ.comp C.subtype)) :
    (indHomEquivExponent N hH₁ e he hpr hgen ξ hZ hξ Υ).val x = (Υ.hom.hom x).val.val 1 :=
  (indHomEquivExponent_apply_val_apply N hH₁ e he hpr hgen ξ hZ hξ Υ x).trans <|
    congrArg (fun v ↦ (Υ.hom.hom v).val.val 1)
      (smoothAverage_apply_of_mem_invariants (X.obj.ρ.comp C.subtype) hC hx)

/-- Evaluation formula for the inverse $`\operatorname{indHomEquivExponent}(\ldots)^{-1}`: an
exponent {lean}`ℓ` maps to
$`x \mapsto (g \mapsto \ell(e^{-1}(e_{H_1}(\operatorname{pr}_N(X(g)(x))))))`. -/
@[simp]
theorem indHomEquivExponent_symm_apply_hom_hom_apply_val_val (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1)
    (ℓ : {ℓ : X.obj →ₗ[A] Z.obj // IsExponent X.obj.ρ C hC T (ξ.comp ι) ℓ})
    (x : X.obj) (g : G) :
    (((indHomEquivExponent N hH₁ e he hpr hgen ξ hZ hξ).symm ℓ).hom.hom x).val.val g =
      ℓ.val (e.symm ((isProj_smoothAverage
          (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype) hH₁).codRestrict
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)))) := by
  simp only [indHomEquivExponent, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.coe_fn_symm_mk]
  rw [quotientToCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val]
  exact exponentEquiv_symm_apply_val_apply hH₁
    (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype)) e he hpr hgen ξ hξ ℓ
    (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x))

/-- {name}`indHomEquivExponent` sends the zero morphism to the zero exponent. -/
@[simp]
theorem indHomEquivExponent_zero (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1) :
    (indHomEquivExponent N hH₁ e he hpr hgen ξ hZ hξ 0).val = 0 := by
  ext x
  rw [indHomEquivExponent_apply_val_apply N hH₁ e he hpr hgen ξ hZ hξ 0 x]
  simp only [LinearMap.zero_apply]
  -- `0` in `SmoothRep A G` has underlying `Rep` hom `0` (via `ObjectProperty.FullSubcategory` and
  -- `Rep.Hom`), whose underlying linear map sends every vector to `0`.
  rfl

/-- The exponent attached to {lean}`Υ` vanishes if and only if $`\Upsilon = 0`. -/
@[simp]
theorem indHomEquivExponent_eq_zero_iff (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1)
    (Υ : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :
    (indHomEquivExponent N hH₁ e he hpr hgen ξ hZ hξ Υ).val = 0 ↔ Υ = 0 := by
  have hE0 := indHomEquivExponent_zero (X := X) (Z := Z) (hC := hC) (ι := ι) N hH₁ e he hpr hgen ξ
    hZ hξ
  constructor
  · intro h
    exact (indHomEquivExponent (X := X) (Z := Z) (hC := hC) (ι := ι) N hH₁ e he hpr hgen ξ hZ
      hξ).injective (Subtype.ext (h.trans hE0.symm))
  · rintro rfl
    exact hE0

/-- {lean}`X` admits a nonzero exponent for $`(C, T, \xi \circ \iota)` if and only if it admits a
nonzero {lean}`G`-equivariant map into $`\operatorname{Ind}_B^G(\operatorname{Inf}_{B / N}^B Z)`. -/
theorem exists_ne_zero_isExponent_iff_exists_ne_zero_indHom (hH₁ : TauCeti.HasUnitProOrder A H₁)
    (e : invariants (X.obj.ρ.comp C.subtype) ≃ₗ[A]
      invariants (((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ.comp H₁.subtype))
    (he : ∀ v : invariants (X.obj.ρ.comp C.subtype),
      (e v : (Rep.res B.subtype X.obj).quotientToCoinvariants N) =
        Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v.val)
    (hpr : ∀ (t : T) (v : X.obj), v ∈ invariants (X.obj.ρ.comp C.subtype) →
      Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ.uOperator C hC t v) =
        ((Rep.res B.subtype X.obj).quotientToCoinvariants N).ρ (ι t)
          (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) v))
    (hgen : Subgroup.closure (Set.range ι) = ⊤) (ξ : B ⧸ N →* A)
    (hZ : ∀ (h : B ⧸ N) (z : Z.obj), Z.obj.ρ h z = ξ h • z) (hξ : ∀ h ∈ H₁, ξ h = 1) :
    (∃ ℓ : X.obj →ₗ[A] Z.obj, ℓ ≠ 0 ∧ IsExponent X.obj.ρ C hC T (ξ.comp ι) ℓ) ↔
      ∃ Υ : X ⟶ (indFunctor A B).obj
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z), Υ ≠ 0 := by
  let E := indHomEquivExponent (X := X) (Z := Z) (hC := hC) (ι := ι) N hH₁ e he hpr hgen ξ hZ hξ
  constructor
  · rintro ⟨ℓ, hℓ0, hℓ⟩
    refine ⟨E.symm ⟨ℓ, hℓ⟩, fun h0 ↦ hℓ0 ?_⟩
    exact (congrArg Subtype.val (E.apply_symm_apply ⟨ℓ, hℓ⟩)).symm.trans
      ((indHomEquivExponent_eq_zero_iff (X := X) (Z := Z) (hC := hC) (ι := ι) N hH₁ e he hpr hgen
        ξ hZ hξ (E.symm ⟨ℓ, hℓ⟩)).mpr h0)
  · rintro ⟨Υ, hΥ⟩
    exact ⟨(E Υ).val,
      (indHomEquivExponent_eq_zero_iff (X := X) (Z := Z) (hC := hC) (ι := ι) N hH₁ e he hpr hgen ξ
        hZ hξ Υ).not.mpr hΥ,
      (E Υ).property⟩

end PrincipalSeries

end TauCeti.SmoothRep
