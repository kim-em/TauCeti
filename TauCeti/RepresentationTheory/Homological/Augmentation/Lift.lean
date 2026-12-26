/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A homomorphism to an algebra, restricted to the augmentation ideal

Let $`G` be a monoid, $`k` a commutative ring, $`R` a $`k`-algebra and $`u : G \to R` a
homomorphism, extended to the $`k`-algebra map $`u : k[G] \to R` ({name}`MonoidAlgebra.lift`). Its
restriction to the augmentation ideal $`I \subseteq k[G]`
({forward}`TauCeti.AugmentationIdeal.lift`) has kernel $`I \cap \ker u` and sends
$`\sum_g \theta_g ([g] - 1)` to $`\sum_g \theta_g (u(g) - 1)`; as the $`[g] - 1` span $`I`, its
range is the span $`\mathfrak{M}` of the elements $`u(g) - 1`, and $`u` induces a $`k`-linear
isomorphism $`I / (I \cap \ker u) \simeq \mathfrak{M}`. For a family of representations $`u_x`, take
$`R = \prod_x M_n(k)` and $`u = (u_x)_x`: then $`\ker u` is the set of elements killed by every
$`u_x`, and $`\mathfrak{M}` is the span of the families $`(u_x(g) - 1)_x`.

## Main definitions

* {forward}`TauCeti.AugmentationIdeal.lift`: the restriction $`I \to R` of the algebra map of $`u`.
* {forward}`TauCeti.AugmentationIdeal.quotKerLiftEquiv`: the $`k`-linear isomorphism
  $`I / (I \cap \ker u) \simeq \mathfrak{M}`.

## Main results

* {forward}`TauCeti.AugmentationIdeal.mem_ker_lift_iff`: the kernel of the restriction is
  $`I \cap \ker u`.
* {forward}`TauCeti.AugmentationIdeal.lift_linearCombination_singleSub`: the restriction sends
  $`\sum_g \theta_g ([g] - 1)` to $`\sum_g \theta_g (u(g) - 1)`.
* {forward}`TauCeti.AugmentationIdeal.range_lift`: its range is the span of the $`u(g) - 1`.
-/

public section

open Rep

universe u

namespace TauCeti.AugmentationIdeal

section Semiring

variable (k : Type u) {G : Type u} [CommRing k] [Monoid G] {R : Type*} [Semiring R] [Algebra k R]

/-- The restriction to the augmentation ideal $`I_G` of the {lean}`k`-algebra map $`k[G] \to R` that
extends a homomorphism {lean}`u : G →* R`, as a {lean}`k`-linear map $`I_G \to R`. -/
noncomputable def lift (u : G →* R) : augmentationIdeal k G →ₗ[k] R :=
  (MonoidAlgebra.lift k R G u).toLinearMap ∘ₗ (augmentationι k G).hom.toLinearMap

variable {k}

/-- {lean}`TauCeti.AugmentationIdeal.lift k u` is the algebra map of {lean}`u` on the image in
$`k[G]`. -/
theorem lift_apply (u : G →* R) (y : augmentationIdeal k G) :
    lift k u y = MonoidAlgebra.lift k R G u ((augmentationι k G).hom y) :=
  (rfl)

/-- The kernel of {lean}`TauCeti.AugmentationIdeal.lift k u` is $`I_G \cap \ker u`: an element of
$`I_G` lies in it exactly when its image in $`k[G]` is killed by the algebra map of {lean}`u`. -/
theorem mem_ker_lift_iff (u : G →* R) {y : augmentationIdeal k G} :
    y ∈ LinearMap.ker (lift k u) ↔
      (augmentationι k G).hom y ∈
        RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R) := by
  rw [LinearMap.mem_ker, RingHom.mem_ker, RingHom.coe_coe, lift_apply]

end Semiring

section Ring

variable {k G : Type u} [CommRing k] [Monoid G] {R : Type*} [Ring R] [Algebra k R]

/-- {lean}`TauCeti.AugmentationIdeal.lift k u` sends $`a[g] - a[1]` to {lean}`a • (u g - 1)`. -/
@[simp]
theorem lift_singleSub (u : G →* R) (a : k) (g : G) :
    lift k u (singleSub k G a g) = a • (u g - 1) := by
  rw [lift_apply, ι_singleSub]
  simp [smul_sub]

/-- {lean}`TauCeti.AugmentationIdeal.lift k u` sends $`\sum_g \theta_g ([g] - 1)` to
$`\sum_g \theta_g (u(g) - 1)`. -/
theorem lift_linearCombination_singleSub (u : G →* R) (θ : G →₀ k) :
    lift k u (Finsupp.linearCombination k (singleSub k G 1) θ) =
      Finsupp.linearCombination k (fun g ↦ u g - 1) θ := by
  simpa [Function.comp_def] using
    Finsupp.apply_linearCombination k (lift k u) (singleSub k G 1) θ

/-- The range of {lean}`TauCeti.AugmentationIdeal.lift k u` is the span of the elements $`u(g) - 1`.
-/
theorem range_lift (u : G →* R) :
    LinearMap.range (lift k u) = Submodule.span k (Set.range fun g ↦ u g - 1) := by
  rw [LinearMap.range_eq_map, ← span_range_singleSub_one_eq_top, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

/-- *$`I_G / (I_G \cap \ker u)` is the span of the $`u(g) - 1`.* The algebra map of {lean}`u`
induces a {lean}`k`-linear isomorphism from the quotient of the augmentation ideal by the kernel of
{lean}`TauCeti.AugmentationIdeal.lift k u` onto the span of the elements $`u(g) - 1`. -/
noncomputable def quotKerLiftEquiv (u : G →* R) :
    (augmentationIdeal k G ⧸ LinearMap.ker (lift k u)) ≃ₗ[k]
      Submodule.span k (Set.range fun g ↦ u g - 1) :=
  (lift k u).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_lift u))

/-- The isomorphism {lean}`TauCeti.AugmentationIdeal.quotKerLiftEquiv (k := k) u` sends the class of
{lean}`y` to $`u(y)`. -/
@[simp]
theorem coe_quotKerLiftEquiv_mk (u : G →* R) (y : augmentationIdeal k G) :
    (quotKerLiftEquiv u (Submodule.Quotient.mk y) : R) = lift k u y := by
  simp [quotKerLiftEquiv, LinearMap.quotKerEquivRange_apply_mk, LinearEquiv.coe_ofEq_apply]

end Ring

end TauCeti.AugmentationIdeal
