/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Basic
public import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum is unchanged by completion

For a Huber ring $`A` with a compatible uniform structure and any subring $`A^+ \subseteq A`,
pullback along the completion map $`\iota : A \to \hat{A}` is a homeomorphism

```
Spa (Â, Â⁺) ≃ₜ Spa (A, A⁺),
```

where $`\hat{A}^+`, defined as {name}`TauCeti.Huber.completionPlus` of $`A^+`, is the closure in
{forward_lean}`Â` of the image of $`A^+`.

This is Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), *Proposition 7.48*. The two halves are already
available and this file only assembles them: pullback along a dense map is inducing
({name}`TauCeti.ValuationSpectrum.isInducing_spaComap_of_denseRange`), and pullback along the
completion map is surjective
({name (full := TauCeti.ValuationSpectrum.spaComap_coeRingHom_surjective)}`spaComap_coeRingHom_surjective`).
Since $`\operatorname{spa}(A^+)` is T0, inducing upgrades to an embedding, and an embedding onto
everything is a homeomorphism.

The statement here is more general than Wedhorn's, which is for an affinoid ring: no Huber,
Hausdorff or completeness hypothesis is imposed on $`A^+`, and $`A^+` need not be a ring of integral
elements. Lemma 7.47 enters only as the justification for taking $`\hat{A}^+` to be the closure of
the image — when $`A^+` is a ring of integral elements, so is $`\hat{A}^+`, by
{name}`TauCeti.Huber.IsRingOfIntegralElements.completion`.

Wedhorn's Proposition 7.48 also asserts that the homeomorphism matches rational subsets. That clause
is proved in {module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.RationalSubset`.
One direction is available for any dense map, as
{name}`TauCeti.ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`;
the other rests on {name}`TauCeti.Huber.isOpen_map_coeRingHom`, that the image of an open ideal of
$`A` generates an open ideal of {forward_lean}`Â`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.spaCompletionHomeomorph`: the adic spectrum is unchanged by
  completion.
* {forward}`TauCeti.ValuationSpectrum.spaCompletionHomeomorph_apply` and
  {forward}`TauCeti.ValuationSpectrum.coe_spaCompletionHomeomorph`: the homeomorphism is pullback
  along the completion map, pointwise and as an equality of functions.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 7.48 and Lemma
  7.47.

-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber UniformSpace

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

variable [IsHuberRing A]

/-- *Wedhorn Proposition 7.48.* Pullback along the completion map is a homeomorphism from
$`\operatorname{Spa}(\hat{A}, \hat{A}^+)` onto $`\operatorname{Spa}(A, A^+)`, where $`\hat{A}^+` is
the closure of the image of $`A^+`. -/
noncomputable def spaCompletionHomeomorph (Aplus : Subring A) :
    spa (completionPlus Aplus) ≃ₜ spa Aplus :=
  (isInducing_spaComap_of_denseRange Completion.continuous_coeRingHom Completion.denseRange_coe
      Aplus (completionPlus Aplus) fun _ ha ↦ map_mem_completionPlus ha).isEmbedding
    |>.toHomeomorphOfSurjective <| by
      -- `spaComap_coeRingHom_surjective` spells `Â⁺` out as a closure. The domain `spa Â⁺` depends
      -- on `Â⁺`, so `completionPlus_def` is applied by substitution rather than by rewriting.
      suffices ∀ (B : Subring (Completion A)) (hB : ∀ a ∈ Aplus, Completion.coeRingHom a ∈ B),
          B = (Aplus.map Completion.coeRingHom).topologicalClosure →
            Function.Surjective
              (spaComap Completion.coeRingHom Completion.continuous_coeRingHom Aplus B hB) from
        this _ _ (completionPlus_def Aplus)
      rintro _ _ rfl
      exact spaComap_coeRingHom_surjective Aplus

/-- The completion homeomorphism is pullback along the completion map. -/
@[simp]
theorem spaCompletionHomeomorph_apply (Aplus : Subring A) (v : spa (completionPlus Aplus)) :
    spaCompletionHomeomorph Aplus v =
      spaComap Completion.coeRingHom Completion.continuous_coeRingHom Aplus (completionPlus Aplus)
        (fun _ ha ↦ map_mem_completionPlus ha) v :=
  Topology.IsEmbedding.toHomeomorphOfSurjective_apply _ _ v

/-- The completion homeomorphism, as a function, is pullback along the completion map. This is the
functional companion of the pointwise {name}`spaCompletionHomeomorph_apply`, in the form that
rewrites under {name}`Set.preimage` and {name}`Set.image`. -/
@[simp]
theorem coe_spaCompletionHomeomorph (Aplus : Subring A) :
    ⇑(spaCompletionHomeomorph Aplus) =
      spaComap Completion.coeRingHom Completion.continuous_coeRingHom Aplus
        (completionPlus Aplus) fun _ ha ↦ map_mem_completionPlus ha :=
  funext (spaCompletionHomeomorph_apply Aplus)

end TauCeti.ValuationSpectrum

end
