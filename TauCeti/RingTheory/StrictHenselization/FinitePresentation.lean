/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.FinitePresentation
public import TauCeti.RingTheory.StrictHenselization.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms of finitely presented algebras over pointed étale neighbourhoods

The colimit $`\operatorname{algebra}(R, \Omega)` of the pointed étale neighbourhoods of
$`R \to \Omega` is a small filtered colimit of $`R`-algebras. So an isomorphism between the base
changes to $`\operatorname{algebra}(R, \Omega)` of two finitely presented $`R`-algebras $`S` and
$`T` is already defined over some pointed étale neighbourhood
({name}`CategoryTheory.Limits.IsColimit.exists_algEquiv_tensorProduct`). For a local ring $`R` and a
separable closure $`\Omega` of its residue field, this is the step that spreads a decomposition over
the strict henselization $`R^{sh}` to an étale neighbourhood of the closed point.

## Main results

* {forward}`AlgEquiv.exists_neighbourhood_tensorProduct`: an
  $`\operatorname{algebra}(R, \Omega)`-algebra isomorphism
  $`\operatorname{algebra}(R, \Omega) \otimes_{R} S \simeq \operatorname{algebra}(R, \Omega) \otimes_{R} T`
  is the base change of an isomorphism over a pointed étale neighbourhood.

## References

* [Stacks Project, Lemma 10.127.8](https://stacks.math.columbia.edu/tag/05N9).
* [Stacks Project, Tag 04GW](https://stacks.math.columbia.edu/tag/04GW), the description of the
  strict henselization as a colimit of étale neighbourhoods.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace TauCeti.StrictHenselization

variable {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- An {lean}`algebra R Ω`-algebra isomorphism {lean}`algebra R Ω ⊗[R] S ≃ algebra R Ω ⊗[R] T`
between base changes of finitely presented {lean}`R`-algebras is the base change of a $`B`-algebra
isomorphism $`B \otimes_{R} S \simeq B \otimes_{R} T` over some pointed étale neighbourhood $`B`:
the two agree on {lean}`S`. -/
theorem _root_.AlgEquiv.exists_neighbourhood_tensorProduct {S T : Type u} [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [CommRing T] [Algebra R T] [Algebra.FinitePresentation R T]
    (e : algebra R Ω ⊗[R] S ≃ₐ[algebra R Ω] algebra R Ω ⊗[R] T) :
    ∃ (B : Neighbourhood R Ω) (e' : B.obj.left ⊗[R] S ≃ₐ[B.obj.left] B.obj.left ⊗[R] T),
      ∀ s : S, Algebra.TensorProduct.map (stage R Ω B) (AlgHom.id R T) (e' (1 ⊗ₜ s)) =
        e (1 ⊗ₜ s) := by
  have : IsFiltered (SmallModel.{u} (Neighbourhood R Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel.{u} (Neighbourhood R Ω))
  -- The small-model colimit cocone, with apex `algebra R Ω`.
  let c := (colimit.cocone (diagram R Ω)).extend (algebraIsoColimitDiagram R Ω).inv
  have hc : IsColimit c := (colimit.isColimit _).extendIso _
  obtain ⟨j, e', he'⟩ := hc.exists_algEquiv_tensorProduct e
  refine ⟨(equivSmallModel.{u} (Neighbourhood R Ω)).inverse.obj j, e', fun s ↦ ?_⟩
  -- The leg of `c` at `j` is the colimit leg followed by the comparison with `algebra R Ω`.
  rw [← he' s, ← algebraIsoColimitDiagram_inv_comp_ι]
  simp only [c, Cocone.extend_ι, NatTrans.comp_app, Functor.const_map_app, colimit.cocone_ι,
    CommAlgCat.hom_comp]

end TauCeti.StrictHenselization
