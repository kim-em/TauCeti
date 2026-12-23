/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.AlgebraicGeometry.Sites.Etale.Opens
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison morphism from Nisnevich sheaves to Zariski sheaves

Let $`X` be a scheme. The functor
{forward_lean (ns := AlgebraicGeometry)}`(Scheme.opensToEtale X :
CategoryTheory.Functor (Scheme.Opens X) (Scheme.Etale X))`,
viewing an open subscheme as an étale $`X`-scheme, is right adjoint to the image functor
{forward_lean}`AlgebraicGeometry.Scheme.etaleToOpens X`, so it is representably flat, and it sends
Zariski coverings to Nisnevich coverings, so it is continuous from the Zariski topology to the small
Nisnevich topology. This defines the comparison morphism of topoi
$`\operatorname{Sh}(X_{\mathrm{Nis}}) \to \operatorname{Sh}(X_{\mathrm{Zar}})` through its two
functors:

* its direct image {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiPushforward` of $`X` and
  $`A`, which restricts a Nisnevich sheaf to the open subschemes of $`X`;
* its inverse image {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiPullback` of $`X` and $`A`,
  which sends a Zariski sheaf $`F` to the Nisnevich sheafification of the presheaf
  $`V \mapsto F(\text{image of } V)`, and is left adjoint to the direct image
  ({forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiAdjunction`).

On presheaves, precomposition with {forward_lean (ns := AlgebraicGeometry.Scheme)}`etaleToOpens X`
is left adjoint to restriction along
{forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X`, because
{forward_lean (ns := AlgebraicGeometry.Scheme)}`etaleToOpens X ⊣ opensToEtale X`. Precomposition
preserves all limits, so the inverse image preserves finite limits, that is, it is exact, whenever
$`A` has finite limits and Nisnevich sheafification preserves them (an instance of
{name}`CategoryTheory.HasSheafify` for the small Nisnevich topology of $`X` and $`A`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.coverPreserving_opensToEtale`:
  {forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X` sends Zariski coverings to
  Nisnevich coverings.
* {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiPushforward`: Nisnevich sheaves as Zariski
  sheaves.
* {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiPullback`: the inverse image of Zariski
  sheaves.
* {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiAdjunction`: the inverse image is left
  adjoint to the direct image.
* {forward}`AlgebraicGeometry.Scheme.nisnevichToZariskiPullbackIso`: the inverse image agrees with
  the general pullback {name (full := CategoryTheory.Functor.sheafPullback)}`Functor.sheafPullback`
  along {forward_lean (ns := AlgebraicGeometry.Scheme)}`opensToEtale X`.

## References

* The Stacks Project, Chapter _Étale Cohomology_, Section _Comparing topologies_.
* F. Morel, V. Voevodsky, _A¹-homotopy theory of schemes_, Publ. Math. IHÉS 90 (1999), §3.1.
-/

public section

universe v' u u'

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The functor {lean}`opensToEtale X` sends Zariski coverings to Nisnevich coverings. -/
theorem coverPreserving_opensToEtale :
    CoverPreserving (Opens.grothendieckTopology X) (smallNisnevichTopology X) (opensToEtale X)
    where
  cover_preserve {U R} hR := by
    let ι := {p : Σ V : X.Opens, V ⟶ U // R p.snd}
    refine GrothendieckTopology.superset_covering _ (S := Sieve.ofArrows
      (fun i : ι ↦ (opensToEtale X).obj i.val.fst) (fun i ↦ (opensToEtale X).map i.val.snd)) ?_ ?_
    · rintro _ _ ⟨_, _, _, ⟨i⟩, rfl⟩
      exact Sieve.downward_closed _ (Sieve.image_mem_functorPushforward _ _ i.property) _
    · rw [ofArrows_mem_smallNisnevichTopology_iff]
      refine isNisnevichCovering_of_zariski ?_
      rw [AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff]
      -- `((opensToEtale X).obj U).left` is `U` by definition, and its morphisms are the inclusions
      -- `X.homOfLE`. The `simps` lemmas for `opensToEtale` do not help here: rewriting with them
      -- leaves terms that are not type-correct at instance transparency.
      refine ⟨fun x ↦ ?_, fun i ↦ inferInstanceAs (IsOpenImmersion (X.homOfLE i.val.snd.le))⟩
      obtain ⟨V, f, hf, hx⟩ := hR x.val x.property
      exact ⟨⟨⟨V, f⟩, hf⟩, ⟨x.val, hx⟩, Subtype.ext (X.homOfLE_apply f.le ⟨x.val, hx⟩)⟩

instance isContinuous_opensToEtale :
    (opensToEtale X).IsContinuous (Opens.grothendieckTopology X) (smallNisnevichTopology X) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_opensToEtale X)

variable (A : Type u') [Category.{v'} A]

/-- The direct image of the comparison morphism of topoi
$`\operatorname{Sh}(X_{\mathrm{Nis}}) \to \operatorname{Sh}(X_{\mathrm{Zar}})`: the restriction of a
Nisnevich sheaf on {lean}`X` to the open subschemes of {lean}`X`. -/
noncomputable abbrev nisnevichToZariskiPushforward :
    Sheaf (smallNisnevichTopology X) A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  (opensToEtale X).sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    (smallNisnevichTopology X)

section

variable [HasWeakSheafify (smallNisnevichTopology X) A]

/-- The inverse image of the comparison morphism of topoi
$`\operatorname{Sh}(X_{\mathrm{Nis}}) \to \operatorname{Sh}(X_{\mathrm{Zar}})`: the Nisnevich
sheafification of the presheaf $`V \mapsto F(\text{image of } V)` on étale {lean}`X`-schemes. -/
noncomputable abbrev nisnevichToZariskiPullback :
    Sheaf (Opens.grothendieckTopology X) A ⥤ Sheaf (smallNisnevichTopology X) A :=
  sheafToPresheaf (Opens.grothendieckTopology X) A ⋙
    (Functor.whiskeringLeft _ _ A).obj (etaleToOpens X).op ⋙
      presheafToSheaf (smallNisnevichTopology X) A

/-- The inverse image of the comparison morphism
$`\operatorname{Sh}(X_{\mathrm{Nis}}) \to \operatorname{Sh}(X_{\mathrm{Zar}})` is left adjoint to
its direct image. -/
noncomputable def nisnevichToZariskiAdjunction :
    nisnevichToZariskiPullback X A ⊣ nisnevichToZariskiPushforward X A :=
  (((etaleToOpensAdjunction X).op.whiskerLeft A).comp
      (sheafificationAdjunction (smallNisnevichTopology X) A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ A) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

noncomputable instance isLeftAdjoint_nisnevichToZariskiPullback :
    (nisnevichToZariskiPullback X A).IsLeftAdjoint :=
  (nisnevichToZariskiAdjunction X A).isLeftAdjoint

noncomputable instance isRightAdjoint_nisnevichToZariskiPushforward :
    (nisnevichToZariskiPushforward X A).IsRightAdjoint :=
  (nisnevichToZariskiAdjunction X A).isRightAdjoint

/-- The inverse image {lean}`nisnevichToZariskiPullback X A` is the general pullback of sheaves
along the continuous functor {lean}`opensToEtale X`. -/
noncomputable def nisnevichToZariskiPullbackIso :
    (opensToEtale X).sheafPullback A (Opens.grothendieckTopology X) (smallNisnevichTopology X) ≅
      nisnevichToZariskiPullback X A :=
  ((opensToEtale X).sheafAdjunctionContinuous A _ _).leftAdjointUniq
    (nisnevichToZariskiAdjunction X A)

end

/- The inverse image of `Sh(X_Nis) → Sh(X_Zar)` is exact when `A` has finite limits and
Nisnevich sheafification preserves them. -/
example [HasFiniteLimits A] [HasSheafify (smallNisnevichTopology X) A] :
    PreservesFiniteLimits (nisnevichToZariskiPullback X A) :=
  inferInstance

end AlgebraicGeometry.Scheme
