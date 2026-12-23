/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality
public import TauCeti.AlgebraicGeometry.FiniteEtale.Map
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Adjunction.MapAut
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale fundamental groups of clopen subschemes

Let $`g : T \longrightarrow S` be a finite étale monomorphism of schemes, such as the inclusion of a
clopen subscheme, and let $`x` be a geometric point of $`T`. Composition with $`g` is a fully
faithful left adjoint of base change along $`g` ({name}`TauCeti.FiniteEtaleScheme.mapPullbackAdj`),
so precomposition with base change is an isomorphism of automorphism groups of fibre functors
({name}`CategoryTheory.Adjunction.mapAutWhiskeringLeftEquiv`). Hence the homomorphism of étale
fundamental groups $`\pi_1(T, x) \to \pi_1(S, x \gg g)` induced by $`g` is an isomorphism of
topological groups. No connectedness hypothesis is needed: the étale fundamental group
$`\operatorname{Aut}(\operatorname{fiber}(x))` and the homomorphism
{name (full := TauCeti.FiniteEtaleScheme.mapAutFiber)}`mapAutFiber` are defined for every scheme.

For a clopen $`U \subseteq S`, so that $`S = U \sqcup U^c`, the map of fundamental groups along the
inclusion of $`U` is an isomorphism: covers of $`S` restrict to covers of $`U`, and every cover of
$`U` extends by the empty cover of the complement.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.mapAutFiberEquivOfMono` applied to $`g` and $`h`: for a finite
  étale monomorphism $`g` and $`h : x \gg g = y`, the isomorphism of topological groups
  $`\pi_1(T, x) \simeq_{t*} \pi_1(S, y)` underlying $`\operatorname{mapAutFiber}(g, h)`.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.mapAutFiber_bijective_of_mono`:
  $`\operatorname{mapAutFiber}(g, h)` is bijective for a finite étale monomorphism $`g`.
* {forward}`TauCeti.FiniteEtaleScheme.mapAutFiber_ι_bijective_of_isClosed`:
  $`\operatorname{mapAutFiber}(\iota_U, \mathrm{rfl})` is bijective for a clopen $`U \subseteq S`.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §§4–7.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- *Étale fundamental groups along a finite étale monomorphism.* For a finite étale monomorphism
$`g : T \longrightarrow S`, such as the inclusion of a clopen subscheme, and $`h : x \gg g = y`, the
homomorphism $`\operatorname{mapAutFiber}(g, h) : \pi_1(T, x) \to \pi_1(S, y)` is an isomorphism of
topological groups. Its inverse precomposes with the extension functor {lean}`map g`. -/
noncomputable def mapAutFiberEquivOfMono (g : T ⟶ S) [IsFinite g] [Etale g] [Mono g]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ g = y) :
    Aut (fiber x) ≃ₜ* Aut (fiber y) where
  toFun := mapAutFiber g h
  invFun τ := ((mapPullbackAdj g).mapAutWhiskeringLeftEquiv (fiber x)).symm
    ((pullbackCompFiberIso g x ≪≫ eqToIso (congrArg fiber h)).conjAut.symm τ)
  left_inv σ := by
    dsimp only
    rw [mapAutFiber_eq_conjAut, ← Adjunction.mapAutWhiskeringLeftEquiv_apply (mapPullbackAdj g),
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv τ := by
    dsimp only
    rw [mapAutFiber_eq_conjAut, ← Adjunction.mapAutWhiskeringLeftEquiv_apply (mapPullbackAdj g),
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  map_mul' := map_mul _
  continuous_toFun := (mapAutFiber g h).continuous
  continuous_invFun := by
    simp only [Adjunction.mapAutWhiskeringLeftEquiv_symm_apply, Iso.conjAut_symm_apply]
    exact (Iso.continuous_conjAut _).comp ((continuous_mapAut_whiskeringLeft (map g)
      (pullback g ⋙ fiber x)).comp (Iso.continuous_conjAut _))

/-- The isomorphism {lean}`mapAutFiberEquivOfMono g h` is {lean}`mapAutFiber g h`. -/
@[simp]
theorem coe_mapAutFiberEquivOfMono (g : T ⟶ S) [IsFinite g] [Etale g] [Mono g]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ g = y) :
    ⇑(mapAutFiberEquivOfMono g h) = mapAutFiber g h :=
  (rfl)

/-- The inverse of {lean}`mapAutFiberEquivOfMono g h` precomposes with the extension functor
{lean}`map g`, after identifying $`\operatorname{pullback}(g) \ggg \operatorname{fiber}(y)` with
{lean}`fiber x`. -/
@[simp]
theorem mapAutFiberEquivOfMono_symm_apply (g : T ⟶ S) [IsFinite g] [Etale g] [Mono g]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ g = y) (τ : Aut (fiber y)) :
    (mapAutFiberEquivOfMono g h).symm τ =
      ((mapPullbackAdj g).mapAutWhiskeringLeftEquiv (fiber x)).symm
        ((pullbackCompFiberIso g x ≪≫ eqToIso (congrArg fiber h)).symm.conjAut τ) := by
  rw [← Iso.conjAut_symm_apply]
  rfl

/-- For a finite étale monomorphism {lean}`g`, the induced homomorphism of étale fundamental groups
is bijective. -/
theorem mapAutFiber_bijective_of_mono (g : T ⟶ S) [IsFinite g] [Etale g] [Mono g]
    {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (h : x ≫ g = y) :
    Function.Bijective (mapAutFiber g h) :=
  coe_mapAutFiberEquivOfMono g h ▸ (mapAutFiberEquivOfMono g h).bijective

/-- *Fundamental groups of clopen pieces.* For a clopen $`U \subseteq S` and a geometric point
{lean}`x` of {lean}`U`, the inclusion induces a bijection $`\pi_1(U, x) \to \pi_1(S, x \gg \iota)`,
where $`\iota` is {lean}`U.ι`. No connectedness of {lean}`S` or {lean}`U` is assumed. -/
theorem mapAutFiber_ι_bijective_of_isClosed (U : S.Opens) (hU : IsClosed (U : Set S))
    (x : Spec (.of Ω) ⟶ U) :
    Function.Bijective (mapAutFiber U.ι (rfl : x ≫ U.ι = x ≫ U.ι)) := by
  have : Fact (IsClosed (U : Set S)) := ⟨hU⟩
  exact mapAutFiber_bijective_of_mono U.ι rfl

end TauCeti.FiniteEtaleScheme
