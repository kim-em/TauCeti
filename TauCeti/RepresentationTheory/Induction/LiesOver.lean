/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# Representations lying over a constituent

Given a homomorphism $`\varphi` from $`N` to $`H`, an $`H`-representation $`U` _lies over_ an
$`N`-representation $`V` when there is a nonzero intertwiner from $`V` to the restriction of $`U`
along $`\varphi`. For simple $`V` in the semisimple setting, this says that $`V` occurs as a
constituent of the restriction.

The predicate is invariant under isomorphism of either representation, and the main result says that
it is preserved by induction from a finite-index subgroup: if $`A` lies over $`V` along a group
homomorphism $`\varphi` from $`N` to $`S`, then $`\operatorname{Ind}_S^G A` lies over $`V` along
$`N \to S \to G`. The witness is the composite of the given intertwiner with the unit
{name}`FDRep.indFDRepUnit`, which is injective.

## Main definitions

* {forward}`FDRep.LiesOver`: occurrence in a restriction, expressed by a nonzero intertwiner.

## Main statements

* {forward}`FDRep.liesOver_iff`: the characterisation by nonzero intertwiners.
* {forward}`FDRep.LiesOver.of_iso_left`, {forward}`FDRep.LiesOver.of_iso_right`: transport across
  isomorphisms.
* {forward}`FDRep.liesOver_res_self`: a nontrivial representation lies over its own restriction.
* {forward}`FDRep.LiesOver.of_res_iso`: transport across isomorphisms of restrictions.
* {forward}`FDRep.liesOver_of_ne_bot`: a representation lies over each nonzero subrepresentation of
  its restriction.
* {forward}`FDRep.liesOver_of_intertwiningMap`: a nonzero intertwiner into a restriction witnesses
  lying over.
* {forward}`FDRep.LiesOver.indFDRep`: induction preserves lying over along the composite
  homomorphism.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_, Theorem 6.11.
* C. W. Curtis and I. Reiner, _Methods of Representation Theory, Vol. I_, §11.
-/

public section

open CategoryTheory

universe u v w

namespace FDRep

open TauCeti

section Defs

variable {k : Type u} {N : Type v} {H : Type w} [Field k] [Group N] [Group H]

/-- An {lean}`H`-representation lies over an {lean}`N`-representation along {lean}`φ : N →* H` when
the smaller representation admits a nonzero intertwiner into the restriction of the larger one. -/
def LiesOver (U : FDRep k H) (φ : N →* H) (V : FDRep k N) : Prop :=
  ∃ f : V ⟶ (Action.res (FGModuleCat k) φ).obj U, f ≠ 0

variable {U : FDRep k H} {φ : N →* H} {V : FDRep k N}

/-- {lean}`U` lies over {lean}`V` along {lean}`φ` exactly when some intertwiner
$`V \longrightarrow \operatorname{Res}_{\varphi} U` is nonzero. -/
theorem liesOver_iff :
    U.LiesOver φ V ↔ ∃ f : V ⟶ (Action.res (FGModuleCat k) φ).obj U, f ≠ 0 :=
  Iff.rfl

/-- A nontrivial representation lies over its own restriction along any homomorphism. -/
theorem liesOver_res_self (U : FDRep k H) (φ : N →* H) [Nontrivial U] :
    U.LiesOver φ ((Action.res (FGModuleCat k) φ).obj U) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  refine ⟨𝟙 _, fun h => hx ?_⟩
  exact ConcreteCategory.congr_hom h x

/-- Lying over transfers along an isomorphism of the restricted larger representations. -/
theorem LiesOver.of_res_iso {U' : FDRep k H} (h : U.LiesOver φ V)
    (e : (Action.res (FGModuleCat k) φ).obj U ≅
      (Action.res (FGModuleCat k) φ).obj U') : U'.LiesOver φ V := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ≫ e.hom, fun hzero => hf ?_⟩
  exact (cancel_mono e.hom).mp (hzero.trans Limits.zero_comp.symm)

/-- Lying over is invariant under isomorphism of the larger representation. -/
theorem LiesOver.of_iso_left {U' : FDRep k H} (h : U.LiesOver φ V) (e : U ≅ U') :
    U'.LiesOver φ V :=
  h.of_res_iso ((Action.res (FGModuleCat k) φ).mapIso e)

/-- Lying over is invariant under isomorphism of the smaller representation. -/
theorem LiesOver.of_iso_right {V' : FDRep k N} (h : U.LiesOver φ V) (e : V ≅ V') :
    U.LiesOver φ V' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.inv ≫ f, ?_⟩
  intro hzero
  exact hf ((cancel_epi e.inv).mp (hzero.trans Limits.comp_zero.symm))

/-- *A nonzero intertwiner into a restriction witnesses lying over.* If {lean}`f` is a nonzero
intertwiner from a finite-dimensional representation {name}`ρ` of {lean}`N` to the restriction of
{lean}`U` along {lean}`φ`, then {lean}`U` lies over {name}`ρ` regarded as an object of
{lean}`FDRep k N`. -/
theorem liesOver_of_intertwiningMap (U : FDRep k H) (φ : N →* H) {V : Type u} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {ρ : _root_.Representation k N V}
    (f : ρ.IntertwiningMap (U.ρ.comp φ)) (hf : f ≠ 0) : U.LiesOver φ (FDRep.of ρ) := by
  -- Both forgetful images carry the actions `ρ` and `U.ρ.comp φ` by definition, so `f` is an
  -- intertwiner between them on the nose.
  let i : _root_.Representation.IntertwiningMap
      ((forget₂ (FDRep k N) (Rep k N)).obj (FDRep.of ρ)).ρ
      ((forget₂ (FDRep k N) (Rep k N)).obj ((Action.res (FGModuleCat k) φ).obj U)).ρ :=
    ⟨f.toLinearMap, f.isIntertwining'⟩
  refine ⟨FDRep.forget₂HomLinearEquiv _ _ (Rep.ofHom i), fun h => hf ?_⟩
  -- Evaluating `h` at `v` gives `f v = 0`, since neither `Rep.ofHom` nor
  -- `FDRep.forget₂HomLinearEquiv` changes the underlying function.
  ext v
  exact ConcreteCategory.congr_hom h v

/-- *A representation lies over each of its nonzero subrepresentations.* If {lean}`σ` is a nonzero
subrepresentation of the restriction of {lean}`U` along {lean}`φ`, then {lean}`U` lies over
{lean}`σ` regarded as a representation, the witness being the inclusion of {lean}`σ`. -/
theorem liesOver_of_ne_bot (U : FDRep k H) (φ : N →* H) {σ : Subrepresentation (U.ρ.comp φ)}
    (hσ : σ ≠ ⊥) : U.LiesOver φ (FDRep.of σ.toRepresentation) := by
  refine liesOver_of_intertwiningMap U φ ⟨σ.toSubmodule.subtype, fun _ => rfl⟩ fun h => hσ ?_
  refine Subrepresentation.toSubmodule_injective <| (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  -- Evaluating `h` at `⟨v, hv⟩` gives `v = 0`, the intertwiner being the inclusion of `σ`.
  exact DFunLike.congr_fun h ⟨v, hv⟩

end Defs

section Induction

variable {k G : Type u} {N : Type v} [Field k] [Group G] [Group N]

/-- *Induction preserves lying over.* If {lean}`A` lies over {lean}`V` along {lean}`φ : N →* S`,
then $`\operatorname{Ind}_S^G A` lies over {lean}`V` along the composite $`N \to S \to G`. -/
theorem LiesOver.indFDRep {S : Subgroup G} [S.FiniteIndex] {A : FDRep k S}
    {φ : N →* S} {V : FDRep k N} (h : A.LiesOver φ V) :
    (indFDRep A).LiesOver (S.subtype.comp φ) V := by
  obtain ⟨f, hf⟩ := h
  let η := (Action.res (FGModuleCat k) φ).map (indFDRepUnit A)
  refine ⟨f ≫ η, fun hzero => hf ?_⟩
  apply Action.Hom.ext
  ext v
  have hv := ConcreteCategory.congr_hom hzero v
  -- Restriction does not change the underlying linear map, but its carrier wrapper is opaque.
  change indFDRepUnit A (f v) = 0 at hv
  have hmapzero : indFDRepUnit A (0 : A) = 0 :=
    (indFDRepUnit A).hom.hom.hom.map_zero
  exact indFDRepUnit_injective A (hv.trans hmapzero.symm)

end Induction

end FDRep
