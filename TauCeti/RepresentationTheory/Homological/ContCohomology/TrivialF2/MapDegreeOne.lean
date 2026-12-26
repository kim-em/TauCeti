/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Map.DegreeOne
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2
import scripts.DocRoles

set_option doc.verso true

/-!
# First cohomology with trivial $`\mathbb{F}_2` coefficients in independent universes

The trivial $`\mathbb{F}_2` coefficient object {name}`TauCeti.trivialF2` of $`G` has as carrier the
lift of {lean}`ZMod 2` to the universe of $`G`, and {name}`TauCeti.trivialF2Map` pulls its
cohomology back along continuous homomorphisms of groups in one universe. This file transports
$`H^1(-, \mathbb{F}_2)` along an isomorphism
{forward_lean (ns := TauCeti)}`fun {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (φ : H ≃ₜ* G) => φ`
of topological groups in independent universes, such as the absolute Galois groups of a field $`K`
and of its universe lift {forward_lean}`ULift K`:

```
trivialF2Map1Equiv φ : H¹(G, 𝔽₂) ≃+ H¹(H, 𝔽₂).
```

It is the canonical degree-one pullback {name}`TauCeti.ContCohomology.continuousCohomologyMap1Equiv`
along $`\varphi` and the identity of $`\mathbb{F}_2`, read through the identification
{name}`TauCeti.ofDiscreteModule_trivialF2` of the discrete model of the coefficients with
{name}`TauCeti.trivialF2` itself. When the two groups share a universe it is the pullback
{name}`TauCeti.trivialF2Map` along $`\varphi`.

## Main definitions

* {forward}`TauCeti.trivialF2Map1Equiv`: transport of $`H^1(-, \mathbb{F}_2)` along a topological
  group isomorphism, with the two groups in independent universes.

## Main results

* {forward}`TauCeti.trivialF2Map1Equiv_eqToHom`: on the discrete model it is
  {name}`TauCeti.ContCohomology.continuousCohomologyMap1` along $`\varphi` and the identity of
  $`\mathbb{F}_2`.
* {forward}`TauCeti.trivialF2Map1Equiv_symm`: its inverse is the transport along $`\varphi^{-1}`.
* {forward}`TauCeti.trivialF2Map1Equiv_apply`: in a single universe it is
  {name}`TauCeti.trivialF2Map`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. I, §5:
  compatible pairs and the induced maps on cohomology.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u v

attribute [local instance] TopRep.distribMulAction

/-- The identification of the discrete model of the trivial $`\mathbb{F}_2` coefficients with
{lean}`TauCeti.trivialF2 G`, read on first continuous cohomology. -/
private def modelEquiv (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    continuousCohomology 1 (ofDiscreteModule ℤ G (trivialF2 G).V) ≃+
      continuousCohomology 1 (trivialF2 G) :=
  (eqToIso (congrArg (continuousCohomology 1)
    (ofDiscreteModule_trivialF2 G))).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv

private theorem modelEquiv_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (y : continuousCohomology 1 (ofDiscreteModule ℤ G (trivialF2 G).V)) :
    modelEquiv G y =
      (eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_trivialF2 G))).hom y :=
  (rfl)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- *Transport of $`H^1(-, \mathbb{F}_2)` along a topological group isomorphism
{lean}`φ : H ≃ₜ* G`*, with the universes of {lean}`G` and {lean}`H` independent. It is the canonical
degree-one pullback along {lean}`φ` and the identity of $`\mathbb{F}_2`
({forward}`TauCeti.trivialF2Map1Equiv_eqToHom`), and in a single universe it is
{name}`TauCeti.trivialF2Map` along {lean}`φ` ({forward}`TauCeti.trivialF2Map1Equiv_apply`). -/
def trivialF2Map1Equiv (φ : H ≃ₜ* G) :
    continuousCohomology 1 (trivialF2 G) ≃+ continuousCohomology 1 (trivialF2 H) :=
  (modelEquiv G).symm.trans ((continuousCohomologyMap1Equiv G (trivialF2 G).V H (trivialF2 H).V φ
    ((trivialF2Equiv G).trans (trivialF2Equiv H).symm)
    (fun _ _ ↦ by simp only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply])).trans
    (modelEquiv H))

/-- *The transport on the discrete model of the coefficients*: read on a class of the discrete model
$`\operatorname{ofDiscreteModule}(\mathbb{Z}, G, \mathbb{F}_2)`, {lean}`trivialF2Map1Equiv φ` is the
canonical degree-one pullback along {lean}`φ` and the identity of $`\mathbb{F}_2`. -/
theorem trivialF2Map1Equiv_eqToHom (φ : H ≃ₜ* G)
    (y : continuousCohomology 1 (ofDiscreteModule ℤ G (trivialF2 G).V)) :
    trivialF2Map1Equiv φ
        ((eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_trivialF2 G))).hom y) =
      (eqToHom (congrArg (continuousCohomology 1) (ofDiscreteModule_trivialF2 H))).hom
        (continuousCohomologyMap1 G (trivialF2 G).V H (trivialF2 H).V φ.toContinuousMonoidHom
          trivialF2CoeffHom
          (trivialF2CoeffHom_smul (φ.toContinuousMonoidHom : H →* G)) y) := by
  rw [← modelEquiv_apply, trivialF2Map1Equiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    AddEquiv.trans_apply, continuousCohomologyMap1Equiv_apply, modelEquiv_apply]
  simp only [trivialF2CoeffHom_def]

/-- *The inverse transport is the transport along the inverse isomorphism.* -/
@[simp]
theorem trivialF2Map1Equiv_symm (φ : H ≃ₜ* G) :
    (trivialF2Map1Equiv φ).symm = trivialF2Map1Equiv φ.symm := by
  have hcoeff : ((trivialF2Equiv G).trans (trivialF2Equiv H).symm).symm =
      (trivialF2Equiv H).trans (trivialF2Equiv G).symm := by
    ext m
    simp
  ext x
  simp only [trivialF2Map1Equiv, AddEquiv.symm_trans_apply, AddEquiv.trans_apply,
    AddEquiv.symm_symm, continuousCohomologyMap1Equiv_symm_apply,
    continuousCohomologyMap1Equiv_apply, hcoeff]

section SameUniverse

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- *In a single universe the transport is pullback*: for groups in one universe,
{lean}`trivialF2Map1Equiv φ` is {name}`TauCeti.trivialF2Map` along {lean}`φ`. -/
theorem trivialF2Map1Equiv_apply (φ : H ≃ₜ* G) (x : continuousCohomology 1 (trivialF2 G)) :
    trivialF2Map1Equiv φ x = (trivialF2Map φ.toContinuousMonoidHom 1).hom x := by
  obtain ⟨y, rfl⟩ := (modelEquiv G).surjective x
  rw [modelEquiv_apply, trivialF2Map1Equiv_eqToHom, continuousCohomologyMap1_eq_map,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    eqToHom_comp_trivialF2Map φ.toContinuousMonoidHom (ofDiscreteModule_trivialF2 G)
      (ofDiscreteModule_trivialF2 H) trivialF2CoeffHom
      (trivialF2CoeffHom_smul (φ.toContinuousMonoidHom : H →* G))
      (fun m ↦ by simp [eqToHom_ofDiscreteModule_trivialF2_apply])]

end SameUniverse

end TauCeti
