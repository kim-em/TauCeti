/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.Colimits
import TauCeti.CategoryTheory.Limits.Shapes.Products
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants commute with coproducts

For a group $`G` and a commutative ring $`k`, Mathlib's functor {name}`Rep.invariantsFunctor`
applied to $`k` and $`G` of $`G`-invariants preserves coproducts: the $`G`-invariants of a direct
sum of representations are the direct sum of the $`G`-invariants. No hypothesis on $`G` is needed.

The comparison map $`\bigoplus_j f(j)^G \to (\coprod f)^G` is injective because the coproduct
projections {name (full := CategoryTheory.Limits.Sigma.π)}`Sigma.π` applied to $`f` and $`j` are
equivariant and split the inclusions. It is surjective because a vector $`x` of $`\coprod f` is a
finite sum of vectors from the summands ({name}`TauCeti.Rep.iSup_range_eq_top_of_isColimit`), so
$`x = \sum_{j \in s} \iota_j(\pi_j(x))` (with $`\iota_j` and $`\pi_j` the coproduct inclusions and
projections of $`f`) for a finite set $`s` ({forward}`Rep.sum_sigma_ι_π_apply_of_mem_iSup`, from
{name}`CategoryTheory.Limits.Sigma.ι_comp_sum_π_comp_ι`), and every component
{name (full := CategoryTheory.Limits.Sigma.π)}`Sigma.π` applied to $`f`, $`j` and $`x` of an
invariant vector $`x` is invariant.

## Main definitions

* {forward}`Rep.sigmaInvariantsEquiv` applied to $`f`: the linear equivalence
  $`\bigoplus_j f(j)^G \simeq_{k} (\coprod f)^G` induced by the coproduct inclusions.

## Main results

* {forward}`Rep.preservesColimitsOfShape_discrete_invariantsFunctor`: {name}`Rep.invariantsFunctor`
  applied to $`k` and $`G` preserves coproducts indexed by any type in the universe of the
  representations.
-/

public section

open CategoryTheory Limits DirectSum

universe w u v

namespace Rep

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {α : Type w}

section

variable [DecidableEq α] (f : α → Rep.{w} k G)

/-- A vector of {lean}`∐ f` in the span of the summands indexed by {lean}`t` is the sum of its
components on those summands. -/
theorem sum_sigma_ι_π_apply_of_mem_iSup {t : Finset α} {x : (∐ f : Rep k G)}
    (hx : x ∈ ⨆ j ∈ t, LinearMap.range (Sigma.ι f j).hom.toLinearMap) :
    ∑ j ∈ t, (Sigma.ι f j).hom ((Sigma.π f j).hom x) = x := by
  have hle : ⨆ j ∈ t, LinearMap.range (Sigma.ι f j).hom.toLinearMap ≤
      LinearMap.eqLocus (∑ j ∈ t, Sigma.π f j ≫ Sigma.ι f j).hom.toLinearMap LinearMap.id :=
    iSup₂_le fun i hi ↦ by
      rintro _ ⟨y, rfl⟩
      simp [← Rep.comp_apply, Sigma.ι_comp_sum_π_comp_ι f hi]
  simpa [Representation.IntertwiningMap.sum_apply, sum_hom, hom_comp] using hle hx

/-- The map $`\bigoplus_j f(j)^G \to (\coprod f)^G` induced by the coproduct inclusions. -/
noncomputable def sigmaInvariantsMap :
    (⨁ j, (f j).ρ.invariants) →ₗ[k] (∐ f).ρ.invariants :=
  toModule k α _ fun j ↦ ((invariantsFunctor k G).map (Sigma.ι f j)).hom

@[simp]
theorem coe_sigmaInvariantsMap_lof (j : α) (v : (f j).ρ.invariants) :
    (sigmaInvariantsMap f (lof k α (fun j ↦ (f j).ρ.invariants) j v)).val =
      (Sigma.ι f j).hom v.val := by
  rw [sigmaInvariantsMap, toModule_lof, invariantsFunctor_map_hom_apply_coe]

@[simp]
theorem coe_sigmaInvariantsMap_of (j : α) (v : (f j).ρ.invariants) :
    (sigmaInvariantsMap f (DirectSum.of (fun j ↦ (f j).ρ.invariants) j v)).val =
      (Sigma.ι f j).hom v.val := by
  rw [← lof_eq_of k, coe_sigmaInvariantsMap_lof]

/-- The coproduct projections recover the components: the {lean}`i`-th projection of the image of
{lean}`d` is the {lean}`i`-th component of {lean}`d`. -/
@[simp]
theorem sigma_π_sigmaInvariantsMap (d : ⨁ j, (f j).ρ.invariants) (i : α) :
    (Sigma.π f i).hom (sigmaInvariantsMap f d).val = (d i).val := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of j v =>
    rw [coe_sigmaInvariantsMap_of, ← Rep.comp_apply, Sigma.ι_π]
    by_cases hji : j = i
    · subst hji
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]
      simp [hji]
  | add d e hd he => simp [hd, he]

theorem sigmaInvariantsMap_injective : Function.Injective (sigmaInvariantsMap f) := by
  refine (injective_iff_map_eq_zero _).2 fun d hd ↦ DFinsupp.ext fun i ↦ Subtype.ext ?_
  simpa [hd] using (sigma_π_sigmaInvariantsMap f d i).symm

theorem sigmaInvariantsMap_surjective : Function.Surjective (sigmaInvariantsMap f) := by
  rintro ⟨x, hx⟩
  -- The components of an invariant vector are invariant, by equivariance of the projections.
  have hπ (j : α) : (Sigma.π f j).hom x ∈ (f j).ρ.invariants := fun g ↦ by
    rw [← Rep.hom_comm_apply, hx g]
  -- `x` lies in the span of finitely many summands, so it is the sum of its components there.
  have htop : ⨆ j, LinearMap.range (Sigma.ι f j).hom.toLinearMap = ⊤ :=
    (discreteEquiv.iSup_comp (g := fun j ↦ LinearMap.range (Sigma.ι f j).hom.toLinearMap)).symm
      |>.trans (TauCeti.Rep.iSup_range_eq_top_of_isColimit (coproductIsCoproduct f))
  obtain ⟨t, ht⟩ := Submodule.mem_iSup_iff_exists_finset.1 <| htop.ge (Submodule.mem_top (x := x))
  refine ⟨∑ j ∈ t, lof k α (fun j ↦ (f j).ρ.invariants) j ⟨_, hπ j⟩, Subtype.ext ?_⟩
  simpa using sum_sigma_ι_π_apply_of_mem_iSup f ht

/-- *Invariants of a coproduct*: the coproduct inclusions induce a linear equivalence
$`\bigoplus_j f(j)^G \simeq_{k} (\coprod f)^G`. -/
noncomputable def sigmaInvariantsEquiv : (⨁ j, (f j).ρ.invariants) ≃ₗ[k] (∐ f).ρ.invariants :=
  .ofBijective (sigmaInvariantsMap f)
    ⟨sigmaInvariantsMap_injective f, sigmaInvariantsMap_surjective f⟩

@[simp]
theorem sigmaInvariantsEquiv_apply (d : ⨁ j, (f j).ρ.invariants) :
    sigmaInvariantsEquiv f d = sigmaInvariantsMap f d :=
  LinearEquiv.ofBijective_apply _ _

/-- The components of the preimage of an invariant vector {lean}`x` of {lean}`∐ f` are its images
under the coproduct projections. -/
@[simp]
theorem coe_sigmaInvariantsEquiv_symm_apply (x : (∐ f).ρ.invariants) (i : α) :
    ((sigmaInvariantsEquiv f).symm x i).val = (Sigma.π f i).hom x.val := by
  conv_rhs => rw [← (sigmaInvariantsEquiv f).apply_symm_apply x]
  rw [sigmaInvariantsEquiv_apply, sigma_π_sigmaInvariantsMap]

/-- The {lean}`G`-invariants of a coproduct form a coproduct of the {lean}`G`-invariants of the
summands. -/
noncomputable def isColimitInvariantsCofan :
    IsColimit (Cofan.mk ((invariantsFunctor k G).obj (∐ f))
      fun j ↦ (invariantsFunctor k G).map (Sigma.ι f j)) :=
  IsColimit.ofIsoColimit (ModuleCat.coproductCoconeIsColimit
      fun j ↦ (invariantsFunctor k G).obj (f j))
    (Cofan.ext (sigmaInvariantsEquiv f).toModuleIso fun j ↦ by
      ext v
      simp only [ModuleCat.coproductCocone, Cofan.inj, Cofan.mk_ι_app, ModuleCat.hom_comp,
        LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap]
      exact Subtype.ext (coe_sigmaInvariantsMap_lof f j v))

end

variable (k G α) in
/-- *Invariants preserve coproducts*: the functor of {lean}`G`-invariants preserves coproducts
indexed by any type in the universe of the representations. -/
instance preservesColimitsOfShape_discrete_invariantsFunctor :
    PreservesColimitsOfShape (Discrete α) (invariantsFunctor.{w} k G) := by
  classical
  have (f : α → Rep.{w} k G) : PreservesColimit (Discrete.functor f) (invariantsFunctor k G) :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
      ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (isColimitInvariantsCofan f))
  exact preservesColimitsOfShape_of_discrete _

end Rep
