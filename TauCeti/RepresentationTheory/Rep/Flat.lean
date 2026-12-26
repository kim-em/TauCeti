/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RingTheory.Flat.Extensions
import scripts.DocRoles

set_option doc.verso true

/-!
# Short exact sequences of representations with flat group-algebra modules

A short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` in {name}`Rep`
over $`k` and $`G` is a short exact sequence of the $`k[G]`-modules $`X_i` (via
{name}`Representation.asModule`), with maps given by
{name}`Representation.IntertwiningMap.equivLinearMapAsModule`. When $`G` is commutative, so that
$`k[G]` is a commutative ring and Mathlib's {name}`Module.Flat` applies, flatness of the last term
over $`k[G]` has two consequences: flatness of the middle term passes to the first, and the map of
coinvariants $`(X_1)_G \longrightarrow (X_2)_G` stays injective, since $`X_1 \cap I X_2 = I X_1` for
the augmentation ideal $`I` of $`k[G]` ({name}`LinearMap.ker_inf_smul_top_eq_smul_of_flat`).

## Main statements

* {forward}`TauCeti.Rep.injective_exact_surjective_asModule_of_shortExact`: a short exact sequence
  of representations is a short exact sequence of $`k[G]`-modules.
* {forward}`TauCeti.Rep.flat_X₁_of_shortExact`: in a short exact sequence of representations of a
  commutative monoid whose last two terms are flat over $`k[G]`, so is the first.
* {forward}`TauCeti.Rep.coinvariantsFunctor_map_f_injective_of_flat`: in a short exact sequence of
  representations of a commutative monoid whose last term is flat over $`k[G]`, the first map
  stays injective on coinvariants.

## References

* K. S. Brown, _Cohomology of Groups_, Chapter III, §§2 and 6.
-/

public section

universe u

open CategoryTheory Representation.IntertwiningMap

namespace TauCeti.Rep

open _root_.Rep

variable {k G : Type u} [CommRing k]

/-- A short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations is a short exact sequence of the $`k[G]`-modules $`X_i` (via
{name}`Representation.asModule`): the $`k[G]`-linear map attached to {lean}`T.f` is injective, the
one attached to {lean}`T.g` is surjective, and the two are exact. -/
theorem injective_exact_surjective_asModule_of_shortExact [Monoid G]
    {T : ShortComplex (Rep.{u} k G)} (hT : T.ShortExact) :
    Function.Injective (equivLinearMapAsModule _ _ T.f.hom) ∧
      Function.Exact (equivLinearMapAsModule _ _ T.f.hom) (equivLinearMapAsModule _ _ T.g.hom) ∧
      Function.Surjective (equivLinearMapAsModule _ _ T.g.hom) :=
  have hT' := hT.map_of_exact (toModuleMonoidAlgebra (k := k) (G := G))
  -- `Rep.toModuleMonoidAlgebra` sends `Xᵢ` to `Xᵢ.ρ.asModule` and a morphism `φ` to the
  -- `k[G]`-linear map with underlying function `φ.hom`, which is the function of
  -- `equivLinearMapAsModule _ _ φ.hom` (both by definition, see `Rep.toModuleMonoidAlgebraMap`).
  ⟨hT'.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT'.exact,
    hT'.moduleCat_surjective_g⟩

variable [CommMonoid G]

/-- In a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations of a commutative monoid {lean}`G`, if $`X_2` and $`X_3` are flat $`k[G]`-modules,
then so is $`X_1`. -/
theorem flat_X₁_of_shortExact {T : ShortComplex (Rep.{u} k G)} (hT : T.ShortExact)
    [Module.Flat (MonoidAlgebra k G) T.X₂.ρ.asModule]
    [Module.Flat (MonoidAlgebra k G) T.X₃.ρ.asModule] :
    Module.Flat (MonoidAlgebra k G) T.X₁.ρ.asModule :=
  have ⟨hf, hfg, hg⟩ := injective_exact_surjective_asModule_of_shortExact hT
  hfg.flat_left_of_injective_of_surjective hf hg

/-- In a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of
representations of a commutative monoid {lean}`G` whose last term is a flat $`k[G]`-module, the
induced map of coinvariants $`(X_1)_G \longrightarrow (X_2)_G` is injective. Equivalently,
$`X_1 \cap I X_2 = I X_1` for the augmentation ideal $`I` of $`k[G]`. -/
theorem coinvariantsFunctor_map_f_injective_of_flat {T : ShortComplex (Rep.{u} k G)}
    (hT : T.ShortExact) [Module.Flat (MonoidAlgebra k G) T.X₃.ρ.asModule] :
    Function.Injective ((coinvariantsFunctor k G).map T.f) := by
  obtain ⟨hf, hfg, hg⟩ := injective_exact_surjective_asModule_of_shortExact hT
  set f := equivLinearMapAsModule _ _ T.f.hom
  set I := RingHom.ker (MonoidAlgebra.augmentation k G)
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
  simp only [coinvariantsFunctor_map_hom] at hc
  rw [Representation.Coinvariants.map_mk, Representation.Coinvariants.mk_eq_zero,
    Representation.mem_coinvariantsKer_iff_mem_ker_augmentation_smul_top] at hc
  rw [Representation.Coinvariants.mk_eq_zero,
    Representation.mem_coinvariantsKer_iff_mem_ker_augmentation_smul_top]
  -- By `hfx`, `hc` says `f x ∈ I • ⊤`. So `f x` is in `ker g ⊓ I • ⊤ = I • ker g = I • range f`,
  -- and injectivity of `f` puts `x` in `I • ⊤`.
  have hfx : f (T.X₁.ρ.asModuleEquiv.symm x) = T.X₂.ρ.asModuleEquiv.symm (T.f.hom x) := by
    rw [equivLinearMapAsModule_apply, Representation.asModuleEquiv_symm_apply,
      Representation.asModuleEquiv_symm_apply]
  have hmem : f (T.X₁.ρ.asModuleEquiv.symm x) ∈ I • LinearMap.ker
      (equivLinearMapAsModule _ _ T.g.hom) := by
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat I _ hg]
    exact ⟨hfg.apply_apply_eq_zero _, hfx ▸ hc⟩
  rw [hfg.linearMap_ker_eq, LinearMap.range_eq_map, ← Submodule.map_smul''] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact hf hyx ▸ hy

end TauCeti.Rep
