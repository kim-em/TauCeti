/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Injective cogenerators over a commutative local ring

Let $`R` be a commutative local ring with residue field $`\kappa`, and let $`E` be an injective
$`R`-module containing a copy of $`\kappa` via an injective linear map $`\iota` from $`\kappa` to
$`E` (over $`R`). Because $`R` has a unique maximal ideal $`\mathfrak{m}` and
$`R / \mathfrak{m} \cong \kappa`, $`E` receives a nonzero map from $`R / \mathfrak{m}` for every
maximal ideal $`\mathfrak{m}` and therefore satisfies the cogenerator criteria of
{module}`TauCeti.Algebra.Module.Injective.Cogenerator.Basic`, without assuming finite length or an
injective envelope.

## Main results

* {forward}`TauCeti.injective_applyₗ_of_injective` and
  {forward}`TauCeti.exists_apply_ne_zero_of_injective`: the evaluation map
  $`M \to \operatorname{Hom}_R(\operatorname{Hom}_R(M, E), E)` is injective and $`E` separates
  points for every module $`M`, so $`E` is a cogenerator.
* {forward}`TauCeti.isArtinian_of_isNoetherian_linearMap`: applying
  {name}`TauCeti.dualAnnihilatorOrderEmbedding`, a module is Artinian when its $`E`-dual is
  Noetherian over any commuting scalar semiring.
* {forward}`TauCeti.annihilator_torsionBySet_of_injective`: the annihilator of $`E[J]` is $`J` for
  every ideal $`J`.

## References

* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1.
* W. Bruns, J. Herzog, _Cohen–Macaulay rings_, Section 3.2.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing LinearMap

universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R] {E : Type v} [AddCommGroup E] [Module R E]
  {ι : ResidueField R →ₗ[R] E}

/-- If {lean}`E` contains a copy of the residue field, then $`R / \mathfrak{m}` has a nonzero linear
map to {lean}`E` for the maximal ideal {lean}`𝔪`: the hypothesis of the cogenerator test
{name}`TauCeti.injective_applyₗ_of_forall_isMaximal`. -/
theorem nontrivial_quotient_linearMap_of_injective (hι : Function.Injective ι)
    (𝔪 : Ideal R) (h𝔪 : 𝔪.IsMaximal) : Nontrivial (R ⧸ 𝔪 →ₗ[R] E) :=
  ⟨ι ∘ₗ (quotientEquivResidueField h𝔪).toLinearMap, 0, fun h => one_ne_zero <| hι <| by
    simpa using LinearMap.congr_fun h ((quotientEquivResidueField h𝔪).symm 1)⟩

variable [Small.{v} R]

/-- If {lean}`E` is injective and contains a copy of the residue field, then {lean}`E` is a
cogenerator: the evaluation map $`M \to \operatorname{Hom}_R(\operatorname{Hom}_R(M, E), E)` is
injective for every module {lean}`M`. -/
theorem injective_applyₗ_of_injective [Module.Injective R E] (hι : Function.Injective ι)
    {M : Type w} [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) :=
  injective_applyₗ_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι)

/-- If {lean}`E` is injective and contains a copy of the residue field, then {lean}`E` separates
points: every nonzero element of a module is detected by a linear map to {lean}`E`. -/
theorem exists_apply_ne_zero_of_injective [Module.Injective R E] (hι : Function.Injective ι)
    {M : Type w} [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) :
    ∃ f : M →ₗ[R] E, f m ≠ 0 :=
  exists_apply_ne_zero_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι) hm

/-- A module is Artinian if its dual into an injective module containing the residue field
is Noetherian, even for a commuting scalar action on the dual. -/
theorem isArtinian_of_isNoetherian_linearMap
    (S : Type*) [Semiring S] [Module S E] [SMulCommClass R S E] [Module.Injective R E]
    (hι : Function.Injective ι) {M : Type w} [AddCommGroup M] [Module R M]
    [IsNoetherian S (M →ₗ[R] E)] : IsArtinian R M :=
  isArtinian_of_isNoetherian_linearMap_of_forall_isMaximal
    (nontrivial_quotient_linearMap_of_injective hι) S

/-- If {lean}`E` is injective and contains a copy of the residue field, then the elements of
{lean}`E` killed by an ideal {lean}`J` have annihilator exactly {lean}`J`. -/
theorem annihilator_torsionBySet_of_injective [Module.Injective R E]
    (hι : Function.Injective ι) (J : Ideal R) : (Submodule.torsionBySet R E J).annihilator = J := by
  refine le_antisymm (fun r hr => ?_) fun r hr => Submodule.mem_annihilator.mpr fun x hx =>
    (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨r, hr⟩
  -- `E` cogenerates `R ⧸ J`, so the class of `r` is detected by a map `R ⧸ J → E`; that map
  -- sends `1` into `E[J]`, which `r` kills.
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (injective_iff_map_eq_zero _).mp
    (injective_applyₗ_of_injective (M := R ⧸ J) hι) _ (LinearMap.ext fun f => ?_)
  simpa [TauCeti.map_idealQuotient_mk_eq_smul_map_one f] using
    Submodule.mem_annihilator.mp hr _ (J.quotientLinearMapEquivTorsionBySet E f).prop

end TauCeti
