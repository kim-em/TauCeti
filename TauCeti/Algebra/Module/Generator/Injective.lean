/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import TauCeti.Algebra.Module.Generator
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import scripts.DocRoles

set_option doc.verso true

/-!
# Generators that are injective over their endomorphism ring

Let $`M` be a generator over a ring $`A`, with endomorphism ring $`\Gamma` = {name}`Module.End` of
$`A` and $`M`. By the double centralizer property, $`A` ≅ {name}`Module.End` of $`\Gamma` and $`M`.
If moreover $`M` is injective over $`\Gamma`, then for every finitely generated $`A`-module $`K`,
every $`\Gamma`-linear map $`\operatorname{Hom}_A(K, M) \to M` is evaluation at an element of $`K`
({forward}`TauCeti.Module.IsGenerator.exists_forall_eq_apply`). This is the step in Müller's theorem
that identifies the $`\Gamma`-linear maps out of $`\operatorname{Hom}_A(K, M)`.

## Main results

* {forward}`TauCeti.Module.IsGenerator.exists_forall_eq_apply`: for a generator $`M` that is
  injective over its endomorphism ring $`\Gamma`, every $`\Gamma`-linear map
  $`\operatorname{Hom}_A(K, M) \to M` with $`K` finitely generated is evaluation at an element of
  $`K`.

## References

* B. J. Müller, _The classification of algebras by dominant dimension_, Canad. J. Math. 20 (1968),
  398–409, Lemma 3, pp. 401–402.
-/

public section

universe u v w

namespace TauCeti

section Evaluation

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- *Every map into {lean}`M` is an evaluation.* Let {lean}`M` be a generator over {lean}`A` that is
injective over its endomorphism ring $`\Gamma`, and let {lean}`K` be a finitely generated
{lean}`A`-module. Then every $`\Gamma`-linear map $`\operatorname{Hom}_A(K, M) \to M` is evaluation
at an element of {lean}`K`. The elements of {lean}`K` arise from the double centralizer property
$`A \cong \operatorname{End}_\Gamma(M)` of a generator. -/
theorem Module.IsGenerator.exists_forall_eq_apply [Module.IsGenerator A M]
    [Module.Injective (Module.End A M) M] {K : Type w} [AddCommGroup K] [Module A K]
    [Module.Finite A K] (h : (K →ₗ[A] M) →ₗ[Module.End A M] M) :
    ∃ z : K, ∀ f : K →ₗ[A] M, h f = f z := by
  -- Choose a surjection `q : Aᵃ → K`. By injectivity of `M` over `Γ`, `h` extends to `h'` along
  -- the restriction `Hom_A(K, M) → Hom_A(Aᵃ, M) ≅ Mᵃ`. Each coordinate of `h'` is a `Γ`-linear
  -- endomorphism of `M`, hence multiplication by an element of `A` by the double centralizer
  -- property, so `h'` is evaluation at some `c ∈ Aᵃ`, and `h` is evaluation at `q c`.
  obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A K
  let e := LinearEquiv.piRing A M (Fin a) (Module.End A M)
  obtain ⟨h', hh'⟩ := Module.Injective.extension_property (Module.End A M) M _ _
    (LinearMap.lcomp (Module.End A M) M q) (LinearMap.lcomp_injective_of_surjective q hq) h
  let c : Fin a → A := fun j ↦ (ringEquivEndEndOfIsGenerator A M).symm
    (h' ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single (Module.End A M) (fun _ ↦ M) j)
  -- `h'` is evaluation at `c`: check it on `e.symm x`, a sum of maps supported on one coordinate.
  have key (g : (Fin a → A) →ₗ[A] M) : h' g = g c := by
    obtain ⟨x, rfl⟩ := e.symm.surjective g
    have hsum : h' (e.symm x) = ∑ j, c j • x j := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp [map_sum, c, ringEquivEndEndOfIsGenerator_symm_smul]
    rw [hsum, LinearEquiv.piRing_symm_apply]
  refine ⟨q c, fun f ↦ ?_⟩
  rw [← LinearMap.congr_fun hh' f]
  exact key (f ∘ₗ q)

end Evaluation

end TauCeti
