/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Localization.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring algebra homomorphisms through normal extensions of fraction fields

For a normal extension $`K` of the fraction field $`F` of a domain $`R_0` inside a field $`L`, every
$`R_0`-algebra homomorphism from $`K` to $`L` extends uniquely to an $`F`-algebra homomorphism and
hence arises from a unique $`F`-automorphism of $`K`:

* {forward}`TauCeti.Normal.algEquivEquivAlgHom`: canonical bijection between the $`F`-algebra
  automorphisms of $`K` and the $`R_0`-algebra homomorphisms from $`K` to $`L`.
* {forward}`TauCeti.Normal.existsUnique_algEquiv_apply_eq`: every $`R_0`-algebra homomorphism
  $`\gamma` from $`K` to $`L` agrees with $`\operatorname{algebraMap}_{K,L} \circ s` for a unique
  $`F`-algebra automorphism $`s` of $`K`.

## References

* Adapted from
  [src/Lib/PadicHodge/Crystalline/Basic.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/PadicHodge/Crystalline/Basic.lean)
  (the source's lemma on extending algebra homomorphisms) of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  [cf8d57980d50][grh-lean-commit], Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh-lean-commit]: https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c
-/

public section

namespace TauCeti

section NormalFractionRing

variable (R₀ F K L : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [IsFractionRing R₀ F]
  [Field K] [Algebra R₀ K] [Algebra F K] [IsScalarTower R₀ F K] [Normal F K]
  [Field L] [Algebra R₀ L] [Algebra F L] [Algebra K L]
  [IsScalarTower R₀ F L] [IsScalarTower F K L]

/-- For a normal extension {lean}`K` of the fraction field {lean}`F` of {lean}`R₀` inside a field
{lean}`L`, every {lean}`R₀`-algebra homomorphism {lean}`K →ₐ[R₀] L` comes from a unique
{lean}`F`-automorphism of {lean}`K`. -/
noncomputable def Normal.algEquivEquivAlgHom : (K ≃ₐ[F] K) ≃ (K →ₐ[R₀] L) :=
  (Normal.algHomEquivAut F L K).symm.trans
    (AlgHom.extendScalarsOfIsLocalizationEquiv (nonZeroDivisors R₀) F).symm

@[simp]
theorem Normal.algEquivEquivAlgHom_apply (s : K ≃ₐ[F] K) (x : K) :
    Normal.algEquivEquivAlgHom R₀ F K L s x = algebraMap K L (s x) := by
  simp [algEquivEquivAlgHom]

@[simp]
theorem Normal.algebraMap_algEquivEquivAlgHom_symm_apply (γ : K →ₐ[R₀] L) (x : K) :
    algebraMap K L ((Normal.algEquivEquivAlgHom R₀ F K L).symm γ x) = γ x := by
  rw [← algEquivEquivAlgHom_apply R₀ F K L]
  exact DFunLike.congr_fun ((Normal.algEquivEquivAlgHom R₀ F K L).apply_symm_apply γ) x

/-- Every {lean}`R₀`-algebra homomorphism {lean}`γ : K →ₐ[R₀] L` from a normal extension {lean}`K`
of $`\operatorname{Frac}(R_0)` into a field {lean}`L` containing {lean}`K` agrees with
$`\operatorname{algebraMap}_{K,L} \circ s` for a unique $`F`-algebra automorphism $`s` of $`K`. -/
theorem Normal.existsUnique_algEquiv_apply_eq (γ : K →ₐ[R₀] L) :
    ∃! s : K ≃ₐ[F] K, ∀ x : K, γ x = algebraMap K L (s x) := by
  obtain ⟨s, hs, huniq⟩ := (Normal.algEquivEquivAlgHom R₀ F K L).bijective.existsUnique γ
  refine ⟨s, fun x ↦ ?_, fun s' hs' ↦ huniq s' (AlgHom.ext fun x ↦ ?_)⟩
  · simpa [algEquivEquivAlgHom_apply] using (DFunLike.congr_fun hs x).symm
  · simpa [algEquivEquivAlgHom_apply] using (hs' x).symm

end NormalFractionRing

end TauCeti
