/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PadicNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar

set_option doc.verso true

/-!
# $`p`-adic norms of the finite Weil multiplier

Let $`E` be a CM field with CM type $`\Phi` and Weil data $`W`, and let
$`\iota \colon \mathbb{C} \to F` be a ring homomorphism into a normed division ring $`F` that is a
normed algebra over $`\mathbb{Q}_p` for a prime $`p`. The adelic character
$`\chi_{\mathbb{A}} = \upsilon\,|\cdot|^{-1/2}`
({name}`TauCeti.WeilData.adelicChar`) has algebraic infinity type
({name}`TauCeti.WeilData.infinityType_adelicChar`). Hence by
{name}`TauCeti.GlobalNumberFields.HeckeCharacter.norm_map_finitePart_eq_one`,
$`\|\iota(\chi_{\mathbb{A}}(y))\| = 1` whenever the finite idele $`y` is a unit at every prime
above $`p`.

For any $`g \in \mathrm{GL}_n(\mathbb{A}_f)` whose entries are integral at every prime $`v` above
$`p`, every saturating matrix $`u` of $`g` has $`\det u` a local unit at $`v`
({name}`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem`). Therefore
$`\|\iota(\Delta_f(g))\| = 1` ({forward}`TauCeti.WeilData.norm_map_finMultiplier_eq_one`).

## Main results

* {forward}`TauCeti.WeilData.norm_map_finMultiplier_eq_one`: $`\|\iota(\Delta_f(g))\| = 1` when
  every entry of $`g \in \mathrm{GL}_n(\mathbb{A}_f)` is integral at every prime above $`p`.

## Provenance

Adapted from [New.Parameters.norm\_finMultiplier\_eq\_one][AdmissibleCombinations-451] in
[grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean][AdmissibleCombinations] of
[grh-lean at commit 72fead1](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from $`\mathbb{C}_p` and $`g \in G_f` integral above $`p` to any
normed $`\mathbb{Q}_p`-algebra division ring $`F` and any $`g \in \mathrm{GL}_n(\mathbb{A}_f)` with
integral entries above $`p`.

[AdmissibleCombinations-451]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean#L451
[AdmissibleCombinations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField NumberField.FiniteAdeleRing
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- If every entry of $`g \in \operatorname{GL}_n(\mathbb{A}_f)` is integral at every prime above
{lean}`p`, then $`\|\iota (\Delta_f(g))\| = 1` for every ring homomorphism {lean}`ι : ℂ →+* F` into
a normed $`\mathbb{Q}_p`-algebra division ring {lean}`F`. -/
theorem norm_map_finMultiplier_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (ι : ℂ →+* F) {g : GL n 𝔸ᶠ[E]}
    (hg : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      ∀ i j, ((g : Matrix n n 𝔸ᶠ[E]) i j) v ∈ v.adicCompletionIntegers E) :
    ‖ι (W.finMultiplier g)‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.finMultiplier_eq]
  exact W.adelicChar.norm_map_finitePart_eq_one p W.infinityType_adelicChar ι fun v hv ↦
    hu.valued_det_apply_eq_one_of_forall_mem (hg v hv)

end TauCeti.WeilData
