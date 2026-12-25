/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint

import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef
import scripts.DocRoles

set_option doc.verso true

/-!
# Neat levels

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, $`\Phi` a CM type of $`E` with a base
embedding $`\varphi_0 \in \Phi`, and $`n` a finite index set. An _automorphism_ of a signed frame
$`(x, J)` ({name}`TauCeti.IsSignedFrame`) is a $`y \in \operatorname{GL}_n(E)` with
$`\varphi_0(y) J \varphi_0(y)^{-1} = J`.

An ideal $`\mathfrak{N}` of $`\mathcal{O}_E` is _neat_ ({forward}`TauCeti.IsNeatLevel`) if
$`\mathfrak{N} \ne 0` and every automorphism $`y` of a signed frame $`(x, J)` with $`x^{-1} y x` in
the principal level $`K(\mathfrak{N})` ({name}`TauCeti.similitudePrincipalLevel`) is $`1`. Every
element of $`K(\mathfrak{N})` is a frame for $`1`
({name}`TauCeti.isFrameFor_one_of_mem_similitudePrincipalLevel`), and an automorphism $`y` of a
signed frame with $`(x^{-1} y x)^{-1}` a frame for $`1` and $`x^{-1} y x \equiv 1` modulo
$`I\hat{O}`, for an ideal $`I` with $`N(I) > (2n)^{[E:\mathbb{Q}]}`, is $`1`
({name}`TauCeti.IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal`). So every ideal of norm
$`> (2n)^{[E:\mathbb{Q}]}` is neat, and for all but finitely many finite places $`w` of $`E` every
nonzero $`\mathfrak{N} \subseteq w` is neat. Neatness passes to smaller nonzero ideals.

## Main definitions

* {forward}`TauCeti.IsNeatLevel` (applied to $`\Phi`, $`\varphi_0`, $`n` and $`\mathfrak{N}`):
  the ideal $`\mathfrak{N}` is a neat level.

## Main results

* {forward}`TauCeti.IsNeatLevel.mono`: a nonzero ideal contained in a neat level is a neat level.
* {forward}`TauCeti.isNeatLevel_of_lt_absNorm`: ideals of norm $`> (2n)^{[E:\mathbb{Q}]}` are neat
  levels.
* {forward}`TauCeti.eventually_isNeatLevel`: all but finitely many places contain only neat nonzero
  levels.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a], file
  [src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] (the source's neatness predicate for
  Shimura varieties, the source's lemma that levels are eventually neat); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean. The statements are restated for Tau Ceti's
  {name}`TauCeti.IsSignedFrame` and {name}`TauCeti.similitudePrincipalLevel`, with the embeddings of
  a CM type in place of the infinite places.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  Module TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

variable (Φ φ₀ n) in
/-- An ideal {lean}`𝔑` of $`\mathcal{O}_E` is a *neat level* if $`\mathfrak{N} \ne 0` and every
automorphism of a signed frame at level $`K(\mathfrak{N})` is trivial: whenever $`(x, J)` is a
signed frame and $`y \in \operatorname{GL}_n(E)` has $`x^{-1} y x \in K(\mathfrak{N})` and
$`\varphi_0(y) J \varphi_0(y)^{-1} = J`, then $`y = 1`. -/
def IsNeatLevel (𝔑 : Ideal (𝓞 E)) : Prop :=
  𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄, IsSignedFrame Φ φ₀ x J →
    x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1

/-- Unfolding {name}`TauCeti.IsNeatLevel`. -/
theorem isNeatLevel_iff {𝔑 : Ideal (𝓞 E)} :
    IsNeatLevel Φ φ₀ n 𝔑 ↔ 𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄,
      IsSignedFrame Φ φ₀ x J →
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1 :=
  Iff.rfl

/-- *Neatness passes to smaller levels*: a nonzero ideal {lean}`𝔑'` contained in a neat level
{lean}`𝔑` is a neat level, as $`K(\mathfrak{N}') \le K(\mathfrak{N})`. -/
theorem IsNeatLevel.mono {𝔑 𝔑' : Ideal (𝓞 E)} (h : IsNeatLevel Φ φ₀ n 𝔑) (hle : 𝔑' ≤ 𝔑)
    (h𝔑' : 𝔑' ≠ ⊥) : IsNeatLevel Φ φ₀ n 𝔑' :=
  ⟨h𝔑', fun _ _ _ hx hlevel hyJ ↦ h.2 hx (similitudePrincipalLevel_mono E n hle hlevel) hyJ⟩

/-- *Levels of large norm are neat*: an ideal {lean}`𝔑` of $`\mathcal{O}_E` with
$`N(\mathfrak{N}) > (2n)^{[E:\mathbb{Q}]}` is a neat level. -/
theorem isNeatLevel_of_lt_absNorm {𝔑 : Ideal (𝓞 E)}
    (hN : (2 * Fintype.card n) ^ finrank ℚ E < Ideal.absNorm 𝔑) : IsNeatLevel Φ φ₀ n 𝔑 := by
  refine ⟨fun h ↦ by simp [h] at hN, fun x J y hx hlevel hyJ ↦ ?_⟩
  obtain ⟨β, hβ, h₀, hφ⟩ := isSignedFrame_iff.1 hx
  obtain ⟨-, hint, -, hcong⟩ := mem_similitudePrincipalLevel_iff_forall.1 hlevel
  refine hβ.eq_one_of_conj_sub_one_mem_completedIdeal h₀ hφ
    (isFrameFor_one_of_mem_similitudePrincipalLevel (inv_mem hlevel)) hyJ hN
    fun i j ↦ ⟨_, hcong i j, ?_⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- *Almost all places contain only neat levels*: for all but finitely many finite places $`w` of
{lean}`E`, every nonzero ideal $`\mathfrak{N} \subseteq w` of $`\mathcal{O}_E` is a neat level. -/
theorem eventually_isNeatLevel :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
      ∀ 𝔑 : Ideal (𝓞 E), 𝔑 ≠ ⊥ → 𝔑 ≤ w.asIdeal → IsNeatLevel Φ φ₀ n 𝔑 := by
  -- only finitely many places have norm at most `(2n)^[E:ℚ]`, and `N(w) ∣ N(𝔑)` for `𝔑 ⊆ w`
  have hfin := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 E)
    ((2 * Fintype.card n) ^ finrank ℚ E)).preimage HeightOneSpectrum.asIdeal_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with w hw 𝔑 h𝔑 hle
  refine isNeatLevel_of_lt_absNorm (lt_of_lt_of_le (not_le.1 hw) ?_)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔑))
    (Ideal.absNorm_dvd_absNorm_of_le hle)

end TauCeti
