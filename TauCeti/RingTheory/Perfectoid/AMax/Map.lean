/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Uniqueness
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of $`A_{\max}` and $`B^+_{\max}`

Let $`S`, $`S'`, $`S''` be perfect rings of characteristic $`p`, with $`\varepsilon : S`,
$`\varepsilon' : S'`, $`\varepsilon'' : S''`, and write $`\xi = xi p \varepsilon`,
$`\xi' = xi p \varepsilon'`, $`\xi'' = xi p \varepsilon''`. A ring homomorphism $`\sigma` from
$`W(S)` to $`W(S')` with $`\sigma(\xi) \in (p, \xi')` extends to $`W(S)[\xi/p]`, $`A_{\max}` and
$`B^+_{\max}` ({name}`TauCeti.Perfectoid.AMaxPre.map`, {name}`TauCeti.Perfectoid.AMax.map`,
{name}`TauCeti.Perfectoid.BMaxPlus.map`). Such $`\sigma` include the Witt vector Frobenius, which
carries $`\xi` into $`(p, \xi)` ({name}`TauCeti.Perfectoid.frobenius_xi_mem_span`), and every
$`\sigma` with $`\xi' \mid \sigma(\xi)`, for instance the action of a Galois automorphism on
$`A_{\inf}`, which preserves $`\ker \theta = (\xi)`.

This file proves that the extensions are functorial. The condition $`\sigma(\xi) \in (p, \xi')` is
closed under composition, the extension of the identity is the identity, and the extension of
$`\tau \circ \sigma` is the composite of the extensions of $`\sigma` and $`\tau`. Since the
Frobenius endomorphisms are the extensions of the Witt vector Frobenius
({name}`TauCeti.Perfectoid.AMax.frobenius_eq_map` and its analogues), the composition laws also
apply to composites with Frobenius.

## Main results

* {forward}`TauCeti.Perfectoid.comp_xi_mem_span`: if $`\sigma(\xi) \in (p, \xi')` and
  $`\tau(\xi') \in (p, \xi'')`, then $`(\tau \circ \sigma)(\xi) \in (p, \xi'')`.
* {forward}`TauCeti.Perfectoid.AMaxPre.map_id`, {forward}`TauCeti.Perfectoid.AMax.map_id`,
  {forward}`TauCeti.Perfectoid.BMaxPlus.map_id`: the extension of the identity is the identity.
* {forward}`TauCeti.Perfectoid.AMaxPre.map_comp`, {forward}`TauCeti.Perfectoid.AMax.map_comp`,
  {forward}`TauCeti.Perfectoid.BMaxPlus.map_comp`: the extension of $`\tau \circ \sigma` is the
  composite of the extensions.

## Provenance

These are the functoriality laws behind the actions on $`A_{\max}` and on $`B^+_{\max}` of
grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings], stated here for ring
maps of Witt vectors and generalized from $`O_{C^\flat}` to arbitrary perfect rings; the proofs
there were not consulted.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998), §III.
* X. Caruso, _An introduction to $`p`-adic period rings_, arXiv:1908.08424 (2019).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
  {S'' : Type*} [CommRing S''] [CharP S'' p] [PerfectRing S'' p]
  {ε : S} {ε' : S'} {ε'' : S''}

/-- If $`\sigma(\xi) \in (p, \xi')` and $`\tau(\xi') \in (p, \xi'')`, then
$`(\tau \circ \sigma)(\xi) \in (p, \xi'')`: the condition under which {name}`AMaxPre.map`,
{name}`AMax.map` and {name}`BMaxPlus.map` are defined is closed under composition. -/
theorem comp_xi_mem_span {σ : WittVector p S →+* WittVector p S'}
    {τ : WittVector p S' →+* WittVector p S''}
    (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    τ.comp σ (xi p ε) ∈ Ideal.span {(p : WittVector p S''), xi p ε''} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hσ
  rw [RingHom.comp_apply, ← hab, map_add, map_mul, map_mul, map_natCast]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ hτ)

namespace AMaxPre

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension {name}`AMaxPre.map` of the identity of $`W(S)` is the identity of $`W(S)[\xi/p]`,
for every witness {lean}`h` of $`\xi \in (p, \xi)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMaxPre p ε) := by
  ext
  simp

/-- {name}`AMaxPre.map` commutes with composition: the extension of $`\tau \circ \sigma` is the
extension of {lean}`τ` after that of {lean}`σ`. By proof irrelevance this rewrites
{lean}`fun h => map (τ.comp σ) h` for every witness $`h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) := by
  ext
  simp [Localization.awayNatCastMap_comp]

end AMaxPre

namespace AMax

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension {name}`AMax.map` of the identity of $`W(S)` is the identity of $`A_{\max}`, for
every witness {lean}`h` of $`\xi \in (p, \xi)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMax p ε) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by simp

/-- {name}`AMax.map` commutes with composition: the extension of $`\tau \circ \sigma` is the
extension of {lean}`τ` after that of {lean}`σ`. By proof irrelevance this rewrites
{lean}`fun h => map (τ.comp σ) h` for every witness $`h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε'') fun a ↦ by simp

end AMax

namespace BMaxPlus

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension {name}`BMaxPlus.map` of the identity of $`W(S)` is the identity of $`B^+_{\max}`,
for every witness {lean}`h` of $`\xi \in (p, \xi)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (BMaxPlus p ε) := by
  rw [map_def, AMax.map_id, Localization.awayNatCastMap_id]

/-- {name}`BMaxPlus.map` commutes with composition: the extension of $`\tau \circ \sigma` is the
extension of {lean}`τ` after that of {lean}`σ`. By proof irrelevance this rewrites
{lean}`fun h => map (τ.comp σ) h` for every witness $`h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) := by
  rw [map_def, map_def, map_def, AMax.map_comp σ hσ τ hτ, Localization.awayNatCastMap_comp]

end BMaxPlus

end TauCeti.Perfectoid
