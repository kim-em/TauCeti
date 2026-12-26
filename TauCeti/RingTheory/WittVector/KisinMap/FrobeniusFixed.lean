/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.WittVector.KisinMap
public import TauCeti.RingTheory.WittVector.MapEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring the Kisin map through the Frobenius-fixed constant ring $`\Lambda = W(\mathbb{F}_{p^f})`

When $`k` is a finite field of cardinality $`p^f` and $`R` is a $`\varpi`-adically complete perfect
domain of characteristic $`p` (such as $`R = O_C^\flat`), any ring homomorphism $`\sigma` from $`k`
to $`R` induces a ring isomorphism
$`e : k \simeq_{+*} \operatorname{frobeniusFixedSubring}(R, p, f)`
({name}`TauCeti.ringEquivFrobeniusFixedSubring`), hence a ring isomorphism
{name}`WittVector.mapEquiv` $`e`, from $`W(k)` to
$`\Lambda = W(\operatorname{frobeniusFixedSubring}(R, p, f))`. Consequently, the Kisin map
$`W(k)[[X]] \to W(R)` restricts on $`W(k)` to {name}`WittVector.mapEquiv` $`e` followed by the
inclusion $`\Lambda \to W(R)`, factors through $`\Lambda[[X]] \to W(R)` with $`X \mapsto [\varpi]`
({forward}`TauCeti.WittVector.kisinMap_eq_comp_frobeniusFixedSubring`), and has the same image as
the $`\Lambda`-algebra Kisin map
({forward}`TauCeti.WittVector.range_kisinMap_eq_frobeniusFixedSubring`).

## Main results

* {forward}`TauCeti.WittVector.kisinMap_comp_C_eq_frobeniusFixedSubring`: restricting
  $`\operatorname{kisinMap}(p, \sigma, \varpi)` to $`W(k)` via {name}`PowerSeries.C` agrees with
  {name}`WittVector.mapEquiv` onto $`\Lambda = W(\mathbb{F}_{p^f})` followed by the inclusion
  $`\Lambda \to W(R)`.
* {forward}`TauCeti.WittVector.kisinMap_eq_comp_frobeniusFixedSubring`: for a finite field $`k` of
  cardinality $`p^f` and a domain $`R`, $`\operatorname{kisinMap}(p, \sigma, \varpi)` factors
  through $`\operatorname{kisinMap}(p, \iota, \varpi)` (with $`\iota` the inclusion of
  $`\operatorname{frobeniusFixedSubring}(R, p, f)` into $`R`) via
  {name}`PowerSeries.map` of {name}`WittVector.map` of the ring homomorphism underlying
  {name}`TauCeti.ringEquivFrobeniusFixedSubring`.
* {forward}`TauCeti.WittVector.kisinMap_comp_symm_frobeniusFixedSubring`: transporting
  $`\operatorname{kisinMap}(p, \sigma, \varpi)` along the inverse isomorphism recovers
  $`\operatorname{kisinMap}(p, \iota, \varpi)` (with $`\iota` the inclusion of
  $`\operatorname{frobeniusFixedSubring}(R, p, f)` into $`R`).
* {forward}`TauCeti.WittVector.range_kisinMap_eq_frobeniusFixedSubring`:
  $`\operatorname{kisinMap}(p, \sigma, \varpi)` and $`\operatorname{kisinMap}(p, \iota, \varpi)`
  (with $`\iota` the inclusion of $`\operatorname{frobeniusFixedSubring}(R, p, f)` into $`R`) have
  the same range in $`W(R)`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.4.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p]

/-- Restricting $`\operatorname{kisinMap}(p, \sigma, \varpi) : W(k)[[X]] \to W(R)` to the constant
ring $`W(k)` factors as the ring isomorphism
{lean}`_root_.WittVector.mapEquiv (p := p) (ringEquivFrobeniusFixedSubring R p σ hcard)`, from
$`W(k)` to $`\Lambda`, followed by the inclusion $`W(\mathbb{F}_{p^f}) \to W(R)`. -/
theorem kisinMap_comp_C_eq_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] {f : ℕ}
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    (kisinMap p σ ϖ).comp C =
      (_root_.WittVector.map (frobeniusFixedSubring R p f).subtype).comp
        (_root_.WittVector.mapEquiv (p := p) (ringEquivFrobeniusFixedSubring R p σ hcard) :
          WittVector p k →+* WittVector p ↥(frobeniusFixedSubring R p f)) := by
  rw [kisinMap_comp_C, _root_.WittVector.toRingHom_mapEquiv, ← _root_.WittVector.map_comp,
    subtype_comp_ringEquivFrobeniusFixedSubring]

/-- For a finite field {lean}`k` of cardinality $`p^f` and a domain {lean}`R`, the Kisin map
{lean}`kisinMap p σ ϖ`, from $`W(k)[[X]]` to $`W(R)`, factors through $`\Lambda[[X]] \to W(R)` (with
$`\Lambda = W(\mathbb{F}_{p^f})`) via the isomorphism
{lean}`ringEquivFrobeniusFixedSubring R p σ hcard`. -/
theorem kisinMap_eq_comp_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] {f : ℕ}
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    kisinMap p σ ϖ =
      (kisinMap p (frobeniusFixedSubring R p f).subtype ϖ).comp
        (PowerSeries.map
          (_root_.WittVector.map
            (ringEquivFrobeniusFixedSubring R p σ hcard : k →+* frobeniusFixedSubring R p f))) := by
  rw [← kisinMap_comp, subtype_comp_ringEquivFrobeniusFixedSubring]

/-- Transporting {lean}`kisinMap p σ ϖ`, from $`W(k)[[X]]` to $`W(R)`, along the inverse isomorphism
$`\Lambda[[X]] \simeq_{+*} W(k)[[X]]` recovers
{lean}`kisinMap p (frobeniusFixedSubring R p f).subtype ϖ`. -/
theorem kisinMap_comp_symm_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] {f : ℕ}
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    (kisinMap p σ ϖ).comp
        (PowerSeries.map
          (_root_.WittVector.map
            ((ringEquivFrobeniusFixedSubring R p σ hcard).symm :
              frobeniusFixedSubring R p f →+* k))) =
      kisinMap p (frobeniusFixedSubring R p f).subtype ϖ := by
  rw [← kisinMap_comp, comp_ringEquivFrobeniusFixedSubring_symm]

/-- For a finite field {lean}`k` of cardinality $`p^f` and a domain {lean}`R`, the Kisin map
$`W(k)[[X]] \to W(R)` and the $`\Lambda`-algebra Kisin map $`\Lambda[[X]] \to W(R)` have the same
image in $`W(R)`. -/
theorem range_kisinMap_eq_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] {f : ℕ}
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    Set.range (kisinMap p σ ϖ) =
      Set.range (kisinMap p (frobeniusFixedSubring R p f).subtype ϖ) := by
  rw [← subtype_comp_ringEquivFrobeniusFixedSubring R p σ hcard]
  exact range_kisinMap_comp_of_surjective
    (ringEquivFrobeniusFixedSubring R p σ hcard).surjective _ ϖ

end TauCeti.WittVector
