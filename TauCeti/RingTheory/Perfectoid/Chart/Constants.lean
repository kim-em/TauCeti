/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant ring $`\Lambda = W(\mathbb{F}_{[A, p, f]})` of a chart and its embedding via $`\theta`

For a $`p`-adically complete ring $`A` with $`\neg\operatorname{IsUnit}(p : A)` and
$`f : \mathbb{N}`, let
$`\mathbb{F}_{[A, p, f]} := \operatorname{frobeniusFixedSubring}(\operatorname{PreTilt}(A, p), p, f)`
be the $`p^f`-Frobenius-fixed subring of the pretilt $`A^\flat`, and let
$`\Lambda := W(\mathbb{F}_{[A, p, f]})` be its ring of $`p`-typical Witt vectors. Restricting
Fontaine's map {name}`WittVector.fontaineTheta`, a ring homomorphism $`\theta` from $`W(A^\flat)`
to $`A`, to $`\Lambda` gives $`\operatorname{thetaConst}(p, A, f)`, a ring
homomorphism from $`\Lambda` to $`A`,, which is injective when $`A^\flat` is a domain, $`f \ne 0`,
and $`(p : A)` is not nilpotent.

Given a field $`K`, a nontrivial commutative ring $`L`, ring homomorphisms $`\iota : K \to L` and
$`j : A \to L`, and a range witness
$`h : \forall c \in \Lambda, \exists y \in K, \iota(y) = j(\operatorname{thetaConst}(p, A, f, c))`,
$`\operatorname{thetaConstLift}(\iota, j, h)`, a ring homomorphism from $`\Lambda` to $`K`, is the
unique ring homomorphism lifting $`j \circ \operatorname{thetaConst}(p, A, f)` across $`\iota`; it
is injective when $`A^\flat` is a domain, $`f \ne 0`, and $`(p : K)` is not nilpotent. The range
witness is supplied by
{forward (full := TauCeti.Perfectoid.Chart.exists_thetaConst_lift)}`exists_thetaConst_lift` whenever
$`A^\flat` is a domain, $`f \ne 0`, $`K` is algebraically closed, $`L` is a domain, and $`\iota`
agrees with $`j \circ \operatorname{thetaConst}(p, A, f)` on $`\mathbb{Z}_p` via a ring homomorphism
$`\psi` from $`\mathbb{Z}_p` to $`K`.

When $`A^\flat` is a domain and $`f \ne 0`, there are two fixed-point criteria on $`\Lambda` inside
$`A_{\inf}`:
* *General criterion*
  ({forward (full := TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq)}`fixes_roots_iff_map_map_subtype_eq`):
  assuming $`\operatorname{Nat.card}(\mathbb{F}_{[A, p, f]}) = p^f`, for any ring homomorphism
  $`\varphi : \Lambda \to R` into a domain $`R`, a ring endomorphism $`\tau` of
  $`\operatorname{PreTilt}(A, p)`, and a ring endomorphism $`g` of $`R` satisfying the pointwise
  equivalence hcomm ({name}`WittVector.map` τ fixes the image of $`c` under {name}`WittVector.map`
  of the inclusion $`\mathbb{F}_{[A, p, f]} \hookrightarrow A^\flat` iff
  $`g(\varphi(c)) = \varphi(c)`), $`g` fixes all $`(p^f - 1)`-th roots of unity in $`R` iff
  {name}`WittVector.map` τ fixes $`\Lambda` pointwise in $`A_{\inf}`.
* *Lift-based criterion*
  ({forward (full := TauCeti.Perfectoid.Chart.map_map_subtype_eq_iff_map_thetaConstLift_eq)}`map_map_subtype_eq_iff_map_thetaConstLift_eq`,
  {forward (full := TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq_of_lift)}`fixes_roots_iff_map_map_subtype_eq_of_lift`):
  assuming $`\neg\operatorname{IsNilpotent}(p : K)`, for endomorphisms $`g` (a ring endomorphism of
  $`K`), $`\sigma` (a ring endomorphism of $`L`), and $`\tau` (a ring endomorphism of $`A`)
  satisfying the two commuting squares $`\forall x, \sigma(\iota(x)) = \iota(g(x))` and
  $`\forall a, \sigma(j(a)) = j(\tau(a))`, {name}`WittVector.map` of {name}`PreTilt.map` along
  $`\tau` fixes $`c \in \Lambda` in $`A_{\inf}` iff $`g` fixes
  $`\operatorname{thetaConstLift}(\iota, j, h, c)`; when in addition
  $`\operatorname{Nat.card}(\mathbb{F}_{[A, p, f]}) = p^f`, $`g` fixes all $`(p^f - 1)`-th roots of
  unity in $`K` iff {name}`WittVector.map` of {name}`PreTilt.map` along $`\tau` fixes $`\Lambda`
  pointwise in $`A_{\inf}`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.thetaConst`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConst_apply)}`thetaConst_apply`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConst_injective)}`thetaConst_injective`:
  $`\theta|_{\Lambda}`, its evaluation formula, and its injectivity when $`A^\flat` is a domain,
  $`f \ne 0`, and $`(p : A)` is not nilpotent.
* {forward}`TauCeti.Perfectoid.Chart.exists_thetaConst_lift`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConstLift)}`thetaConstLift`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConstLift_comp_apply)}`thetaConstLift_comp_apply`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConstLift_comp)}`thetaConstLift_comp`,
  {forward (full := TauCeti.Perfectoid.Chart.eq_thetaConstLift)}`eq_thetaConstLift`,
  {forward (full := TauCeti.Perfectoid.Chart.thetaConstLift_injective)}`thetaConstLift_injective`:
  existence of the range witness when $`A^\flat` is a domain, $`f \ne 0`, $`K` is algebraically
  closed, $`L` is a domain, and $`\iota` and $`j \circ \theta|_{\Lambda}` agree on $`\mathbb{Z}_p`
  via a ring homomorphism $`\psi` from $`\mathbb{Z}_p` to $`K`; the resulting lift
  {forward (full := TauCeti.Perfectoid.Chart.thetaConstLift)}`thetaConstLift` across a ring
  homomorphism $`\iota` from $`K` to $`L`; and its injectivity when $`A^\flat` is a domain,
  $`f \ne 0`, and $`\neg\operatorname{IsNilpotent}(p : K)`.
* {forward}`TauCeti.Perfectoid.Chart.map_map_subtype_eq_iff_map_thetaConstLift_eq`: pointwise
  comparison between {name}`WittVector.map` of {name}`PreTilt.map` along $`\tau` fixing
  $`c \in \Lambda` in $`A_{\inf}` and $`g` fixing $`\operatorname{thetaConstLift}(\iota, j, h, c)`,
  assuming $`A^\flat` is a domain, $`f \ne 0`, $`\neg\operatorname{IsNilpotent}(p : K)`, and the
  two commuting squares
  $`\forall x, \sigma(\iota(x)) = \iota(g(x))` and $`\forall a, \sigma(j(a)) = j(\tau(a))`.
* {forward}`TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq`: for
  $`\varphi : \Lambda \to R` (a ring homomorphism) into a domain $`R`, $`\tau` (a ring endomorphism
  of $`\operatorname{PreTilt}(A, p)`), and $`g` (a ring endomorphism of $`R`) satisfying the
  pointwise equivalence hcomm, $`g` fixes all $`(p^f - 1)`-th roots of unity in $`R` iff
  {name}`WittVector.map` τ fixes $`\Lambda` pointwise in $`A_{\inf}`, assuming $`A^\flat` is a
  domain, $`f \ne 0`, and $`\operatorname{Nat.card}(\mathbb{F}_{[A, p, f]}) = p^f`.
* {forward}`TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq_of_lift`: lift-based
  specialization for $`g` (a ring endomorphism of $`K`), $`\sigma` (a ring endomorphism of $`L`),
  and $`\tau` (a ring endomorphism of $`A`) satisfying $`\forall x, \sigma(\iota(x)) = \iota(g(x))`
  and $`\forall a, \sigma(j(a)) = j(\tau(a))`, assuming $`A^\flat` is a domain, $`f \ne 0`,
  $`\neg\operatorname{IsNilpotent}(p : K)`, and
  $`\operatorname{Nat.card}(\mathbb{F}_{[A, p, f]}) = p^f`.

## Attribution

Adapted from New.Lift.wittToQpBar, New.Lift.wittToQpBar_injective,
New.Lift.smul_algebraMap_wittFq_eq_iff, and New.Lift.fixes_roots_iff_fixesLambda in
[grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean][KummerChartExistence] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to arbitrary $`p`-adically complete rings.

[KummerChartExistence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]

local notation "𝔽_[" A ", " p ", " f "]" => frobeniusFixedSubring (PreTilt A p) p f
local notation "𝕎" => _root_.WittVector p

/-- Assuming $`A^\flat` is a domain, $`f \ne 0`, and {lean}`Nat.card 𝔽_[A, p, f] = p ^ f`, for any
$`\varphi`, a ring homomorphism from $`W(\mathbb{F}_{[A, p, f]})` to $`R`, into a domain and
endomorphisms $`\tau, g` such that fixing $`c` in $`A_{\inf}` matches $`g(\varphi(c)) = \varphi(c)`,
{lean}`g` fixes all $`(p^f - 1)`-th roots of unity in {lean}`R` iff {lean}`τ` fixes
$`W(\mathbb{F}_{[A, p, f]})` pointwise in $`A_{\inf}`. -/
theorem fixes_roots_iff_map_map_subtype_eq [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) {R : Type*} [CommRing R] [IsDomain R]
    (φ : 𝕎 𝔽_[A, p, f] →+* R) (g : R →+* R) (τ : PreTilt A p →+* PreTilt A p)
    (hcomm : ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map τ
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (φ c) = φ c) :
    (∀ ζ : R, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map τ
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : Finite 𝔽_[A, p, f] := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  rw [← hcard]
  exact 𝔽_[A, p, f].subtype.fixes_roots_iff_map_map_eq τ φ g hcomm

variable [IsAdicComplete (span {(p : A)}) A]

/-- The restriction of Fontaine's map {name}`fontaineTheta`, a ring homomorphism from
$`W(A^\flat)` to $`A`, to the Witt vectors
$`W(\mathbb{F}_{[A, p, f]})` of the $`p^f`-Frobenius-fixed subring {lean}`𝔽_[A, p, f]` of
$`A^\flat`. -/
noncomputable def thetaConst (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] (f : ℕ) :
    WittVector p 𝔽_[A, p, f] →+* A :=
  (fontaineTheta A p).comp (WittVector.map 𝔽_[A, p, f].subtype)

/-- Evaluating {lean}`thetaConst p A f` on $`c \in W(\mathbb{F}_{[A, p, f]})` applies Fontaine's
$`\theta` after the Witt-vector map induced by the inclusion
$`\mathbb{F}_{[A, p, f]} \hookrightarrow A^\flat`. -/
@[simp]
theorem thetaConst_apply (f : ℕ) (c : 𝕎 𝔽_[A, p, f]) :
    thetaConst p A f c = fontaineTheta A p (WittVector.map 𝔽_[A, p, f].subtype c) := by rfl

/-- *Injectivity of $`\theta|_{\Lambda}`:* when $`A^\flat` is a domain, $`f \ne 0`, and $`(p : A)`
is not nilpotent, {lean}`thetaConst p A f` is injective. -/
theorem thetaConst_injective [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : A)) : Function.Injective (thetaConst p A f) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConst p A f).injective_of_not_isNilpotent_natCast hp

/-- When $`A^\flat` is a domain, $`f \ne 0`, {lean}`K` is algebraically closed, {lean}`L` is a
domain, and {lean}`ι : K →+* L` agrees with {lean}`j ∘ thetaConst p A f` on $`\mathbb{Z}_p` via
{lean}`ψ : ℤ_[p] →+* K`, every element of $`W(\mathbb{F}_{[A, p, f]})` maps under
{lean}`j ∘ thetaConst p A f` into the range of {lean}`ι`. -/
theorem exists_thetaConst_lift [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0) {K L : Type*}
    [Field K] [IsAlgClosed K] [CommRing L] [IsDomain L] (ι : K →+* L) (j : A →+* L)
    (ψ : ℤ_[p] →+* K)
    (hψ : ι.comp ψ = (j.comp (thetaConst p A f)).comp (TauCeti.WittVector.padicIntHom p _))
    (c : 𝕎 𝔽_[A, p, f]) : ∃ y : K, ι y = j (thetaConst p A f c) := by
  have _ := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact ι.exists_lift_of_comp_padicIntHom (j.comp (thetaConst p A f)) ψ hψ c

section Lift

variable {f : ℕ} {K L : Type*} [Field K] [CommRing L] [Nontrivial L] (ι : K →+* L) (j : A →+* L)
  (h : ∀ c : WittVector p 𝔽_[A, p, f], ∃ y : K, ι y = j (thetaConst p A f c))
include h

/-- Given a range witness {lean}`h` that {lean}`j ∘ thetaConst p A f` lands in {lean}`ι.range`, the
unique ring homomorphism from $`W(\mathbb{F}_{[A, p, f]})` to $`K` lifting
{lean}`j ∘ thetaConst p A f` across {lean}`ι`. -/
noncomputable def thetaConstLift : 𝕎 𝔽_[A, p, f] →+* K :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective ι ι.injective h

/-- Pointwise defining property of {name}`thetaConstLift`:
$`\iota(\operatorname{thetaConstLift}(\iota, j, h, c)) = j(\theta|_{\Lambda}(c))`. -/
@[simp]
theorem thetaConstLift_comp_apply (c : 𝕎 𝔽_[A, p, f]) :
    ι (thetaConstLift ι j h c) = j (thetaConst p A f c) :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective_comp_apply ι ι.injective h c

/-- Bundled lifting property of {name}`thetaConstLift`:
$`\iota \circ \operatorname{thetaConstLift}(\iota, j, h) = j \circ \theta|_{\Lambda}`. -/
@[simp]
theorem thetaConstLift_comp : ι.comp (thetaConstLift ι j h) = j.comp (thetaConst p A f) :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective_comp ι ι.injective h

/-- Uniqueness of {name}`thetaConstLift`: any ring homomorphism $`\varphi`, from
$`W(\mathbb{F}_{[A, p, f]})` to $`K`, satisfying {lean}`ι.comp φ = j.comp (thetaConst p A f)` equals
{lean}`thetaConstLift ι j h`. -/
theorem eq_thetaConstLift (φ : 𝕎 𝔽_[A, p, f] →+* K)
    (hφ : ι.comp φ = j.comp (thetaConst p A f)) :
    φ = thetaConstLift ι j h :=
  RingHom.eq_codRestrictOfInjective _ ι ι.injective h φ hφ

/-- The lifted map {lean}`thetaConstLift ι j h`, a ring homomorphism from
$`W(\mathbb{F}_{[A, p, f]})` to $`K`, is injective when $`A^\flat` is a domain,
$`f \ne 0`, and $`(p : K)` is not nilpotent. -/
theorem thetaConstLift_injective [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : K)) :
    Function.Injective (thetaConstLift ι j h) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConstLift ι j h).injective_of_not_isNilpotent_natCast hp

/-- Assuming $`A^\flat` is a domain, $`f \ne 0`, and $`(p : K)` is not nilpotent, for
{lean}`g : K →+* K`, {lean}`σ : L →+* L`, and {lean}`τ : A →+* A` compatible with {lean}`ι` and
{lean}`j` ($`\sigma \circ \iota = \iota \circ g`, $`\sigma \circ j = j \circ \tau`), the map induced
by {lean}`τ` on $`A_{\inf}` fixes $`c \in W(\mathbb{F}_{[A, p, f]})` if and only if {lean}`g` fixes
{lean}`thetaConstLift ι j h c`. -/
theorem map_map_subtype_eq_iff_map_thetaConstLift_eq [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : K)) (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) (c : 𝕎 𝔽_[A, p, f]) :
    WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (thetaConstLift ι j h c) = thetaConstLift ι j h c := by
  let res := (PreTilt.map p τ).restrict 𝔽_[A, p, f] 𝔽_[A, p, f]
    fun _ hx ↦ map_mem_frobeniusFixedSubring _ hx
  have hsub : WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype (WittVector.map res c) := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, ← RingHom.comp_apply, ← WittVector.map_comp]
    exact congrArg (fun φ ↦ WittVector.map φ c) (RingHom.comp_restrict ..).symm
  have hnat : j (thetaConst p A f (WittVector.map res c)) = σ (j (thetaConst p A f c)) := by
    rw [thetaConst_apply, ← hsub, WittVector.theta_natural, ← hj, thetaConst_apply]
  have hlift : thetaConstLift ι j h (WittVector.map res c) =
      g (thetaConstLift ι j h c) := ι.injective <| by
    rw [thetaConstLift_comp_apply, ← hι, thetaConstLift_comp_apply, hnat]
  rw [hsub, (WittVector.map_injective (p := p) _ Subtype.val_injective).eq_iff, ← hlift,
    (thetaConstLift_injective ι j h hf hp).eq_iff]

/-- *Fixing $`W(\mathbb{F}_{[A, p, f]})` pointwise vs. fixing $`(p^f - 1)`-th roots of unity (in
$`K \hookrightarrow L`):* assuming $`A^\flat` is a domain, $`f \ne 0`, $`(p : K)` is not nilpotent,
and {lean}`Nat.card 𝔽_[A, p, f] = p ^ f`, for {lean}`g : K →+* K`, {lean}`σ : L →+* L`, and
{lean}`τ : A →+* A` compatible with {lean}`ι` and {lean}`j`, {lean}`g` fixes all $`(p^f - 1)`-th
roots of unity in {lean}`K` iff {lean}`τ` fixes $`W(\mathbb{F}_{[A, p, f]})` pointwise in
$`A_{\inf}`. -/
theorem fixes_roots_iff_map_map_subtype_eq_of_lift [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : K)) (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) (g : K →+* K)
    (σ : L →+* L) (τ : A →+* A) (hι : ∀ x : K, σ (ι x) = ι (g x))
    (hj : ∀ a : A, σ (j a) = j (τ a)) :
    (∀ ζ : K, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c :=
  fixes_roots_iff_map_map_subtype_eq hf hcard (thetaConstLift ι j h) g (PreTilt.map p τ)
    (map_map_subtype_eq_iff_map_thetaConstLift_eq ι j h hf hp g σ τ hι hj)

end Lift

end TauCeti.Perfectoid.Chart
