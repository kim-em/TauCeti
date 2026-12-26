/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax
import TauCeti.RingTheory.AdicCompletion.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness and compatibility of maps out of $`A_{\max}` and $`B^+_{\max}`

Let $`S` be a perfect ring of characteristic $`p` and $`\varepsilon : S`. By
{name (full := TauCeti.Perfectoid.AMax.ringHom_ext)}`AMax.ringHom_ext`, a ring homomorphism out of
$`\operatorname{AMax}(p, \varepsilon)` into a $`p`-adically separated target $`R` is determined by
its values on $`W(S)` and on $`\xi / p`. In particular,
{name (full := TauCeti.Perfectoid.AMax.lift)}`AMax.lift` is the unique ring homomorphism into a
$`p`-adically complete ring with prescribed values on $`W(S)` and $`\xi / p`
({forward (full := TauCeti.Perfectoid.AMax.eq_lift)}`AMax.eq_lift`).

Moreover, for any $`p`-adically separated target $`T`, two ring homomorphisms
$`g_1, g_2 : \operatorname{AMax}(p, \varepsilon) \to T` agreeing on $`W(S)` satisfy
$`(p : T) \cdot g_1(x) = (p : T) \cdot g_2(x)` for every
$`x \in \operatorname{AMax}(p, \varepsilon)`
({forward (full := TauCeti.Perfectoid.AMax.natCast_mul_eq_of_eq_on_wittVector)}`AMax.natCast_mul_eq_of_eq_on_wittVector`):
the subalgebra of $`\operatorname{AMaxPre}(p, \varepsilon) = W(S)[\xi/p]` on which
$`p \cdot g_1 = p \cdot g_2` contains $`W(S)` and $`\xi / p`, hence equals $`\top`, and $`p`-adic
separatedness passes this identity to the completion $`\operatorname{AMax}(p, \varepsilon)`.
Consequently:
* When $`T` is $`p`-torsion-free ({name}`IsSMulRegular` for $`T` and $`(p : T)`), $`g_1 = g_2`
  ({forward (full := TauCeti.Perfectoid.AMax.ringHom_ext_of_isSMulRegular)}`AMax.ringHom_ext_of_isSMulRegular`),
  yielding uniqueness of {name (full := TauCeti.Perfectoid.AMax.frobenius)}`AMax.frobenius`
  ({forward (full := TauCeti.Perfectoid.AMax.eq_frobenius)}`AMax.eq_frobenius`) and Frobenius
  compatibility for presentation maps out of $`\operatorname{AMax}(p, \varepsilon)`
  ({forward (full := TauCeti.Perfectoid.AMax.comp_eq_comp_frobenius)}`AMax.comp_eq_comp_frobenius`).
* After inverting $`p`, $`g_1[1/p] = g_2[1/p]` (via {name}`Localization.awayNatCastMap`) with no
  $`p`-torsion-freeness hypothesis on $`T`
  ({forward (full := TauCeti.Perfectoid.BMaxPlus.awayNatCastMap_eq_of_eq_on_wittVector)}`BMaxPlus.awayNatCastMap_eq_of_eq_on_wittVector`).
  Hence presentation maps out of $`\operatorname{BMaxPlus}(p, \varepsilon)` automatically intertwine
  Frobenius
  ({forward (full := TauCeti.Perfectoid.BMaxPlus.comp_eq_comp_frobenius)}`BMaxPlus.comp_eq_comp_frobenius`)
  and Fontaine's map $`\theta`
  ({forward (full := TauCeti.Perfectoid.BMaxPlus.comp_eq_theta)}`BMaxPlus.comp_eq_theta`) from
  agreement on $`W(S)` alone.

## Main results

* {forward}`TauCeti.Perfectoid.AMax.eq_lift`: uniqueness of
  {name (full := TauCeti.Perfectoid.AMax.lift)}`AMax.lift` from its values on $`W(S)` and
  $`\xi / p`.
* {forward}`TauCeti.Perfectoid.AMax.natCast_mul_eq_of_eq_on_wittVector`: two ring homomorphisms out
  of $`A_{\max}` into a $`p`-adically separated target agreeing on $`W(S)` satisfy
  $`p \cdot g_1(x) = p \cdot g_2(x)`.
* {forward}`TauCeti.Perfectoid.AMax.ringHom_ext_of_isSMulRegular`: two ring homomorphisms out of
  $`A_{\max}` into a $`p`-adically separated, $`p`-torsion-free target agreeing on $`W(S)` are
  equal.
* {forward}`TauCeti.Perfectoid.AMax.eq_frobenius`, {forward}`TauCeti.Perfectoid.AMax.eq_theta`:
  uniqueness of {name (full := TauCeti.Perfectoid.AMax.frobenius)}`AMax.frobenius` and
  {name (full := TauCeti.Perfectoid.AMax.theta)}`AMax.theta`.
* {forward}`TauCeti.Perfectoid.AMax.comp_eq_comp_frobenius`: compatibility of presentation maps out
  of $`A_{\max}` with Frobenius.
* {forward}`TauCeti.Perfectoid.BMaxPlus.awayNatCastMap_eq_of_eq_on_wittVector`: two ring
  homomorphisms out of $`A_{\max}` into a $`p`-adically separated target agreeing on $`W(S)` induce
  equal maps after inverting $`p`.
* {forward}`TauCeti.Perfectoid.BMaxPlus.comp_eq_comp_frobenius`,
  {forward}`TauCeti.Perfectoid.BMaxPlus.comp_eq_theta`: compatibility of localized presentation maps
  out of $`B^+_{\max}` with Frobenius and Fontaine's map $`\theta` from agreement on $`W(S)` alone.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998), §III.
* X. Caruso, _An introduction to $`p`-adic period rings_, arXiv:1908.08424 (2019).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

namespace AMax

/-- Uniqueness of {name}`AMax.lift`: any ring homomorphism {lean}`g : AMax p ε →+* R` into a
{lean}`p`-adically complete ring agreeing with {lean}`f` on $`W(S)` and sending $`\xi / p` to
{lean}`x` equals {lean}`AMax.lift p ε hξ f x hx`. -/
theorem eq_lift (ε : S)
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))
    {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (f : WittVector p S →+* R) (x : R) (hx : f (xi p ε) = (p : R) * x)
    {g : AMax p ε →+* R}
    (hW : ∀ a, g (algebraMap (WittVector p S) (AMax p ε) a) = f a)
    (hX : g (xiDivP p ε) = x) :
    g = lift p ε hξ f x hx :=
  ringHom_ext p ε (fun a ↦ by simp [hW]) (by simp [hX])

/-- If two ring homomorphisms $`g_1, g_2 : \operatorname{AMax}(p, \varepsilon) \to T` into a
{lean}`p`-adically separated ring agree on $`W(S)`, then {lean}`(p : T) * g₁ x = (p : T) * g₂ x` for
every {lean}`x : AMax p ε`. -/
theorem natCast_mul_eq_of_eq_on_wittVector (ε : S) {T : Type*} [CommRing T]
    [IsHausdorff (Ideal.span {(p : T)}) T] {g₁ g₂ : AMax p ε →+* T}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a))
    (x : AMax p ε) : (p : T) * g₁ x = (p : T) * g₂ x := by
  have hpre (y : AMaxPre p ε) :
      (p : T) * g₁ (algebraMap (AMaxPre p ε) (AMax p ε) y) =
        (p : T) * g₂ (algebraMap (AMaxPre p ε) (AMax p ε) y) := by
    refine Algebra.adjoin_induction
      (p := fun z _ ↦ (p : T) * g₁ (algebraMap (AMaxPre p ε) (AMax p ε) z) =
        (p : T) * g₂ (algebraMap (AMaxPre p ε) (AMax p ε) z))
      ?_ ?_ ?_ ?_ (AMaxPre.adjoin_xiDivP_eq_top p ε ▸ Algebra.mem_top : y ∈ _)
    · rintro _ rfl
      simpa only [algebraMap_xiDivP, ← natCast_mul_xiDivP, map_mul, map_natCast] using hW (xi p ε)
    · intro a
      rw [← IsScalarTower.algebraMap_apply, hW]
    · intro a b _ _ ha hb
      simp only [map_add, mul_add, ha, hb]
    · intro a b _ _ ha hb
      simp only [map_mul]
      linear_combination g₁ (algebraMap (AMaxPre p ε) (AMax p ε) b) * ha +
        g₂ (algebraMap (AMaxPre p ε) (AMax p ε) a) * hb
  exact AdicCompletion.mul_eq_of_comp_mul_eq (Submodule.fg_span_singleton (p : AMaxPre p ε))
    (map_span_natCast_le_comap p ε g₁) (map_span_natCast_le_comap p ε g₂) (p : T) hpre x

/-- Two ring homomorphisms out of {lean}`AMax p ε` into a {lean}`p`-adically separated,
{lean}`p`-torsion-free target that agree on $`W(S)` are equal: $`p \cdot (\xi / p) = \xi` determines
the image of $`\xi / p`. -/
theorem ringHom_ext_of_isSMulRegular (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    {g₁ g₂ : AMax p ε →+* R}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a)) : g₁ = g₂ :=
  RingHom.ext fun x ↦ hp (by simpa only [smul_eq_mul] using
    natCast_mul_eq_of_eq_on_wittVector p ε hW x)

/-- {lean}`AMax.frobenius p ε` is the unique ring endomorphism of {lean}`AMax p ε` extending
{lean}`WittVector.frobeniusEquiv p S` on $`W(S)`. -/
theorem eq_frobenius (ε : S) {ψ : AMax p ε →+* AMax p ε}
    (hW : ∀ a, ψ (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a)) :
    ψ = frobenius p ε :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by
    rw [hW, frobenius_algebraMap]

/-- Any ring homomorphism {lean}`f : AMax p ε →+* R` into a {lean}`p`-adically separated,
{lean}`p`-torsion-free ring intertwines {lean}`AMax.frobenius p ε` with any endomorphism
{lean}`ψ : R →+* R` that agrees with {lean}`WittVector.frobeniusEquiv p S` on $`W(S)`. -/
theorem comp_eq_comp_frobenius (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
    (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    ψ.comp f = f.comp (frobenius p ε) :=
  ringHom_ext_of_isSMulRegular p ε hp fun a ↦ by
    simp only [RingHom.comp_apply, frobenius_algebraMap, hW]

/-- Uniqueness of {name}`AMax.theta`: any ring homomorphism {lean}`g : AMax p ε →+* A` agreeing with
{lean}`WittVector.fontaineTheta A p` on $`W(A^\flat)` and killing $`\xi / p` equals
{lean}`AMax.theta p ε hξ hθ`. -/
theorem eq_theta {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {g : AMax p ε →+* A}
    (hW : ∀ a, g (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a) =
      WittVector.fontaineTheta A p a)
    (hX : g (xiDivP p ε) = 0) :
    g = theta p ε hξ hθ := by
  rw [theta_def]
  exact eq_lift p ε hξ (WittVector.fontaineTheta A p) 0 (by simp [hθ]) hW hX

end AMax

namespace BMaxPlus

/-- Two ring homomorphisms $`g_1, g_2 : \operatorname{AMax}(p, \varepsilon) \to T` into a
{lean}`p`-adically separated target {lean}`T` agreeing on $`W(S)` induce the same homomorphism after
inverting {lean}`p` (with no {lean}`p`-torsion-freeness hypothesis on {lean}`T`). -/
theorem awayNatCastMap_eq_of_eq_on_wittVector (ε : S) {T : Type*} [CommRing T]
    [IsHausdorff (Ideal.span {(p : T)}) T] {g₁ g₂ : AMax p ε →+* T}
    (hW : ∀ a, g₁ (algebraMap (WittVector p S) (AMax p ε) a) =
      g₂ (algebraMap (WittVector p S) (AMax p ε) a)) :
    Localization.awayNatCastMap p g₁ = Localization.awayNatCastMap p g₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap]
  refine (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : T))
    (p : T)).mul_left_cancel ?_
  rw [← map_mul, ← map_mul, AMax.natCast_mul_eq_of_eq_on_wittVector p ε hW x]

/-- Compatibility of localized presentation maps out of $`B^+_{\max}` with Frobenius: if
{lean}`f : AMax p ε →+* R` and {lean}`ψ : R →+* R` intertwine {lean}`WittVector.frobeniusEquiv p S`
on $`W(S)` into a {lean}`p`-adically separated target {lean}`R`, then $`f[1/p]` intertwines
{name}`BMaxPlus.frobenius` with $`\psi[1/p]`. -/
theorem comp_eq_comp_frobenius (ε : S) {R : Type*} [CommRing R]
    [IsHausdorff (Ideal.span {(p : R)}) R] (f : AMax p ε →+* R) (ψ : R →+* R)
    (hW : ∀ a, ψ (f (algebraMap (WittVector p S) (AMax p ε) a)) =
      f (algebraMap (WittVector p S) (AMax p ε) (frobeniusEquiv p S a))) :
    (Localization.awayNatCastMap p ψ).comp (Localization.awayNatCastMap p f) =
      (Localization.awayNatCastMap p f).comp (frobenius p ε) := by
  rw [frobenius_def, ← Localization.awayNatCastMap_comp, ← Localization.awayNatCastMap_comp]
  exact awayNatCastMap_eq_of_eq_on_wittVector p ε fun a ↦ by
    simp only [RingHom.comp_apply, AMax.frobenius_algebraMap, hW]

/-- Compatibility of localized presentation maps out of $`B^+_{\max}` with Fontaine's map $`\theta`:
agreement with {lean}`WittVector.fontaineTheta A p` on $`W(A^\flat)` suffices after inverting
{lean}`p`.
-/
theorem comp_eq_theta {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : WittVector.fontaineTheta A p (xi p ε) = 0)
    {R : Type*} [CommRing R] (f : AMax p ε →+* R) (θR : R →+* A)
    (hW : ∀ a, θR (f (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a)) =
      WittVector.fontaineTheta A p a) :
    (Localization.awayNatCastMap p θR).comp (Localization.awayNatCastMap p f) =
      theta p ε hξ hθ := by
  rw [theta_def, ← Localization.awayNatCastMap_comp]
  exact awayNatCastMap_eq_of_eq_on_wittVector p ε fun a ↦ by
    simp only [RingHom.comp_apply, AMax.theta_algebraMap, hW]

end BMaxPlus

end TauCeti.Perfectoid
