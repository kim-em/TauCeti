/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.Dagger.GaussNorm

import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Affinoid.Restricted
import TauCeti.RingTheory.Dagger.SupSeminorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal extension of homomorphisms from Monsky–Washnitzer to Tate algebras

Let $`K` be a complete nontrivially normed ultrametric field,
$`W_{\sigma} = K\langle X_i\rangle^{\dagger}` the Monsky–Washnitzer algebra in a finite family
$`\sigma` of variables, and $`T_{\sigma} = K\langle X_i\rangle` the unit-radius Tate algebra. This
file proves that the map {name}`TauCeti.Dagger.washnitzerAlgebra.toTate` $`\sigma` $`K`, a
$`K`-algebra homomorphism $`W_{\sigma} \to T_{\sigma}`, is initial among $`K`-algebra homomorphisms
from $`W_{\sigma}` into $`K`-affinoid algebras, with no norm or continuity assumed on the target,
and deduces the corresponding universal property for every presentation quotient
$`W_{\sigma} / I \to T_{\sigma} / I T_{\sigma}`:

* Every classical point of an affinoid algebra $`S` contracts along $`\psi \colon W_{\sigma} \to S`
  to a classical point of $`W_{\sigma}`, where each power-bounded element $`f` has absolute value at
  most $`\|f\| \le 1`. Equipping $`S` with its residue norm
  ({name}`TauCeti.IsAffinoidAlgebra.residueNormedCommRing`), $`|\psi f|\sup \le 1`, so $`\psi f` is
  power-bounded ({name}`TauCeti.IsAffinoidAlgebra.isPowerBounded_iff_supSeminorm_le_one`), in
  particular for $`f = X_i`.
* Restricted evaluation ({name}`TauCeti.IsAffinoidAlgebra.restrictedLift`) gives a $`K`-algebra
  homomorphism $`\Psi \colon T_{\sigma} \to S` sending each $`X_i` to $`\psi X_i`. Because $`S` is
  noetherian and its residue fields $`S / m` at maximal ideals are finite (hence integral) over
  $`K`, $`\Psi` composed with {name}`TauCeti.Dagger.washnitzerAlgebra.toTate` and $`\psi` agree
  globally by {name}`TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_forall_isMaximal_isIntegral`
  ({forward}`TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_isAffinoidAlgebra`).
* Uniqueness on $`T_{\sigma}` and on any quotient $`T_{\sigma} / J` follows from automatic
  continuity into $`S` together with density of $`W_{\sigma}` in $`T_{\sigma}`
  ({name}`TauCeti.IsAffinoidAlgebra.algHom_ext_of_denseRange`).

## Main definitions

* {forward}`TauCeti.Dagger.washnitzerAlgebra.liftToTate`: the unique $`K`-algebra extension
  $`T_{\sigma} \to S` of a homomorphism $`W_{\sigma} \to S` into an affinoid algebra.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.liftToTateQuotient`: the induced $`K`-algebra extension
  $`T_{\sigma} / I T_{\sigma} \to S` of a homomorphism $`W_{\sigma} \to S` vanishing on an ideal
  $`I`.

## Main results

* {forward}`TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_isAffinoidAlgebra`: $`K`-algebra maps out
  of $`W_{\sigma}` into an affinoid algebra are determined by the coordinate variables.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.isPowerBounded_map_of_isAffinoidAlgebra` and
  {forward}`TauCeti.Dagger.washnitzerAlgebra.isPowerBounded_map_X`: any $`K`-algebra map from
  $`W_{\sigma}` into a completely normed affinoid algebra preserves power-bounded elements, in
  particular sending each variable $`X_i` to a power-bounded element.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.tate_algHom_ext_of_isAffinoidAlgebra`,
  {forward}`TauCeti.Dagger.washnitzerAlgebra.tateQuotient_algHom_ext_of_isAffinoidAlgebra`,
  {forward}`TauCeti.Dagger.washnitzerAlgebra.existsUnique_algHom_toTate`, and
  {forward}`TauCeti.Dagger.washnitzerAlgebra.existsUnique_algHom_tateQuotient`: uniqueness and
  universal properties of $`W_{\sigma} \to T_{\sigma}` and
  $`W_{\sigma} / I \to T_{\sigma} / I T_{\sigma}` for affinoid targets.

## References

* E. Grosse-Klönne, _Rigid analytic spaces with overconvergent structure sheaf_,
  J. reine angew. Math. 519 (2000), §1.2 and Theorem 1.7 (1).
* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §6.1.3.

The extension and uniqueness arguments adapt the restricted-series universal property in
{module}`TauCeti.RingTheory.Affinoid.Restricted` and automatic continuity in
{module}`TauCeti.RingTheory.Affinoid.Continuity` and
{module}`TauCeti.RingTheory.Affinoid.QuotientNorm` to Monsky–Washnitzer algebras.
-/

public section

namespace TauCeti.Dagger.washnitzerAlgebra

open _root_.MvPowerSeries

section AlgHomExt

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Finite σ]

/-- *{lean}`K`-algebra homomorphisms from $`W_{\sigma}` into an affinoid algebra are determined by
the variables*, with no continuity assumed. -/
theorem algHom_ext_of_isAffinoidAlgebra {R : Type*} [CommRing R] [Algebra K R]
    (hR : IsAffinoidAlgebra K R) {φ ψ : washnitzerAlgebra σ K →ₐ[K] R}
    (h : ∀ i, φ (X σ K i) = ψ (X σ K i)) : φ = ψ :=
  have := hR.isNoetherianRing
  algHom_ext_of_forall_isMaximal_isIntegral
    (fun m _ ↦ have := hR.finite_quotient_of_isMaximal m; Algebra.IsIntegral.of_finite K _) h

end AlgHomExt

section TateLift

variable {K σ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Finite σ]

local notation "T " α:max => IsRestricted.subring (R := K) (fun _ : α ↦ (1 : ℝ))

/-- Every {lean}`K`-algebra homomorphism from $`W_{\sigma}` into a completely normed affinoid
algebra maps power-bounded elements to power-bounded elements. -/
theorem isPowerBounded_map_of_isAffinoidAlgebra {S : Type*} [NormedCommRing S] [NormedAlgebra K S]
    [IsUltrametricDist S] [CompleteSpace S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) {f : washnitzerAlgebra σ K}
    (hf : Huber.IsPowerBounded f) : Huber.IsPowerBounded (ψ f) := by
  rw [hS.isPowerBounded_iff_supSeminorm_le_one]
  refine supSeminorm_le zero_le_one fun x ↦ ?_
  rw [← hS.pointNorm_maximalSpectrumComap ψ x]
  exact (pointNorm_le_norm _ f).trans (isPowerBounded_iff_norm_le_one.mp hf)

/-- Every {lean}`K`-algebra homomorphism from $`W_{\sigma}` into a completely normed affinoid
algebra maps each coordinate variable to a power-bounded element. -/
theorem isPowerBounded_map_X {S : Type*} [NormedCommRing S] [NormedAlgebra K S]
    [IsUltrametricDist S] [CompleteSpace S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (i : σ) : Huber.IsPowerBounded (ψ (X σ K i)) :=
  isPowerBounded_map_of_isAffinoidAlgebra hS ψ
    (isPowerBounded_iff_norm_le_one.mpr (norm_X i).le)

/-- Two {lean}`K`-algebra homomorphisms from the Tate algebra $`T_{\sigma}` into an affinoid algebra
that agree on $`W_{\sigma}` are equal. No norm or continuity on the target is required. -/
theorem tate_algHom_ext_of_isAffinoidAlgebra {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) {Φ₁ Φ₂ : T σ →ₐ[K] S}
    (h : ∀ f, Φ₁ (toTate σ K f) = Φ₂ (toTate σ K f)) : Φ₁ = Φ₂ :=
  have := (isAffinoidAlgebra_tate (K := K) (σ := σ)).isNoetherianRing
  hS.algHom_ext_of_denseRange denseRange_toTate h

/-- *Extension of homomorphisms along $`W_{\sigma} \subseteq T_{\sigma}`.* Every {lean}`K`-algebra
homomorphism $`\psi \colon W_{\sigma} \to S` into an affinoid algebra extends to a {lean}`K`-algebra
homomorphism $`T_{\sigma} \to S`. -/
noncomputable def liftToTate {S : Type*} [CommRing S] [Algebra K S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) : T σ →ₐ[K] S :=
  letI := Fintype.ofFinite σ
  letI := hS.residueNormedCommRing
  letI := hS.residueNormedAlgebra
  haveI := hS.isUltrametricDist_residueNormedCommRing
  haveI := hS.completeSpace_residueNormedCommRing
  let e := Fintype.equivFin σ
  (isAffinoidAlgebra_self.restrictedLift hS (Algebra.ofId K S)
    (b := fun j ↦ ψ (X σ K (e.symm j)))
    (fun j ↦ isPowerBounded_map_X hS ψ (e.symm j))).comp
    (IsRestricted.renameAlgEquiv e (fun _ ↦ (1 : ℝ))).toAlgHom

/-- {name}`liftToTate` sends each variable $`X_i` of $`T_{\sigma}` to $`\psi (X_i)`. -/
@[simp]
theorem liftToTate_X {S : Type*} [CommRing S] [Algebra K S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (i : σ) :
    liftToTate hS ψ ⟨_root_.MvPowerSeries.X i, isRestricted_X _ i⟩ = ψ (X σ K i) := by
  let := Fintype.ofFinite σ
  let := hS.residueNormedCommRing
  let := hS.residueNormedAlgebra
  have := hS.isUltrametricDist_residueNormedCommRing
  have := hS.completeSpace_residueNormedCommRing
  let e := Fintype.equivFin σ
  have hren := IsRestricted.renameAlgEquiv_X (R := K) e (fun _ ↦ (1 : ℝ)) i
  simp [liftToTate, e, hren]

/-- {name}`liftToTate` restricts to {lean}`ψ` along {name}`toTate`. -/
@[simp]
theorem liftToTate_comp_toTate {S : Type*} [CommRing S] [Algebra K S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) : (liftToTate hS ψ).comp (toTate σ K) = ψ := by
  refine algHom_ext_of_isAffinoidAlgebra hS fun i ↦ ?_
  have hX : toTate σ K (X σ K i) = ⟨_root_.MvPowerSeries.X i, isRestricted_X _ i⟩ :=
    Subtype.ext (by simp)
  simp [hX]

/-- {name}`liftToTate` agrees with {lean}`ψ` on every overconvergent series. -/
@[simp]
theorem liftToTate_toTate {S : Type*} [CommRing S] [Algebra K S] (hS : IsAffinoidAlgebra K S)
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (f : washnitzerAlgebra σ K) :
    liftToTate hS ψ (toTate σ K f) = ψ f :=
  AlgHom.congr_fun (liftToTate_comp_toTate hS ψ) f

/-- *Universal property of {name}`toTate`.* Every {lean}`K`-algebra homomorphism from $`W_{\sigma}`
into an affinoid algebra extends uniquely along $`W_{\sigma} \to T_{\sigma}`. -/
theorem existsUnique_algHom_toTate {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (ψ : washnitzerAlgebra σ K →ₐ[K] S) :
    ∃! Φ : T σ →ₐ[K] S, Φ.comp (toTate σ K) = ψ :=
  ⟨liftToTate hS ψ, liftToTate_comp_toTate hS ψ, fun _ hΦ ↦
    tate_algHom_ext_of_isAffinoidAlgebra hS fun f ↦ by
      rw [← AlgHom.comp_apply, hΦ, liftToTate_toTate]⟩

/-- Two {lean}`K`-algebra homomorphisms from a Tate algebra quotient $`T_{\sigma} / J` into an
affinoid algebra that agree on the image of $`W_{\sigma}` are equal. No norm or continuity on the
target is required. -/
theorem tateQuotient_algHom_ext_of_isAffinoidAlgebra {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) {J : Ideal (T σ)} {Φ₁ Φ₂ : (T σ ⧸ J) →ₐ[K] S}
    (h : ∀ f, Φ₁ (Ideal.Quotient.mk J (toTate σ K f)) =
      Φ₂ (Ideal.Quotient.mk J (toTate σ K f))) : Φ₁ = Φ₂ :=
  Ideal.Quotient.algHom_ext K <|
    tate_algHom_ext_of_isAffinoidAlgebra hS fun f ↦ by simpa using h f

/-- *Extension of homomorphisms to Tate quotients.* Every {lean}`K`-algebra homomorphism
$`\psi \colon W_{\sigma} \to S` into an affinoid algebra that vanishes on an ideal {lean}`I` extends
across $`W_{\sigma} \subseteq T_{\sigma}` and descends to a {lean}`K`-algebra homomorphism
$`T_{\sigma} / I T_{\sigma} \to S`. -/
noncomputable def liftToTateQuotient {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (hI : ∀ f ∈ I, ψ f = 0) :
    (T σ ⧸ I.map (toTate σ K : _ →+* T σ)) →ₐ[K] S :=
  have hker : I.map (toTate σ K : _ →+* T σ) ≤ RingHom.ker (liftToTate hS ψ : T σ →+* S) :=
    Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, liftToTate_toTate,
        hI f hf]
  have h : ∀ g ∈ I.map (toTate σ K : _ →+* T σ), liftToTate hS ψ g = 0 := fun _ hg ↦ by
    simpa only [RingHom.mem_ker, RingHom.coe_coe] using hker hg
  (Ideal.Quotient.liftₐ _ (liftToTate hS ψ) h :)

/-- {name}`liftToTateQuotient` evaluates as {name}`liftToTate` on every quotient class of
$`T_{\sigma}`. -/
@[simp]
theorem liftToTateQuotient_mk {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (hI : ∀ f ∈ I, ψ f = 0) (g : T σ) :
    liftToTateQuotient hS I ψ hI (Ideal.Quotient.mk _ g) = liftToTate hS ψ g :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (Ideal.Quotient.lift_mk _ _ _)

/-- Precomposing {name}`liftToTateQuotient` with {name}`Ideal.Quotient.mkₐ` recovers
{name}`liftToTate`. -/
@[simp]
theorem liftToTateQuotient_comp_mkₐ {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (hI : ∀ f ∈ I, ψ f = 0) :
    (liftToTateQuotient hS I ψ hI).comp (Ideal.Quotient.mkₐ K _) =
      liftToTate hS ψ :=
  AlgHom.ext (liftToTateQuotient_mk hS I ψ hI)

/-- {name}`liftToTateQuotient` evaluates as {lean}`ψ` on the quotient class of {lean}`toTate σ K f`.
-/
theorem liftToTateQuotient_mk_toTate {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (hI : ∀ f ∈ I, ψ f = 0)
    (f : washnitzerAlgebra σ K) :
    liftToTateQuotient hS I ψ hI (Ideal.Quotient.mk _ (toTate σ K f)) = ψ f :=
  (liftToTateQuotient_mk hS I ψ hI _).trans (liftToTate_toTate hS ψ f)

/-- Precomposing {name}`liftToTateQuotient` with the canonical map
$`W_{\sigma} / I \to T_{\sigma} / I T_{\sigma}` of $`K`-algebras recovers
{lean}`Ideal.Quotient.liftₐ I ψ hI`. -/
@[simp]
theorem liftToTateQuotient_comp_quotientMap {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (ψ : washnitzerAlgebra σ K →ₐ[K] S) (hI : ∀ f ∈ I, ψ f = 0) :
    (liftToTateQuotient hS I ψ hI).comp
      (Ideal.quotientMapₐ _ (toTate σ K) Ideal.le_comap_map) =
      Ideal.Quotient.liftₐ I ψ hI :=
  Ideal.Quotient.algHom_ext K (AlgHom.ext (liftToTateQuotient_mk_toTate hS I ψ hI))

/-- *Universal property of $`W_{\sigma} / I \to T_{\sigma} / I T_{\sigma}`.* Every {lean}`K`-algebra
homomorphism from a Monsky–Washnitzer presentation quotient $`W_{\sigma} / I` into an affinoid
algebra extends uniquely along the canonical map $`W_{\sigma} / I \to T_{\sigma} / I T_{\sigma}` of
$`K`-algebras. -/
theorem existsUnique_algHom_tateQuotient {S : Type*} [CommRing S] [Algebra K S]
    (hS : IsAffinoidAlgebra K S) (I : Ideal (washnitzerAlgebra σ K))
    (φ : (washnitzerAlgebra σ K ⧸ I) →ₐ[K] S) :
    ∃! Φ : (T σ ⧸ I.map (toTate σ K : washnitzerAlgebra σ K →+* T σ)) →ₐ[K] S,
      Φ.comp (Ideal.quotientMapₐ _ (toTate σ K) Ideal.le_comap_map) = φ := by
  have hI : ∀ f ∈ I, (φ.comp (Ideal.Quotient.mkₐ K I)) f = 0 := fun f hf ↦ by
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  refine ⟨liftToTateQuotient hS I (φ.comp (Ideal.Quotient.mkₐ K I)) hI,
    Ideal.Quotient.algHom_ext K (by simp [Ideal.Quotient.liftₐ_comp]), fun Φ hΦ ↦ ?_⟩
  · refine tateQuotient_algHom_ext_of_isAffinoidAlgebra hS fun f ↦ ?_
    simpa using AlgHom.congr_fun hΦ (Ideal.Quotient.mk I f)

end TateLift

end TauCeti.Dagger.washnitzerAlgebra
