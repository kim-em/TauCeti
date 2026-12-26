/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum

import TauCeti.Topology.Algebra.Ring.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficientwise maps of restricted power series

A bounded ring homomorphism $`\varphi : R \to S` of ultrametric normed rings,
$`\|\varphi r\| \le C \|r\|`, maps restricted series at any polyradius $`c` to restricted series
coefficientwise, giving a ring homomorphism $`R\{X/c\} \to S\{X/c\}`. At unit polyradius $`c = 1`,
mere continuity of $`\varphi` suffices: coefficients tend to $`0` along the cofinite filter, so
their images under a continuous ring homomorphism also tend to $`0`, giving a continuous ring
homomorphism from $`R\langle X\rangle` to $`S\langle X\rangle` even when $`\varphi` is not Lipschitz
for the norms (for instance, a continuous homomorphism of adic normed rings). Likewise a bounded
additive homomorphism $`\psi : S \to R` induces a Lipschitz additive map
{forward}`TauCeti.MvPowerSeries.restrictedAddMap` (applied to ψ and hψ) from $`S\{X/c\}` to
$`R\{X/c\}`, giving a continuous additive right inverse when $`\psi` is a right inverse to
$`\varphi`.

If $`\varphi` is bounded and _strictly_ surjective, that is, every $`s \in S` lifts to some $`r`
with $`\|r\| \le C' \|s\|`, then lifting every coefficient shows that $`R\{X/c\} \to S\{X/c\}` is
surjective. The norm control is what makes the lifted coefficients still tend to zero.

Combined with the identification $`R\{X/c, Y/d\} \cong R\{Y/d\}\{X/c\}` of
{name}`TauCeti.MvPowerSeries.restrictedSumEquiv`, this gives the form in which noetherianity passes
to restricted series over a strict quotient of a ring of restricted series: if
$`\psi : R\{Y/d\} \to S` is bounded and strictly surjective and $`R\{X/c, Y/d\}` is noetherian, then
$`S\{X/c\}` is noetherian, being a quotient of $`R\{Y/d\}\{X/c\} \cong R\{X/c, Y/d\}`. This is how
Kedlaya deduces the noetherianity of $`B^I\{X/c\}` for the interval rings $`B^I` of the
Fargues–Fontaine curve from that of restricted series over the radius rings $`A^r` (Kedlaya, Theorem
3.2), through presentations of $`B^I` as strict quotients of $`A^r\{Y\}` (Kedlaya, Lemma 4.9).

## Main definitions

* {forward}`TauCeti.MvPowerSeries.restrictedMap`: the coefficientwise map from $`R\{X/c\}` to
  $`S\{X/c\}` induced by a bounded ring homomorphism from $`R` to $`S`.
* {forward}`TauCeti.MvPowerSeries.restrictedMapOfContinuous`: the coefficientwise map from
  $`R\langle X\rangle` to $`S\langle X\rangle` on unit-radius restricted series induced by any
  continuous ring homomorphism from $`R` to $`S`.
* {forward}`TauCeti.MvPowerSeries.restrictedAddMap`: the Lipschitz additive map from $`S\{X/c\}` to
  $`R\{X/c\}` induced by a bounded additive map from $`S` to $`R`.

## Main results

* {forward}`TauCeti.MvPowerSeries.restrictedMap_id` and
  {forward}`TauCeti.MvPowerSeries.restrictedMap_comp`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` is functorial.
* {forward}`TauCeti.MvPowerSeries.restrictedMap_algebraMap`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` sends constants to
  constants.
* {forward}`TauCeti.MvPowerSeries.restrictedMap_polynomialToRestricted`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` sends polynomials to their
  coefficientwise images.
* {forward}`TauCeti.MvPowerSeries.restrictedMap_renameAlgEquiv`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` commutes with renaming the
  variables.
* {forward}`TauCeti.MvPowerSeries.coe_restrictedSumEquiv_restrictedMap`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` commutes with the iteration
  $`R\{X/c, Y/d\} \cong R\{Y/d\}\{X/c\}`.
* {forward}`TauCeti.MvPowerSeries.norm_restrictedMap_le` and
  {forward}`TauCeti.MvPowerSeries.norm_restrictedMap_le_of_norm_le`:
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` is bounded by the same
  constant, and contractive when $`\varphi` is contractive.
* {forward}`TauCeti.MvPowerSeries.norm_restrictedMap` and
  {forward}`TauCeti.MvPowerSeries.isometry_restrictedMap`: a norm-preserving $`\varphi` induces an
  isometry for the Gauss norms.
* {forward}`TauCeti.MvPowerSeries.restrictedMap_eq_zero_iff`,
  {forward}`TauCeti.MvPowerSeries.mem_ker_restrictedMap_iff`,
  {forward}`TauCeti.MvPowerSeries.restrictedMap_injective`, and
  {forward}`TauCeti.MvPowerSeries.isClosed_ker_restrictedMap`: the coefficientwise kernel formula,
  injectivity from coefficient injectivity, and closedness of the kernel.
* {forward}`TauCeti.MvPowerSeries.continuous_restrictedMap`: continuity for the Gauss norm
  topologies.
* {forward}`TauCeti.MvPowerSeries.continuous_restrictedMapOfContinuous` and
  {forward}`TauCeti.MvPowerSeries.restrictedMapOfContinuous_eq_restrictedMap`: Gauss-norm continuity
  of {forward (full := TauCeti.MvPowerSeries.restrictedMapOfContinuous)}`restrictedMapOfContinuous`
  and agreement with {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` when
  $`\varphi` is Lipschitz-bounded.
* {forward}`TauCeti.MvPowerSeries.restrictedAddMap_eq_zero_iff`,
  {forward}`TauCeti.MvPowerSeries.restrictedAddMap_injective`,
  {forward}`TauCeti.MvPowerSeries.restrictedAddMap_id`,
  {forward}`TauCeti.MvPowerSeries.restrictedAddMap_comp`,
  {forward}`TauCeti.MvPowerSeries.restrictedAddMap_toAddMonoidHom`,
  {forward}`TauCeti.MvPowerSeries.restrictedAddMap_algebraMap`,
  {forward}`TauCeti.MvPowerSeries.norm_restrictedAddMap_le`,
  {forward}`TauCeti.MvPowerSeries.continuous_restrictedAddMap`, and
  {forward}`TauCeti.MvPowerSeries.rightInverse_restrictedAddMap`: kernel, injectivity,
  functoriality, compatibility with
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap`, constant action,
  Gauss-norm bound, continuity, and right inverse property of
  {forward (full := TauCeti.MvPowerSeries.restrictedAddMap)}`restrictedAddMap`.
* {forward}`TauCeti.MvPowerSeries.exists_map_eq_and_norm_coeff_le` and
  {forward}`TauCeti.MvPowerSeries.exists_restrictedMap_eq_and_norm_coeff_le`: coefficientwise
  bounded lifts.
* {forward}`TauCeti.MvPowerSeries.restrictedMap_surjective` and
  {forward}`TauCeti.MvPowerSeries.surjective_of_restrictedMap_surjective`: a strictly surjective
  $`\varphi` induces a surjection $`R\{X/c\} \to S\{X/c\}`, and conversely surjectivity of
  {forward (full := TauCeti.MvPowerSeries.restrictedMap)}`restrictedMap` forces $`\varphi` to be
  surjective.
* {forward}`TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring_of_surjective`: if
  $`R\{X/c\}` is noetherian, so is $`S\{X/c\}`.
* {forward}`TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring_of_surjective_of_sumElim`:
  if $`\psi : R\{Y/d\} \to S` is bounded and strictly surjective and $`R\{X/c, Y/d\}` is noetherian,
  then $`S\{X/c\}` is noetherian.

## References

* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567; arXiv:1410.5160v3, Theorem 3.2, Lemma 4.9, Theorem 4.10 and Remark 4.11.
-/

public section

namespace TauCeti.MvPowerSeries

open Filter _root_.MvPowerSeries
open scoped Topology

section Map

variable {σ R S : Type*} [NormedRing R] [IsUltrametricDist R] [NormedRing S] [IsUltrametricDist S]
  {c : σ → ℝ} (φ : R →+* S) {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖)

/-- *The coefficientwise map from $`R\{X/c\}` to $`S\{X/c\}`* induced by a bounded ring homomorphism
{lean}`φ : R →+* S`, $`\|\varphi r\| \le C \|r\|`. -/
noncomputable def restrictedMap :
    IsRestricted.subring (R := R) c →+* IsRestricted.subring (R := S) c :=
  ((MvPowerSeries.map φ).comp (IsRestricted.subring (R := R) c).subtype).codRestrict _
    -- `MvPowerSeries.map φ f` is definitionally `fun t ↦ φ (coeff t f)`, which is the series
    -- that `isRestricted_map` shows to be restricted.
    fun f ↦ isRestricted_map c φ hφ f.property

/-- {name}`restrictedMap` acts as {name}`MvPowerSeries.map` on the underlying series. -/
theorem coe_restrictedMap (f : IsRestricted.subring (R := R) c) :
    (restrictedMap φ hφ f : MvPowerSeries σ S) = MvPowerSeries.map φ f := (rfl)

/-- {name}`restrictedMap` acts on each coefficient by {lean}`φ`. -/
@[simp]
theorem coeff_restrictedMap (f : IsRestricted.subring (R := R) c) (t : σ →₀ ℕ) :
    coeff t (restrictedMap φ hφ f : MvPowerSeries σ S) = φ (coeff t (f : MvPowerSeries σ R)) := by
  rw [coe_restrictedMap, coeff_map]

/-- The kernel of a bounded coefficient map consists exactly of the series with every
coefficient in the coefficient kernel. -/
@[simp]
theorem restrictedMap_eq_zero_iff (f : IsRestricted.subring (R := R) c) :
    restrictedMap φ hφ f = 0 ↔
      ∀ t, φ (coeff t (f : MvPowerSeries σ R)) = 0 := by
  constructor
  · intro h t
    have ht := congrArg (fun g : IsRestricted.subring (R := S) c ↦
      coeff t (g : MvPowerSeries σ S)) h
    simpa only [coeff_restrictedMap, ZeroMemClass.coe_zero, map_zero] using ht
  · intro h
    apply Subtype.ext
    ext t
    simpa only [coeff_restrictedMap, ZeroMemClass.coe_zero, map_zero] using h t

/-- The kernel of {name}`restrictedMap` consists of the restricted series whose coefficients all lie
in {lean}`RingHom.ker φ`. -/
theorem mem_ker_restrictedMap_iff (f : IsRestricted.subring (R := R) c) :
    f ∈ RingHom.ker (restrictedMap φ hφ) ↔
      ∀ t, coeff t (f : MvPowerSeries σ R) ∈ RingHom.ker φ := by
  simp only [RingHom.mem_ker, restrictedMap_eq_zero_iff]

/-- An injective bounded coefficient homomorphism induces an injective homomorphism on restricted
series at every polyradius. -/
theorem restrictedMap_injective (hφinj : Function.Injective φ) :
    Function.Injective (restrictedMap (c := c) φ hφ) :=
  _root_.MvPowerSeries.Restricted.map_injective c hφ hφinj

/-- The identity induces the identity on restricted series. -/
@[simp]
theorem restrictedMap_id {C : ℝ} (hC : ∀ r : R, ‖RingHom.id R r‖ ≤ C * ‖r‖) :
    restrictedMap (c := c) (RingHom.id R) hC = RingHom.id _ :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem restrictedMap_comp {T : Type*} [NormedRing T] [IsUltrametricDist T] (ψ : S →+* T)
    {C₂ C₃ : ℝ} (hψ : ∀ s, ‖ψ s‖ ≤ C₂ * ‖s‖) (hψφ : ∀ r, ‖ψ.comp φ r‖ ≤ C₃ * ‖r‖) :
    restrictedMap (c := c) (ψ.comp φ) hψφ = (restrictedMap ψ hψ).comp (restrictedMap φ hφ) :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- Applying two induced maps in turn is applying the map induced by the composite. -/
@[simp]
theorem restrictedMap_restrictedMap {T : Type*} [NormedRing T] [IsUltrametricDist T]
    (ψ : S →+* T) {C₂ : ℝ} (hψ : ∀ s, ‖ψ s‖ ≤ C₂ * ‖s‖) (f : IsRestricted.subring (R := R) c) :
    restrictedMap ψ hψ (restrictedMap φ hφ f) =
      restrictedMap (ψ.comp φ) (C := max C₂ 0 * C) (fun r ↦ by
        rw [mul_assoc]
        exact (hψ (φ r)).trans <| (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
          (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_left (hφ r) (le_max_right C₂ 0)) f :=
  Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- {name}`restrictedMap` does not increase the Gauss norm by more than the bound on {lean}`φ`. -/
theorem norm_restrictedMap_le [∀ i, Fact (0 < c i)]
    (f : IsRestricted.subring (R := R) c) :
    ‖restrictedMap φ hφ f‖ ≤ C * ‖f‖ := by
  apply norm_le_mul_of_norm_coeff_le
  intro t
  rw [coeff_restrictedMap]
  exact hφ _

/-- If {lean}`φ` is contractive, {lean}`restrictedMap φ hφ` is contractive regardless of the
auxiliary bound {name}`C` used to construct it. -/
theorem norm_restrictedMap_le_of_norm_le [∀ i, Fact (0 < c i)] (hφ1 : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (f : IsRestricted.subring (R := R) c) :
    ‖restrictedMap φ hφ f‖ ≤ ‖f‖ := by
  have h1' : ∀ a, ‖φ a‖ ≤ 1 * ‖a‖ := fun a ↦ by simpa only [one_mul] using hφ1 a
  have heq : restrictedMap (c := c) φ hφ f = restrictedMap φ h1' f :=
    Subtype.ext (by simp only [coe_restrictedMap])
  simpa only [heq, one_mul] using norm_restrictedMap_le φ h1' f

/-- A norm-preserving coefficient map preserves the Gauss norm. -/
@[simp]
theorem norm_restrictedMap [∀ i, Fact (0 < c i)] (hφ' : ∀ r, ‖φ r‖ = ‖r‖)
    (f : IsRestricted.subring (R := R) c) :
    ‖restrictedMap φ hφ f‖ = ‖f‖ :=
  norm_eq_of_norm_coeff_eq fun t ↦ by rw [coeff_restrictedMap, hφ']

/-- A norm-preserving coefficient map is an isometry for the Gauss norms. -/
theorem isometry_restrictedMap [∀ i, Fact (0 < c i)] (hφ' : ∀ r, ‖φ r‖ = ‖r‖) :
    Isometry (restrictedMap (c := c) φ hφ) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr (norm_restrictedMap φ hφ hφ')

/-- Bounded coefficient maps are Lipschitz for the Gauss norm. -/
theorem lipschitzWith_restrictedMap [∀ i, Fact (0 < c i)] :
    LipschitzWith (Real.toNNReal C) (restrictedMap (c := c) φ hφ) :=
  AddMonoidHomClass.lipschitz_of_bound _ C (norm_restrictedMap_le φ hφ)

/-- Bounded coefficient maps are continuous for the Gauss norm topologies. -/
@[continuity]
theorem continuous_restrictedMap [∀ i, Fact (0 < c i)] :
    Continuous (restrictedMap (c := c) φ hφ) :=
  (lipschitzWith_restrictedMap (c := c) φ hφ).continuous

/-- At positive polyradii, the kernel of {name}`restrictedMap` is closed for the Gauss norm
topology. -/
instance isClosed_ker_restrictedMap [∀ i, Fact (0 < c i)] :
    IsClosed (RingHom.ker (restrictedMap (c := c) φ hφ) : Set (IsRestricted.subring (R := R) c)) :=
  RingHom.isClosed_ker (continuous_restrictedMap φ hφ)

/-- A uniform bound for coefficient lifts along {lean}`φ : R →+* S` gives a restricted preimage for
{lean}`MvPowerSeries.map φ` with the same bound at each coefficient. Neither a forward norm bound on
{lean}`φ` nor positivity of the polyradii or completeness of the coefficient rings is required. -/
theorem exists_map_eq_and_norm_coeff_le {C' : ℝ}
    (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖)
    (g : IsRestricted.subring (R := S) c) :
    ∃ f : IsRestricted.subring (R := R) c,
      MvPowerSeries.map φ (f : MvPowerSeries σ R) = g ∧ ∀ t,
        ‖coeff t (f : MvPowerSeries σ R)‖ ≤ C' * ‖coeff t (g : MvPowerSeries σ S)‖ := by
  choose r hr hrn using hlift
  -- Mathlib's bounded coefficient-family construction allows a nonlinear choice of lifts.
  let f : MvPowerSeries σ R := fun t ↦ r (coeff t (g : MvPowerSeries σ S))
  have hcoeff (t : σ →₀ ℕ) : coeff t f = r (coeff t (g : MvPowerSeries σ S)) := (rfl)
  have hf : IsRestricted c f := isRestricted_map c r hrn g.property
  refine ⟨⟨f, hf⟩, ?_, fun t ↦ by simpa only [hcoeff] using hrn _⟩
  ext t
  rw [coeff_map, hcoeff]
  exact hr _

/-- A uniform bound for coefficient lifts gives a restricted lift with the same bound at
each coefficient. This does not require positive radii or complete coefficient rings. -/
theorem exists_restrictedMap_eq_and_norm_coeff_le {C' : ℝ}
    (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖)
    (g : IsRestricted.subring (R := S) c) :
    ∃ f, restrictedMap φ hφ f = g ∧ ∀ t,
      ‖coeff t (f : MvPowerSeries σ R)‖ ≤ C' * ‖coeff t (g : MvPowerSeries σ S)‖ := by
  obtain ⟨f, hf, hcoeff⟩ := exists_map_eq_and_norm_coeff_le φ hlift g
  exact ⟨f, Subtype.ext hf, hcoeff⟩

/-- *Restricted series along a strict surjection.* If every $`s \in S` lifts along {lean}`φ` to some
$`r` with $`\|r\| \le C' \|s\|`, then every restricted series over {lean}`S` lifts coefficientwise
to a restricted series over {lean}`R`, so $`R\{X/c\} \to S\{X/c\}` is surjective. -/
theorem restrictedMap_surjective {C' : ℝ} (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖) :
    Function.Surjective (restrictedMap (c := c) φ hφ) := by
  intro g
  obtain ⟨f, hf, -⟩ := exists_restrictedMap_eq_and_norm_coeff_le φ hφ hlift g
  exact ⟨f, hf⟩

/-- If {lean}`restrictedMap φ hφ` is surjective at some polyradius {lean}`c`, then {lean}`φ` is
surjective. -/
theorem surjective_of_restrictedMap_surjective
    (hsurj : Function.Surjective (restrictedMap (c := c) φ hφ)) :
    Function.Surjective φ := by
  intro b
  obtain ⟨f, hf⟩ := hsurj ⟨_root_.MvPowerSeries.C b, isRestricted_C c b⟩
  refine ⟨coeff 0 (f : MvPowerSeries σ R), ?_⟩
  simpa only [coeff_restrictedMap, coeff_zero_eq_constantCoeff_apply, constantCoeff_C] using
    congrArg (fun g : IsRestricted.subring (R := S) c ↦ coeff 0 (g : MvPowerSeries σ S)) hf

end Map

section AdditiveLift

variable {σ R S : Type*} [NormedRing R] [IsUltrametricDist R]
  [NormedRing S] [IsUltrametricDist S] {c : σ → ℝ}
  (ψ : S →+ R) {L : ℝ} (hψ : ∀ b, ‖ψ b‖ ≤ L * ‖b‖)

/-- *Continuous additive lift of restricted series.* A bounded additive map {lean}`ψ : S →+ R` acts
coefficientwise on restricted series ({name}`MvPowerSeries.Restricted.mapAdditive` typed on
{name}`IsRestricted.subring`), giving an additive homomorphism from $`S\{X/c\}` to $`R\{X/c\}` with
the same Gauss-norm bound at positive polyradii. -/
noncomputable def restrictedAddMap :
    IsRestricted.subring (R := S) c →+ IsRestricted.subring (R := R) c :=
  _root_.MvPowerSeries.Restricted.mapAdditive c ψ hψ

/-- {name}`restrictedAddMap` applies {lean}`ψ` to each coefficient. -/
@[simp]
theorem coeff_restrictedAddMap (g : IsRestricted.subring (R := S) c) (t : σ →₀ ℕ) :
    coeff t (restrictedAddMap ψ hψ g : MvPowerSeries σ R) =
      ψ (coeff t (g : MvPowerSeries σ S)) :=
  _root_.MvPowerSeries.Restricted.coeff_val_mapAdditive c ψ hψ g t

/-- {name}`restrictedAddMap` vanishes on a restricted series if and only if {lean}`ψ` vanishes on
every coefficient. -/
@[simp]
theorem restrictedAddMap_eq_zero_iff (g : IsRestricted.subring (R := S) c) :
    restrictedAddMap ψ hψ g = 0 ↔ ∀ t, ψ (coeff t (g : MvPowerSeries σ S)) = 0 := by
  constructor
  · intro h t
    have ht := congrArg (fun f : IsRestricted.subring (R := R) c ↦
      coeff t (f : MvPowerSeries σ R)) h
    simpa only [coeff_restrictedAddMap, ZeroMemClass.coe_zero, map_zero] using ht
  · intro h
    apply Subtype.ext
    ext t
    simpa only [coeff_restrictedAddMap, ZeroMemClass.coe_zero, map_zero] using h t

/-- An injective bounded additive homomorphism induces an injective additive homomorphism on
restricted series at every polyradius. -/
theorem restrictedAddMap_injective (hψinj : Function.Injective ψ) :
    Function.Injective (restrictedAddMap (c := c) ψ hψ) := fun _ _ h ↦
  Subtype.ext <| MvPowerSeries.ext fun t ↦ hψinj <| by
    simpa only [coeff_restrictedAddMap] using
      congrArg (fun f : IsRestricted.subring (R := R) c ↦ coeff t (f : MvPowerSeries σ R)) h

/-- The identity additive homomorphism induces the identity on restricted series. -/
@[simp]
theorem restrictedAddMap_id {L : ℝ} (hL : ∀ r : R, ‖AddMonoidHom.id R r‖ ≤ L * ‖r‖) :
    restrictedAddMap (c := c) (AddMonoidHom.id R) hL = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- The additive map induced by a composite is the composite of the induced additive maps. -/
theorem restrictedAddMap_comp {T : Type*} [NormedRing T] [IsUltrametricDist T] (χ : R →+ T)
    {L₂ L₃ : ℝ} (hχ : ∀ r, ‖χ r‖ ≤ L₂ * ‖r‖) (hχψ : ∀ s, ‖χ.comp ψ s‖ ≤ L₃ * ‖s‖) :
    restrictedAddMap (c := c) (χ.comp ψ) hχψ =
      (restrictedAddMap χ hχ).comp (restrictedAddMap ψ hψ) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- Applying two induced additive maps in turn is applying the map induced by the composite. -/
@[simp]
theorem restrictedAddMap_restrictedAddMap {T : Type*} [NormedRing T] [IsUltrametricDist T]
    (χ : R →+ T) {L₂ : ℝ} (hχ : ∀ r, ‖χ r‖ ≤ L₂ * ‖r‖) (g : IsRestricted.subring (R := S) c) :
    restrictedAddMap χ hχ (restrictedAddMap ψ hψ g) =
      restrictedAddMap (χ.comp ψ) (L := max L₂ 0 * L) (fun s ↦ by
        rw [mul_assoc]
        exact (hχ (ψ s)).trans <| (mul_le_mul_of_nonneg_right (le_max_left L₂ 0)
          (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_left (hψ s) (le_max_right L₂ 0)) g :=
  Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- On the underlying additive homomorphism of a bounded ring homomorphism, {name}`restrictedAddMap`
agrees with {name}`restrictedMap`. -/
@[simp]
theorem restrictedAddMap_toAddMonoidHom (φ : R →+* S) {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) :
    restrictedAddMap (c := c) (φ : R →+ S) hφ = (restrictedMap (c := c) φ hφ : _ →+ _) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- {name}`restrictedAddMap` satisfies the same norm bound as the coefficient additive map. -/
theorem norm_restrictedAddMap_le [∀ i, Fact (0 < c i)] (g : IsRestricted.subring (R := S) c) :
    ‖restrictedAddMap ψ hψ g‖ ≤ L * ‖g‖ := by
  refine norm_le_mul_of_norm_coeff_le fun t ↦ ?_
  rw [coeff_restrictedAddMap]
  exact hψ _

/-- {name}`restrictedAddMap` is Lipschitz for the Gauss norm. -/
theorem lipschitzWith_restrictedAddMap [∀ i, Fact (0 < c i)] :
    LipschitzWith (Real.toNNReal L) (restrictedAddMap (c := c) ψ hψ) :=
  AddMonoidHomClass.lipschitz_of_bound _ L (norm_restrictedAddMap_le ψ hψ)

/-- {name}`restrictedAddMap` is continuous for the Gauss norm topologies. -/
@[continuity]
theorem continuous_restrictedAddMap [∀ i, Fact (0 < c i)] :
    Continuous (restrictedAddMap (c := c) ψ hψ) :=
  (lipschitzWith_restrictedAddMap (c := c) ψ hψ).continuous

/-- A bounded additive right inverse {lean}`ψ` to {lean}`φ` induces an additive right inverse to
{lean}`restrictedMap φ hφ`. -/
theorem rightInverse_restrictedAddMap (φ : R →+* S) {C : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ C * ‖a‖)
    (hinv : Function.RightInverse ψ φ) :
    Function.RightInverse (restrictedAddMap (c := c) ψ hψ) (restrictedMap (c := c) φ hφ) :=
  fun g ↦ Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    rw [coeff_restrictedMap, coeff_restrictedAddMap, hinv]

end AdditiveLift

section Algebra

variable {σ R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S]
  [IsUltrametricDist S] {c : σ → ℝ}

/-- {name}`restrictedAddMap` sends the constant {lean}`s` to the constant {lean}`ψ s`. -/
@[simp]
theorem restrictedAddMap_algebraMap (ψ : S →+ R) {L : ℝ} (hψ : ∀ s, ‖ψ s‖ ≤ L * ‖s‖) (s : S) :
    restrictedAddMap (c := c) ψ hψ (algebraMap S _ s) = algebraMap R _ (ψ s) :=
  Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    rw [coeff_restrictedAddMap, coe_algebraMap_isRestrictedSubring_apply,
      coe_algebraMap_isRestrictedSubring_apply]
    by_cases ht : t = 0
    · simp [ht]
    · simp [coeff_C_of_ne_zero ht]

variable (φ : R →+* S) {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖)

/-- {name}`restrictedMap` sends the constant {lean}`r` to the constant {lean}`φ r`. -/
@[simp]
theorem restrictedMap_algebraMap (r : R) :
    restrictedMap (c := c) φ hφ (algebraMap R _ r) = algebraMap S _ (φ r) :=
  Subtype.ext (by simp [coe_restrictedMap])

/-- {name}`restrictedMap` sends a polynomial to its coefficientwise image under {lean}`φ`. -/
@[simp]
theorem restrictedMap_polynomialToRestricted (p : MvPolynomial σ R) :
    restrictedMap φ hφ (TauCeti.MvPowerSeries.polynomialToRestricted c p) =
      TauCeti.MvPowerSeries.polynomialToRestricted c (MvPolynomial.map φ p) :=
  Subtype.ext (by ext t; simp [coe_restrictedMap, MvPolynomial.coeff_map])

/-- Bounded coefficient maps commute with renaming the variables along an equivalence. -/
theorem restrictedMap_renameAlgEquiv {τ : Type*} (e : τ ≃ σ)
    (f : IsRestricted.subring (R := R) (c ∘ e)) :
    restrictedMap φ hφ (IsRestricted.renameAlgEquiv e c f) =
      IsRestricted.renameAlgEquiv e c (restrictedMap φ hφ f) :=
  Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    simp only [coeff_restrictedMap, IsRestricted.coeff_renameAlgEquiv]

/-- Iteration commutes with bounded coefficient maps: the iterated series of the coefficientwise
image of {lean}`f` under {lean}`φ : R →+* S` is the image of the iterated series of {lean}`f` under
the coefficientwise map from $`R\{Y/d\}` to $`S\{Y/d\}` induced by {lean}`φ`. -/
theorem coe_restrictedSumEquiv_restrictedMap {τ : Type*} {d : τ → ℝ} [∀ i, Fact (0 < c i)]
    [∀ j, Fact (0 < d j)] (f : IsRestricted.subring (R := R) (Sum.elim c d)) :
    (restrictedSumEquiv (restrictedMap φ hφ f) :
        MvPowerSeries σ (IsRestricted.subring (R := S) d)) =
      map (restrictedMap φ hφ)
        (restrictedSumEquiv f : MvPowerSeries σ (IsRestricted.subring (R := R) d)) := by
  refine MvPowerSeries.ext fun a ↦ Subtype.ext <| MvPowerSeries.ext fun b ↦ ?_
  simp [coeff_map]

end Algebra

section Noetherian

variable {σ τ R S : Type*} {c : σ → ℝ}

/-- *Noetherianity of restricted series passes along a strict surjection.* If {lean}`φ : R →+* S` is
bounded and every $`s \in S` lifts to some $`r` with $`\|r\| \le C' \|s\|`, then $`S\{X/c\}` is
noetherian whenever $`R\{X/c\}` is. -/
theorem isNoetherianRing_isRestricted_subring_of_surjective [NormedRing R] [IsUltrametricDist R]
    [NormedRing S] [IsUltrametricDist S] (φ : R →+* S) {C C' : ℝ}
    (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖)
    [IsNoetherianRing (IsRestricted.subring (R := R) c)] :
    IsNoetherianRing (IsRestricted.subring (R := S) c) :=
  isNoetherianRing_of_surjective _ _ (restrictedMap φ hφ) (restrictedMap_surjective φ hφ hlift)

/-- *Restricted series over a strict quotient of a ring of restricted series.* Let
$`\psi : R\{Y/d\} \to S` be a bounded ring homomorphism such that every $`s \in S` lifts to some
$`f` with $`\|f\| \le C' \|s\|`. If the ring $`R\{X/c, Y/d\}` of restricted series in both families
of variables is noetherian, then so is $`S\{X/c\}`: it is a quotient of
$`R\{Y/d\}\{X/c\} \cong R\{X/c, Y/d\}`. -/
theorem isNoetherianRing_isRestricted_subring_of_surjective_of_sumElim [NormedCommRing R]
    [IsUltrametricDist R] [NormedRing S] [IsUltrametricDist S] [∀ i, Fact (0 < c i)] {d : τ → ℝ}
    [∀ j, Fact (0 < d j)] (ψ : IsRestricted.subring (R := R) d →+* S) {C C' : ℝ}
    (hψ : ∀ f, ‖ψ f‖ ≤ C * ‖f‖) (hlift : ∀ s, ∃ f, ψ f = s ∧ ‖f‖ ≤ C' * ‖s‖)
    [IsNoetherianRing (IsRestricted.subring (R := R) (Sum.elim c d))] :
    IsNoetherianRing (IsRestricted.subring (R := S) c) :=
  have : IsNoetherianRing (IsRestricted.subring (R := IsRestricted.subring (R := R) d) c) :=
    isNoetherianRing_of_ringEquiv _ restrictedSumEquiv
  isNoetherianRing_isRestricted_subring_of_surjective ψ hψ hlift

end Noetherian

section ContinuousMap

local notation:max "Tate" σ':max R':max => IsRestricted.subring (R := R') (fun _ : σ' ↦ 1)

variable {σ R S : Type*} [NormedRing R] [IsUltrametricDist R] [NormedRing S] [IsUltrametricDist S]

omit [IsUltrametricDist R] [IsUltrametricDist S] in
/-- A map continuous at $`0` with {lean}`π 0 = 0` preserves unit-radius restricted power series. -/
theorem isRestricted_one_map_of_continuousAt {π : R → S} (hπ : ContinuousAt π 0) (hπ₀ : π 0 = 0)
    {f : MvPowerSeries σ R} (hf : IsRestricted (fun _ : σ ↦ 1) f) :
    IsRestricted (fun _ : σ ↦ 1) (fun t ↦ π (coeff t f) : MvPowerSeries σ S) := by
  have h0 : Tendsto (fun t : σ →₀ ℕ ↦ coeff t f) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [IsRestricted] using hf)
  simpa [IsRestricted] using tendsto_zero_iff_norm_tendsto_zero.mp ((hπ₀ ▸ hπ.tendsto).comp h0)

/-- *Coefficientwise map from $`R\langle X\rangle` to $`S\langle X\rangle` induced by any continuous
ring homomorphism {lean}`φ`.* -/
noncomputable def restrictedMapOfContinuous {φ : R →+* S} (hφ : Continuous φ) :
    Tate σ R →+* Tate σ S :=
  ((MvPowerSeries.map φ).comp (Tate σ R).subtype).codRestrict _
    fun f ↦ isRestricted_one_map_of_continuousAt hφ.continuousAt (map_zero φ) f.property

/-- {name}`restrictedMapOfContinuous` acts as {name}`MvPowerSeries.map` on the underlying power
series. -/
theorem coe_restrictedMapOfContinuous {φ : R →+* S} (hφ : Continuous φ) (f : Tate σ R) :
    (restrictedMapOfContinuous hφ f : MvPowerSeries σ S) = MvPowerSeries.map φ f := (rfl)

/-- {name}`restrictedMapOfContinuous` applies {lean}`φ` to every coefficient. -/
@[simp] theorem coeff_restrictedMapOfContinuous {φ : R →+* S} (hφ : Continuous φ) (f : Tate σ R)
    (t : σ →₀ ℕ) : coeff t (restrictedMapOfContinuous hφ f : MvPowerSeries σ S) =
      φ (coeff t (f : MvPowerSeries σ R)) := by rw [coe_restrictedMapOfContinuous, coeff_map]

/-- {lean}`restrictedMapOfContinuous hφ f = 0` iff {lean}`φ` vanishes on every coefficient of
{lean}`f`. -/
@[simp] theorem restrictedMapOfContinuous_eq_zero_iff {φ : R →+* S} (hφ : Continuous φ)
    (f : Tate σ R) : restrictedMapOfContinuous hφ f = 0 ↔
      ∀ t, φ (coeff t (f : MvPowerSeries σ R)) = 0 := by
  simp only [Subtype.ext_iff, MvPowerSeries.ext_iff, coeff_restrictedMapOfContinuous,
    ZeroMemClass.coe_zero, map_zero]

/-- {name}`restrictedMapOfContinuous` preserves each coordinate variable
{lean}`(X i : MvPowerSeries σ R)`. -/
@[simp] theorem restrictedMapOfContinuous_X {φ : R →+* S} (hφ : Continuous φ) (i : σ) :
    restrictedMapOfContinuous hφ ⟨X i, isRestricted_X _ i⟩ = ⟨X i, isRestricted_X _ i⟩ :=
  Subtype.ext (by simp [coe_restrictedMapOfContinuous])

/-- The identity homomorphism induces the identity on unit-radius restricted power series. -/
@[simp] theorem restrictedMapOfContinuous_id :
    restrictedMapOfContinuous (σ := σ) (φ := RingHom.id R) continuous_id = RingHom.id _ :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- {name}`restrictedMapOfContinuous` is functorial under composition of continuous ring
homomorphisms. -/
theorem restrictedMapOfContinuous_comp {T : Type*} [NormedRing T] [IsUltrametricDist T]
    {φ : R →+* S} {ψ : S →+* T} (hφ : Continuous φ) (hψ : Continuous ψ) :
    restrictedMapOfContinuous (σ := σ) (φ := ψ.comp φ) (hψ.comp hφ) =
      (restrictedMapOfContinuous hψ).comp (restrictedMapOfContinuous hφ) :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- Applying two continuous coefficient maps in turn applies the map induced by the composite. -/
@[simp] theorem restrictedMapOfContinuous_restrictedMapOfContinuous {T : Type*} [NormedRing T]
    [IsUltrametricDist T] {φ : R →+* S} {ψ : S →+* T} (hφ : Continuous φ) (hψ : Continuous ψ)
    (f : Tate σ R) : restrictedMapOfContinuous hψ (restrictedMapOfContinuous hφ f) =
      restrictedMapOfContinuous (φ := ψ.comp φ) (hψ.comp hφ) f :=
  Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- Under a multiplicative norm bound, {name}`restrictedMapOfContinuous` agrees with
{name}`restrictedMap`. -/
theorem restrictedMapOfContinuous_eq_restrictedMap {φ : R →+* S} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ r, ‖φ r‖ ≤ C * ‖r‖) : restrictedMapOfContinuous (σ := σ) hφ = restrictedMap φ hC :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by
    simp [coeff_restrictedMapOfContinuous, coeff_restrictedMap]

/-- *A continuous ring homomorphism induces a continuous map on unit-radius restricted series.* -/
@[continuity] theorem continuous_restrictedMapOfContinuous {φ : R →+* S} (hφ : Continuous φ) :
    Continuous (restrictedMapOfContinuous (σ := σ) hφ) := by
  refine continuous_of_continuousAt_zero (restrictedMapOfContinuous (σ := σ) hφ) ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := 0)) ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun f hf ↦ ?_⟩
  rw [dist_zero_right] at hf ⊢; refine norm_lt_iff.mpr fun t ↦ ?_
  simpa [coeff_restrictedMapOfContinuous, dist_zero_right, map_zero] using
    hφδ (by simpa only [dist_zero_right] using (norm_coeff_le_norm f t).trans_lt hf)

/-- {name}`restrictedMapOfContinuous` sends the constant {lean}`r` to the constant {lean}`φ r`. -/
@[simp] theorem restrictedMapOfContinuous_algebraMap {R S : Type*} [NormedCommRing R]
    [IsUltrametricDist R] [NormedCommRing S] [IsUltrametricDist S] {φ : R →+* S} (hφ : Continuous φ)
    (r : R) : restrictedMapOfContinuous (σ := σ) hφ (algebraMap R _ r) = algebraMap S _ (φ r) :=
  Subtype.ext (by simp [coe_restrictedMapOfContinuous])

/-- {name}`restrictedMapOfContinuous` sends a polynomial to its coefficientwise image under
{lean}`φ`. -/
@[simp] theorem restrictedMapOfContinuous_polynomialToRestricted {R S : Type*} [NormedCommRing R]
    [IsUltrametricDist R] [NormedCommRing S] [IsUltrametricDist S] {φ : R →+* S} (hφ : Continuous φ)
    (p : MvPolynomial σ R) :
    restrictedMapOfContinuous hφ (polynomialToRestricted (fun _ : σ ↦ 1) p) =
      polynomialToRestricted (fun _ : σ ↦ 1) (MvPolynomial.map φ p) :=
  Subtype.ext (by ext t; simp [coe_restrictedMapOfContinuous, MvPolynomial.coeff_map])

end ContinuousMap

end TauCeti.MvPowerSeries
