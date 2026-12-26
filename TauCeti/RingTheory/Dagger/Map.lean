/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Radius
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded coefficient maps on overconvergent power series

A bounded ring homomorphism $`\varphi` from $`R` to $`S` between ultrametric normed commutative
rings, satisfying $`\|\varphi(r)\| \le C \cdot \|r\|`, preserves restrictedness at every radius
$`\rho > 1`. It therefore induces a coefficientwise ring homomorphism
{forward}`TauCeti.Dagger.washnitzerAlgebra.map` of $`\varphi`, from $`R\langle X\rangle^\dagger` to
$`S\langle X\rangle^\dagger`, between the Monsky–Washnitzer algebras, compatible
with the inclusions {forward}`TauCeti.Dagger.washnitzerAlgebra.ofRestricted` and
{forward}`TauCeti.Dagger.washnitzerAlgebra.ofOneLt` from finite polyradii and with
{forward_lean (ns := TauCeti.Dagger.washnitzerAlgebra)}`toTate` into the unit-radius Tate algebras.

For the unit Gauss norms, this map is bounded by the same constant $`C`, hence Lipschitz and
continuous, and is an isometry when $`\varphi` preserves norms. When every scalar in $`S` admits a
lift along $`\varphi` with linear norm control ($`\|r\| \le C' \cdot \|s\|`), lifting coefficients
at a witness radius $`\rho > 1` shows that this map is surjective, so noetherianity of
$`R\langle X\rangle^\dagger` passes to $`S\langle X\rangle^\dagger`.

## Main definitions

* {forward}`TauCeti.Dagger.washnitzerAlgebra.map`: the coefficientwise ring homomorphism from
  $`R\langle X\rangle^\dagger` to $`S\langle X\rangle^\dagger` induced by a bounded ring
  homomorphism $`\varphi` from $`R` to $`S`.

## Main results

* {forward}`TauCeti.Dagger.map_mem_washnitzerAlgebra`: bounded coefficient maps preserve
  overconvergence.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.toTate_map`,
  {forward}`TauCeti.Dagger.washnitzerAlgebra.map_ofRestricted`, and
  {forward}`TauCeti.Dagger.washnitzerAlgebra.map_ofOneLt`: compatibility with
  {forward_lean (ns := TauCeti.Dagger.washnitzerAlgebra)}`toTate` and polyradius inclusions.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.norm_map_le`,
  {forward}`TauCeti.Dagger.washnitzerAlgebra.isometry_map`, and
  {forward}`TauCeti.Dagger.washnitzerAlgebra.continuous_map`: Gauss norm bound, isometric case, and
  continuity.
* {forward}`TauCeti.Dagger.washnitzerAlgebra.exists_map_eq_and_norm_coeff_le` and
  {forward}`TauCeti.Dagger.washnitzerAlgebra.map_surjective`: coefficientwise bounded lifts and
  surjectivity along strict surjections.

## References

* E. Grosse-Klönne, _Rigid analytic spaces with overconvergent structure sheaf_,
  J. reine angew. Math. 519 (2000), §1.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567.
-/

public section

namespace TauCeti.Dagger

open _root_.MvPowerSeries
open TauCeti.MvPowerSeries (restrictedMap coe_restrictedMap coeff_restrictedMap
  norm_restrictedMap_le norm_restrictedMap restrictedMap_renameAlgEquiv
  exists_restrictedMap_eq_and_norm_coeff_le)

variable {σ R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

/-- *Bounded coefficient maps preserve overconvergence.* If {lean}`φ : R →+* S` satisfies
$`\|\varphi(r)\| \le C \cdot \|r\|`, then applying {lean}`φ` coefficientwise maps
$`R\langle X\rangle^\dagger` into $`S\langle X\rangle^\dagger`. -/
theorem map_mem_washnitzerAlgebra (φ : R →+* S) {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖)
    {f : MvPowerSeries σ R} (hf : f ∈ washnitzerAlgebra σ R) :
    _root_.MvPowerSeries.map φ f ∈ washnitzerAlgebra σ S := by
  obtain ⟨ρ, hρ, hf⟩ := mem_washnitzerAlgebra.mp hf
  exact mem_washnitzerAlgebra.mpr ⟨ρ, hρ, isRestricted_map _ φ hφ hf⟩

namespace washnitzerAlgebra

section Map

variable (φ : R →+* S) {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖)

/-- *The coefficientwise map from $`R\langle X\rangle^\dagger` to $`S\langle X\rangle^\dagger`*
induced by a bounded ring homomorphism {lean}`φ : R →+* S` satisfying
$`\|\varphi(r)\| \le C \cdot \|r\|`. -/
noncomputable def map : washnitzerAlgebra σ R →+* washnitzerAlgebra σ S :=
  ((_root_.MvPowerSeries.map φ).comp (washnitzerAlgebra σ R).toSubring.subtype).codRestrict
    (washnitzerAlgebra σ S).toSubring fun f ↦ map_mem_washnitzerAlgebra φ hφ f.property

/-- {name}`washnitzerAlgebra.map` acts as {name}`MvPowerSeries.map` on the underlying formal power
series. -/
@[simp]
theorem coe_map (f : washnitzerAlgebra σ R) :
    (map φ hφ f : MvPowerSeries σ S) = _root_.MvPowerSeries.map φ f :=
  (rfl)

/-- {name}`washnitzerAlgebra.map` applies {lean}`φ` to each coefficient. -/
theorem coeff_map (f : washnitzerAlgebra σ R) (t : σ →₀ ℕ) :
    coeff t (map φ hφ f : MvPowerSeries σ S) = φ (coeff t (f : MvPowerSeries σ R)) := by
  rw [coe_map, _root_.MvPowerSeries.coeff_map]

/-- The induced map on $`W` depends only on {lean}`φ`, not on the chosen norm-bound witness. -/
theorem map_eq_map {C' : ℝ} (hφ' : ∀ r, ‖φ r‖ ≤ C' * ‖r‖) :
    map (σ := σ) φ hφ = map φ hφ' :=
  RingHom.ext fun _ ↦ Subtype.ext (by simp)

/-- An overconvergent series lies in the kernel of {lean}`map φ hφ` iff all its coefficients lie in
the kernel of {lean}`φ`. -/
@[simp]
theorem map_eq_zero_iff (f : washnitzerAlgebra σ R) :
    map φ hφ f = 0 ↔ ∀ t, φ (coeff t (f : MvPowerSeries σ R)) = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ Subtype.ext <| MvPowerSeries.ext fun t ↦ ?_⟩
  · simpa only [coeff_map, ZeroMemClass.coe_zero, map_zero] using
      congrArg (fun g : washnitzerAlgebra σ S ↦ coeff t (g : MvPowerSeries σ S)) h
  · simpa only [coeff_map, ZeroMemClass.coe_zero, map_zero] using h t

/-- {name}`washnitzerAlgebra.map` is functorial under composition of bounded ring homomorphisms. -/
theorem map_comp {T : Type*} [NormedCommRing T] [IsUltrametricDist T] (ψ : S →+* T)
    {C₂ C₃ : ℝ} (hψ : ∀ s, ‖ψ s‖ ≤ C₂ * ‖s‖) (hψφ : ∀ r, ‖ψ.comp φ r‖ ≤ C₃ * ‖r‖) :
    map (σ := σ) (ψ.comp φ) hψφ = (map ψ hψ).comp (map φ hφ) :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- {name}`washnitzerAlgebra.map` sends the constant {lean}`r` to the constant {lean}`φ r`. -/
@[simp]
theorem map_algebraMap (r : R) :
    map (σ := σ) φ hφ (algebraMap R _ r) = algebraMap S _ (φ r) :=
  Subtype.ext (by simp [MvPowerSeries.algebraMap_apply])

/-- {name}`washnitzerAlgebra.map` sends each variable $`X_i` to $`X_i`. -/
@[simp]
theorem map_X (i : σ) : map φ hφ (X σ R i) = X σ S i :=
  Subtype.ext (by simp)

/-- {name}`washnitzerAlgebra.map` sends a multivariate polynomial to its coefficientwise image. -/
@[simp]
theorem map_ofMvPolynomial (p : MvPolynomial σ R) :
    map φ hφ (ofMvPolynomial σ R p) = ofMvPolynomial σ S (MvPolynomial.map φ p) := by
  have h : (map (σ := σ) φ hφ).comp (ofMvPolynomial σ R).toRingHom =
      (ofMvPolynomial σ S).toRingHom.comp (MvPolynomial.map φ) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [← MvPolynomial.algebraMap_eq]) (by simp)
  exact DFunLike.congr_fun h p

/-- {name}`washnitzerAlgebra.map` sends a one-variable polynomial to its coefficientwise image. -/
@[simp]
theorem map_ofPolynomial (p : Polynomial R) :
    map φ hφ (ofPolynomial R p) = ofPolynomial S (Polynomial.map φ p) := by
  have h : (map (σ := Unit) φ hφ).comp (ofPolynomial R).toRingHom =
      (ofPolynomial S).toRingHom.comp (Polynomial.mapRingHom φ) :=
    Polynomial.ringHom_ext
      (fun r ↦ by
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
        rw [← DFunLike.congr_fun Polynomial.algebraMap_eq r,
          ← DFunLike.congr_fun Polynomial.algebraMap_eq (φ r)]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, map_algebraMap])
      (by simp)
  exact DFunLike.congr_fun h p

/-- Composing {name}`washnitzerAlgebra.map` with {name}`toTate` gives {name}`restrictedMap` on
unit-radius Tate algebras. -/
@[simp]
theorem toTate_map (f : washnitzerAlgebra σ R) :
    toTate σ S (map φ hφ f) = restrictedMap φ hφ (toTate σ R f) :=
  Subtype.ext (by simp [coe_restrictedMap])

/-- {name}`toTate` intertwines {name}`washnitzerAlgebra.map` and {name}`restrictedMap` as ring
homomorphisms. -/
theorem toTate_comp_map :
    (toTate σ S).toRingHom.comp (map φ hφ) = (restrictedMap φ hφ).comp (toTate σ R).toRingHom :=
  RingHom.ext (toTate_map φ hφ)

/-- {name}`washnitzerAlgebra.map` commutes with polyradius inclusions {name}`ofRestricted`. -/
@[simp]
theorem map_ofRestricted {c : σ → ℝ} {ρ : ℝ} (hρ : 1 < ρ) (hc : ∀ i, ρ ≤ c i)
    (f : IsRestricted.subring (R := R) c) :
    map φ hφ (ofRestricted hρ hc f) = ofRestricted hρ hc (restrictedMap φ hφ f) :=
  Subtype.ext (by simp [coe_restrictedMap])

/-- {name}`washnitzerAlgebra.map` commutes with finite-variable polyradius inclusions
{name}`ofOneLt`. -/
@[simp]
theorem map_ofOneLt [Finite σ] {c : σ → ℝ} (hc : ∀ i, 1 < c i)
    (f : IsRestricted.subring (R := R) c) :
    map φ hφ (ofOneLt hc f) = ofOneLt hc (restrictedMap φ hφ f) :=
  Subtype.ext (by simp [coe_restrictedMap])

/-- {name}`washnitzerAlgebra.map` commutes with renaming the variables along an equivalence. -/
theorem map_renameAlgEquiv {τ : Type*} (e : σ ≃ τ) (f : washnitzerAlgebra σ R) :
    map φ hφ (renameAlgEquiv e f) = renameAlgEquiv e (map φ hφ f) := by
  apply toTate_injective
  have hL : toTate τ R (renameAlgEquiv e f) =
      IsRestricted.renameAlgEquiv e (fun _ ↦ (1 : ℝ)) (toTate σ R f) :=
    Subtype.ext (by simp)
  have hR : toTate τ S (renameAlgEquiv e (map φ hφ f)) =
      IsRestricted.renameAlgEquiv e (fun _ ↦ (1 : ℝ)) (toTate σ S (map φ hφ f)) :=
    Subtype.ext (by simp [coe_restrictedMap])
  rw [toTate_map, hL, hR, toTate_map, restrictedMap_renameAlgEquiv]

/-- {name}`washnitzerAlgebra.map` increases the unit Gauss norm by at most the bound {name}`C` on
{lean}`φ`. -/
theorem norm_map_le (f : washnitzerAlgebra σ R) : ‖map φ hφ f‖ ≤ C * ‖f‖ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← norm_toTate, ← norm_toTate, toTate_map]
  exact norm_restrictedMap_le φ hφ (toTate σ R f)

/-- A norm-preserving coefficient homomorphism induces a Gauss-norm-preserving map on $`W`. -/
@[simp]
theorem norm_map (hφ' : ∀ r, ‖φ r‖ = ‖r‖) (f : washnitzerAlgebra σ R) :
    ‖map φ hφ f‖ = ‖f‖ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← norm_toTate, ← norm_toTate, toTate_map, norm_restrictedMap φ hφ hφ']

/-- A norm-preserving coefficient homomorphism induces an isometry for the Gauss norms on $`W`. -/
theorem isometry_map (hφ' : ∀ r, ‖φ r‖ = ‖r‖) : Isometry (map (σ := σ) φ hφ) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr (norm_map φ hφ hφ')

/-- Bounded coefficient maps on $`W` are Lipschitz for the unit Gauss norms. -/
theorem lipschitzWith_map : LipschitzWith (Real.toNNReal C) (map (σ := σ) φ hφ) :=
  AddMonoidHomClass.lipschitz_of_bound _ C (norm_map_le φ hφ)

/-- Bounded coefficient maps on $`W` are continuous for the unit Gauss norm topologies. -/
@[continuity]
theorem continuous_map : Continuous (map (σ := σ) φ hφ) :=
  (lipschitzWith_map φ hφ).continuous

/-- *Coefficientwise bounded lifts of overconvergent series.* If every $`s \in S` lifts along
{lean}`φ` to some $`r \in R` with $`\|r\| \le C' \cdot \|s\|`, then every
$`g \in S\langle X\rangle^\dagger` lifts to some $`f \in R\langle X\rangle^\dagger` with the same
bound on every coefficient. -/
theorem exists_map_eq_and_norm_coeff_le {C' : ℝ}
    (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖) (g : washnitzerAlgebra σ S) :
    ∃ f, map φ hφ f = g ∧ ∀ t,
      ‖coeff t (f : MvPowerSeries σ R)‖ ≤ C' * ‖coeff t (g : MvPowerSeries σ S)‖ := by
  obtain ⟨ρ, hρ, hg⟩ := mem_washnitzerAlgebra.mp g.property
  obtain ⟨f₀, hf₀, hcoeff⟩ :=
    exists_restrictedMap_eq_and_norm_coeff_le (c := fun _ : σ ↦ ρ) φ hφ hlift ⟨g, hg⟩
  refine ⟨ofRestricted hρ (fun _ ↦ le_rfl) f₀, ?_, fun t ↦ by simpa using hcoeff t⟩
  rw [map_ofRestricted, hf₀]
  exact Subtype.ext (by simp)

/-- *Surjectivity of {name}`washnitzerAlgebra.map` along a strict surjection.* If every $`s \in S`
lifts along {lean}`φ` to some $`r \in R` with $`\|r\| \le C' \cdot \|s\|`, then
$`R\langle X\rangle^\dagger \to S\langle X\rangle^\dagger` is surjective. -/
theorem map_surjective {C' : ℝ} (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖) :
    Function.Surjective (map (σ := σ) φ hφ) := fun g ↦
  let ⟨f, hf, _⟩ := exists_map_eq_and_norm_coeff_le φ hφ hlift g
  ⟨f, hf⟩

include hφ in
/-- *Noetherianity of $`W` passes along a strict surjection.* If {lean}`φ : R →+* S` is bounded and
admits linearly bounded lifts, then $`S\langle X\rangle^\dagger` is noetherian whenever
$`R\langle X\rangle^\dagger` is. -/
theorem isNoetherianRing_of_surjective {C' : ℝ}
    (hlift : ∀ s, ∃ r, φ r = s ∧ ‖r‖ ≤ C' * ‖s‖)
    [IsNoetherianRing (washnitzerAlgebra σ R)] :
    IsNoetherianRing (washnitzerAlgebra σ S) :=
  _root_.isNoetherianRing_of_surjective _ _ (map φ hφ) (map_surjective φ hφ hlift)

end Map

/-- The identity ring homomorphism induces the identity on $`R\langle X\rangle^\dagger`. -/
@[simp]
theorem map_id {C : ℝ} (hC : ∀ r : R, ‖RingHom.id R r‖ ≤ C * ‖r‖) :
    map (σ := σ) (RingHom.id R) hC = RingHom.id _ :=
  RingHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

end washnitzerAlgebra

end TauCeti.Dagger
