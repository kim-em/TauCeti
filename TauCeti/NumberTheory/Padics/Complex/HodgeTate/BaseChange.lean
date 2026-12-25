/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars for Hodge–Tate maps and jumps

Building on {module}`TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we prove that under the
hypotheses of
{forward (full := PadicComplex.hodgeTateMaps.baseChangeEquiv)}`hodgeTateMaps.baseChangeEquiv` (a
base change {name}`IsBaseChange` for $`R'` and $`h`, compatible scalar maps
$`\gamma = \gamma' \circ \operatorname{algebraMap}(R, R')`, eventually fixed scalars $`\gamma' r`,
and pointwise eventual equivariance near $`1`), extension of scalars preserves Hodge–Tate weight
spaces $`\operatorname{hodgeTateMaps}(j, \rho, \gamma, u)` and jumps
$`\operatorname{hodgeTateJump}(j, \rho, \gamma, u)`:

* {forward}`PadicComplex.hodgeTateMaps.baseChangeEquiv`: if $`h`, an $`R`-linear map from $`T` to
  $`T'`, is a base change of $`T` to an $`R`-algebra $`R'` ({name}`IsBaseChange` for $`R'` and
  $`h`), with compatible scalar maps $`\gamma = \gamma' \circ \operatorname{algebraMap}(R, R')`
  (witnessed by an instance of {name}`RingHomCompTriple` for $`\operatorname{algebraMap}(R, R')`,
  $`\gamma'` and $`\gamma`), eventually fixed scalars $`\gamma' r`, and pointwise eventual
  equivariance $`h(\rho(g, x)) = \rho'(g, h(x))` near $`1`, then pullback along $`h` is a
  {name}`PadicAlgCl` $`p`-linear equivalence from
  $`\operatorname{hodgeTateMaps}(j, \rho', \gamma', u)` to
  $`\operatorname{hodgeTateMaps}(j, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.toLinearMap_baseChangeEquiv`,
  {forward (full := PadicComplex.hodgeTateMaps.baseChangeEquiv_apply)}`baseChangeEquiv_apply`,
  {forward (full := PadicComplex.hodgeTateMaps.baseChangeEquiv_symm_apply)}`baseChangeEquiv_symm_apply`,
  and
  {forward (full := PadicComplex.hodgeTateMaps.eq_baseChangeEquiv_symm_iff)}`eq_baseChangeEquiv_symm_iff`:
  pullback identification, forward and inverse evaluation laws, and uniqueness of base-change
  extensions on generators.
* {forward}`PadicComplex.hodgeTateJump_baseChange` and
  {forward}`PadicComplex.hasHodgeTateJumps_baseChange`: under the hypotheses of
  {forward (full := PadicComplex.hodgeTateMaps.baseChangeEquiv)}`hodgeTateMaps.baseChangeEquiv`,
  {name (full := PadicComplex.hodgeTateJump)}`hodgeTateJump` is preserved and, for a given multiset
  $`J`,
  $`\operatorname{HasHodgeTateJumps}(j, \rho', \gamma', J) \iff \operatorname{HasHodgeTateJumps}(j, \rho, \gamma, J)`.
* {forward}`PadicComplex.hodgeTateJump_baseChange_of_isAlgebraic` and
  {forward}`PadicComplex.hasHodgeTateJumps_baseChange_of_isAlgebraic`: for an algebraic
  $`\mathbb{Q}_p`-algebra $`R'` (such as {name}`PadicAlgCl` $`p`) and $`\mathbb{Q}_p`-algebra map
  $`\gamma'` from $`R'` to $`\mathbb{C}_p`, the fixed-scalar hypothesis is discharged automatically
  via {name}`PadicComplex.eventually_comap_smul_algHom_apply`.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994).
* O. Brinon and B. Conrad, _CMI summer school notes on $`p`-adic Hodge theory_ (2009), §2.
* Adapted and generalized from the file grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean in
  grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC): the
  source's lemma on base change of Hodge–Tate jumps.
-/

public section

open Topology Filter Module

namespace PadicComplex

section BaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]}

/-- Extension of scalars for Hodge–Tate weight spaces: if {lean}`h : T →ₗ[R] T'` is a base change to
{lean}`R'` ({lean}`IsBaseChange R' h`), with compatible scalar maps
{lean}`γ = γ'.comp (algebraMap R R')` ({lean}`[RingHomCompTriple (algebraMap R R') γ' γ]`),
eventually fixed scalars $`\gamma' r`, and pointwise eventual equivariance
$`h(\rho(g, x)) = \rho'(g, h(x))` near $`1`, then pullback along {lean}`h` (viewed as an
{lean}`algebraMap R R'`-semilinear map) is a {lean}`PadicAlgCl p`-linear equivalence from
{lean}`hodgeTateMaps j ρ' γ' u` to {lean}`hodgeTateMaps j ρ γ u`. -/
noncomputable def hodgeTateMaps.baseChangeEquiv [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u :=
  let hₛ : T →ₛₗ[algebraMap R R'] T' :=
    h.toSemilinearMapOfCompHom fun r y ↦ (algebraMap_smul R' r y).symm
  have hhₛ : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), hₛ (ρ g x) = ρ' g (hₛ x) := fun x ↦ by
    simpa only [hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using hh x
  let liftHT (f : hodgeTateMaps j ρ γ u) : hodgeTateMaps j ρ' γ' u :=
    ⟨hbc.liftₛₗ γ' f.val, by
      refine mem_hodgeTateMaps_of_span hbc.span_range_eq_top hγ' ?_
      rintro _ ⟨x, rfl⟩
      filter_upwards [hh x, (mem_hodgeTateMaps.mp f.property) x] with g h_eq hw
      have hFrho : hbc.liftₛₗ γ' f.val (ρ' g (h x)) = f.val (ρ g x) := by
        rw [← h_eq, hbc.liftₛₗ_apply]
      simpa only [hbc.liftₛₗ_apply, hFrho] using hw⟩
  LinearEquiv.ofBijective (hodgeTateMaps.pull u hₛ hhₛ) <|
    Function.bijective_iff_has_inverse.mpr
      ⟨liftHT,
        fun f ↦ Subtype.ext <| ((hbc.eq_liftₛₗ_iff γ' _ f.val).mpr fun x ↦ by
          simpa only [LinearMap.comp_apply, hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using
            (congrArg (fun g : T →ₛₗ[γ] ℂ_[p] ↦ g x) (hodgeTateMaps.pull_apply u hₛ hhₛ f)).symm
          ).symm,
        fun f ↦ Subtype.ext <|
          (hodgeTateMaps.pull_apply u hₛ hhₛ (liftHT f)).trans <| LinearMap.ext fun x ↦ by
            simpa only [LinearMap.comp_apply, hₛ, LinearMap.coe_toSemilinearMapOfCompHom] using
              hbc.liftₛₗ_apply γ' f.val x⟩

/-- The underlying linear map of {name}`hodgeTateMaps.baseChangeEquiv` is {name}`hodgeTateMaps.pull`
along {lean}`h` viewed as an {lean}`algebraMap R R'`-semilinear map. -/
theorem hodgeTateMaps.toLinearMap_baseChangeEquiv [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).toLinearMap =
      hodgeTateMaps.pull u (h.toSemilinearMapOfCompHom fun r y ↦ (algebraMap_smul R' r y).symm)
        (fun x ↦ by simpa only [LinearMap.coe_toSemilinearMapOfCompHom] using hh x) := by
  ext f x
  simp only [baseChangeEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]

/-- Forward evaluation of {name}`hodgeTateMaps.baseChangeEquiv`: pulling back a Hodge–Tate map
{lean}`f` on {lean}`T'` evaluates {lean}`f` at {lean}`h x` for each $`x : T`. -/
@[simp]
theorem hodgeTateMaps.baseChangeEquiv_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' γ' u) (x : T) :
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) x = f.val (h x) := by
  rw [← LinearEquiv.coe_toLinearMap, hodgeTateMaps.toLinearMap_baseChangeEquiv]
  simp only [hodgeTateMaps.pull_apply, LinearMap.comp_apply,
    LinearMap.coe_toSemilinearMapOfCompHom]

/-- Inverse restriction law for {name}`hodgeTateMaps.baseChangeEquiv`: extending a Hodge–Tate map
{lean}`f` on {lean}`T` produces a Hodge–Tate map on {lean}`T'` whose value at {lean}`h x` is
{lean}`f.val x`. -/
@[simp]
theorem hodgeTateMaps.baseChangeEquiv_symm_apply [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (x : T) :
    (((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f : hodgeTateMaps j ρ' γ' u) :
      T' →ₛₗ[γ'] ℂ_[p]) (h x) = f.val x := by
  have happly := hodgeTateMaps.baseChangeEquiv_apply u h hbc hγ' hh
    ((hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f) x
  simpa only [LinearEquiv.apply_symm_apply] using happly.symm

/-- A Hodge–Tate map {lean}`g` on {lean}`T'` equals the base-change extension
{lean}`(hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f` if and only if {lean}`g` agrees with
{lean}`f` on the image of {lean}`h`. -/
theorem hodgeTateMaps.eq_baseChangeEquiv_symm_iff [RingHomCompTriple (algebraMap R R') γ' γ]
    (u : ℤ) (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ γ u) (g : hodgeTateMaps j ρ' γ' u) :
    g = (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).symm f ↔
      ∀ x : T, g.val (h x) = f.val x := by
  rw [LinearEquiv.eq_symm_apply, Subtype.ext_iff, LinearMap.ext_iff]
  simp only [hodgeTateMaps.baseChangeEquiv_apply]

/-- Extension of scalars preserves Hodge–Tate jumps: under the hypotheses of
{name}`hodgeTateMaps.baseChangeEquiv`, {lean}`hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_baseChange [RingHomCompTriple (algebraMap R R') γ' γ] (u : ℤ)
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeEquiv u h hbc hγ' hh).finrank_eq

/-- Under the hypotheses of {name}`hodgeTateMaps.baseChangeEquiv`, a multiset {lean}`J` is the
multiset of Hodge–Tate jumps for $`(\rho', \gamma')` if and only if it is for $`(\rho, \gamma)`. -/
theorem hasHodgeTateJumps_baseChange [RingHomCompTriple (algebraMap R R') γ' γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ' J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChange _ h hbc hγ' hh]

end BaseChange

section AlgebraicBaseChange

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [CommRing R'] [Algebra R R']
  [Algebra ℚ_[p] R'] [Algebra.IsAlgebraic ℚ_[p] R']
  [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Module R' T'] [IsScalarTower R R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {ρ' : Representation R' Γ T'} {γ : R →+* ℂ_[p]}

/-- Extension of scalars to an algebraic $`\mathbb{Q}_p`-algebra {lean}`R'` (such as
{lean}`PadicAlgCl p`) preserves Hodge–Tate jumps at every $`\mathbb{Q}_p`-algebra map $`\gamma'`
from $`R'` to $`\mathbb{C}_p`, with no extra fixed-scalar hypothesis on {lean}`γ'`. -/
theorem hodgeTateJump_baseChange_of_isAlgebraic (u : ℤ) (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' (γ' : R' →+* ℂ_[p]) u = hodgeTateJump j ρ γ u :=
  hodgeTateJump_baseChange (γ' := (γ' : R' →+* ℂ_[p])) u h hbc
    (eventually_comap_smul_algHom_apply j γ') hh

/-- Extension of scalars to an algebraic $`\mathbb{Q}_p`-algebra {lean}`R'` (such as
{lean}`PadicAlgCl p`) preserves {name}`HasHodgeTateJumps` at every $`\mathbb{Q}_p`-algebra map
$`\gamma'` from $`R'` to $`\mathbb{C}_p`, with no extra fixed-scalar hypothesis on {lean}`γ'`. -/
theorem hasHodgeTateJumps_baseChange_of_isAlgebraic (γ' : R' →ₐ[ℚ_[p]] ℂ_[p])
    [RingHomCompTriple (algebraMap R R') (γ' : R' →+* ℂ_[p]) γ]
    (h : T →ₗ[R] T') (hbc : IsBaseChange R' h)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' (γ' : R' →+* ℂ_[p]) J ↔ HasHodgeTateJumps j ρ γ J :=
  hasHodgeTateJumps_baseChange (γ' := (γ' : R' →+* ℂ_[p])) h hbc
    (eventually_comap_smul_algHom_apply j γ') hh J

end AlgebraicBaseChange

end PadicComplex
