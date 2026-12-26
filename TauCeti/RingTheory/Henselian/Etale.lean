/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Unramified.LocalStructure

import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of étale algebras over a Henselian local ring

Let $`R` be a Henselian local ring with residue field $`k`, and let $`S` be an étale $`R`-algebra.
Reducing modulo the maximal ideal is a bijection from $`R`-algebra maps $`S \to R` to $`R`-algebra
maps $`S \to k` ({forward}`TauCeti.HenselianLocalRing.comp_bijective`): every $`k`-point of $`S`
lifts uniquely to an $`R`-point. This is one of the equivalent characterisations of Henselian local
rings, and the analogue for the maximal ideal of {name}`Algebra.FormallyEtale.comp_bijective`, where
the ideal is square-zero. It is the case of the Henselian pair $`(R, \mathfrak{m}_R)` of
{name}`TauCeti.HenselianRing.comp_bijective`, since $`k` is $`R / \mathfrak{m}_R` by definition.

In terms of prime ideals, an $`R`-algebra retraction $`\tau : S \to R` cuts out the prime
$`\mathfrak{q} = \tau^{-1}(\mathfrak{m}_R)` lying over $`\mathfrak{m}_R` with
$`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` bijective; conversely, over a Henselian local
ring every such prime of an étale $`R`-algebra comes from a unique $`R`-algebra retraction
({forward}`TauCeti.HenselianLocalRing.existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective`),
and this property characterises Henselian local rings
({forward}`TauCeti.HenselianLocalRing.tfae_etale`).

## Main results

* {forward}`TauCeti.HenselianLocalRing.comp_bijective`: over a Henselian local ring, $`R`-points of
  an étale algebra are in bijection with its points over the residue field.
* {forward}`TauCeti.HenselianLocalRing.existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective`:
  for a prime $`\mathfrak{q}` of an étale $`R`-algebra over $`\mathfrak{m}_R` with
  $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` surjective, there is a unique $`R`-algebra
  retraction $`\tau : S \to R` with $`\tau^{-1}(\mathfrak{m}_R) = \mathfrak{q}`.
* {forward}`TauCeti.HenselianLocalRing.tfae_etale`: equivalence of {name}`HenselianLocalRing` for
  $`R`, $`\operatorname{HenselianRing}(R, \operatorname{maximalIdeal}(R))`, lifting of residue-field
  points of étale $`R`-algebras, and unique retractions at primes over $`\mathfrak{m}_R` with
  trivial residue field extension (Stacks, Tag 04GG).
* {forward}`TauCeti.HenselianLocalRing.comp_bijective_of_algebra`: the relative form for an étale
  algebra over an arbitrary base $`R` and a Henselian local $`R`-algebra $`S`.
* {forward}`TauCeti.HenselianLocalRing.existsUnique_aeval_eq_zero`: general multivariate Hensel's
  lemma for a finite system $`f : \iota \to \operatorname{MvPolynomial}(\iota, A)` vanishing at a
  residue-field point $`a_0` with invertible Jacobian determinant, proved via
  {forward (full := TauCeti.HenselianLocalRing.comp_bijective)}`comp_bijective` on the Jacobian
  localization of $`\operatorname{MvPolynomial}(\iota, A) / (f(i))`.
* {forward}`TauCeti.HenselianLocalRing.exists_eq_aeval`: fixed-point corollary for a finite system
  $`x(i) = p(i)(x)` whose constant and linear coefficients lie in $`\operatorname{maximalIdeal}(A)`.

## References

* [Stacks Project, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), characterisations of
  Henselian local rings by sections of étale algebras.
* [Stacks Project, Lemma 10.153.11, Tag 08HQ](https://stacks.math.columbia.edu/tag/08HQ), unique
  lifting of residue field points of an étale algebra to a Henselian local algebra over an
  arbitrary base.

## Provenance

{forward}`TauCeti.HenselianLocalRing.exists_eq_aeval` is adapted from the multivariate Hensel
lifting lemma used in
[src/Lib/Cohomology/ProperBaseChange/LineCharts.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cohomology/ProperBaseChange/LineCharts.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
proved here via {forward}`TauCeti.HenselianLocalRing.comp_bijective`.
-/

public section

open _root_.IsLocalRing TauCeti.IsLocalRing Polynomial TensorProduct

universe u

namespace TauCeti

namespace HenselianLocalRing

section Henselian

variable {R S : Type*} [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S]

/-- Over a Henselian local ring {lean}`R`, reduction modulo the maximal ideal is a bijection from
the {lean}`R`-points of an étale {lean}`R`-algebra {lean}`S` to its points over the residue field:
every {lean}`R`-algebra map $`S \to k` lifts uniquely to an {lean}`R`-algebra map $`S \to R`.
Compare {name}`Algebra.FormallyEtale.comp_bijective`, the same statement for square-zero ideals over
an arbitrary base. -/
@[stacks 04GG "sections of étale algebras through a residue field point"]
theorem comp_bijective [Algebra.Etale R S] :
    Function.Bijective
      ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  HenselianRing.comp_bijective (maximalIdeal R)

/-- Every residue-field point {lean}`ψ : S →ₐ[R] ResidueField R` of an étale {lean}`R`-algebra over
a Henselian local ring {lean}`R` lifts to a unique {lean}`R`-algebra retraction $`\varphi` in
{lean}`S →ₐ[R] R`. -/
@[stacks 04GG "unique lift of a residue field point"]
theorem existsUnique_algHom_comp_eq [Algebra.Etale R S] (ψ : S →ₐ[R] ResidueField R) :
    ∃! φ : S →ₐ[R] R, (Algebra.ofId R (ResidueField R)).comp φ = ψ :=
  comp_bijective.existsUnique ψ

/-- Over a Henselian local ring {lean}`R`, every prime {lean}`𝔮` of an étale {lean}`R`-algebra
{lean}`S` lying over $`\mathfrak{m}_R` such that $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})`
is surjective is the preimage of $`\mathfrak{m}_R` under a unique {lean}`R`-algebra retraction
$`\tau` in {lean}`S →ₐ[R] R`. -/
@[stacks 04GG "(1) ⇒ (8)"]
theorem existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective [Algebra.Etale R S]
    {𝔮 : Ideal S} [𝔮.IsPrime] (h𝔮 : 𝔮.comap (algebraMap R S) = maximalIdeal R)
    (hκ : Function.Surjective
      (Ideal.ResidueField.map (maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm)) :
    ∃! τ : S →ₐ[R] R, (maximalIdeal R).comap τ = 𝔮 := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_residueField_ker_eq h𝔮 hκ
  obtain ⟨τ, hτ, _⟩ := existsUnique_algHom_comp_eq ψ
  have hτ_comap : (maximalIdeal R).comap τ = 𝔮 := by
    rw [← τ.ker_residue_comp_eq_comap_maximalIdeal, hτ, hψ]
  refine ⟨τ, hτ_comap, fun τ' hτ' ↦
    comp_bijective.1 (AlgHom.ker_injective_of_surjective residue_surjective ?_)⟩
  beta_reduce
  rw [τ'.ker_residue_comp_eq_comap_maximalIdeal, τ.ker_residue_comp_eq_comap_maximalIdeal,
    hτ', hτ_comap]

/-- Over a Henselian local ring {lean}`R`, a prime {lean}`𝔮` of an étale {lean}`R`-algebra {lean}`S`
lying over $`\mathfrak{m}_R` is cut out by an {lean}`R`-algebra retraction $`\tau` in
{lean}`S →ₐ[R] R` if and only if $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` is bijective. -/
@[stacks 04GG "(8)"]
theorem exists_algHom_comap_maximalIdeal_iff [Algebra.Etale R S] {𝔮 : Ideal S} [𝔮.IsPrime]
    (h𝔮 : 𝔮.comap (algebraMap R S) = maximalIdeal R) :
    (∃ τ : S →ₐ[R] R, (maximalIdeal R).comap τ = 𝔮) ↔
      Function.Bijective
        (Ideal.ResidueField.map (maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm) :=
  ⟨fun ⟨_, hτ⟩ ↦ Ideal.ResidueField.map_bijective_of_comap hτ h𝔮,
    fun hκ ↦
      (existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective h𝔮
        hκ.surjective).exists⟩

end Henselian

/-- *Étale retraction characterisations of Henselian local rings.* For a local ring {lean}`R`, the
following are equivalent:
1. {lean}`R` is a Henselian local ring;
2. $`(R, \mathfrak{m}_R)` is a Henselian pair;
3. for every étale {lean}`R`-algebra $`S`, reduction modulo $`\mathfrak{m}_R` is a bijection
   from $`R`-algebra maps $`S \to R` to $`R`-algebra maps from $`S` to {lean}`ResidueField R`;
4. for every étale {lean}`R`-algebra $`S`, every {lean}`R`-algebra map from $`S` to
   {lean}`ResidueField R` lifts to an $`R`-algebra map $`S \to R`;
5. for every étale {lean}`R`-algebra $`S` and prime $`\mathfrak{q}` over $`\mathfrak{m}_R` with
   $`\kappa(\mathfrak{m}_R) \to \kappa(\mathfrak{q})` bijective, there is a unique {lean}`R`-algebra
   retraction $`\tau : S \to R` with $`\tau^{-1}(\mathfrak{m}_R) = \mathfrak{q}`. -/
@[stacks 04GG]
theorem tfae_etale (R : Type u) [CommRing R] [_root_.IsLocalRing R] :
    List.TFAE
      [HenselianLocalRing R,
        HenselianRing R (maximalIdeal R),
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S],
          Function.Bijective
            ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R),
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S],
          Function.Surjective
            ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R),
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S] (𝔮 : Ideal S) [𝔮.IsPrime]
          (h𝔮 : 𝔮.comap (algebraMap R S) = maximalIdeal R),
          Function.Bijective
            (Ideal.ResidueField.map (maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm) →
            ∃! τ : S →ₐ[R] R, (maximalIdeal R).comap τ = 𝔮] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ HenselianRing.henselianLocalRing R
  tfae_have 1 → 3 := fun _ _ _ _ _ ↦ comp_bijective
  tfae_have 3 → 4 := fun h S _ _ _ ↦ (h S).surjective
  tfae_have 1 → 5 := fun _ _ _ _ _ _ _ h𝔮 hκ ↦
    existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective h𝔮 hκ.surjective
  tfae_have 5 → 4 := by
    intro h S _ _ _ ψ
    have : (RingHom.ker (ψ : S →+* ResidueField R)).IsPrime := RingHom.ker_isPrime _
    have h𝔮 := ψ.comap_ker_residueField
    obtain ⟨τ, hτ, -⟩ := h S (RingHom.ker (ψ : S →+* ResidueField R)) h𝔮
      (ψ.residueFieldMap_bijective_of_ker_eq rfl h𝔮)
    refine ⟨τ, AlgHom.ker_injective_of_surjective residue_surjective ?_⟩
    beta_reduce
    rw [τ.ker_residue_comp_eq_comap_maximalIdeal, hτ]
  tfae_have 4 → 2 := by
    intro h
    let := Ideal.Quotient.field (maximalIdeal R)
    let e : (R ⧸ maximalIdeal R) ≃ₐ[R] ResidueField R :=
      (residueFieldAlgEquivOfSurjective (Ideal.Quotient.mkₐ_surjective R (maximalIdeal R))).symm
    refine henselianRing_iff_forall_comp_surjective.mpr fun A _ _ _ ψ ↦ ?_
    obtain ⟨φ, hφ⟩ := h A (e.toAlgHom.comp ψ)
    refine ⟨φ, AlgHom.ext fun a ↦ e.injective ?_⟩
    rw [AlgHom.comp_apply,
      residueFieldAlgEquivOfSurjective_symm_apply
        (Ideal.Quotient.mkₐ_surjective R (maximalIdeal R)),
      ← ResidueField.algebraMap_eq]
    exact AlgHom.congr_fun hφ a
  tfae_finish

section Relative

variable {R S A : Type*} [CommRing R] [CommRing S] [HenselianLocalRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra.Etale R A]

/-- The relative form of {name}`comp_bijective`: for a Henselian local {lean}`R`-algebra {lean}`S`
and an étale {lean}`R`-algebra {lean}`A`, reduction modulo the maximal ideal of {lean}`S` is a
bijection from {lean}`R`-algebra maps $`A \to S` to {lean}`R`-algebra maps $`A \to \kappa(S)`. The
base is arbitrary; {name}`comp_bijective` is the case $`S = R`. -/
@[stacks 08HQ "relative form, over an arbitrary base"]
theorem comp_bijective_of_algebra :
    Function.Bijective
      ((IsScalarTower.toAlgHom R S (ResidueField S)).comp :
        (A →ₐ[R] S) → A →ₐ[R] ResidueField S) :=
  -- `ResidueField S` is `S ⧸ maximalIdeal S` by definition.
  HenselianRing.comp_bijective_of_algebra (maximalIdeal S)

end Relative

section Multivariate

open _root_.Algebra MvPolynomial

private theorem existsUnique_aeval_eq_zero_univ.{w} {A : Type w} [CommRing A]
    [HenselianLocalRing A] {ι : Type w} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι A}
    {a₀ : ι → ResidueField A} (h0 : ∀ i : ι, MvPolynomial.aeval a₀ (f i) = 0)
    (hjac : IsUnit (Matrix.of fun i j ↦ MvPolynomial.aeval a₀ (MvPolynomial.pderiv j (f i))).det) :
    ∃! x : ι → A, (∀ i, residue A (x i) = a₀ i) ∧ ∀ i, MvPolynomial.aeval x (f i) = 0 := by
  let Q := MvPolynomial ι A ⧸ Ideal.span (Set.range f)
  let Z : PreSubmersivePresentation A Q ι ι :=
    PreSubmersivePresentation.naive (v := f) _ Function.injective_id
  let L : PreSubmersivePresentation Q (Localization.Away Z.jacobian) PUnit PUnit :=
    PreSubmersivePresentation.localizationAway _ Z.jacobian
  have hL : IsUnit (L.comp Z).jacobian := by
    simp [L, Algebra.smul_def, IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away Z.jacobian) Z.jacobian]
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A (Localization.Away Z.jacobian) :=
    SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨L.comp Z, hL⟩ (tsub_self _)
  -- The residue-field point `a₀` gives a `k`-point of `Q` at which `Z.jacobian` is a unit.
  let ev₀ : MvPolynomial ι A →ₐ[A] ResidueField A := MvPolynomial.aeval a₀
  have hker : ∀ a ∈ Ideal.span (Set.range f), ev₀ a = 0 := fun _ ha ↦
    RingHom.mem_ker.mp (Ideal.span_le.2 (Set.range_subset_iff.2 h0) ha)
  let πQ : Q →ₐ[A] ResidueField A := Ideal.Quotient.liftₐ _ ev₀ hker
  have hunit : IsUnit (πQ Z.jacobian) := by
    rw [Z.jacobian_eq_jacobiMatrix_det]
    have hdet : πQ (algebraMap Z.Ring Q Z.jacobiMatrix.det) = ev₀ Z.jacobiMatrix.det :=
      Ideal.Quotient.liftₐ_apply _ ev₀ hker Z.jacobiMatrix.det
    rw [hdet, ev₀.map_det, ← Matrix.det_transpose]
    convert hjac using 2
    ext i j
    exact congrArg ev₀ (Z.jacobiMatrix_apply j i)
  -- Lift the residue-field section across the étale localization via `comp_bijective`.
  let π : Localization.Away Z.jacobian →ₐ[A] ResidueField A :=
    IsLocalization.Away.liftAlgHom Z.jacobian hunit
  obtain ⟨σ, hσ, hσ_uniq⟩ := TauCeti.HenselianLocalRing.existsUnique_algHom_comp_eq
    (R := A) (S := Localization.Away Z.jacobian) π
  let toLoc : Q →ₐ[A] Localization.Away Z.jacobian :=
    IsScalarTower.toAlgHom A Q (Localization.Away Z.jacobian)
  let σQ : Q →ₐ[A] A := σ.comp toLoc
  refine ⟨fun i ↦ σQ (Z.val i), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun y ⟨hy_res, hy_zero⟩ ↦ ?_⟩
  · have hcomp := AlgHom.congr_fun hσ (toLoc (Z.val i))
    have hval0 : πQ (Z.val i) = a₀ i := MvPolynomial.aeval_X a₀ i
    simpa [σQ, π, toLoc, ResidueField.algebraMap_eq, hval0] using hcomp
  · have hrel : MvPolynomial.aeval Z.val (f i) = 0 := Z.aeval_val_relation i
    rw [← MvPolynomial.comp_aeval_apply, hrel, map_zero]
  · -- Any solution `y` factors through `Q`, inverts `Z.jacobian`, and hence lifts `π`.
    have hy_ker : ∀ a ∈ Ideal.span (Set.range f), MvPolynomial.aeval y a = 0 := fun _ ha ↦
      RingHom.mem_ker.mp (Ideal.span_le.2 (Set.range_subset_iff.2 hy_zero) ha)
    let τQ : Q →ₐ[A] A := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval y) hy_ker
    have hτQ_res : (Algebra.ofId A (ResidueField A)).comp τQ = πQ := by
      apply Ideal.Quotient.algHom_ext
      rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, Ideal.Quotient.liftₐ_comp]
      ext i
      rw [AlgHom.comp_apply, Algebra.ofId_apply, ResidueField.algebraMap_eq, MvPolynomial.aeval_X]
      simpa [ev₀] using hy_res i
    have hτQ_unit : IsUnit (τQ Z.jacobian) := by
      rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq, ← Algebra.ofId_apply,
        ← AlgHom.comp_apply, hτQ_res]
      exact hunit.ne_zero
    let τ : Localization.Away Z.jacobian →ₐ[A] A :=
      IsLocalization.Away.liftAlgHom Z.jacobian hτQ_unit
    have hτ_apply (q : Q) : τ (algebraMap Q (Localization.Away Z.jacobian) q) = τQ q :=
      IsLocalization.lift_eq _ q
    have hπ_apply (q : Q) : π (algebraMap Q (Localization.Away Z.jacobian) q) = πQ q :=
      IsLocalization.lift_eq _ q
    have hτ_eq : τ = σ := hσ_uniq τ <| AlgHom.toRingHom_injective <|
      IsLocalization.ringHom_ext (Submonoid.powers Z.jacobian) <| RingHom.ext fun q ↦ by
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, hτ_apply, hπ_apply]
        exact AlgHom.congr_fun hτQ_res q
    funext i
    have hval : τQ (Z.val i) = y i := MvPolynomial.aeval_X y i
    rw [← hval, ← hτ_apply (Z.val i), hτ_eq]
    exact (AlgHom.comp_apply σ toLoc (Z.val i)).symm

/-- *Multivariate Hensel's lemma for a Henselian local ring.* Let {lean}`f : ι → MvPolynomial ι A`
be a finite system of polynomials over a Henselian local ring {lean}`A`, and let
{lean}`a₀ : ι → ResidueField A` be a residue-field root of {lean}`f` at which the Jacobian
determinant $`\det (\partial f_i/\partial x_j (a_0))` is a unit. Then {lean}`a₀` lifts uniquely to a
root $`x : \iota \to A` of {lean}`f`. -/
theorem existsUnique_aeval_eq_zero.{w, v} {A : Type w} [CommRing A] [HenselianLocalRing A]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι A}
    {a₀ : ι → ResidueField A} (h0 : ∀ i : ι, MvPolynomial.aeval a₀ (f i) = 0)
    (hjac : IsUnit (Matrix.of fun i j ↦ MvPolynomial.aeval a₀ (MvPolynomial.pderiv j (f i))).det) :
    ∃! x : ι → A, (∀ i, residue A (x i) = a₀ i) ∧ ∀ i, MvPolynomial.aeval x (f i) = 0 := by
  let e' : ULift.{w} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  have h0' : ∀ i, MvPolynomial.aeval (a₀ ∘ e') (MvPolynomial.rename e'.symm (f (e' i))) = 0 := by
    intro i
    rw [MvPolynomial.aeval_rename]
    simpa [Function.comp_def] using h0 (e' i)
  have hjac' : IsUnit (Matrix.of fun i j ↦
      MvPolynomial.aeval (a₀ ∘ e')
        (MvPolynomial.pderiv j (MvPolynomial.rename e'.symm (f (e' i))))).det := by
    have hmat : (Matrix.of fun i j ↦
        MvPolynomial.aeval (a₀ ∘ e')
          (MvPolynomial.pderiv j (MvPolynomial.rename e'.symm (f (e' i))))) =
        (Matrix.of fun i j ↦
          MvPolynomial.aeval a₀ (MvPolynomial.pderiv j (f i))).submatrix e' e' := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply]
      have hp : MvPolynomial.pderiv j (MvPolynomial.rename e'.symm (f (e' i))) =
          MvPolynomial.rename e'.symm (MvPolynomial.pderiv (e' j) (f (e' i))) := by
        simpa using MvPolynomial.pderiv_rename e'.symm.injective (e' j) (f (e' i))
      rw [hp, MvPolynomial.aeval_rename]
      simp [Function.comp_def]
    rw [hmat, Matrix.det_submatrix_equiv_self]
    exact hjac
  obtain ⟨x, ⟨hx_res, hx_zero⟩, hx_uniq⟩ := existsUnique_aeval_eq_zero_univ h0' hjac'
  refine ⟨fun i ↦ x (e'.symm i), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun y ⟨hy_res, hy_zero⟩ ↦ ?_⟩
  · simpa using hx_res (e'.symm i)
  · have hi := hx_zero (e'.symm i)
    rw [e'.apply_symm_apply, MvPolynomial.aeval_rename] at hi
    simpa [Function.comp_def] using hi
  · have hy : (fun i ↦ y (e' i)) = x := hx_uniq (fun i ↦ y (e' i)) ⟨fun i ↦ hy_res (e' i),
      fun i ↦ by
        rw [MvPolynomial.aeval_rename]
        simpa [Function.comp_def] using hy_zero (e' i)⟩
    funext i
    simpa using congrFun hy (e'.symm i)

/-- *Multivariate Hensel fixed-point lemma.* If the constant and linear coefficients of $`p_i` (with
{lean}`(p : ι → MvPolynomial ι A)`) lie in {lean}`IsLocalRing.maximalIdeal A`, then the system
$`x_i = p_i(x)` has a solution $`x : \iota \to A`, i.e.
{lean}`∃ x : ι → A, ∀ i, x i = MvPolynomial.aeval x (p i)`. -/
theorem exists_eq_aeval.{w, v} {A : Type w} [CommRing A] [HenselianLocalRing A]
    {ι : Type v} [Finite ι] {p : ι → MvPolynomial ι A}
    (h0 : ∀ i : ι, (p i).coeff 0 ∈ maximalIdeal A)
    (h1 : ∀ i j : ι, (p i).coeff (Finsupp.single j 1) ∈ maximalIdeal A) :
    ∃ x : ι → A, ∀ i : ι, x i = MvPolynomial.aeval x (p i) := by
  classical
  let := Fintype.ofFinite ι
  have hzero {q : MvPolynomial ι A} (hq : q.coeff 0 ∈ maximalIdeal A) :
      MvPolynomial.aeval (0 : ι → ResidueField A) q = 0 := by
    simpa [MvPolynomial.constantCoeff_eq, residue_eq_zero_iff] using hq
  obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_aeval_eq_zero (f := fun i ↦ MvPolynomial.X i - p i)
    (a₀ := 0)
    (fun i ↦ by simpa using hzero (h0 i))
    (by
      have hmat : (Matrix.of fun i j ↦
          MvPolynomial.aeval (0 : ι → ResidueField A)
            (MvPolynomial.pderiv j (MvPolynomial.X i - p i))) = 1 := by
        ext i j
        have hd : MvPolynomial.aeval (0 : ι → ResidueField A) (MvPolynomial.pderiv j (p i)) = 0 :=
          hzero (by simpa [MvPolynomial.coeff_pderiv] using h1 i j)
        rw [Matrix.of_apply, map_sub, map_sub, hd, sub_zero]
        simp [Matrix.one_apply, Pi.single_apply]
      rw [hmat, Matrix.det_one]
      exact isUnit_one)
  exact ⟨x, fun i ↦ sub_eq_zero.mp (by simpa using hx i)⟩

end Multivariate

end HenselianLocalRing

end TauCeti
