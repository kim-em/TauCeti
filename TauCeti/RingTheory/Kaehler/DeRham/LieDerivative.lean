/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Kaehler.LieDeriv
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie derivatives on the algebraic de Rham complex

Let $`R` and $`S` be commutative rings with {name}`Algebra` $`R` $`S`, and let $`\delta` :
{name}`Derivation` $`k` $`S` $`S` be a $`k`-derivation of $`S` over any commutative ring $`k` with
{name}`Algebra` $`k` $`S` (without requiring $`\delta` to vanish on $`R`, covering lifted base/total
derivations in a ring tower $`k \to R \to S` as well as relative derivations {name}`Derivation` $`R`
$`S` $`S`).

Whenever $`\delta` satisfies the Kähler lift condition
$`\forall r \in R,\ \operatorname{D}(R, S)(\delta(\operatorname{algebraMap}(R, S, r))) = 0` (studied
in {module}`TauCeti.RingTheory.Kaehler.LieDeriv`), its degree-one Kähler Lie derivative the
endomorphism $`\operatorname{kaehlerLieDeriv}(\delta, h\delta)` in {name}`Module.End` over $`k` of
$`\Omega[S/R]` extends to an even $`k`-linear algebra derivation
$`\operatorname{deRhamLieDeriv}(\delta, h\delta)` of the algebraic de Rham complex:

* $`\operatorname{deRhamLieDeriv}(\delta, h\delta)` extends $`\delta` on $`S`, acts through
  $`\operatorname{kaehlerLieDeriv}(\delta, h\delta)` on $`1`-forms, and satisfies the even Leibniz
  rule $`L(x \cdot y) = L(x) \cdot y + x \cdot L(y)`;
* $`\operatorname{deRhamLieDeriv}(\delta, h\delta)` preserves each exterior power
  $`\bigwedge_S^n \Omega[S/R]` and each integer degree
  $`\operatorname{restrictScalarsIntegerGrading}(R, S, \Omega[S/R], p)` (see
  {name}`TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading`);
* $`\operatorname{deRhamLieDeriv}(\delta, h\delta)` commutes with $`\operatorname{extDeriv}(R, S)`
  ({name}`TauCeti.KaehlerDeRham.extDeriv`) ({forward}`Derivation.extDeriv_deRhamLieDeriv`) and is
  uniquely determined as a $`k`-linear derivation of
  $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` by its action on $`S` and commutation with
  $`\operatorname{extDeriv}(R, S)` on $`S` ({forward}`Derivation.deRhamLieDeriv_unique`);
* {forward (full := Derivation.deRhamLieDeriv)}`deRhamLieDeriv` respects linearity in the
  derivation, naturality along $`R`-algebra homomorphisms
  ({forward}`Derivation.map_deRhamLieDeriv`), and commutators
  ({forward}`Derivation.deRhamLieDeriv_commutator`), so commuting derivations of $`S` lift to
  commuting derivations of $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])`
  ({forward}`Derivation.commute_deRhamLieDeriv_of_lie_eq_zero`).

## Main definitions

* {forward}`Derivation.deRhamLieDeriv`: Lie derivative on
  $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` along a $`k`-derivation $`\delta` :
  {name}`Derivation` $`k` $`S` $`S` satisfying
  $`\forall r \in R,\ \operatorname{D}(R, S)(\delta(\operatorname{algebraMap}(R, S, r))) = 0`.

## Main results

* {forward}`Derivation.deRhamLieDeriv_mul`, {forward}`Derivation.deRhamLieDeriv_smul`: even Leibniz
  rule and $`S`-scalar Leibniz rule.
* {forward}`Derivation.extDeriv_deRhamLieDeriv`: $`\operatorname{extDeriv}(R, S)` commutes with
  $`\operatorname{deRhamLieDeriv}(\delta, h\delta)`.
* {forward}`Derivation.deRhamLieDeriv_unique`: uniqueness of
  $`\operatorname{deRhamLieDeriv}(\delta, h\delta)` as a $`k`-derivation of
  $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` extending $`\delta` on $`S` and commuting with
  $`\operatorname{extDeriv}(R, S)` on $`S`.
* {forward}`Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add`: the Cartan homotopy formula
  $`L_{\delta} = d \circ \iota_{\delta} + \iota_{\delta} \circ d` for an $`R`-derivation $`\delta`,
  where $`\iota_{\delta}` is contraction with the $`S`-linear form on $`\Omega[S/R]` that $`\delta`
  induces.
* {forward}`Derivation.deRhamLieDeriv_smul_derivation`: the Lie derivative along $`s \cdot \delta`
  is $`s L_{\delta} + ds \land \iota_{\delta}`.
* {forward}`Derivation.deRhamLieDeriv_congr`, {forward}`Derivation.deRhamLieDeriv_zero`,
  {forward}`Derivation.deRhamLieDeriv_add`, {forward}`Derivation.deRhamLieDeriv_neg`,
  {forward}`Derivation.deRhamLieDeriv_sub`, {forward}`Derivation.deRhamLieDeriv_sum`,
  {forward}`Derivation.smul_deRhamLieDeriv`: congruence and linearity in the derivation.
* {forward}`Derivation.map_deRhamLieDeriv`: naturality with {name}`TauCeti.KaehlerDeRham.map`.
* {forward}`Derivation.deRhamLieDeriv_commutator`:
  $`\operatorname{deRhamLieDeriv}([\delta_1, \delta_2])` is the commutator of
  $`\operatorname{deRhamLieDeriv}(\delta_1)` and $`\operatorname{deRhamLieDeriv}(\delta_2)`.
* {forward}`Derivation.commute_deRhamLieDeriv_of_lie_eq_zero`: commuting derivations of $`S` lift to
  commuting Lie derivatives on $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])`.
* {forward}`Derivation.evalForm` $`D` $`E`: the $`S`-linear form on
  $`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` evaluating a $`2`-form on two $`R`-derivations
  $`D` and $`E`.
* {forward}`Derivation.evalForm_ι_mul_ι` and
  {forward}`Derivation.pairingDual_ιMulti_two_eq_evalForm`: the value
  $`\alpha(D) \cdot \beta(E) - \beta(D) \cdot \alpha(E)` of $`\alpha \land \beta` on $`D` and $`E`,
  and the pairing with the wedge of the linear forms induced by $`D` and $`E` as the restriction of
  $`\operatorname{evalForm}(D, E)` to $`2`-forms.
* {forward}`Derivation.evalForm_extDeriv_ι`: the exterior derivative of a $`1`-form $`\omega` takes
  the value $`D(\omega(E)) - E(\omega(D)) - \omega([D, E])` on two $`R`-derivations $`D` and $`E`.
* {forward}`Derivation.deRhamLieDeriv_contractLeft_commutator`:
  $`[L_{\delta}, \iota_{\varepsilon}] = \iota_{[\delta, \varepsilon]}` for $`R`-derivations
  $`\delta` and $`\varepsilon`.

## Implementation notes

{forward}`Derivation.deRhamLieDeriv` assumes only {forward_lean}`[CommRing k]` and {name}`Algebra`
$`k` $`S` (alongside {forward_lean}`[CommRing R]` and {name}`Algebra` $`R` $`S`), without requiring
{name}`Algebra` $`k` $`R` or {name}`IsScalarTower` $`k` $`R` $`S`: $`\Omega[S/R]` and
$`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` inherit {forward_lean}`Module k` and
the corresponding {name}`IsScalarTower` instances directly from {name}`Algebra` $`k` $`S`.
The extension from $`(\delta, \operatorname{kaehlerLieDeriv}(\delta, h\delta))` to
$`\operatorname{ExteriorAlgebra}(S, \Omega[S/R])` is obtained from
{name}`ExteriorAlgebra.liftTwistedDerivation` with untwisted endomorphism $`\sigma` the identity
{name}`AlgHom.id` over $`S`.

## References

* N. Bourbaki, _Algebra_, Chapter III, §10.
* I. M. Anderson, _The Variational Bicomplex_, Chapter 1.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- *Lie derivative on the algebraic de Rham complex*: for a {lean}`k`-derivation
{lean}`δ : Derivation k S S` satisfying
$`\forall r \in R,\ \operatorname{D}(R, S)(\delta(\operatorname{algebraMap}(R, S, r))) = 0`,
{lean}`δ.deRhamLieDeriv hδ` is the {lean}`k`-linear derivation of {lean}`ExteriorAlgebra S Ω[S⁄R]`
extending {lean}`δ` in degree zero and {lean}`δ.kaehlerLieDeriv hδ` in degree one. -/
noncomputable def deRhamLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    Module.End k (ExteriorAlgebra S Ω[S⁄R]) :=
  ExteriorAlgebra.liftTwistedDerivation
    (AlgHom.id S (ExteriorAlgebra S Ω[S⁄R]))
    ((Algebra.linearMap S (ExteriorAlgebra S Ω[S⁄R])).compDer δ)
    (fun s ω ↦ by simpa using Algebra.commutes (δ s) (ExteriorAlgebra.ι S ω))
    (((ExteriorAlgebra.ι S).restrictScalars k).comp (δ.kaehlerLieDeriv hδ))
    (fun s ω ↦ by simp [Algebra.smul_def])
    (fun ω ↦ by simp)

/-- On degree-zero elements $`\operatorname{algebraMap}(S, \_, s)`, {lean}`δ.deRhamLieDeriv hδ` acts
by {lean}`δ`. -/
@[simp]
theorem deRhamLieDeriv_algebraMap (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (s : S) :
    δ.deRhamLieDeriv hδ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (δ s) := by
  simp [deRhamLieDeriv]

/-- {lean}`δ.deRhamLieDeriv hδ` annihilates $`1`. -/
@[simp]
theorem deRhamLieDeriv_one (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamLieDeriv hδ 1 = 0 := by
  simp [deRhamLieDeriv]

/-- On $`1`-forms $`\iota \omega`, {lean}`δ.deRhamLieDeriv hδ` acts through
{lean}`δ.kaehlerLieDeriv hδ`. -/
@[simp]
theorem deRhamLieDeriv_ι (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (ω : Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι S (δ.kaehlerLieDeriv hδ ω) := by
  simp [deRhamLieDeriv]

/-- *Even Leibniz rule* for {lean}`δ.deRhamLieDeriv hδ` on exterior products. -/
@[simp]
theorem deRhamLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (x * y) =
      δ.deRhamLieDeriv hδ x * y + x * δ.deRhamLieDeriv hδ y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- {lean}`δ.deRhamLieDeriv hδ` belongs to the Lie algebra of {lean}`k`-derivations of
{lean}`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_mem_derivationLieAlgebra (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamLieDeriv hδ ∈ TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
  TauCeti.mem_derivationLieAlgebra.mpr (δ.deRhamLieDeriv_mul hδ)

/-- Scalar multiplication by $`s : S` obeys
$`L_{\delta} (s \cdot x) = \delta s \cdot x + s \cdot L_{\delta} x`. -/
@[simp]
theorem deRhamLieDeriv_smul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (s • x) = δ s • x + s • δ.deRhamLieDeriv hδ x := by
  simp [deRhamLieDeriv, ← Algebra.smul_def]

/-- {lean}`δ.deRhamLieDeriv hδ` preserves each exterior power {lean}`⋀[S]^n Ω[S⁄R]`. -/
theorem deRhamLieDeriv_mem_exteriorPower (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^n Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ x ∈ ⋀[S]^n Ω[S⁄R] :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 0)
    (fun ω ↦ by simp)
    (fun s ↦ by
      rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem (δ s))
    (fun ω ↦ by simp)
    hx

/-- {lean}`δ.deRhamLieDeriv hδ` preserves each homogeneous piece of the integer grading. -/
theorem deRhamLieDeriv_mem_grading (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {p : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p) :
    δ.deRhamLieDeriv hδ x ∈ TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p := by
  simpa [deRhamLieDeriv] using (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff
      (S := R) (R := S) (M := Ω[S⁄R])).mpr <|
    ExteriorAlgebra.liftTwistedDerivation_mem_integerGrading _ _ _ _ _ _ (r := 0)
      (fun ω ↦ by simpa using TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one ω)
      (fun s ↦ by
        simpa using TauCeti.ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero
          (S := R) (M := Ω[S⁄R]) (δ s))
      (fun ω ↦ by
        simpa using TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (δ.kaehlerLieDeriv hδ ω))
      (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp hx)

/-- {lean}`δ.deRhamLieDeriv hδ` commutes with the grade involution on
{lean}`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_involute (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
      involute (Q := (0 : QuadraticForm S Ω[S⁄R])) (δ.deRhamLieDeriv hδ x) := by
  simpa using ExteriorAlgebra.map_involute_of_map_mem_integerGrading (δ.deRhamLieDeriv hδ)
    0 (fun hx ↦ by
      simpa using δ.deRhamLieDeriv_mem_grading hδ
        (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mpr hx)) x

/-- *The exterior derivative commutes with the Lie derivative* on {lean}`ExteriorAlgebra S Ω[S⁄R]`.
-/
theorem extDeriv_deRhamLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (δ.deRhamLieDeriv hδ x) = δ.deRhamLieDeriv hδ (extDeriv R S x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy =>
    simp only [deRhamLieDeriv_mul, extDeriv_mul, map_add, ihx, ihy, deRhamLieDeriv_involute]
    abel
  | add x y ihx ihy => simp [ihx, ihy]

/-- *Uniqueness of the Lie derivative on the algebraic de Rham complex*: {lean}`δ.deRhamLieDeriv hδ`
is the unique {lean}`k`-linear algebra derivation of {lean}`ExteriorAlgebra S Ω[S⁄R]` that extends
{lean}`δ` on {lean}`S` and commutes with {lean}`extDeriv R S` on {lean}`S`. -/
theorem deRhamLieDeriv_unique (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {L : Module.End k (ExteriorAlgebra S Ω[S⁄R])}
    (hder : L ∈ TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]))
    (halg : ∀ s : S,
      L (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
        algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (δ s))
    (hcomm : ∀ s : S,
      extDeriv R S (L (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s)) =
        L (extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s))) :
    L = δ.deRhamLieDeriv hδ := by
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hder
  refine LinearMap.ext fun x ↦ ?_
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => rw [halg, deRhamLieDeriv_algebraMap]
  | ι_D s =>
    rw [← extDeriv_algebraMap, ← hcomm, halg]
    simp
  | mul x y ihx ihy => rw [hleib, deRhamLieDeriv_mul, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- *The Cartan homotopy formula.* For an {lean}`R`-derivation {lean}`δ` of {lean}`S`, the Lie
derivative along {lean}`δ` is $`d \circ \iota_{\delta} + \iota_{\delta} \circ d`, where
$`\iota_{\delta}` is contraction with the {lean}`S`-linear form {lean}`δ.liftKaehlerDifferential` on
{lean}`Ω[S⁄R]` induced by {lean}`δ`. In particular $`L_{\delta}` is null-homotopic on the de Rham
complex. -/
theorem deRhamLieDeriv_eq_extDeriv_contractLeft_add (δ : Derivation R S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          δ.liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential
          (extDeriv R S x) := by
  let κ := (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
    δ.liftKaehlerDifferential).restrictScalars R
  refine LinearMap.congr_fun (δ.deRhamLieDeriv_unique hδ
    (L := extDeriv R S ∘ₗ κ + κ ∘ₗ extDeriv R S)
    (TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)).symm x
  · -- `d` and `ι_δ` are both derivations twisted by the grade involution, so their
    -- anticommutator is an untwisted derivation.
    simp only [κ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      contractLeft_mul, extDeriv_mul, map_add, involute_contractLeft, extDeriv_involute,
      involute_involute, neg_mul, mul_add, add_mul]
    abel
  · simp [κ]
  · simp [κ]

/-- *Scaling a vector field.* The Lie derivative along $`s \cdot \delta` is {lean}`s` times the Lie
derivative along {lean}`δ`, plus exterior multiplication by $`ds` after contraction by {lean}`δ`. -/
theorem deRhamLieDeriv_smul_derivation (δ : Derivation R S S) (s : S)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (s • δ).deRhamLieDeriv (fun r ↦ by simp) x =
      s • δ.deRhamLieDeriv (fun r ↦ by simp) x +
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) *
          contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential x := by
  have hLift : (s • δ).liftKaehlerDifferential = s • δ.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext t
    simp
  rw [deRhamLieDeriv_eq_extDeriv_contractLeft_add,
    deRhamLieDeriv_eq_extDeriv_contractLeft_add]
  rw [hLift, (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))).map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, extDeriv_smul, smul_add]
  abel

/-- {name}`deRhamLieDeriv` depends only on the derivation, not on the lift-condition proof. -/
theorem deRhamLieDeriv_congr {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (h : δ₁ = δ₂) :
    δ₁.deRhamLieDeriv h₁ = δ₂.deRhamLieDeriv h₂ := by
  subst h
  rfl

/-- {name}`deRhamLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem deRhamLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamLieDeriv h₀ = 0 :=
  ((0 : Derivation k S S).deRhamLieDeriv_unique h₀ (Submodule.zero_mem _)
    (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

/-- {name}`deRhamLieDeriv` is additive in the derivation $`\delta`. -/
theorem deRhamLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamLieDeriv h₁ + δ₂.deRhamLieDeriv h₂ := by
  symm
  refine deRhamLieDeriv_unique (δ₁ + δ₂) _
    (Submodule.add_mem _ (δ₁.deRhamLieDeriv_mem_derivationLieAlgebra h₁)
      (δ₂.deRhamLieDeriv_mem_derivationLieAlgebra h₂))
    (fun s ↦ by simp)
    fun s ↦ by simp

/-- {name}`deRhamLieDeriv` respects negation of the derivation {lean}`δ`. -/
theorem deRhamLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamLieDeriv (D_neg_algebraMap_eq_zero hδ) = -δ.deRhamLieDeriv hδ := by
  symm
  refine deRhamLieDeriv_unique (-δ) _
    (Submodule.neg_mem _ (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ))
    (fun s ↦ by simp)
    fun s ↦ by simp

/-- {name}`deRhamLieDeriv` respects subtraction of derivations. -/
theorem deRhamLieDeriv_sub {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ - δ₂).deRhamLieDeriv (D_sub_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamLieDeriv h₁ - δ₂.deRhamLieDeriv h₂ := by
  rw [deRhamLieDeriv_congr _ (D_add_algebraMap_eq_zero h₁ (D_neg_algebraMap_eq_zero h₂))
    (sub_eq_add_neg δ₁ δ₂), deRhamLieDeriv_add h₁ (D_neg_algebraMap_eq_zero h₂),
    deRhamLieDeriv_neg h₂, ← sub_eq_add_neg]

/-- {name}`deRhamLieDeriv` respects finite sums of derivations. -/
theorem deRhamLieDeriv_sum {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) :
    (∑ i ∈ t, δ i).deRhamLieDeriv (D_sum_algebraMap_eq_zero t δ hδ) =
      ∑ i ∈ t.attach, (δ i.val).deRhamLieDeriv (hδ i.val i.property) := by
  symm
  refine deRhamLieDeriv_unique (∑ i ∈ t, δ i) _
    (Submodule.sum_mem _ fun i _ ↦
      (δ i.val).deRhamLieDeriv_mem_derivationLieAlgebra (hδ i.val i.property))
    (fun s ↦ by simp [Finset.sum_attach t (fun i ↦ algebraMap S _ (δ i s))])
    fun s ↦ by simp [map_sum]

/-- In a scalar tower $`k \to R \to S`, {name}`deRhamLieDeriv` is {lean}`k`-linear in the derivation
{lean}`δ`. -/
theorem smul_deRhamLieDeriv [Algebra k R] [IsScalarTower k R S] (c : k) {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (c • δ).deRhamLieDeriv (D_smul_algebraMap_eq_zero c hδ) = c • δ.deRhamLieDeriv hδ := by
  symm
  refine deRhamLieDeriv_unique (c • δ) _
    (Submodule.smul_mem _ c (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ))
    (fun s ↦ ?_) fun s ↦ ?_
  · rw [LinearMap.smul_apply, deRhamLieDeriv_algebraMap, _root_.smul_apply,
      Algebra.algebraMap_eq_smul_one, ← smul_assoc, ← Algebra.algebraMap_eq_smul_one]
  · simp only [LinearMap.smul_apply]
    rw [← IsScalarTower.algebraMap_smul R c, LinearMap.map_smul, extDeriv_deRhamLieDeriv,
      IsScalarTower.algebraMap_smul]

/-- *Naturality of {name}`deRhamLieDeriv` along an {lean}`R`-algebra homomorphism*: if
{lean}`f : A →ₐ[R] B` intertwines derivations {lean}`δA` and {lean}`δB`, then
{lean}`TauCeti.KaehlerDeRham.map f` intertwines their de Rham Lie derivatives. -/
theorem map_deRhamLieDeriv {kA kB R A B : Type*}
    [CommRing kA] [CommRing kB] [CommRing R] [CommRing A] [CommRing B]
    [Algebra kA A] [Algebra kB B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) {δA : Derivation kA A A} {δB : Derivation kB B B}
    (hA : ∀ r : R, KaehlerDifferential.D R A (δA (algebraMap R A r)) = 0)
    (hB : ∀ r : R, KaehlerDifferential.D R B (δB (algebraMap R B r)) = 0)
    (hf : ∀ a : A, f (δA a) = δB (f a)) (x : ExteriorAlgebra A Ω[A⁄R]) :
    TauCeti.KaehlerDeRham.map f (δA.deRhamLieDeriv hA x) =
      δB.deRhamLieDeriv hB (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp [hf]
  | ι_D a =>
    simp only [deRhamLieDeriv_ι, kaehlerLieDeriv_D, map_ι, KaehlerDifferential.mapSemilinear_D, hf]
  | mul x y ihx ihy => simp [ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

/-- *Lie bracket preservation ($`L_{[\delta_1, \delta_2]} = [L_{\delta_1}, L_{\delta_2}]`)*: the Lie
derivative of a commutator of {lean}`k`-derivations of {lean}`S` is the commutator of their Lie
derivatives on {lean}`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_commutator {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (⁅δ₁, δ₂⁆).deRhamLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂) =
      (δ₁.deRhamLieDeriv h₁).comp (δ₂.deRhamLieDeriv h₂) -
        (δ₂.deRhamLieDeriv h₂).comp (δ₁.deRhamLieDeriv h₁) := by
  let L₁ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
    ⟨δ₁.deRhamLieDeriv h₁, δ₁.deRhamLieDeriv_mem_derivationLieAlgebra h₁⟩
  let L₂ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
    ⟨δ₂.deRhamLieDeriv h₂, δ₂.deRhamLieDeriv_mem_derivationLieAlgebra h₂⟩
  have hbr : (⁅L₁, L₂⁆ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R])).val =
      (δ₁.deRhamLieDeriv h₁).comp (δ₂.deRhamLieDeriv h₂) -
        (δ₂.deRhamLieDeriv h₂).comp (δ₁.deRhamLieDeriv h₁) :=
    LinearMap.ext fun _ ↦ by
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, _root_.mul_apply_eq_comp, L₁, L₂]
  rw [← hbr]
  symm
  refine deRhamLieDeriv_unique ⁅δ₁, δ₂⁆ _ ⁅L₁, L₂⁆.property (fun s ↦ ?_) (fun s ↦ ?_)
  · simp [hbr, Derivation.commutator_apply]
  · simp [hbr]

/-- *Commuting derivations lift to commuting Lie derivatives* on the algebraic de Rham complex. -/
theorem commute_deRhamLieDeriv_of_lie_eq_zero {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (hcomm : ⁅δ₁, δ₂⁆ = 0) :
    Function.Commute (δ₁.deRhamLieDeriv h₁) (δ₂.deRhamLieDeriv h₂) := by
  intro x
  have h := LinearMap.congr_fun (deRhamLieDeriv_commutator h₁ h₂) x
  rw [deRhamLieDeriv_congr _ (fun _ ↦ by simp) hcomm] at h
  simp only [deRhamLieDeriv_zero, LinearMap.zero_apply, LinearMap.sub_apply,
    LinearMap.comp_apply] at h
  exact sub_eq_zero.mp h.symm

/-- *Evaluation of a form on two derivations.* The {lean}`S`-linear form on
{lean}`ExteriorAlgebra S Ω[S⁄R]` that contracts with the {lean}`S`-linear form
{lean}`D.liftKaehlerDifferential` induced by {lean}`D`, then with {lean}`E.liftKaehlerDifferential`,
and takes the constant term. On $`\alpha \land \beta` it is
$`\alpha(D) \cdot \beta(E) - \beta(D) \cdot \alpha(E)`, the value of the $`2`-form
$`\alpha \land \beta` on {lean}`D` and {lean}`E`. -/
noncomputable def evalForm (D E : Derivation R S S) : ExteriorAlgebra S Ω[S⁄R] →ₗ[S] S :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) E.liftKaehlerDifferential ∘ₗ
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) D.liftKaehlerDifferential

/-- {lean}`D.evalForm E` contracts with {lean}`D`, then with {lean}`E`, and takes the constant term.
-/
theorem evalForm_apply (D E : Derivation R S S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    D.evalForm E x = ExteriorAlgebra.algebraMapInv
      (contractLeft E.liftKaehlerDifferential (contractLeft D.liftKaehlerDifferential x)) :=
  (rfl)

/-- *The value of $`\alpha \land \beta` on two derivations.* {lean}`D.evalForm E` takes the
$`2`-form $`\alpha \land \beta` to $`\alpha(D) \cdot \beta(E) - \beta(D) \cdot \alpha(E)`. -/
@[simp]
theorem evalForm_ι_mul_ι (D E : Derivation R S S) (α β : Ω[S⁄R]) :
    D.evalForm E (ExteriorAlgebra.ι S α * ExteriorAlgebra.ι S β) =
      D.liftKaehlerDifferential α * E.liftKaehlerDifferential β -
        D.liftKaehlerDifferential β * E.liftKaehlerDifferential α :=
  ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft_ι_mul_ι _ _ α β

/-- *Pairing with $`D \land E` evaluates $`2`-forms on {lean}`D` and {lean}`E`.* The pairing
{name}`exteriorPower.pairingDual` with the wedge of the linear forms induced by {lean}`D` and
{lean}`E` is the restriction of {lean}`D.evalForm E` to $`\bigwedge^2 \Omega[S/R]`. -/
theorem pairingDual_ιMulti_two_eq_evalForm (D E : Derivation R S S) :
    exteriorPower.pairingDual S Ω[S⁄R] 2
        (exteriorPower.ιMulti S 2 ![D.liftKaehlerDifferential, E.liftKaehlerDifferential]) =
      D.evalForm E ∘ₗ (⋀[S]^2 Ω[S⁄R]).subtype :=
  LinearMap.ext fun x ↦ exteriorPower.pairingDual_ιMulti_two_apply _ _ x

/-- *The exterior derivative of a $`1`-form on two derivations.* For {lean}`R`-derivations {lean}`D`
and {lean}`E` of {lean}`S` and a $`1`-form {lean}`ω`, evaluating $`d\omega` on {lean}`D` and
{lean}`E` gives $`D(\omega(E)) - E(\omega(D)) - \omega([D, E])`, where $`\omega D` is the value at
{lean}`ω` of the {lean}`S`-linear form {lean}`D.liftKaehlerDifferential` on {lean}`Ω[S⁄R]` that
{lean}`D` induces. -/
theorem evalForm_extDeriv_ι (D E : Derivation R S S) (ω : Ω[S⁄R]) :
    D.evalForm E (extDeriv R S (ExteriorAlgebra.ι S ω)) =
      D (E.liftKaehlerDifferential ω) - E (D.liftKaehlerDifferential ω) -
        ⁅D, E⁆.liftKaehlerDifferential ω := by
  rw [evalForm_apply]
  induction ω using KaehlerDifferential.inductionOn with
  | D s => simp [Derivation.commutator_apply]
  | smul s ω ih =>
    simp only [LinearMap.map_smul, extDeriv_smul, map_add, AlgHom.map_smul_of_tower,
      ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft_ι_mul_ι, ih, smul_eq_mul,
      Derivation.liftKaehlerDifferential_comp_D, Derivation.leibniz]
    ring
  | add ω ω' ih ih' =>
    simp only [map_add, ih, ih']
    ring

/-- *Cartan commutator.* The commutator of the Lie derivative along {lean}`δ` and contraction
along {lean}`ε` is contraction along the commutator {lean}`⁅δ, ε⁆`. -/
theorem deRhamLieDeriv_contractLeft_commutator (δ ε : Derivation R S S)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv (fun r ↦ by simp)
        (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x) -
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
        (δ.deRhamLieDeriv (fun r ↦ by simp) x) =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (⁅δ, ε⁆).liftKaehlerDifferential x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp [Derivation.commutator_apply]
  | mul x y ihx ihy =>
    simp only [contractLeft_mul, deRhamLieDeriv_mul, map_add, deRhamLieDeriv_involute]
    rw [← ihx, ← ihy, sub_mul, mul_sub]
    abel
  | add x y ihx ihy =>
    simp only [map_add]
    rw [← ihx, ← ihy]
    abel

end Derivation
