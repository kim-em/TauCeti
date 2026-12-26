/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.RingTheory.Kaehler.Trace.Extension
public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Etale
public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Residue

import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.LaurentSeries.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Differential traces and residues on formally étale Laurent extensions

Write $`F = K(\!(X)\!)` and $`\Omega` $`=` {name}`TauCeti.ContinuousKaehlerDifferential` $`K`.

For any $`F`-algebra $`L`, the scalar-extension trace
{forward (full := TauCeti.ContinuousKaehlerDifferential.traceBaseChange)}`traceBaseChange` $`L`, an
$`F`-linear map $`L \otimes_{F} \Omega \to \Omega`, applies {name}`Algebra.trace` $`F` $`L` to the
first tensor factor, sending $`x \otimes \omega` to
$`\operatorname{Tr}_{L/F}(x) \omega`, and
{forward (full := TauCeti.ContinuousKaehlerDifferential.residueBaseChange)}`residueBaseChange` $`L`
takes the residue of that trace.

When $`L` is a formally étale $`F`-algebra (for instance a finite separable field extension of
$`F`),
{name (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential)}`Extension.ContinuousKaehlerDifferential`
$`K` $`L` ($`\Omega^1_{\mathrm{cont}}(L/K)`) is canonically isomorphic to $`L \otimes_{F} \Omega`
via
{name (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.tensorEquiv)}`Extension.ContinuousKaehlerDifferential.tensorEquiv`.
Transporting
{forward (full := TauCeti.ContinuousKaehlerDifferential.traceBaseChange)}`traceBaseChange` and
{forward (full := TauCeti.ContinuousKaehlerDifferential.residueBaseChange)}`residueBaseChange` along
this equivalence defines the intrinsic $`F`-linear differential trace
{forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace)}`Extension.ContinuousKaehlerDifferential.trace`
$`K` $`L` $`: \Omega^1_{\mathrm{cont}}(L/K) \to \Omega` and the $`K`-linear residue
{forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue)}`Extension.ContinuousKaehlerDifferential.residue`
$`K` $`L` $`: \Omega^1_{\mathrm{cont}}(L/K) \to K`. In a tower $`F \to M \to L` of formally étale
$`F`-algebras,
{forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.traceTower)}`traceTower`
$`K` $`M` $`L` $`: \Omega^1_{\mathrm{cont}}(L/K) \to \Omega^1_{\mathrm{cont}}(M/K)` defines the
relative $`M`-linear differential trace.

This intrinsic trace and residue satisfy Tate's identities in every characteristic:

* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_mk)}`trace_mk`:
  when $`L` is finite over $`F`, {tactic}`trace K L` is induced on algebraic Kähler differentials
  $`\Omega[L/K]` by the Kunz-Lipman trace {name}`Derivation.traceLin` applied to
  {name}`KaehlerDifferential.D` $`K` $`F`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_D)}`trace_D`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.traceTower_D)}`traceTower_D`:
  $`\operatorname{Tr}_{L/F}(d x) = d(\operatorname{Tr}_{L/F} x)` and
  $`\operatorname{Tr}_{L/M}(d x) = d(\operatorname{Tr}_{L/M} x)`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_traceTower)}`trace_traceTower`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_traceTower)}`residue_traceTower`:
  transitivity in towers $`F \to M \to L` of formally étale extensions with $`L` free over $`M`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_D)}`residue_D`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_smul_D)}`residue_smul_D`:
  exact forms $`d x` have residue zero, and
  $`\operatorname{Res}_L(x\, d y) = -\operatorname{Res}_L(y\, d x)`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_units_inv_smul_D)}`residue_units_inv_smul_D`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_inv_smul_D)}`residue_inv_smul_D`:
  logarithmic differentials satisfy
  $`\operatorname{Res}_L(u^{-1} d u) = \operatorname{ord}_F(N_{L/F}(u))`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.continuous_trace)}`continuous_trace`:
  when $`L` carries the $`F`-module topology, {tactic}`trace K L` is continuous.

## Main definitions

* {forward}`TauCeti.ContinuousKaehlerDifferential.traceBaseChange` $`L`: the differential trace
  (an $`F`-linear map from $`L \otimes_{F} \Omega` to $`\Omega`) on scalar-extended forms.
* {forward}`TauCeti.ContinuousKaehlerDifferential.residueBaseChange` $`L`: the residue on
  scalar-extended forms.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace)}`Extension.ContinuousKaehlerDifferential.trace`
  $`K` $`L`: the intrinsic differential trace (an $`F`-linear map from
  $`\Omega^1_{\mathrm{cont}}(L/K)` to $`\Omega`).
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue)}`Extension.ContinuousKaehlerDifferential.residue`
  $`K` $`L`: the intrinsic $`K`-linear residue (a $`K`-linear map from
  $`\Omega^1_{\mathrm{cont}}(L/K)` to $`K`).
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.traceTower)}`Extension.ContinuousKaehlerDifferential.traceTower`
  $`K` $`M` $`L`: the $`M`-linear relative differential trace (an $`M`-linear map from
  $`\Omega^1_{\mathrm{cont}}(L/K)` to $`\Omega^1_{\mathrm{cont}}(M/K)`) in a tower $`F \to M \to L`.

## Main results

* {forward}`TauCeti.LaurentSeries.Extension.derivative_trace` and
  {forward (full := TauCeti.LaurentSeries.Extension.derivative_norm_units)}`derivative_norm_units`:
  compatibility of $`d/dt` with {name}`Algebra.trace` and {name}`Algebra.norm`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_mk)}`Extension.ContinuousKaehlerDifferential.trace_mk`:
  compatibility with the Kunz-Lipman trace.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_D)}`Extension.ContinuousKaehlerDifferential.trace_D`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.traceTower_D)}`traceTower_D`:
  differential traces commute with $`d`.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.trace_traceTower)}`Extension.ContinuousKaehlerDifferential.trace_traceTower`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_traceTower)}`residue_traceTower`:
  tower transitivity of traces and residues.
* {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_D)}`Extension.ContinuousKaehlerDifferential.residue_D`
  and
  {forward (full := TauCeti.LaurentSeries.Extension.ContinuousKaehlerDifferential.residue_units_inv_smul_D)}`residue_units_inv_smul_D`:
  Tate's $`(R_3)` and $`(R_4)` identities.

## References

* J. Tate, _Residues of differentials on curves_, Ann. Sci. ÉNS 1 (1968), Theorem 1, for the
  construction of residues via differential traces and properties $`(R_1)`, $`(R_3)`, and $`(R_4)`.
* E. Kunz, _Kähler Differentials_, Vieweg, 1986, §16, for the algebraic differential trace on
  finite locally free extensions.
* J. Lipman, _Dualizing sheaves, differentials and residues on algebraic varieties_, Astérisque 117,
  1984, §I.4, for the Kunz-Lipman trace of Kähler differentials.
-/

public section

open HahnSeries TensorProduct
open scoped LaurentSeries

namespace TauCeti.ContinuousKaehlerDifferential

variable {K : Type*} [Field K] (L : Type*) [CommRing L] [Algebra K⸨X⸩ L]

/-- The differential trace on scalar-extended continuous forms: apply the algebra trace on the first
tensor factor, so that $`x \otimes \omega` maps to $`\operatorname{Tr}(x) \omega`. As with
{name}`Algebra.trace`, this is zero for infinite-dimensional extensions. -/
noncomputable def traceBaseChange :
    L ⊗[K⸨X⸩] ContinuousKaehlerDifferential K →ₗ[K⸨X⸩] ContinuousKaehlerDifferential K :=
  (TensorProduct.lid K⸨X⸩ _).toLinearMap ∘ₗ (Algebra.trace K⸨X⸩ L).rTensor _

@[simp]
theorem traceBaseChange_tmul (x : L) (ω : ContinuousKaehlerDifferential K) :
    traceBaseChange L (x ⊗ₜ ω) = Algebra.trace K⸨X⸩ L x • ω := by
  simp [traceBaseChange]

/-- Tracing a pulled-back form multiplies it by the degree of the extension. -/
theorem traceBaseChange_one_tmul (ω : ContinuousKaehlerDifferential K) :
    traceBaseChange L (1 ⊗ₜ ω) = Module.finrank K⸨X⸩ L • ω := by
  rw [traceBaseChange_tmul, TauCeti.Algebra.trace_one_smul]

/-- The residue on scalar-extended continuous forms, computed as the residue of
their differential trace. For every separable level chart this is exactly the
coefficient residue in its level parameter. -/
noncomputable def residueBaseChange :
    L ⊗[K⸨X⸩] ContinuousKaehlerDifferential K →+ K where
  toFun η := residue K (traceBaseChange L η)
  map_zero' := by simp
  map_add' η θ := by simp

/-- The residue on scalar-extended forms is the residue of the differential trace. -/
theorem residueBaseChange_apply (η : L ⊗[K⸨X⸩] ContinuousKaehlerDifferential K) :
    residueBaseChange L η = residue K (traceBaseChange L η) :=
  (rfl)

/-- On a pure tensor $`x \otimes f dt`, the residue is the coefficient of $`t^{-1}` in
$`\operatorname{Tr}(x) f`, equivalently in $`\operatorname{Tr}(x f)`. -/
@[simp]
theorem residueBaseChange_tmul (x : L) (ω : ContinuousKaehlerDifferential K) :
    residueBaseChange L (x ⊗ₜ ω) =
      (Algebra.trace K⸨X⸩ L x * equivLaurentSeries K ω).coeff (-1) := by
  simp [residueBaseChange_apply, residue_apply]

/-- The residue of a form pulled back from the base is multiplied by the degree. -/
theorem residueBaseChange_one_tmul (ω : ContinuousKaehlerDifferential K) :
    residueBaseChange L (1 ⊗ₜ ω) =
      Module.finrank K⸨X⸩ L • residue K ω := by
  rw [residueBaseChange_apply, traceBaseChange_one_tmul, map_nsmul]

end TauCeti.ContinuousKaehlerDifferential

namespace TauCeti.LaurentSeries.Extension

section TraceAndNorm

variable {K L : Type*} [Field K] [CommRing L] [Algebra K⸨X⸩ L] [Algebra K L]
  [IsScalarTower K K⸨X⸩ L] [Algebra.FormallyEtale K⸨X⸩ L]

/-- The formal derivative of {lean}`K⸨X⸩` commutes with {lean}`Algebra.trace K⸨X⸩ L` via
{lean}`derivation K L`. -/
theorem derivative_trace (x : L) :
    _root_.LaurentSeries.derivative K (Algebra.trace K⸨X⸩ L x) =
      Algebra.trace K⸨X⸩ L (derivation K L x) := by
  simpa using (laurentSeriesAlgebraDerivation K).map_trace (derivation K L) (by simp) x

/-- Logarithmic derivative of {lean}`(Algebra.norm K⸨X⸩ : L →* K⸨X⸩)` on units of a formally étale
{lean}`K⸨X⸩`-algebra.
-/
theorem derivative_norm_units (u : Lˣ) :
    _root_.LaurentSeries.derivative K (Algebra.norm K⸨X⸩ (u : L)) =
      Algebra.norm K⸨X⸩ (u : L) * Algebra.trace K⸨X⸩ L (↑u⁻¹ * derivation K L u) := by
  simpa using (laurentSeriesAlgebraDerivation K).leibniz_norm (derivation K L) (by simp) u

end TraceAndNorm

namespace ContinuousKaehlerDifferential

/-! ### Intrinsic differential trace and residue -/

section TraceAndResidue

variable (K L : Type*) [Field K] [CommRing L] [Algebra K⸨X⸩ L] [Algebra K L]
  [IsScalarTower K K⸨X⸩ L] [Algebra.FormallyEtale K⸨X⸩ L]

/-- *The differential trace*
$`\operatorname{Tr}_{L/F} : \Omega^1_{\mathrm{cont}}(L/K) \to \Omega^1_{\mathrm{cont}}(F/K)` of a
formally étale {lean}`K⸨X⸩`-algebra {lean}`L`: it transports
{name}`TauCeti.ContinuousKaehlerDifferential.traceBaseChange` $`L` along
$`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)`, sending $`x\, dt`
to $`\operatorname{Tr}_{L/F}(x) dt`. -/
noncomputable def trace :
    ContinuousKaehlerDifferential K L →ₗ[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K :=
  TauCeti.ContinuousKaehlerDifferential.traceBaseChange L ∘ₗ
    ((tensorEquiv K L).symm.restrictScalars K⸨X⸩).toLinearMap

variable {K L}

@[simp]
theorem trace_tensorEquiv (η : L ⊗[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K) :
    trace K L (tensorEquiv K L η) =
      TauCeti.ContinuousKaehlerDifferential.traceBaseChange L η := by
  simp [trace]

@[simp]
theorem trace_smul_map (x : L) (ω : TauCeti.ContinuousKaehlerDifferential K) :
    trace K L (x • map K L ω) = Algebra.trace K⸨X⸩ L x • ω := by
  rw [← tensorEquiv_tmul, trace_tensorEquiv,
    TauCeti.ContinuousKaehlerDifferential.traceBaseChange_tmul]

/-- Tracing a pulled-back continuous one-form multiplies it by {lean}`Module.finrank K⸨X⸩ L`. -/
@[simp]
theorem trace_map (ω : TauCeti.ContinuousKaehlerDifferential K) :
    trace K L (map K L ω) = Module.finrank K⸨X⸩ L • ω := by
  rw [← one_smul L (map K L ω), ← tensorEquiv_tmul, trace_tensorEquiv,
    TauCeti.ContinuousKaehlerDifferential.traceBaseChange_one_tmul]

/-- In coordinates in $`dt`, the differential trace applies {lean}`Algebra.trace K⸨X⸩ L` to the
coefficient {lean}`equivSelf K L ω`. -/
@[simp]
theorem equivLaurentSeries_trace (ω : ContinuousKaehlerDifferential K L) :
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K (trace K L ω) =
      Algebra.trace K⸨X⸩ L (equivSelf K L ω) := by
  conv_lhs => rw [← equivSelf_smul_D_algebraMap_single_one ω, ← map_D, trace_smul_map]
  simp

/-- Isomorphisms of formally étale {lean}`K⸨X⸩`-algebras preserve the differential trace. -/
@[simp]
theorem trace_mapAlgHom_algEquiv {L' : Type*} [CommRing L'] [Algebra K⸨X⸩ L'] [Algebra K L']
    [IsScalarTower K K⸨X⸩ L'] [Algebra.FormallyEtale K⸨X⸩ L'] (e : L ≃ₐ[K⸨X⸩] L')
    (ω : ContinuousKaehlerDifferential K L) :
    trace K L' (mapAlgHom (e : L →ₐ[K⸨X⸩] L') ω) = trace K L ω := by
  apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
  rw [equivLaurentSeries_trace, equivLaurentSeries_trace, equivSelf_mapAlgHom,
    AlgEquiv.coe_toAlgHom, Algebra.trace_eq_of_algEquiv]

/-- *Compatibility with the Kunz-Lipman algebraic trace.* On a finite formally étale
{lean}`K⸨X⸩`-algebra {lean}`L`, the continuous differential trace of {lean}`mk K L ω` is the
projection of {lean}`Derivation.traceLin (KaehlerDifferential.D K K⸨X⸩) ω`. -/
theorem trace_mk [Module.Finite K⸨X⸩ L] (ω : Ω[L⁄K]) :
    trace K L (mk K L ω) =
      TauCeti.ContinuousKaehlerDifferential.mk K
        (Derivation.traceLin (KaehlerDifferential.D K K⸨X⸩) ω) := by
  obtain ⟨θ, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K K⸨X⸩ L).surjective ω
  induction θ using TensorProduct.inductionOn with
  | tmul b η =>
    rw [Derivation.traceLin_D_tensorKaehlerEquivOfFormallyEtale_tmul,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, LinearMap.map_smul, ← map_mk, trace_smul_map,
      LinearMap.map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- *$`\operatorname{Tr}_{L/F}(d x) = d(\operatorname{Tr}_{L/F} x)`.* On a formally étale
{lean}`K⸨X⸩`-algebra, the differential trace commutes with the universal continuous derivation. -/
@[simp]
theorem trace_D (x : L) :
    trace K L (D K L x) =
      TauCeti.ContinuousKaehlerDifferential.D K (Algebra.trace K⸨X⸩ L x) := by
  apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
  rw [equivLaurentSeries_trace, equivSelf_D,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D, derivative_trace]

variable (K L) in
/-- When {lean}`L` carries the {lean}`K⸨X⸩`-module topology, the differential trace is continuous.
-/
@[fun_prop]
theorem continuous_trace [TopologicalSpace L] [IsModuleTopology K⸨X⸩ L] :
    Continuous (trace K L) := by
  by_cases h : Module.Finite K⸨X⸩ L
  · exact IsModuleTopology.continuous_of_linearMap (trace K L)
  · refine (continuous_const (y := (0 : TauCeti.ContinuousKaehlerDifferential K))).congr fun ω ↦ ?_
    apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
    simp [TauCeti.Algebra.trace_eq_zero_of_not_finite h]

variable (K L) in
/-- *The residue* $`\operatorname{Res}_L`, a $`K`-linear map from $`\Omega^1_{\mathrm{cont}}(L/K)`
to $`K`, on continuous one-forms of a formally étale {lean}`K⸨X⸩`-algebra {lean}`L`, defined as the
residue $`\operatorname{Res}_F(\operatorname{Tr}_{L/F} \omega)` of the differential trace. -/
noncomputable def residue : ContinuousKaehlerDifferential K L →ₗ[K] K :=
  (TauCeti.ContinuousKaehlerDifferential.residue K).comp ((trace K L).restrictScalars K)

/-- *$`\operatorname{Res}_L(\omega) = \operatorname{Res}_F(\operatorname{Tr}_{L/F} \omega)`.* -/
theorem residue_apply (ω : ContinuousKaehlerDifferential K L) :
    residue K L ω = TauCeti.ContinuousKaehlerDifferential.residue K (trace K L ω) :=
  (rfl)

/-- In coordinates in $`dt`, $`\operatorname{Res}_L(x dt)` is the $`t^{-1}`-coefficient of
$`\operatorname{Tr}_{L/F}(x)`. -/
theorem residue_eq_coeff_neg_one_trace (ω : ContinuousKaehlerDifferential K L) :
    residue K L ω = (Algebra.trace K⸨X⸩ L (equivSelf K L ω)).coeff (-1) := by
  rw [residue_apply, TauCeti.ContinuousKaehlerDifferential.residue_apply, equivLaurentSeries_trace]

@[simp]
theorem residue_tensorEquiv (η : L ⊗[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K) :
    residue K L (tensorEquiv K L η) =
      TauCeti.ContinuousKaehlerDifferential.residueBaseChange L η := by
  rw [residue_apply, trace_tensorEquiv,
    TauCeti.ContinuousKaehlerDifferential.residueBaseChange_apply]

@[simp]
theorem residue_smul_map (x : L) (ω : TauCeti.ContinuousKaehlerDifferential K) :
    residue K L (x • map K L ω) =
      (Algebra.trace K⸨X⸩ L x *
        TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K ω).coeff (-1) := by
  rw [← tensorEquiv_tmul, residue_tensorEquiv,
    TauCeti.ContinuousKaehlerDifferential.residueBaseChange_tmul]

@[simp]
theorem residue_map (ω : TauCeti.ContinuousKaehlerDifferential K) :
    residue K L (map K L ω) =
      Module.finrank K⸨X⸩ L • TauCeti.ContinuousKaehlerDifferential.residue K ω := by
  rw [residue_apply, trace_map, map_nsmul]

/-- Isomorphisms of formally étale {lean}`K⸨X⸩`-algebras preserve the residue. -/
@[simp]
theorem residue_mapAlgHom_algEquiv {L' : Type*} [CommRing L'] [Algebra K⸨X⸩ L'] [Algebra K L']
    [IsScalarTower K K⸨X⸩ L'] [Algebra.FormallyEtale K⸨X⸩ L'] (e : L ≃ₐ[K⸨X⸩] L')
    (ω : ContinuousKaehlerDifferential K L) :
    residue K L' (mapAlgHom (e : L →ₐ[K⸨X⸩] L') ω) = residue K L ω := by
  rw [residue_apply, residue_apply, trace_mapAlgHom_algEquiv]

/-- *Exact differentials have residue zero* (Tate $`(R_3)`), in every characteristic. -/
@[simp]
theorem residue_D (x : L) :
    residue K L (D K L x) = 0 := by
  rw [residue_apply, trace_D, TauCeti.ContinuousKaehlerDifferential.residue_D]

/-- *Integration by parts for residues*:
$`\operatorname{Res}_L(x d y) = -\operatorname{Res}_L(y d x)`. -/
theorem residue_smul_D (x y : L) :
    residue K L (x • D K L y) = -residue K L (y • D K L x) := by
  have h := residue_D (K := K) (L := L) (x * y)
  rw [(D K L).leibniz, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- *Residue of a logarithmic differential* (Tate $`(R_4)`): for any unit {lean}`u` of a formally
étale {lean}`K⸨X⸩`-algebra {lean}`L`, $`\operatorname{Res}_L(u^{-1} d u)` is the $`X`-adic order of
$`N_{L/K(\!(X)\!)}(u)` in {lean}`K`. -/
theorem residue_units_inv_smul_D (u : Lˣ) :
    residue K L ((↑u⁻¹ : L) • D K L u) = ((Algebra.norm K⸨X⸩ (u : L)).order : K) := by
  have hnu : Algebra.norm K⸨X⸩ (u : L) ≠ 0 := (Units.map (Algebra.norm K⸨X⸩) u).ne_zero
  have hlog : Algebra.trace K⸨X⸩ L (↑u⁻¹ * derivation K L u) =
      _root_.LaurentSeries.derivative K (Algebra.norm K⸨X⸩ (u : L)) *
        (Algebra.norm K⸨X⸩ (u : L))⁻¹ := by
    rw [derivative_norm_units, mul_comm (Algebra.norm K⸨X⸩ (u : L)), mul_inv_cancel_right₀ hnu]
  rw [residue_eq_coeff_neg_one_trace, LinearEquiv.map_smul, equivSelf_D, smul_eq_mul, hlog,
    _root_.LaurentSeries.coeff_neg_one_derivative_mul_inv]

/-- On a formally étale field extension $`F'/K(\!(X)\!)`,
$`\operatorname{Res}_{F'}(x^{-1}\, d x) = \operatorname{ord}(N_{F'/K(\!(X)\!)}(x))` for every
$`x : F'` (including $`x = 0`, where both sides vanish). -/
theorem residue_inv_smul_D {F' : Type*} [Field F'] [Algebra K⸨X⸩ F'] [Algebra K F']
    [IsScalarTower K K⸨X⸩ F'] [Algebra.FormallyEtale K⸨X⸩ F'] (x : F') :
    residue K F' (x⁻¹ • D K F' x) = ((Algebra.norm K⸨X⸩ x).order : K) := by
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases hF : Module.Finite K⸨X⸩ F'
    · simp [Algebra.norm_zero]
    · simp [Algebra.norm_eq_one_of_not_module_finite hF]
  · simpa [Units.val_inv_eq_inv_val] using residue_units_inv_smul_D (K := K) (Units.mk0 x hx)

end TraceAndResidue

/-! ### Transitivity in towers -/

section Tower

variable (K M L : Type*) [Field K] [CommRing M] [Algebra K⸨X⸩ M] [Algebra K M]
  [IsScalarTower K K⸨X⸩ M] [Algebra.FormallyEtale K⸨X⸩ M]
  [CommRing L] [Algebra K⸨X⸩ L] [Algebra K L] [IsScalarTower K K⸨X⸩ L]
  [Algebra M L] [Algebra.FormallyEtale K⸨X⸩ L]

/-- Relative differential trace $`\operatorname{Tr}_{L/M}`, an $`M`-linear map from
$`\Omega^1_{\mathrm{cont}}(L/K)` to $`\Omega^1_{\mathrm{cont}}(M/K)`, in a tower
{lean}`K⸨X⸩ → M → L` of formally étale {lean}`K⸨X⸩`-algebras. -/
noncomputable def traceTower :
    ContinuousKaehlerDifferential K L →ₗ[M] ContinuousKaehlerDifferential K M :=
  (equivSelf K M).symm.toLinearMap ∘ₗ
    Algebra.trace M L ∘ₗ
      (equivSelf K L).toLinearMap.restrictScalars M

variable {K M L}

@[simp]
theorem equivSelf_traceTower (ω : ContinuousKaehlerDifferential K L) :
    equivSelf K M (traceTower K M L ω) = Algebra.trace M L (equivSelf K L ω) :=
  (equivSelf K M).apply_symm_apply _

variable [IsScalarTower K⸨X⸩ M L]

/-- On a form $`x \cdot \omega` pulled back from {lean}`M` along $`M \to L`, the relative
differential trace applies {lean}`Algebra.trace M L` to {lean}`x`. -/
@[simp]
theorem traceTower_smul_mapAlgHom (x : L) (ω : ContinuousKaehlerDifferential K M) :
    traceTower K M L (x • mapAlgHom (IsScalarTower.toAlgHom K⸨X⸩ M L) ω) =
      Algebra.trace M L x • ω :=
  (equivSelf K M).injective <| by
    simp only [equivSelf_traceTower, map_smul, equivSelf_mapAlgHom, IsScalarTower.coe_toAlgHom',
      smul_eq_mul, ← Algebra.smul_def, mul_comm x]
    exact mul_comm _ _

/-- Tracing a form pulled back along a free step $`M \to L` multiplies it by
$`\operatorname{finrank}(M, L)`. -/
@[simp]
theorem traceTower_mapAlgHom [Module.Free M L] (ω : ContinuousKaehlerDifferential K M) :
    traceTower K M L (mapAlgHom (IsScalarTower.toAlgHom K⸨X⸩ M L) ω) =
      Module.finrank M L • ω := by
  rw [← one_smul L (mapAlgHom _ ω), traceTower_smul_mapAlgHom,
    TauCeti.Algebra.trace_one_smul]

/-- *$`\operatorname{Tr}_{L/M}(d x) = d(\operatorname{Tr}_{L/M} x)`.* In a tower
{lean}`K⸨X⸩ → M → L` of formally étale {lean}`K⸨X⸩`-algebras, the relative differential trace
commutes with $`d`. -/
@[simp]
theorem traceTower_D (x : L) :
    traceTower K M L (D K L x) = D K M (Algebra.trace M L x) :=
  (equivSelf K M).injective <| by
    rw [equivSelf_traceTower, equivSelf_D, equivSelf_D,
      (derivation K M).map_trace (derivation K L) (derivation_algebraMap_of_tower M)]

/-- *Transitivity of the differential trace* in a tower {lean}`K⸨X⸩ → M → L` with {lean}`L` free
over {lean}`M`. -/
@[simp]
theorem trace_traceTower [Module.Free M L] (ω : ContinuousKaehlerDifferential K L) :
    trace K M (traceTower K M L ω) = trace K L ω := by
  apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
  rw [equivLaurentSeries_trace, equivSelf_traceTower, equivLaurentSeries_trace,
    TauCeti.Algebra.trace_trace_of_free]

/-- *Trace invariance of the residue in towers*:
$`\operatorname{Res}_M(\operatorname{Tr}_{L/M} \omega) = \operatorname{Res}_L(\omega)`. -/
@[simp]
theorem residue_traceTower [Module.Free M L] (ω : ContinuousKaehlerDifferential K L) :
    residue K M (traceTower K M L ω) = residue K L ω := by
  rw [residue_apply, residue_apply, trace_traceTower]

end Tower

end ContinuousKaehlerDifferential

end TauCeti.LaurentSeries.Extension
