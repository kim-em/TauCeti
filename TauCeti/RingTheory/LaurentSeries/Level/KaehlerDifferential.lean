/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Residue
public import TauCeti.RingTheory.LaurentSeries.Level.Trace

import TauCeti.RingTheory.Derivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous one-forms of a ramified level and their trace

Let $`L = K(\!(u)\!)` be the ramified level of degree $`d` over $`F = K(\!(t)\!)`, where $`t = u^d`
({name}`TauCeti.LaurentSeries.Level` applied to $`K` and $`d`). Its continuous one-forms
$`\Omega^1_{\mathrm{cont}}(L/K)` are the continuous one-forms
{name}`TauCeti.ContinuousKaehlerDifferential` over $`K` of $`K(\!(X)\!)` read in the level variable
$`u`, with the scalar action of $`L`; every one is $`g\,du` for a unique $`g \in L`. Pulling back
along $`t = u^d` gives the $`F`-linear map

$`\Omega^1_{\mathrm{cont}}(F/K) \to \Omega^1_{\mathrm{cont}}(L/K)`,
$`f dt \mapsto f (u^d) d(u^d) = f (u^d) d u^{d - 1} du`,

which sends $`d f` to $`d (f (u^d))`. Since $`dt = d u^{d - 1} du`, every one-form on $`L` is a
multiple of $`dt` exactly when $`d` is nonzero in $`K`, that is, when $`L/F` is separable. Then the
pullback extends to an isomorphism of $`L`-modules

$`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)`,
$`g \otimes \omega \mapsto g \omega`,

and the trace of $`L/F` acts on the first factor. This gives the trace of one-forms
$`\operatorname{Tr}_{L/F} : \Omega^1_{\mathrm{cont}}(L/K) \to \Omega^1_{\mathrm{cont}}(F/K)`,
$`g dt \mapsto \operatorname{Tr}_{L/F} (g) dt`. It preserves residues:
$`\operatorname{Res}_F (\operatorname{Tr}_{L/F} \omega) = \operatorname{Res}_L \omega`, where
$`\operatorname{Res}_F(f(dt))` is the coefficient of $`t^{-1}` in $`f` and
$`\operatorname{Res}_L(g(du))` is the coefficient of $`u^{-1}` in $`g`.

When the characteristic of $`K` divides $`d`, the form $`dt` vanishes on $`L`, so the pullback is
zero
({forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.map_eq_zero_iff)}`Level.ContinuousKaehlerDifferential.map_eq_zero_iff`).

## Main definitions

* {forward}`TauCeti.LaurentSeries.Level.derivation` applied to $`K` and $`d`: the $`K`-derivation
  $`d/du` of level $`d` in its level variable $`u`.
* {forward}`TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential` applied to $`K` and $`d`: the
  continuous one-forms $`\Omega^1_{\mathrm{cont}}(L/K)` of level $`d`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.equivLevel)}`Level.ContinuousKaehlerDifferential.equivLevel`
  applied to $`K` and $`d`: the $`L`-linear equivalence $`\Omega^1_{\mathrm{cont}}(L/K) \simeq L`,
  $`g du \mapsto g`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.D)}`Level.ContinuousKaehlerDifferential.D`
  applied to $`K` and $`d`: the continuous differential $`d_u : L \to \Omega^1_{\mathrm{cont}}(L/K)`
  in the level parameter $`u`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.map)}`Level.ContinuousKaehlerDifferential.map`
  applied to $`K` and $`d`: the pullback
  $`\Omega^1_{\mathrm{cont}}(F/K) \to \Omega^1_{\mathrm{cont}}(L/K)` along $`t = u^d`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.tensorEquiv)}`Level.ContinuousKaehlerDifferential.tensorEquiv`
  applied to $`K` and $`d`: for $`d` nonzero in $`K`, the $`L`-linear equivalence
  $`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.trace)}`Level.ContinuousKaehlerDifferential.trace`
  applied to $`K` and $`d`: for $`d` nonzero in $`K`, the trace
  $`\Omega^1_{\mathrm{cont}}(L/K) \to \Omega^1_{\mathrm{cont}}(F/K)`.

## Main results

* {forward}`TauCeti.LaurentSeries.Level.derivation_parameter`: $`d/\operatorname{du}(u) = 1`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.map_D)}`Level.ContinuousKaehlerDifferential.map_D`:
  the pullback of $`d f` is $`d_u (f (u^d))`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.equivLevel_map)}`Level.ContinuousKaehlerDifferential.equivLevel_map`:
  the pullback of $`f\,dt` is $`f (u^d) d u^{d - 1} du`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.map_eq_zero_iff)}`Level.ContinuousKaehlerDifferential.map_eq_zero_iff`:
  the pullback vanishes exactly when $`d` vanishes in $`K`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.tensorEquiv_tmul)}`Level.ContinuousKaehlerDifferential.tensorEquiv_tmul`:
  the equivalence sends $`g \otimes \omega` to $`g` times the pullback of $`\omega`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.trace_smul_map)}`Level.ContinuousKaehlerDifferential.trace_smul_map`:
  $`\operatorname{Tr}_{L/F} (g \omega) = \operatorname{Tr}_{L/F} (g) \omega` for $`\omega` a
  one-form on $`F`.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.trace_map)}`Level.ContinuousKaehlerDifferential.trace_map`:
  the trace of a pulled back one-form is $`d` times the form.
* {forward (full := TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.residue_trace)}`Level.ContinuousKaehlerDifferential.residue_trace`:
  $`\operatorname{Res}_F (\operatorname{Tr}_{L/F} \omega) = \operatorname{Res}_L \omega`.

## References

* J. Tate, _Residues of differentials on curves_, Ann. Sci. ÉNS 1 (1968), for the trace of
  differentials in a finite separable extension and its compatibility with residues.
-/

public section

open HahnSeries LaurentSeries TensorProduct
open scoped LaurentSeries

namespace TauCeti.LaurentSeries.Level

variable (K : Type*) [Field K] (d : ℕ+)

/-- The {lean}`K`-derivation $`d/du` of the ramified level {lean}`Level K d` ($`L = K(\!(u)\!)`,
$`u^d = t`) in its level variable $`u`: the formal derivative of {lean}`K⸨X⸩` transported across
{name}`ringEquivLaurentSeries`. -/
noncomputable def derivation : Derivation K (Level K d) (Level K d) :=
  let e := algEquivLaurentSeries K d
  letI : Module K K⸨X⸩ := Algebra.toModule
  -- `e.symm` is linear for the coefficientwise `K`-action on `K⸨X⸩`, so it is made an `AlgHom`
  -- for the `K`-algebra structure inherited from `K⟦X⟧` by hand.
  let f : K⸨X⸩ →ₐ[K] Level K d :=
    { (e.symm : K⸨X⸩ →+* Level K d) with
      commutes' r := by
        change e.symm (Algebra.algebraMap (R := K) (A := K⸨X⸩) r) = _
        have hC : (HahnSeries.C r : K⸨X⸩) = r • (1 : K⸨X⸩) := by
          rw [← HahnSeries.C_mul_eq_smul, mul_one]
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C, hC, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one] }
  (laurentSeriesAlgebraDerivation K).liftOfRightInverse
    (f := f) (f_inv := e) e.symm_apply_apply (by simp)

/-- In the level variable $`u`, {lean}`Level.derivation K d` is the formal derivative of
{lean}`K⸨X⸩`. -/
@[simp]
theorem ringEquivLaurentSeries_derivation {K : Type*} [Field K] {d : ℕ+} (x : Level K d) :
    ringEquivLaurentSeries K d (Level.derivation K d x) =
      derivative K (ringEquivLaurentSeries K d x) := by
  obtain ⟨y, rfl⟩ := (algEquivLaurentSeries K d).symm.surjective x
  -- `Level.derivation K d` is `e.symm ∘ d/dX ∘ e` by definition, with `e = algEquivLaurentSeries`.
  change ringEquivLaurentSeries K d ((algEquivLaurentSeries K d).symm
    (laurentSeriesAlgebraDerivation K
      (algEquivLaurentSeries K d ((algEquivLaurentSeries K d).symm y)))) = _
  simp

/-- The level derivation sends the level parameter $`u` to $`1`. -/
@[simp]
theorem derivation_parameter :
    Level.derivation K d (parameter K d) = 1 := by
  apply (ringEquivLaurentSeries K d).injective
  simp

/-- The *continuous one-forms* $`\Omega^1_{\mathrm{cont}}(L/K)` of the ramified level
$`L = K(\!(u)\!)`, $`u^d = t`: a wrapped copy of the continuous one-forms of {lean}`K⸨X⸩`, read in
the level variable $`u` and carrying the scalar action of $`L`. The wrapper keeps this action apart
from the $`K(\!(t)\!)`-module structure of $`\Omega^1_{\mathrm{cont}}(K(\!(X)\!)/K)` itself. -/
@[ext]
structure ContinuousKaehlerDifferential (K : Type*) [Field K] (d : ℕ+) where
  ofForm ::
  /-- The continuous one-form of {lean}`K⸨X⸩`, in the level variable, underlying a one-form of a
  ramified level. -/
  toForm : TauCeti.ContinuousKaehlerDifferential K

namespace ContinuousKaehlerDifferential

/-- The underlying continuous one-form of {lean}`K⸨X⸩` of a one-form of level {lean}`d`. -/
def equivForm :
    Level.ContinuousKaehlerDifferential K d ≃ TauCeti.ContinuousKaehlerDifferential K where
  toFun := toForm
  invFun := ofForm
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup (Level.ContinuousKaehlerDifferential K d) :=
  (equivForm K d).addCommGroup

/-- The identification of the one-forms of level {lean}`d` with the continuous one-forms of
{lean}`K⸨X⸩` in the level variable $`u`. -/
noncomputable def addEquivContinuousKaehlerDifferential :
    Level.ContinuousKaehlerDifferential K d ≃+ TauCeti.ContinuousKaehlerDifferential K :=
  (equivForm K d).addEquiv

/-- Reading a form constructed in the level variable recovers the original Laurent form. -/
@[simp]
theorem addEquivContinuousKaehlerDifferential_ofForm
    (ω : TauCeti.ContinuousKaehlerDifferential K) :
    addEquivContinuousKaehlerDifferential K d (ofForm ω) = ω :=
  (rfl)

/-- The level acts on its one-forms through its underlying Laurent series in $`u`. -/
noncomputable instance : Module (Level K d) (Level.ContinuousKaehlerDifferential K d) :=
  letI := Module.compHom (TauCeti.ContinuousKaehlerDifferential K)
    (ringEquivLaurentSeries K d).toRingHom
  (addEquivContinuousKaehlerDifferential K d).module (Level K d)

/-- The base field $`K(\!(t)\!)` acts on the one-forms of level {lean}`d` through the level. -/
noncomputable instance : Module K⸨X⸩ (Level.ContinuousKaehlerDifferential K d) :=
  Module.compHom _ (Algebra.algebraMap K⸨X⸩ (Level K d))

instance : IsScalarTower K⸨X⸩ (Level K d) (Level.ContinuousKaehlerDifferential K d) :=
  -- `f • ω` is `algebraMap f • ω` by definition of the restricted action.
  ⟨fun f g ω ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- Constants act on the one-forms of level {lean}`d` through the level. -/
noncomputable instance : Module K (Level.ContinuousKaehlerDifferential K d) :=
  Module.compHom _ (Algebra.algebraMap K (Level K d))

instance : IsScalarTower K (Level K d) (Level.ContinuousKaehlerDifferential K d) :=
  -- `c • ω` is `algebraMap c • ω` by definition of `Module.compHom`.
  ⟨fun c g ω ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩

instance : IsScalarTower K K⸨X⸩ (Level.ContinuousKaehlerDifferential K d) where
  smul_assoc c f ω := by
    rw [← IsScalarTower.algebraMap_smul (Level K d) (c • f),
      ← IsScalarTower.algebraMap_smul (Level K d) f, ← C_mul_eq_smul,
      ← _root_.LaurentSeries.algebraMap_apply, map_mul,
      ← IsScalarTower.algebraMap_apply K K⸨X⸩ (Level K d), ← Algebra.smul_def, smul_assoc]

variable {K d}

/-- The scalar action of the level on its one-forms is that of the underlying Laurent series. -/
@[simp]
theorem addEquivContinuousKaehlerDifferential_smul (g : Level K d)
    (ω : Level.ContinuousKaehlerDifferential K d) :
    addEquivContinuousKaehlerDifferential K d (g • ω) =
      ringEquivLaurentSeries K d g • addEquivContinuousKaehlerDifferential K d ω :=
  (rfl)

/-- The base field $`K(\!(t)\!)` acts on the one-forms of level {lean}`d` through the expansion
$`t \mapsto u^d`. -/
@[simp]
theorem addEquivContinuousKaehlerDifferential_laurentSeries_smul (f : K⸨X⸩)
    (ω : Level.ContinuousKaehlerDifferential K d) :
    addEquivContinuousKaehlerDifferential K d (f • ω) =
      expand K d f • addEquivContinuousKaehlerDifferential K d ω := by
  rw [← IsScalarTower.algebraMap_smul (Level K d) f, addEquivContinuousKaehlerDifferential_smul,
    algebraMap_apply]

/-- Constants act on the one-forms of level {lean}`d` as on the underlying Laurent one-forms. -/
@[simp]
theorem addEquivContinuousKaehlerDifferential_const_smul (c : K)
    (ω : Level.ContinuousKaehlerDifferential K d) :
    addEquivContinuousKaehlerDifferential K d (c • ω) =
      c • addEquivContinuousKaehlerDifferential K d ω := by
  rw [← IsScalarTower.algebraMap_smul (Level K d) c, addEquivContinuousKaehlerDifferential_smul,
    ringEquivLaurentSeries_algebraMap_const, ← IsScalarTower.algebraMap_smul K⸨X⸩ c]

variable (K d)

/-- *One-forms of a level are multiples of $`du`.* The $`L`-linear equivalence
$`\Omega^1_{\mathrm{cont}}(L/K) \simeq L` sending $`g\,du` to $`g`. -/
noncomputable def equivLevel :
    Level.ContinuousKaehlerDifferential K d ≃ₗ[Level K d] Level K d where
  toFun ω := (ringEquivLaurentSeries K d).symm
    (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K
      (addEquivContinuousKaehlerDifferential K d ω))
  invFun g := (addEquivContinuousKaehlerDifferential K d).symm
    ((TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).symm
      (ringEquivLaurentSeries K d g))
  map_add' ω η := by simp
  map_smul' g ω := by simp
  left_inv ω := by simp
  right_inv g := by simp

variable {K d}

/-- The coordinate of a one-form of level {lean}`d` in $`du` is its coordinate in $`dX` read in the
level variable. -/
@[simp]
theorem ringEquivLaurentSeries_equivLevel (ω : Level.ContinuousKaehlerDifferential K d) :
    ringEquivLaurentSeries K d (equivLevel K d ω) =
      TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K
        (addEquivContinuousKaehlerDifferential K d ω) :=
  (ringEquivLaurentSeries K d).apply_symm_apply _

variable (K d) in
/-- The continuous differential $`d_u : L \to \Omega^1_{\mathrm{cont}}(L/K)` of level {lean}`d`,
read in the level variable $`u`. -/
noncomputable def D : Derivation K (Level K d) (Level.ContinuousKaehlerDifferential K d) :=
  (equivLevel K d).symm.toLinearMap.compDer (Level.derivation K d)

/-- In coordinates, $`d_u x` has coefficient $`dx / du` in $`du`. -/
@[simp]
theorem equivLevel_D (x : Level K d) :
    equivLevel K d (D K d x) =
      (ringEquivLaurentSeries K d).symm (derivative K (ringEquivLaurentSeries K d x)) := by
  rw [D, LinearMap.compDer_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  apply (ringEquivLaurentSeries K d).injective
  rw [ringEquivLaurentSeries_derivation, RingEquiv.apply_symm_apply]

/-- In the level variable $`u`, {lean}`D K d` is the continuous differential of {lean}`K⸨X⸩`. -/
@[simp]
theorem addEquivContinuousKaehlerDifferential_D (x : Level K d) :
    addEquivContinuousKaehlerDifferential K d (D K d x) =
      TauCeti.ContinuousKaehlerDifferential.D K (ringEquivLaurentSeries K d x) := by
  apply (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).injective
  rw [← ringEquivLaurentSeries_equivLevel, equivLevel_D,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D, RingEquiv.apply_symm_apply]

/-! ### Pulling back one-forms along $`t = u^d` -/

variable (K d)

/-- *Pulling back one-forms along $`t = u^d`.* The $`F`-linear map
$`\Omega^1_{\mathrm{cont}}(F/K) \to \Omega^1_{\mathrm{cont}}(L/K)`, $`f dt \mapsto f (u^d) d(u^d)`:
the substitution $`X \mapsto X^d` into continuous one-forms, read on level {lean}`d`. -/
noncomputable def map :
    TauCeti.ContinuousKaehlerDifferential K →ₗ[K⸨X⸩] Level.ContinuousKaehlerDifferential K d where
  toFun ω := (addEquivContinuousKaehlerDifferential K d).symm
    (TauCeti.ContinuousKaehlerDifferential.subst (K := K) (φ := PowerSeries.X ^ (d : ℕ))
      (by simp) (pow_ne_zero _ PowerSeries.X_ne_zero) ω)
  map_add' ω η := by simp
  map_smul' f ω := by
    apply (addEquivContinuousKaehlerDifferential K d).injective
    simp [TauCeti.LaurentSeries.substAlgHom_X_pow_eq_expand]

variable {K d}

/-- The pullback along $`t = u^d` is the substitution $`X \mapsto X^d` into one-forms. -/
theorem addEquivContinuousKaehlerDifferential_map (ω : TauCeti.ContinuousKaehlerDifferential K) :
    addEquivContinuousKaehlerDifferential K d (map K d ω) =
      TauCeti.ContinuousKaehlerDifferential.subst (K := K) (φ := PowerSeries.X ^ (d : ℕ))
        (by simp) (pow_ne_zero _ PowerSeries.X_ne_zero) ω :=
  (addEquivContinuousKaehlerDifferential K d).apply_symm_apply _

/-- Pulling back $`d f` along $`t = u^d` yields the level differential of the image of {lean}`f`. -/
@[simp]
theorem map_D (f : K⸨X⸩) :
    map K d (TauCeti.ContinuousKaehlerDifferential.D K f) =
      D K d (Algebra.algebraMap K⸨X⸩ (Level K d) f) := by
  apply (addEquivContinuousKaehlerDifferential K d).injective
  simp [addEquivContinuousKaehlerDifferential_map,
    TauCeti.LaurentSeries.substAlgHom_X_pow_eq_expand]

/-- In coordinates, the pullback sends $`f\,dt` to $`f (u^d) d u^{d - 1} du`. -/
@[simp]
theorem equivLevel_map (ω : TauCeti.ContinuousKaehlerDifferential K) :
    equivLevel K d (map K d ω) =
      Algebra.algebraMap K⸨X⸩ (Level K d)
          (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K ω) *
        (ringEquivLaurentSeries K d).symm (derivative K (single (d : ℤ) 1)) := by
  apply (ringEquivLaurentSeries K d).injective
  simp [addEquivContinuousKaehlerDifferential_map,
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_subst,
    TauCeti.LaurentSeries.substAlgHom_X_pow_eq_expand, single_pow]

/-- *The pullback vanishes in characteristic dividing {lean}`d`.* Pulling back along $`t = u^d` is
zero exactly when {lean}`d` vanishes in {lean}`K`, since $`dt = d u^{d - 1} du`. -/
theorem map_eq_zero_iff : map K d = 0 ↔ ((d : ℕ) : K) = 0 := by
  rw [← Int.cast_natCast, ← derivative_single_one_eq_zero_iff (R := K)]
  constructor
  · intro h
    have h1 := congrArg (equivLevel K d) (LinearMap.congr_fun h
      ((TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).symm 1))
    simpa using h1
  · intro h
    refine LinearMap.ext fun ω ↦ (equivLevel K d).injective ?_
    simp [h]

/-! ### Scalar extension and the trace -/

section Separable

variable [NeZero ((d : ℕ) : K)]

private theorem symm_derivative_single_ne_zero :
    (ringEquivLaurentSeries K d).symm (derivative K (single (d : ℤ) 1)) ≠ 0 :=
  (RingEquiv.map_ne_zero_iff _).mpr derivative_single_natCast_one_ne_zero

variable (K d)

/-- *Scalar extension of one-forms.* When {lean}`d` is nonzero in {lean}`K`, the one-forms of the
level $`L = K(\!(u)\!)` are the scalar extension of those of $`F = K(\!(t)\!)`: the $`L`-linear
equivalence $`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)`
sending $`g \otimes \omega` to $`g` times the pullback of $`\omega`
({forward}`TauCeti.LaurentSeries.Level.ContinuousKaehlerDifferential.tensorEquiv_tmul`).
-/
noncomputable def tensorEquiv :
    Level K d ⊗[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K ≃ₗ[Level K d]
      Level.ContinuousKaehlerDifferential K d :=
  (AlgebraTensorModule.congr (LinearEquiv.refl (Level K d) (Level K d))
      (TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K).toLinearEquiv).trans <|
    (AlgebraTensorModule.rid K⸨X⸩ (Level K d) (Level K d)).trans <|
      (LinearEquiv.smulOfNeZero (Level K d) (Level K d) _
        (symm_derivative_single_ne_zero (K := K) (d := d))).trans (equivLevel K d).symm

variable {K d}

/-- The equivalence
$`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)` sends
$`g \otimes \omega` to {lean}`g` times the pullback of {lean}`ω`. -/
@[simp]
theorem tensorEquiv_tmul (g : Level K d) (ω : TauCeti.ContinuousKaehlerDifferential K) :
    tensorEquiv K d (g ⊗ₜ ω) = g • map K d ω := by
  apply (equivLevel K d).injective
  simp [tensorEquiv, Algebra.smul_def, mul_comm, mul_left_comm]

/-- The equivalence
$`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)` is the scalar
extension of the pullback along $`t = u^d`. -/
theorem toLinearMap_tensorEquiv :
    (tensorEquiv K d).toLinearMap = (map K d).liftBaseChange (Level K d) :=
  TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun g ω ↦ by simp

variable (K d)

/-- *The trace of one-forms.* When {lean}`d` is nonzero in {lean}`K`, the trace
$`\operatorname{Tr}_{L/F} : \Omega^1_{\mathrm{cont}}(L/K) \to \Omega^1_{\mathrm{cont}}(F/K)` of the
level $`L = K(\!(u)\!)` over $`F = K(\!(t)\!)`: the trace of $`L/F` on the first factor of
$`L \otimes_F \Omega^1_{\mathrm{cont}}(F/K) \simeq \Omega^1_{\mathrm{cont}}(L/K)`. It sends $`g\,dt`
to $`\operatorname{Tr}_{L/F} (g) dt`. -/
noncomputable def trace :
    Level.ContinuousKaehlerDifferential K d →ₗ[K⸨X⸩] TauCeti.ContinuousKaehlerDifferential K :=
  (TensorProduct.lid K⸨X⸩ _).toLinearMap ∘ₗ
    (Algebra.trace K⸨X⸩ (Level K d)).rTensor _ ∘ₗ
      ((tensorEquiv K d).symm.restrictScalars K⸨X⸩).toLinearMap

variable {K d}

/-- *The trace of $`g \omega`.* For a one-form {lean}`ω` on $`F`, the trace of {lean}`g` times its
pullback is $`\operatorname{Tr}_{L/F} (g) \omega`. -/
@[simp]
theorem trace_smul_map (g : Level K d) (ω : TauCeti.ContinuousKaehlerDifferential K) :
    trace K d (g • map K d ω) = Algebra.trace K⸨X⸩ (Level K d) g • ω := by
  rw [← tensorEquiv_tmul]
  simp [trace, -tensorEquiv_tmul]

/-- The trace of a pulled back one-form is {lean}`d` times the form. -/
@[simp]
theorem trace_map (ω : TauCeti.ContinuousKaehlerDifferential K) :
    trace K d (map K d ω) = (d : ℕ) • ω := by
  have h : Algebra.trace K⸨X⸩ (Level K d) 1 = (d : ℕ) • 1 := by
    simpa using trace_parameter_zpow (K := K) d 0
  rw [← one_smul (Level K d) (map K d ω), trace_smul_map, h, smul_assoc, one_smul]

/-- In coordinates, the trace of $`g\,du` is the trace of $`g / (d u^{d - 1})` times $`dt`. -/
theorem equivLaurentSeries_trace (ω : Level.ContinuousKaehlerDifferential K d) :
    TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries K (trace K d ω) =
      Algebra.trace K⸨X⸩ (Level K d)
        (equivLevel K d ω /
          (ringEquivLaurentSeries K d).symm (derivative K (single (d : ℤ) 1))) := by
  set c := (ringEquivLaurentSeries K d).symm (derivative K (single (d : ℤ) (1 : K)))
  have hω : ω = (equivLevel K d ω / c) •
      map K d (TauCeti.ContinuousKaehlerDifferential.D K (single 1 1)) := by
    apply (equivLevel K d).injective
    simpa [c] using (div_mul_cancel₀ (equivLevel K d ω) symm_derivative_single_ne_zero).symm
  conv_lhs => rw [hω]
  rw [trace_smul_map, map_smul, TauCeti.ContinuousKaehlerDifferential.equivLaurentSeries_D,
    smul_eq_mul]
  simp

/-- *The trace preserves residues.* When {lean}`d` is nonzero in {lean}`K`, for every one-form
$`\omega = g du` on the level $`L = K(\!(u)\!)`, the residue of $`\operatorname{Tr}_{L/F} \omega` at
$`t` is the residue of {lean}`ω` at $`u`:
$`\operatorname{Res}_F (\operatorname{Tr}_{L/F} \omega) = \operatorname{Res}_L \omega`. -/
theorem residue_trace (ω : Level.ContinuousKaehlerDifferential K d) :
    TauCeti.ContinuousKaehlerDifferential.residue K (trace K d ω) =
      (ringEquivLaurentSeries K d (equivLevel K d ω)).coeff (-1) := by
  rw [TauCeti.ContinuousKaehlerDifferential.residue_apply, equivLaurentSeries_trace,
    coeff_neg_one_trace, map_div₀, RingEquiv.apply_symm_apply,
    div_mul_cancel₀ _ derivative_single_natCast_one_ne_zero]

end Separable

end ContinuousKaehlerDifferential

end TauCeti.LaurentSeries.Level
