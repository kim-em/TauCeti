/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.AreaClass
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
import TauCeti.AlgebraicTopology.Singular.Kunneth.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology class of the symplectic form of a suspension

Let $`\varphi` be a diffeomorphism of a manifold $`M` preserving a closed two-form $`\sigma`, let
$`Y_{\varphi}` be its smooth mapping torus and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the suspension form
$`\Omega = ds \land dt + \omega_v` ({name}`TauCeti.SmoothMappingTorus.suspensionClosedForm`). This
file identifies the periods of $`\Omega` on $`H_2(X_{\varphi}; \mathbb{Z})` with those of an
integral class of the form $`t + L v`.

*The class $`t`.* The integral class of $`ds \land dt` is
$`t = \operatorname{pr}_1^* [ds] \smile \operatorname{pr}_2^* [dt] \in H^2(X_{\varphi}; \mathbb{Z})`
({forward}`TauCeti.SmoothMappingTorus.wedgeTimeClass`), the cup product of the angular class of the
circle with the integral class of the time form of $`Y_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.timeClass`). In the decomposition
$`H^2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z}) \simeq H^2(Y_{\varphi}; \mathbb{Z}) \times H^1(Y_{\varphi}; \mathbb{Z})`
by slant products ({name}`TopCat.singularCohomologyAddCircleProdSlantEquiv`) it is $`(0, [dt])`. The
periods of $`ds \land dt` are the values of $`t`
({forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm`): by the Künneth
splitting
$`H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z}) \simeq H_2(Y_{\varphi}; \mathbb{Z}) \times H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TopCat.singularHomologyAddCircleProdEquiv`) it suffices to compare them on the two summands.

* On a class $`(s_0, \cdot)_* a` of the slice over a point both vanish: $`ds \land dt` is pulled
  back from the torus $`(\mathbb{R} / \mathbb{Z})^2` along $`id \times p`
  ({name}`TauCeti.SmoothMappingTorus.wedgeTimeForm_eq_mpullback_prodMap`), which sends the slice
  into a circle, and $`H_2(\mathbb{R} / \mathbb{Z}; \mathbb{Z}) = 0`; and $`t` restricts to the
  slice as its slant product by the class of the point, which is $`0`.
* On a cross class $`[\mathbb{R} / \mathbb{Z}] \times c` both are the time period
  $`N(c) = \int_c dt`: the period of $`ds \land dt` by
  {name (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass)}`closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass`,
  and the value of $`t` because its slant product by the circuit class is $`[dt]`.

This needs no hypothesis on $`M`.

*The class of $`\Omega`.* Now let $`M` be a closed connected oriented surface, $`\varphi`
orientation-preserving with $`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})`, so that
$`b_1(Y_{\varphi}) = 1`, and let $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pair to one with the fibre
class $`\iota_*[M]_{\mathbb{Z}}`. The vertical form $`\omega_v` is the fiber form $`\sigma_v` pulled
back along the projection $`pr_2 : X_{\varphi} \to Y_{\varphi}`, and the periods of $`\sigma_v` are
those of $`L v` for its period $`L` on the fibre class
({name}`TauCeti.SmoothMappingTorus.fiberPeriodHom_mul_singularKronecker`). Hence the periods of
$`\Omega = ds \land dt + \omega_v` are those of $`t + L \operatorname{pr}_2^* v`
({forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm`):

$`\int_y \Omega = \langle t, y\rangle + L \langle \operatorname{pr}_2^* v, y\rangle` for every
$`y \in H_2(X_{\varphi}; \mathbb{Z})`.

Since a real cohomology class is determined by its values on integral homology, this is the identity
$`[\Omega] = t + L v` of real cohomology classes, read in
$`\operatorname{Hom}(H_2(X_{\varphi}; \mathbb{Z}), \mathbb{R})`. By
{name (full := TauCeti.SmoothMappingTorus.fiberPeriodHom_singularHomologyMap_fiberInclusion_intFundamentalClass_eq_neg_integralTopForm)}`fiberPeriodHom_singularHomologyMap_fiberInclusion_intFundamentalClass_eq_neg_integralTopForm`,
$`L = -\int_M \sigma`: periods on the integral fundamental class of an oriented surface are minus
integrals. For a class $`v` pairing to $`-1` with $`\iota_*[M]_{\mathbb{Z}}`, that is to one with
the opposite fibre class $`-\iota_*[M]_{\mathbb{Z}}`, on which $`\sigma` has period
$`\int_M \sigma`, this reads $`[\Omega] = t + (\int_M \sigma) v` (see
{forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_of_singularKronecker_eq_neg_one)}`closedFormHomologyPeriod_suspensionClosedForm_of_singularKronecker_eq_neg_one`).

*Signs.* The two normalizations of $`v` are not interchangeable. For $`v` pairing to one with
$`\iota_*[M]_{\mathbb{Z}}`, the canonical class is $`\kappa = (2g - 2) \operatorname{pr}_2^* v`
modulo torsion
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.CanonicalClass")}`TauCeti.SmoothMappingTorus.isOfFinAddOrder_suspensionCanonicalClass_sub_smul`),
but $`L = -\int_M \sigma` is negative for an area form $`\sigma`. For $`v` pairing to $`-1`, the
coefficient $`\int_M \sigma` is positive, but then $`\kappa = -(2g - 2) \operatorname{pr}_2^* v`
modulo torsion. So with these sign conventions no single $`v` gives both $`\kappa = (2g - 2) v` and
a positive coefficient, as the chamber computations of
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber` assume together.

## Main definitions

* {forward_lean (ns := TauCeti.SmoothMappingTorus)}`wedgeTimeClass φ`: the integral class
  $`t = [ds] \smile [dt]`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm`: the periods of
  $`ds \land dt` are the values of $`t`.
* {forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_mul_singularKronecker`:
  the periods of $`\omega_v` are those of $`L \operatorname{pr}_2^* v` when $`v` pairs to one with
  the fibre class.
* {forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm`: the periods
  of $`\Omega` are those of $`t + L \operatorname{pr}_2^* v`.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_of_singularKronecker_eq_neg_one)}`closedFormHomologyPeriod_suspensionClosedForm_of_singularKronecker_eq_neg_one`:
  for $`v` pairing to $`-1` with $`\iota_*[M]_{\mathbb{Z}}`, the periods of $`\Omega` are those of
  $`t + (\int_M \sigma) \operatorname{pr}_2^* v`.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
* A. Hatcher, _Algebraic Topology_, Section 3.B (the Künneth formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Module
open scoped Manifold ContDiff

-- The Kronecker map is stated with the linear structure of `ModuleCat ℤ` as a category of modules
-- over a commutative ring, which instance search would otherwise not find.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SmoothMappingTorus

section WedgeTimeClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M}

variable (φ) in
/-- *The integral class of $`ds \land dt`* on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`: the
cup product $`t = \operatorname{pr}_1^* [ds] \smile \operatorname{pr}_2^* [dt]` of the angular class
of the circle with the integral class of the time form of the mapping torus. Its values are the
periods of $`ds \land dt`
({forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm`). -/
def wedgeTimeClass :
    (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularCup ℤ
    (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ _) 1
      (AddCircle.angularClass 1))
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 1 (timeClass φ))

variable (φ) in
/-- The class $`t` is the cup product
$`\operatorname{pr}_1^* [ds] \smile \operatorname{pr}_2^* [dt]`. -/
theorem wedgeTimeClass_def :
    wedgeTimeClass φ =
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularCup ℤ
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ _) 1
          (AddCircle.angularClass 1))
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 1 (timeClass φ)) :=
  (rfl)

/-- In the decomposition of $`H^2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` by
slant products, the class $`t` is $`(0, [dt])`: its slant product by the class of a point vanishes,
and its slant product by the circuit class is the integral class of the time form. -/
theorem singularCohomologyAddCircleProdSlantEquiv_wedgeTimeClass (s₀ : UnitAddCircle) :
    TopCat.singularCohomologyAddCircleProdSlantEquiv (𝟙_ (ModuleCat.{0} ℤ))
      (TopCat.of (SmoothMappingTorus φ)) s₀ 1 (wedgeTimeClass φ) = (0, timeClass φ) := by
  rw [← AddEquiv.eq_symm_apply, TopCat.singularCohomologyAddCircleProdSlantEquiv_symm_apply,
    map_zero, zero_add, wedgeTimeClass_def]

/-- *$`t` vanishes on the slices over points*: for every $`a \in H_2(Y_{\varphi}; \mathbb{Z})` and
$`s_0 \in \mathbb{R} / \mathbb{Z}`, the class $`t` vanishes on the image $`(s_0, \cdot)_* a` of
{lean}`a` in the slice over {lean}`s₀`. -/
@[simp]
theorem singularKronecker_wedgeTimeClass_singularHomologyMap_prodMk
    (a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2)
    (s₀ : UnitAddCircle) :
    (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
      (wedgeTimeClass φ) (ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.const _ s₀).prodMk (ContinuousMap.id _)) a) = 0 := by
  -- The restriction of `t` to the slice over `s₀` is its slant product by `[s₀]`, which is `0`.
  have h1 := TopCat.singularSlant_singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ))
    (TopCat.of UnitAddCircle) (TopCat.of (SmoothMappingTorus φ)) (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 2
    s₀ (1 : ℤ) (fun s ↦ by simp) (wedgeTimeClass φ)
  have h2 : TopCat.singularSlant ℤ (𝟙_ (ModuleCat.{0} ℤ)) (TopCat.of UnitAddCircle)
      (TopCat.of (SmoothMappingTorus φ)) (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 0 2 2 (zero_add _)
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) s₀ (1 : ℤ)) (wedgeTimeClass φ) =
        0 := by
    have h := congrArg Prod.fst
      (singularCohomologyAddCircleProdSlantEquiv_wedgeTimeClass (φ := φ) s₀)
    rw [TopCat.singularCohomologyAddCircleProdSlantEquiv_apply] at h
    exact h
  have h3 := TopCat.singularKronecker_naturality
    (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const (SmoothMappingTorus φ) s₀))
      (𝟙 (TopCat.of (SmoothMappingTorus φ)))) ℤ 2 (wedgeTimeClass φ)
  rw [← h1, h2] at h3
  have h4 := congrArg (fun g ↦ g.hom a) h3
  simp only [map_zero, ModuleCat.hom_comp, ModuleCat.hom_zero] at h4
  exact h4.symm

/-- *The values of $`t` on the cross summand are time periods*: on the cross product
$`[\mathbb{R} / \mathbb{Z}] \times c` of the circuit class of the circle with
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`, the class $`t` takes the value $`N(c) = \int_c dt`. -/
@[simp]
theorem singularKronecker_wedgeTimeClass_singularHomologyCrossBilinear_fundamentalClass
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
      (wedgeTimeClass φ) (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c) =
      intTimePeriodHom φ c := by
  -- The value on `[ℝ / ℤ] × c` is the value of the slant product by `[ℝ / ℤ]`, which is `[dt]`.
  have h2 : TopCat.singularSlant ℤ (𝟙_ (ModuleCat.{0} ℤ)) (TopCat.of UnitAddCircle)
      (TopCat.of (SmoothMappingTorus φ)) (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
      (AddCircle.fundamentalClass 1) (wedgeTimeClass φ) = timeClass φ := by
    have h := congrArg Prod.snd
      (singularCohomologyAddCircleProdSlantEquiv_wedgeTimeClass (φ := φ) 0)
    rw [TopCat.singularCohomologyAddCircleProdSlantEquiv_apply] at h
    exact h
  have h := TopCat.singularKronecker_singularSlant (𝟙_ (ModuleCat.{0} ℤ))
    (TopCat.of UnitAddCircle) (TopCat.of (SmoothMappingTorus φ)) (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
    1 1 2 rfl (AddCircle.fundamentalClass 1) (wedgeTimeClass φ) c
  rw [h2] at h
  rw [TopCat.singularHomologyCrossBilinear_apply]
  exact h.symm.trans (singularKronecker_timeClass φ c)

variable [SigmaCompactSpace M]

/-- *$`ds \land dt` has zero period on the slices over points*: for every
$`a \in H_2(Y_{\varphi}; \mathbb{Z})` and $`s_0 \in \mathbb{R} / \mathbb{Z}`, the period of
$`ds \land dt` on $`(s_0, \cdot)_* a` vanishes, since $`ds \land dt` is pulled back from the torus
along $`id \times p`, which sends the slice into a circle, and
$`H_2(\mathbb{R} / \mathbb{Z}; \mathbb{Z}) = 0`. -/
@[simp]
theorem closedFormHomologyPeriod_wedgeTimeForm_singularHomologyMap_prodMk
    (a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2)
    (s₀ : UnitAddCircle) :
    closedFormHomologyPeriod (wedgeTimeForm φ) (ContinuousMap.singularHomologyMap ℤ 2
      ((ContinuousMap.const _ s₀).prodMk (ContinuousMap.id _)) a) = 0 := by
  rw [wedgeTimeForm_eq_mpullback_prodMap, closedFormHomologyPeriod_mpullback,
    ← ContinuousMap.singularHomologyMap_comp]
  have hcomp : (⟨Prod.map id (proj φ), (contMDiff_id (I := 𝓘(ℝ)) (M := UnitAddCircle)
      |>.prodMap (contMDiff_proj φ)).continuous⟩ :
      C(UnitAddCircle × SmoothMappingTorus φ, UnitAddCircle × UnitAddCircle)).comp
        ((ContinuousMap.const _ s₀).prodMk (ContinuousMap.id _)) =
      ((ContinuousMap.const _ s₀).prodMk (ContinuousMap.id _)).comp
        ⟨proj φ, (contMDiff_proj φ).continuous⟩ :=
    rfl
  have hzero : ContinuousMap.singularHomologyMap ℤ 2 ⟨proj φ, (contMDiff_proj φ).continuous⟩ a =
      0 :=
    (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_of_compactSpace
      (M := UnitAddCircle) (E := ℝ) (Λ := ℤ) (ModuleCat.of ℤ ℤ) (Module.finrank_self ℝ)
      one_lt_two)).elim _ _
  rw [hcomp, ContinuousMap.singularHomologyMap_comp, hzero, map_zero, map_zero]

/-- *$`t` is the integral class of $`ds \land dt`*: the period of the closed form $`ds \land dt` on
every class $`y \in H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` is the value
$`\langle t, y\rangle` of $`t = [ds] \smile [dt]`. -/
theorem closedFormHomologyPeriod_wedgeTimeForm
    (y : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2) :
    closedFormHomologyPeriod (wedgeTimeForm φ) y =
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
        (wedgeTimeClass φ) y := by
  -- Split `y` as `(0, ·)_* a + [ℝ / ℤ] × c` and compare both sides on each summand.
  obtain ⟨⟨a, c⟩, rfl⟩ := (TopCat.singularHomologyAddCircleProdEquiv (SmoothMappingTorus φ)
    (0 : UnitAddCircle) 1).surjective y
  set x₁ : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2 :=
    ContinuousMap.singularHomologyMap ℤ 2
      ((ContinuousMap.const _ (0 : UnitAddCircle)).prodMk (ContinuousMap.id _)) a with hx₁
  set x₂ : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2 :=
    TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
      (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c with hx₂
  have e : TopCat.singularHomologyAddCircleProdEquiv (SmoothMappingTorus φ) (0 : UnitAddCircle) 1
      (a, c) = x₁ + x₂ := by
    rw [TopCat.singularHomologyAddCircleProdEquiv_apply,
      TopCat.singularHomologyAddCircleProdMap_apply]
  have hadd : (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
      (wedgeTimeClass φ) (x₁ + x₂) =
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
        (wedgeTimeClass φ) x₁ +
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
        (wedgeTimeClass φ) x₂ :=
    map_add _ x₁ x₂
  rw [e, map_add, hadd, Int.cast_add, hx₁, hx₂,
    closedFormHomologyPeriod_wedgeTimeForm_singularHomologyMap_prodMk,
    singularKronecker_wedgeTimeClass_singularHomologyMap_prodMk,
    closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass,
    singularKronecker_wedgeTimeClass_singularHomologyCrossBilinear_fundamentalClass,
    intCast_intTimePeriodHom, Int.cast_zero]

end WedgeTimeClass

section Surface

open Manifold.Orientation

variable {X M : Type} [NormedAddCommGroup X] [TopologicalSpace M] [ChartedSpace X M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [IsManifold 𝓘(ℝ, X) ∞ M]
  [Module.Free ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  [Module.Finite ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  {φ : M ≃ₘ⟮𝓘(ℝ, X), 𝓘(ℝ, X)⟯ M} {o : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2)}
  (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hX : finrank ℝ X = 2)
  (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
    (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
  {σ : SmoothTwoForm 𝓘(ℝ, X) M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed)
  {v : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

include hφ hdet in
/-- *The vertical form represents $`L \operatorname{pr}_2^* v`.* Let {lean}`φ` be an
orientation-preserving diffeomorphism of a closed connected oriented surface {lean}`M` with
$`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})` and let {lean}`σ` be a closed
{lean}`φ`-invariant two-form on {lean}`M`. For every class $`v \in H^2(Y_{\varphi}; \mathbb{Z})` and
every class $`y \in H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`, the periods of
the vertical form $`\omega_v` satisfy
$`\int_y \omega_v \langle v, \iota_*[M]_{\mathbb{Z}}\rangle = L \langle \operatorname{pr}_2^* v, y\rangle`,
where $`L` is the period of the fiber form on the fibre class $`\iota_*[M]_{\mathbb{Z}}`. -/
theorem closedFormHomologyPeriod_verticalForm_mul_singularKronecker
    (v : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (y : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2) :
    closedFormHomologyPeriod (verticalForm hσ hσc) y *
        (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2 v
          (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
            ((o.toHomologicalOrientation hX).intFundamentalClass hX)) =
      fiberPeriodHom hσ hσc (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
        ((o.toHomologicalOrientation hX).intFundamentalClass hX)) *
        (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 2 v) y := by
  -- `ω_v` is the fiber form pulled back along `pr₂`, and `pr₂^* v` takes the values of `v` on the
  -- images under `pr₂`.
  have hω : verticalForm hσ hσc = closedForms.mpullback Prod.snd contMDiff_snd 2
      ⟨fiberForm φ σ hσ, (isClosed_fiberForm_iff.2 hσc).mem_closedForms⟩ :=
    Subtype.ext (by rw [coe_verticalForm, closedForms.coe_mpullback])
  have hk := congrArg (fun g ↦ g.hom y) (TopCat.singularKronecker_naturality
    (CartesianMonoidalCategory.snd (TopCat.of UnitAddCircle) (TopCat.of (SmoothMappingTorus φ)))
    ℤ 2 v)
  simp only [ModuleCat.hom_comp] at hk
  rw [hω, closedFormHomologyPeriod_mpullback, ← fiberPeriodHom_apply hσ hσc,
    fiberPeriodHom_mul_singularKronecker hX hσ hσc hφ hdet, hk,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  -- The two sides differ only in how `pr₂` is written: `TopCat.ofHom ⟨Prod.snd, _⟩` on
  -- `TopCat.of (ℝ / ℤ × Y_φ)` versus `CartesianMonoidalCategory.snd` on the tensor product
  -- `TopCat.of (ℝ / ℤ) ⊗ TopCat.of Y_φ`. Mathlib's cartesian monoidal structure on `TopCat` is
  -- built from the binary product cone `TopCat.prodBinaryFan`, so the tensor product is
  -- definitionally `TopCat.of (ℝ / ℤ × Y_φ)` and its `snd` is definitionally `Prod.snd`, as in
  -- Mathlib's own `TopCat.ι₀_snd`.
  rfl

include hφ hdet in
/-- *The cohomology class of the suspension form is $`t + L v`.* Let {lean}`φ` be an
orientation-preserving diffeomorphism of a closed connected oriented surface {lean}`M` with
$`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})`, let {lean}`σ` be a closed {lean}`φ`-invariant
two-form on {lean}`M` and let $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pair to one with the fibre class
$`\iota_*[M]_{\mathbb{Z}}`. The period of the suspension form $`\Omega = ds \land dt + \omega_v` on
every class $`y \in H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` is
$`\langle t, y\rangle + L \langle \operatorname{pr}_2^* v, y\rangle`, for $`t = [ds] \smile [dt]`
and the period $`L` of the fiber form on the fibre class. -/
theorem closedFormHomologyPeriod_suspensionClosedForm
    {v : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hv : (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2 v
      (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
        ((o.toHomologicalOrientation hX).intFundamentalClass hX)) = 1)
    (y : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2) :
    closedFormHomologyPeriod (suspensionClosedForm hσ hσc) y =
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
          (wedgeTimeClass φ) y +
        fiberPeriodHom hσ hσc (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
          ((o.toHomologicalOrientation hX).intFundamentalClass hX)) *
          (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
            (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 2 v) y := by
  have h := closedFormHomologyPeriod_verticalForm_mul_singularKronecker hφ hX hdet hσ hσc v y
  rw [hv, Int.cast_one, mul_one] at h
  rw [suspensionClosedForm_eq_add, closedFormHomologyPeriod_add, AddMonoidHom.add_apply,
    closedFormHomologyPeriod_wedgeTimeForm, h]

include hφ hdet in
/-- *The cohomology class of the suspension form is $`t + (\int_M \sigma) v`.* Let {lean}`φ` be an
orientation-preserving diffeomorphism of a closed connected oriented surface {lean}`M` with
$`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})` and let {lean}`σ` be a closed
{lean}`φ`-invariant two-form on {lean}`M`. For a class $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing
to $`-1` with $`\iota_*[M]_{\mathbb{Z}}`, that is to one with the opposite fibre class
$`-\iota_*[M]_{\mathbb{Z}}`, on which the fiber form has period $`\int_M \sigma`, the period of the
suspension form $`\Omega = ds \land dt + \omega_v` on every class
$`y \in H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` is
$`\langle t, y\rangle + (\int_M \sigma) \langle \operatorname{pr}_2^* v, y\rangle`, for
$`t = [ds] \smile [dt]`. -/
theorem closedFormHomologyPeriod_suspensionClosedForm_of_singularKronecker_eq_neg_one
    {v : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hv : (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2 v
      (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
        ((o.toHomologicalOrientation hX).intFundamentalClass hX)) = -1)
    (y : ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2) :
    closedFormHomologyPeriod (suspensionClosedForm hσ hσc) y =
      (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
          (wedgeTimeClass φ) y +
        integralTopForm o σ *
          (TopCat.of UnitAddCircle ⊗ TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 2
            (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 2 v) y := by
  have h := closedFormHomologyPeriod_verticalForm_mul_singularKronecker hφ hX hdet hσ hσc v y
  rw [hv,
    fiberPeriodHom_singularHomologyMap_fiberInclusion_intFundamentalClass_eq_neg_integralTopForm,
    Int.cast_neg, Int.cast_one, mul_neg_one, neg_mul, neg_inj] at h
  rw [suspensionClosedForm_eq_add, closedFormHomologyPeriod_add, AddMonoidHom.add_apply,
    closedFormHomologyPeriod_wedgeTimeForm, h]

end Surface

end TauCeti.SmoothMappingTorus
