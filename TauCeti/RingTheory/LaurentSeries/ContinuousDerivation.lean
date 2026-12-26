/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Coordinate.Infinitesimal
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous derivations of formal Laurent series

Let $`K` be a field and $`F = K(\!(X)\!)`, with the valuation topology, and let $`D` be the formal
derivative {name}`TauCeti.laurentSeriesDerivation` of $`K`. This file shows that the continuous
$`K`-derivations $`F \to F` are exactly the multiples $`a \cdot D` with $`a : F`, and that
$`a = \delta X` is the value of such a derivation $`\delta` at the parameter
$`X = \operatorname{single}(1, 1)`.

The algebraic part holds for every derivation $`\delta : F \to M` into an $`F`-module: on the
rational functions $`K(X)`, it agrees with $`f \mapsto D f \cdot \delta X`, since both are
derivations of the fraction field of $`K[X]` with the same value at $`X`. When $`M` is Hausdorff
with continuous scalar multiplication, continuity extends this agreement to $`F`, since $`K(X)` is
dense in $`F` ({name}`LaurentSeries.coe_range_dense`) and continuous maps to a Hausdorff space that
agree on a dense subset are equal.

The continuous derivations form an $`F`-submodule
{forward}`TauCeti.continuousDerivations` of $`K`, inside {name}`Derivation`
(the $`K`-derivations $`F \to F`), which
{forward}`TauCeti.continuousDerivationsEquiv` of $`K` identifies with $`F` itself. Their commutator
makes them a Lie subalgebra of the Laurent derivations, whose Lie structure and coefficient formula
are defined in {module}`TauCeti.RingTheory.LaurentSeries.Derivative`. The subalgebras preserving the
embedded power-series ring and its maximal ideal are respectively $`K[\![X]\!] D` and
$`X K[\![X]\!] D`. These classifications hold in every characteristic.

The vector fields $`X K[\![X]\!] D` are the infinitesimal coordinate changes. The infinitesimal
substitutions $`1 + \varepsilon a D` of $`K[\varepsilon][\![X]\!]`, for $`a \in X K[\![X]\!]`
({name}`TauCeti.infinitesimalSubstitutions`), correspond to the vector fields $`a D`, and the
$`\varepsilon`-coefficient of such a substitution on a power series $`f` is the value of its vector
field at $`f`. Composition of substitutions corresponds to addition of vector fields.

## Main results

* {forward}`Polynomial.aeval_single_one_eq_algebraMap`: a polynomial evaluated at
  $`X = \operatorname{single}(1, 1)` is its image as a Laurent series.
* {forward}`Derivation.apply_coe_ratFunc`: on rational functions every module-valued $`K`-derivation
  satisfies $`\delta r = D r \cdot \delta X`.
* {forward}`Derivation.eq_smul_laurentSeriesDerivation`: a continuous derivation $`\delta` equals
  $`\delta X \cdot D`.
* {forward}`TauCeti.continuous_smul_laurentSeriesDerivation`: conversely every $`a \cdot D` is
  continuous.
* {forward}`Derivation.continuous_iff_exists_eq_smul_laurentSeriesDerivation`: a derivation is
  continuous if and only if it is a multiple of $`D`, and
  {forward}`TauCeti.smul_laurentSeriesDerivation_inj`: the multiple is unique.
* {forward}`Derivation.apply_eq_laurentSeriesDerivation_smul` and
  {forward}`Derivation.continuous_iff_exists_apply_eq_laurentSeriesDerivation_smul`: the same
  classification for derivations into any Hausdorff $`F`-module with continuous scalar
  multiplication, $`\delta f = D f \cdot \delta X`.
* {forward}`TauCeti.continuousDerivations`: the $`F`-submodule of continuous derivations, and
  {forward}`TauCeti.continuousDerivationsEquiv`: its identification with $`F` sending $`a` to
  $`a \cdot D`.
* {forward}`TauCeti.continuousDerivationsLieSubalgebra`: continuous derivations as a Lie subalgebra.
* {forward}`TauCeti.mem_powerSeriesPreservingDerivations_iff` and
  {forward}`TauCeti.mem_maximalIdealPreservingDerivations_iff`: the two coefficient classifications,
  and {forward}`TauCeti.powerSeriesPreservingDerivationsEquiv` and
  {forward}`TauCeti.maximalIdealPreservingDerivationsEquiv`: the $`K`-linear parametrizations
  $`a \mapsto a D` by $`K[\![X]\!]` and by its ideal $`(X)`.
* {forward}`TauCeti.infinitesimalSubstitutionsEquivDerivations`: the isomorphism from the group of
  infinitesimal substitutions of $`K[\varepsilon][\![X]\!]` to the additive group $`X K[\![X]\!] D`,
  sending $`1 + \varepsilon a D` to $`a D`.
* {forward}`TauCeti.infinitesimalSubstitutions_apply_map_eq_iff`: $`\sigma f = f + \varepsilon g`
  exactly when $`g` is the value at $`f` of the vector field of $`\sigma`.
-/

public section

open HahnSeries Polynomial RatFunc
open scoped LaurentSeries PowerSeries

/-- A polynomial evaluated at the parameter $`X = \operatorname{single}(1, 1)` of {lean}`R⸨X⸩` is
its image as a Laurent series. -/
theorem Polynomial.aeval_single_one_eq_algebraMap {R : Type*} [CommSemiring R] (p : R[X]) :
    aeval (single 1 1 : R⸨X⸩) p = algebraMap R[X] R⸨X⸩ p := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | monomial n a h => simp_all [pow_succ, ← mul_assoc]

namespace TauCeti

/-- A multiple of the formal derivative determines the multiplier. -/
@[simp]
theorem smul_laurentSeriesDerivation_inj {R : Type*} [CommRing R] {a b : R⸨X⸩} :
    a • laurentSeriesDerivation R = b • laurentSeriesDerivation R ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa using congr($h (single 1 1))

variable {K : Type*} [Field K]

/-- Every multiple of the formal derivative is continuous for the valuation topology. -/
theorem continuous_smul_laurentSeriesDerivation (a : K⸨X⸩) :
    Continuous (a • laurentSeriesDerivation K) := by
  refine continuous_const.mul ?_
  -- The body of `laurentSeriesDerivation` is not exposed, so match its coercion explicitly.
  convert LaurentSeries.continuous_derivative (K := K) using 1
  exact funext (laurentSeriesDerivation_apply K)

end TauCeti

variable {K : Type*} [Field K]

namespace Derivation

/-- On rational functions, every {lean}`K`-derivation {lean}`δ : K⸨X⸩ → M` into a
{lean}`K⸨X⸩`-module agrees with $`f \mapsto D f \cdot \delta X`, where $`D` is the formal
derivative. -/
theorem apply_coe_ratFunc {M : Type*} [AddCommGroup M] [Module K⸨X⸩ M] [Module K M]
    [IsScalarTower K K⸨X⸩ M] (δ : Derivation K K⸨X⸩ M) (r : RatFunc K) :
    δ r = TauCeti.laurentSeriesDerivation K r • δ (single 1 1) := by
  -- Restrict scalars along the rational-function embedding for localization uniqueness.
  let : Module (RatFunc K) M := Module.compHom M (algebraMap (RatFunc K) K⸨X⸩)
  set δ' := (LinearMap.toSpanSingleton K⸨X⸩ M (δ (single 1 1))).compDer
    (TauCeti.laurentSeriesDerivation K)
  have hX : δ (single 1 1) = δ' (single 1 1) := by simp [δ']
  have h := IsLocalization.eq_of_leibniz (nonZeroDivisors K[X])
    (δ₁ := fun r : RatFunc K ↦ δ r) (δ₂ := fun r : RatFunc K ↦ δ' r)
    (fun x y ↦ by simp [leibniz, MulAction.compHom_smul_def])
    (fun x y ↦ by simp [leibniz, MulAction.compHom_smul_def])
    fun p ↦ by
      simp only [← IsScalarTower.algebraMap_apply, ← aeval_single_one_eq_algebraMap, map_aeval,
        hX]
  simpa [δ'] using congrFun h r

section Module

variable {M : Type*} [AddCommGroup M] [Module K⸨X⸩ M] [Module K M]
  [IsScalarTower K K⸨X⸩ M] [TopologicalSpace M] [T2Space M] [ContinuousSMul K⸨X⸩ M]

/-- *Continuous derivations of Laurent series into a topological module.* A {lean}`K`-derivation
{lean}`δ : K⸨X⸩ → M` into a Hausdorff {lean}`K⸨X⸩`-module with continuous scalar multiplication that
is continuous for the valuation topology satisfies $`\delta f = D f \cdot \delta X`, where $`D` is
the formal derivative. -/
theorem apply_eq_laurentSeriesDerivation_smul (δ : Derivation K K⸨X⸩ M) (hδ : Continuous δ)
    (f : K⸨X⸩) : δ f = TauCeti.laurentSeriesDerivation K f • δ (single 1 1) := by
  have h : (δ : K⸨X⸩ → M) = fun g ↦ LaurentSeries.derivative K g • δ (single 1 1) :=
    LaurentSeries.coe_range_dense.equalizer hδ
      (LaurentSeries.continuous_derivative.smul continuous_const) <| by
      funext r
      simpa only [Function.comp_apply, TauCeti.laurentSeriesDerivation_apply]
        using δ.apply_coe_ratFunc r
  simpa only [TauCeti.laurentSeriesDerivation_apply] using congrFun h f

/-- A {lean}`K`-derivation of {lean}`K⸨X⸩` into a Hausdorff {lean}`K⸨X⸩`-module with continuous
scalar multiplication is continuous if and only if it is $`f \mapsto D f \cdot m` for some $`m`,
where $`D` is the formal derivative. -/
theorem continuous_iff_exists_apply_eq_laurentSeriesDerivation_smul {δ : Derivation K K⸨X⸩ M} :
    Continuous δ ↔ ∃ m : M, ∀ f, δ f = TauCeti.laurentSeriesDerivation K f • m := by
  refine ⟨fun hδ ↦ ⟨_, δ.apply_eq_laurentSeriesDerivation_smul hδ⟩, ?_⟩
  rintro ⟨m, hm⟩
  have h : (δ : K⸨X⸩ → M) = fun f ↦ LaurentSeries.derivative K f • m :=
    funext fun f ↦ by simp [hm]
  rw [h]
  exact LaurentSeries.continuous_derivative.smul continuous_const

end Module

/-- *Continuous derivations of Laurent series.* A {lean}`K`-derivation {lean}`δ` of {lean}`K⸨X⸩`
that is continuous for the valuation topology is the multiple $`\delta X \cdot D` of the formal
derivative $`D`. -/
theorem eq_smul_laurentSeriesDerivation (δ : Derivation K K⸨X⸩ K⸨X⸩) (hδ : Continuous δ) :
    δ = δ (single 1 1) • TauCeti.laurentSeriesDerivation K := by
  refine Derivation.ext fun f ↦ ?_
  simpa only [smul_apply, smul_eq_mul, mul_comm] using
    δ.apply_eq_laurentSeriesDerivation_smul hδ f

/-- A {lean}`K`-derivation of {lean}`K⸨X⸩` is continuous for the valuation topology if and only if
it is a multiple of the formal derivative. -/
theorem continuous_iff_exists_eq_smul_laurentSeriesDerivation {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    Continuous δ ↔ ∃ a : K⸨X⸩, δ = a • TauCeti.laurentSeriesDerivation K := by
  refine ⟨fun hδ ↦ ⟨_, δ.eq_smul_laurentSeriesDerivation hδ⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact TauCeti.continuous_smul_laurentSeriesDerivation a

end Derivation

namespace TauCeti

variable (K) in
/-- The {lean}`K⸨X⸩`-submodule of {lean}`K`-derivations of {lean}`K⸨X⸩` that are continuous for the
valuation topology. -/
def continuousDerivations : Submodule K⸨X⸩ (Derivation K K⸨X⸩ K⸨X⸩) where
  carrier := {δ | Continuous δ}
  add_mem' hδ hδ' := hδ.add hδ'
  zero_mem' := continuous_zero
  smul_mem' _ _ hδ := continuous_const.mul hδ

@[simp]
theorem mem_continuousDerivations {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ continuousDerivations K ↔ Continuous δ :=
  Iff.rfl

variable (K) in
/-- *The continuous derivations of {lean}`K⸨X⸩` form a free module of rank one* with basis the
formal derivative $`D`: the equivalence sends $`a` to $`a \cdot D`, and its inverse evaluates a
derivation at the parameter $`X`. -/
noncomputable def continuousDerivationsEquiv : K⸨X⸩ ≃ₗ[K⸨X⸩] continuousDerivations K where
  toFun a := ⟨a • laurentSeriesDerivation K, continuous_smul_laurentSeriesDerivation a⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' a b := Subtype.ext (smul_assoc a b _)
  invFun δ := (δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1)
  left_inv a := by simp
  right_inv δ := Subtype.ext (δ.val.eq_smul_laurentSeriesDerivation δ.property).symm

@[simp]
theorem coe_continuousDerivationsEquiv_apply (a : K⸨X⸩) :
    (continuousDerivationsEquiv K a : Derivation K K⸨X⸩ K⸨X⸩) = a • laurentSeriesDerivation K :=
  (rfl)

@[simp]
theorem continuousDerivationsEquiv_symm_apply (δ : continuousDerivations K) :
    (continuousDerivationsEquiv K).symm δ = (δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1) :=
  (rfl)

variable (K) in
/-- Continuous Laurent derivations, with their commutator Lie algebra structure over {lean}`K`. -/
noncomputable def continuousDerivationsLieSubalgebra :
    LieSubalgebra K (Derivation K K⸨X⸩ K⸨X⸩) where
  toSubmodule := (continuousDerivations K).restrictScalars K
  lie_mem' {δ ε} hδ hε :=
    ((hδ.comp hε).sub (hε.comp hδ)).congr
      (fun f ↦ (Derivation.laurentSeries_commutator_apply δ ε f).symm)

@[simp]
theorem mem_continuousDerivationsLieSubalgebra {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ continuousDerivationsLieSubalgebra K ↔ Continuous δ :=
  Iff.rfl

variable (K) in
/-- Continuous Laurent vector fields preserving the power-series ring {lean}`K⟦X⟧`. -/
noncomputable def powerSeriesPreservingDerivations :
    LieSubalgebra K (Derivation K K⸨X⸩ K⸨X⸩) where
  carrier := {δ | Continuous δ ∧ ∀ f : K⟦X⟧, ∃ g : K⟦X⟧, δ (f : K⸨X⸩) = g}
  zero_mem' := ⟨continuous_zero, fun _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro δ ε ⟨hδ, hδp⟩ ⟨hε, hεp⟩
    refine ⟨hδ.add hε, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := hδp f
    obtain ⟨h, hh⟩ := hεp f
    exact ⟨g + h, by simp [hg, hh]⟩
  smul_mem' := by
    rintro c δ ⟨hδ, hδp⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · exact (continuousDerivationsLieSubalgebra K).smul_mem c hδ
    · obtain ⟨g, hg⟩ := hδp f
      exact ⟨c • g, by simp only [_root_.smul_apply, hg, PowerSeries.coe_smul]⟩
  lie_mem' := by
    rintro δ ε ⟨hδ, hδp⟩ ⟨hε, hεp⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · exact (continuousDerivationsLieSubalgebra K).lie_mem hδ hε
    · obtain ⟨g, hg⟩ := hδp f
      obtain ⟨h, hh⟩ := hεp f
      obtain ⟨i, hi⟩ := hδp h
      obtain ⟨j, hj⟩ := hεp g
      exact ⟨i - j, by simp [Derivation.laurentSeries_commutator_apply, hg, hh, hi, hj]⟩

/-- Membership in the power-series-preserving Lie subalgebra means continuity and preservation
of the embedded power-series ring. -/
@[simp]
theorem mem_powerSeriesPreservingDerivations {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ powerSeriesPreservingDerivations K ↔
      Continuous δ ∧ ∀ f : K⟦X⟧, ∃ g : K⟦X⟧, δ (f : K⸨X⸩) = g :=
  Iff.rfl

/-- A continuous Laurent vector field preserves power series exactly when its coefficient
is a power series: the subalgebra is $`K[\![X]\!] D`. -/
theorem mem_powerSeriesPreservingDerivations_iff {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ powerSeriesPreservingDerivations K ↔
      ∃ a : K⟦X⟧, δ = (a : K⸨X⸩) • laurentSeriesDerivation K := by
  rw [mem_powerSeriesPreservingDerivations]
  constructor
  · rintro ⟨hδ, hp⟩
    obtain ⟨a, ha⟩ := hp PowerSeries.X
    refine ⟨a, ?_⟩
    rw [δ.eq_smul_laurentSeriesDerivation hδ, ← ha, PowerSeries.coe_X]
  · rintro ⟨a, rfl⟩
    refine ⟨continuous_smul_laurentSeriesDerivation _, fun f ↦ ?_⟩
    exact ⟨a * PowerSeries.derivative f, by
      simp only [_root_.smul_apply, smul_eq_mul, laurentSeriesDerivation_apply,
        PowerSeries.coe_mul, PowerSeries.coe_derivative]⟩

variable (K) in
/-- Continuous Laurent vector fields preserving the maximal ideal $`X K[\![X]\!]` of {lean}`K⟦X⟧`.
The ideal is presented by its multiples of $`X`, avoiding a new carrier for the embedded ideal. -/
noncomputable def maximalIdealPreservingDerivations :
    LieSubalgebra K (Derivation K K⸨X⸩ K⸨X⸩) where
  carrier := {δ | Continuous δ ∧ ∀ f : K⟦X⟧, ∃ g : K⟦X⟧,
    δ ((PowerSeries.X * f : K⟦X⟧) : K⸨X⸩) = ((PowerSeries.X * g : K⟦X⟧) : K⸨X⸩)}
  zero_mem' := ⟨continuous_zero, fun _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro δ ε ⟨hδ, hδp⟩ ⟨hε, hεp⟩
    refine ⟨hδ.add hε, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := hδp f
    obtain ⟨h, hh⟩ := hεp f
    exact ⟨g + h, by simp only [_root_.add_apply, hg, hh, mul_add, PowerSeries.coe_add]⟩
  smul_mem' := by
    rintro c δ ⟨hδ, hδp⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · exact (continuousDerivationsLieSubalgebra K).smul_mem c hδ
    · obtain ⟨g, hg⟩ := hδp f
      exact ⟨c • g, by
        simp only [_root_.smul_apply, hg, mul_smul_comm, PowerSeries.coe_smul]⟩
  lie_mem' := by
    rintro δ ε ⟨hδ, hδp⟩ ⟨hε, hεp⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · exact (continuousDerivationsLieSubalgebra K).lie_mem hδ hε
    · obtain ⟨g, hg⟩ := hδp f
      obtain ⟨h, hh⟩ := hεp f
      obtain ⟨i, hi⟩ := hδp h
      obtain ⟨j, hj⟩ := hεp g
      exact ⟨i - j, by
        simp only [Derivation.laurentSeries_commutator_apply, hg, hh, hi, hj, mul_sub,
          PowerSeries.coe_sub]⟩

/-- Membership in the maximal-ideal-preserving Lie subalgebra means continuity and
preservation of all power-series multiples of $`X`. -/
@[simp]
theorem mem_maximalIdealPreservingDerivations {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ maximalIdealPreservingDerivations K ↔
      Continuous δ ∧ ∀ f : K⟦X⟧, ∃ g : K⟦X⟧,
        δ ((PowerSeries.X * f : K⟦X⟧) : K⸨X⸩) =
          ((PowerSeries.X * g : K⟦X⟧) : K⸨X⸩) :=
  Iff.rfl

/-- A continuous Laurent vector field preserves the maximal ideal exactly when its coefficient
is a multiple of $`X` in the power-series ring: the subalgebra is $`X K[\![X]\!] D`. -/
theorem mem_maximalIdealPreservingDerivations_iff {δ : Derivation K K⸨X⸩ K⸨X⸩} :
    δ ∈ maximalIdealPreservingDerivations K ↔
      ∃ a : K⟦X⟧, δ =
        ((PowerSeries.X * a : K⟦X⟧) : K⸨X⸩) • laurentSeriesDerivation K := by
  rw [mem_maximalIdealPreservingDerivations]
  constructor
  · rintro ⟨hδ, hp⟩
    obtain ⟨a, ha⟩ := hp 1
    refine ⟨a, ?_⟩
    rw [δ.eq_smul_laurentSeriesDerivation hδ]
    simpa using congrArg (· • laurentSeriesDerivation K) ha
  · rintro ⟨a, rfl⟩
    refine ⟨continuous_smul_laurentSeriesDerivation _, fun f ↦ ?_⟩
    refine ⟨a * PowerSeries.derivative (PowerSeries.X * f), ?_⟩
    simp only [_root_.smul_apply, smul_eq_mul, laurentSeriesDerivation_apply,
      PowerSeries.coe_mul, PowerSeries.coe_derivative, mul_assoc]

/-- Maximal-ideal-preserving continuous Laurent vector fields preserve power series. -/
theorem maximalIdealPreservingDerivations_le_powerSeriesPreservingDerivations :
    maximalIdealPreservingDerivations K ≤ powerSeriesPreservingDerivations K := by
  intro δ hδ
  obtain ⟨a, rfl⟩ := mem_maximalIdealPreservingDerivations_iff.mp hδ
  exact mem_powerSeriesPreservingDerivations_iff.mpr ⟨PowerSeries.X * a, rfl⟩

section Infinitesimal

open DualNumber PowerSeries

variable (K) in
/-- The power-series-preserving continuous Laurent vector fields are parametrized by {lean}`K⟦X⟧`,
through the {lean}`K`-linear isomorphism $`a \mapsto a D`. -/
noncomputable def powerSeriesPreservingDerivationsEquiv :
    K⟦X⟧ ≃ₗ[K] powerSeriesPreservingDerivations K :=
  LinearEquiv.ofBijective
    { toFun a := ⟨(a : K⸨X⸩) • laurentSeriesDerivation K,
        mem_powerSeriesPreservingDerivations_iff.2 ⟨a, rfl⟩⟩
      map_add' a b := by
        ext1
        simp [add_smul]
      map_smul' c a := by
        ext1
        simp [smul_assoc] }
    ⟨fun a b h ↦ ofPowerSeries_injective <|
        smul_laurentSeriesDerivation_inj.1 (Subtype.ext_iff.1 h),
      fun δ ↦ by
        obtain ⟨a, ha⟩ := mem_powerSeriesPreservingDerivations_iff.1 δ.property
        exact ⟨a, Subtype.ext ha.symm⟩⟩

/-- {name}`TauCeti.powerSeriesPreservingDerivationsEquiv` sends {lean}`a` to the vector field
$`a D`.
-/
@[simp]
theorem coe_powerSeriesPreservingDerivationsEquiv_apply (a : K⟦X⟧) :
    (powerSeriesPreservingDerivationsEquiv K a : Derivation K K⸨X⸩ K⸨X⸩) =
      (a : K⸨X⸩) • laurentSeriesDerivation K :=
  (rfl)

/-- The inverse of {name}`TauCeti.powerSeriesPreservingDerivationsEquiv` evaluates a vector field at
the parameter $`X = \operatorname{single}(1, 1)`. -/
@[simp]
theorem coe_powerSeriesPreservingDerivationsEquiv_symm_apply
    (δ : powerSeriesPreservingDerivations K) :
    (((powerSeriesPreservingDerivationsEquiv K).symm δ : K⟦X⟧) : K⸨X⸩) =
      (δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1) := by
  obtain ⟨a, rfl⟩ := (powerSeriesPreservingDerivationsEquiv K).surjective δ
  simp

/-- The vector field $`a D` preserves the maximal ideal of {lean}`K⟦X⟧` for every
$`a \in X K[\![X]\!]`. -/
theorem smul_laurentSeriesDerivation_mem_maximalIdealPreservingDerivations {a : K⟦X⟧}
    (ha : a ∈ Ideal.span {(PowerSeries.X : K⟦X⟧)}) :
    (a : K⸨X⸩) • laurentSeriesDerivation K ∈ maximalIdealPreservingDerivations K := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  exact mem_maximalIdealPreservingDerivations_iff.2 ⟨b, by rw [mul_comm]⟩

variable (K) in
/-- The maximal-ideal-preserving continuous Laurent vector fields are parametrized by the ideal
$`(X)` of {lean}`K⟦X⟧`, through the {lean}`K`-linear isomorphism $`a \mapsto a D`. -/
noncomputable def maximalIdealPreservingDerivationsEquiv :
    Ideal.span {(PowerSeries.X : K⟦X⟧)} ≃ₗ[K] maximalIdealPreservingDerivations K :=
  LinearEquiv.ofBijective
    { toFun a := ⟨((a : K⟦X⟧) : K⸨X⸩) • laurentSeriesDerivation K,
        smul_laurentSeriesDerivation_mem_maximalIdealPreservingDerivations a.property⟩
      map_add' a b := by
        ext1
        simp [add_smul]
      map_smul' c a := by
        ext1
        simp [smul_assoc] }
    ⟨fun a b h ↦ Subtype.ext <| ofPowerSeries_injective <|
        smul_laurentSeriesDerivation_inj.1 (Subtype.ext_iff.1 h),
      fun δ ↦ by
        obtain ⟨a, ha⟩ := mem_maximalIdealPreservingDerivations_iff.1 δ.property
        exact ⟨⟨PowerSeries.X * a, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩,
          Subtype.ext ha.symm⟩⟩

/-- {name}`TauCeti.maximalIdealPreservingDerivationsEquiv` sends {lean}`a` to the vector field
$`a D`. -/
@[simp]
theorem coe_maximalIdealPreservingDerivationsEquiv_apply
    (a : Ideal.span {(PowerSeries.X : K⟦X⟧)}) :
    (maximalIdealPreservingDerivationsEquiv K a : Derivation K K⸨X⸩ K⸨X⸩) =
      ((a : K⟦X⟧) : K⸨X⸩) • laurentSeriesDerivation K :=
  (rfl)

/-- The inverse of {name}`TauCeti.maximalIdealPreservingDerivationsEquiv` evaluates a vector field
at the parameter $`X = \operatorname{single}(1, 1)`. -/
@[simp]
theorem coe_maximalIdealPreservingDerivationsEquiv_symm_apply
    (δ : maximalIdealPreservingDerivations K) :
    (((maximalIdealPreservingDerivationsEquiv K).symm δ : K⟦X⟧) : K⸨X⸩) =
      (δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1) := by
  obtain ⟨a, rfl⟩ := (maximalIdealPreservingDerivationsEquiv K).surjective δ
  simp

variable (K) in
/-- The infinitesimal substitutions of {lean}`K[ε]⟦X⟧` are identified with the
maximal-ideal-preserving continuous vector fields of {lean}`K⸨X⸩`: the substitution
$`1 + \varepsilon a D` corresponds to the vector field $`a D`, for $`a \in X K[\![X]\!]`.
Composition of substitutions corresponds to addition of vector fields. -/
noncomputable def infinitesimalSubstitutionsEquivDerivations :
    infinitesimalSubstitutions K ≃* Multiplicative (maximalIdealPreservingDerivations K) :=
  (infinitesimalSubstitutionsEquiv K).symm.trans
    (AddEquiv.toMultiplicative (maximalIdealPreservingDerivationsEquiv K).toAddEquiv)

/-- The vector field of an infinitesimal substitution {lean}`σ` is $`a D`, where $`a` is the
$`\varepsilon`-coefficient of $`\sigma X`. -/
@[simp]
theorem coe_toAdd_infinitesimalSubstitutionsEquivDerivations_apply
    (σ : infinitesimalSubstitutions K) :
    ((infinitesimalSubstitutionsEquivDerivations K σ).toAdd : Derivation K K⸨X⸩ K⸨X⸩) =
      ((mk fun n ↦ (coeff n ((σ : (DualNumber K)⟦X⟧ ≃ₐ[DualNumber K] (DualNumber K)⟦X⟧)
        PowerSeries.X)).snd : K⟦X⟧) : K⸨X⸩) • laurentSeriesDerivation K := by
  simp [infinitesimalSubstitutionsEquivDerivations]

/-- The infinitesimal substitution of a vector field $`a D` is $`1 + \varepsilon a D`. -/
@[simp]
theorem coe_infinitesimalSubstitutionsEquivDerivations_symm_apply
    (δ : Multiplicative (maximalIdealPreservingDerivations K)) :
    ((infinitesimalSubstitutionsEquivDerivations K).symm δ :
        (DualNumber K)⟦X⟧ ≃ₐ[DualNumber K] (DualNumber K)⟦X⟧) =
      infinitesimalSubstAlgEquiv ε eps_pow_two
        (map (algebraMap K (DualNumber K))
          ((maximalIdealPreservingDerivationsEquiv K).symm δ.toAdd)) := by
  simp [infinitesimalSubstitutionsEquivDerivations]

/-- The $`\varepsilon`-coefficient of an infinitesimal substitution {lean}`σ` on a power series
{lean}`f` is the image of {lean}`f` under the vector field $`\delta` of {lean}`σ`:
$`\sigma f = f + \varepsilon g` exactly when $`g = \delta f`. -/
theorem infinitesimalSubstitutions_apply_map_eq_iff (σ : infinitesimalSubstitutions K)
    (f g : K⟦X⟧) :
    (σ : (DualNumber K)⟦X⟧ ≃ₐ[DualNumber K] (DualNumber K)⟦X⟧)
        (map (algebraMap K (DualNumber K)) f) =
      map (algebraMap K (DualNumber K)) f +
        (ε : DualNumber K) • map (algebraMap K (DualNumber K)) g ↔
    (g : K⸨X⸩) =
      ((infinitesimalSubstitutionsEquivDerivations K σ).toAdd : Derivation K K⸨X⸩ K⸨X⸩) f := by
  -- `g ↦ ε g` is injective on power series: compare `ε`-coefficients.
  have hε : Function.Injective fun g : K⟦X⟧ ↦
      (ε : DualNumber K) • map (algebraMap K (DualNumber K)) g := fun g h hgh ↦ by
    ext n
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using congr((coeff n $hgh).snd)
  obtain ⟨a, rfl⟩ := (infinitesimalSubstitutionsEquiv K).surjective σ
  rw [infinitesimalSubstitutionsEquiv_apply_map, add_right_inj, hε.eq_iff, eq_comm,
    ← (ofPowerSeries_injective (Γ := ℤ) (R := K)).eq_iff]
  simp [infinitesimalSubstitutionsEquivDerivations, mul_comm]

end Infinitesimal

end TauCeti
