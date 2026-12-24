/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.FieldTheory.FunctionField.Belyi.Model.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
public import TauCeti.FieldTheory.RatFunc.Transcendental
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.FunctionField.Belyi.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil descent of algebraic Belyi pairs

Let $`L / K` be a Galois extension of fields of characteristic zero, finite or infinite, and let
$`X = (F, t)` be an algebraic Belyi pair over $`L`. A *descent datum* for $`X` relative to $`K` is a
family of isomorphisms of pairs $`f_{\sigma} : X^{\sigma} \simeq X`, one for each
$`\sigma \in \operatorname{Gal}(L/K)`, from the conjugate of $`X` along $`\sigma` to $`X`,
satisfying the cocycle condition $`f_{\sigma\tau} = f_{\sigma} \circ \sigma(f_{\tau})`. The datum is
*continuous* (or *discrete*, {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.IsContinuous`) when
every element of $`F` has an open stabilizer in $`\operatorname{Gal}(L/K)` for the Krull topology,
equivalently when each orbit map $`\sigma \mapsto f_{\sigma}(x)` is locally constant on
$`\operatorname{Gal}(L/K)`. Over a finite extension $`L / K` the Krull topology is discrete, so
every descent datum is continuous automatically. Over an infinite Galois extension such as
{forward_lean}`L = AlgebraicClosure ℚ` over $`\mathbb{Q}`, continuity cannot be omitted: any
discontinuous quadratic character $`\chi : \operatorname{Gal}(L/\mathbb{Q}) \to \{\pm 1\}` defines a
cocycle $`z \mapsto \chi(\sigma) z` on $`(L(z), z^2)` whose fixed field is $`\mathbb{Q}(z^2)` rather
than a degree-two extension of $`\mathbb{Q}(z^2)`.

All conjugates of $`X` have the same underlying field $`F`, so each $`f_{\sigma}` is a ring
automorphism of $`F`. It acts on the constants $`L` by $`\sigma` and fixes $`t`, and the cocycle
condition says that $`\sigma \mapsto f_{\sigma}` is a group homomorphism
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.semilinearAction`). Continuous Galois descent
along this semilinear action (the TauCeti.GaloisDescent namespace) shows that its fixed field $`F_0`
has exact constant field $`K`, that $`L \otimes_{K} F_0 \simeq F`, and that $`F` is the compositum
$`F_0 \cdot L`. Since $`t` is fixed, it lies in $`F_0`, and the base-change comparison of Belyi
pairs ({name}`TauCeti.isAlgebraicBelyiPair_iff_of_constantCompositum_eq_top`) shows that $`F_0` over
$`K(t)` is an algebraic Belyi pair of the same degree
({forward}`TauCeti.GaloisDescent.isAlgebraicBelyiPair_fixedField_iff`). Embedded in $`F` as the
fixed field, the descended pair is a model of $`X` over $`K` in the sense of
{name}`TauCeti.AlgebraicBelyiPair.Model` ({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.model`).
Conversely, every model $`M` of $`X` over $`K` induces a continuous descent datum
({forward}`TauCeti.AlgebraicBelyiPair.Model.descentDatum`), yielding *Weil's criterion*: $`X` has a
model over $`K` if and only if it admits a continuous descent datum relative to $`K`
({forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_iff_exists_isContinuous`).

When $`X` already has a model $`M_0` over a finite intermediate extension $`E_0 / K` inside $`L`,
continuity of a descent datum is equivalent to the existence of an open subgroup of
$`\operatorname{Gal}(L/E_0)` — or, when $`L / K` is normal, the fixing subgroup of a finite normal
intermediate extension $`E / K` containing $`E_0` — that fixes the embedded model $`M_0` pointwise
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_exists_openSubgroup_fixes_embedding`,
{forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_exists_normal_fixes_embedding`).

## Main definitions

* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum`: a descent datum for an algebraic Belyi pair
  over $`L` relative to $`K`.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.IsContinuous`: continuity (openness of point
  stabilizers in the Krull topology) of a descent datum, automatic when $`L / K` is finite.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.semilinearAction`: the semilinear action of
  $`\operatorname{Gal}(L/K)` on the function field given by a descent datum.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.descend`: the descended algebraic Belyi pair
  over $`K` of a continuous descent datum.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.baseChangeEquiv`: the base-change isomorphism
  $`L \otimes_{K} F_0 \simeq F`.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.model`: the descended pair as a model of $`X`
  over $`K`.
* {forward}`TauCeti.AlgebraicBelyiPair.Model.descentDatum`: the canonical descent datum induced by a
  model of $`X` over $`K` (continuous when $`L / K` is algebraic).

## Main results

* {forward}`TauCeti.GaloisDescent.isAlgebraicBelyiPair_fixedField_iff`: the fixed field of a
  continuous semilinear action fixing $`t` is an algebraic Belyi pair over $`K` if and only if $`F`
  is one over $`L`.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_isLocallyConstant`: continuity
  is equivalent to local constancy of each orbit map $`\sigma \mapsto f_{\sigma}(x)` on
  $`\operatorname{Gal}(L/K)`.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_exists_openSubgroup_fixes_embedding`
  and
  {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_exists_normal_fixes_embedding`:
  finite-level criteria for continuity relative to a model over a finite extension of $`K`.
* {forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isDefinedOver_mk`: *effectiveness*, a pair with
  a continuous descent datum relative to $`K` is defined over $`K`.
* {forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_iff_exists_isContinuous` and
  {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_mk_iff_exists_isContinuous`: *Weil's
  criterion*, a pair is defined over $`K` if and only if it admits a continuous descent datum
  relative to $`K`.

## References

* A. Weil, _The field of definition of a variety_, American Journal of Mathematics 78 (1956),
  509–524.
* J.-M. Couveignes, _Calcul et rationalité de fonctions de Belyi en genre 0_, Annales de
  l'Institut Fourier 44 (1994), Théorème 3 (critère de Weil).
* B. Köck, _Belyi's theorem revisited_, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  (1.9) Theorem and (1.10) Lemma.
* J.-P. Serre, _Local Fields_, GTM 67, Springer, 1979, Chapter X, §2, Proposition 3, for discrete
  semilinear Galois descent.
-/

public section

open IntermediateField

open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Descent along a semilinear action -/

namespace GaloisDescent

variable {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F] [Algebra L F]
  [IsScalarTower K L F] [Algebra (RatFunc L) F] [IsScalarTower L (RatFunc L) F]
  [IsGalois K L] {ρ : (L ≃ₐ[K] L) →* (F ≃ₐ[K] F)}
  [Algebra (RatFunc K) (fixedField ρ.range)] [IsScalarTower K (RatFunc K) (fixedField ρ.range)]

/-- *Belyi pairs descend along continuous semilinear actions.* Let {lean}`ρ` be a continuous
semilinear action of $`\operatorname{Gal}(L/K)` on a field {lean}`F` finite over $`L(t)`, for a
Galois extension $`L / K` of fields of characteristic zero, and let the variable of $`K(t)` act on
the fixed field $`F_0` of {lean}`ρ` as the variable of $`L(t)` acts on {lean}`F`. Then $`F_0` over
$`K(t)` is an algebraic Belyi pair exactly when {lean}`F` over $`L(t)` is one. -/
theorem isAlgebraicBelyiPair_fixedField_iff [CharZero K] [CharZero L]
    [FiniteDimensional (RatFunc L) F] [FiniteDimensional (RatFunc K) (fixedField ρ.range)]
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[K] L | ρ σ x = x})
    (hX : algebraMap (fixedField ρ.range) F (algebraMap (RatFunc K) _ RatFunc.X) =
      algebraMap (RatFunc L) F RatFunc.X) :
    IsAlgebraicBelyiPair K (fixedField ρ.range) ↔ IsAlgebraicBelyiPair L F := by
  have hcomp := constantCompositum_fixedField_eq_top_of_isOpen hρ hopen
  exact ⟨fun h ↦ (isAlgebraicBelyiPair_iff_of_constantCompositum_eq_top
      h.isIntegrallyClosedIn hcomp hX).mpr h,
    fun h ↦ (isAlgebraicBelyiPair_iff_of_constantCompositum_eq_top
      (isIntegrallyClosedIn_fixedField hρ h.isIntegrallyClosedIn) hcomp hX).mp h⟩

end GaloisDescent

/-! ### Descent data and continuity -/

namespace AlgebraicBelyiPair

variable {K L : Type u} [Field K] [Field L] [CharZero L] [Algebra K L]

variable (K) in
/-- A *descent datum* for an algebraic Belyi pair {lean}`X` over {lean}`L` relative to a subfield
{lean}`K`: for each $`\sigma \in \operatorname{Gal}(L/K)` an isomorphism of pairs
$`f_{\sigma} : X^{\sigma} \simeq X` from the conjugate of {lean}`X` along $`\sigma`, satisfying the
cocycle condition $`f_{\sigma\tau} = f_{\sigma} \circ \sigma(f_{\tau})`.

All conjugates of {lean}`X` have the underlying field of {lean}`X`, and the conjugate
$`\sigma(f_{\tau})` of $`f_{\tau}` is $`f_{\tau}` on that field
({name}`TauCeti.AlgebraicBelyiPair.conjAlgEquiv_conjRingEquiv`), so the cocycle condition is stated
there, as $`f_{\sigma\tau}(x) = f_{\sigma}(f_{\tau}(x))`. -/
@[ext]
structure DescentDatum (X : AlgebraicBelyiPair L) where
  /-- The isomorphism $`f_{\sigma}` from the conjugate of the pair along {lean}`σ` to the pair. -/
  iso (σ : L ≃ₐ[K] L) : X.conj (σ : L ≃+* L) ≃ₐ[RatFunc L] X
  /-- The cocycle condition $`f_{\sigma\tau} = f_{\sigma} \circ \sigma(f_{\tau})`, on the common
  underlying field. -/
  iso_mul (σ τ : L ≃ₐ[K] L) (x : X) :
    iso (σ * τ) (conjRingEquiv _ X x) = iso σ (conjRingEquiv _ X (iso τ (conjRingEquiv _ X x)))

namespace DescentDatum

section Action

variable {X : AlgebraicBelyiPair L} (D : DescentDatum K X)

/-- The ring automorphism of the function field of {lean}`X` induced by $`f_{\sigma}`. -/
private noncomputable def ringEquiv (σ : L ≃ₐ[K] L) : X ≃+* X :=
  (conjRingEquiv (σ : L ≃+* L) X).trans (D.iso σ).toRingEquiv

private theorem ringEquiv_apply (σ : L ≃ₐ[K] L) (x : X) :
    D.ringEquiv σ x = D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) :=
  (rfl)

private noncomputable def permHom : (L ≃ₐ[K] L) →* Equiv.Perm X :=
  MonoidHom.mk' (fun σ ↦ (D.ringEquiv σ).toEquiv) fun σ τ ↦ Equiv.ext (D.iso_mul σ τ)

/-- The cocycle condition forces $`f_1` to act as the identity on {lean}`X`. -/
@[simp]
theorem iso_one_conjRingEquiv (x : X) :
    D.iso 1 (conjRingEquiv ((1 : L ≃ₐ[K] L) : L ≃+* L) X x) = x :=
  Equiv.congr_fun D.permHom.map_one x

private theorem ringEquiv_algebraMap_ratFunc (σ : L ≃ₐ[K] L) (r : RatFunc L) :
    D.ringEquiv σ (algebraMap (RatFunc L) X r) =
      algebraMap (RatFunc L) X (RatFunc.mapRingEquiv (σ : L ≃+* L) r) := by
  rw [ringEquiv_apply, conjRingEquiv_algebraMap_ratFunc, AlgEquiv.commutes]

private theorem ringEquiv_algebraMap (σ : L ≃ₐ[K] L) (a : L) :
    D.ringEquiv σ (algebraMap L X a) = algebraMap L X (σ a) := by
  rw [IsScalarTower.algebraMap_apply L (RatFunc L) X, D.ringEquiv_algebraMap_ratFunc,
    RatFunc.mapRingEquiv_algebraMap_const, AlgEquiv.coe_toRingEquiv,
    ← IsScalarTower.algebraMap_apply]

/-- The subgroup of $`\operatorname{Gal}(L/K)` fixing an element $`x : X` under the descent datum.
-/
private noncomputable def stabSubgroup (x : X) : Subgroup (L ≃ₐ[K] L) :=
  (MulAction.stabilizer (Equiv.Perm X) x).comap D.permHom

private theorem mem_stabSubgroup_iff_ringEquiv {x : X} {σ : L ≃ₐ[K] L} :
    σ ∈ D.stabSubgroup x ↔ D.ringEquiv σ x = x := by
  simp [stabSubgroup, permHom, Equiv.Perm.smul_def]

private theorem mem_stabSubgroup {x : X} {σ : L ≃ₐ[K] L} :
    σ ∈ D.stabSubgroup x ↔ D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) = x := by
  rw [D.mem_stabSubgroup_iff_ringEquiv, D.ringEquiv_apply]

private theorem coe_stabSubgroup (x : X) :
    (D.stabSubgroup x : Set (L ≃ₐ[K] L)) =
      {σ : L ≃ₐ[K] L | D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) = x} :=
  Set.ext fun _ ↦ D.mem_stabSubgroup

variable [Algebra K X] [IsScalarTower K L X]

/-- The *semilinear action* of $`\operatorname{Gal}(L/K)` on the function field of {lean}`X` given
by a descent datum: $`\sigma` acts by the isomorphism $`f_{\sigma}`, read as an automorphism of the
underlying field. It acts on the constants {lean}`L` by $`\sigma`
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.semilinearAction_algebraMap`), and the cocycle
condition makes it a group homomorphism. -/
noncomputable def semilinearAction : (L ≃ₐ[K] L) →* (X ≃ₐ[K] X) :=
  MonoidHom.mk' (fun σ ↦ AlgEquiv.ofCommutes
    (e := (conjRingEquiv (σ : L ≃+* L) X).trans (D.iso σ).toRingEquiv) fun c ↦ by
      simp [IsScalarTower.algebraMap_apply K L X, IsScalarTower.algebraMap_apply L (RatFunc L) X])
    fun σ τ ↦ AlgEquiv.ext fun x ↦ D.iso_mul σ τ x

theorem semilinearAction_apply (σ : L ≃ₐ[K] L) (x : X) :
    D.semilinearAction σ x = D.iso σ (conjRingEquiv _ X x) :=
  (rfl)

/-- The semilinear action of a descent datum acts on $`L(t)` by the coefficient map of {lean}`σ`. -/
@[simp]
theorem semilinearAction_algebraMap_ratFunc (σ : L ≃ₐ[K] L) (r : RatFunc L) :
    D.semilinearAction σ (algebraMap (RatFunc L) X r) =
      algebraMap (RatFunc L) X (RatFunc.mapRingEquiv (σ : L ≃+* L) r) := by
  rw [semilinearAction_apply, ← ringEquiv_apply, D.ringEquiv_algebraMap_ratFunc]

/-- The semilinear action of a descent datum acts on the constants {lean}`L` by {lean}`σ`. -/
@[simp]
theorem semilinearAction_algebraMap (σ : L ≃ₐ[K] L) (a : L) :
    D.semilinearAction σ (algebraMap L X a) = algebraMap L X (σ a) := by
  rw [semilinearAction_apply, ← ringEquiv_apply, D.ringEquiv_algebraMap]

end Action

section Continuity

variable {X : AlgebraicBelyiPair L} (D : DescentDatum K X)

private theorem isLocallyConstant_iff_isOpen_stabSubgroup (x : X) :
    (IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ D.iso σ (conjRingEquiv (σ : L ≃+* L) X x)) ↔
      IsOpen (D.stabSubgroup x : Set (L ≃ₐ[K] L)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  refine ⟨fun h ↦ ?_, fun h τ ↦ ?_⟩
  · rw [D.coe_stabSubgroup]
    simpa only [D.iso_one_conjRingEquiv, Set.preimage, Set.mem_singleton_iff] using h 1
  · have hpre : ((fun σ : L ≃ₐ[K] L ↦ D.iso σ (conjRingEquiv (σ : L ≃+* L) X x)) ⁻¹'
        {D.iso τ (conjRingEquiv (τ : L ≃+* L) X x)}) =
        (fun σ : L ≃ₐ[K] L ↦ τ⁻¹ * σ) ⁻¹' (D.stabSubgroup x : Set (L ≃ₐ[K] L)) := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, mem_stabSubgroup]
      refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
      · rw [D.iso_mul, hσ, ← D.iso_mul, inv_mul_cancel, D.iso_one_conjRingEquiv]
      · have h' := D.iso_mul τ (τ⁻¹ * σ) x
        rwa [mul_inv_cancel_left, hσ] at h'
    rw [hpre]
    exact h.preimage (continuous_const.mul continuous_id)

/-- A descent datum {lean}`D` for {lean}`X` relative to {lean}`K` is *continuous* (or *discrete*) if
for every element $`x` of the function field of {lean}`X`, the subgroup of
$`\operatorname{Gal}(L/K)` fixing $`x` under {lean}`D` is open in the Krull topology; equivalently
$`\sigma \mapsto f_{\sigma}(x)` is locally constant on $`\operatorname{Gal}(L/K)`
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.isContinuous_iff_isLocallyConstant`).

Over a finite extension $`L / K` the Krull topology is discrete, so every descent datum is
continuous automatically. -/
class IsContinuous (D : DescentDatum K X) : Prop where
  /-- Every element of {lean}`X` has open stabilizer in $`\operatorname{Gal}(L/K)` under the descent
  datum. -/
  isOpen_iso_eq (x : X) :
    IsOpen {σ : L ≃ₐ[K] L | D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) = x}

theorem isContinuous_iff :
    D.IsContinuous ↔
      ∀ x : X, IsOpen {σ : L ≃ₐ[K] L | D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) = x} :=
  ⟨fun h ↦ h.isOpen_iso_eq, fun h ↦ ⟨h⟩⟩

/-- Over a finite extension the Krull topology is discrete, so every descent datum is continuous. -/
instance [FiniteDimensional K L] : D.IsContinuous :=
  ⟨fun _ ↦ isOpen_discrete _⟩

/-- A descent datum is continuous if and only if for every element $`x` of {lean}`X`, the orbit map
$`\sigma \mapsto f_{\sigma}(x)` on $`\operatorname{Gal}(L/K)` is locally constant. -/
theorem isContinuous_iff_isLocallyConstant :
    D.IsContinuous ↔
      ∀ x : X, IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) := by
  rw [D.isContinuous_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← D.coe_stabSubgroup, D.isLocallyConstant_iff_isOpen_stabSubgroup]

/-- Over an algebraic extension $`L / K`, a descent datum is continuous as soon as the stabilizers
of a set of {lean}`L`-field generators of {lean}`X` are open. -/
theorem IsContinuous.of_adjoin_eq_top [Algebra.IsAlgebraic K L] {S : Set X}
    (hS : IntermediateField.adjoin L S = ⊤)
    (hopen : ∀ x ∈ S, IsOpen {σ : L ≃ₐ[K] L | D.iso σ (conjRingEquiv (σ : L ≃+* L) X x) = x}) :
    D.IsContinuous := by
  let : Algebra K X := ((algebraMap L X).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L X := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨fun x ↦ ?_⟩
  simp_rw [← D.semilinearAction_apply] at hopen ⊢
  exact GaloisDescent.isOpen_of_adjoin_eq_top D.semilinearAction_algebraMap hopen hS x

/-- Relative to any model {lean}`M₀` of {lean}`X` over a subfield {lean}`E₀` of {lean}`L` with
$`L / K` algebraic, a descent datum is continuous if and only if each orbit map
$`\sigma \mapsto f_{\sigma}(y)` on elements $`y` of {lean}`M₀` is locally constant on
$`\operatorname{Gal}(L/K)`. -/
theorem isContinuous_iff_isLocallyConstant_embedding
    {E₀ : Type*} [Field E₀] [CharZero E₀] [Algebra E₀ L] [Algebra.IsAlgebraic K L]
    (M₀ : Model E₀ X) :
    D.IsContinuous ↔
      ∀ y : M₀.pair,
        IsLocallyConstant fun σ : L ≃ₐ[K] L ↦
          D.iso σ (conjRingEquiv (σ : L ≃+* L) X (M₀.embedding y)) := by
  refine ⟨fun h y ↦ (D.isContinuous_iff_isLocallyConstant.mp h) (M₀.embedding y), fun h ↦ ?_⟩
  refine IsContinuous.of_adjoin_eq_top D M₀.adjoin_range_embedding ?_
  rintro _ ⟨y, rfl⟩
  rw [← D.coe_stabSubgroup]
  exact (D.isLocallyConstant_iff_isOpen_stabSubgroup (M₀.embedding y)).mp (h y)

/-- If an open subgroup {lean}`U` of $`\operatorname{Gal}(L/K)` fixes the image of a model
{lean}`M₀` of {lean}`X` pointwise under {lean}`D`, with $`L / K` algebraic, then {lean}`D` is
continuous. -/
theorem IsContinuous.of_openSubgroup_fixes_embedding
    {E₀ : Type*} [Field E₀] [CharZero E₀] [Algebra E₀ L] [Algebra.IsAlgebraic K L]
    (M₀ : Model E₀ X) {U : Subgroup (L ≃ₐ[K] L)} (hU : IsOpen (U : Set (L ≃ₐ[K] L)))
    (hfix : ∀ σ ∈ U, ∀ y : M₀.pair,
      D.iso σ (conjRingEquiv (σ : L ≃+* L) X (M₀.embedding y)) = M₀.embedding y) :
    D.IsContinuous := by
  refine IsContinuous.of_adjoin_eq_top D M₀.adjoin_range_embedding ?_
  rintro _ ⟨y, rfl⟩
  rw [← D.coe_stabSubgroup]
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := D.stabSubgroup (M₀.embedding y))
    (fun σ hσ ↦ D.mem_stabSubgroup.mpr (hfix σ hσ y)) hU

/-- *Open-subgroup criterion for continuity.* Relative to a model {lean}`M₀` of {lean}`X` over a
finite intermediate extension $`E_0 / K` inside an algebraic extension $`L / K`, a descent datum
{lean}`D` is continuous if and only if some open subgroup $`U \le \operatorname{Gal}(L/E_0)` of
$`\operatorname{Gal}(L/K)` fixes the embedded model {lean}`M₀` pointwise under {lean}`D`. -/
theorem isContinuous_iff_exists_openSubgroup_fixes_embedding
    [Algebra.IsAlgebraic K L] (E₀ : IntermediateField K L) [FiniteDimensional K E₀]
    (M₀ : Model E₀ X) :
    D.IsContinuous ↔
      ∃ U : Subgroup (L ≃ₐ[K] L), IsOpen (U : Set (L ≃ₐ[K] L)) ∧ U ≤ E₀.fixingSubgroup ∧
        ∀ σ ∈ U, ∀ y : M₀.pair,
          D.iso σ (conjRingEquiv (σ : L ≃+* L) X (M₀.embedding y)) = M₀.embedding y := by
  refine ⟨fun h ↦ ?_,
    fun ⟨U, hU, _, hfix⟩ ↦ IsContinuous.of_openSubgroup_fixes_embedding D M₀ hU hfix⟩
  have hff : IsFunctionField E₀ M₀.pair := isFunctionField_iff_functionField.mpr inferInstance
  have := hff.essFiniteType
  obtain ⟨S, hS⟩ := fg_top E₀ M₀.pair
  let U : Subgroup (L ≃ₐ[K] L) := E₀.fixingSubgroup ⊓ ⨅ s ∈ S, D.stabSubgroup (M₀.embedding s)
  have hU_open : IsOpen (U : Set (L ≃ₐ[K] L)) := by
    simp only [U, Subgroup.coe_inf, Subgroup.coe_iInf, D.coe_stabSubgroup]
    exact E₀.fixingSubgroup_isOpen.inter
      (S.finite_toSet.isOpen_biInter fun s _ ↦ h.isOpen_iso_eq (M₀.embedding s))
  refine ⟨U, hU_open, inf_le_left, fun σ hσ y ↦ ?_⟩
  obtain ⟨hσE, hσS⟩ := Subgroup.mem_inf.mp hσ
  simp only [Subgroup.mem_iInf, D.mem_stabSubgroup_iff_ringEquiv] at hσS
  have hclos : Subfield.closure (Set.range (algebraMap E₀ M₀.pair) ∪ S) = ⊤ := by
    simpa only [adjoin_toSubfield, top_toSubfield] using congrArg IntermediateField.toSubfield hS
  have heq : (D.ringEquiv σ : X →+* X).comp M₀.embedding = M₀.embedding := by
    refine RingHom.eq_of_eqOn_of_field_closure_eq_top hclos ?_
    rintro z (⟨c, rfl⟩ | hz)
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
        M₀.embedding_algebraMap, D.ringEquiv_algebraMap, IntermediateField.algebraMap_apply,
        (mem_fixingSubgroup_iff E₀ σ).mp hσE c c.property]
    · exact hσS z hz
  simpa only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    D.ringEquiv_apply] using DFunLike.congr_fun heq y

/-- *Finite-level criterion for continuity.* Relative to a model {lean}`M₀` of {lean}`X` over a
finite intermediate extension $`E_0 / K` inside a normal extension $`L / K`, a descent datum
{lean}`D` is continuous if and only if there is a finite normal intermediate extension $`E / K`
containing {lean}`E₀` whose fixing subgroup fixes the embedded model {lean}`M₀` pointwise under
{lean}`D`. -/
theorem isContinuous_iff_exists_normal_fixes_embedding [Normal K L]
    (E₀ : IntermediateField K L) [FiniteDimensional K E₀] (M₀ : Model E₀ X) :
    D.IsContinuous ↔
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Normal K E ∧ E₀ ≤ E ∧
        ∀ σ ∈ E.fixingSubgroup, ∀ y : M₀.pair,
          D.iso σ (conjRingEquiv (σ : L ≃+* L) X (M₀.embedding y)) = M₀.embedding y := by
  rw [D.isContinuous_iff_exists_openSubgroup_fixes_embedding E₀ M₀]
  refine ⟨fun ⟨U, hU, _, hfix⟩ ↦ ?_, fun ⟨E, hE, _, hle, hfix⟩ ↦
    ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fixingSubgroup_antitone hle, hfix⟩⟩
  obtain ⟨E₁, hE₁_fin, _, hE₁_sub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K L (U : Set (L ≃ₐ[K] L))).mp (hU.mem_nhds U.one_mem)
  let E₀₁ : IntermediateField K L := E₀ ⊔ E₁
  let E := normalClosure K E₀₁ L
  refine ⟨E, normalClosure.is_finiteDimensional K E₀₁ L, normalClosure.normal K E₀₁ L,
    le_sup_left.trans E₀₁.le_normalClosure, fun σ hσ y ↦ hfix σ ?_ y⟩
  exact hE₁_sub (fixingSubgroup_antitone (le_sup_right.trans E₀₁.le_normalClosure) hσ)

end Continuity

section Semilinear

variable {X : AlgebraicBelyiPair L} [Algebra K X] [IsScalarTower K L X] (D : DescentDatum K X)

/-- For a continuous descent datum, every element of {lean}`X` has open stabilizer under
{name}`semilinearAction`. -/
theorem IsContinuous.isOpen_semilinearAction [D.IsContinuous] (x : X) :
    IsOpen {σ : L ≃ₐ[K] L | D.semilinearAction σ x = x} := by
  simp_rw [D.semilinearAction_apply]
  exact IsContinuous.isOpen_iso_eq x

/-- A descent datum is continuous if and only if each orbit map $`\sigma \mapsto \sigma \cdot x`
under {lean}`D.semilinearAction` on $`\operatorname{Gal}(L/K)` is locally constant. -/
theorem isContinuous_iff_isLocallyConstant_semilinearAction :
    D.IsContinuous ↔ ∀ x : X, IsLocallyConstant (D.semilinearAction · x) := by
  simp_rw [D.semilinearAction_apply]
  exact D.isContinuous_iff_isLocallyConstant

/-- The Belyi function $`t`, as an element of the fixed field of the semilinear action. -/
private noncomputable def gen : fixedField D.semilinearAction.range :=
  ⟨algebraMap (RatFunc L) X RatFunc.X, (mem_fixedField_iff _ _).mpr <| by
    rintro _ ⟨σ, rfl⟩
    rw [semilinearAction_algebraMap_ratFunc, RatFunc.mapRingEquiv_X]⟩

private theorem transcendental_gen : Transcendental K D.gen := by
  have ht : Transcendental L (algebraMap (RatFunc L) X RatFunc.X) :=
    (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc L) X)).mpr
      RatFunc.transcendental_X
  exact (transcendental_algebraMap_iff
    (algebraMap (fixedField D.semilinearAction.range) X).injective).mp (ht.of_tower_top K)

/-- With $`t` acting as itself, the Belyi function of {lean}`X` is the image of the variable of
$`K(t)`. -/
private theorem algebraMap_gen :
    letI := ratFuncAlgebraOfTranscendental D.transcendental_gen
    algebraMap (fixedField D.semilinearAction.range) X (algebraMap (RatFunc K) _ RatFunc.X) =
      algebraMap (RatFunc L) X RatFunc.X := by
  let := ratFuncAlgebraOfTranscendental D.transcendental_gen
  rw [algebraMap_ratFuncAlgebraOfTranscendental_X]
  rfl

variable [CharZero K] [IsGalois K L] [D.IsContinuous]

/-- The *descended Belyi pair* of a continuous descent datum: the fixed field $`F_0` of its
semilinear action on the function field $`F` of {lean}`X`, over $`K(t)` through the Belyi function
$`t` of {lean}`X`, which lies in $`F_0`. It is an algebraic Belyi pair over {lean}`K` whose base
change to {lean}`L` is {lean}`X`
({forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.constantCompositum_descend_eq_top`,
{forward}`TauCeti.AlgebraicBelyiPair.DescentDatum.baseChangeEquiv`). -/
noncomputable def descend : AlgebraicBelyiPair K :=
  letI := ratFuncAlgebraOfTranscendental D.transcendental_gen
  haveI := isScalarTower_ratFuncAlgebraOfTranscendental D.transcendental_gen
  haveI := GaloisDescent.finiteDimensional_ratFunc_fixedField
    D.semilinearAction_algebraMap (IsContinuous.isOpen_semilinearAction D) D.algebraMap_gen
  { carrier := fixedField D.semilinearAction.range
    isAlgebraicBelyiPair := (GaloisDescent.isAlgebraicBelyiPair_fixedField_iff
      D.semilinearAction_algebraMap (IsContinuous.isOpen_semilinearAction D)
      D.algebraMap_gen).mpr X.isAlgebraicBelyiPair }

/-- The function field of the descended pair embeds in that of {lean}`X`, as the fixed field of the
semilinear action. -/
noncomputable instance : Algebra D.descend X :=
  inferInstanceAs (Algebra (fixedField D.semilinearAction.range) X)

instance : IsScalarTower K D.descend X :=
  inferInstanceAs (IsScalarTower K (fixedField D.semilinearAction.range) X)

/-- The function field of the descended pair is the field of elements of the function field of
{lean}`X` fixed by the semilinear action. -/
theorem mem_range_algebraMap_descend_iff {x : X} :
    x ∈ Set.range (algebraMap D.descend X) ↔ ∀ σ, D.semilinearAction σ x = x := by
  refine ⟨?_, fun h ↦ ⟨⟨x, (mem_fixedField_iff _ _).mpr ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩ σ
    exact (mem_fixedField_iff _ _).mp y.property _ ⟨σ, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    exact h σ

/-- The semilinear action of a continuous descent datum fixes the function field of the descended
pair. -/
@[simp]
theorem semilinearAction_algebraMap_descend (σ : L ≃ₐ[K] L) (y : D.descend) :
    D.semilinearAction σ (algebraMap D.descend X y) = algebraMap D.descend X y :=
  D.mem_range_algebraMap_descend_iff.mp ⟨y, rfl⟩ σ

/-- *The Belyi function descends*: the Belyi function of the descended pair is that of {lean}`X`. -/
@[simp]
theorem algebraMap_descend_X :
    algebraMap D.descend X (algebraMap (RatFunc K) D.descend RatFunc.X) =
      algebraMap (RatFunc L) X RatFunc.X :=
  D.algebraMap_gen

/-- *The descended pair base-changes back*: the function field of {lean}`X` is the compositum of
that of the descended pair with {lean}`L`. -/
theorem constantCompositum_descend_eq_top : constantCompositum D.descend L X = ⊤ :=
  GaloisDescent.constantCompositum_fixedField_eq_top_of_isOpen D.semilinearAction_algebraMap
    (IsContinuous.isOpen_semilinearAction D)

/-- The descended pair has the degree of {lean}`X`. -/
@[simp]
theorem finrank_descend :
    Module.finrank (RatFunc K) D.descend = Module.finrank (RatFunc L) X := by
  let := ratFuncAlgebraOfTranscendental D.transcendental_gen
  have := isScalarTower_ratFuncAlgebraOfTranscendental D.transcendental_gen
  -- Elaborated without the expected type, whose instances are the fields of `descend`.
  have h := GaloisDescent.finrank_ratFunc_fixedField D.semilinearAction_algebraMap
    (IsContinuous.isOpen_semilinearAction D) D.algebraMap_gen
  exact h

/-- The *base-change isomorphism* of a continuous descent datum: extending the scalars of the
function field of the descended pair from {lean}`K` to {lean}`L` recovers the function field of
{lean}`X`, by $`a \otimes y \mapsto a \cdot y`. -/
noncomputable def baseChangeEquiv : L ⊗[K] D.descend ≃ₐ[L] X :=
  GaloisDescent.fixedFieldBaseChangeEquiv D.semilinearAction_algebraMap
    (IsContinuous.isOpen_semilinearAction D)

@[simp]
theorem baseChangeEquiv_tmul (a : L) (y : D.descend) :
    D.baseChangeEquiv (a ⊗ₜ y) = a • algebraMap D.descend X y :=
  GaloisDescent.fixedFieldBaseChangeEquiv_tmul D.semilinearAction_algebraMap
    (IsContinuous.isOpen_semilinearAction D) a y

@[simp]
theorem baseChangeEquiv_symm_algebraMap (y : D.descend) :
    D.baseChangeEquiv.symm (algebraMap D.descend X y) = 1 ⊗ₜ y :=
  GaloisDescent.fixedFieldBaseChangeEquiv_symm_apply_coe D.semilinearAction_algebraMap
    (IsContinuous.isOpen_semilinearAction D) y

/-- *A continuous descent datum gives a model*: the descended pair, embedded in the function field
of {lean}`X` as the fixed field of the semilinear action, is a model of {lean}`X` over {lean}`K`. -/
@[expose, simps pair embedding]
noncomputable def model : Model K X where
  pair := D.descend
  embedding := algebraMap D.descend X
  embedding_algebraMap c := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K L X]
  embedding_algebraMap_X := D.algebraMap_descend_X
  adjoin_range_embedding :=
    (constantCompositum_eq_top_iff_adjoin_range_eq_top D.descend L X).mp
      D.constantCompositum_descend_eq_top

include D in
/-- *Continuous descent data are effective*: an algebraic Belyi pair with a continuous descent
datum relative to {lean}`K` is defined over {lean}`K`. -/
theorem isDefinedOver_mk : (IsoClass.mk X).IsDefinedOver K :=
  IsoClass.isDefinedOver_mk_iff.mpr ⟨D.model⟩

end Semilinear

end DescentDatum

/-! ### Descent datum of a model and Weil's criterion -/

namespace Model

/-- The *canonical descent datum* of a model {lean}`M` of {lean}`X` over {lean}`K`: for an arbitrary
extension $`L / K`, each $`\sigma \in \operatorname{Aut}(L/K)` acts by
{lean}`M.conjAlgEquiv` applied to $`\sigma`, the {lean}`RatFunc L`-algebra isomorphism
$`X^\sigma \simeq X`, corresponding to extending $`id \otimes \sigma` on {lean}`M.pair ⊗[K] L` to
its fraction field. When
$`L / K` is algebraic, this descent datum is continuous
({name (full := TauCeti.AlgebraicBelyiPair.DescentDatum.IsContinuous)}`IsContinuous`). -/
noncomputable def descentDatum [CharZero K] {X : AlgebraicBelyiPair L}
    (M : Model K X) : DescentDatum K X where
  iso σ := M.conjAlgEquiv σ
  iso_mul σ τ x := by
    rw [conjAlgEquiv_conjRingEquiv, conjAlgEquiv_conjRingEquiv, conjAlgEquiv_conjRingEquiv,
      baseChangeAut_mul, RingAut.mul_apply]

@[simp]
theorem descentDatum_iso [CharZero K] {X : AlgebraicBelyiPair L}
    (M : Model K X) (σ : L ≃ₐ[K] L) :
    M.descentDatum.iso σ = M.conjAlgEquiv σ :=
  (rfl)

/-- When $`L / K` is algebraic, the descent datum induced by a model over {lean}`K` is continuous:
$`\operatorname{Gal}(L/K)` fixes the embedded model pointwise. -/
instance [CharZero K] [Algebra.IsAlgebraic K L] {X : AlgebraicBelyiPair L} (M : Model K X) :
    M.descentDatum.IsContinuous :=
  DescentDatum.IsContinuous.of_openSubgroup_fixes_embedding M.descentDatum M (U := ⊤) isOpen_univ
    fun σ _ y ↦ by simp

end Model

/-- Recovering the descent datum of the model produced by a continuous descent datum gives back the
original descent datum. -/
@[simp]
theorem DescentDatum.descentDatum_model [CharZero K] [IsGalois K L] {X : AlgebraicBelyiPair L}
    [Algebra K X] [IsScalarTower K L X] (D : DescentDatum K X) [D.IsContinuous] :
    D.model.descentDatum = D := by
  ext σ z
  obtain ⟨x, rfl⟩ := (conjRingEquiv (σ : L ≃+* L) X).surjective z
  rw [Model.descentDatum_iso, Model.conjAlgEquiv_conjRingEquiv, ← D.semilinearAction_apply]
  obtain ⟨t, rfl⟩ := D.baseChangeEquiv.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul c y =>
    rw [D.baseChangeEquiv_tmul, Algebra.smul_def, map_mul, Model.baseChangeAut_algebraMap,
      map_mul, D.semilinearAction_algebraMap, D.semilinearAction_algebraMap_descend]
    have hy : D.model.baseChangeAut σ (algebraMap D.descend X y) = algebraMap D.descend X y :=
      Model.baseChangeAut_embedding D.model σ y
    rw [hy]
  | add t u ht hu =>
    simp only [map_add, ht, hu]

/-- *Weil's criterion for algebraic Belyi pairs*: over a Galois extension $`L / K` of fields of
characteristic zero, an algebraic Belyi pair {lean}`X` over {lean}`L` admits a model over {lean}`K`
if and only if it admits a continuous descent datum relative to {lean}`K`. -/
theorem nonempty_model_iff_exists_isContinuous [CharZero K] [IsGalois K L]
    {X : AlgebraicBelyiPair L} :
    Nonempty (Model K X) ↔ ∃ D : DescentDatum K X, D.IsContinuous := by
  refine ⟨fun ⟨M⟩ ↦ ⟨M.descentDatum, inferInstance⟩, fun ⟨D, _⟩ ↦ ?_⟩
  let : Algebra K X := ((algebraMap L X).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L X := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨D.model⟩

/-- *Weil's criterion over a finite Galois extension*: over a finite Galois extension $`L / K` of
fields of characteristic zero, an algebraic Belyi pair {lean}`X` over {lean}`L` admits a model over
{lean}`K` if and only if it admits a descent datum relative to {lean}`K`. -/
theorem nonempty_model_iff_nonempty_descentDatum [CharZero K] [FiniteDimensional K L]
    [IsGalois K L] {X : AlgebraicBelyiPair L} :
    Nonempty (Model K X) ↔ Nonempty (DescentDatum K X) := by
  rw [nonempty_model_iff_exists_isContinuous]
  exact ⟨fun ⟨D, _⟩ ↦ ⟨D⟩, fun ⟨D⟩ ↦ ⟨D, inferInstance⟩⟩

namespace IsoClass

/-- Over a Galois extension $`L / K` of fields of characteristic zero, the isomorphism class of
{lean}`X` is defined over {lean}`K` if and only if {lean}`X` admits a continuous descent datum
relative to {lean}`K`. -/
theorem isDefinedOver_mk_iff_exists_isContinuous [CharZero K] [IsGalois K L]
    {X : AlgebraicBelyiPair L} :
    (mk X).IsDefinedOver K ↔ ∃ D : DescentDatum K X, D.IsContinuous :=
  isDefinedOver_mk_iff.trans nonempty_model_iff_exists_isContinuous

/-- Over a finite Galois extension $`L / K` of fields of characteristic zero, the isomorphism class
of {lean}`X` is defined over {lean}`K` if and only if {lean}`X` admits a descent datum relative to
{lean}`K`. -/
theorem isDefinedOver_mk_iff_nonempty_descentDatum [CharZero K] [FiniteDimensional K L]
    [IsGalois K L] {X : AlgebraicBelyiPair L} :
    (mk X).IsDefinedOver K ↔ Nonempty (DescentDatum K X) :=
  isDefinedOver_mk_iff.trans nonempty_model_iff_nonempty_descentDatum

end IsoClass

end AlgebraicBelyiPair

end TauCeti
