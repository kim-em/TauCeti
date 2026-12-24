/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quotient.AssociatedBundle
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Picard
public import TauCeti.GroupTheory.OrderOfElement.Basic
public import TauCeti.Topology.Covering.Quotient
public import Mathlib.GroupTheory.OrderOfElement
import scripts.DocRoles

set_option doc.verso true

/-!
# The character homomorphism into the $`C^n` and holomorphic Picard group

Let $`p : E \to X` be a quotient covering map for a group $`G` (a {name}`IsQuotientCoveringMap`).
For a finite-rank representation $`\rho : G \to ((\mathbb{k}^r \to_L \mathbb{k}^r)^{\times})` (a
monoid homomorphism into the units of continuous linear endomorphisms) of the deck group, the
point-indexed core {name}`IsQuotientCoveringMap.associatedFiniteRankCore` (for $`\rho`) has locally
constant transitions, so for every model $`IB` on $`X` and every regularity $`n` it defines an
object {forward}`IsQuotientCoveringMap.associatedContMDiffCore` (for $`IB`, $`n` and $`\rho`) of
{name}`TauCeti.ContMDiffFiniteRankBundleCore` (for $`IB`, $`n` and $`X`). For a character
$`\chi`, a monoid homomorphism from $`G` to $`\mathbb{k}^{\times}`, its rank-one specialization
{forward}`IsQuotientCoveringMap.characterContMDiffCore` (for $`IB`, $`n` and $`\chi`) has total
space $`C^n`-diffeomorphic over $`X` to the total space ({name}`VectorBundleCore.TotalSpace`) of
{name}`IsQuotientCoveringMap.characterCore` (for $`\chi`) via
{name}`IsQuotientCoveringMap.characterFiniteRankCoreDiffeomorph` (defined in
{module}`TauCeti.Geometry.Manifold.Quotient.AssociatedBundle`).

In {name}`TauCeti.ContMDiffFiniteRankBundleCore` (for $`IB`, $`n` and $`X`), character line bundles
satisfy canonical $`C^n` isomorphisms (using the categorical tensor power
{name}`TauCeti.tensorPow`):

* $`L_1 \cong \mathbb{1}`
  ({forward (full := IsQuotientCoveringMap.characterContMDiffCoreOneIso)}`characterContMDiffCoreOneIso`),
* $`L_{\chi} \otimes L_{\psi} \cong L_{\chi \cdot \psi}`
  ({forward (full := IsQuotientCoveringMap.characterContMDiffCoreMulIso)}`characterContMDiffCoreMulIso`),
* $`L_{\chi}^{\otimes m} \cong L_{\chi^m}`
  ({forward (full := IsQuotientCoveringMap.characterContMDiffCoreTensorPowerIso)}`characterContMDiffCoreTensorPowerIso`),
* $`L_{\chi}^{\otimes \operatorname{orderOf}(\chi)} \cong \mathbb{1}`
  ({forward (full := IsQuotientCoveringMap.characterContMDiffCoreTensorPowerOrderOfIsoUnit)}`characterContMDiffCoreTensorPowerOrderOfIsoUnit`),
* $`L_{\chi}^{\otimes \operatorname{Nat.card}(G)} \cong \mathbb{1}`
  ({forward (full := IsQuotientCoveringMap.characterContMDiffCoreTensorPowerNatCardIsoUnit)}`characterContMDiffCoreTensorPowerNatCardIsoUnit`).

Consequently $`\chi \mapsto [L_{\chi}]` is a group homomorphism
{forward}`IsQuotientCoveringMap.characterPicardHom` (for $`IB` and $`n`) from the characters of
$`G` to {name}`TauCeti.ContMDiffPicardGroup` (for $`IB`, $`n` and $`X`), and the order of
$`[L_{\chi}]` in {name}`TauCeti.ContMDiffPicardGroup` (for $`IB`, $`n` and $`X`) divides
$`\operatorname{orderOf}(\chi)` (and {forward_lean}`Nat.card G`).

When $`p` is a $`C^n` local diffeomorphism (without assuming completeness of $`\mathbb{k}`), global
$`C^n` triviality of $`L_{\chi}` is decided by equivariant functions on $`E`:

* {forward (full := IsQuotientCoveringMap.characterPicardHom_eq_one_iff)}`characterPicardHom_eq_one_iff`:
  $`[L_{\chi}] = 1` if and only if there is a nowhere-vanishing $`C^n` function
  $`f : E \to \mathbb{k}` with $`f(g \cdot y) = \chi(g) \cdot f(y)`.
* {forward (full := IsQuotientCoveringMap.orderOf_characterPicardHom_eq_iff)}`orderOf_characterPicardHom_eq_iff`:
  for arbitrary $`\chi`, $`\operatorname{orderOf}([L_{\chi}]) = \operatorname{orderOf}(\chi)` if and
  only if every $`m : \mathbb{N}` admitting a nowhere-vanishing $`\chi^m`-equivariant $`C^n`
  function on $`E` satisfies $`\chi^m = 1`.
* {forward (full := IsQuotientCoveringMap.orderOf_characterPicardHom_eq_iff_forall_lt)}`orderOf_characterPicardHom_eq_iff_forall_lt`:
  for a finite-order character ({name}`IsOfFinOrder`),
  $`\operatorname{orderOf}([L_{\chi}]) = \operatorname{orderOf}(\chi)` if and only if no
  $`0 < m < \operatorname{orderOf}(\chi)` admits a nowhere-vanishing $`\chi^m`-equivariant $`C^n`
  function on $`E`.

Over $`\mathbb{C}` at positive regularity $`n \ne 0` (in particular $`n = \infty` or $`n = \omega`),
if $`p` is differentiable and the total space $`E` is a compact connected boundaryless complex
manifold — for instance whenever $`X` is compact, $`E` is connected, and $`G` is finite — every
holomorphic function on $`E` is constant, so no nontrivial character admits a globally trivial line
bundle:

* {forward (full := IsQuotientCoveringMap.characterPicardHom_injective)}`characterPicardHom_injective`:
  the monoid homomorphism from the characters $`G \to \mathbb{C}^{\times}` to
  {name}`TauCeti.ContMDiffPicardGroup` (for $`IB`, $`n` and $`X`) is injective;
* {forward (full := IsQuotientCoveringMap.orderOf_characterPicardHom_eq)}`orderOf_characterPicardHom_eq`:
  the order of $`[L_{\chi}]` in the holomorphic Picard group equals $`\operatorname{orderOf}(\chi)`.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.2.
* Otto Forster, _Lectures on Riemann Surfaces_, Springer, 1981, §§4–5.
-/

public section

open Bundle CategoryTheory Filter Module MonoidalCategory Set Topology
open TauCeti (ContMDiffFiniteRankBundleCore ContMDiffPicardGroup FiniteRankBundleCore tensorPow)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
  {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [ChartedSpace HB X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)

/-- The $`C^n` finite-rank core over {lean}`X` attached to a representation
{lean}`ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ` of the deck group. -/
-- Exposed so `.toCore` and `.toCore.rank` reduce definitionally in dependent morphism and fibre
-- statements.
@[expose]
noncomputable def associatedContMDiffCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) :
    ContMDiffFiniteRankBundleCore IB n X :=
  ⟨hp.associatedFiniteRankCore ρ, inferInstance⟩

@[simp] theorem toCore_associatedContMDiffCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) :
    (hp.associatedContMDiffCore IB n ρ).toCore = hp.associatedFiniteRankCore ρ := (rfl)

@[simp] theorem associatedContMDiffCore_localTriv_baseSet {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) (x : X) :
    ((hp.associatedContMDiffCore IB n ρ).toCore.core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source :=
  hp.associatedFiniteRankCore_localTriv_baseSet ρ x

theorem rank_associatedContMDiffCore {r : ℕ}
    (ρ : G →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ) :
    (hp.associatedContMDiffCore IB n ρ).toCore.rank = r :=
  hp.rank_associatedFiniteRankCore ρ

/-- The $`C^n` line-bundle core over {lean}`X` attached to a character {lean}`χ : G →* 𝕜ˣ` of the
deck group. -/
-- Exposed so `.toCore` and `.toCore.rank` reduce definitionally in dependent morphism and fibre
-- statements.
@[expose]
noncomputable def characterContMDiffCore (χ : G →* 𝕜ˣ) :
    ContMDiffFiniteRankBundleCore IB n X :=
  hp.associatedContMDiffCore IB n
    ((Units.map (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))).toMonoidHom).comp χ)

/-- The $`C^n` core of a character is the $`C^n` associated core for scalar multiplication on
{lean}`Fin 1 → 𝕜`. -/
theorem characterContMDiffCore_def (χ : G →* 𝕜ˣ) :
    hp.characterContMDiffCore IB n χ =
      hp.associatedContMDiffCore IB n
        ((Units.map (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))).toMonoidHom).comp χ) :=
  (rfl)

@[simp] theorem toCore_characterContMDiffCore (χ : G →* 𝕜ˣ) :
    (hp.characterContMDiffCore IB n χ).toCore = hp.characterFiniteRankCore χ := (rfl)

@[simp] theorem characterContMDiffCore_localTriv_baseSet (χ : G →* 𝕜ˣ) (x : X) :
    ((hp.characterContMDiffCore IB n χ).toCore.core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source :=
  hp.characterFiniteRankCore_localTriv_baseSet χ x

theorem rank_characterContMDiffCore (χ : G →* 𝕜ˣ) :
    (hp.characterContMDiffCore IB n χ).toCore.rank = 1 :=
  hp.rank_characterFiniteRankCore χ

/-- Equality of characters induces a canonical $`C^n` isomorphism of their cores. -/
noncomputable def characterContMDiffCoreCongr {χ ψ : G →* 𝕜ˣ} (h : χ = ψ) :
    hp.characterContMDiffCore IB n χ ≅ hp.characterContMDiffCore IB n ψ :=
  eqToIso (congrArg (hp.characterContMDiffCore IB n) h)

theorem characterContMDiffCoreCongr_def {χ ψ : G →* 𝕜ˣ} (h : χ = ψ) :
    hp.characterContMDiffCoreCongr IB n h =
      eqToIso (congrArg (hp.characterContMDiffCore IB n) h) := (rfl)

@[simp] theorem characterContMDiffCoreCongr_refl (χ : G →* 𝕜ˣ) :
    hp.characterContMDiffCoreCongr IB n (rfl : χ = χ) = Iso.refl _ := (rfl)

/-- The $`C^n` core of the trivial character is canonically isomorphic in
{lean}`ContMDiffFiniteRankBundleCore IB n X` to the monoidal unit. -/
noncomputable def characterContMDiffCoreOneIso :
    hp.characterContMDiffCore IB n (1 : G →* 𝕜ˣ) ≅ 𝟙_ (ContMDiffFiniteRankBundleCore IB n X) :=
  ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId
    (hp.characterContMDiffCore IB n 1)
    (ContinuousLinearEquiv.refl 𝕜 (Fin 1 → 𝕜))
    fun i j x _ _ ↦ by
      rw [toCore_characterContMDiffCore, characterFiniteRankCore_coordChange,
        MonoidHom.one_apply, Units.val_one, one_smul]

@[simp] theorem characterContMDiffCoreOneIso_hom_toHom :
    (hp.characterContMDiffCoreOneIso IB n).hom.toHom =
      hp.characterFiniteRankCoreOneIso.hom :=
  (ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId_hom_toHom _ _ _).trans <|
    FiniteRankBundleCore.hom_ext fun x ↦
      (FiniteRankBundleCore.fiberMap_isoTrivialOfCoordChangeEqId_hom _ _ _ x).trans
        (hp.fiberMap_characterFiniteRankCoreOneIso_hom x).symm

@[simp] theorem characterContMDiffCoreOneIso_inv_toHom :
    (hp.characterContMDiffCoreOneIso IB n).inv.toHom =
      hp.characterFiniteRankCoreOneIso.inv :=
  (ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId_inv_toHom _ _ _).trans <|
    FiniteRankBundleCore.hom_ext fun x ↦
      (FiniteRankBundleCore.fiberMap_isoTrivialOfCoordChangeEqId_inv _ _ _ x).trans
        (hp.fiberMap_characterFiniteRankCoreOneIso_inv x).symm

/-- *Tensor multiplicativity of $`C^n` and holomorphic character line bundles.* For characters
{lean}`χ : G →* 𝕜ˣ` and {lean}`ψ : G →* 𝕜ˣ` of the deck group,
$`L_{\chi} \otimes L_{\psi} \cong L_{\chi \cdot \psi}` in
{lean}`ContMDiffFiniteRankBundleCore IB n X`. -/
noncomputable def characterContMDiffCoreMulIso (χ ψ : G →* 𝕜ˣ) :
    hp.characterContMDiffCore IB n χ ⊗ hp.characterContMDiffCore IB n ψ ≅
      hp.characterContMDiffCore IB n (χ * ψ) :=
  ContMDiffFiniteRankBundleCore.constIso
    (fun _ ↦ by simp)
    (hp.characterMulFiberEquiv χ ψ)
    fun i j x _ _ ↦ hp.characterFiniteRankCore_mul_intertwine χ ψ i j x

@[simp] theorem characterContMDiffCoreMulIso_hom_toHom (χ ψ : G →* 𝕜ˣ) :
    (hp.characterContMDiffCoreMulIso IB n χ ψ).hom.toHom =
      (hp.characterFiniteRankCoreMulIso χ ψ).hom :=
  (ContMDiffFiniteRankBundleCore.constIso_hom_toHom _ _ _).trans <|
    FiniteRankBundleCore.hom_ext fun x ↦
      (FiniteRankBundleCore.fiberMap_constIso_hom _ _ _ x).trans
        (hp.fiberMap_characterFiniteRankCoreMulIso_hom χ ψ x).symm

@[simp] theorem characterContMDiffCoreMulIso_inv_toHom (χ ψ : G →* 𝕜ˣ) :
    (hp.characterContMDiffCoreMulIso IB n χ ψ).inv.toHom =
      (hp.characterFiniteRankCoreMulIso χ ψ).inv :=
  (ContMDiffFiniteRankBundleCore.constIso_inv_toHom _ _ _).trans <|
    FiniteRankBundleCore.hom_ext fun x ↦
      (FiniteRankBundleCore.fiberMap_constIso_inv _ _ _ x).trans
        (hp.fiberMap_characterFiniteRankCoreMulIso_inv χ ψ x).symm

/-- *Tensor powers of a $`C^n` character line bundle.* For every $`m : \mathbb{N}`, the {lean}`m`-th
tensor power of {lean}`hp.characterContMDiffCore IB n χ` is canonically isomorphic to
{lean}`hp.characterContMDiffCore IB n (χ ^ m)`. -/
noncomputable def characterContMDiffCoreTensorPowerIso (χ : G →* 𝕜ˣ) :
    ∀ m : ℕ, tensorPow (hp.characterContMDiffCore IB n χ) m ≅
      hp.characterContMDiffCore IB n (χ ^ m)
  | 0 => (hp.characterContMDiffCoreOneIso IB n).symm ≪≫
      hp.characterContMDiffCoreCongr IB n (pow_zero χ).symm
  | m + 1 => (Iso.refl (hp.characterContMDiffCore IB n χ) ⊗ᵢ
        characterContMDiffCoreTensorPowerIso χ m) ≪≫
      hp.characterContMDiffCoreMulIso IB n χ (χ ^ m) ≪≫
      hp.characterContMDiffCoreCongr IB n (pow_succ' χ m).symm

@[simp] theorem characterContMDiffCoreTensorPowerIso_zero (χ : G →* 𝕜ˣ) :
    hp.characterContMDiffCoreTensorPowerIso IB n χ 0 =
      (hp.characterContMDiffCoreOneIso IB n).symm ≪≫
        hp.characterContMDiffCoreCongr IB n (pow_zero χ).symm := (rfl)

theorem characterContMDiffCoreTensorPowerIso_succ (χ : G →* 𝕜ˣ) (m : ℕ) :
    hp.characterContMDiffCoreTensorPowerIso IB n χ (m + 1) =
      (Iso.refl (hp.characterContMDiffCore IB n χ) ⊗ᵢ
        hp.characterContMDiffCoreTensorPowerIso IB n χ m) ≪≫
        hp.characterContMDiffCoreMulIso IB n χ (χ ^ m) ≪≫
        hp.characterContMDiffCoreCongr IB n (pow_succ' χ m).symm := (rfl)

/-- For every character {lean}`χ : G →* 𝕜ˣ`, the {lean}`orderOf χ`-th tensor power of $`L_{\chi}` is
canonically isomorphic in {lean}`ContMDiffFiniteRankBundleCore IB n X` to the trivial line bundle
{lean}`𝟙_ (ContMDiffFiniteRankBundleCore IB n X)`. -/
noncomputable def characterContMDiffCoreTensorPowerOrderOfIsoUnit (χ : G →* 𝕜ˣ) :
    tensorPow (hp.characterContMDiffCore IB n χ) (orderOf χ) ≅
      𝟙_ (ContMDiffFiniteRankBundleCore IB n X) :=
  hp.characterContMDiffCoreTensorPowerIso IB n χ (orderOf χ) ≪≫
    hp.characterContMDiffCoreCongr IB n (pow_orderOf_eq_one χ) ≪≫
    hp.characterContMDiffCoreOneIso IB n

theorem characterContMDiffCoreTensorPowerOrderOfIsoUnit_def (χ : G →* 𝕜ˣ) :
    hp.characterContMDiffCoreTensorPowerOrderOfIsoUnit IB n χ =
      hp.characterContMDiffCoreTensorPowerIso IB n χ (orderOf χ) ≪≫
        hp.characterContMDiffCoreCongr IB n (pow_orderOf_eq_one χ) ≪≫
        hp.characterContMDiffCoreOneIso IB n := (rfl)

/-- The {lean}`Nat.card G`-th tensor power of $`L_{\chi}` is canonically isomorphic in
{lean}`ContMDiffFiniteRankBundleCore IB n X` to the trivial line bundle
{lean}`𝟙_ (ContMDiffFiniteRankBundleCore IB n X)`. -/
noncomputable def characterContMDiffCoreTensorPowerNatCardIsoUnit (χ : G →* 𝕜ˣ) :
    tensorPow (hp.characterContMDiffCore IB n χ) (Nat.card G) ≅
      𝟙_ (ContMDiffFiniteRankBundleCore IB n X) :=
  hp.characterContMDiffCoreTensorPowerIso IB n χ (Nat.card G) ≪≫
    hp.characterContMDiffCoreCongr IB n χ.pow_natCard_eq_one ≪≫
    hp.characterContMDiffCoreOneIso IB n

theorem characterContMDiffCoreTensorPowerNatCardIsoUnit_def (χ : G →* 𝕜ˣ) :
    hp.characterContMDiffCoreTensorPowerNatCardIsoUnit IB n χ =
      hp.characterContMDiffCoreTensorPowerIso IB n χ (Nat.card G) ≪≫
        hp.characterContMDiffCoreCongr IB n χ.pow_natCard_eq_one ≪≫
        hp.characterContMDiffCoreOneIso IB n := (rfl)

/-- *The character homomorphism into the $`C^n` Picard group.* Sends a character $`\chi`, a monoid
homomorphism from $`G` to $`\mathbb{k}^{\times}` of the deck group to the isomorphism class of
{lean}`hp.characterContMDiffCore IB n` at $`\chi` in {lean}`ContMDiffPicardGroup IB n X`. Over
$`\mathcal{I}(\mathbb{C}, EB)` with
$`n = \infty`, this lands in the holomorphic Picard group of {lean}`X`. -/
noncomputable def characterPicardHom : (G →* 𝕜ˣ) →* ContMDiffPicardGroup IB n X where
  toFun χ := ContMDiffPicardGroup.mkOfTensorIsoUnit
    (hp.characterContMDiffCoreMulIso IB n χ χ⁻¹ ≪≫
      hp.characterContMDiffCoreCongr IB n (mul_inv_cancel χ) ≪≫
      hp.characterContMDiffCoreOneIso IB n)
  map_one' := Units.ext <| by
    rw [ContMDiffPicardGroup.val_mkOfTensorIsoUnit, Units.val_one, Skeleton.one_eq]
    exact Quotient.sound ⟨hp.characterContMDiffCoreOneIso IB n⟩
  map_mul' χ ψ := Units.ext <| by
    rw [Units.val_mul, ContMDiffPicardGroup.val_mkOfTensorIsoUnit,
      ContMDiffPicardGroup.val_mkOfTensorIsoUnit, ContMDiffPicardGroup.val_mkOfTensorIsoUnit,
      ← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨(hp.characterContMDiffCoreMulIso IB n χ ψ).symm⟩

@[simp] theorem val_characterPicardHom_apply (χ : G →* 𝕜ˣ) :
    (hp.characterPicardHom IB n χ : Skeleton (ContMDiffFiniteRankBundleCore IB n X)) =
      toSkeleton (hp.characterContMDiffCore IB n χ) :=
  ContMDiffPicardGroup.val_mkOfTensorIsoUnit _

/-- The character class $`[L_{\chi}]` is trivial in {lean}`ContMDiffPicardGroup IB n X` if and only
if {lean}`hp.characterContMDiffCore IB n χ` is isomorphic to
{lean}`𝟙_ (ContMDiffFiniteRankBundleCore IB n X)` in {lean}`ContMDiffFiniteRankBundleCore IB n X`.
-/
theorem characterPicardHom_eq_one_iff_nonempty_iso (χ : G →* 𝕜ˣ) :
    hp.characterPicardHom IB n χ = 1 ↔
      Nonempty (hp.characterContMDiffCore IB n χ ≅ 𝟙_ (ContMDiffFiniteRankBundleCore IB n X)) :=
  ContMDiffPicardGroup.mkOfTensorIsoUnit_eq_one_iff _

/-- The {lean}`m`-th power $`[L_{\chi}]^m` is trivial in {lean}`ContMDiffPicardGroup IB n X` if and
only if the {lean}`m`-th tensor power {lean}`tensorPow (hp.characterContMDiffCore IB n χ) m` is
isomorphic to {lean}`𝟙_ (ContMDiffFiniteRankBundleCore IB n X)` in
{lean}`ContMDiffFiniteRankBundleCore IB n X`. -/
theorem characterPicardHom_pow_eq_one_iff_nonempty_iso (χ : G →* 𝕜ˣ) (m : ℕ) :
    hp.characterPicardHom IB n χ ^ m = 1 ↔
      Nonempty (tensorPow (hp.characterContMDiffCore IB n χ) m ≅
        𝟙_ (ContMDiffFiniteRankBundleCore IB n X)) :=
  ContMDiffPicardGroup.pow_mkOfTensorIsoUnit_eq_one_iff _ m

/-- *Tensor-order divisibility.* The order of $`[L_{\chi}]` in {lean}`ContMDiffPicardGroup IB n X`
divides the order of the character {lean}`χ`. -/
theorem orderOf_characterPicardHom_dvd (χ : G →* 𝕜ˣ) :
    orderOf (hp.characterPicardHom IB n χ) ∣ orderOf χ :=
  orderOf_map_dvd (hp.characterPicardHom IB n) χ

/-- The order of $`[L_{\chi}]` in {lean}`ContMDiffPicardGroup IB n X` divides {lean}`Nat.card G`. -/
theorem orderOf_characterPicardHom_dvd_natCard (χ : G →* 𝕜ˣ) :
    orderOf (hp.characterPicardHom IB n χ) ∣ Nat.card G :=
  orderOf_dvd_of_pow_eq_one <| by rw [← map_pow, MonoidHom.pow_natCard_eq_one, map_one]

/-- If {lean}`hp.characterPicardHom IB n` is injective, $`[L_{\chi}]` has the exact order of
{lean}`χ` in {lean}`ContMDiffPicardGroup IB n X`. -/
theorem orderOf_characterPicardHom_eq_of_injective
    (hinj : Function.Injective (hp.characterPicardHom IB n)) (χ : G →* 𝕜ˣ) :
    orderOf (hp.characterPicardHom IB n χ) = orderOf χ :=
  orderOf_injective (hp.characterPicardHom IB n) hinj χ

end General

/-! ### Triviality and exact order via equivariant functions upstairs -/

section Equivariant

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}
  {E X G : Type*} [TopologicalSpace E] [ChartedSpace HM E] [TopologicalSpace X]
  [ChartedSpace HB X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  (hpd : IsLocalDiffeomorph I IB n p)
include hpd

/-- If {lean}`p` is a $`C^n` local diffeomorphism, $`[L_{\chi}] = 1` in
{lean}`ContMDiffPicardGroup IB n X` if and only if there is a nowhere-vanishing $`C^n` function
$`f : E \to \mathbb{k}` with $`f(g \cdot y) = \chi(g) \cdot f(y)`. -/
theorem characterPicardHom_eq_one_iff (χ : G →* 𝕜ˣ) :
    hp.characterPicardHom IB n χ = 1 ↔
      ∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
        ∀ (g : G) (y : E), f (g • y) = χ g * f y := by
  rw [hp.characterPicardHom_eq_one_iff_nonempty_iso,
    (hp.characterContMDiffCore IB n χ).nonempty_iso_tensorUnit_iff_exists_section_ne_zero
      (hp.rank_characterContMDiffCore IB n χ),
    toCore_characterContMDiffCore, hp.exists_section_ne_zero_characterFiniteRankCore_iff IB n χ,
    characterCore_def]
  set ρ := (Units.map (algebraMap 𝕜 (𝕜 →L[𝕜] 𝕜)).toMonoidHom).comp χ
  constructor
  · rintro ⟨σ, hσ, hσ₀⟩
    refine ⟨hp.associatedSectionEquiv ρ σ,
      (hp.contMDiff_section_associatedCore_iff ρ hpd le_rfl).1 hσ, fun y ↦ ?_, fun g y ↦ ?_⟩
    · rw [Ne, associatedSectionEquiv_apply_eq_zero_iff]
      exact hσ₀ _
    · simpa [ρ, ContinuousLinearMap.algebraMap_apply, smul_eq_mul] using
        (hp.associatedSectionEquiv ρ σ).property g y
  · rintro ⟨f, hf, hf₀, hfG⟩
    have hfG' : ∀ (g : G) (y : E), f (g • y) = (ρ g : 𝕜 →L[𝕜] 𝕜) (f y) := fun g y ↦ by
      simpa [ρ, ContinuousLinearMap.algebraMap_apply, smul_eq_mul] using hfG g y
    set σ := (hp.associatedSectionEquiv ρ).symm ⟨f, hfG'⟩
    have hσ : (hp.associatedSectionEquiv ρ σ : E → 𝕜) = f := by
      simp only [σ, Equiv.apply_symm_apply]
    refine ⟨σ, (hp.contMDiff_section_associatedCore_iff ρ hpd le_rfl).2 (hσ ▸ hf), fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hp.surjective x
    rw [Ne, ← associatedSectionEquiv_apply_eq_zero_iff, hσ]
    exact hf₀ y

/-- If {lean}`p` is a $`C^n` local diffeomorphism, $`[L_{\chi}]^m = 1` in
{lean}`ContMDiffPicardGroup IB n X` if and only if there is a nowhere-vanishing $`C^n` function
$`f : E \to \mathbb{k}` with $`f(g \cdot y) = (\chi^m)(g) \cdot f(y)`. -/
theorem characterPicardHom_pow_eq_one_iff (χ : G →* 𝕜ˣ) (m : ℕ) :
    hp.characterPicardHom IB n χ ^ m = 1 ↔
      ∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
        ∀ (g : G) (y : E), f (g • y) = (χ ^ m) g * f y := by
  rw [← map_pow, hp.characterPicardHom_eq_one_iff hpd (χ ^ m)]

/-- If {lean}`p` is a $`C^n` local diffeomorphism, $`L_{\chi}^{\otimes m} \cong \mathbb{1}` in
{lean}`ContMDiffFiniteRankBundleCore IB n X` if and only if there is a nowhere-vanishing $`C^n`
function $`f : E \to \mathbb{k}` with $`f(g \cdot y) = (\chi^m)(g) \cdot f(y)`. -/
theorem nonempty_characterContMDiffCore_tensorPower_iso_unit_iff (χ : G →* 𝕜ˣ) (m : ℕ) :
    Nonempty (tensorPow (hp.characterContMDiffCore IB n χ) m ≅
        𝟙_ (ContMDiffFiniteRankBundleCore IB n X)) ↔
      ∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
        ∀ (g : G) (y : E), f (g • y) = (χ ^ m) g * f y :=
  (hp.characterPicardHom_pow_eq_one_iff_nonempty_iso IB n χ m).symm.trans
    (hp.characterPicardHom_pow_eq_one_iff hpd χ m)

/-- Characterization of injectivity of {lean}`hp.characterPicardHom IB n` via equivariant $`C^n`
functions on the covering space {lean}`E`. -/
theorem characterPicardHom_injective_iff :
    Function.Injective (hp.characterPicardHom IB n) ↔
      ∀ χ : G →* 𝕜ˣ,
        (∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
          ∀ (g : G) (y : E), f (g • y) = χ g * f y) → χ = 1 := by
  rw [injective_iff_map_eq_one]
  exact forall_congr' fun χ ↦ imp_congr_left (hp.characterPicardHom_eq_one_iff hpd χ)

/-- *Exact-order characterization in the $`C^n` and holomorphic Picard group.* For any character
{lean}`χ : G →* 𝕜ˣ` (torsion or infinite-order), $`[L_{\chi}]` has the exact order of {lean}`χ` in
{lean}`ContMDiffPicardGroup IB n X` if and only if every $`m : \mathbb{N}` admitting a
nowhere-vanishing $`\chi^m`-equivariant $`C^n` function on {lean}`E` satisfies $`\chi^m = 1`. -/
theorem orderOf_characterPicardHom_eq_iff (χ : G →* 𝕜ˣ) :
    orderOf (hp.characterPicardHom IB n χ) = orderOf χ ↔
      ∀ m : ℕ,
        (∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
          ∀ (g : G) (y : E), f (g • y) = (χ ^ m) g * f y) → χ ^ m = 1 := by
  rw [orderOf_eq_orderOf_iff]
  refine forall_congr' fun m ↦ ?_
  rw [← hp.characterPicardHom_pow_eq_one_iff hpd χ m]
  exact ⟨Iff.mp, fun h ↦ ⟨h, fun hm ↦ by rw [← map_pow, hm, map_one]⟩⟩

/-- *Exact-order characterization for torsion characters.* For a finite-order character
{lean}`χ : G →* 𝕜ˣ`, $`[L_{\chi}]` has exact order {lean}`orderOf χ` in
{lean}`ContMDiffPicardGroup IB n X` if and only if no positive $`m < \operatorname{orderOf}(\chi)`
admits a nowhere-vanishing $`\chi^m`-equivariant $`C^n` function on {lean}`E`. -/
theorem orderOf_characterPicardHom_eq_iff_forall_lt (χ : G →* 𝕜ˣ) (hχ : IsOfFinOrder χ) :
    orderOf (hp.characterPicardHom IB n χ) = orderOf χ ↔
      ∀ m : ℕ, 0 < m → m < orderOf χ →
        ¬∃ f : E → 𝕜, ContMDiff I 𝓘(𝕜) n f ∧ (∀ y, f y ≠ 0) ∧
          ∀ (g : G) (y : E), f (g • y) = (χ ^ m) g * f y := by
  rw [orderOf_eq_iff (orderOf_pos_iff.mpr hχ)]
  have hpow : hp.characterPicardHom IB n χ ^ orderOf χ = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  refine ⟨fun h m hm0 hmlt ↦ ?_, fun h ↦ ⟨hpow, fun m hmlt hm0 ↦ ?_⟩⟩
  · rw [← hp.characterPicardHom_pow_eq_one_iff hpd χ m]; exact h.2 m hmlt hm0
  · rw [ne_eq, hp.characterPicardHom_pow_eq_one_iff hpd χ m]; exact h m hm0 hmlt

end Equivariant

/-! ### Global trivialization characterization over a complete scalar field -/

section Complete

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}
  {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [ChartedSpace HB X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)

@[simp] theorem ofRankOne_characterContMDiffCore (χ : G →* 𝕜ˣ) :
    ContMDiffPicardGroup.ofRankOne (hp.characterContMDiffCore IB n χ)
      (hp.rank_characterContMDiffCore IB n χ) = hp.characterPicardHom IB n χ :=
  Units.ext <| by rw [ContMDiffPicardGroup.val_ofRankOne, val_characterPicardHom_apply]

/-- Over a complete scalar field, $`[L_{\chi}] = 1` in {lean}`ContMDiffPicardGroup IB n X` if and
only if {lean}`hp.characterCore χ` admits a global linear trivialization in its maximal $`C^n`
atlas. -/
theorem characterPicardHom_eq_one_iff_exists_trivialization_baseSet_eq_univ (χ : G →* 𝕜ˣ) :
    hp.characterPicardHom IB n χ = 1 ↔
      ∃ (e : Trivialization 𝕜 (π 𝕜 (hp.characterCore χ).Fiber)) (_ : e.IsLinear 𝕜),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X 𝕜 IB n).maximalAtlas
          (TotalSpace 𝕜 (hp.characterCore χ).Fiber) ∧ e.baseSet = univ := by
  rw [hp.characterPicardHom_eq_one_iff_nonempty_iso,
    (hp.characterContMDiffCore IB n χ).nonempty_iso_tensorUnit_iff_exists_section_ne_zero
      (hp.rank_characterContMDiffCore IB n χ),
    toCore_characterContMDiffCore, hp.exists_section_ne_zero_characterFiniteRankCore_iff IB n χ,
    ContMDiffVectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_ne_zero
      (finrank_self 𝕜)]

end Complete

/-! ### Compact connected complex coverings -/

section ComplexCompact

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℂ EM HM} [I.Boundaryless]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℂ EB HB} {n : ℕ∞ω}
  {E X G : Type*} [TopologicalSpace E] [ChartedSpace HM E] [IsManifold I 1 E]
  [TopologicalSpace X] [ChartedSpace HB X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  (hpd : MDifferentiable I IB p) (hn : n ≠ 0)
include hpd hn

/-- *Injectivity of the character homomorphism on compact connected complex coverings.* When
{lean}`E` is a compact connected boundaryless complex manifold ({lean}`I.Boundaryless` and
{lean}`IsManifold I 1 E`), {lean}`p` is differentiable, and $`n \ne 0` (in particular $`n = \infty`,
the holomorphic Picard group), {lean}`(G →* ℂˣ) →* ContMDiffPicardGroup IB n X` is injective. -/
theorem characterPicardHom_injective [CompactSpace E] [ConnectedSpace E] :
    Function.Injective (hp.characterPicardHom IB n) :=
  (injective_iff_map_eq_one _).mpr fun χ hχ ↦
    (hp.exists_trivialization_baseSet_eq_univ_characterCore_iff_eq_one hpd hn χ).mp
      ((hp.characterPicardHom_eq_one_iff_exists_trivialization_baseSet_eq_univ χ).mp hχ)

/-- *Exact Picard order on compact connected complex coverings.* When {lean}`E` is a compact
connected boundaryless complex manifold ({lean}`I.Boundaryless` and {lean}`IsManifold I 1 E`),
{lean}`p` is differentiable, and $`n \ne 0` (in particular $`n = \infty`), $`[L_{\chi}]` has exact
order {lean}`orderOf χ` in {lean}`ContMDiffPicardGroup IB n X`. -/
theorem orderOf_characterPicardHom_eq [CompactSpace E] [ConnectedSpace E] (χ : G →* ℂˣ) :
    orderOf (hp.characterPicardHom IB n χ) = orderOf χ :=
  hp.orderOf_characterPicardHom_eq_of_injective IB n (hp.characterPicardHom_injective hpd hn) χ

/-- *Injectivity of the character homomorphism for finite coverings of compact bases.* If {lean}`E`
is a connected boundaryless complex manifold ({lean}`I.Boundaryless` and {lean}`IsManifold I 1 E`),
{lean}`p` is differentiable, {lean}`X` is compact, {lean}`G` is finite, and $`n \ne 0`, then
{lean}`hp.characterPicardHom IB n : (G →* ℂˣ) →* ContMDiffPicardGroup IB n X` is injective. -/
theorem characterPicardHom_injective_of_compactSpace_base [CompactSpace X] [ConnectedSpace E]
    [Finite G] : Function.Injective (hp.characterPicardHom IB n) :=
  have := hp.compactSpace
  hp.characterPicardHom_injective hpd hn

/-- *Exact Picard order for finite coverings of compact bases.* If {lean}`E` is a connected
boundaryless complex manifold ({lean}`I.Boundaryless` and {lean}`IsManifold I 1 E`), {lean}`p` is
differentiable, {lean}`X` is compact, {lean}`G` is finite, and $`n \ne 0`, then $`[L_{\chi}]` has
exact order {lean}`orderOf χ` in {lean}`ContMDiffPicardGroup IB n X`. -/
theorem orderOf_characterPicardHom_eq_of_compactSpace_base [CompactSpace X] [ConnectedSpace E]
    [Finite G] (χ : G →* ℂˣ) :
    orderOf (hp.characterPicardHom IB n χ) = orderOf χ :=
  have := hp.compactSpace
  hp.orderOf_characterPicardHom_eq hpd hn χ

end ComplexCompact

end IsQuotientCoveringMap
