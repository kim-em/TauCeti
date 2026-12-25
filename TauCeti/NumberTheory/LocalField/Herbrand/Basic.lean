/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationGroup
public import TauCeti.RingTheory.LocalRing.Herbrand.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The Herbrand function and the upper numbering

Let $`L/K` be a finite Galois extension of nonarchimedean local fields, with lower ramification
groups $`G_u = G_{\lceil u\rceil}` of $`G = \operatorname{Gal}(L/K)` indexed by real $`u \ge -1`.
The *Herbrand function* is

$`\varphi_{L/K}(u) = \int_0^u dt / [G_0 : G_t]`,

for $`u \ge -1`. Since $`G_t` is a subgroup of $`G_0` for $`t > -1`, the integrand is
$`\#G_t / \#G_0`; it equals $`1` on $`(-1, 0]`, so $`\varphi(u) = u` for $`-1 \le u \le 0`. On each
interval $`[m, m + 1]` with $`m : \mathbb{N}` the function $`\varphi` is affine of slope
$`\#G_{m+1} / \#G_0`, which gives the finite-sum formula

$`\varphi(u) = (\#G_1 + \cdots + \#G_m + (u - m) \#G_{m+1}) / \#G_0`.

The integrand is positive and bounded below by $`1 / \#G_0`, so $`\varphi` is a strictly increasing
continuous bijection of $`[-1, \infty)` onto itself. These facts hold for every finite group acting
on a local ring, and the functions here are the Herbrand functions of $`\operatorname{Gal}(L/K)`
acting on the integer ring $`\mathcal{O}[L]`, {name}`TauCeti.IsLocalRing.herbrandFun` and
{name}`TauCeti.IsLocalRing.inverseHerbrandFun`, from which their analytic properties are drawn. This
file packages them as an order isomorphism
{forward}`TauCeti.LocalFieldsRamification.herbrandOrderIso` for $`K` and $`L` of the domain
{name}`TauCeti.LocalFieldsRamification.RamificationIndexDomain` $`= [-1, \infty)`, whose forward map
is the Herbrand function {forward}`TauCeti.LocalFieldsRamification.herbrand` for $`K` and $`L`,
and whose inverse is the inverse Herbrand function
{forward}`TauCeti.LocalFieldsRamification.inverseHerbrand` for $`K` and $`L`, usually written
$`\psi_{L/K}`. Keeping the domain in the type means that no statement concerns a value below $`-1`.

Although $`\varphi` may take non-integral values at integers, $`\psi` maps natural numbers to
natural numbers. The resulting *integral inverse Herbrand function*
{forward}`TauCeti.LocalFieldsRamification.psiNat` for $`K` and $`L`, a map
$`\mathbb{N} \to \mathbb{N}` written $`\psi\mathbb{N}_{L/K}`, is the form in which Herbrand
values serve as depths of the unit filtration, for instance when
$`N_{L/K}(U(L, \psi\mathbb{N}(i)))` is compared with $`U(K, i)`. It is characterized
arithmetically by
$`\psi\mathbb{N}(n) = m \iff \#G_1 + \cdots + \#G_m = n \cdot \#G_0`.

The *upper numbering* of the ramification groups is $`G^v = G_{\psi(v)}`, so that
$`G^{\varphi(u)} = G_u`. Its point is the compatibility with quotients, $`(G/H)^v = G^v H / H` for
$`H` normal, which the lower numbering lacks; that theorem is not proved here.

The Herbrand function and the upper numbering are defined only for Galois $`L/K`: for a
non-Galois extension the automorphism group does not carry the ramification of $`L/K`, and the
classical $`\varphi_{L/K}` is instead defined through a Galois closure.

## Main definitions

* {name}`TauCeti.LocalFieldsRamification.RamificationIndexDomain`: the interval $`[-1, \infty)`.
* {forward}`TauCeti.LocalFieldsRamification.herbrandOrderIso`: the Herbrand function as an order
  automorphism of $`[-1, \infty)`.
* {forward}`TauCeti.LocalFieldsRamification.herbrand`,
  {forward}`TauCeti.LocalFieldsRamification.inverseHerbrand`: its forward map $`\varphi_{L/K}` and
  its inverse $`\psi_{L/K}`.
* {forward}`TauCeti.LocalFieldsRamification.psiNat`: the inverse Herbrand function at natural
  numbers, $`\psi\mathbb{N}_{L/K} : \mathbb{N} \to \mathbb{N}`.
* {forward}`TauCeti.LocalFieldsRamification.upperRamificationGroup`: the upper-numbering
  ramification group $`G^v = G_{\psi(v)}`.

## Main results

* {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_eq_herbrandFun`,
  {forward}`TauCeti.LocalFieldsRamification.coe_inverseHerbrand_eq_inverseHerbrandFun` and
  {forward}`TauCeti.LocalFieldsRamification.upperRamificationGroup_eq_isLocalRing_upperRamificationGroup`:
  $`\varphi`, $`\psi` and the upper numbering are those of $`\operatorname{Gal}(L/K)` acting on
  $`\mathcal{O}[L]`.
* {forward}`TauCeti.LocalFieldsRamification.coe_herbrand`: the integral formula defining $`\varphi`.
* {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_of_mem_Icc` and
  {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_of_coe_eq_natCast`: the finite-sum formula.
* {forward}`TauCeti.LocalFieldsRamification.herbrand_of_coe_le_zero` and
  {forward}`TauCeti.LocalFieldsRamification.inverseHerbrand_of_coe_le_zero`: $`\varphi` and $`\psi`
  are the identity on $`[-1, 0]`.
* {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_pos_iff` and
  {forward}`TauCeti.LocalFieldsRamification.coe_inverseHerbrand_pos_iff`: $`\varphi` and $`\psi` are
  positive exactly at positive arguments, and
  {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_nonneg_iff` and
  {forward}`TauCeti.LocalFieldsRamification.coe_inverseHerbrand_nonneg_iff`: nonnegative exactly at
  nonnegative arguments.
* {forward}`TauCeti.LocalFieldsRamification.herbrand_inverseHerbrand` and
  {forward}`TauCeti.LocalFieldsRamification.inverseHerbrand_herbrand`: $`\varphi \circ \psi = id`
  and $`\psi \circ \varphi = id`.
* {forward}`TauCeti.LocalFieldsRamification.coe_herbrand_sub_coe_herbrand_of_forall_eq`: $`\varphi`
  is affine of slope $`\#G_b / \#G_0` on an interval $`[a, b]` where the filtration is constant.
* {forward}`TauCeti.LocalFieldsRamification.herbrand_slope_anti_adjacent`: $`\varphi` is concave.
* {forward}`TauCeti.LocalFieldsRamification.continuous_herbrand`,
  {forward}`TauCeti.LocalFieldsRamification.herbrand_strictMono` and their counterparts for $`\psi`.
* {forward}`TauCeti.LocalFieldsRamification.coe_psiNat`: $`\psi\mathbb{N}(n) = \psi(n)` for
  $`n : \mathbb{N}`, and {forward}`TauCeti.LocalFieldsRamification.psiNat_eq_iff`:
  $`\psi\mathbb{N}(n) = m \iff \#G_1 + \cdots + \#G_m = n \cdot \#G_0`.
* {forward}`TauCeti.LocalFieldsRamification.psiNat_strictMono`,
  {forward}`TauCeti.LocalFieldsRamification.self_le_psiNat`: $`\psi\mathbb{N}` is strictly
  increasing and $`n \le \psi\mathbb{N}(n)`.
* {forward}`TauCeti.LocalFieldsRamification.psiNat_le_iff_le_floor_herbrand`:
  $`\psi\mathbb{N}(n) \le i \iff n \le \lfloor\varphi(i)\rfloor`.
* {forward}`TauCeti.LocalFieldsRamification.psiNat_eq_self_iff`,
  {forward}`TauCeti.LocalFieldsRamification.psiNat_eq_add_card_mul_sub`: $`\psi\mathbb{N}(v) = v`
  exactly when $`G_v = G_0`, and $`\psi\mathbb{N}(v) = t + \#G_0 (v - t)` for $`v \ge t` when the
  filtration is constant through $`t` and trivial afterward.
* {forward}`TauCeti.LocalFieldsRamification.upperRamificationGroup_herbrand` and
  {forward}`TauCeti.LocalFieldsRamification.upperRamificationGroup_eq_of_herbrand_lt_of_le`:
  $`G^{\varphi(u)} = G_u`, and $`G^v = G_{i+1}` on $`(\varphi(i), \varphi(i + 1)]`.
* {forward}`TauCeti.LocalFieldsRamification.inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top`:
  $`\psi(u) = u` when $`G^u = \operatorname{Gal}(L/K)`.
* {forward (full := TauCeti.LocalFieldsRamification.lowerRamificationGroup_ceil_eq_top_of_upperRamificationGroup_eq_top)}`lowerRamificationGroup_ceil_eq_top_of_upperRamificationGroup_eq_top`,
  in the namespace TauCeti.LocalFieldsRamification:
  $`G_{\lceil u\rceil_+} = \operatorname{Gal}(L/K)` when $`G^u = \operatorname{Gal}(L/K)` and
  $`u \ge 0`.
* {forward}`TauCeti.LocalFieldsRamification.upperRamificationGroup_antitone`: the upper filtration
  decreases, and each $`G^v` is normal.
* {forward}`TauCeti.LocalFieldsRamification.exists_forall_upperRamificationGroup_natCast_eq_bot`:
  $`G^n = 1` for every large enough natural number $`n`.
* {forward}`TauCeti.LocalFieldsRamification.herbrand_eq_of_vle_iff`,
  {forward}`TauCeti.LocalFieldsRamification.inverseHerbrand_eq_of_vle_iff`,
  {forward}`TauCeti.LocalFieldsRamification.comap_algAutCongr_upperRamificationGroup_of_vle_iff`,
  {forward}`TauCeti.LocalFieldsRamification.map_algAutCongr_upperRamificationGroup`, and
  {forward}`TauCeti.LocalFieldsRamification.map_autCongr_upperRamificationGroup`: invariance of
  $`\varphi` and $`\psi` and transport of the upper filtration along valuation-preserving or
  base-continuous ring equivalences and $`K`-algebra equivalences.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §3.
-/

public section
noncomputable section

open MeasureTheory Set intervalIntegral ValuativeRel

namespace TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-! ### The Herbrand function and its inverse -/

/-- The *Herbrand function* $`\varphi_{L/K}(u) = \int_0^u dt / [G_0 : G_t]` of a finite Galois
extension of local fields, as an order automorphism of $`[-1, \infty)`. Its inverse is the inverse
Herbrand function $`\psi_{L/K}`. It is the Herbrand function of $`\operatorname{Gal}(L/K)` acting on
$`\mathcal{O}[L]` ({forward}`coe_herbrand_eq_herbrandFun`), and the integral formula is
{forward}`coe_herbrand`. The construction does not use {name}`IsGalois`; the hypothesis restricts
the Herbrand function to the Galois case, where it is meaningful. -/
def herbrandOrderIso [_hGal : IsGalois K L] : RamificationIndexDomain ≃o RamificationIndexDomain :=
  ((TauCeti.IsLocalRing.herbrandOrderIso (L ≃ₐ[K] L) 𝒪[L]).Ici (-1)).trans
    (Set.orderIsoOfEq _ _ (congrArg Set.Ici
      ((TauCeti.IsLocalRing.herbrandOrderIso_apply (L ≃ₐ[K] L) 𝒪[L] (-1)).trans
        (TauCeti.IsLocalRing.herbrandFun_neg_one (L ≃ₐ[K] L) 𝒪[L]))))

variable [IsGalois K L]

/-- The *Herbrand function* $`\varphi_{L/K}`, the forward map of {lean}`herbrandOrderIso K L`. -/
def herbrand (u : RamificationIndexDomain) : RamificationIndexDomain :=
  herbrandOrderIso K L u

/-- The *inverse Herbrand function* $`\psi_{L/K}`, the inverse of {lean}`herbrandOrderIso K L`. -/
def inverseHerbrand (v : RamificationIndexDomain) : RamificationIndexDomain :=
  (herbrandOrderIso K L).symm v

@[simp]
theorem herbrandOrderIso_apply (u : RamificationIndexDomain) :
    herbrandOrderIso K L u = herbrand K L u :=
  (rfl)

@[simp]
theorem herbrandOrderIso_symm_apply (v : RamificationIndexDomain) :
    (herbrandOrderIso K L).symm v = inverseHerbrand K L v :=
  (rfl)

/-- The Herbrand function of $`L/K` is the Herbrand function of $`\operatorname{Gal}(L/K)` acting on
the integer ring $`\mathcal{O}[L]`. -/
theorem coe_herbrand_eq_herbrandFun (u : RamificationIndexDomain) :
    (herbrand K L u : ℝ) = TauCeti.IsLocalRing.herbrandFun (L ≃ₐ[K] L) 𝒪[L] u :=
  TauCeti.IsLocalRing.herbrandOrderIso_apply (L ≃ₐ[K] L) 𝒪[L] u

/-- The integral formula for the Herbrand function:
$`\varphi_{L/K}(u) = \int_0^u \#G_t / \#G_0 \, dt`. For $`t > -1` the group $`G_t` is a subgroup of
$`G_0` and $`\#G_t / \#G_0 = 1 / [G_0 : G_t]`, so this holds almost everywhere on the interval of
integration. -/
theorem coe_herbrand (u : RamificationIndexDomain) :
    (herbrand K L u : ℝ) = ∫ t in (0 : ℝ)..u,
      (Nat.card (lowerRamificationGroupReal K L t) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0) := by
  simp only [coe_herbrand_eq_herbrandFun, TauCeti.IsLocalRing.herbrandFun_def,
    lowerRamificationGroupReal_eq_ramificationGroupReal, lowerRamificationGroup_def]

/-- The Herbrand function undoes its inverse: $`\varphi(\psi(v)) = v`. -/
@[simp]
theorem herbrand_inverseHerbrand (v : RamificationIndexDomain) :
    herbrand K L (inverseHerbrand K L v) = v :=
  (herbrandOrderIso K L).apply_symm_apply v

/-- The inverse Herbrand function undoes the Herbrand function: $`\psi(\varphi(u)) = u`. -/
@[simp]
theorem inverseHerbrand_herbrand (u : RamificationIndexDomain) :
    inverseHerbrand K L (herbrand K L u) = u :=
  (herbrandOrderIso K L).symm_apply_apply u

/-- The inverse Herbrand function of $`L/K` is the inverse Herbrand function of
$`\operatorname{Gal}(L/K)` acting on the integer ring $`\mathcal{O}[L]`. -/
theorem coe_inverseHerbrand_eq_inverseHerbrandFun (v : RamificationIndexDomain) :
    (inverseHerbrand K L v : ℝ) = TauCeti.IsLocalRing.inverseHerbrandFun (L ≃ₐ[K] L) 𝒪[L] v :=
  TauCeti.IsLocalRing.herbrandOrderIso_symm_apply (L ≃ₐ[K] L) 𝒪[L] v

/-- The Herbrand function is strictly increasing. -/
theorem herbrand_strictMono : StrictMono (herbrand K L) :=
  (herbrandOrderIso K L).strictMono

/-- The inverse Herbrand function is strictly increasing. -/
theorem inverseHerbrand_strictMono : StrictMono (inverseHerbrand K L) :=
  (herbrandOrderIso K L).symm.strictMono

/-- The Herbrand function is continuous. -/
@[fun_prop]
theorem continuous_herbrand : Continuous (herbrand K L) :=
  (herbrandOrderIso K L).continuous

/-- The inverse Herbrand function is continuous. -/
@[fun_prop]
theorem continuous_inverseHerbrand : Continuous (inverseHerbrand K L) :=
  (herbrandOrderIso K L).symm.continuous

/-- The Herbrand function is *concave*: its slopes over two adjacent intervals decrease. -/
theorem herbrand_slope_anti_adjacent {u v w : RamificationIndexDomain} (huv : u < v)
    (hvw : v < w) :
    ((herbrand K L w : ℝ) - herbrand K L v) / ((w : ℝ) - v) ≤
      ((herbrand K L v : ℝ) - herbrand K L u) / ((v : ℝ) - u) := by
  simp only [coe_herbrand_eq_herbrandFun]
  exact (TauCeti.IsLocalRing.concaveOn_herbrandFun (L ≃ₐ[K] L) 𝒪[L]).slope_anti_adjacent
    (mem_univ _) (mem_univ _) huv hvw

/-- The Herbrand function is the identity on $`[-1, 0]`. -/
@[simp]
theorem herbrand_of_coe_le_zero {u : RamificationIndexDomain} (hu : (u : ℝ) ≤ 0) :
    herbrand K L u = u :=
  Subtype.ext <| (coe_herbrand_eq_herbrandFun K L u).trans <|
    TauCeti.IsLocalRing.herbrandFun_eq_self_of_mem_Icc _ _ ⟨u.property, hu⟩

/-- The Herbrand function is positive exactly at positive arguments. -/
@[simp]
theorem coe_herbrand_pos_iff {u : RamificationIndexDomain} :
    0 < (herbrand K L u : ℝ) ↔ 0 < (u : ℝ) := by
  rw [coe_herbrand_eq_herbrandFun]
  exact TauCeti.IsLocalRing.herbrandFun_pos_iff _ _

/-- The Herbrand function is nonnegative exactly at nonnegative arguments. -/
@[simp]
theorem coe_herbrand_nonneg_iff {u : RamificationIndexDomain} :
    0 ≤ (herbrand K L u : ℝ) ↔ 0 ≤ (u : ℝ) := by
  rw [coe_herbrand_eq_herbrandFun]
  exact TauCeti.IsLocalRing.herbrandFun_nonneg_iff _ _

/-- On an interval $`[a, b]` over which the lower ramification filtration is constant, that is
$`G_t = G_b` for every $`a < t \le b`, the Herbrand function is affine of slope $`\#G_b / \#G_0`:
$`\varphi(b) - \varphi(a) = (b - a) \cdot \#G_b / \#G_0`. -/
theorem coe_herbrand_sub_coe_herbrand_of_forall_eq {a b : RamificationIndexDomain} (hab : a ≤ b)
    (h : ∀ t : ℝ, (a : ℝ) < t → t ≤ b →
      lowerRamificationGroupReal K L t = lowerRamificationGroupReal K L b) :
    (herbrand K L b : ℝ) - herbrand K L a =
      ((b : ℝ) - a) * (Nat.card (lowerRamificationGroupReal K L b) /
        Nat.card (lowerRamificationGroup K L 0)) := by
  rw [coe_herbrand_eq_herbrandFun, coe_herbrand_eq_herbrandFun, lowerRamificationGroup_def]
  refine TauCeti.IsLocalRing.herbrandFun_sub_herbrandFun_of_forall_eq _ _ hab fun t ht₁ ht₂ ↦ ?_
  rw [← lowerRamificationGroupReal_eq_ramificationGroupReal]
  exact h t ht₁ ht₂

/-- The Herbrand function is the identity as long as the lower ramification filtration is
constant from $`0` through {lean}`u`. For $`u \le 0` the hypothesis is vacuous and the conclusion is
{name}`herbrand_of_coe_le_zero`. -/
theorem herbrand_eq_self_of_forall_eq {u : RamificationIndexDomain}
    (h : ∀ t : ℝ, 0 < t → t ≤ u →
      lowerRamificationGroupReal K L t = lowerRamificationGroup K L 0) :
    herbrand K L u = u := by
  refine Subtype.ext <| (coe_herbrand_eq_herbrandFun K L u).trans <|
    TauCeti.IsLocalRing.herbrandFun_eq_self_of_forall_eq _ _ u.property fun t ht₀ htu ↦ ?_
  rw [← lowerRamificationGroupReal_eq_ramificationGroupReal, ← lowerRamificationGroup_def]
  exact h t ht₀ htu

/-- The inverse Herbrand function is the identity on $`[-1, 0]`. -/
@[simp]
theorem inverseHerbrand_of_coe_le_zero {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ 0) :
    inverseHerbrand K L v = v :=
  (herbrandOrderIso K L).symm_apply_eq.2 (herbrand_of_coe_le_zero K L hv).symm

/-- The inverse Herbrand function is positive exactly at positive arguments. -/
@[simp]
theorem coe_inverseHerbrand_pos_iff {v : RamificationIndexDomain} :
    0 < (inverseHerbrand K L v : ℝ) ↔ 0 < (v : ℝ) := by
  rw [coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact TauCeti.IsLocalRing.inverseHerbrandFun_pos_iff _ _

/-- The inverse Herbrand function is nonnegative exactly at nonnegative arguments. -/
@[simp]
theorem coe_inverseHerbrand_nonneg_iff {v : RamificationIndexDomain} :
    0 ≤ (inverseHerbrand K L v : ℝ) ↔ 0 ≤ (v : ℝ) := by
  rw [coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact TauCeti.IsLocalRing.inverseHerbrandFun_nonneg_iff _ _

variable {K L} in
/-- If the inverse Herbrand function sends {lean}`u` to $`-1`, then $`u = -1`. -/
theorem coe_eq_neg_one_of_inverseHerbrand_eq_neg_one {u : RamificationIndexDomain}
    (hinverse : inverseHerbrand K L u = ⟨(-1 : ℝ), le_rfl⟩) : (u : ℝ) = -1 := by
  have hinverse_neg_one :
      inverseHerbrand K L ⟨(-1 : ℝ), le_rfl⟩ = ⟨(-1 : ℝ), le_rfl⟩ :=
    inverseHerbrand_of_coe_le_zero K L (by norm_num)
  have hu_eq : u = ⟨(-1 : ℝ), le_rfl⟩ :=
    (inverseHerbrand_strictMono K L).injective <| hinverse.trans hinverse_neg_one.symm
  exact congrArg Subtype.val hu_eq

/-- The *finite-sum formula* for the Herbrand function: for $`m : \mathbb{N}` and
$`m \le u \le m + 1`, $`\varphi(u) = (\#G_1 + \cdots + \#G_m + (u - m) \#G_{m+1}) / \#G_0`. -/
theorem coe_herbrand_of_mem_Icc (m : ℕ) {u : RamificationIndexDomain} (h₁ : (m : ℝ) ≤ u)
    (h₂ : (u : ℝ) ≤ m + 1) :
    (herbrand K L u : ℝ) =
      (∑ i ∈ Finset.Icc 1 m, (Nat.card (lowerRamificationGroup K L i) : ℝ) +
        (u - m) * Nat.card (lowerRamificationGroup K L (m + 1 : ℕ))) /
        Nat.card (lowerRamificationGroup K L 0) := by
  rw [coe_herbrand_eq_herbrandFun, TauCeti.IsLocalRing.herbrandFun_of_mem_Icc _ _ m h₁ h₂]
  simp only [lowerRamificationGroup_def]

/-- The Herbrand function at a natural number {lean}`m`:
$`\varphi(m) = (\#G_1 + \cdots + \#G_m) / \#G_0`. -/
theorem coe_herbrand_of_coe_eq_natCast (m : ℕ) {u : RamificationIndexDomain} (hu : (u : ℝ) = m) :
    (herbrand K L u : ℝ) =
      (∑ i ∈ Finset.Icc 1 m, (Nat.card (lowerRamificationGroup K L i) : ℝ)) /
        Nat.card (lowerRamificationGroup K L 0) := by
  simp_rw [coe_herbrand_eq_herbrandFun, hu, lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.herbrandFun_natCast (L ≃ₐ[K] L) 𝒪[L] m

/-! ### The upper numbering -/

/-- The *upper-numbering ramification group* $`G^v = G_{\psi(v)}` of a finite Galois extension of
local fields, for $`v \ge -1`, where $`\psi = \operatorname{inverseHerbrand}(K, L)`. -/
def upperRamificationGroup (v : RamificationIndexDomain) : Subgroup (L ≃ₐ[K] L) :=
  lowerRamificationGroupReal K L (inverseHerbrand K L v)

theorem upperRamificationGroup_def (v : RamificationIndexDomain) :
    upperRamificationGroup K L v = lowerRamificationGroupReal K L (inverseHerbrand K L v) :=
  (rfl)

variable {K L} in
/-- Membership in the upper ramification groups:
$`\sigma \in G^v \leftrightarrow \sigma \in G_{\psi(v)}`. -/
@[simp]
theorem mem_upperRamificationGroup_iff {v : RamificationIndexDomain} {σ : L ≃ₐ[K] L} :
    σ ∈ upperRamificationGroup K L v ↔
      σ ∈ lowerRamificationGroupReal K L (inverseHerbrand K L v) := by
  rw [upperRamificationGroup_def]

/-- The upper ramification groups of $`L/K` are those of $`\operatorname{Gal}(L/K)` acting on the
integer ring $`\mathcal{O}[L]`. -/
theorem upperRamificationGroup_eq_isLocalRing_upperRamificationGroup
    (v : RamificationIndexDomain) :
    upperRamificationGroup K L v =
      TauCeti.IsLocalRing.upperRamificationGroup (L ≃ₐ[K] L) 𝒪[L] v := by
  rw [upperRamificationGroup_def, TauCeti.IsLocalRing.upperRamificationGroup_def,
    lowerRamificationGroupReal_eq_ramificationGroupReal, coe_inverseHerbrand_eq_inverseHerbrandFun]

/-- The upper and lower numberings are related by $`G^{\varphi(u)} = G_u`. -/
@[simp]
theorem upperRamificationGroup_herbrand (u : RamificationIndexDomain) :
    upperRamificationGroup K L (herbrand K L u) = lowerRamificationGroupReal K L u := by
  rw [upperRamificationGroup_def, inverseHerbrand_herbrand]

/-- If the upper ramification group at {lean}`u` is the whole Galois group, then the
inverse Herbrand function fixes {lean}`u`. -/
theorem inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top {u : RamificationIndexDomain}
    (hu : upperRamificationGroup K L u = ⊤) : inverseHerbrand K L u = u := by
  rw [upperRamificationGroup_def] at hu
  have htop (t : ℝ) (ht : t ≤ (inverseHerbrand K L u : ℝ)) :
      lowerRamificationGroupReal K L t = ⊤ :=
    top_le_iff.mp <| hu ▸ lowerRamificationGroupReal_antitone K L ht
  have h := herbrand_eq_self_of_forall_eq K L (u := inverseHerbrand K L u) fun t ht htu ↦ by
    rw [htop t htu, ← lowerRamificationGroupReal_intCast K L 0, Int.cast_zero,
      htop 0 (ht.le.trans htu)]
  rw [herbrand_inverseHerbrand] at h
  exact h.symm

/-- If the upper ramification group at a nonnegative index {lean}`u` is the whole Galois group, then
so is the lower ramification group at $`\lceil u\rceil_+`: the inverse Herbrand function fixes
{lean}`u`. -/
theorem lowerRamificationGroup_ceil_eq_top_of_upperRamificationGroup_eq_top
    {u : RamificationIndexDomain} (hu0 : 0 ≤ (u : ℝ)) (hu : upperRamificationGroup K L u = ⊤) :
    lowerRamificationGroup K L ⌈(u : ℝ)⌉₊ = ⊤ := by
  rw [upperRamificationGroup_def, inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top K L hu,
    lowerRamificationGroupReal_def] at hu
  rwa [Int.natCast_ceil_eq_ceil hu0]

/-- On $`[-1, 0]` the upper and lower numberings agree. -/
@[simp]
theorem upperRamificationGroup_of_coe_le_zero {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ 0) :
    upperRamificationGroup K L v = lowerRamificationGroupReal K L v := by
  rw [upperRamificationGroup_def, inverseHerbrand_of_coe_le_zero K L hv]

/-- The upper ramification filtration is decreasing. -/
theorem upperRamificationGroup_antitone : Antitone (upperRamificationGroup K L) :=
  fun _ _ h ↦ lowerRamificationGroupReal_antitone K L ((inverseHerbrand_strictMono K L).monotone h)

/-- Every upper ramification group is normal in the automorphism group. -/
instance instNormalUpperRamificationGroup (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).Normal := by
  rw [upperRamificationGroup_def]
  infer_instance

/-! ### Herbrand values at natural numbers

The Herbrand function may take non-integral values at integers, but its inverse does not: $`\psi(n)`
is a natural number for every natural number $`n`, because $`\#G_{m+1}` divides $`\#G_i` for
$`i \le m + 1`. This section packages these values as the map
{forward}`TauCeti.LocalFieldsRamification.psiNat` for $`K` and $`L`, of type
$`\mathbb{N} \to \mathbb{N}`. -/

/-- The *integral inverse Herbrand function* $`\psi\mathbb{N}_{L/K} : \mathbb{N} \to \mathbb{N}`:
the value $`\psi_{L/K}(n)` of the inverse Herbrand function at a natural number {lean}`n`, which is
itself a natural number ({forward}`coe_psiNat`). These are the unit depths at which the norm of
$`L/K` is compared with the unit filtration of {lean}`K`. -/
def psiNat (n : ℕ) : ℕ :=
  ⌊(inverseHerbrand K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ : ℝ)⌋₊

/-- {name}`psiNat` agrees with {name}`TauCeti.IsLocalRing.psiNat` on $`\mathcal{O}[L]`. -/
theorem psiNat_eq_isLocalRingPsiNat (n : ℕ) :
    psiNat K L n = TauCeti.IsLocalRing.psiNat (L ≃ₐ[K] L) 𝒪[L] n := by
  rw [psiNat, coe_inverseHerbrand_eq_inverseHerbrandFun, TauCeti.IsLocalRing.psiNat_def]

/-- The integral inverse Herbrand function computes the inverse Herbrand function:
$`\psi\mathbb{N}_{L/K}(n) = \psi_{L/K}(n)`. -/
@[simp]
theorem coe_psiNat (n : ℕ) :
    (psiNat K L n : ℝ) =
      (inverseHerbrand K L
        ⟨(n : ℝ), le_trans (by norm_num : (-1 : ℝ) ≤ 0) (Nat.cast_nonneg n)⟩ : ℝ) := by
  rw [psiNat_eq_isLocalRingPsiNat, coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact TauCeti.IsLocalRing.coe_psiNat (L ≃ₐ[K] L) 𝒪[L] n

/-- $`\psi\mathbb{N}_{L/K}(n) = m` exactly when $`\#G_1 + \cdots + \#G_m = n \cdot \#G_0`, that is
when $`\varphi_{L/K}(m) = n`. -/
theorem psiNat_eq_iff {n m : ℕ} :
    psiNat K L n = m ↔
      ∑ i ∈ Finset.Icc 1 m, Nat.card (lowerRamificationGroup K L i) =
        n * Nat.card (lowerRamificationGroup K L 0) := by
  simp_rw [psiNat_eq_isLocalRingPsiNat, lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.psiNat_eq_iff (L ≃ₐ[K] L) 𝒪[L]

/-- $`\psi\mathbb{N}_{L/K}(0) = 0`. -/
@[simp]
theorem psiNat_zero : psiNat K L 0 = 0 :=
  (psiNat_eq_iff K L).2 (by simp)

/-- The integral inverse Herbrand function is strictly increasing. -/
theorem psiNat_strictMono : StrictMono (psiNat K L) := fun _ _ h ↦ by
  simp_rw [psiNat_eq_isLocalRingPsiNat]
  exact TauCeti.IsLocalRing.psiNat_strictMono (L ≃ₐ[K] L) 𝒪[L] h

/-- $`n \le \psi\mathbb{N}_{L/K}(n)`: the inverse Herbrand function never lowers a unit depth. -/
theorem self_le_psiNat (n : ℕ) : n ≤ psiNat K L n := by
  exact (psiNat_strictMono K L).id_le n

/-- $`\psi\mathbb{N}_{L/K}(n) \le i` exactly when $`n \le \lfloor\varphi_{L/K}(i)\rfloor`: on
natural numbers the integral inverse Herbrand function is the lower adjoint of
$`i \mapsto \lfloor\varphi_{L/K}(i)\rfloor`. In particular
$`\psi\mathbb{N}_{L/K}(\lfloor\varphi_{L/K}(i)\rfloor) \le i`, which converts the Herbrand-shifted
depths $`\psi\mathbb{N}_{L/K}(n)` back into unshifted ones. -/
@[simp]
theorem psiNat_le_iff_le_floor_herbrand {n i : ℕ} :
    psiNat K L n ≤ i ↔
      n ≤ ⌊(herbrand K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩ : ℝ)⌋₊ := by
  rw [psiNat_eq_isLocalRingPsiNat,
    Nat.le_floor_iff ((coe_herbrand_nonneg_iff K L).2 (Nat.cast_nonneg i)),
    coe_herbrand_eq_herbrandFun]
  exact TauCeti.IsLocalRing.psiNat_le_iff (L ≃ₐ[K] L) 𝒪[L]

/-- $`\psi\mathbb{N}_{L/K}(v) = v` exactly when $`G_v = G_0`, that is when the lower filtration is
constant through {lean}`v`. -/
@[simp]
theorem psiNat_eq_self_iff {v : ℕ} :
    psiNat K L v = v ↔ lowerRamificationGroup K L v = lowerRamificationGroup K L 0 := by
  simp_rw [psiNat_eq_isLocalRingPsiNat, lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.psiNat_eq_self_iff (L ≃ₐ[K] L) 𝒪[L]

/-- If the lower filtration is constant through {lean}`t` and trivial after {lean}`t`, that is
$`G_t = G_0` and $`G_{t+1} = 1`, then $`\psi\mathbb{N}_{L/K}(v) = t + \#G_0 \cdot (v - t)` for every
$`v \ge t`. For a totally ramified cyclic extension of prime degree $`\mathcal{l}` with jump
{lean}`t`, this is $`\psi\mathbb{N}(v) = t + \ell (v - t)`. -/
theorem psiNat_eq_add_card_mul_sub {t v : ℕ}
    (ht : lowerRamificationGroup K L t = lowerRamificationGroup K L 0)
    (ht' : lowerRamificationGroup K L (t + 1 : ℕ) = ⊥) (hv : t ≤ v) :
    psiNat K L v = t + Nat.card (lowerRamificationGroup K L 0) * (v - t) := by
  set g₀ := Nat.card (lowerRamificationGroup K L 0)
  -- `#G_1 + ⋯ + #G_m = t #G_0 + (m - t)` for `m ≥ t`.
  have hsum : ∀ m, t ≤ m →
      ∑ i ∈ Finset.Icc 1 m, Nat.card (lowerRamificationGroup K L i) = t * g₀ + (m - t) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [(psiNat_eq_iff K L).1 ((psiNat_eq_self_iff K L).2 ht), Nat.sub_self, add_zero]
    | succ m hm ih =>
      have hbot : lowerRamificationGroup K L (m + 1 : ℕ) = ⊥ := le_bot_iff.1 <|
        (lowerRamificationGroup_antitone K L (by push_cast; omega)).trans ht'.le
      rw [Finset.sum_Icc_succ_top (by omega), ih, hbot, Subgroup.card_bot]
      omega
  refine (psiNat_eq_iff K L).2 ((hsum _ (by omega)).trans ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  simp only [Nat.add_sub_cancel_left]
  ring

/-- At a natural number {lean}`n`, the upper ramification group is the lower ramification group at
the natural number $`\psi\mathbb{N}_{L/K}(n)`: $`G^n = G_{\psi(n)}`. -/
@[simp]
theorem upperRamificationGroup_natCast (n : ℕ) :
    upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ =
      lowerRamificationGroup K L (psiNat K L n) := by
  rw [upperRamificationGroup_def, ← coe_psiNat, ← Int.cast_natCast,
    lowerRamificationGroupReal_intCast]

/-- For $`v \in (\varphi_{L/K}(i), \varphi_{L/K}(i + 1)]` ($`i : \mathbb{N}`), the upper
ramification group $`G^v` equals the lower ramification group $`G_{i + 1}`. -/
theorem upperRamificationGroup_eq_of_herbrand_lt_of_le {i : ℕ}
    {v : RamificationIndexDomain}
    (hv₁ : herbrand K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩ < v)
    (hv₂ : v ≤ herbrand K L ⟨((i + 1 : ℕ) : ℝ),
      Nat.cast_mem_ramificationIndexDomain (i + 1)⟩) :
    upperRamificationGroup K L v = lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ) := by
  rw [← Subtype.coe_lt_coe, coe_herbrand_eq_herbrandFun] at hv₁
  rw [← Subtype.coe_le_coe, coe_herbrand_eq_herbrandFun] at hv₂
  rw [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup, lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.upperRamificationGroup_eq_of_herbrandFun_lt_of_le _ _
    (by push_cast; simpa using hv₁) (by exact_mod_cast hv₂)

/-- The upper ramification filtration of a finite Galois extension of local fields is trivial at
every large enough natural index. -/
theorem exists_forall_upperRamificationGroup_natCast_eq_bot :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [upperRamificationGroup_natCast]
  exact hN _ (hn.trans (self_le_psiNat K L n))

/-! ### Transport along ring and algebra equivalences -/

section Transport

section RingEquiv

variable {K L} {K' L' : Type*}
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L'] [IsGalois K' L']

/-- *Invariance of the Herbrand function under a valuation-preserving ring isomorphism.* -/
theorem herbrand_eq_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (u : RamificationIndexDomain) :
    herbrand K L u = herbrand K' L' u := by
  refine Subtype.ext ?_
  rw [coe_herbrand_eq_herbrandFun, coe_herbrand_eq_herbrandFun]
  exact TauCeti.IsLocalRing.herbrandFun_eq_of_ramificationGroup_eq_comap
    (φ := (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')))
    (e.algAutCongr eL heL).bijective
    (fun i ↦ by
      simpa only [lowerRamificationGroup_def] using
        (comap_algAutCongr_lowerRamificationGroup_of_vle_iff e he eL heL i).symm) u

/-- *Invariance of the inverse Herbrand function under a valuation-preserving ring
isomorphism.* -/
theorem inverseHerbrand_eq_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    inverseHerbrand K L v = inverseHerbrand K' L' v := by
  refine Subtype.ext ?_
  rw [coe_inverseHerbrand_eq_inverseHerbrandFun, coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact TauCeti.IsLocalRing.inverseHerbrandFun_eq_of_ramificationGroup_eq_comap
    (φ := (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')))
    (e.algAutCongr eL heL).bijective
    (fun i ↦ by
      simpa only [lowerRamificationGroup_def] using
        (comap_algAutCongr_lowerRamificationGroup_of_vle_iff e he eL heL i).symm) v

/-- *Transport of upper ramification groups along a valuation-preserving ring isomorphism.* -/
theorem comap_algAutCongr_upperRamificationGroup_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    (upperRamificationGroup K' L' v).comap (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K L v := by
  rw [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup,
    upperRamificationGroup_eq_isLocalRing_upperRamificationGroup]
  exact (TauCeti.IsLocalRing.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap
    (φ := (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')))
    (e.algAutCongr eL heL).bijective
    (fun i ↦ by
      simpa only [lowerRamificationGroup_def] using
        (comap_algAutCongr_lowerRamificationGroup_of_vle_iff e he eL heL i).symm) v).symm

/-- Image form of {name}`comap_algAutCongr_upperRamificationGroup_of_vle_iff`. -/
theorem map_algAutCongr_upperRamificationGroup_of_vle_iff
    (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).map (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K' L' v := by
  rw [← comap_algAutCongr_upperRamificationGroup_of_vle_iff e he eL heL v,
    Subgroup.map_comap_eq_self_of_surjective (e.algAutCongr eL heL).surjective]

/-- *Invariance of the Herbrand function under a base-continuous ring isomorphism.* -/
theorem herbrand_eq_of_ringEquiv (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (u : RamificationIndexDomain) :
    herbrand K L u = herbrand K' L' u :=
  herbrand_eq_of_vle_iff e (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL u

/-- *Invariance of the inverse Herbrand function under a base-continuous ring isomorphism.* -/
theorem inverseHerbrand_eq_of_ringEquiv (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    inverseHerbrand K L v = inverseHerbrand K' L' v :=
  inverseHerbrand_eq_of_vle_iff e (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL v

/-- *Transport of upper ramification groups along a base-continuous ring isomorphism.* -/
theorem comap_algAutCongr_upperRamificationGroup (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    (upperRamificationGroup K' L' v).comap (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K L v :=
  comap_algAutCongr_upperRamificationGroup_of_vle_iff e
    (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL v

/-- Image form of {name}`comap_algAutCongr_upperRamificationGroup`. -/
theorem map_algAutCongr_upperRamificationGroup (e : K ≃+* K') (he : Continuous e)
    (eL : L ≃+* L') (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).map (e.algAutCongr eL heL : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K' L' v :=
  map_algAutCongr_upperRamificationGroup_of_vle_iff e
    (e.toRingHom.map_vle_map_iff_of_continuous he) eL heL v

end RingEquiv

section AlgEquiv

variable {K L} {L' : Type*}
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K L'] [ValuativeExtension K L'] [Module.Finite K L'] [IsGalois K L']

/-- *Invariance of the Herbrand function along a {lean}`K`-algebra isomorphism
{lean}`φ : L ≃ₐ[K] L'`.* -/
theorem herbrand_eq_of_algEquiv (φ : L ≃ₐ[K] L') (u : RamificationIndexDomain) :
    herbrand K L u = herbrand K L' u :=
  herbrand_eq_of_ringEquiv (RingEquiv.refl K) continuous_id (φ : L ≃+* L') φ.commutes u

/-- *Invariance of the inverse Herbrand function along a {lean}`K`-algebra isomorphism
{lean}`φ : L ≃ₐ[K] L'`.* -/
theorem inverseHerbrand_eq_of_algEquiv (φ : L ≃ₐ[K] L') (v : RamificationIndexDomain) :
    inverseHerbrand K L v = inverseHerbrand K L' v :=
  inverseHerbrand_eq_of_ringEquiv (RingEquiv.refl K) continuous_id (φ : L ≃+* L') φ.commutes v

/-- *Transport of upper ramification groups along a {lean}`K`-algebra isomorphism
{lean}`φ : L ≃ₐ[K] L'`.* -/
theorem comap_autCongr_upperRamificationGroup (φ : L ≃ₐ[K] L') (v : RamificationIndexDomain) :
    (upperRamificationGroup K L' v).comap (AlgEquiv.autCongr φ : (L ≃ₐ[K] L) →* (L' ≃ₐ[K] L')) =
      upperRamificationGroup K L v := by
  rw [← RingEquiv.algAutCongr_refl_toRingEquiv φ φ.commutes]
  exact comap_algAutCongr_upperRamificationGroup (RingEquiv.refl K) continuous_id
    (φ : L ≃+* L') φ.commutes v

/-- Image form of {name}`comap_autCongr_upperRamificationGroup`. -/
theorem map_autCongr_upperRamificationGroup (φ : L ≃ₐ[K] L') (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).map (AlgEquiv.autCongr φ : (L ≃ₐ[K] L) →* (L' ≃ₐ[K] L')) =
      upperRamificationGroup K L' v := by
  rw [← comap_autCongr_upperRamificationGroup φ v,
    Subgroup.map_comap_eq_self_of_surjective (AlgEquiv.autCongr φ).surjective]

end AlgEquiv

end Transport

section IntegralClosure

open TauCeti.IsLocalRing in
/-- For a tower $`K_0 \subseteq K \subseteq L` of nonarchimedean local fields, {lean}`herbrand K L`
agrees with {name}`TauCeti.IsLocalRing.herbrandFun` on {lean}`integralClosure 𝒪[K₀] L`. -/
theorem coe_herbrand_eq_herbrandFun_integralClosure (K₀ K L : Type*)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [ValuativeExtension K₀ L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] [Algebra.IsAlgebraic K₀ L]
    [IsScalarTower 𝒪[K₀] K L] [IsLocalRing (integralClosure 𝒪[K₀] L)]
    (u : RamificationIndexDomain) :
    (herbrand K L u : ℝ) = herbrandFun (L ≃ₐ[K] L) (integralClosure 𝒪[K₀] L) u := by
  rw [coe_herbrand_eq_herbrandFun]
  exact herbrandFun_eq_of_ramificationGroup_eq_comap (φ := MonoidHom.id (L ≃ₐ[K] L))
    Function.bijective_id (fun i ↦ by simpa only [Subgroup.comap_id] using
      ramificationGroup_integerRing_eq_integralClosure K₀ K L i) u

open TauCeti.IsLocalRing in
/-- For a tower $`K_0 \subseteq K \subseteq L` of nonarchimedean local fields,
{lean}`inverseHerbrand K L` agrees with {name}`TauCeti.IsLocalRing.inverseHerbrandFun` on
{lean}`integralClosure 𝒪[K₀] L`. -/
theorem coe_inverseHerbrand_eq_inverseHerbrandFun_integralClosure (K₀ K L : Type*)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [ValuativeExtension K₀ L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] [Algebra.IsAlgebraic K₀ L]
    [IsScalarTower 𝒪[K₀] K L] [IsLocalRing (integralClosure 𝒪[K₀] L)]
    (v : RamificationIndexDomain) :
    (inverseHerbrand K L v : ℝ) =
      inverseHerbrandFun (L ≃ₐ[K] L) (integralClosure 𝒪[K₀] L) v := by
  rw [coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact inverseHerbrandFun_eq_of_ramificationGroup_eq_comap (φ := MonoidHom.id (L ≃ₐ[K] L))
    Function.bijective_id (fun i ↦ by simpa only [Subgroup.comap_id] using
      ramificationGroup_integerRing_eq_integralClosure K₀ K L i) v

open TauCeti.IsLocalRing in
/-- For a tower $`K_0 \subseteq K \subseteq L` of nonarchimedean local fields,
{lean}`upperRamificationGroup K L` agrees with {name}`TauCeti.IsLocalRing.upperRamificationGroup` on
{lean}`integralClosure 𝒪[K₀] L`. -/
theorem upperRamificationGroup_eq_isLocalRing_upperRamificationGroup_integralClosure
    (K₀ K L : Type*)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [ValuativeExtension K₀ L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] [Algebra.IsAlgebraic K₀ L]
    [IsScalarTower 𝒪[K₀] K L] [IsLocalRing (integralClosure 𝒪[K₀] L)]
    (v : RamificationIndexDomain) :
    upperRamificationGroup K L v =
      TauCeti.IsLocalRing.upperRamificationGroup (L ≃ₐ[K] L) (integralClosure 𝒪[K₀] L) v := by
  rw [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup]
  simpa only [Subgroup.comap_id] using
    upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap
      (φ := MonoidHom.id (L ≃ₐ[K] L)) Function.bijective_id
      (fun i ↦ by simpa only [Subgroup.comap_id] using
        ramificationGroup_integerRing_eq_integralClosure K₀ K L i) v

end IntegralClosure

end TauCeti.LocalFieldsRamification
