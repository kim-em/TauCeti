/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Kummer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of the Puiseux field over $`K(\!(X)\!)`

The Tate module $`\lim_n \mu_n(K)`, that is {name}`TauCeti.PrimeToPTateModule` applied to $`1` and
$`K` acts on the Puiseux field by the Kummer automorphisms $`t^{k / n} \mapsto \zeta_n^k t^{k / n}`
({name}`TauCeti.puiseuxField.kummer`). This file proves that, when $`K` contains a primitive $`n`-th
root of unity for every $`n > 0` (so $`K` has characteristic zero), these are all the automorphisms
of the Puiseux field over $`K(\!(X)\!)`, and that the Kummer action is an isomorphism of topological
groups for the Krull topology:

$`\operatorname{Gal}(\operatorname{puiseuxField}(K) / K(\!(X)\!)) \simeq_{t*} \lim_n \mu_n(K)`.

The inverse sends a Galois automorphism $`\sigma` to the family of roots of unity by which its
restrictions to the levels $`K(\!(t^{1 / n})\!)` multiply $`t^{1 / n}`. Each level is Galois over
$`K(\!(X)\!)` with group $`\mu_n(K)` ({name}`TauCeti.puiseuxField.levelGalEquivRootsOfUnity`), the
restrictions to levels $`n \mid m` are compatible along the power map $`\mu_m(K) \to \mu_n(K)`, and
the levels exhaust the Puiseux field. The Kummer action is continuous for any coefficient field: the
finite-dimensional intermediate fields defining the Krull topology are each contained in a level
({name}`IntermediateField.exists_le_level`).

A compatible family $`\zeta = (\zeta_n)_n` of primitive roots of unity is a topological generator of
$`\lim_n \mu_n(K)`, and the profinite power map $`a \mapsto \zeta^a` identifies $`\hat{\mathbb{Z}}`
with $`\lim_n \mu_n(K)`. Composing,
$`\operatorname{Gal}(\operatorname{puiseuxField}(K) / K(\!(X)\!)) \simeq_{t*} \hat{\mathbb{Z}}`,
with the canonical generator of $`\hat{\mathbb{Z}}` corresponding to the Kummer automorphism
$`\sigma_{\zeta} : t^{1 / n} \mapsto \zeta_n t^{1 / n}`. The automorphism with coordinate $`a` acts
on level $`n` as the Kummer automorphism of $`\zeta_n^{a \bmod n}`, so the automorphisms fixing
level $`n` are those whose coordinate lies in $`n \hat{\mathbb{Z}}`.

When $`K` is moreover algebraically closed, the Puiseux field is an algebraic closure of
$`K(\!(X)\!)`
({name (scope := "TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure")}`TauCeti.puiseuxField.instIsAlgClosure`),
so this identifies the absolute Galois group of $`K(\!(X)\!)` with $`\lim_n \mu_n(K)`, and with
$`\hat{\mathbb{Z}}` once a compatible family of primitive roots of unity is chosen. A different
compatible family $`\zeta'` differs from $`\zeta` by the unit $`u` of the ring $`\hat{\mathbb{Z}}`
with $`\zeta' = \zeta^u` ({name}`TauCeti.PrimeToPTateModule.zHatUnit`), and replacing $`\zeta` by
$`\zeta'` divides every coordinate by $`u`.

## Main definitions

* {forward}`TauCeti.puiseuxField.galEquivTateModule` $`K`: the isomorphism of topological groups
  $`\operatorname{Gal}(\operatorname{puiseuxField}(K) / K(\!(X)\!)) \simeq_{t*} \lim_n \mu_n(K)`,
  inverse to the Kummer action.
* {forward}`TauCeti.puiseuxField.galEquivZHat` K ζ hζ: for a compatible family $`\zeta` of primitive
  roots of unity, the isomorphism of topological groups
  $`\operatorname{Gal}(\operatorname{puiseuxField}(K) / K(\!(X)\!)) \simeq_{t*} \hat{\mathbb{Z}}`.

## Main results

* {forward}`TauCeti.puiseuxField.isGalois`: the Puiseux field is Galois over $`K(\!(X)\!)`.
* {forward}`TauCeti.puiseuxField.continuous_kummer`: the Kummer action is continuous for the Krull
  topology, for every coefficient field.
* {forward}`TauCeti.puiseuxField.galEquivTateModule_symm_apply`: the inverse of
  {forward (full := TauCeti.puiseuxField.galEquivTateModule)}`galEquivTateModule` is the Kummer
  action.
* {forward}`TauCeti.puiseuxField.proj_galEquivTateModule`: the level-$`n` component of the image of
  $`\sigma` is the root of unity of the restriction of $`\sigma` to level $`n`.
* {forward}`TauCeti.puiseuxField.apply_coe_level`: on level $`n`, a Galois automorphism acts by the
  Kummer automorphism attached to the level-$`n` component of its image.
* {forward}`TauCeti.puiseuxField.mem_fixingSubgroup_level_iff`: the automorphisms fixing level $`n`
  are those whose image has trivial level-$`n` component.
* {forward}`TauCeti.puiseuxField.galEquivZHat_symm_gen`: the canonical generator of
  $`\hat{\mathbb{Z}}` corresponds to the Kummer automorphism $`\sigma_{\zeta}`.
* {forward}`TauCeti.puiseuxField.galEquivZHat_symm_apply_coe_level`,
  {forward}`TauCeti.puiseuxField.coeff_galEquivZHat_symm_apply_intCast_div`: the automorphism with
  coordinate $`a` acts on level $`n` through $`\zeta_n^{a \bmod n}`.
* {forward}`TauCeti.puiseuxField.mem_fixingSubgroup_level_iff_toZMod_eq_zero`: an automorphism fixes
  level $`n` exactly when its coordinate reduces to zero modulo $`n`.
* {forward}`TauCeti.puiseuxField.galEquivZHat_apply_eq_zpowHat`,
  {forward}`TauCeti.puiseuxField.galEquivZHat_symm_apply_eq_symm_zpowHat`: changing the compatible
  family from $`\zeta` to $`\zeta'` multiplies the coordinate of every automorphism by
  $`\operatorname{zHatUnit}(h\zeta, h\zeta')^{-1}`.
* {forward}`TauCeti.puiseuxField.galEquivZHat_kummer`: the coordinate of $`\sigma_{\zeta}'` relative
  to $`\zeta` is the unit {name}`TauCeti.PrimeToPTateModule.zHatUnit` hζ hζ'.
-/

public section

open IntermediateField
open scoped LaurentSeries

namespace TauCeti.puiseuxField

open PrimeToPTateModule

variable {K : Type*} [Field K]

/-- *Continuity of the Kummer action.* For every coefficient field {lean}`K`, the action of the Tate
module $`\lim_n \mu_n(K)` on the Puiseux field is continuous for the Krull topology: a point whose
level-$`n` component is trivial fixes level $`n`, and every finite-dimensional intermediate field
lies in some level. -/
theorem continuous_kummer : Continuous (kummer K) := by
  refine continuous_of_continuousAt_one (kummer K) fun s hs ↦ ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hEs⟩ := hs
  obtain ⟨n, hn⟩ := E.exists_le_level
  -- The points with trivial level-`n` component form an open neighbourhood of `1` mapped into `s`.
  refine Filter.mem_map.2 <| Filter.mem_of_superset
    (((isLocallyConstant_proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩).isOpen_fiber 1).mem_nhds
      (map_one _)) fun ζ (hζ : proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ ζ = 1) ↦
    hEs fun x ↦ ?_
  rw [AlgEquiv.smul_def]
  exact (kummer_coe_level ζ (⟨x, hn x.property⟩ : level K n)).trans
    (by rw [hζ, map_one, AlgEquiv.one_apply])

section RootsOfUnity

variable [∀ n : ℕ+, HasEnoughRootsOfUnity K n]

/-- The Puiseux field is Galois over {lean}`K⸨X⸩` when {lean}`K` contains a primitive $`n`-th root
of unity for every $`n > 0`: it is the union of the levels, each of which is Galois over
{lean}`K⸨X⸩`. -/
instance isGalois : IsGalois K⸨X⸩ (puiseuxField K) := by
  have : IsGalois K⸨X⸩ (⊤ : IntermediateField K⸨X⸩ (puiseuxField K)) := by
    have (d : ℕ+) : Algebra.IsSeparable K⸨X⸩ (level K d) := (isGalois_level K d).to_isSeparable
    rw [← iSup_level K]
    exact isGalois_iff.mpr ⟨isSeparable_iSup .., normal_iSup _ _ _⟩
  exact IsGalois.of_algEquiv topEquiv

/-- The root of unity by which (the restriction to level {lean}`n` of) a Galois automorphism of the
Puiseux field multiplies $`t^{1 / n}`. -/
private noncomputable def levelRootOfUnity (n : ℕ+) :
    Gal(puiseuxField K/K⸨X⸩) →* rootsOfUnity n K :=
  (levelGalEquivRootsOfUnity K n).toMonoidHom.comp (AlgEquiv.restrictNormalHom (level K n))

/-- The level-{lean}`n` root of unity of {lean}`σ` is the root of unity of its restriction to level
{lean}`n`. -/
private theorem levelRootOfUnity_apply (n : ℕ+) (σ : Gal(puiseuxField K/K⸨X⸩)) :
    levelRootOfUnity n σ =
      levelGalEquivRootsOfUnity K n (AlgEquiv.restrictNormalHom (level K n) σ) :=
  rfl

/-- On level {lean}`n`, a Galois automorphism acts by the Kummer automorphism attached to its
level-{lean}`n` root of unity. -/
private theorem apply_coe_level_eq_levelKummer (σ : Gal(puiseuxField K/K⸨X⸩)) {n : ℕ+}
    (x : level K n) : σ x = levelKummer K n (levelRootOfUnity n σ) x := by
  rw [levelRootOfUnity_apply, ← levelGalEquivRootsOfUnity_symm_apply, MulEquiv.symm_apply_apply,
    AlgEquiv.restrictNormalHom_apply]

/-- The level roots of unity of a Galois automorphism are compatible along the power maps: for
$`n \mid m`, the level-{lean}`m` root raised to the power $`m / n` is the level-{lean}`n` root. -/
private theorem levelRootOfUnity_pow_div (σ : Gal(puiseuxField K/K⸨X⸩)) {n m : ℕ+}
    (h : n ∣ m) : (levelRootOfUnity m σ : Kˣ) ^ ((m : ℕ) / n) = levelRootOfUnity n σ := by
  -- On level `n`, `σ` acts through level `m`, hence by the Kummer automorphism of the power.
  have hσ : AlgEquiv.restrictNormalHom (level K n) σ =
      levelKummer K n (rootsOfUnityPowOfDvd (PNat.dvd_iff.mp h) (levelRootOfUnity m σ)) := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    have hx := congrArg ((↑) : level K m → puiseuxField K)
      (levelKummer_inclusion h (levelRootOfUnity m σ) x)
    rw [← apply_coe_level_eq_levelKummer, coe_inclusion, coe_inclusion] at hx
    rw [AlgEquiv.restrictNormalHom_apply, hx]
  rw [levelRootOfUnity_apply n, hσ, levelGalEquivRootsOfUnity_levelKummer,
    coe_rootsOfUnityPowOfDvd_apply]

/-- The homomorphism from the Galois group of the Puiseux field to the Tate module whose level-$`n`
component is the root of unity of the restriction to level $`n`. -/
private noncomputable def toTateModule : Gal(puiseuxField K/K⸨X⸩) →* PrimeToPTateModule 1 K :=
  lift (fun m : {m : ℕ // m ≠ 0 ∧ m.Coprime 1} ↦
      levelRootOfUnity ((m : ℕ).toPNat (Nat.pos_of_ne_zero m.property.1)))
    fun m n σ h ↦ levelRootOfUnity_pow_div σ (n := (n : ℕ).toPNat (Nat.pos_of_ne_zero n.property.1))
      (m := (m : ℕ).toPNat (Nat.pos_of_ne_zero m.property.1)) (PNat.dvd_iff.mpr h)

/-- The level-{lean}`n` component of {lean}`toTateModule σ` is the level-{lean}`n` root of unity of
{lean}`σ`. -/
private theorem proj_toTateModule (σ : Gal(puiseuxField K/K⸨X⸩)) (n : ℕ+) :
    proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (toTateModule σ) = levelRootOfUnity n σ :=
  -- `proj_lift` cannot be used by rewriting: the level-`m` component of `toTateModule` is
  -- `levelRootOfUnity (Nat.toPNat m _)`, whose codomain `μ_{Nat.toPNat m _}(K)` is `μ_m(K)` only up
  -- to unfolding `Nat.toPNat`. At `m = n` this index is `n` by eta for the subtype `ℕ+`.
  proj_lift _ _ _ σ

/-- The Kummer automorphism attached to the image of {lean}`σ` is {lean}`σ`: both act on each level
$`n` by the Kummer automorphism of the level-$`n` root of unity of {lean}`σ`, and the levels exhaust
the Puiseux field. -/
private theorem kummer_toTateModule (σ : Gal(puiseuxField K/K⸨X⸩)) :
    kummer K (toTateModule σ) = σ := by
  ext x : 1
  obtain ⟨n, hn⟩ := exists_mem_range_levelEmbedding x
  have hx : x ∈ level K n := (mem_level_iff K n x).mpr hn
  rw [kummer_coe_level _ (⟨x, hx⟩ : level K n), apply_coe_level_eq_levelKummer σ ⟨x, hx⟩,
    proj_toTateModule]

/-- The components of {name}`toTateModule` are locally constant: each factors through the
restriction to a finite level, whose Galois group is discrete. -/
private theorem continuous_toTateModule : Continuous (toTateModule (K := K)) := by
  refine continuous_iff.2 fun m ↦ ?_
  have : FiniteDimensional K⸨X⸩ (level K ((m : ℕ).toPNat (Nat.pos_of_ne_zero m.property.1))) :=
    (levelPowerBasis K _).finite
  -- As in `proj_toTateModule`, the component is computed by `proj_lift` up to unfolding.
  have h : (fun σ ↦ proj m (toTateModule σ)) = fun σ ↦ levelGalEquivRootsOfUnity K _
      (AlgEquiv.restrictNormalHom (level K ((m : ℕ).toPNat (Nat.pos_of_ne_zero m.property.1))) σ) :=
    funext fun σ ↦ proj_lift _ _ m σ
  rw [h]
  exact (IsLocallyConstant.of_discrete _).comp_continuous
    (InfiniteGalois.restrictNormalHom_continuous _)

variable (K) in
/-- *The Galois group of the Puiseux field.* If {lean}`K` contains a primitive $`n`-th root of unity
for every $`n > 0`, the Galois group of the Puiseux field over {lean}`K⸨X⸩`, with its Krull
topology, is isomorphic as a topological group to the Tate module $`\lim_n \mu_n(K)`. The inverse is
the Kummer action $`t^{k / n} \mapsto \zeta_n^k t^{k / n}`
({forward}`TauCeti.puiseuxField.galEquivTateModule_symm_apply`), and the level-$`n` component of the
image of $`\sigma` is the root of unity by which $`\sigma` multiplies $`t^{1 / n}`
({forward}`TauCeti.puiseuxField.proj_galEquivTateModule`). -/
noncomputable def galEquivTateModule :
    Gal(puiseuxField K/K⸨X⸩) ≃ₜ* PrimeToPTateModule 1 K where
  toFun := toTateModule
  invFun := kummer K
  left_inv := kummer_toTateModule
  right_inv ζ := kummer_injective (kummer_toTateModule (kummer K ζ))
  map_mul' := map_mul toTateModule
  continuous_toFun := continuous_toTateModule
  continuous_invFun := continuous_kummer

/-- {name}`galEquivTateModule` is {name}`toTateModule` as a function. -/
private theorem galEquivTateModule_apply (σ : Gal(puiseuxField K/K⸨X⸩)) :
    galEquivTateModule K σ = toTateModule σ :=
  rfl

/-- The inverse of {name}`galEquivTateModule` is the Kummer action. -/
@[simp]
theorem galEquivTateModule_symm_apply (ζ : PrimeToPTateModule 1 K) :
    (galEquivTateModule K).symm ζ = kummer K ζ :=
  (rfl)

/-- The Kummer automorphism attached to the image of {lean}`σ` is {lean}`σ`. -/
@[simp]
theorem kummer_galEquivTateModule (σ : Gal(puiseuxField K/K⸨X⸩)) :
    kummer K (galEquivTateModule K σ) = σ :=
  kummer_toTateModule σ

/-- The image of the Kummer automorphism attached to {lean}`ζ` is {lean}`ζ`. -/
@[simp]
theorem galEquivTateModule_kummer (ζ : PrimeToPTateModule 1 K) :
    galEquivTateModule K (kummer K ζ) = ζ :=
  (galEquivTateModule K).apply_symm_apply ζ

/-- The level-{lean}`n` component of the image of {lean}`σ` is the root of unity attached by
{name}`levelGalEquivRootsOfUnity` to the restriction of {lean}`σ` to level {lean}`n`. -/
theorem proj_galEquivTateModule (σ : Gal(puiseuxField K/K⸨X⸩)) (n : ℕ+) :
    proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (galEquivTateModule K σ) =
      levelGalEquivRootsOfUnity K n (AlgEquiv.restrictNormalHom (level K n) σ) := by
  rw [galEquivTateModule_apply, proj_toTateModule, levelRootOfUnity_apply]

/-- On level {lean}`n`, a Galois automorphism {lean}`σ` acts by the Kummer automorphism attached to
the level-{lean}`n` component of its image: it multiplies the coefficient of $`t^{k / n}` by the
$`k`-th power of that root of unity ({name}`TauCeti.puiseuxField.coeff_levelKummer`). -/
theorem apply_coe_level (σ : Gal(puiseuxField K/K⸨X⸩)) {n : ℕ+} (x : level K n) :
    σ x = levelKummer K n
      (proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (galEquivTateModule K σ)) x := by
  rw [galEquivTateModule_apply, proj_toTateModule, apply_coe_level_eq_levelKummer]

/-- A Galois automorphism {lean}`σ` multiplies the level-{lean}`n` parameter $`t^{1 / n}` by the
level-{lean}`n` component of its image in the Tate module. -/
theorem apply_coe_levelParameter (σ : Gal(puiseuxField K/K⸨X⸩)) (n : ℕ+) :
    σ (levelParameter K n) = algebraMap K (puiseuxField K)
      ((proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (galEquivTateModule K σ) : Kˣ) : K) *
        levelParameter K n := by
  rw [apply_coe_level, levelKummer_levelParameter, MulMemClass.coe_mul,
    IntermediateField.coe_algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- *The finite-level stabilizers.* A Galois automorphism fixes level {lean}`n` exactly when the
level-{lean}`n` component of its image in the Tate module is trivial. -/
theorem mem_fixingSubgroup_level_iff {σ : Gal(puiseuxField K/K⸨X⸩)} {n : ℕ+} :
    σ ∈ (level K n).fixingSubgroup ↔
      proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (galEquivTateModule K σ) = 1 := by
  rw [proj_galEquivTateModule, MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker,
    restrictNormalHom_ker]

end RootsOfUnity

/-! ### The profinite integers -/

section ZHat

universe u

variable {ζ : PrimeToPTateModule 1 K}
  (hζ : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}, IsPrimitiveRoot (proj m ζ : Kˣ) m)
include hζ

variable (K ζ) in
/-- *The Galois group of the Puiseux field is $`\hat{\mathbb{Z}}`.* If $`\zeta = (\zeta_n)_n` is a
compatible family of primitive $`n`-th roots of unity in {lean}`K`, the Galois group of the Puiseux
field over {lean}`K⸨X⸩`, with its Krull topology, is isomorphic as a topological group to the
profinite integers. The inverse sends the canonical generator {name}`zHat.gen` to the Kummer
automorphism $`\sigma_{\zeta} : t^{1 / n} \mapsto \zeta_n t^{1 / n}`
({forward}`TauCeti.puiseuxField.galEquivZHat_symm_gen`), and in general $`a \in \hat{\mathbb{Z}}` to
$`\operatorname{kummer}(K, \operatorname{lift}(\zeta, a))`.

When {lean}`K` is moreover algebraically closed, the Puiseux field is an algebraic closure of
{lean}`K⸨X⸩`
({name (scope := "TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure")}`TauCeti.puiseuxField.instIsAlgClosure`),
so this identifies the absolute Galois group of {lean}`K⸨X⸩` with $`\hat{\mathbb{Z}}`. -/
noncomputable def galEquivZHat : Gal(puiseuxField K/K⸨X⸩) ≃ₜ* zHat.{u} :=
  have := hasEnoughRootsOfUnity_of_isPrimitiveRoot_proj hζ
  (galEquivTateModule K).trans (continuousMulEquivZHat ζ hζ)

/-- The automorphism with coordinate $`a \in \hat{\mathbb{Z}}` is the Kummer automorphism attached
to {lean}`zHat.lift ζ a`. -/
theorem galEquivZHat_symm_apply (a : zHat.{u}) :
    (galEquivZHat K ζ hζ).symm a = kummer K (zHat.lift ζ a) := by
  have := hasEnoughRootsOfUnity_of_isPrimitiveRoot_proj hζ
  rw [galEquivZHat, ContinuousMulEquiv.symm_trans_apply, continuousMulEquivZHat_symm_apply,
    galEquivTateModule_symm_apply]

/-- *The generator.* The canonical generator of $`\hat{\mathbb{Z}}` corresponds to the Kummer
automorphism $`\sigma_{\zeta}`, which multiplies $`t^{1 / n}` by $`\zeta_n` for every $`n`. -/
@[simp]
theorem galEquivZHat_symm_gen : (galEquivZHat K ζ hζ).symm zHat.gen = kummer K ζ := by
  rw [galEquivZHat_symm_apply, zHat.lift_gen]

/-- The Kummer automorphism $`\sigma_{\zeta}` has coordinate the canonical generator of
$`\hat{\mathbb{Z}}`. -/
@[simp]
theorem galEquivZHat_kummer_self : galEquivZHat.{u} K ζ hζ (kummer K ζ) = zHat.gen := by
  rw [← galEquivZHat_symm_gen hζ, ContinuousMulEquiv.apply_symm_apply]

/-- The automorphism with coordinate $`a \in \hat{\mathbb{Z}}` multiplies the coefficient of
$`t^{k / n}` by the {lean}`k`-th power of $`\zeta_n^{a \bmod n}`. -/
theorem coeff_galEquivZHat_symm_apply_intCast_div (a : zHat.{u}) (x : puiseuxField K) (n : ℕ+)
    (k : ℤ) :
    ((galEquivZHat K ζ hζ).symm a x : HahnSeries ℚ K).coeff ((k : ℚ) / n) =
      (((proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ ζ : Kˣ) : K) ^
          (zHat.toZMod n (Additive.ofMul a)).val) ^ k *
        (x : HahnSeries ℚ K).coeff ((k : ℚ) / n) := by
  rw [galEquivZHat_symm_apply, coeff_kummer_intCast_div, coe_proj_zHatLift,
    Units.val_pow_eq_pow_val]

/-- *The finite levels.* On level {lean}`n`, the automorphism with coordinate
$`a \in \hat{\mathbb{Z}}` is the Kummer automorphism attached to $`\zeta_n^{a \bmod n}`. -/
theorem galEquivZHat_symm_apply_coe_level (a : zHat.{u}) {n : ℕ+} (x : level K n) :
    (galEquivZHat K ζ hζ).symm a x = levelKummer K n
      (proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ ζ ^ (zHat.toZMod n (Additive.ofMul a)).val)
        x := by
  rw [galEquivZHat_symm_apply, kummer_coe_level]
  congr 3
  exact Subtype.ext (by rw [coe_proj_zHatLift, Subgroup.coe_pow])

/-- *The finite-level stabilizers.* A Galois automorphism fixes level {lean}`n` exactly when its
coordinate in $`\hat{\mathbb{Z}}` reduces to zero modulo {lean}`n`. -/
theorem mem_fixingSubgroup_level_iff_toZMod_eq_zero {σ : Gal(puiseuxField K/K⸨X⸩)} {n : ℕ+} :
    σ ∈ (level K n).fixingSubgroup ↔
      zHat.toZMod n (Additive.ofMul (galEquivZHat.{u} K ζ hζ σ)) = 0 := by
  have := hasEnoughRootsOfUnity_of_isPrimitiveRoot_proj hζ
  have hσ := coe_proj_pow_toZMod_continuousMulEquivZHat.{u} hζ (galEquivTateModule K σ) n
  rw [mem_fixingSubgroup_level_iff, ← OneMemClass.coe_eq_one, ← hσ,
    (hζ ⟨n, n.ne_zero, Nat.coprime_one_right _⟩).pow_eq_one_iff_dvd, galEquivZHat,
    ContinuousMulEquiv.trans_apply, ← ZMod.val_eq_zero]
  exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _), fun h ↦ by rw [h]; exact dvd_zero _⟩

/-! ### Changing the compatible family of primitive roots of unity -/

section Change

open scoped zHat

variable {ζ' : PrimeToPTateModule 1 K}
  (hζ' : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}, IsPrimitiveRoot (proj m ζ' : Kˣ) m)

/-- *Changing the compatible family of primitive roots of unity.* If $`\zeta' = \zeta^u` for the
unit $`u` = {lean}`zHatUnit hζ hζ'` of $`\hat{\mathbb{Z}}`, the coordinate of a Galois automorphism
relative to {lean}`ζ'` is its coordinate relative to {lean}`ζ` multiplied by $`u^{-1}`. -/
theorem galEquivZHat_apply_eq_zpowHat (σ : Gal(puiseuxField K/K⸨X⸩)) :
    galEquivZHat.{u} K ζ' hζ' σ =
      galEquivZHat.{u} K ζ hζ σ ^ᶻ ((zHatUnit.{u} hζ hζ')⁻¹ : (Additive zHat.{u})ˣ) := by
  have := hasEnoughRootsOfUnity_of_isPrimitiveRoot_proj hζ
  simp only [galEquivZHat, ContinuousMulEquiv.trans_apply]
  exact continuousMulEquivZHat_apply_eq_zpowHat hζ hζ' _

/-- *The inverse formula.* The automorphism with coordinate {lean}`a` relative to {lean}`ζ'` is the
automorphism with coordinate $`a^u` relative to {lean}`ζ`, where $`u` = {lean}`zHatUnit hζ hζ'`. -/
theorem galEquivZHat_symm_apply_eq_symm_zpowHat (a : zHat.{u}) :
    (galEquivZHat K ζ' hζ').symm a =
      (galEquivZHat K ζ hζ).symm (a ^ᶻ (zHatUnit.{u} hζ hζ' : Additive zHat.{u})) := by
  rw [ContinuousMulEquiv.symm_apply_eq, galEquivZHat_apply_eq_zpowHat hζ hζ',
    ContinuousMulEquiv.apply_symm_apply, ← zpowHat_mul, Units.mul_inv, zpowHat_one]

/-- *The coordinate of another generator.* The Kummer automorphism $`\sigma_{\zeta}'`, which
multiplies $`t^{1 / n}` by $`\zeta'_n`, has coordinate {lean}`zHatUnit hζ hζ'` relative to
{lean}`ζ`. -/
@[simp]
theorem galEquivZHat_kummer :
    galEquivZHat.{u} K ζ hζ (kummer K ζ') =
      Additive.toMul (zHatUnit.{u} hζ hζ' : Additive zHat.{u}) := by
  rw [galEquivZHat_apply_eq_zpowHat hζ' hζ, galEquivZHat_kummer_self, inv_zHatUnit,
    ← zHat.toMul_one, toMul_zpowHat, one_mul]

end Change

end ZHat

end TauCeti.puiseuxField
