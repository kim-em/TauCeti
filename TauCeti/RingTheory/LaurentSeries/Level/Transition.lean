/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.PNat.Basic
public import TauCeti.RingTheory.LaurentSeries.Level.Residue
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Transition maps between ramified Laurent levels and their residues

Let $`K` be a field. For positive integers $`n \mid m`, the ramified level $`K(\!(u_n)\!)`,
$`u_n^n = t`, embeds into the level $`K(\!(u_m)\!)`, $`u_m^m = t`, by the substitution
$`u_n = u_m^{m / n}`. On underlying Laurent series it is the expansion $`X \mapsto X^{m / n}`. This
file constructs these transition maps {forward}`TauCeti.LaurentSeries.Level.transition` applied to
$`K` and $`h` as $`K(\!(t)\!)`-algebra maps. They compose, and under the embeddings of the levels
into the Puiseux field they become the inclusions of the actual levels.

Over every field $`K` the transition maps describe all embeddings of levels, up to the Kummer
automorphisms $`u_n \mapsto \eta u_n`. If $`\varphi : K(\!(u_n)\!) \to K(\!(u_m)\!)` is a
$`K(\!(t)\!)`-algebra map, then $`\varphi(u_n)^n = t = u_m^m`. Comparing orders gives
$`n \cdot \operatorname{ord} \varphi(u_n) = m`, so $`n \mid m`, and $`\varphi(u_n) / u_m^{m / n}` is
an $`n`-th root of unity of $`K(\!(X)\!)`, hence a constant $`\eta \in K`.

The residue of a form $`x \, dt` on level $`n` is $`\operatorname{Res}_{u_n} (x dt)`
({name}`TauCeti.LaurentSeries.Level.residue`). Since $`dt = n u_n^{n - 1} du_n`, it is $`n` times
the rational-exponent residue of $`x` in the Puiseux field. The transition maps preserve the latter,
so $`\operatorname{Res}_{u_m} (x dt) = (m / n) \operatorname{Res}_{u_n} (x dt)`. Kummer
automorphisms preserve residues, so the same formula holds along every embedding of levels. For $`K`
algebraically closed of characteristic zero, every finite extension of $`K(\!(t)\!)` is a level,
which gives the formula
$`\operatorname{Res}_{L'} (f(x) \, dt) = (e' / e) \operatorname{Res}_L (x \, dt)` for an embedding
$`f : L \to L'` of finite extensions of degrees $`e` and $`e'`.

## Main definitions

* {forward}`TauCeti.LaurentSeries.Level.transition` applied to $`K` and $`h`: for $`h : n \mid m`,
  the transition map from level $`n` to level $`m`, $`u_n \mapsto u_m^{m / n}`.

## Main results

* {forward}`TauCeti.LaurentSeries.Level.transition_parameter`: the transition map sends $`u_n` to
  $`u_m^{m / n}`.
* {forward}`TauCeti.LaurentSeries.Level.toPuiseux_transition` and
  {forward}`TauCeti.LaurentSeries.Level.levelEquiv_transition`: compatibility with the embeddings
  into the Puiseux field and with the inclusions of its actual levels.
* {forward}`TauCeti.LaurentSeries.Level.transition_comp_transition`: transition maps compose.
* {forward}`TauCeti.LaurentSeries.Level.exists_eq_transition_comp_kummer`: every embedding of level
  $`n` into level $`m` is a transition map after a Kummer automorphism.
* {forward}`TauCeti.LaurentSeries.Level.nonempty_algHom_iff`: level $`n` embeds into level $`m` over
  $`K(\!(t)\!)` exactly when $`n \mid m`.
* {forward}`TauCeti.LaurentSeries.Level.residue_transition` and
  {forward}`TauCeti.LaurentSeries.Level.residue_algHom_apply`:
  $`\operatorname{Res}_{u_m} = (m / n) \operatorname{Res}_{u_n}` along the transition map and along
  every embedding of levels.
* {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq_algHom_apply`: the same formula
  $`\operatorname{Res}_{L'} = (e' / e) \operatorname{Res}_L` for embeddings of finite extensions of
  $`K(\!(t)\!)`.
-/

public section

open HahnSeries LaurentSeries Module
open scoped LaurentSeries

namespace TauCeti.LaurentSeries.Level

variable {K : Type*} [Field K] {n m l : ℕ+}

section Transition

variable (K) in
/-- The *transition map* from level {lean}`n` to level {lean}`m`, for $`n \mid m`: the
$`K(\!(t)\!)`-algebra map $`K(\!(u_n)\!) \to K(\!(u_m)\!)` substituting $`u_n = u_m^{m / n}`. On
underlying Laurent series it is the expansion $`X \mapsto X^{m / n}`. -/
noncomputable def transition (h : n ∣ m) : Level K n →ₐ[K⸨X⸩] Level K m where
  toRingHom := (ringEquivLaurentSeries K m).symm.toRingHom.comp
    ((expand K (m.divExact n)).toRingHom.comp (ringEquivLaurentSeries K n).toRingHom)
  commutes' f := (ringEquivLaurentSeries K m).injective <| by
    simp [expand_expand, mul_comm _ n, PNat.mul_div_exact h]

/-- On underlying Laurent series, the transition map is the expansion $`X \mapsto X^{m / n}`. -/
@[simp]
theorem ringEquivLaurentSeries_transition (h : n ∣ m) (x : Level K n) :
    ringEquivLaurentSeries K m (transition K h x) =
      expand K (m.divExact n) (ringEquivLaurentSeries K n x) :=
  (ringEquivLaurentSeries K m).apply_symm_apply _

/-- The transition map substitutes $`u_n = u_m^{m / n}`. -/
@[simp]
theorem transition_parameter (h : n ∣ m) :
    transition K h (parameter K n) = parameter K m ^ ((m : ℕ) / n) := by
  apply (ringEquivLaurentSeries K m).injective
  simp [single_pow, PNat.coe_divExact h]

/-- Under the embeddings of the levels into the Puiseux field, the transition map from level
{lean}`n` to level {lean}`m` becomes the identity: both send $`u_n` to $`t^{1 / n}`. -/
theorem toPuiseux_transition (h : n ∣ m) (x : Level K n) :
    toPuiseux K m (transition K h x) = toPuiseux K n x := by
  rw [toPuiseux_apply, toPuiseux_apply, ringEquivLaurentSeries_transition,
    puiseuxField.levelEmbedding_expand_divExact h]

/-- On the actual levels of the Puiseux field, the transition map from level {lean}`n` to level
{lean}`m` is the inclusion of level {lean}`n` into level {lean}`m`. -/
@[simp]
theorem levelEquiv_transition (h : n ∣ m) (x : Level K n) :
    puiseuxField.levelEquiv K m (transition K h x) =
      IntermediateField.inclusion (puiseuxField.level_le_level_of_dvd K h)
        (puiseuxField.levelEquiv K n x) := by
  apply Subtype.ext
  rw [puiseuxField.coe_levelEquiv_apply, IntermediateField.coe_inclusion,
    puiseuxField.coe_levelEquiv_apply, toPuiseux_transition]

/-- The transition map from a level to itself is the identity. -/
@[simp]
theorem transition_self : transition K (dvd_refl n) = AlgHom.id K⸨X⸩ (Level K n) :=
  AlgHom.ext fun x ↦ (toPuiseux K n).toRingHom.injective (toPuiseux_transition _ x)

/-- Transition maps compose: the transition from level {lean}`n` to level {lean}`m`, followed by the
transition from level {lean}`m` to level {lean}`l`, is the transition from level {lean}`n` to level
{lean}`l`. -/
@[simp]
theorem transition_comp_transition (h₁ : n ∣ m) (h₂ : m ∣ l) :
    (transition K h₂).comp (transition K h₁) = transition K (h₁.trans h₂) :=
  AlgHom.ext fun x ↦ (toPuiseux K l).toRingHom.injective <| by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, toPuiseux_transition]

/-- *Embeddings of levels.* Every $`K(\!(t)\!)`-algebra map {lean}`φ` from level {lean}`n` to level
{lean}`m` forces $`n \mid m`, and is the transition map after the Kummer automorphism
$`u_n \mapsto \eta u_n` of level {lean}`n` attached to an {lean}`n`-th root of unity $`\eta` of
{lean}`K`. So $`\varphi(u_n) = \eta u_m^{m / n}`. -/
theorem exists_eq_transition_comp_kummer (φ : Level K n →ₐ[K⸨X⸩] Level K m) :
    ∃ (h : n ∣ m) (η : rootsOfUnity n K),
      φ = (transition K h).comp (kummer K n η).toAlgHom := by
  set w : K⸨X⸩ := ringEquivLaurentSeries K m (φ (parameter K n)) with hw_def
  have hw : w ^ (n : ℕ) = single (m : ℤ) 1 := by
    rw [hw_def, ← map_pow, ← map_pow, parameter_pow, AlgHom.commutes, algebraMap_apply,
      expand_single, mul_one]
  -- comparing orders in `w ^ n = t ^ m` gives `n * ord w = m`
  have h : n ∣ m := by
    have hord := congrArg HahnSeries.order hw
    rw [order_pow, order_single one_ne_zero, nsmul_eq_mul] at hord
    exact PNat.dvd_iff.2 (Int.natCast_dvd_natCast.1 ⟨w.order, hord.symm⟩)
  have hk : ((n : ℕ) • (((m : ℕ) / n : ℕ) : ℤ)) = m := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (PNat.dvd_iff.1 h)]
  -- `w / t ^ (m / n)` is an `n`-th root of unity of `K⸨X⸩`, hence a constant
  have hv : (w / single (((m : ℕ) / n : ℕ) : ℤ) 1) ^ (n : ℕ) = 1 := by
    rw [div_pow, hw, single_pow, one_pow, hk, div_self (single_ne_zero one_ne_zero)]
  obtain ⟨η, hη⟩ := TauCeti.exists_rootsOfUnity_algebraMap_eq (R := K) hv
  refine ⟨h, η, ?_⟩
  -- both maps are determined by their value on the generator `u_n`
  apply (powerBasis K n).algHom_ext
  rw [powerBasis_gen, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    kummer_parameter, map_mul, AlgHom.commutes, transition_parameter]
  apply (ringEquivLaurentSeries K m).injective
  rw [map_mul, algebraMap_apply, AlgHom.commutes, hη]
  simp [single_pow, w]

/-- Level {lean}`n` embeds into level {lean}`m` over $`K(\!(t)\!)` exactly when $`n \mid m`. -/
theorem nonempty_algHom_iff : Nonempty (Level K n →ₐ[K⸨X⸩] Level K m) ↔ n ∣ m :=
  ⟨fun ⟨φ⟩ ↦ (exists_eq_transition_comp_kummer φ).fst, fun h ↦ ⟨transition K h⟩⟩

end Transition

section Residue

/-- *Residues along transition maps.* For $`n \mid m`, the residue of a form $`x \, dt` on level
{lean}`m`, computed in $`u_m`, is $`m / n` times its residue on level {lean}`n`, computed in $`u_n`:
$`\operatorname{Res}_{u_m} (x dt) = (m / n) \operatorname{Res}_{u_n} (x dt)`. -/
theorem residue_transition (h : n ∣ m) (x : Level K n) :
    residue K m (transition K h x) = ((m : ℕ) / n) • residue K n x := by
  rw [residue_eq_nsmul_residue_toPuiseux, residue_eq_nsmul_residue_toPuiseux, toPuiseux_transition,
    smul_smul, Nat.div_mul_cancel (PNat.dvd_iff.1 h)]

/-- *Residues along embeddings of levels.* For every $`K(\!(t)\!)`-algebra map {lean}`φ` from level
{lean}`n` to level {lean}`m`, the residue of $`\varphi(x) dt` on level {lean}`m` is $`m / n` times
the residue of $`x \, dt` on level {lean}`n`. -/
@[simp]
theorem residue_algHom_apply (φ : Level K n →ₐ[K⸨X⸩] Level K m) (x : Level K n) :
    residue K m (φ x) = ((m : ℕ) / n) • residue K n x := by
  obtain ⟨h, η, rfl⟩ := exists_eq_transition_comp_kummer φ
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, residue_transition,
    residue_algEquiv_apply]

end Residue

section FiniteExtension

variable [IsAlgClosed K] [CharZero K] {L L' : Type*} [Field L] [Algebra K⸨X⸩ L] [Field L']
  [Algebra K⸨X⸩ L'] {e e' : ℕ+}

/-- *Residues along embeddings of finite extensions.* For {lean}`K` algebraically closed of
characteristic zero and an embedding $`f : L \to L'` of finite extensions of $`K(\!(t)\!)` of
degrees {lean}`e` and {lean}`e'`, the residue of $`f(x) \, dt` on {lean}`L'` is $`e' / e` times the
residue of $`x \, dt` on {lean}`L`. -/
theorem residueOfFinrankEq_algHom_apply (h : finrank K⸨X⸩ L = e) (h' : finrank K⸨X⸩ L' = e')
    (f : L →ₐ[K⸨X⸩] L') (x : L) :
    residueOfFinrankEq h' (f x) = ((e' : ℕ) / e) • residueOfFinrankEq h x := by
  set ψ := algEquivOfFinrankEq h
  rw [residueOfFinrankEq_apply h ψ, residueOfFinrankEq_apply h' (algEquivOfFinrankEq h'),
    ← residue_algHom_apply (((algEquivOfFinrankEq h').toAlgHom.comp f).comp ψ.symm.toAlgHom)]
  simp

end FiniteExtension

end TauCeti.LaurentSeries.Level
