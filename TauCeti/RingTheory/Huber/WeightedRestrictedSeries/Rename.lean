/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename
import scripts.DocRoles

set_option doc.verso true

/-!
# Renaming the variables of $`A\langle X\rangle_T`

An embedding $`e \colon \operatorname{Fin}(k) \hookrightarrow \operatorname{Fin}(m)` of variables
renames power series in $`k` variables to power series in $`m` variables, $`X_i \mapsto X_{e i}`.
Renaming preserves weighted restrictedness as soon as each weight $`T(i)` lies in the weight
$`S(e(i))` of the variable it is sent to, and so induces a continuous ring homomorphism
$`A\langle X\rangle_T \to A\langle X\rangle_S`.

At the trivial weight these include the two maps $`A\langle\zeta\rangle \to A\langle X, Y\rangle`,
$`\zeta \mapsto X` and $`\zeta \mapsto Y`, that compare the pieces of a two-piece Laurent cover with
their overlap in Wedhorn's Lemma 8.33.

## Main definitions

* {forward}`TauCeti.Huber.weightedRename`: the ring homomorphism
  $`A\langle X\rangle_T \to A\langle X\rangle_S` induced by an embedding of the variables;
  {forward}`TauCeti.Huber.weightedRenameAlgHom` is its $`A`-algebra-homomorphism form, and
  {forward}`TauCeti.Huber.coe_weightedRename` says it is {name}`MvPowerSeries.rename`.

## Main results

* {forward}`TauCeti.Huber.IsWeightedRestricted.rename`: renaming along an embedding carries
  $`T`-restricted series to $`S`-restricted ones.
* {forward}`TauCeti.Huber.weightedRename_weightedC` and
  {forward}`TauCeti.Huber.weightedRename_weightedX`: the induced homomorphism fixes the constants
  and sends $`X_i` to $`X_{e i}`.
* {forward}`TauCeti.Huber.continuous_weightedRename`: it is continuous.
* {forward}`TauCeti.Huber.weightedRename_injective` and {forward}`TauCeti.Huber.weightedRename_inj`
  ({tactic}`simp`): it is injective, so equality may be read off after renaming.
* {forward}`TauCeti.Huber.weightedRename_id` and {forward}`TauCeti.Huber.weightedRename_comp`: the
  identity and composition laws, which make the construction functorial in the variables.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark and Definition 5.48,
  and the proof of Lemma 8.33.

## Provenance

The renaming is Mathlib's {name}`MvPowerSeries.rename`. AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit [37bbdaeb9][AINTLIB-37bbdae],
[projects/AdicSpaces/Adic
spaces/TateAlgebra.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9/projects/AdicSpaces/Adic%20spaces/TateAlgebra.lean),
has the two trivial-weight maps from its [TateAlgebra][AINTLIB-76] over $`A` into its second Tate
algebra type over $`A` as the positive inclusion and the negative inclusion, built on its own
variable-inclusion homomorphism, with its lemma on the positive inclusion of constants and its
lemma on the positive inclusion of the variable and their the negative inclusion counterparts.
Those are the two
trivial-weight instances of {forward (full := TauCeti.Huber.weightedRename)}`weightedRename` here,
which is defined for an arbitrary embedding of the variables and arbitrary weights
$`T(i) \subseteq S(e(i))`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-76]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebra.lean#L76
-/

public section

open Filter Finsupp

namespace TauCeti.Huber

variable {A : Type*} {k m : ℕ}

section WeightPow

variable [CommMonoid A]

open Pointwise in
private theorem weightPow_subset_weightPow_embDomain (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} (hTS : ∀ i, T i ⊆ S (e i)) (s : Fin k →₀ ℕ) :
    weightPow T s ⊆ weightPow S (embDomain e s) := by
  refine (weightPow_mono hTS s).trans_eq ?_
  -- reindex the product over `Fin m` along `e`: off its image the exponents vanish
  rw [weightPow_def, weightPow_def]
  exact Fintype.prod_of_injective e e.injective _ _
    (fun j hj ↦ by rw [embDomain_of_notMem_range _ _ _ hj, pow_zero]) (by simp)

end WeightPow

variable [CommRing A]

private theorem weightMul_le_weightMul_embDomain (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} (hTS : ∀ i, T i ⊆ S (e i)) (s : Fin k →₀ ℕ) (U : AddSubgroup A) :
    weightMul T s U ≤ weightMul S (embDomain e s) U :=
  weightMul_le.mpr fun _ ht _ hu ↦
    mul_mem_weightMul S _ U (weightPow_subset_weightPow_embDomain e hTS s ht) hu

variable [TopologicalSpace A]

/-- *Renaming preserves weighted restrictedness*: along an embedding {lean}`e` of the variables with
each $`T(i) \subseteq S(e(i))`, a {lean}`T`-restricted series renames to an {lean}`S`-restricted
one. The weights of the variables outside the image of {lean}`e` are arbitrary. This renames the
variables, where
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map")}`TauCeti.Huber.IsWeightedRestricted.map`
changes the coefficient ring. -/
theorem IsWeightedRestricted.rename (e : Fin k ↪ Fin m) {T : Fin k → Set A} {S : Fin m → Set A}
    (hTS : ∀ i, T i ⊆ S (e i)) {f : MvPowerSeries (Fin k) A} (hf : IsWeightedRestricted T f) :
    IsWeightedRestricted S (MvPowerSeries.rename e f) := by
  refine isWeightedRestricted_iff.mpr fun U ↦ eventually_cofinite.mpr <|
    ((hf.finite_coeff_notMem U).image (embDomain e)).subset fun ν hν ↦ ?_
  -- off the image of `embDomain e` the renamed coefficients vanish, so `ν` lies in that image
  obtain ⟨s, rfl⟩ : ν ∈ Set.range (embDomain e) :=
    by_contra fun h ↦ hν (MvPowerSeries.coeff_rename_eq_zero e f
      (by rwa [← funext (embDomain_eq_mapDomain e)]) ▸ zero_mem _)
  exact ⟨s, fun hs ↦ hν <| by simpa using weightMul_le_weightMul_embDomain e hTS s _ hs, rfl⟩

variable [NonarchimedeanRing A]

/-- *The homomorphism $`A\langle X\rangle_T \to A\langle X\rangle_S` induced by an embedding
{lean}`e` of the variables*, sending $`X_i` to $`X_{e i}`. Each weight $`T(i)` must lie in the
weight $`S(e(i))` of its image.

It moves the variables and keeps the coefficients, where
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map")}`TauCeti.Huber.weightedMap`
moves the coefficients along a ring map and keeps the variables. Its values are computed by
{forward}`TauCeti.Huber.coe_weightedRename`. -/
noncomputable def weightedRename (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hTS : ∀ i, T i ⊆ S (e i)) :
    weightedRestrictedSubring T hT →+* weightedRestrictedSubring S hS :=
  (MvPowerSeries.rename e).toRingHom.restrict _ _ fun _ hf ↦
    mem_weightedRestrictedSubring.mpr <| (mem_weightedRestrictedSubring.mp hf).rename e hTS

/-- {name}`weightedRename` is {name}`MvPowerSeries.rename` with its domain and codomain cut down. -/
@[simp]
theorem coe_weightedRename (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} {hT : IsWeightFamily T} {hS : IsWeightFamily S} (hTS : ∀ i, T i ⊆ S (e i))
    (f : weightedRestrictedSubring T hT) :
    (weightedRename e hT hS hTS f : MvPowerSeries (Fin m) A) =
      MvPowerSeries.rename e (f : MvPowerSeries (Fin k) A) := (rfl)

/-- {name}`weightedRename` fixes the constant series. -/
@[simp]
theorem weightedRename_weightedC (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} {hT : IsWeightFamily T} {hS : IsWeightFamily S} (hTS : ∀ i, T i ⊆ S (e i))
    (a : A) : weightedRename e hT hS hTS (weightedC T hT a) = weightedC S hS a :=
  Subtype.ext (by simp)

/-- The {lean}`A`-algebra-homomorphism form of {name}`weightedRename`. -/
noncomputable def weightedRenameAlgHom (e : Fin k ↪ Fin m)
    {T : Fin k → Set A} {S : Fin m → Set A} (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, T i ⊆ S (e i)) :
    weightedRestrictedSubring T hT →ₐ[A] weightedRestrictedSubring S hS where
  __ := weightedRename e hT hS hTS
  commutes' a := by
    rw [algebraMap_weightedRestrictedSubring, algebraMap_weightedRestrictedSubring]
    exact weightedRename_weightedC e hTS a

/-- The algebra-homomorphism form has the same underlying function as {name}`weightedRename`. -/
@[simp]
theorem weightedRenameAlgHom_apply (e : Fin k ↪ Fin m)
    {T : Fin k → Set A} {S : Fin m → Set A} (hT : IsWeightFamily T) (hS : IsWeightFamily S)
    (hTS : ∀ i, T i ⊆ S (e i)) (f : weightedRestrictedSubring T hT) :
    weightedRenameAlgHom e hT hS hTS f = weightedRename e hT hS hTS f := by
  simp [weightedRenameAlgHom]

/-- {name}`weightedRename` sends the variable $`X_i` to $`X_{e i}`. -/
@[simp]
theorem weightedRename_weightedX (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} {hT : IsWeightFamily T} {hS : IsWeightFamily S} (hTS : ∀ i, T i ⊆ S (e i))
    (i : Fin k) : weightedRename e hT hS hTS (weightedX T hT i) = weightedX S hS (e i) :=
  Subtype.ext (by simp)

/-- *{name}`weightedRename` is continuous* for the weighted topologies, so it is a morphism of
topological rings. -/
theorem continuous_weightedRename (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hTS : ∀ i, T i ⊆ S (e i)) :
    Continuous (weightedRename e hT hS hTS) := by
  -- the basic neighbourhood `V⟨X⟩` of the source lands in `V⟨X⟩` of the target
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_weightedTopology hT).tendsto_iff
    (hasBasis_nhds_zero_weightedTopology hS)]
  refine fun V _ ↦ ⟨V, trivial, fun f hf ↦ mem_weightedNhd.mpr fun ν ↦ ?_⟩
  obtain ⟨s, rfl⟩ | h := em (ν ∈ Set.range (embDomain e))
  · simpa using weightMul_le_weightMul_embDomain e hTS s _ (mem_weightedNhd.mp hf s)
  · simp [MvPowerSeries.coeff_rename_eq_zero e _ (by rwa [← funext (embDomain_eq_mapDomain e)])]

/-- *{name}`weightedRename` is injective*, because {name}`MvPowerSeries.rename` along an embedding
is and the coercion to the ambient series ring is. -/
theorem weightedRename_injective (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} {hT : IsWeightFamily T} {hS : IsWeightFamily S} (hTS : ∀ i, T i ⊆ S (e i)) :
    Function.Injective (weightedRename e hT hS hTS) := fun f g hfg ↦ Subtype.ext <|
  MvPowerSeries.rename_injective e <| by
    simpa only [coe_weightedRename] using congrArg Subtype.val hfg

/-- *Equality after renaming is equality*: the biconditional form of
{name}`TauCeti.Huber.weightedRename_injective`. -/
@[simp]
theorem weightedRename_inj (e : Fin k ↪ Fin m) {T : Fin k → Set A}
    {S : Fin m → Set A} {hT : IsWeightFamily T} {hS : IsWeightFamily S} (hTS : ∀ i, T i ⊆ S (e i))
    (f g : weightedRestrictedSubring T hT) :
    weightedRename e hT hS hTS f = weightedRename e hT hS hTS g ↔ f = g :=
  (weightedRename_injective e hTS).eq_iff

/-- *The identity law*: renaming along {name}`Function.Embedding.refl` is the identity. -/
@[simp]
theorem weightedRename_id {T : Fin k → Set A} (hT : IsWeightFamily T) :
    weightedRename (Function.Embedding.refl (Fin k)) hT hT (fun i ↦ (subset_rfl : T i ⊆ T i))
      = RingHom.id (weightedRestrictedSubring T hT) := by
  refine RingHom.ext fun f ↦ Subtype.ext ?_
  -- `coe_weightedRename` cannot be rewritten with here: its `hTS` argument has type
  -- `T i ⊆ S (e i)`, which at `e = Embedding.refl` is `T i ⊆ T (Embedding.refl i)`, whereas the
  -- statement supplies `subset_rfl : T i ⊆ T i`. The two are definitionally but not syntactically
  -- equal, so `rw`/`simp only` find no instance of the pattern; `change` states the coerced goal
  -- that `coe_weightedRename` proves by `rfl`, and the identity law is then Mathlib's.
  change MvPowerSeries.rename (⇑(Function.Embedding.refl (Fin k))) (f : MvPowerSeries (Fin k) A)
      = (f : MvPowerSeries (Fin k) A)
  exact MvPowerSeries.rename_id_apply _

/-- *The composition law*: renaming along a composite embedding is the composite of the renamings.
With {name}`weightedRename_id` this is what makes $`A\langle X\rangle_T` functorial in the
variables, as
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map")}`TauCeti.Huber.weightedMap_comp`
and
{name (scope := "TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map")}`TauCeti.Huber.weightedMap_id`
do for the coefficient ring. -/
theorem weightedRename_comp {n : ℕ} (e₁ : Fin k ↪ Fin m)
    (e₂ : Fin m ↪ Fin n) {T : Fin k → Set A} {S : Fin m → Set A} {R : Fin n → Set A}
    (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hR : IsWeightFamily R)
    (hTS : ∀ i, T i ⊆ S (e₁ i)) (hSR : ∀ i, S i ⊆ R (e₂ i)) :
    weightedRename (e₁.trans e₂) hT hR (fun i ↦ (hTS i).trans (hSR (e₁ i)))
      = (weightedRename e₂ hS hR hSR).comp (weightedRename e₁ hT hS hTS) := by
  refine RingHom.ext fun f ↦ Subtype.ext ?_
  rw [coe_weightedRename, RingHom.comp_apply, coe_weightedRename, coe_weightedRename]
  exact (MvPowerSeries.rename_rename (⇑e₁) (⇑e₂) _).symm

end TauCeti.Huber
