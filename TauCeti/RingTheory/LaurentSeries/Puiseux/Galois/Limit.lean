/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import TauCeti.FieldTheory.Galois.Profinite
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Galois.Basic
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of the Puiseux field as a limit over the levels

Let $`K` be a field containing a primitive $`n`-th root of unity for every $`n > 0`, and let
$`P = \operatorname{puiseuxField}(K)`. Each level $`K((t^{1/n}))` is a finite Galois extension of
$`K((X))`, and the levels exhaust $`P`, so $`P` is Galois over $`K((X))`
({name}`TauCeti.puiseuxField.isGalois`). Mathlib identifies the Galois group of any Galois
extension, with its Krull topology, with the limit of the finite Galois groups
$`\operatorname{Gal}(L/K((X)))` over the finite Galois intermediate fields $`L`, ordered by reverse
inclusion ({name}`InfiniteGalois.continuousMulEquivToLimit`).

This file shows that the levels are cofinal among the finite Galois intermediate fields of $`P`:
every such field lies in some level, so the functor $`n \mapsto K((t^{1/n}))` from ramification
indices ordered by divisibility is final. Consequently a point of Mathlib's limit is determined by
its components at the levels. Through the Kummer isomorphisms
$`\operatorname{Gal}(\operatorname{level}(n)/K((X))) \simeq_{*} \mu_n(K)`, these components form a
point of the Tate module $`\lim_n \mu_n(K)`, and this identifies Mathlib's limit with the Tate
module as topological groups, compatibly with {name}`TauCeti.puiseuxField.galEquivTateModule`.

## Main definitions

* {forward}`TauCeti.puiseuxField.levelFiniteGalois` applied to $`K` and $`n`: level $`n` as a finite
  Galois intermediate field of $`P` over $`K((X))`.
* {forward}`TauCeti.puiseuxField.levelFunctor` applied to $`K`: the levels, as a functor from
  ramification indices to finite Galois intermediate fields.
* {forward}`TauCeti.puiseuxField.limitEquivTateModule` applied to $`K`: the isomorphism of
  topological groups between Mathlib's limit $`\lim_L \operatorname{Gal}(L/K((X)))` and the Tate
  module $`\lim_n \mu_n(K)`.

## Main results

* {forward}`TauCeti.puiseuxField.exists_le_levelFiniteGalois`: every finite Galois intermediate
  field lies in a level.
* {forward}`TauCeti.puiseuxField.final_levelFunctor`: the levels are cofinal.
* {forward}`TauCeti.puiseuxField.limit_ext`: a point of the limit is determined by its level
  components.
* {forward}`TauCeti.puiseuxField.proj_limitEquivTateModule`: the level-$`n` component of the image
  of a point is the root of unity of its level-$`n` component.
* {forward}`TauCeti.puiseuxField.limitEquivTateModule_continuousMulEquivToLimit`: composed with
  Mathlib's {name}`InfiniteGalois.continuousMulEquivToLimit`, the isomorphism is
  {forward_lean (ns := TauCeti.puiseuxField)}`galEquivTateModule`.
-/

public section

open CategoryTheory IntermediateField InfiniteGalois Opposite
open scoped LaurentSeries

namespace TauCeti.puiseuxField

variable {K : Type*} [Field K]

variable (K) in
/-- The level $`K((t^{1/n}))`, as a finite Galois intermediate field of the Puiseux field over
{lean}`K⸨X⸩`, when {lean}`K` contains a primitive {lean}`n`-th root of unity. -/
-- The body is exposed so that `Gal(levelFiniteGalois K n/K⸨X⸩)`, the component type of the Galois
-- limit, is `Gal(level K n/K⸨X⸩)` by definition, the domain of `levelGalEquivRootsOfUnity`.
@[expose] noncomputable def levelFiniteGalois (n : ℕ+) [HasEnoughRootsOfUnity K n] :
    FiniteGaloisIntermediateField K⸨X⸩ (puiseuxField K) where
  toIntermediateField := level K n
  finiteDimensional := (levelPowerBasis K n).finite

/-- The underlying intermediate field of {lean}`levelFiniteGalois K n` is level {lean}`n`. -/
@[simp]
theorem toIntermediateField_levelFiniteGalois (n : ℕ+) [HasEnoughRootsOfUnity K n] :
    (levelFiniteGalois K n).toIntermediateField = level K n :=
  (rfl)

/-- Level {lean}`n` lies in level {lean}`m` exactly when $`n \mid m`. -/
theorem levelFiniteGalois_le_levelFiniteGalois_iff {n m : ℕ+} [HasEnoughRootsOfUnity K n]
    [HasEnoughRootsOfUnity K m] :
    levelFiniteGalois K n ≤ levelFiniteGalois K m ↔ n ∣ m := by
  rw [FiniteGaloisIntermediateField.le_iff, toIntermediateField_levelFiniteGalois,
    toIntermediateField_levelFiniteGalois, level_le_level_iff]

variable [∀ n : ℕ+, HasEnoughRootsOfUnity K n]

/-- *Cofinality of the levels.* Every finite Galois intermediate field of the Puiseux field over
{lean}`K⸨X⸩` lies in some level. -/
theorem exists_le_levelFiniteGalois (L : FiniteGaloisIntermediateField K⸨X⸩ (puiseuxField K)) :
    ∃ n : ℕ+, L ≤ levelFiniteGalois K n :=
  L.toIntermediateField.exists_le_level.imp fun _ h ↦
    (FiniteGaloisIntermediateField.le_iff ..).mpr h

variable (K) in
/-- The levels as a functor from ramification indices, ordered by divisibility, to the finite
Galois intermediate fields of the Puiseux field over {lean}`K⸨X⸩`. -/
noncomputable def levelFunctor :
    RamificationIndex ⥤ FiniteGaloisIntermediateField K⸨X⸩ (puiseuxField K) :=
  Monotone.functor (f := fun n ↦ levelFiniteGalois K n.toPNat) fun _ _ h ↦
    levelFiniteGalois_le_levelFiniteGalois_iff.mpr h

/-- The functor {lean}`levelFunctor K` sends a ramification index to its level. -/
@[simp]
theorem levelFunctor_obj (n : RamificationIndex) :
    (levelFunctor K).obj n = levelFiniteGalois K n.toPNat :=
  (rfl)

/-- *The levels are cofinal.* The functor {lean}`levelFunctor K` is final, so limits over the
opposite of the finite Galois intermediate fields may be computed over the levels alone. -/
instance final_levelFunctor : (levelFunctor K).Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun L ↦ (exists_le_levelFiniteGalois L).elim fun n h ↦ ⟨⟨n⟩, ⟨homOfLE h⟩⟩)
    fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

/-- A point of the limit $`\lim_L \operatorname{Gal}(L/K((X)))` over the finite Galois intermediate
fields $`L` is determined by its components at the levels. -/
theorem limit_ext {g g' : ProfiniteGrp.limit (asProfiniteGaloisGroupFunctor K⸨X⸩ (puiseuxField K))}
    (h : ∀ n : ℕ+, proj (levelFiniteGalois K n) g = proj (levelFiniteGalois K n) g') : g = g' := by
  -- Both points come from Galois automorphisms, which agree on every level and hence everywhere,
  -- since the levels exhaust the Puiseux field.
  obtain ⟨σ, rfl⟩ := (continuousMulEquivToLimit K⸨X⸩ (puiseuxField K)).surjective g
  obtain ⟨σ', rfl⟩ := (continuousMulEquivToLimit K⸨X⸩ (puiseuxField K)).surjective g'
  refine congrArg _ (AlgEquiv.ext fun x ↦ ?_)
  obtain ⟨n, hn⟩ := exists_mem_range_levelEmbedding x
  have hx : x ∈ (levelFiniteGalois K n).toIntermediateField := by
    rwa [toIntermediateField_levelFiniteGalois, mem_level_iff]
  have := congrArg (fun τ ↦ (τ ⟨x, hx⟩ : puiseuxField K)) (h n)
  rw [continuousMulEquivToLimit_apply, continuousMulEquivToLimit_apply, proj_algEquivToLimit,
    proj_algEquivToLimit] at this
  simpa only [AlgEquiv.restrictNormalHom_apply] using this

variable (K) in
/-- *The Galois limit is the Tate module.* Mathlib's limit $`\lim_L \operatorname{Gal}(L/K((X)))`
over the finite Galois intermediate fields $`L` of the Puiseux field is isomorphic, as a topological
group, to the Tate module $`\lim_n \mu_n(K)`. The level-$`n` component of the image of a point is
the root of unity of its level-$`n` component
({forward}`TauCeti.puiseuxField.proj_limitEquivTateModule`). -/
noncomputable def limitEquivTateModule :
    ProfiniteGrp.limit (asProfiniteGaloisGroupFunctor K⸨X⸩ (puiseuxField K)) ≃ₜ*
      PrimeToPTateModule 1 K :=
  (continuousMulEquivToLimit K⸨X⸩ (puiseuxField K)).symm.trans (galEquivTateModule K)

/-- Composed with Mathlib's isomorphism of topological groups from $`\operatorname{Gal}(P/K((X)))`
to $`\lim_L \operatorname{Gal}(L/K((X)))` ({name}`InfiniteGalois.continuousMulEquivToLimit`), the
isomorphism {name}`limitEquivTateModule` is {name}`galEquivTateModule`. -/
theorem limitEquivTateModule_continuousMulEquivToLimit (σ : Gal(puiseuxField K/K⸨X⸩)) :
    limitEquivTateModule K (continuousMulEquivToLimit K⸨X⸩ (puiseuxField K) σ) =
      galEquivTateModule K σ := by
  rw [limitEquivTateModule, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply]

/-- The inverse of {name}`limitEquivTateModule` sends {lean}`ζ` to the point of the limit given by
the Kummer automorphism of {lean}`ζ`. -/
theorem limitEquivTateModule_symm_apply (ζ : PrimeToPTateModule 1 K) :
    (limitEquivTateModule K).symm ζ =
      continuousMulEquivToLimit K⸨X⸩ (puiseuxField K) (kummer K ζ) := by
  rw [ContinuousMulEquiv.symm_apply_eq, limitEquivTateModule_continuousMulEquivToLimit,
    galEquivTateModule_kummer]

/-- The level-{lean}`n` component of the image of a point of the limit under
{name}`limitEquivTateModule` is the root of unity attached by {name}`levelGalEquivRootsOfUnity` to
its level-{lean}`n` component. -/
theorem proj_limitEquivTateModule
    (g : ProfiniteGrp.limit (asProfiniteGaloisGroupFunctor K⸨X⸩ (puiseuxField K))) (n : ℕ+) :
    PrimeToPTateModule.proj ⟨n, n.ne_zero, Nat.coprime_one_right _⟩ (limitEquivTateModule K g) =
      levelGalEquivRootsOfUnity K n (proj (levelFiniteGalois K n) g) := by
  obtain ⟨σ, rfl⟩ := (continuousMulEquivToLimit K⸨X⸩ (puiseuxField K)).surjective g
  rw [limitEquivTateModule_continuousMulEquivToLimit, proj_galEquivTateModule,
    continuousMulEquivToLimit_apply, proj_algEquivToLimit]
  -- `levelFiniteGalois K n` is level `n` by definition.
  rfl

end TauCeti.puiseuxField
