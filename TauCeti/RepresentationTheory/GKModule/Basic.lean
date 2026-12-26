/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Quotient
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Isotypic
public import TauCeti.RepresentationTheory.LieHom
import scripts.DocRoles

set_option doc.verso true

/-!
# $`(\mathfrak{g}, K)`-modules

Let $`\mathfrak{g}` be a Lie algebra over a field $`k` and let a group $`K` act on $`\mathfrak{g}`
by Lie algebra endomorphisms through a representation $`\operatorname{Ad}`
({name}`Representation.IsLieAction` for $`\operatorname{Ad}`, from
{module}`TauCeti.RepresentationTheory.LieHom`); the definitions only use that $`K` is a monoid. A
$`(\mathfrak{g}, K)`-module is a $`\mathfrak{g}`-module $`V` (a Lie module over $`k`) with a
representation {forward (full := TauCeti.GKModule.ρ)}`ρ` of $`K` on $`V` which is covariant,
$`\rho(g)([x, v]) = [\operatorname{Ad}(g)(x), \rho(g)(v)]`, and locally finite: every vector is
$`K`-finite ({name}`Representation.IsGFinite`), that is, its orbit spans a finite-dimensional
subspace.

This file records the algebraic part of the theory, which needs neither a topology nor a Lie group
structure on $`K`. For a real reductive group with maximal compact subgroup $`K` and complexified
Lie algebra $`\mathfrak{g}`, a $`(\mathfrak{g}, K)`-module in the sense of harmonic analysis also
asks that $`K` act smoothly on each finite-dimensional $`K`-stable subspace with differential the
action of $`\operatorname{Lie} K \subseteq \mathfrak{g}`. That condition is the further predicate
{name (scope := "TauCeti.RepresentationTheory.GKModule.Compatible")}`TauCeti.GKModule.IsCompatible`
on a {forward}`TauCeti.GKModule`
({module -checked}`TauCeti.RepresentationTheory.GKModule.Compatible`); nothing below uses it.

## Main definitions

* {forward}`TauCeti.GKModule` for $`\operatorname{Ad}` and $`V`: a $`(\mathfrak{g}, K)`-module
  structure on the $`\mathfrak{g}`-module $`V`.
* {forward}`TauCeti.GKSubmodule` of $`M`: a $`(\mathfrak{g}, K)`-submodule, a Lie submodule stable
  under $`K`.
* {forward}`TauCeti.GKModule.submodule`, {forward}`TauCeti.GKModule.quotient`: the
  $`(\mathfrak{g}, K)`-module structures on a $`(\mathfrak{g}, K)`-submodule and on the quotient by
  it.
* {forward}`TauCeti.GKModule.directSum`: the direct sum of a family of $`(\mathfrak{g}, K)`-modules.
* {forward}`TauCeti.GKModule.IsHarishChandraModule`: admissible and finitely generated over
  $`\mathfrak{g}`, that is, over the enveloping algebra $`U(\mathfrak{g})`.

Isotypic components, multiplicities and admissibility only involve the action of $`K`, so they are
stated for representations: the $`\sigma`-isotypic component of $`M` is
{name}`Representation.isotypicComponent` of {forward}`TauCeti.GKModule.ρ` and $`\sigma`
({module}`TauCeti.RepresentationTheory.Isotypic`), which is
$`K`-stable but not $`\mathfrak{g}`-stable in general since $`\mathfrak{g}` moves $`K`-types; the
multiplicity of $`\sigma` is {name}`Representation.multiplicity` of {forward}`TauCeti.GKModule.ρ`
and $`\sigma`, the dimension of
$`\operatorname{Hom}_K(\sigma, V)`; and $`M` is admissible when its $`K`-action has finite
multiplicities, {name}`Representation.HasFiniteMultiplicities` for the action
{forward}`TauCeti.GKModule.ρ` of $`M` ({module}`TauCeti.RepresentationTheory.Admissible`).

## Main statements

* {forward}`Representation.IsGFinite.lie`: for a finite-dimensional $`\mathfrak{g}` and a covariant
  representation of $`K`, the $`K`-finite vectors are stable under $`\mathfrak{g}`.
* {forward}`TauCeti.GKModule.hasFiniteMultiplicities_submodule`,
  {forward}`TauCeti.GKModule.hasFiniteMultiplicities_directSum`: admissibility passes to
  $`(\mathfrak{g}, K)`-submodules and to finite direct sums.
* {forward}`TauCeti.GKModule.isHarishChandraModule_of_finiteDimensional`: a finite-dimensional
  $`(\mathfrak{g}, K)`-module is a Harish-Chandra module.

## References

* J. Bernstein and B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, Israel J.
  Math. 199 (2014), 45–111, §4.1.
* N. R. Wallach, _Real Reductive Groups I_, Academic Press (1988), Chapter 3.
-/

public section

namespace TauCeti

open Representation

universe v

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]

/-- A *$`(\mathfrak{g}, K)`-module* structure on a {lean}`𝔤`-module {lean}`V`, for a monoid
{lean}`K` acting on the Lie algebra {lean}`𝔤` by Lie algebra endomorphisms through {lean}`Ad`: a
representation {forward (full := TauCeti.GKModule.ρ)}`ρ` of {lean}`K` on {lean}`V` with
$`\rho(g)([x, v]) = [\operatorname{Ad}(g)(x), \rho(g)(v)]`, under which every vector is
{lean}`K`-finite. -/
structure GKModule (Ad : Representation k K 𝔤) [IsLieAction Ad] (V : Type v) [AddCommGroup V]
    [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V] where
  /-- The action of {lean}`K`. -/
  ρ : Representation k K V
  /-- The action of {lean}`K` is covariant for the actions of {lean}`K` on {lean}`𝔤` and of
  {lean}`𝔤` on {lean}`V`. -/
  map_lie (g : K) (x : 𝔤) (v : V) : ρ g ⁅x, v⁆ = ⁅Ad g x, ρ g v⁆
  /-- Every vector is {lean}`K`-finite. -/
  isGFinite (v : V) : ρ.IsGFinite v

/-- *{lean}`K`-finite vectors are stable under {lean}`𝔤`.* Let {lean}`𝔤` be finite-dimensional and
{lean}`ρ` a representation of {lean}`K` on a {lean}`𝔤`-module {lean}`V`, covariant for {lean}`Ad`.
If {lean}`v` is {lean}`K`-finite then so is {lean}`⁅x, v⁆`: its orbit lies in the span of the
brackets of a basis of {lean}`𝔤` with the orbit of {lean}`v`. -/
theorem _root_.Representation.IsGFinite.lie [FiniteDimensional k 𝔤] {Ad : Representation k K 𝔤}
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
    {ρ : Representation k K V} (h : ∀ g x v, ρ g ⁅x, v⁆ = ⁅Ad g x, ρ g v⁆) {v : V}
    (hv : ρ.IsGFinite v) (x : 𝔤) : ρ.IsGFinite ⁅x, v⁆ := by
  let b := Module.finBasis k 𝔤
  let O := Submodule.span k (Set.range fun g : K ↦ ρ g v)
  -- The orbit span `O` is finite-dimensional, hence so is the supremum of its images below.
  have : FiniteDimensional k O := (isGFinite_iff _ _).1 hv
  refine IsGFinite.of_forall_apply_mem (W := ⨆ j, O.map (LieModule.toEnd k 𝔤 V (b j))) fun g ↦ ?_
  rw [h, ← b.sum_repr (Ad g x), sum_lie]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [smul_lie]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩)))

variable {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type v} [AddCommGroup V]
  [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- A $`(\mathfrak{g}, K)`-module structure is determined by its action of {lean}`K`. -/
@[ext]
theorem GKModule.ext {M M' : GKModule Ad V} (h : M.ρ = M'.ρ) : M = M' := by
  cases M
  cases M'
  cases h
  rfl

/-- A *$`(\mathfrak{g}, K)`-submodule* of a $`(\mathfrak{g}, K)`-module: a Lie submodule stable
under {lean}`K`. -/
structure GKSubmodule (M : GKModule Ad V) where
  /-- The underlying Lie submodule. -/
  toLieSubmodule : LieSubmodule k 𝔤 V
  /-- The submodule is stable under {lean}`K`. -/
  apply_mem (g : K) {v : V} : v ∈ toLieSubmodule → M.ρ g v ∈ toLieSubmodule

namespace GKSubmodule

variable {M : GKModule Ad V}

theorem toLieSubmodule_injective :
    Function.Injective (toLieSubmodule : GKSubmodule M → LieSubmodule k 𝔤 V) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

/-- A $`(\mathfrak{g}, K)`-submodule is determined by its underlying Lie submodule. -/
@[simp]
theorem toLieSubmodule_inj {N N' : GKSubmodule M} :
    N.toLieSubmodule = N'.toLieSubmodule ↔ N = N' :=
  toLieSubmodule_injective.eq_iff

instance instSetLike : SetLike (GKSubmodule M) V where
  coe N := N.toLieSubmodule
  coe_injective := SetLike.coe_injective.comp toLieSubmodule_injective

@[simp]
theorem mem_toLieSubmodule {N : GKSubmodule M} {v : V} : v ∈ N.toLieSubmodule ↔ v ∈ N :=
  Iff.rfl

@[ext]
theorem ext {N N' : GKSubmodule M} (h : ∀ v, v ∈ N ↔ v ∈ N') : N = N' :=
  SetLike.ext h

/-- $`(\mathfrak{g}, K)`-submodules are ordered by inclusion. -/
instance instPartialOrder : PartialOrder (GKSubmodule M) :=
  PartialOrder.ofSetLike (GKSubmodule M)

/-- The inclusion order on $`(\mathfrak{g}, K)`-submodules is that of their Lie submodules. -/
@[simp]
theorem toLieSubmodule_le_toLieSubmodule {N N' : GKSubmodule M} :
    N.toLieSubmodule ≤ N'.toLieSubmodule ↔ N ≤ N' :=
  Iff.rfl

/-- The zero $`(\mathfrak{g}, K)`-submodule. -/
instance instBot : Bot (GKSubmodule M) :=
  ⟨⟨⊥, fun g v hv ↦ by rw [(LieSubmodule.mem_bot v).1 hv, map_zero]; exact zero_mem _⟩⟩

/-- The whole module as a $`(\mathfrak{g}, K)`-submodule. -/
instance instTop : Top (GKSubmodule M) :=
  ⟨⟨⊤, fun _ _ _ ↦ LieSubmodule.mem_top _⟩⟩

@[simp]
theorem toLieSubmodule_bot : (⊥ : GKSubmodule M).toLieSubmodule = ⊥ :=
  (rfl)

@[simp]
theorem toLieSubmodule_top : (⊤ : GKSubmodule M).toLieSubmodule = ⊤ :=
  (rfl)

@[simp]
theorem mem_bot {v : V} : v ∈ (⊥ : GKSubmodule M) ↔ v = 0 :=
  LieSubmodule.mem_bot v

@[simp]
theorem mem_top (v : V) : v ∈ (⊤ : GKSubmodule M) :=
  LieSubmodule.mem_top v

/-- {lean}`(⊥ : GKSubmodule M)` and {lean}`(⊤ : GKSubmodule M)` are the least and greatest
$`(\mathfrak{g}, K)`-submodules. -/
instance instBoundedOrder : BoundedOrder (GKSubmodule M) where
  bot_le N v hv := by
    rw [mem_bot.1 hv]
    exact mem_toLieSubmodule.1 (zero_mem _)
  le_top _ v _ := mem_top v

/-- A nonzero $`(\mathfrak{g}, K)`-module has {lean}`(⊥ : GKSubmodule M) ≠ ⊤`. -/
instance instNontrivial [Nontrivial V] : Nontrivial (GKSubmodule M) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (mem_bot.1 (h ▸ mem_top v))⟩⟩

/-- The subrepresentation of {lean}`K` underlying a $`(\mathfrak{g}, K)`-submodule. -/
def toSubrepresentation (N : GKSubmodule M) : Subrepresentation M.ρ where
  toSubmodule := N.toLieSubmodule.toSubmodule
  apply_mem_toSubmodule g _ hv := N.apply_mem g hv

@[simp]
theorem mem_toSubrepresentation {N : GKSubmodule M} {v : V} :
    v ∈ N.toSubrepresentation ↔ v ∈ N :=
  Iff.rfl

end GKSubmodule

namespace GKModule

variable (M : GKModule Ad V)

/-! ### Submodules and quotients -/

section SubQuotient

variable (N : GKSubmodule M)

/-- The $`(\mathfrak{g}, K)`-module structure on a $`(\mathfrak{g}, K)`-submodule. -/
def submodule : GKModule Ad N.toLieSubmodule where
  ρ := N.toSubrepresentation.toRepresentation
  map_lie g x v := Subtype.ext (M.map_lie g x v)
  isGFinite v := (N.toSubrepresentation.isGFinite_toRepresentation_iff v).2 (M.isGFinite v)

@[simp]
theorem submodule_ρ_apply_coe (g : K) (v : N.toLieSubmodule) :
    (((M.submodule N).ρ g v : N.toLieSubmodule) : V) = M.ρ g v :=
  (rfl)

/-- The $`(\mathfrak{g}, K)`-module structure on the quotient by a $`(\mathfrak{g}, K)`-submodule.
-/
def quotient : GKModule Ad (V ⧸ N.toLieSubmodule) where
  ρ := M.ρ.quotient N.toLieSubmodule.toSubmodule fun g _ hv ↦ N.apply_mem g hv
  map_lie g x v := by
    induction v using Submodule.Quotient.induction_on with | H v => ?_
    -- Here `ρ` is `Representation.quotient` on `V ⧸ N.toLieSubmodule.toSubmodule`, applied to
    -- elements of the Lie quotient `V ⧸ N.toLieSubmodule`, which carries the same module structure
    -- only up to unfolding, so `simp` cannot use `Representation.quotient_apply` here. Both sides
    -- reduce by definition (of `mapQ` and of the quotient bracket) to `mk` applied to the two
    -- sides of `M.map_lie g x v`.
    exact congrArg (Submodule.Quotient.mk (p := N.toLieSubmodule.toSubmodule)) (M.map_lie g x v)
  isGFinite v := by
    induction v using Submodule.Quotient.induction_on with | H v => ?_
    have := (isGFinite_iff _ _).1 (M.isGFinite v)
    exact IsGFinite.of_apply_eq N.toLieSubmodule.toSubmodule.mkQ (u := fun g ↦ M.ρ g v)
      fun g ↦ by simp

@[simp]
theorem quotient_ρ_apply_mk (g : K) (v : V) :
    (M.quotient N).ρ g (LieSubmodule.Quotient.mk v) = LieSubmodule.Quotient.mk (M.ρ g v) :=
  (rfl)

end SubQuotient

/-! ### Direct sums -/

section DirectSum

open DirectSum

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule 𝔤 (V i)] [∀ i, LieModule k 𝔤 (V i)]

/-- The $`(\mathfrak{g}, K)`-module structure on a direct sum of $`(\mathfrak{g}, K)`-modules. Every
vector of the direct sum has finitely many nonzero components, so the family may be infinite. -/
noncomputable def directSum (M : ∀ i, GKModule Ad (V i)) : GKModule Ad (⨁ i, V i) where
  ρ := Representation.directSum fun i ↦ (M i).ρ
  map_lie g x v := by
    ext i
    simp [(M i).map_lie]
  isGFinite v := by
    classical
    induction v using DirectSum.induction_on with
    | zero => exact IsGFinite.zero
    | of i v =>
      have := (isGFinite_iff _ _).1 ((M i).isGFinite v)
      exact IsGFinite.of_apply_eq (lof k ι V i) (u := fun g ↦ (M i).ρ g v) fun g ↦ by
        simp [lof_eq_of]
    | add v v' hv hv' => exact hv.add hv'

@[simp]
theorem directSum_ρ_apply_apply (M : ∀ i, GKModule Ad (V i)) (g : K) (v : ⨁ i, V i) (i : ι) :
    (directSum M).ρ g v i = (M i).ρ g (v i) := by
  simp [directSum]

end DirectSum

/-! ### Admissible and Harish-Chandra modules -/

variable {M} in
/-- A $`(\mathfrak{g}, K)`-submodule of an admissible module is admissible. -/
theorem hasFiniteMultiplicities_submodule (hM : M.ρ.HasFiniteMultiplicities)
    (N : GKSubmodule M) : (M.submodule N).ρ.HasFiniteMultiplicities :=
  hM.subrepresentation N.toSubrepresentation

/-- A finite direct sum of admissible $`(\mathfrak{g}, K)`-modules is admissible. -/
theorem hasFiniteMultiplicities_directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, LieRingModule 𝔤 (V i)]
    [∀ i, LieModule k 𝔤 (V i)]
    {M : ∀ i, GKModule Ad (V i)} (hM : ∀ i, (M i).ρ.HasFiniteMultiplicities) :
    (directSum M).ρ.HasFiniteMultiplicities :=
  HasFiniteMultiplicities.directSum hM

/-- A *Harish-Chandra module* is an admissible $`(\mathfrak{g}, K)`-module that is finitely
generated over {lean}`𝔤`, that is, generated by a finite set as a module over the enveloping algebra
$`U(\mathfrak{g})`. The Harish-Chandra modules of harmonic analysis on a real reductive group are
those that are moreover compatible with the Lie group structure of {lean}`K`,
{name (scope := "TauCeti.RepresentationTheory.GKModule.Compatible")}`TauCeti.GKModule.IsCompatible`.
-/
def IsHarishChandraModule : Prop :=
  M.ρ.HasFiniteMultiplicities ∧ ∃ s : Finset V, LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤

/-- A Harish-Chandra module is an admissible $`(\mathfrak{g}, K)`-module generated over {lean}`𝔤` by
a finite set. -/
theorem isHarishChandraModule_iff :
    M.IsHarishChandraModule ↔
      M.ρ.HasFiniteMultiplicities ∧ ∃ s : Finset V, LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤ :=
  Iff.rfl

variable {M} in
/-- A Harish-Chandra module is admissible. -/
theorem IsHarishChandraModule.hasFiniteMultiplicities (hM : M.IsHarishChandraModule) :
    M.ρ.HasFiniteMultiplicities :=
  hM.1

variable {M} in
/-- A Harish-Chandra module is generated over {lean}`𝔤` by a finite set. -/
theorem IsHarishChandraModule.exists_lieSpan_eq_top (hM : M.IsHarishChandraModule) :
    ∃ s : Finset V, LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤ :=
  hM.2

/-- A finite-dimensional $`(\mathfrak{g}, K)`-module is a Harish-Chandra module. -/
theorem isHarishChandraModule_of_finiteDimensional [FiniteDimensional k V] :
    M.IsHarishChandraModule := by
  classical
  refine ⟨M.ρ.hasFiniteMultiplicities_of_finiteDimensional, ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  refine ⟨s, eq_top_iff.2 fun v _ ↦ ?_⟩
  exact LieSubmodule.submodule_span_le_lieSpan (hs ▸ Submodule.mem_top)

end GKModule

end TauCeti
