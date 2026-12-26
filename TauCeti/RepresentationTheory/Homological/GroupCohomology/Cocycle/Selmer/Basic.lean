/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.Matrix.Module
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer modules of cocycles

Let $`G` be a topological group (a topological space with a multiplication suffices), $`O` a
commutative ring, $`A` an $`O`-algebra and $`\rho : G \to A` a map, typically a matrix
representation $`G \to M_n(O)`. For an $`A`-module $`V`, a $`\rho`-cocycle is a map $`c : G \to V`
with $`c(g \cdot h) = c(g) + \rho(g) \cdot c(h)`. A _relation_ is a finitely supported function $`R`
from $`G` to $`A`, and $`c` _obeys_ $`R` when $`\sum_g R(g) \cdot c(g) = 0`, that is when Mathlib's
{name}`Finsupp.linearCombination` applied to A, c and R vanishes. For a set $`X \subseteq G` and a
set $`L` of relations, the *Selmer module* $`\operatorname{Sel}(\rho, X, L; V)`
({forward}`TauCeti.cocycleSelmerModule` applied to O, V, ρ, X, L) is the $`O`-module of the locally
constant $`\rho`-cocycles $`c : G \to V` that vanish on $`X` and obey every relation of $`L`. The
cocycle identity is Mathlib's
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree")}`groupCohomology.IsCocycle₁`
for $`G` acting on $`V` through $`\rho`; that action is not an instance here, since $`\rho` is an
arbitrary map and the coefficients $`V` vary while $`\rho` and the relations stay fixed.

In the arithmetic application $`G = \operatorname{Gal}(\Omega/E)` for a number field $`E` inside a
field $`\Omega`, $`\rho : G \to M_n(O)`, $`V = B^n` for an $`O`-module $`B`, with $`M_n(O)` acting
on $`B^n` by Mathlib's {name}`Matrix.Module.matrixModule`, and $`X` is the union of the inertia
groups at the places of $`\Omega` above the finite places of $`E` outside a set $`S`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above")}`TauCeti.GaloisRep.inertiaAbove`):
the members are the locally constant cocycles unramified outside $`S`. The relations carry the
remaining local conditions, for instance $`c(\gamma) = 0` at a single element, or linear conditions
on the restriction of $`c` to a decomposition group. The ring $`O` and the relations are fixed while
the coefficients $`B` vary, typically between $`O/a` and $`K/O` for the fraction field $`K` of $`O`.

This is a module of cocycles, not of cohomology classes. A relation such as $`c(\gamma) = 0` is not
invariant under adding coboundaries, so the module is not the Selmer group of a Selmer structure on
$`H^1`
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic")}`TauCeti.ContCohomology.SelmerStructure`),
whose local conditions are subgroups of local cohomology groups. In the module-theoretic language of
{name (scope := "TauCeti.LinearAlgebra.SelmerData.Basic")}`TauCeti.SelmerData` it is the Selmer
module on the module of locally constant $`\rho`-cocycles, with the evaluations at the elements of
$`X` and the maps $`c \mapsto \sum_g R(g) \cdot c(g)` for $`R \in L` as localisation maps to $`V`,
and zero local conditions. Classes and cocycles meet in the vanishing conditions: where $`\rho` is
trivial on a subgroup $`I`, a cocycle vanishing on $`I` is the cocycle form of the unramified local
condition at $`I`
({module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified`).

Conditions of parity are relations too. For a map $`\sigma : G \to G` and a scalar $`a \in A`, the
_eigen-relations_ $`\operatorname{single}(\sigma(g), 1) - \operatorname{single}(g, a)`
({forward}`TauCeti.cocycleEigenRelations` applied to σ and a) are obeyed exactly by the maps with
$`c(\sigma(g)) = a \cdot c(g)`. If $`\sigma` is a continuous multiplicative involution preserving
$`\rho` and $`X`, as conjugation by a complex conjugation is on a Galois group, then for every
member $`c` of the Selmer module without relations the even part $`c + c \circ \sigma` obeys the
eigen-relations for $`1` and the odd part $`c - c \circ \sigma` obeys those for $`-1`. The two parts
add up to $`2 \cdot c`, not to $`c`: only when $`2` is invertible on $`V` do their halves split $`c`
into an even and an odd member.

Every defining condition is a condition on the values of $`c`, so an injective $`A`-linear map
$`f : V \to W` of coefficients preserves and reflects membership
({forward}`TauCeti.comp_mem_cocycleSelmerModule_iff`). If moreover $`f` maps onto the $`a`-torsion
of $`W`, composition with $`f` identifies $`\operatorname{Sel}(\rho, X, L; V)` with the $`a`-torsion
of $`\operatorname{Sel}(\rho, X, L; W)`. For a domain $`O` with fraction field $`K` and $`a \ne 0`,
division by $`a` embeds $`O/a` onto the $`a`-torsion of $`K/O`, so the Selmer module with
coefficients $`(O/a)^n` has the length of the $`a`-torsion of the one with coefficients $`(K/O)^n`,
and at most the length of the latter, the *divisible Selmer length*.

## Main definitions

* {forward}`TauCeti.cocycleSelmerModule` applied to O, V, ρ, X, L: the Selmer module of cocycles.
* {forward}`TauCeti.cocycleSelmerModuleMap` applied to O, ρ, X, L, f: composition with an
  $`A`-linear map $`f : V \to W` of coefficients.
* {forward}`TauCeti.cocycleEigenRelations` applied to σ and a: the relations
  $`\operatorname{single}(\sigma(g), 1) - \operatorname{single}(g, a)` expressing
  $`c(\sigma(g)) = a \cdot c(g)`.

## Main results

* {forward}`TauCeti.mem_cocycleSelmerModule_iff`: the defining conditions.
* {forward}`TauCeti.cocycleSelmerModule_anti`: fewer vanishing conditions and fewer relations give a
  larger module.
* {forward}`TauCeti.sub_mem_cocycleSelmerModule`: the Selmer module is closed under subtraction,
  also over a semiring $`O`.
* {forward}`TauCeti.mem_cocycleSelmerModule_insert_iff`: adding a relation adds the condition that
  the cocycle obeys it.
* {forward}`TauCeti.smul_sub_mem_cocycleSelmerModule`: for multiplicative $`\rho`, the coboundaries
  $`g \mapsto \rho g \cdot v - v` are cocycles.
* {forward}`TauCeti.isTorsion_cocycleSelmerModule`: on a compact space $`G`, the Selmer module with
  values in a torsion $`O`-module is a torsion $`O`-module.
* {forward}`TauCeti.comp_mem_cocycleSelmerModule_iff`,
  {forward}`TauCeti.cocycleSelmerModule_eq_comap`: an injective map of coefficients preserves and
  reflects membership.
* {forward}`TauCeti.mem_cocycleSelmerModule_cocycleEigenRelations_iff`: membership with the
  eigen-relations of $`\sigma` for $`a` means membership without relations and
  $`c(\sigma(g)) = a \cdot c(g)`.
* {forward}`TauCeti.comp_mem_cocycleSelmerModule_of_map_mul`: precomposition with a continuous
  multiplicative map preserving $`\rho` and $`X`.
* {forward}`TauCeti.add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one`,
  {forward}`TauCeti.sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one`: for a
  continuous multiplicative involution $`\sigma` preserving $`\rho` and $`X`, the even part
  $`c + c \circ \sigma` and the odd part $`c - c \circ \sigma` of a member $`c`.
* {forward}`TauCeti.range_cocycleSelmerModuleMap`: for $`f` injective onto the $`a`-torsion of $`W`,
  composition with $`f` maps $`\operatorname{Sel}(\rho, X, L; V)` onto the $`a`-torsion of
  $`\operatorname{Sel}(\rho, X, L; W)`.
* {forward}`TauCeti.length_cocycleSelmerModule_eq_length_torsionBy` and
  {forward}`TauCeti.length_cocycleSelmerModule_le_of_injective`: the corresponding statements on
  lengths.
* {forward}`TauCeti.range_restrictScalars_mapMatrixModule`: if $`f : M \to N` has image the
  $`a`-torsion of $`N`, then $`f` applied in each coordinate has image the $`a`-torsion of $`N^n`.
* {forward}`TauCeti.range_cocycleSelmerModuleMap_mapMatrixModule`: for $`\rho : G \to M_n(O)` and
  $`f : M \to N` injective onto the $`a`-torsion of $`N`, such as $`O/a \to B`, composition with
  $`f` in each coordinate maps $`\operatorname{Sel}(\rho, X, L; M^n)` onto the $`a`-torsion of
  $`\operatorname{Sel}(\rho, X, L; N^n)`.
* {forward}`TauCeti.length_cocycleSelmerModule_quotient_eq_length_torsionBy` and
  {forward}`TauCeti.length_cocycleSelmerModule_quotient_le`: for $`\rho : G \to M_n(O)` over a
  domain $`O` with fraction field $`K` and $`a \ne 0`, the length with coefficients $`(O/a)^n` is
  that of the $`a`-torsion with coefficients $`(K/O)^n`, and at most the length with coefficients
  $`(K/O)^n`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter 1: the comparison of $`H^1` with coefficients $`W[a]` and the $`a`-torsion of
  $`H^1` with coefficients $`W`, of which the comparison here is the cocycle form.

## Provenance

The definition and the comparison of torsion and divisible coefficients follow the statements of
the source's definition of the Selmer module (src/Lib/GaloisRep/Main/SelmerModules.lean) and the
source's theorem on the range of the map of Selmer modules induced by an injective map, the
source's bound of the Selmer length by the divisible quotient
(src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which concern
$`\operatorname{Gal}(\Omega/E)`, matrix representations and a discrete valuation ring $`O`.
*Adapted, not copied*: here $`\rho` takes values in any $`O`-algebra acting on the coefficients,
$`G` is any topological space with a multiplication and the vanishing conditions are on an arbitrary
subset of it, and the comparison is stated for any injective map onto the $`a`-torsion, and for
$`O/a \to K/O` over any domain $`O`.
-/

public section

open Function Submodule

namespace TauCeti

section Definition

variable {G : Type*} [Mul G] [TopologicalSpace G] (O : Type*) {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] (V : Type*) [AddCommMonoid V] [Module A V] [Module O V]
  [IsScalarTower O A V]

/-- *The Selmer module of cocycles* $`\operatorname{Sel}(\rho, X, L; V)`: the {lean}`O`-module of
locally constant maps $`c : G \to V` with $`c(g \cdot h) = c(g) + \rho(g) \cdot c(h)`
({lean}`ρ`-cocycles) that vanish on {lean}`X` and obey every relation $`R \in L`, that is
$`\sum_g R(g) \cdot c(g) = 0`. For $`G = \operatorname{Gal}(\Omega/E)`, $`V = B^n` and {lean}`X` the
union of the inertia groups above the places outside a set $`S`
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above")}`TauCeti.GaloisRep.inertiaAbove`),
it is the Selmer module of the cocycles unramified outside $`S` obeying {lean}`L`. -/
def cocycleSelmerModule (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) : Submodule O (G → V) where
  carrier := {c | IsLocallyConstant c ∧ (∀ g h, c (g * h) = c g + ρ g • c h) ∧
    (∀ g ∈ X, c g = 0) ∧ ∀ R ∈ L, Finsupp.linearCombination A c R = 0}
  add_mem' := by
    rintro c c' ⟨hc, hcoc, hX, hL⟩ ⟨hc', hcoc', hX', hL'⟩
    refine ⟨hc.add hc', fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
    · simp only [Pi.add_apply, hcoc, hcoc', smul_add]
      abel
    · simp [hX g hg, hX' g hg]
    · have h₁ := hL R hR
      have h₂ := hL' R hR
      rw [Finsupp.linearCombination_apply] at h₁ h₂ ⊢
      simp only [Pi.add_apply, smul_add, Finsupp.sum_add, h₁, h₂, add_zero]
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro r c ⟨hc, hcoc, hX, hL⟩
    refine ⟨hc.comp (r • ·), fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
    · simp only [Pi.smul_apply, hcoc, smul_add, smul_comm r (ρ g)]
    · simp [hX g hg]
    · have h := hL R hR
      rw [Finsupp.linearCombination_apply] at h ⊢
      simp only [Pi.smul_apply, smul_comm _ r, ← Finsupp.smul_sum, h, smul_zero]

variable {O V} {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V}

/-- Membership in the Selmer module: {lean}`c` is a locally constant {lean}`ρ`-cocycle vanishing on
{lean}`X` and obeying every relation of {lean}`L`. -/
@[simp]
theorem mem_cocycleSelmerModule_iff :
    c ∈ cocycleSelmerModule O V ρ X L ↔ IsLocallyConstant c ∧
      (∀ g h, c (g * h) = c g + ρ g • c h) ∧ (∀ g ∈ X, c g = 0) ∧
        ∀ R ∈ L, Finsupp.linearCombination A c R = 0 :=
  Iff.rfl

/-- A member of the Selmer module is locally constant. -/
theorem isLocallyConstant_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) :
    IsLocallyConstant c :=
  hc.1

/-- A member of the Selmer module is a {lean}`ρ`-cocycle. -/
theorem apply_mul_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) (g h : G) :
    c (g * h) = c g + ρ g • c h :=
  hc.2.1 g h

/-- A member of the Selmer module vanishes on {lean}`X`. -/
theorem apply_eq_zero_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) {g : G}
    (hg : g ∈ X) : c g = 0 :=
  hc.2.2.1 g hg

/-- A member of the Selmer module obeys every relation of {lean}`L`. -/
theorem linearCombination_eq_zero_of_mem_cocycleSelmerModule
    (hc : c ∈ cocycleSelmerModule O V ρ X L) {R : G →₀ A} (hR : R ∈ L) :
    Finsupp.linearCombination A c R = 0 :=
  hc.2.2.2 R hR

/-- *The Selmer module is antitone in the conditions*: dropping vanishing conditions and
relations gives a larger module. -/
theorem cocycleSelmerModule_anti {X' : Set G} {L' : Set (G →₀ A)} (hX : X' ⊆ X) (hL : L' ⊆ L) :
    cocycleSelmerModule O V ρ X L ≤ cocycleSelmerModule O V ρ X' L' :=
  fun _ ⟨hc, hcoc, hX₀, hL₀⟩ ↦ ⟨hc, hcoc, fun g hg ↦ hX₀ g (hX hg), fun R hR ↦ hL₀ R (hL hR)⟩

/-- *Precomposition with a multiplicative map.* If $`\sigma : G \to G` is continuous and
multiplicative, preserves {lean}`ρ` and maps {lean}`X` into itself, then precomposition with
{lean}`σ` maps the Selmer module without relations to itself. -/
theorem comp_mem_cocycleSelmerModule_of_map_mul {σ : G → G} (hmul : ∀ g h, σ (g * h) = σ g * σ h)
    (hσ : Continuous σ) (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X)
    (hc : c ∈ cocycleSelmerModule O V ρ X ∅) : c ∘ σ ∈ cocycleSelmerModule O V ρ X ∅ := by
  obtain ⟨hlc, hcoc, hX₀, -⟩ := hc
  refine ⟨hlc.comp_continuous hσ, fun g h ↦ ?_, fun g hg ↦ hX₀ _ (hX hg), by simp⟩
  simp [hmul, hcoc, hρ]

/-- Adding a relation {lean}`R` to {lean}`L` adds the condition that {lean}`c` obeys {lean}`R`. -/
theorem mem_cocycleSelmerModule_insert_iff {R : G →₀ A} :
    c ∈ cocycleSelmerModule O V ρ X (insert R L) ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ Finsupp.linearCombination A c R = 0 := by
  simp only [mem_cocycleSelmerModule_iff, Set.forall_mem_insert]
  tauto

end Definition

section Coboundary

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] {ρ : G → A}

/-- *Coboundaries are cocycles.* If {lean}`ρ` is multiplicative, then for $`v : V` with
$`g \mapsto \rho g \cdot v` locally constant, the coboundary $`g \mapsto \rho g \cdot v - v` lies in
the Selmer module with no vanishing conditions and no relations. -/
theorem smul_sub_mem_cocycleSelmerModule (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h) {v : V}
    (hv : IsLocallyConstant fun g ↦ ρ g • v) :
    (fun g ↦ ρ g • v - v) ∈ cocycleSelmerModule O V ρ ∅ ∅ := by
  refine ⟨hv.sub (IsLocallyConstant.const v), fun g h ↦ ?_, by simp, by simp⟩
  simp only [hmul, mul_smul, smul_sub]
  abel

/-- *The Selmer module is closed under subtraction*, over any commutative semiring {lean}`O`: the
difference of two members is a member. -/
theorem sub_mem_cocycleSelmerModule {X : Set G} {L : Set (G →₀ A)} {c c' : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (hc' : c' ∈ cocycleSelmerModule O V ρ X L) :
    c - c' ∈ cocycleSelmerModule O V ρ X L := by
  obtain ⟨hlc, hcoc, hX, hL⟩ := hc
  obtain ⟨hlc', hcoc', hX', hL'⟩ := hc'
  refine ⟨hlc.sub hlc', fun g h ↦ ?_, fun g hg ↦ by simp [hX g hg, hX' g hg], fun R hR ↦ ?_⟩
  · simp only [Pi.sub_apply, hcoc, hcoc', smul_sub]
    abel
  · have h₁ := hL R hR
    have h₂ := hL' R hR
    rw [Finsupp.linearCombination_apply] at h₁ h₂ ⊢
    simp only [Pi.sub_apply, smul_sub, Finsupp.sum_sub, h₁, h₂, sub_zero]

end Coboundary

section Eigen

variable {G : Type*} {A : Type*} [Ring A] {V : Type*} [AddCommGroup V] [Module A V]
  {σ : G → G} {a : A} {c : G → V}

/-- *The eigen-relations of a map $`\sigma : G \to G` for a scalar {lean}`a`*: the relations
$`\operatorname{single}(\sigma(g), 1) - \operatorname{single}(g, a)`, for $`g \in G`. A map $`c`
obeys all of them exactly when $`c(\sigma(g)) = a \cdot c(g)` for every $`g`, that is when $`c` is
an eigenvector of precomposition with {lean}`σ` for the eigenvalue {lean}`a`
({forward}`TauCeti.forall_linearCombination_cocycleEigenRelations_eq_zero_iff`). For {lean}`σ` the
conjugation by a complex conjugation, the eigenvalues $`1` and $`-1` cut out the even and the odd
cocycles. -/
noncomputable def cocycleEigenRelations (σ : G → G) (a : A) : Set (G →₀ A) :=
  Set.range fun g ↦ Finsupp.single (σ g) 1 - Finsupp.single g a

/-- A map obeys the eigen-relations of {lean}`σ` for {lean}`a` exactly when
$`c(\sigma(g)) = a \cdot c(g)` for all $`g`. -/
theorem forall_linearCombination_cocycleEigenRelations_eq_zero_iff :
    (∀ R ∈ cocycleEigenRelations σ a, Finsupp.linearCombination A c R = 0) ↔
      ∀ g, c (σ g) = a • c g := by
  simp [cocycleEigenRelations, sub_eq_zero]

variable [Mul G] [TopologicalSpace G] {O : Type*} [CommSemiring O] [Algebra O A] [Module O V]
  [IsScalarTower O A V] {ρ : G → A} {X : Set G}

/-- *Membership with eigen-relations*: {lean}`c` lies in the Selmer module with the eigen-relations
of {lean}`σ` for {lean}`a` exactly when it lies in the Selmer module without relations and
$`c(\sigma(g)) = a \cdot c(g)` for all $`g`. -/
theorem mem_cocycleSelmerModule_cocycleEigenRelations_iff :
    c ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ a) ↔
      c ∈ cocycleSelmerModule O V ρ X ∅ ∧ ∀ g, c (σ g) = a • c g := by
  rw [← forall_linearCombination_cocycleEigenRelations_eq_zero_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, and_true, and_assoc]

/-- *The even part of a cocycle.* If $`\sigma : G \to G` is a continuous multiplicative involution
preserving {lean}`ρ` and mapping {lean}`X` into itself, then for {lean}`c` in the Selmer module
without relations, $`c + c \circ \sigma` obeys the eigen-relations of {lean}`σ` for $`1`: it is
invariant under {lean}`σ`. -/
theorem add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one
    (hmul : ∀ g h, σ (g * h) = σ g * σ h) (hσ : Continuous σ) (hinv : ∀ g, σ (σ g) = g)
    (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X) (hc : c ∈ cocycleSelmerModule O V ρ X ∅) :
    c + c ∘ σ ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ 1) := by
  refine mem_cocycleSelmerModule_cocycleEigenRelations_iff.mpr
    ⟨add_mem hc (comp_mem_cocycleSelmerModule_of_map_mul hmul hσ hρ hX hc), fun g ↦ ?_⟩
  simp [hinv, add_comm]

/-- *The odd part of a cocycle.* If $`\sigma : G \to G` is a continuous multiplicative involution
preserving {lean}`ρ` and mapping {lean}`X` into itself, then for {lean}`c` in the Selmer module
without relations, $`c - c \circ \sigma` obeys the eigen-relations of {lean}`σ` for $`-1`: it is
negated by {lean}`σ`. -/
theorem sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one
    (hmul : ∀ g h, σ (g * h) = σ g * σ h) (hσ : Continuous σ) (hinv : ∀ g, σ (σ g) = g)
    (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X) (hc : c ∈ cocycleSelmerModule O V ρ X ∅) :
    c - c ∘ σ ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ (-1)) := by
  refine mem_cocycleSelmerModule_cocycleEigenRelations_iff.mpr
    ⟨sub_mem_cocycleSelmerModule hc (comp_mem_cocycleSelmerModule_of_map_mul hmul hσ hρ hX hc),
      fun g ↦ ?_⟩
  simp [hinv]

end Eigen

section Torsion

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [Mul G]
  {O : Type*} [CommSemiring O] {A : Type*} [Semiring A] [Algebra O A]
  {V : Type*} [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- On a compact space {lean}`G`, every cocycle in {lean}`TauCeti.cocycleSelmerModule O V ρ X L`
takes finitely many values, so the Selmer module is a torsion {lean}`O`-module whenever {lean}`V`
is.

Adapted from the source's lemma that every member of the Selmer module is killed by a nonzero scalar
in src/New/Congruences/Selmer/Line.lean of grh-lean (commit
72fead102f663d5c7a407964a13dc0cf9d977207). -/
theorem isTorsion_cocycleSelmerModule (ρ : G → A) (X : Set G) (L : Set (G →₀ A))
    (hV : Module.IsTorsion O V) :
    Module.IsTorsion O (cocycleSelmerModule O V ρ X L) := by
  rintro ⟨c, hc⟩
  have := ((mem_cocycleSelmerModule_iff.1 hc).1.range_finite).to_subtype
  obtain ⟨a, ha⟩ := Module.IsTorsion.pi (fun _ : Set.range c ↦ hV) (x := Subtype.val)
  exact ⟨a, Subtype.ext <| funext fun g ↦ congr_fun ha ⟨c g, g, rfl⟩⟩

end Torsion

section Map

variable {G : Type*} [Mul G] [TopologicalSpace G] (O : Type*) {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] {V W U : Type*} [AddCommMonoid V] [Module A V] [Module O V]
  [IsScalarTower O A V] [AddCommMonoid W] [Module A W] [Module O W] [IsScalarTower O A W]
  [AddCommMonoid U] [Module A U] [Module O U] [IsScalarTower O A U]
  {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V} {f : V →ₗ[A] W}

variable {O} in
/-- *Composition with an {lean}`A`-linear map of coefficients preserves the Selmer module.* -/
theorem comp_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) :
    f ∘ c ∈ cocycleSelmerModule O W ρ X L := by
  obtain ⟨hc, hcoc, hX, hL⟩ := hc
  refine ⟨hc.comp f, fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
  · simp [hcoc]
  · simp [hX g hg]
  · rw [← Finsupp.apply_linearCombination, hL R hR, map_zero]

variable {O} in
/-- *An injective map of coefficients preserves and reflects the Selmer module*: for {lean}`f`
injective, $`f \circ c` is a member exactly when {lean}`c` is. -/
theorem comp_mem_cocycleSelmerModule_iff (hf : Injective f) :
    f ∘ c ∈ cocycleSelmerModule O W ρ X L ↔ c ∈ cocycleSelmerModule O V ρ X L := by
  refine ⟨fun ⟨hc, hcoc, hX, hL⟩ ↦ ⟨hc.desc _ _ hf, fun g h ↦ hf ?_, fun g hg ↦ hf ?_,
    fun R hR ↦ hf ?_⟩, comp_mem_cocycleSelmerModule⟩
  · simpa using hcoc g h
  · simpa using hX g hg
  · rw [Finsupp.apply_linearCombination, hL R hR, map_zero]

/-- For an injective map of coefficients $`f : V \to W`, the Selmer module with coefficients
{lean}`V` is the preimage of the one with coefficients {lean}`W` under composition with {lean}`f`.
-/
theorem cocycleSelmerModule_eq_comap (hf : Injective f) :
    cocycleSelmerModule O V ρ X L =
      (cocycleSelmerModule O W ρ X L).comap ((f.restrictScalars O).compLeft G) :=
  Submodule.ext fun _ ↦ (comp_mem_cocycleSelmerModule_iff hf).symm

variable (ρ X L) in
/-- *Functoriality in the coefficients*: composition with an {lean}`A`-linear map $`f : V \to W`, as
an {lean}`O`-linear map $`\operatorname{Sel}(\rho, X, L; V) \to \operatorname{Sel}(\rho, X, L; W)`.
-/
def cocycleSelmerModuleMap (f : V →ₗ[A] W) :
    cocycleSelmerModule O V ρ X L →ₗ[O] cocycleSelmerModule O W ρ X L :=
  ((f.restrictScalars O).compLeft G).restrict fun _ ↦ comp_mem_cocycleSelmerModule

/-- The image of a cocycle under {name}`cocycleSelmerModuleMap` is its composition with {lean}`f`.
-/
@[simp]
theorem coe_cocycleSelmerModuleMap_apply (c : cocycleSelmerModule O V ρ X L) :
    (cocycleSelmerModuleMap O ρ X L f c : G → W) = f ∘ c :=
  (rfl)

variable (ρ X L V) in
/-- Composition with the identity is the identity. -/
@[simp]
theorem cocycleSelmerModuleMap_id :
    cocycleSelmerModuleMap O ρ X L (LinearMap.id : V →ₗ[A] V) = LinearMap.id :=
  (rfl)

/-- Composition with $`g \circ f` is composition with {lean}`f` followed by composition with
{lean}`g`. -/
theorem cocycleSelmerModuleMap_comp (g : W →ₗ[A] U) :
    cocycleSelmerModuleMap O ρ X L (g ∘ₗ f) =
      cocycleSelmerModuleMap O ρ X L g ∘ₗ cocycleSelmerModuleMap O ρ X L f :=
  (rfl)

/-- Composition with an injective map of coefficients is injective. -/
theorem cocycleSelmerModuleMap_injective (hf : Injective f) :
    Injective (cocycleSelmerModuleMap O ρ X L f) :=
  fun _ _ h ↦ Subtype.ext <| hf.comp_left <| by simpa using congrArg Subtype.val h

/-- *Torsion coefficients.* If $`f : V \to W` is injective with image the {lean}`a`-torsion of
{lean}`W`, composition with {lean}`f` maps the Selmer module with coefficients {lean}`V` onto the
{lean}`a`-torsion of the Selmer module with coefficients {lean}`W`. -/
theorem range_cocycleSelmerModuleMap (hf : Injective f) {a : O}
    (hrange : LinearMap.range (f.restrictScalars O) = torsionBy O W a) :
    LinearMap.range (cocycleSelmerModuleMap O ρ X L f) =
      torsionBy O (cocycleSelmerModule O W ρ X L) a := by
  have hmem (w : W) : w ∈ torsionBy O W a ↔ ∃ v, f v = w := by
    rw [← hrange, LinearMap.mem_range, LinearMap.coe_restrictScalars]
  ext ⟨c, hc⟩
  simp only [LinearMap.mem_range, Subtype.ext_iff, coe_cocycleSelmerModuleMap_apply,
    mem_torsionBy_iff, Submodule.coe_smul, ZeroMemClass.coe_zero, funext_iff, Pi.smul_apply,
    Pi.zero_apply, Function.comp_apply]
  refine ⟨fun ⟨c', hc'⟩ g ↦ ?_, fun h ↦ ?_⟩
  · rw [← hc', ← mem_torsionBy_iff, hmem]
    exact ⟨_, rfl⟩
  · choose c' hc' using fun g ↦ (hmem (c g)).mp ((mem_torsionBy_iff _ _).mpr (h g))
    have hfc : f ∘ c' = c := funext hc'
    exact ⟨⟨c', (comp_mem_cocycleSelmerModule_iff hf).mp (hfc ▸ hc)⟩, hc'⟩

end Map

section Length

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} {A : Type*} [CommRing O]
  [Semiring A] [Algebra O A] {V W : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [AddCommGroup W] [Module A W] [Module O W] [IsScalarTower O A W]
  {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {f : V →ₗ[A] W}

/-- An injective map of coefficients does not decrease the length of the Selmer module. -/
theorem length_cocycleSelmerModule_le_of_injective (hf : Injective f) :
    Module.length O (cocycleSelmerModule O V ρ X L) ≤
      Module.length O (cocycleSelmerModule O W ρ X L) :=
  Module.length_le_of_injective _ (cocycleSelmerModuleMap_injective O hf)

/-- If $`f : V \to W` is injective with image the {lean}`a`-torsion of {lean}`W`, the Selmer module
with coefficients {lean}`V` has the length of the {lean}`a`-torsion of the Selmer module with
coefficients {lean}`W`. -/
theorem length_cocycleSelmerModule_eq_length_torsionBy (hf : Injective f) {a : O}
    (hrange : LinearMap.range (f.restrictScalars O) = torsionBy O W a) :
    Module.length O (cocycleSelmerModule O V ρ X L) =
      Module.length O (torsionBy O (cocycleSelmerModule O W ρ X L) a) :=
  ((LinearEquiv.ofInjective _ (cocycleSelmerModuleMap_injective O hf)).trans
    (LinearEquiv.ofEq _ _ (range_cocycleSelmerModuleMap O hf hrange))).length_eq

end Length

section Matrix

open Matrix.Module

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} [CommRing O] {n : Type*}
  [Fintype n] [DecidableEq n] (ρ : G → Matrix n n O) (X : Set G) (L : Set (G →₀ Matrix n n O))
  {M N : Type*} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] {a : O}

/-- If $`f : M \to N` has image the {lean}`a`-torsion of {lean}`N`, then {lean}`f` applied in each
coordinate has image the {lean}`a`-torsion of $`N^n`. -/
theorem range_restrictScalars_mapMatrixModule {f : M →ₗ[O] N}
    (hrange : LinearMap.range f = torsionBy O N a) :
    LinearMap.range ((f.mapMatrixModule n).restrictScalars O) = torsionBy O (n → N) a := by
  ext w
  simp [LinearMap.restrictScalars_mapMatrixModule, LinearMap.range_compLeft, hrange,
    Submodule.mem_pi]

/-- *Torsion coefficients, for matrix representations.* If $`f : M \to N` is injective with image
the {lean}`a`-torsion of {lean}`N`, for instance $`f : O/a \to B`, then composition with {lean}`f`
applied in each coordinate maps the Selmer module with coefficients $`M^n` onto the
{lean}`a`-torsion of the Selmer module with coefficients $`N^n`. -/
theorem range_cocycleSelmerModuleMap_mapMatrixModule {f : M →ₗ[O] N} (hf : Injective f)
    (hrange : LinearMap.range f = torsionBy O N a) :
    LinearMap.range (cocycleSelmerModuleMap O ρ X L (f.mapMatrixModule n)) =
      torsionBy O (cocycleSelmerModule O (n → N) ρ X L) a :=
  range_cocycleSelmerModuleMap O (LinearMap.mapMatrixModule_injective hf)
    (range_restrictScalars_mapMatrixModule hrange)

variable (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]

/-- *Torsion and divisible coefficients.* For $`\rho : G \to M_n(O)` over a domain {lean}`O` with
fraction field {lean}`K` and $`a \ne 0`, the Selmer module with coefficients $`(O/a)^n` has the
length of the {lean}`a`-torsion of the Selmer module with coefficients $`(K/O)^n`. -/
theorem length_cocycleSelmerModule_quotient_eq_length_torsionBy (ha : a ≠ 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) =
      Module.length O (torsionBy O
        (cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L) a) :=
  length_cocycleSelmerModule_eq_length_torsionBy
    (LinearMap.mapMatrixModule_injective (divQuotient_injective ha))
    (range_restrictScalars_mapMatrixModule (range_divQuotient ha))

/-- *The divisible Selmer length bounds the torsion ones.* For $`\rho : G \to M_n(O)` over a domain
{lean}`O` with fraction field {lean}`K` and $`a \ne 0`, the length of the Selmer module with
coefficients $`(O/a)^n` is at most the length of the Selmer module with coefficients $`(K/O)^n`. -/
theorem length_cocycleSelmerModule_quotient_le (ha : a ≠ 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) ≤
      Module.length O
        (cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L) :=
  length_cocycleSelmerModule_le_of_injective
    (LinearMap.mapMatrixModule_injective (divQuotient_injective (K := K) ha))

end Matrix

end TauCeti
