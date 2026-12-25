/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Duals of lattices commute with localization

Let $`R` be a commutative semiring, $`S \subseteq R` a submonoid and $`R_s` the localization of $`R`
at $`S`, both mapping compatibly to a commutative semiring $`K` (typically a field), and let $`B` be
a form on a $`K`-module $`V`, $`\sigma`-semilinear in its first variable and $`K`-linear in its
second, with $`\sigma` mapping the images of $`R` and $`R_s` into themselves. For an $`R`-submodule
$`N` of $`V` write $`N^\vee = \{x \mid B(x, N) \subseteq R\}` and $`R_s N` for the $`R_s`-span of
$`N` ({name}`LinearMap.dualSubmodule`). This file proves

$`(R_s N)^\vee = R_s (N^\vee)`

for every finitely generated $`N`, provided every $`s \in S` is $`\sigma(s')` for some $`s' \in S`
({forward}`LinearMap.dualSubmodule_span_of_isLocalization`); this holds for $`\sigma = id`, and for
an involution of $`R` stabilizing $`S`, such as the conjugation of a quadratic extension and the
complement of a prime ideal stable under it. With localization at a prime $`\mathfrak{p}` this is
how statements about lattices over a Dedekind domain $`R` pass to the discrete valuation ring
$`R_{\mathfrak{p}}`: taking $`R_s`-spans also commutes with intersecting with a $`K`-subspace
({name}`Submodule.span_inf_restrictScalars_of_isLocalization`) and with $`K`-linear images
(Mathlib's {name}`Submodule.map_span`), and the $`R_s`-span of a full lattice is a full lattice
({name (scope := "TauCeti.Algebra.Module.Lattice.BaseChange")}`Submodule.isFullLattice_span_of_isFractionRing`).
Consequently a hypothesis $`a (M \cap Z) \subseteq M^\vee` on an $`R`-submodule $`M` passes to its
localization ({forward}`LinearMap.smul_mem_dualSubmodule_span_of_isLocalization`, which needs only
the inclusion below), which is the form in which
{name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.Dual.Projection.Length")}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`
uses it over $`R_{\mathfrak{p}}`.

The inclusion $`R_s (N^\vee) \subseteq (R_s N)^\vee` holds for every $`N`. For the converse, a
vector $`x` of $`(R_s N)^\vee` has $`B x y_i = r_i / s_i` on generators $`y_i` of $`N`; with
$`s = \prod s_i = \sigma(s')` the vector $`s' x` lies in $`N^\vee`, so $`x = s'^{-1} (s' x)` lies in
$`R_s (N^\vee)`.

## Main statements

* {forward}`LinearMap.span_dualSubmodule_le_dualSubmodule_span`:
  $`R_s (N^\vee) \subseteq (R_s N)^\vee`.
* {forward}`LinearMap.dualSubmodule_span_of_isLocalization`: $`(R_s N)^\vee = R_s (N^\vee)` for
  finitely generated $`N`.
* {forward}`LinearMap.smul_mem_dualSubmodule_span_of_isLocalization`:
  $`a (M \cap Z) \subseteq M^\vee` implies $`a (R_s M \cap Z) \subseteq (R_s M)^\vee`.
-/

public section

section Localization

variable {R Rₛ K V : Type*} [CommSemiring R] [CommSemiring Rₛ] [CommSemiring K] [Algebra R Rₛ]
  [Algebra R K] [Algebra Rₛ K] [IsScalarTower R Rₛ K] [AddCommMonoid V] [Module K V] [Module R V]
  [Module Rₛ V] [IsScalarTower R K V] [IsScalarTower Rₛ K V] [IsScalarTower R Rₛ V]

namespace LinearMap

variable {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)
  (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))
  (hσₛ : ∀ r : Rₛ, σ (algebraMap Rₛ K r) ∈ (1 : Submodule Rₛ K))

omit [IsScalarTower R Rₛ V] in
/-- The {lean}`Rₛ`-span of the dual of an {lean}`R`-submodule {lean}`N` lies in the dual of the
{lean}`Rₛ`-span of {lean}`N`. -/
theorem span_dualSubmodule_le_dualSubmodule_span (N : Submodule R V) :
    Submodule.span Rₛ (B.dualSubmodule hσ N : Set V) ≤
      B.dualSubmodule hσₛ (Submodule.span Rₛ (N : Set V)) := by
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, mem_dualSubmodule] at hx ⊢
  intro y hy
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ ?_)
    (fun a y _ hy ↦ ?_) hy
  · obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hx y hy)
    exact Submodule.mem_one.2 ⟨algebraMap R Rₛ r, by rw [← IsScalarTower.algebraMap_apply, hr]⟩
  · rw [map_add]
    exact add_mem hy hz
  · rw [← algebraMap_smul K a y, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 hy
    exact Submodule.mem_one.2 ⟨a * b, by rw [map_mul, hb]⟩

/-- *Duals commute with localization.* For a finitely generated {lean}`R`-submodule {lean}`N`, the
dual of the {lean}`Rₛ`-span of {lean}`N` is the {lean}`Rₛ`-span of the dual of {lean}`N`, provided
every $`s \in S` is $`\sigma(s')` for some $`s' \in S` (automatic for $`\sigma = id`, and for an
involution stabilizing {lean}`S`). -/
theorem dualSubmodule_span_of_isLocalization (S : Submonoid R) [IsLocalization S Rₛ]
    (hS : ∀ s ∈ S, ∃ s' ∈ S, σ (algebraMap R K s') = algebraMap R K s) {N : Submodule R V}
    (hN : N.FG) :
    B.dualSubmodule hσₛ (Submodule.span Rₛ (N : Set V)) =
      Submodule.span Rₛ (B.dualSubmodule hσ N : Set V) := by
  refine le_antisymm (fun x hx ↦ ?_) (span_dualSubmodule_le_dualSubmodule_span B hσ hσₛ N)
  rw [mem_dualSubmodule] at hx
  -- The values `B x y`, `y ∈ N`, form a finitely generated `R`-submodule of `K` inside `Rₛ`.
  have hle : ((N.map ((B x).restrictScalars R) : Submodule R K) : Set K) ⊆
      Submodule.span Rₛ ((1 : Submodule R K) : Set K) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hx y (Submodule.subset_span hy))
    rw [restrictScalars_apply, ← ha, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Submodule.mem_one.2 ⟨1, map_one _⟩))
  obtain ⟨r, hr, hrN⟩ := Submodule.FG.exists_smul_mem_of_le_span S (hN.map _) hle
  obtain ⟨r', hr', hσr'⟩ := hS r hr
  refine (IsLocalization.smul_mem_iff (R' := Rₛ) (s := ⟨r', hr'⟩)).1
    (Submodule.subset_span (mem_dualSubmodule.2 fun y hy ↦ ?_))
  simp only [Submonoid.mk_smul, ← algebraMap_smul K r' x, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, hσr', ← Algebra.smul_def]
  exact hrN _ ⟨y, hy, rfl⟩

/-- *Passing an integrality hypothesis to the localization.* If $`a (M \cap Z) \subseteq M^\vee` for
an {lean}`R`-submodule {lean}`M`, a {lean}`K`-subspace {lean}`Z` and $`a \in R`, then the same holds
for the {lean}`Rₛ`-span of {lean}`M`: $`a (R_s M \cap Z) \subseteq (R_s M)^\vee`. This is the
hypothesis of
{name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.Dual.Projection.Length")}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`
for the localized lattice. -/
theorem smul_mem_dualSubmodule_span_of_isLocalization (S : Submonoid R) [IsLocalization S Rₛ]
    {M : Submodule R V} {Z : Submodule K V} {a : R}
    (haM : ∀ z ∈ Z, z ∈ M → a • z ∈ B.dualSubmodule hσ M) {z : V} (hzZ : z ∈ Z)
    (hz : z ∈ Submodule.span Rₛ (M : Set V)) :
    algebraMap R Rₛ a • z ∈ B.dualSubmodule hσₛ (Submodule.span Rₛ (M : Set V)) := by
  have key : Submodule.span Rₛ ((M ⊓ Z.restrictScalars R : Submodule R V) : Set V) ≤
      (Submodule.span Rₛ (B.dualSubmodule hσ M : Set V)).comap
        (algebraMap R Rₛ a • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro y ⟨hyM, hyZ⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      algebraMap_smul]
    exact Submodule.subset_span (haM y hyZ hyM)
  refine span_dualSubmodule_le_dualSubmodule_span B hσ hσₛ M (key ?_)
  rw [← Submodule.restrictScalars_restrictScalars R Rₛ,
    Submodule.span_inf_restrictScalars_of_isLocalization M S]
  exact ⟨hz, hzZ⟩

end LinearMap

end Localization
