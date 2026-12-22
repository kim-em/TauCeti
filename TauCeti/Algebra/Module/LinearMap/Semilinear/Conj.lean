/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear conjugation of linear maps and normalizer stability

Let a group $`G` act semilinearly on $`R`-modules $`M` and $`N` ({name}`SMulDistribClass` for $`G`,
$`R`, $`M` and {name}`SMulDistribClass` for $`G`, $`R`, $`N`, i.e.,
$`g \cdot (r \cdot x) = (g \cdot r) \cdot (g \cdot x)`). Mathlib's
{name (scope := "Mathlib.RepresentationTheory.Maschke")}`LinearMap.conjugate` (in
{module -checked}`Mathlib.RepresentationTheory.Maschke`) is defined for $`k[G]`-modules, where $`G`
acts $`k`-linearly, and sends $`v` to $`g^{-1} \cdot \pi (g \cdot v)`; here $`G` twists scalars in
$`R`, as for Galois actions on $`A_{\mathrm{inf}}`-modules and $`B_{\mathrm{dR}}`-valued
functionals, and {forward}`LinearMap.semilinearConj` applied to $`g` sends
$`x \mapsto g \cdot f (g^{-1} \cdot x)` (agreeing with $`\pi` conjugated by $`g^{-1}` via
{name (scope := "Mathlib.RepresentationTheory.Maschke")}`LinearMap.conjugate` in the $`k`-linear
setting).

For an $`R`-linear map $`f` from $`M` to $`N` and $`g : G`, {forward}`LinearMap.semilinearConj` of
$`f` by $`g` remains $`R`-linear. When $`g` normalizes a subset $`H \subseteq G` and preserves
$`S \subseteq M`, conjugation preserves $`H`-equivariance on $`S`, yielding normalizer stability of
equivariant-functional filtration conditions.

## Main definitions

* {forward}`LinearMap.semilinearConj`: the $`R`-linear conjugate
  $`x \mapsto g \cdot f (g^{-1} \cdot x)` of an $`R`-linear map $`f` from $`M` to $`N`.

## Main results

* {forward}`LinearMap.semilinearConj_zero`, {forward}`LinearMap.semilinearConj_add`: additivity in
  $`f`.
* {forward}`LinearMap.semilinearConj_id`, {forward}`LinearMap.semilinearConj_comp`,
  {forward}`LinearMap.semilinearConj_smul`: conjugation preserves the identity and composition, and
  it is semilinear in $`f`.
* {forward}`LinearMap.semilinearConj_one`, {forward}`LinearMap.semilinearConj_mul`,
  {forward}`LinearMap.semilinearConj_inv_semilinearConj`,
  {forward}`LinearMap.semilinearConj_semilinearConj_inv`,
  {forward}`LinearMap.semilinearConj_eq_self_iff`: group-action and equivariance properties.
* {forward}`LinearMap.semilinearConj_smul_eq_of_inv_conj_mem`,
  {forward}`LinearMap.semilinearConj_inv_smul_eq_of_conj_mem`,
  {forward}`LinearMap.semilinearConj_smul_eq_of_mem_normalizer`: normalizer preservation of
  $`H`-equivariance on $`S`.
* {forward}`LinearMap.apply_smul_mem_of_semilinearConj_inv_mem`,
  {forward}`LinearMap.apply_smul_mem_of_conj_mem`: normalizer stability of functional-cut filtration
  conditions under a commuting operator $`T`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem] (the source's lemma on
membership of conjugated forms and the source's lemma on stability of the Kisin
$`A_{\mathrm{inf}}`-module under the action).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
-/

public section

namespace LinearMap

section Basic

variable {G R M N : Type*} [Group G] [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- The conjugate $`x \mapsto g \cdot f (g^{-1} \cdot x)` of an {lean}`R`-linear map
{lean}`f : M →ₗ[R] N` by an element $`g : G` acting semilinearly on {lean}`M` and {lean}`N`. -/
def semilinearConj (f : M →ₗ[R] N) (g : G) : M →ₗ[R] N where
  toFun x := g • f (g⁻¹ • x)
  map_add' x y := by rw [smul_add, map_add, smul_add]
  map_smul' r x := by
    rw [smul_distrib_smul, map_smul, smul_distrib_smul, smul_inv_smul, RingHom.id_apply]

@[simp]
theorem semilinearConj_apply (f : M →ₗ[R] N) (g : G) (x : M) :
    f.semilinearConj g x = g • f (g⁻¹ • x) := by rfl

@[simp]
theorem semilinearConj_zero (g : G) : (0 : M →ₗ[R] N).semilinearConj g = 0 := by ext x; simp

@[simp]
theorem semilinearConj_add (f₁ f₂ : M →ₗ[R] N) (g : G) :
    (f₁ + f₂).semilinearConj g = f₁.semilinearConj g + f₂.semilinearConj g := by ext x; simp

@[simp]
theorem semilinearConj_one (f : M →ₗ[R] N) : f.semilinearConj (1 : G) = f := by ext x; simp

theorem semilinearConj_mul (f : M →ₗ[R] N) (g₁ g₂ : G) :
    f.semilinearConj (g₁ * g₂) = (f.semilinearConj g₂).semilinearConj g₁ := by
  ext x; simp [mul_smul]

@[simp]
theorem semilinearConj_inv_semilinearConj (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g).semilinearConj g⁻¹ = f := by
  rw [← semilinearConj_mul, inv_mul_cancel, semilinearConj_one]

@[simp]
theorem semilinearConj_semilinearConj_inv (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g⁻¹).semilinearConj g = f := by
  rw [← semilinearConj_mul, mul_inv_cancel, semilinearConj_one]

/-- Semilinear conjugation fixes the identity map. -/
@[simp]
theorem semilinearConj_id (g : G) : (LinearMap.id : M →ₗ[R] M).semilinearConj g = LinearMap.id := by
  ext x; simp

/-- Semilinear conjugation respects the composition of linear maps. -/
@[simp]
theorem semilinearConj_comp {P : Type*} [AddCommMonoid P] [Module R P] [DistribMulAction G P]
    [SMulDistribClass G R P] (f : N →ₗ[R] P) (h : M →ₗ[R] N) (g : G) :
    (f ∘ₗ h).semilinearConj g = f.semilinearConj g ∘ₗ h.semilinearConj g := by
  ext x; simp

/-- A linear map {lean}`f` is fixed by semilinear conjugation by {lean}`g` if and only if {lean}`f`
is {lean}`g`-equivariant. -/
theorem semilinearConj_eq_self_iff (f : M →ₗ[R] N) (g : G) :
    f.semilinearConj g = f ↔ ∀ x : M, f (g • x) = g • f x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa [semilinearConj_apply] using (LinearMap.congr_fun h (g • x)).symm
  · ext x; rw [semilinearConj_apply, ← h (g⁻¹ • x), smul_inv_smul]

/-- If $`g^{-1} H g \subseteq H` and $`g^{-1} \cdot S \subseteq S`, then semilinear conjugation by
{lean}`g` preserves {lean}`H`-equivariance on {lean}`S`. -/
theorem semilinearConj_smul_eq_of_inv_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x := by
  have hconj := hf (g⁻¹ • x) (hS x hx) (g⁻¹ * h * g) (hg h hh)
  have hlhs : g⁻¹ • (h • x) = (g⁻¹ * h * g) • (g⁻¹ • x) := by simp [mul_smul]
  rw [semilinearConj_apply, semilinearConj_apply, hlhs, hconj, ← mul_smul, ← mul_assoc,
    mul_inv_cancel_left, mul_smul]

/-- If $`g H g^{-1} \subseteq H` and $`g \cdot S \subseteq S`, then semilinear conjugation by
$`g^{-1}` ($`x \mapsto g^{-1} \cdot f (g \cdot x)`) preserves {lean}`H`-equivariance on {lean}`S`.
-/
theorem semilinearConj_inv_smul_eq_of_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ x ∈ S, g • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g⁻¹ (h • x) = h • f.semilinearConj g⁻¹ x :=
  semilinearConj_smul_eq_of_inv_conj_mem (g := g⁻¹) (by simpa using hg) (by simpa using hS) hf hx hh

/-- Semilinear conjugation by an element of {lean}`Subgroup.normalizer H` preserving {lean}`S` under
$`g^{-1}` preserves {lean}`H`-equivariance on {lean}`S`. -/
theorem semilinearConj_smul_eq_of_mem_normalizer {H : Set G} {S : Set M} {g : G}
    {f : M →ₗ[R] N} (hg : g ∈ Subgroup.normalizer H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x :=
  semilinearConj_smul_eq_of_inv_conj_mem
    (fun k hk ↦ (Subgroup.mem_set_normalizer_iff''.mp hg k).mp hk) hS hf hx hh

/-- If a family {lean}`ℱ` of {lean}`R`-linear maps is closed under
{lean}`fun f : M →ₗ[R] N => f.semilinearConj g⁻¹`, $`W \subseteq N` is {lean}`g`-stable, and
{lean}`g • T x = T (g • x)`, then {lean}`∀ f ∈ ℱ, f (T x) ∈ W` implies
{lean}`∀ f ∈ ℱ, f (T (g • x)) ∈ W`. -/
theorem apply_smul_mem_of_semilinearConj_inv_mem {ℱ : Set (M →ₗ[R] N)} {W : Set N} {T : M → M}
    {g : G} {x : M} (hℱ : ∀ f ∈ ℱ, f.semilinearConj g⁻¹ ∈ ℱ) (hW : ∀ y ∈ W, g • y ∈ W)
    (hT : g • T x = T (g • x)) (hx : ∀ f ∈ ℱ, f (T x) ∈ W) {f : M →ₗ[R] N} (hf : f ∈ ℱ) :
    f (T (g • x)) ∈ W := by
  simpa [semilinearConj_apply, hT] using hW _ (hx (f.semilinearConj g⁻¹) (hℱ f hf))

/-- If $`g H g^{-1} \subseteq H`, {lean}`g` preserves $`S \subseteq M` and $`W \subseteq N`, and
{lean}`g • T x = T (g • x)`, then membership of {lean}`f (T x)` in {lean}`W` for all
{lean}`H`-equivariant {lean}`R`-linear maps {lean}`f` on {lean}`S` is preserved when replacing
{lean}`x` by $`g \cdot x`. -/
theorem apply_smul_mem_of_conj_mem {H : Set G} {S : Set M} {W : Set N} {T : M → M}
    {g : G} {x : M} (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ y ∈ S, g • y ∈ S)
    (hW : ∀ y ∈ W, g • y ∈ W) (hT : g • T x = T (g • x))
    (hx : ∀ f : M →ₗ[R] N, (∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) → f (T x) ∈ W)
    {f : M →ₗ[R] N} (hf : ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) :
    f (T (g • x)) ∈ W :=
  apply_smul_mem_of_semilinearConj_inv_mem
    (ℱ := {f : M →ₗ[R] N | ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y})
    (fun _ hf' _ hy _ hh ↦ semilinearConj_inv_smul_eq_of_conj_mem hg hS hf' hy hh)
    hW hT hx hf

end Basic

section CommSemiring

variable {G R M N : Type*} [Group G] [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- Semilinear conjugation by {lean}`g` is semilinear along the action of {lean}`g` on the scalars.
-/
@[simp]
theorem semilinearConj_smul (r : R) (f : M →ₗ[R] N) (g : G) :
    (r • f).semilinearConj g = (g • r) • f.semilinearConj g := by
  ext x; simp [smul_distrib_smul]

end CommSemiring

end LinearMap
