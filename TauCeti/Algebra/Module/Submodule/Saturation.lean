/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Saturation of a submodule by a submonoid

For a commutative semiring $`R`, an $`R`-module $`X`, a submodule $`P` (a {name}`Submodule` over
$`R` of $`X`), and a submonoid $`M` (a {name}`Submonoid` of $`R`), the saturation
$`\operatorname{saturation}(M, P)` consists of all $`x : X` such that $`r \cdot x \in P` for some
$`r \in M`.

## Main definitions

* {forward}`Submodule.saturation`: the closure operator on {name}`Submodule` $`R` $`X` sending $`P`
  to $`\{x : X \mid \exists r \in M,\ r \cdot x \in P\}`. Extensivity, monotonicity, idempotence,
  minimality and $`\operatorname{saturation}(M, \top) = \top` are the generic
  {name}`ClosureOperator` API ({name (full := ClosureOperator.le_closure)}`le_closure`,
  {name (full := ClosureOperator.monotone)}`monotone`,
  {name (full := ClosureOperator.idempotent)}`idempotent`,
  {name (full := ClosureOperator.closure_min)}`closure_min`,
  {name (full := ClosureOperator.closure_top)}`closure_top`).

## Main results

* {forward}`Submodule.mem_saturation_iff`:
  $`x \in \operatorname{saturation}(M, P) \iff \exists r \in M,\ r \cdot x \in P`.
* {forward}`Submodule.isClosed_saturation_iff`: the closed submodules of
  $`\operatorname{saturation}(M)` are those closed under cancelling scalar multiplication by
  elements of $`M`.
* {forward}`Submodule.saturation_mono_left`: monotonicity in $`M`.
* {forward}`Submodule.saturation_bot_submonoid`, {forward}`Submodule.bot_saturation`,
  {forward}`Submodule.comap_saturation`: interaction with $`\bot`,
  {forward_lean (ns := Submodule)}`torsion'`, and {name}`Submodule.comap`.
* {forward}`Submodule.mem_saturation_of_smul_mem`: if $`r \mid s` with $`s \in M` and
  $`r \cdot x \in \operatorname{saturation}(M, P)`, then $`x \in \operatorname{saturation}(M, P)`.
* {forward}`Submodule.saturation_le_of_smul_le` and {forward}`Submodule.saturation_eq_of_smul_le`:
  if an element of $`M` multiplies $`P` into $`Q`, then
  $`\operatorname{saturation}(M, P) \le \operatorname{saturation}(M, Q)` (and symmetrically for
  equality).
* {forward}`Submodule.map_mem_saturation_of_dvd`: a $`\sigma`-semilinear map carrying $`P` into
  $`P_2` carries $`\operatorname{saturation}(M, P)` into $`\operatorname{saturation}(M_2, P_2)`
  whenever every $`\sigma r` ($`r \in M`) divides some element of $`M_2`.
* {forward}`Submodule.mem_of_mem_saturation_of_functional_dvd`: membership in $`P` for an element of
  $`\operatorname{saturation}(M, P)` whose scaled functional values lie in the image of
  {name}`algebraMap` from $`B` to $`Y`, provided $`M` acts regularly on $`X` and the functional
  family detects $`M`-divisibility in $`P`.
* {forward}`Submodule.saturation_induction`: induction principle for saturation by a submonoid
  $`\operatorname{closure}(s)`.
* {forward}`Submodule.saturation_eq_comap_torsion'`: over a commutative ring and additive
  commutative group, $`\operatorname{saturation}(M, P)` equals the preimage under the quotient map
  $`X \to X / P` of $`\operatorname{torsion'}(R, X / P, M)`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicHodge/Kisin/Modules.lean][Modules] ([saturateBy][Modules-92],
[mem\_saturateBy\_of\_mem][Modules-97], [mem\_saturateBy\_of\_smul][Modules-102],
[saturateBy\_induction][Modules-112]) and [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem]
([saturateBy\_tau\_span\_kisinModule][FrameTheorem-843], the source's lemma on membership in
kisinAinf from crystalline forms, [smul\_mem\_kisinAinf][FrameTheorem-1044]).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Modules]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
[Modules-92]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean#L92
[Modules-97]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean#L97
[Modules-102]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean#L102
[Modules-112]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean#L112
[FrameTheorem-843]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L843
[FrameTheorem-1044]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean#L1044
-/

public section

namespace Submodule

section CommSemiring

variable {R X : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]

/-- The saturation of submodules of {lean}`X` by a submonoid {lean}`M : Submonoid R`, as a closure
operator: it sends $`P` to the submodule of elements $`x : X` such that $`r \cdot x \in P` for some
$`r \in M`. Its closed elements are the submodules closed under cancelling scalar multiplication by
elements of {lean}`M` ({forward}`Submodule.isClosed_saturation_iff`). -/
def saturation (M : Submonoid R) : ClosureOperator (Submodule R X) :=
  .ofPred
    (fun P ↦
      { carrier := {x : X | ∃ r ∈ M, r • x ∈ P}
        zero_mem' := ⟨1, M.one_mem, by simp⟩
        add_mem' := by
          rintro x y ⟨r, hr, hrx⟩ ⟨s, hs, hsy⟩
          refine ⟨r * s, M.mul_mem hr hs, ?_⟩
          rw [smul_add, mul_smul, mul_smul, smul_comm r s x]
          exact P.add_mem (P.smul_mem s hrx) (P.smul_mem r hsy)
        smul_mem' := by
          rintro c x ⟨r, hr, hrx⟩
          exact ⟨r, hr, by rw [smul_comm]; exact P.smul_mem c hrx⟩ })
    (fun Q ↦ ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q)
    (fun _ _ hx ↦ ⟨1, M.one_mem, by simpa using hx⟩)
    (fun _ r hr x ⟨s, hs, hsrx⟩ ↦ ⟨s * r, M.mul_mem hs hr, by rwa [mul_smul]⟩)
    (fun _ _ hPQ hQ _ ⟨r, hr, hrx⟩ ↦ hQ r hr _ (hPQ hrx))

@[simp]
theorem mem_saturation_iff {P : Submodule R X} {M : Submonoid R} {x : X} :
    x ∈ saturation M P ↔ ∃ r ∈ M, r • x ∈ P :=
  Iff.rfl

theorem mem_saturation_of_mem {P : Submodule R X} {M : Submonoid R} {x : X} (hx : x ∈ P) :
    x ∈ saturation M P :=
  (saturation M).le_closure P hx

/-- A submodule is closed for $`\operatorname{saturation}(M)` if and only if it is closed under
cancelling scalar multiplication by elements of {lean}`M`. -/
@[simp]
theorem isClosed_saturation_iff {Q : Submodule R X} {M : Submonoid R} :
    (saturation M).IsClosed Q ↔ ∀ r ∈ M, ∀ x : X, r • x ∈ Q → x ∈ Q :=
  Iff.rfl

theorem saturation_mono_left (P : Submodule R X) {M N : Submonoid R} (h : M ≤ N) :
    saturation M P ≤ saturation N P :=
  fun _ ⟨r, hr, hrx⟩ ↦ ⟨r, h hr, hrx⟩

@[simp]
theorem saturation_bot_submonoid (P : Submodule R X) : saturation ⊥ P = P := by
  ext x
  simp

@[simp]
theorem bot_saturation (M : Submonoid R) : saturation M (⊥ : Submodule R X) = torsion' R X M := by
  ext x
  simp

theorem comap_saturation {Y : Type*} [AddCommMonoid Y] [Module R Y] (f : Y →ₗ[R] X)
    (P : Submodule R X) (M : Submonoid R) :
    (saturation M P).comap f = saturation M (P.comap f) := by
  ext y
  simp [map_smul]

/-- If {lean}`r` divides an element $`s \in M` and {lean}`r • x ∈ saturation M P`, then
{lean}`x ∈ saturation M P`. -/
theorem mem_saturation_of_smul_mem {P : Submodule R X} {M : Submonoid R} {r s : R} {x : X}
    (hrs : r ∣ s) (hs : s ∈ M) (hx : r • x ∈ saturation M P) :
    x ∈ saturation M P := by
  obtain ⟨c, rfl⟩ := hrs
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a * (r * c), M.mul_mem ha hs,
    by simpa [mul_smul, smul_comm c] using P.smul_mem c hax⟩

/-- If $`r \in M` multiplies every vector of {lean}`P` into {lean}`Q`, then
{lean}`saturation M P ≤ saturation M Q`. -/
theorem saturation_le_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r : R} (hr : r ∈ M)
    (h : ∀ x ∈ P, r • x ∈ Q) : saturation M P ≤ saturation M Q := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨r * a, M.mul_mem hr ha, by rw [mul_smul]; exact h _ hax⟩

/-- If $`r, s \in M` multiply {lean}`P` into {lean}`Q` and {lean}`Q` into {lean}`P` respectively,
then {lean}`P` and {lean}`Q` have the same {lean}`M`-saturation. -/
theorem saturation_eq_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r s : R}
    (hr : r ∈ M) (hs : s ∈ M) (hPQ : ∀ x ∈ P, r • x ∈ Q) (hQP : ∀ x ∈ Q, s • x ∈ P) :
    saturation M P = saturation M Q :=
  le_antisymm (saturation_le_of_smul_le hr hPQ) (saturation_le_of_smul_le hs hQP)

/-- If a {lean}`σ`-semilinear map {lean}`f : X →ₛₗ[σ] X₂` maps {lean}`P` into {lean}`P₂` and every
$`\sigma r` with $`r \in M` divides some element of {lean}`M₂`, then {lean}`f` maps
{lean}`saturation M P` into {lean}`saturation M₂ P₂`. -/
theorem map_mem_saturation_of_dvd {R₂ X₂ : Type*} [CommSemiring R₂] [AddCommMonoid X₂]
    [Module R₂ X₂] {P : Submodule R X} {P₂ : Submodule R₂ X₂} {M : Submonoid R}
    {M₂ : Submonoid R₂} {σ : R →+* R₂} (f : X →ₛₗ[σ] X₂) (hf : ∀ x ∈ P, f x ∈ P₂)
    (hM : ∀ r ∈ M, ∃ s ∈ M₂, σ r ∣ s) {x : X} (hx : x ∈ saturation M P) :
    f x ∈ saturation M₂ P₂ := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨s, hs, hdvd⟩ := hM r hr
  refine mem_saturation_of_smul_mem hdvd hs (mem_saturation_of_mem ?_)
  rw [← map_smulₛₗ]
  exact hf _ hrx

/-- If {lean}`x ∈ saturation M P`, every element of {lean}`M` acts regularly on {lean}`X`, a family
{lean}`F` of {lean}`R`-linear functionals detects {lean}`M`-divisibility in {lean}`P` after scaling
by {lean}`c`, and $`c \cdot \mu x` lies in the image of {lean}`algebraMap B Y` for all $`\mu \in F`,
then $`x \in P`. -/
theorem mem_of_mem_saturation_of_functional_dvd {B Y : Type*} [CommSemiring B]
    [CommSemiring Y] [Algebra R Y] [Algebra B Y] {P : Submodule R X} {M : Submonoid R}
    {F : Set (X →ₗ[R] Y)} {c : R} {x : X} (hx : x ∈ saturation M P)
    (hreg : ∀ r ∈ M, IsSMulRegular X r)
    (hdiv : ∀ r ∈ M, ∀ y ∈ P,
      (∀ μ ∈ F, c • μ y ∈ Submodule.span B {algebraMap R Y r}) → ∃ w ∈ P, r • w = y)
    (hval : ∀ μ ∈ F, ∃ s : B, c • μ x = algebraMap B Y s) :
    x ∈ P := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨w, hw, hw_eq⟩ := hdiv r hr (r • x) hrx fun μ hμ ↦ by
    obtain ⟨s, hs⟩ := hval μ hμ
    refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
    rw [map_smul, smul_comm c r, hs]
    simp [Algebra.smul_def, mul_comm]
  exact hreg r hr hw_eq ▸ hw

/-- Induction principle on the saturation of {lean}`P` by the submonoid generated by a set
{lean}`s : Set R`: a property holding on {lean}`P` and closed under cancelling scalar multiplication
by any $`r \in s` holds on the entire saturation. -/
@[elab_as_elim]
theorem saturation_induction {P : Submodule R X} {s : Set R} {motive : X → Prop}
    (h₀ : ∀ x ∈ P, motive x) (h₁ : ∀ r ∈ s, ∀ x, motive (r • x) → motive x)
    {x : X} (hx : x ∈ saturation (Submonoid.closure s) P) : motive x := by
  obtain ⟨r, hr, hrx⟩ := hx
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right _ _ t ht ih => exact h₁ t ht x (ih (by simpa [mul_smul] using hrx))

end CommSemiring

section CommRing

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Over a commutative ring, {lean}`saturation M P` is the preimage of the {lean}`M`-torsion
submodule of $`X / P` under the quotient map. -/
theorem saturation_eq_comap_torsion' (P : Submodule R X) (M : Submonoid R) :
    saturation M P = (torsion' R (X ⧸ P) M).comap P.mkQ := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_smul]

/-- The index of a submodule in its saturation is the cardinality of the corresponding torsion
submodule of the quotient. -/
theorem relIndex_saturation (P : Submodule R X) (M : Submonoid R) :
    P.toAddSubgroup.relIndex (saturation M P).toAddSubgroup =
      Nat.card (torsion' R (X ⧸ P) M) := by
  have hmap : (saturation M P).map P.mkQ = torsion' R (X ⧸ P) M := by
    rw [saturation_eq_comap_torsion', map_comap_eq_self]
    rw [range_mkQ]
    exact le_top
  have hmap' := congrArg Submodule.toAddSubgroup hmap
  rw [map_toAddSubgroup] at hmap'
  have hindex := AddSubgroup.relIndex_ker (saturation M P).toAddSubgroup P.mkQ.toAddMonoidHom
  rw [← LinearMap.ker_toAddSubgroup, ker_mkQ] at hindex
  exact hindex.trans (congrArg (fun S : AddSubgroup (X ⧸ P) ↦ Nat.card S) hmap')

end CommRing

end Submodule

end
