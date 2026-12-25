/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The Green operator of a linear endomorphism

Let $`\Delta` be a linear endomorphism of a module $`V` with kernel $`p`, and let $`H : V \to p` be
a linear retraction onto $`p` (so $`H(x) = x` for $`x \in p`) whose kernel is the range of
$`\Delta`. Then $`\Delta` restricts to a linear automorphism of $`\ker H`, and the *Green operator*
$`G` ({forward}`LinearMap.greenOperator`) is its inverse applied to $`\varphi - H \varphi`:
$`G \varphi` is the unique vector with $`H(G(\varphi)) = 0` and
$`\Delta(G(\varphi)) = \varphi - H(\varphi)` ({forward}`LinearMap.greenOperator_eq_iff`). It inverts
$`\Delta` on $`\ker H` ({forward}`LinearMap.greenOperator_apply_apply`), vanishes exactly on $`p`
({forward}`LinearMap.ker_greenOperator`) and has range $`\ker H`
({forward}`LinearMap.range_greenOperator`).

This is the linear algebra of the Green operator of a Hodge Laplacian, where $`H` is the harmonic
projection. The Green operators of the Hodge Laplacian on smooth forms are built from it.

## Main definitions

* {forward}`LinearMap.greenOperator`: the Green operator of $`\Delta` relative to the retraction
  $`H`.

## Main results

* {forward}`LinearMap.apply_greenOperator`, {forward}`LinearMap.apply_greenOperator_eq_zero`,
  {forward}`LinearMap.greenOperator_mem_ker`, {forward}`LinearMap.greenOperator_eq_iff`:
  $`\Delta(G(\varphi)) = \varphi - H(\varphi)` and $`H(G(\varphi)) = 0`, which characterize
  $`G \varphi`.
* {forward}`LinearMap.greenOperator_apply_apply`: $`G(\Delta(\beta)) = \beta - H(\beta)`.
* {forward}`LinearMap.ker_greenOperator`, {forward}`LinearMap.range_greenOperator`: $`G` has kernel
  $`p` and range $`\ker H`.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
-/

public section

noncomputable section

namespace LinearMap

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {p : Submodule R V}
  (Δ : V →ₗ[R] V) (H : V →ₗ[R] p) (hH : ∀ x ∈ p, (H x : V) = x) (hker : ker Δ = p)
  (hrange : range Δ = ker H)

include hH in
/-- {lean}`H` is idempotent: {lean}`H (H x) = H x`. -/
private theorem retraction_apply_retraction (x : V) : H (H x) = H x :=
  Subtype.ext (hH _ (H x).property)

include hker in
/-- {lean}`Δ` vanishes on the image of {lean}`H`: {lean}`Δ (H x) = 0`. -/
private theorem apply_retraction (x : V) : Δ (H x) = 0 :=
  mem_ker.1 (hker.ge (H x).property)

/-- {lean}`Δ`, restricted to the kernel of {lean}`H`. -/
private def restrictKer : ker H →ₗ[R] ker H :=
  Δ.restrict fun β _ ↦ hrange.le (mem_range_self Δ β)

include hH hker in
/-- {lean}`Δ` is a linear automorphism of the kernel of {lean}`H`. -/
private theorem bijective_restrictKer : Function.Bijective (restrictKer Δ H hrange) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun β hβ ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · -- `β` lies in `ker Δ = p`, so `β = H β = 0`.
    have hβp : (β : V) ∈ p :=
      hker.le (mem_ker.2 (by simpa [restrictKer] using congrArg Subtype.val hβ))
    rw [← hH β hβp, mem_ker.1 β.property, Submodule.coe_zero, Submodule.coe_zero]
  · -- A solution `β` of `Δβ = ψ`, corrected by its component `H β ∈ ker Δ`.
    obtain ⟨β, hβ⟩ := hrange.ge ψ.property
    refine ⟨⟨β - H β, mem_ker.2 (by simp [retraction_apply_retraction H hH])⟩, Subtype.ext ?_⟩
    simp only [restrictKer, coe_restrict_apply, map_sub, apply_retraction Δ H hker, sub_zero, hβ]

/-- The projection $`\varphi \mapsto \varphi - H \varphi` onto the kernel of {lean}`H`. -/
private def subRetraction : V →ₗ[R] ker H :=
  codRestrict _ (LinearMap.id - p.subtype ∘ₗ H) fun φ ↦
    mem_ker.2 (by simp [retraction_apply_retraction H hH])

/-- *The Green operator* of a linear endomorphism {lean}`Δ` with kernel {lean}`p`, relative to a
linear retraction {lean}`H` onto {lean}`p` whose kernel is the range of {lean}`Δ`: $`G \varphi` is
the unique vector with $`H(G(\varphi)) = 0` and $`\Delta(G(\varphi)) = \varphi - H(\varphi)`
({forward}`LinearMap.greenOperator_eq_iff`). -/
def greenOperator : V →ₗ[R] V :=
  (ker H).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_restrictKer Δ H hH hker hrange)).symm.toLinearMap ∘ₗ
      subRetraction H hH

/-- *The Green operator inverts {lean}`Δ` up to {lean}`H`*:
$`\Delta(G(\varphi)) = \varphi - H(\varphi)`. -/
@[simp]
theorem apply_greenOperator (φ : V) : Δ (Δ.greenOperator H hH hker hrange φ) = φ - H φ :=
  congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (bijective_restrictKer Δ H hH hker hrange)).apply_symm_apply
      (subRetraction H hH φ))

/-- *The Green operator takes values in the kernel of {lean}`H`*: $`H(G(\varphi)) = 0`. -/
theorem greenOperator_mem_ker (φ : V) : Δ.greenOperator H hH hker hrange φ ∈ ker H :=
  Submodule.coe_mem _

/-- *The retraction {lean}`H` vanishes on the Green operator*: $`H(G(\varphi)) = 0`. -/
@[simp]
theorem apply_greenOperator_eq_zero (φ : V) : H (Δ.greenOperator H hH hker hrange φ) = 0 :=
  mem_ker.1 (greenOperator_mem_ker Δ H hH hker hrange φ)

/-- *Characterization of the Green operator*: $`G \varphi` is the unique {lean}`β` with
{lean}`H β = 0` and {lean}`Δ β = φ - H φ`. -/
theorem greenOperator_eq_iff {φ β : V} :
    Δ.greenOperator H hH hker hrange φ = β ↔ H β = 0 ∧ Δ β = φ - H φ := by
  refine ⟨?_, fun ⟨hHβ, hΔβ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mem_ker.1 (greenOperator_mem_ker Δ H hH hker hrange φ),
      apply_greenOperator Δ H hH hker hrange φ⟩
  · -- The difference `G φ - β` lies in `ker Δ ∩ ker H`, on which `Δ` is injective.
    have hG := greenOperator_mem_ker Δ H hH hker hrange φ
    refine sub_eq_zero.1 (congrArg Subtype.val
      ((injective_iff_map_eq_zero _).1 (bijective_restrictKer Δ H hH hker hrange).1
        ⟨_, sub_mem hG (mem_ker.2 hHβ)⟩ (Subtype.ext ?_)))
    simp only [restrictKer, coe_restrict_apply, map_sub, apply_greenOperator, hΔβ, sub_self,
      Submodule.coe_zero]

/-- *The Green operator inverts {lean}`Δ` on the kernel of {lean}`H`*:
$`G(\Delta(\beta)) = \beta - H(\beta)`. -/
@[simp]
theorem greenOperator_apply_apply (β : V) :
    Δ.greenOperator H hH hker hrange (Δ β) = β - H β := by
  refine (greenOperator_eq_iff Δ H hH hker hrange).2
    ⟨by simp [retraction_apply_retraction H hH], ?_⟩
  simp [apply_retraction Δ H hker, mem_ker.1 (hrange.le (mem_range_self Δ β))]

/-- *The Green operator vanishes exactly on the kernel of {lean}`Δ`.* -/
theorem greenOperator_eq_zero_iff {φ : V} : Δ.greenOperator H hH hker hrange φ = 0 ↔ φ ∈ p := by
  rw [greenOperator_eq_iff, map_zero, map_zero]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hφ ↦ ⟨rfl, by rw [hH φ hφ, sub_self]⟩⟩
  rw [eq_comm, sub_eq_zero] at h
  exact h ▸ (H φ).property

/-- The kernel of the Green operator is the kernel {lean}`p` of {lean}`Δ`. -/
theorem ker_greenOperator : ker (Δ.greenOperator H hH hker hrange) = p :=
  Submodule.ext fun _ ↦ greenOperator_eq_zero_iff Δ H hH hker hrange

/-- The range of the Green operator is the kernel of {lean}`H`. -/
theorem range_greenOperator : range (Δ.greenOperator H hH hker hrange) = ker H := by
  refine le_antisymm ?_ fun β hβ ↦ ⟨Δ β, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact greenOperator_mem_ker Δ H hH hker hrange φ
  · rw [greenOperator_apply_apply, mem_ker.1 hβ, Submodule.coe_zero, sub_zero]

end LinearMap
