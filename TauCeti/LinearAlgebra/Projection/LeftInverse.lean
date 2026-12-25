/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.LinearMap.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection attached to a left inverse

Let $`\varphi : N \to M` ($`R`-linear) and $`\psi : M \to N` ($`R`-linear) be linear maps with
$`\psi \circ \varphi = \operatorname{id}`. Then $`\varphi \circ \psi` is an idempotent endomorphism
of $`M` with range $`\operatorname{range} \varphi` and kernel $`\ker \psi`, and
$`\operatorname{id} - \varphi \circ \psi` is the complementary idempotent, with range $`\ker \psi`
and kernel $`\operatorname{range} \varphi`. Hence
$`M = \operatorname{range} \varphi \oplus \ker \psi`, and every $`x : M` decomposes uniquely as
$`x = \varphi(\psi(x)) + (x - \varphi(\psi(x)))`: the two idempotents are Mathlib's projections
{name}`Submodule.projection` onto each summand along the other. Mathlib's
{name}`LinearMap.ker_eq_range_of_comp_eq_id` and {name}`LinearMap.range_eq_ker_of_leftInverse`
already identify $`\ker \psi` with the range of $`\operatorname{id} - \varphi \circ \psi` and
$`\operatorname{range} \varphi` with the kernel of $`\varphi \circ \psi - \operatorname{id}`.

If the composite instead acts by a unit $`q`, the projection onto $`\ker \psi` subtracts
$`q^{-1} \cdot \varphi(\psi(x))` from $`x`. This pointwise formula also works over a noncommutative
ring.

The motivating case is the operator $`\psi` of a module over a ring of Laurent series in
$`(\varphi, \Gamma)`-module theory, a left inverse of the Frobenius $`\varphi`. Then
$`\operatorname{id} - \varphi \circ \psi` is the projector onto the $`\psi`-zero part
$`M^{\psi = 0} = \ker \psi`, and $`M = \varphi(M) \oplus M^{\psi = 0}`. The two maps may have
different sources and targets, as for the Frobenius between modules over two annuli, $`[s, r]` and
$`[s / p, r / p]`.

When $`\varphi` and $`\psi` are endomorphisms, $`id - \varphi` carries the $`\psi`-fixed vectors
(the fixed submodule of $`\psi`) into $`\ker \psi`, since $`\psi(x - \varphi(x)) = \psi(x) - x`. The
kernel of this restriction consists of the vectors fixed by both $`\varphi` and $`\psi`. It need not
be surjective: on a polynomial ring $`R[X]` with $`\varphi` multiplication by $`X` and
$`\psi` given by
{name (scope := "TauCeti.Examples.LinearAlgebra.Projection.LeftInverse")}`Polynomial.divX`,
the only $`\psi`-fixed polynomial is $`0`, while $`\ker \psi` consists of the constants
({name (scope := "TauCeti.Examples.LinearAlgebra.Projection.LeftInverse")}`TauCeti.DivXLeftInverse.not_surjective_fixedSubmoduleToKer`).
On $`R[X]` with $`\varphi` given by
{name (scope := "TauCeti.Examples.LinearAlgebra.Projection.LeftInverse")}`Polynomial.expand`
with exponent $`3` and $`\psi` by
{name (scope := "TauCeti.Examples.LinearAlgebra.Projection.LeftInverse")}`Polynomial.contract`
with exponent $`3`, the variable $`X` lies in $`\ker \psi` but is not $`x - \varphi x` for any
$`\psi`-fixed $`x`
({name (scope := "TauCeti.Examples.LinearAlgebra.Projection.LeftInverse")}`TauCeti.ExpandContractLeftInverse.exists_not_surjective_fixedSubmoduleToKer`).
Both examples are in {module -checked}`TauCeti.Examples.LinearAlgebra.Projection.LeftInverse`.

## Main definitions

* {forward}`LinearMap.fixedSubmoduleToKer`: for endomorphisms with
  $`\psi \circ \varphi = \operatorname{id}`, the map $`id - \varphi` from the $`\psi`-fixed vectors
  to $`\ker \psi`.

## Main results

* {forward}`LinearMap.isIdempotentElem_comp_of_comp_eq_id`: $`\varphi \circ \psi` is idempotent.
* {forward}`LinearMap.isIdempotentElem_id_sub_comp_of_comp_eq_id`:
  $`\operatorname{id} - \varphi \circ \psi` is idempotent, the complement of the idempotent
  $`\varphi \circ \psi` of {forward}`LinearMap.isIdempotentElem_comp_of_comp_eq_id`.
* {forward}`LinearMap.comp_id_sub_comp_of_comp_eq_id` and
  {forward}`LinearMap.id_sub_comp_comp_of_comp_eq_id`:
  $`\psi \circ (\operatorname{id} - \varphi \circ \psi) = 0` and
  $`(\operatorname{id} - \varphi \circ \psi) \circ \varphi = 0`.
* {forward}`LinearMap.range_comp_of_comp_eq_id` and {forward}`LinearMap.ker_comp_of_comp_eq_id`: the
  range of $`\varphi \circ \psi` is $`\operatorname{range} \varphi` and its kernel is $`\ker \psi`.
* {forward}`Submodule.comap_subtype_le_map_inf_of_le`: for $`Z \le A` and a left inverse $`p` of the
  inclusion of $`Z`, the part of a submodule $`N` lying in $`Z` lies in $`p (N \cap A)`.
* {forward}`LinearMap.projection_ker_range_apply_of_comp_eq_smul` computes the kernel component
  in the ambient module when the composite acts by a unit.
* {forward}`LinearMap.projection_range_ker_of_comp_eq_id` and
  {forward}`LinearMap.projection_ker_range_of_comp_eq_id`: the projections of this decomposition are
  $`\varphi \circ \psi` and $`\operatorname{id} - \varphi \circ \psi`.
* {forward}`LinearMap.exists_linearEquiv_comp_eq_of_comp_eq_id`: over a division ring and on a
  finite-dimensional $`M`, two pairs $`\psi_i \circ \varphi_i = \operatorname{id}` are conjugate by
  an automorphism of $`M`.
* {forward}`LinearMap.id_sub_apply_mem_ker_of_mem_fixedSubmodule`: for endomorphisms,
  $`id - \varphi` maps the $`\psi`-fixed vectors into $`\ker \psi`.
* {forward}`LinearMap.ker_fixedSubmoduleToKer` and {forward}`LinearMap.map_ker_fixedSubmoduleToKer`:
  the kernel of {forward}`LinearMap.fixedSubmoduleToKer` consists of the $`\psi`-fixed vectors also
  fixed by $`\varphi`; viewed in $`M`, it is the infimum of {name}`LinearMap.fixedSubmodule` of
  $`\varphi` and of $`\psi`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  (φ, Γ)-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6 and §4.2.
-/

public section

namespace LinearMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If {lean}`ψ ∘ₗ φ = id`, then {lean}`φ ∘ₗ ψ` is an idempotent of {lean}`Module.End R M`: the
idempotent attached to the retract {lean}`N` of {lean}`M`, with inclusion {lean}`φ` and retraction
{lean}`ψ`. -/
theorem isIdempotentElem_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    IsIdempotentElem (φ ∘ₗ ψ : Module.End R M) := by
  unfold IsIdempotentElem
  ext x
  simp [← comp_apply ψ φ, h]

/-- If {lean}`ψ ∘ₗ φ = id`, the range of {lean}`φ ∘ₗ ψ` is the range of {lean}`φ`. -/
theorem range_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : range (φ ∘ₗ ψ) = range φ :=
  range_comp_of_range_eq_top _ (range_eq_top.2 (surjective_of_comp_eq_id φ ψ h))

/-- If {lean}`ψ ∘ₗ φ = id`, the kernel of {lean}`φ ∘ₗ ψ` is the kernel of {lean}`ψ`. -/
theorem ker_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : ker (φ ∘ₗ ψ) = ker ψ :=
  ker_comp_of_ker_eq_bot _ (ker_eq_bot_of_injective (injective_of_comp_eq_id φ ψ h))

/-- For submodules $`Z \le A` over {lean}`K`, a {lean}`K`-linear left inverse $`p : V \to Z` of the
inclusion of {lean}`Z` ({lean}`∀ z : Z, p z = z` on {lean}`Z`), and a submodule {lean}`N` over a
scalar ring {lean}`S` acting through {lean}`K`, the part $`N \cap Z` of {lean}`N` lying in {lean}`Z`
lies in the image $`p (N \cap A)`. For $`A = \top` and {lean}`p` a projection this is
{name (scope := "TauCeti.LinearAlgebra.Projection")}`Submodule.comap_subtype_le_map_projectionOnto`.
-/
theorem _root_.Submodule.comap_subtype_le_map_inf_of_le {S K V : Type*} [Semiring S] [Semiring K]
    [AddCommMonoid V] [Module K V] [Module S K] [Module S V] [IsScalarTower S K V]
    {Z A : Submodule K V} (hZA : Z ≤ A) (p : V →ₗ[K] Z) (hp : ∀ z : Z, p z = z)
    (N : Submodule S V) :
    N.comap (Z.subtype.restrictScalars S) ≤ (N ⊓ A.restrictScalars S).map (p.restrictScalars S) :=
  fun z hz ↦ ⟨z, ⟨hz, hZA z.property⟩, hp z⟩

end Semiring

section AddCommGroup

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

section LeftInverse

variable {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If {lean}`ψ ∘ₗ φ = id`, then {lean}`id - φ ∘ₗ ψ` is idempotent. -/
theorem isIdempotentElem_id_sub_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    IsIdempotentElem (id - φ ∘ₗ ψ) :=
  (isIdempotentElem_comp_of_comp_eq_id h).one_sub

/-- If {lean}`ψ ∘ₗ φ = id`, then {lean}`ψ` kills the range of {lean}`id - φ ∘ₗ ψ`. -/
theorem comp_id_sub_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : ψ ∘ₗ (id - φ ∘ₗ ψ) = 0 := by
  rw [comp_sub, comp_id, ← comp_assoc, h, id_comp, sub_self]

/-- If {lean}`ψ ∘ₗ φ = id`, then {lean}`id - φ ∘ₗ ψ` kills the range of {lean}`φ`. -/
theorem id_sub_comp_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : (id - φ ∘ₗ ψ) ∘ₗ φ = 0 := by
  rw [sub_comp, id_comp, comp_assoc, h, comp_id, sub_self]

end LeftInverse

section Endomorphism

variable {φ ψ : Module.End R M}

/-- If {lean}`ψ ∘ₗ φ = id`, then $`id - \varphi` maps the {lean}`ψ`-fixed vectors into the kernel of
{lean}`ψ`. -/
theorem id_sub_apply_mem_ker_of_mem_fixedSubmodule (h : ψ ∘ₗ φ = id) {x : M}
    (hx : x ∈ ψ.fixedSubmodule) : (id - φ : Module.End R M) x ∈ ker ψ := by
  rw [mem_fixedSubmodule_iff] at hx
  simpa [hx, sub_eq_zero] using congr($h x).symm

/-- If {lean}`ψ ∘ₗ φ = id`, the map $`id - \varphi` from the {lean}`ψ`-fixed vectors to the kernel
of {lean}`ψ`. -/
def fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) : ψ.fixedSubmodule →ₗ[R] ker ψ :=
  (id - φ : Module.End R M).restrict fun _ ↦ id_sub_apply_mem_ker_of_mem_fixedSubmodule h

/-- {name}`LinearMap.fixedSubmoduleToKer` sends a {lean}`ψ`-fixed vector {lean}`x` to
{lean}`x - φ x`. -/
@[simp]
theorem coe_fixedSubmoduleToKer_apply (h : ψ ∘ₗ φ = id) (x : ψ.fixedSubmodule) :
    (fixedSubmoduleToKer h x : M) = x - φ x :=
  (rfl)

/-- If {lean}`ψ ∘ₗ φ = id`, the kernel of $`id - \varphi` on the {lean}`ψ`-fixed vectors consists of
the {lean}`ψ`-fixed vectors that are also fixed by {lean}`φ`. -/
theorem ker_fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) :
    ker (fixedSubmoduleToKer h) = φ.fixedSubmodule.comap ψ.fixedSubmodule.subtype := by
  ext x
  simp [← Submodule.coe_eq_zero, sub_eq_zero, eq_comm (a := (x : M))]

/-- If {lean}`ψ ∘ₗ φ = id`, the kernel of $`id - \varphi` on the {lean}`ψ`-fixed vectors, viewed in
{lean}`M`, is the submodule of vectors fixed by both {lean}`φ` and {lean}`ψ`. -/
theorem map_ker_fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) :
    (ker (fixedSubmoduleToKer h)).map ψ.fixedSubmodule.subtype =
      φ.fixedSubmodule ⊓ ψ.fixedSubmodule := by
  rw [ker_fixedSubmoduleToKer h, Submodule.map_comap_subtype, inf_comm]

end Endomorphism

end AddCommGroup

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If {lean}`ψ ∘ₗ φ = id`, the projection onto {lean}`range φ` along {lean}`ker ψ` is
{lean}`φ ∘ₗ ψ`. -/
theorem projection_range_ker_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    (range φ).projection (ker ψ) (isCompl_range_ker_of_leftInverse (LinearMap.congr_fun h)) =
      φ ∘ₗ ψ :=
  IsIdempotentElem.ext (Submodule.isIdempotentElem_projection _)
    (isIdempotentElem_comp_of_comp_eq_id h)
    ⟨by rw [Submodule.range_projection, range_comp_of_comp_eq_id h],
      by rw [Submodule.ker_projection, ker_comp_of_comp_eq_id h]⟩

/-- If {lean}`ψ ∘ₗ φ = id`, the projection onto {lean}`ker ψ` along {lean}`range φ` is
{lean}`id - φ ∘ₗ ψ`. -/
theorem projection_ker_range_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    (ker ψ).projection (range φ) (isCompl_range_ker_of_leftInverse (LinearMap.congr_fun h)).symm =
      id - φ ∘ₗ ψ :=
  IsIdempotentElem.ext (Submodule.isIdempotentElem_projection _)
    (isIdempotentElem_id_sub_comp_of_comp_eq_id h)
    ⟨by rw [Submodule.range_projection, ker_eq_range_of_comp_eq_id h],
      by rw [Submodule.ker_projection, ← IsIdempotentElem.range_eq_ker
        (isIdempotentElem_comp_of_comp_eq_id h), range_comp_of_comp_eq_id h]⟩

variable {q : Rˣ}

/-- A composite acting by a unit splits the middle module as kernel and range. -/
theorem isCompl_ker_range_of_comp_eq_smul (h : ∀ y, ψ (φ y) = (q : R) • y) :
    IsCompl (ker ψ) (range φ) := by
  have he : ⇑(ψ ∘ₗ φ) = (q • · : N → N) := by
    funext y
    rw [comp_apply, h, Units.smul_def]
  have hb : Function.Bijective (ψ ∘ₗ φ) := by
    rw [he]
    exact MulAction.bijective q
  exact (bijective_comp_iff.mp hb).2.1.symm

/-- If the composite acts by a unit, subtracting the normalized image gives
the projection onto the kernel along the range. -/
theorem projection_ker_range_apply_of_comp_eq_smul (h : ∀ y, ψ (φ y) = (q : R) • y) (x : M) :
    (ker ψ).projection (range φ) (isCompl_ker_range_of_comp_eq_smul h) x =
      x - (↑q⁻¹ : R) • φ (ψ x) := by
  have hs := isCompl_ker_range_of_comp_eq_smul h
  obtain ⟨y, hy⟩ := Submodule.sub_projection_mem hs x
  have he : (q : R) • y = ψ x := by
    simpa only [h, map_sub, mem_ker.mp (Submodule.projection_apply_mem hs x), sub_zero]
      using congrArg ψ hy
  rw [← he, map_smul, smul_smul]
  simp [hy]

end Ring

section DivisionRing

variable {K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [FiniteDimensional K M]

/-- *Two retractions with sections are conjugate.* Let {lean}`M` be finite-dimensional over a
division ring, and let {lean}`ψ₁` and {lean}`ψ₂` of type {lean}`M →ₗ[K] N` have right inverses
$`\varphi_1 \varphi_2`, so $`\psi_i \circ \varphi_i = \operatorname{id}`. Some automorphism $`e` of
{lean}`M` carries the first pair to the second: $`\psi_2 \circ e = \psi_1` and
$`e \circ \varphi_1 = \varphi_2`. It is
$`e = \varphi_2 \psi_1 + \sigma(\operatorname{id} - \varphi_1 \psi_1)` for an isomorphism $`\sigma`
from {lean}`ker ψ₁` onto {lean}`ker ψ₂`, which exists because both kernels have dimension
$`\operatorname{finrank}(M) - \operatorname{finrank}(N)`. -/
theorem exists_linearEquiv_comp_eq_of_comp_eq_id {φ₁ φ₂ : N →ₗ[K] M} {ψ₁ ψ₂ : M →ₗ[K] N}
    (h₁ : ψ₁ ∘ₗ φ₁ = id) (h₂ : ψ₂ ∘ₗ φ₂ = id) :
    ∃ e : M ≃ₗ[K] M, ψ₂ ∘ₗ e.toLinearMap = ψ₁ ∧ e.toLinearMap ∘ₗ φ₁ = φ₂ := by
  have hψφ₁ (c : N) : ψ₁ (φ₁ c) = c := LinearMap.congr_fun h₁ c
  have hψφ₂ (c : N) : ψ₂ (φ₂ c) = c := LinearMap.congr_fun h₂ c
  have hfin : Module.finrank K (ker ψ₁) = Module.finrank K (ker ψ₂) := by
    have hr₁ := ψ₁.finrank_range_add_finrank_ker
    have hr₂ := ψ₂.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr fun c ↦ ⟨_, hψφ₁ c⟩, finrank_top] at hr₁
    rw [range_eq_top.mpr fun c ↦ ⟨_, hψφ₂ c⟩, finrank_top] at hr₂
    omega
  let σ := LinearEquiv.ofFinrankEq _ _ hfin
  -- The projection `id - φ₁ ψ₁` onto `ker ψ₁`.
  let p : M →ₗ[K] ker ψ₁ := (id - φ₁ ∘ₗ ψ₁).codRestrict _ fun x ↦ by simp [hψφ₁]
  have hp (x : M) : (p x : M) = x - φ₁ (ψ₁ x) := by simp [p, codRestrict_apply]
  let f := φ₂ ∘ₗ ψ₁ + (ker ψ₂).subtype ∘ₗ σ.toLinearMap ∘ₗ p
  have hψf (x : M) : ψ₂ (f x) = ψ₁ x := by
    have := (σ (p x)).property
    rw [mem_ker] at this
    simp [f, hψφ₂, this]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have hψx : ψ₁ x = 0 := by rw [← hψf, hx, map_zero]
    have hpx : p x = 0 := σ.injective <| Subtype.ext <| by simpa [f, hψx] using hx
    simpa [hp, hψx] using congrArg Subtype.val hpx
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, ext fun x ↦ by simp [hψf], ext fun c ↦ ?_⟩
  have : p (φ₁ c) = 0 := Subtype.ext <| by rw [hp, hψφ₁, sub_self, ZeroMemClass.coe_zero]
  simp [f, hψφ₁, this]

end DivisionRing

end LinearMap
