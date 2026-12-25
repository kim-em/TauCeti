/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Form-preserving equivalences and the quotient by the kernel

Let $`B : V \times V \to P` and $`B' : W \times W \to P` be bilinear maps with values in the same
module, and $`e : V \simeq_R W` an $`R`-linear equivalence with $`B'(e(v), e(w)) = B(v, w)`.
Then $`e` carries the kernel of $`B`, the vectors pairing to zero with everything, onto the kernel
of $`B'`, and so descends to a linear equivalence $`V / \ker B \simeq W / \ker B'`,
$`[v] \mapsto [e v]`. A reflexive sesquilinear map descends to the quotient by its kernel, and the
descended map has trivial left kernel.

## Main definitions

* {forward}`LinearMap.BilinMap.quotKerCongr`: the equivalence $`V / \ker B \simeq W / \ker B'`
  induced by a form-preserving linear equivalence.

## Main results

* {forward}`LinearMap.BilinMap.apply_mem_ker_iff`: $`e(v)` lies in the kernel of $`B'` exactly when
  $`v` lies in the kernel of $`B`.
* {forward}`LinearMap.BilinMap.map_ker_eq_ker`: $`e` carries the kernel of $`B` onto the kernel of
  $`B'`.
* {forward}`LinearMap.IsRefl.separatingLeft_liftQ₂_ker`: a reflexive sesquilinear map descended to
  the quotient by its kernel is left-separating.
-/

public section

namespace LinearMap.BilinMap

variable {R V W P : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommMonoid P] [Module R P]
  {B : V →ₗ[R] V →ₗ[R] P} {B' : W →ₗ[R] W →ₗ[R] P}

/-- A linear equivalence {lean}`e` with $`B'(e(v), e(w)) = B(v, w)` maps a vector into the kernel of
{lean}`B'` exactly when the vector lies in the kernel of {lean}`B`. -/
theorem apply_mem_ker_iff (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) {v : V} :
    e v ∈ LinearMap.ker B' ↔ v ∈ LinearMap.ker B := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  refine ⟨fun h w ↦ he v w ▸ h (e w), fun h u ↦ ?_⟩
  rw [← e.apply_symm_apply u, he, h]

/-- A linear equivalence {lean}`e` with $`B'(e(v), e(w)) = B(v, w)` carries the kernel of {lean}`B`
onto the kernel of {lean}`B'`. -/
theorem map_ker_eq_ker (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) :
    (LinearMap.ker B).map (e : V →ₗ[R] W) = LinearMap.ker B' := by
  ext u
  rw [Submodule.mem_map_equiv, ← apply_mem_ker_iff e he, e.apply_symm_apply]

variable (B B') in
/-- A linear equivalence {lean}`e` with $`B'(e(v), e(w)) = B(v, w)` descends to the linear
equivalence {lean}`V ⧸ ker B ≃ W ⧸ ker B'`, $`[v] \mapsto [e v]`. -/
noncomputable def quotKerCongr (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) :
    (V ⧸ LinearMap.ker B) ≃ₗ[R] W ⧸ LinearMap.ker B' :=
  Submodule.Quotient.equiv _ _ e (map_ker_eq_ker e he)

/-- {name}`quotKerCongr` sends the class of {lean}`v` to the class of {lean}`e v`. -/
@[simp]
theorem quotKerCongr_mk (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) (v : V) :
    quotKerCongr B B' e he (Submodule.Quotient.mk v) = Submodule.Quotient.mk (e v) :=
  (rfl)

/-- The inverse of {name}`quotKerCongr` sends the class of {lean}`u` to the class of $`e^{-1} u`. -/
@[simp]
theorem quotKerCongr_symm_mk (e : V ≃ₗ[R] W) (he : ∀ v w, B' (e v) (e w) = B v w) (u : W) :
    (quotKerCongr B B' e he).symm (Submodule.Quotient.mk u) = Submodule.Quotient.mk (e.symm u) :=
  (rfl)

end LinearMap.BilinMap

namespace LinearMap.IsRefl

variable {R S M P : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module S P] {I₁ I₂ : R →+* S} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] P}

/-- A reflexive sesquilinear map descended to the quotient by its kernel, $`[x], [y] \mapsto B x y`,
has trivial left kernel. -/
theorem separatingLeft_liftQ₂_ker (hB : B.IsRefl) :
    (hB.liftQ₂ B (LinearMap.ker B) le_rfl).SeparatingLeft := by
  intro x hx
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  ext y
  exact hx (Submodule.Quotient.mk y)

end LinearMap.IsRefl
