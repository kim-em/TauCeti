/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.OfGL
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of a matrix representation

For a homomorphism $`\psi : H \to GL_n(A)` the invariants of {name}`Representation.ofGL` of
$`\psi` are the vectors of $`A^n` fixed by every matrix $`\psi h`, that is, the intersection of
the kernels of $`\psi h - 1`. This file records the basic description of these invariants.
Restricting $`\psi` to a subgroup gives the invariants of that subgroup, such as an inertia or a
decomposition group.

## Main results

* {forward}`Representation.mem_invariants_ofGL`,
  {forward}`Representation.invariants_ofGL_eq_iInf_ker`: membership means that every $`\psi h` fixes
  the vector; equivalently the invariants are the intersection of the kernels of $`\psi h - 1`.
* {forward}`Representation.invariants_ofGL_eq_top_iff`: the invariants are everything exactly when
  $`\psi` is trivial.
* {forward}`Representation.invariants_ofGL_conj`: conjugating $`\psi` by a matrix $`M` moves the
  invariants by $`M`.
* {forward}`Representation.mem_invariants_ofGL_iff_of_forall_eq_diagonal`,
  {forward}`Representation.invariants_ofGL_eq_span_single_one`: if $`H` acts through diagonal
  matrices $`\operatorname{diag}(\chi, 1)` and $`\chi h_0 - 1` is a unit for some $`h_0`, the
  invariants are the line $`A e_2`.
-/

public section

open Matrix

namespace Representation

variable {H : Type*} [Group H] {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A]

/-- A vector is invariant under {lean}`Representation.ofGL ψ` exactly when every matrix $`\psi h`
fixes it. -/
theorem mem_invariants_ofGL {ψ : H →* GL n A} {v : n → A} :
    v ∈ (ofGL ψ).invariants ↔ ∀ h, (ψ h : Matrix n n A) *ᵥ v = v := by
  simp [mem_invariants]

/-- *The invariants are everything exactly when the representation is trivial.* -/
theorem invariants_ofGL_eq_top_iff {ψ : H →* GL n A} : (ofGL ψ).invariants = ⊤ ↔ ψ = 1 := by
  refine ⟨fun h ↦ MonoidHom.ext fun g ↦ ?_, fun h ↦ eq_top_iff.2 fun v _ ↦ by simp [h]⟩
  rw [MonoidHom.one_apply, Units.ext_iff, Units.val_one]
  exact Matrix.ext_iff_mulVec.2 fun v ↦ by
    simpa using mem_invariants_ofGL.1 (h ▸ Submodule.mem_top) g

/-- *Conjugating the representation transports the invariants.* Conjugating {lean}`ψ` by an
invertible matrix {lean}`M` moves the invariants by {lean}`M`. -/
theorem invariants_ofGL_conj (ψ : H →* GL n A) (M : GL n A) :
    (ofGL ((MulAut.conj M : GL n A →* GL n A).comp ψ)).invariants =
      (ofGL ψ).invariants.map (mulVecLin (M : Matrix n n A)) := by
  -- Multiplying by `M` is inverted by multiplying by `M⁻¹`.
  have key : ∀ x y : n → A, (M : Matrix n n A) *ᵥ x = y ↔ x = (↑M⁻¹ : Matrix n n A) *ᵥ y :=
    fun x y ↦ ⟨fun h ↦ by simp [← h, mulVec_mulVec], fun h ↦ by simp [h, mulVec_mulVec]⟩
  ext v
  simp only [Submodule.mem_map, mulVecLin_apply, key, exists_eq_right, mem_invariants_ofGL]
  refine forall_congr' fun g ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, Units.val_mul,
    ← mulVec_mulVec]
  rw [key]

/-- If {lean}`H` acts through diagonal matrices $`\operatorname{diag}(d(h))`, a vector {lean}`v` is
invariant exactly when $`d(h, i) \cdot v(i) = v(i)` for every $`h` and every index $`i`. -/
theorem mem_invariants_ofGL_iff_of_forall_eq_diagonal {ψ : H →* GL n A} {d : H → n → A}
    (hψ : ∀ h, (ψ h : Matrix n n A) = Matrix.diagonal (d h)) {v : n → A} :
    v ∈ (ofGL ψ).invariants ↔ ∀ h i, d h i * v i = v i := by
  rw [mem_invariants_ofGL]
  refine forall_congr' fun h ↦ ?_
  rw [hψ h, funext_iff]
  simp [mulVec_diagonal]

/-- The invariants of {lean}`Representation.ofGL ψ` are the intersection of the kernels of
$`\psi h - 1`. -/
theorem invariants_ofGL_eq_iInf_ker (ψ : H →* GL n A) :
    (ofGL ψ).invariants = ⨅ h, LinearMap.ker (mulVecLin (ψ h : Matrix n n A) - LinearMap.id) := by
  ext v
  simp [Submodule.mem_iInf, sub_eq_zero]

/-- *Acting through $`\operatorname{diag}(\chi, 1)` with a unit $`\chi(h_0) - 1` fixes exactly the
line $`A e_2`.* If every $`h` acts by a diagonal matrix $`\operatorname{diag}(\chi(h), 1)` and
{lean}`χ h₀ - 1` is a unit for one {lean}`h₀`, the invariants are the free rank-one direct summand
spanned by the second basis vector. -/
theorem invariants_ofGL_eq_span_single_one {ψ : H →* GL (Fin 2) A} {χ : H → A}
    (hψ : ∀ h, (ψ h : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![χ h, 1]) {h₀ : H}
    (hu : IsUnit (χ h₀ - 1)) : (ofGL ψ).invariants = A ∙ Pi.single 1 1 := by
  ext v
  rw [mem_invariants_ofGL_iff_of_forall_eq_diagonal hψ, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₀ : (χ h₀ - 1) * v 0 = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      simpa using h h₀ 0
    refine ⟨v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [(hu.mul_right_eq_zero).1 h₀]
    · simp
  · rintro ⟨a, rfl⟩ h i
    fin_cases i <;> simp

end Representation
