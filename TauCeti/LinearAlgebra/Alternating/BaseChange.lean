/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars for alternating maps

Let $`A` be a commutative $`R`-algebra. An $`R`-alternating map $`f` from $`M` to $`N` in $`n`
arguments (an {name}`AlternatingMap` indexed by $`\operatorname{Fin} n`) extends uniquely to an
$`A`-alternating map $`\operatorname{baseChange}_A(f)`, in $`n` arguments from
$`A \otimes_{R} M` to $`A \otimes_{R} N`, with
$`\operatorname{baseChange}_A(f)(i \mapsto a_i \otimes m_i) = (\prod_i a_i) \otimes f(m)`
({forward}`AlternatingMap.baseChange_tmul`). It is constructed through the universal property of
exterior powers and the comparison
$`A \otimes_{R} \bigwedge_{R}^{n} M \simeq \bigwedge_{A}^{n} (A \otimes_{R} M)`
({name}`exteriorPower.baseChangeEquiv`); this is the alternating analogue of
{name}`LinearMap.baseChange` and
{name (scope := "Mathlib.LinearAlgebra.BilinearForm.TensorProduct")}`LinearMap.BilinMap.baseChange`.

An $`A`-alternating map on $`A \otimes_{R} M` is determined by its values on the families
$`1 \otimes m_i` ({forward}`AlternatingMap.baseChange_ext`), or, in positive degree, by its interior
products with the tensors $`1 \otimes x` ({forward}`AlternatingMap.baseChange_ext_curryLeft`).
Inserting $`1 \otimes x` as first argument of $`\operatorname{baseChange}_A(f)` gives the extension
of scalars of {name}`AlternatingMap.curryLeft` applied to $`f` and $`x`
({forward}`AlternatingMap.curryLeft_baseChange`).

When $`M` is finite free, extension of scalars identifies $`A \otimes_{R}` (the $`R`-alternating
maps in $`n` arguments from $`M` to $`N`) with the $`A`-alternating maps on $`A \otimes_{R} M`
({forward}`AlternatingMap.baseChangeEquiv`), sending $`a \otimes f` to
$`a \cdot \operatorname{baseChange}_A(f)`. Taking $`M` a finite-dimensional Lie algebra, this is the
degreewise comparison of Chevalley–Eilenberg cochains with their extension of scalars.

## Main definitions

* {forward}`AlternatingMap.baseChange`: the extension of scalars of an alternating map.
* {forward}`AlternatingMap.baseChangeEquiv`: for finite free $`M`, the isomorphism of $`A`-modules
  between $`A \otimes_{R}` (the $`R`-alternating maps in $`n` arguments from $`M` to $`N`) and the
  $`A`-alternating maps in $`n` arguments from $`A \otimes_{R} M` to $`A \otimes_{R} N`.

## Main results

* {forward}`AlternatingMap.baseChange_tmul`: the value on a family of pure tensors.
* {forward}`AlternatingMap.baseChange_ext`, {forward}`AlternatingMap.baseChange_ext_curryLeft`:
  extensionality for alternating maps on $`A \otimes_{R} M`.
* {forward}`AlternatingMap.curryLeft_baseChange`: compatibility with interior products.
* {forward}`AlternatingMap.baseChangeEquiv_tmul`: the comparison on pure tensors.
-/

public section

open TensorProduct

namespace AlternatingMap

variable {R : Type*} (A : Type*) {M N P : Type*}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]

/-- The extension of scalars of an alternating map: the {lean}`A`-alternating map on
$`A \otimes_{R} M` sending $`(a_i \otimes m_i)_i` to $`(\prod_i a_i) \otimes f(m)`. -/
noncomputable def baseChange {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N) :
    (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] N) :=
  exteriorPower.alternatingMapLinearEquiv.symm
    ((exteriorPower.alternatingMapLinearEquiv f).baseChange A ∘ₗ
      (exteriorPower.baseChangeEquiv R M A n).symm.toLinearMap)

/-- The extension of scalars of {lean}`f` on a family of pure tensors. -/
@[simp]
theorem baseChange_tmul {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N) (a : Fin n → A) (m : Fin n → M) :
    f.baseChange A (fun i ↦ a i ⊗ₜ m i) = (∏ i, a i) ⊗ₜ f m := by
  simp [baseChange]

/-- Two {lean}`A`-alternating maps on $`A \otimes_{R} M` agree as soon as they agree on all families
of tensors $`1 \otimes m_i`. -/
theorem baseChange_ext {n : ℕ} {f g : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] P}
    (h : ∀ m : Fin n → M, f (fun i ↦ 1 ⊗ₜ m i) = g (fun i ↦ 1 ⊗ₜ m i)) : f = g := by
  set e := exteriorPower.baseChangeEquiv R M A n
  set F := exteriorPower.alternatingMapLinearEquiv f
  set G := exteriorPower.alternatingMapLinearEquiv g
  have h1 : (F ∘ₗ e.toLinearMap).restrictScalars R ∘ₗ TensorProduct.mk R A _ 1 =
      (G ∘ₗ e.toLinearMap).restrictScalars R ∘ₗ TensorProduct.mk R A _ 1 := by
    ext m
    simp [e, F, G, h]
  have hFG : F ∘ₗ e.toLinearMap = G ∘ₗ e.toLinearMap :=
    (LinearMap.liftBaseChangeEquiv A).symm.injective (LinearMap.ext fun x ↦ by
      simpa using congr($h1 x))
  apply exteriorPower.alternatingMapLinearEquiv.injective
  exact LinearMap.ext fun y ↦ by simpa using congr($hFG (e.symm y))

/-- Two {lean}`A`-alternating maps on $`A \otimes_{R} M` in $`n + 1` arguments agree as soon as
their interior products with all tensors $`1 \otimes x` agree. -/
theorem baseChange_ext_curryLeft {n : ℕ} {f g : (A ⊗[R] M) [⋀^Fin (n + 1)]→ₗ[A] P}
    (h : ∀ x : M, f.curryLeft (1 ⊗ₜ x) = g.curryLeft (1 ⊗ₜ x)) : f = g := by
  refine baseChange_ext A fun m ↦ ?_
  have hcons : Matrix.vecCons ((1 : A) ⊗ₜ[R] m 0) (fun i ↦ 1 ⊗ₜ m i.succ) =
      fun i ↦ 1 ⊗ₜ m i :=
    Fin.cons_self_tail (fun i ↦ (1 : A) ⊗ₜ[R] m i)
  simpa [curryLeft_apply_apply, hcons] using congr($(h (m 0)) (fun i ↦ 1 ⊗ₜ m i.succ))

/-- The extension of scalars of the zero map is zero. -/
@[simp]
theorem baseChange_zero {n : ℕ} : (0 : M [⋀^Fin n]→ₗ[R] N).baseChange A = 0 :=
  baseChange_ext A fun m ↦ by simp

/-- Extension of scalars of alternating maps is additive. -/
@[simp]
theorem baseChange_add {n : ℕ} (f g : M [⋀^Fin n]→ₗ[R] N) :
    (f + g).baseChange A = f.baseChange A + g.baseChange A :=
  baseChange_ext A fun m ↦ by simp [tmul_add]

/-- Extension of scalars of alternating maps is {lean}`R`-linear. -/
@[simp]
theorem baseChange_smul {n : ℕ} (r : R) (f : M [⋀^Fin n]→ₗ[R] N) :
    (r • f).baseChange A = r • f.baseChange A :=
  baseChange_ext A fun m ↦ by simp [tmul_smul]

/-- Extension of scalars of alternating maps commutes with negation. -/
@[simp]
theorem baseChange_neg {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N) :
    (-f).baseChange A = -f.baseChange A :=
  baseChange_ext A fun m ↦ by simp [tmul_neg]

/-- Extension of scalars of alternating maps commutes with subtraction. -/
@[simp]
theorem baseChange_sub {n : ℕ} (f g : M [⋀^Fin n]→ₗ[R] N) :
    (f - g).baseChange A = f.baseChange A - g.baseChange A :=
  baseChange_ext A fun m ↦ by simp [tmul_sub]

/-- Inserting $`1 \otimes x` as the first argument of the extension of scalars of {lean}`f` gives
the extension of scalars of {lean}`f.curryLeft x`. -/
@[simp]
theorem curryLeft_baseChange {n : ℕ} (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (x : M) :
    (f.baseChange A).curryLeft ((1 : A) ⊗ₜ x) = (f.curryLeft x).baseChange A := by
  refine baseChange_ext A fun m ↦ ?_
  have hcons : Matrix.vecCons ((1 : A) ⊗ₜ[R] x) (fun i ↦ 1 ⊗ₜ m i) =
      fun i ↦ 1 ⊗ₜ Matrix.vecCons x m i :=
    (Fin.comp_cons _ x m).symm
  simp [curryLeft_apply_apply, hcons]

section Equiv

variable (R M N) (n : ℕ) [Module.Free R M] [Module.Finite R M]

/-- For finite free {lean}`M`, extension of scalars identifies {lean}`A ⊗[R] (M [⋀^Fin n]→ₗ[R] N)`
with the {lean}`A`-alternating maps on $`A \otimes_{R} M` with values in $`A \otimes_{R} N`: it
sends $`a \otimes f` to $`a \cdot \operatorname{baseChange}_A(f)`
({forward}`AlternatingMap.baseChangeEquiv_tmul`). -/
noncomputable def baseChangeEquiv :
    A ⊗[R] (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[A] (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] N) :=
  LinearEquiv.baseChange R A _ _ exteriorPower.alternatingMapLinearEquiv ≪≫ₗ
    ((TensorProduct.isBaseChange R (⋀[R]^n M) A).linearMapLeftRight
      (TensorProduct.isBaseChange R N A)).equiv ≪≫ₗ
    LinearEquiv.congrLeft (A ⊗[R] N) A (exteriorPower.baseChangeEquiv R M A n) ≪≫ₗ
    exteriorPower.alternatingMapLinearEquiv.symm

variable {R M N n}

/-- The comparison {name}`AlternatingMap.baseChangeEquiv` on pure tensors. -/
@[simp]
theorem baseChangeEquiv_tmul (a : A) (f : M [⋀^Fin n]→ₗ[R] N) :
    baseChangeEquiv R A M N n (a ⊗ₜ f) = a • f.baseChange A := by
  refine baseChange_ext A fun m ↦ ?_
  have h := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange R _ A)
    (TensorProduct.mk R A N 1) (exteriorPower.alternatingMapLinearEquiv f)
    (exteriorPower.ιMulti R n m)
  simp only [TensorProduct.mk_apply] at h
  simp [baseChangeEquiv, IsBaseChange.equiv_tmul, h]

end Equiv

end AlternatingMap
