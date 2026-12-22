/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorProduct

import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# R-matrices of bialgebras

An R-matrix of a bialgebra $`H` over a commutative semiring $`k` is a unit
{forward (full := TauCeti.RMatrix.R)}`R` of $`H \otimes_{k} H` such that
$`\Delta^{\mathrm{op}}(h) = R \Delta(h) R^{-1}` for all $`h : H`,
$`(\Delta \otimes id) R = R_{13} R_{23}` and $`(id \otimes \Delta) R = R_{13} R_{12}`. A bialgebra
with an R-matrix is a quasitriangular bialgebra.

For $`R = \Sigma a_i \otimes b_i`, the legs of {forward (full := TauCeti.RMatrix.R)}`R` in
$`(H \otimes_{k} H) \otimes_{k} H` are the images of {forward (full := TauCeti.RMatrix.R)}`R` under
three algebra maps of Mathlib:

* $`R_{12} = \Sigma (a_i \otimes b_i) \otimes 1` is {name}`Algebra.TensorProduct.includeLeft`
  applied to $`R`;
* $`R_{13} = \Sigma (a_i \otimes 1) \otimes b_i` is {name}`Algebra.TensorProduct.map` of
  {name (full := Algebra.TensorProduct.includeLeft)}`includeLeft` and {name}`AlgHom.id` $`k` $`H`,
  applied to $`R`;
* $`R_{23} = \Sigma (1 \otimes a_i) \otimes b_i` is {name}`Algebra.TensorProduct.map` of
  {name (full := Algebra.TensorProduct.includeRight)}`includeRight` and {name}`AlgHom.id` $`k` $`H`,
  applied to $`R`.

The identity for $`\Delta \otimes id` lives in $`(H \otimes_{k} H) \otimes_{k} H` and uses these
legs. The identity for $`id \otimes \Delta` lives in $`H \otimes_{k} (H \otimes_{k} H)` and uses the
legs $`R_{13} = \Sigma a_i \otimes (1 \otimes b_i)` and
$`R_{12} = \Sigma a_i \otimes (b_i \otimes 1)` of that bracketing. The Yang-Baxter equation is
stated in $`(H \otimes_{k} H) \otimes_{k} H`.

## Main definitions

* {forward}`TauCeti.RMatrix` $`k` $`H`: the R-matrices of the bialgebra $`H`.
* {forward}`TauCeti.RMatrix.map`: the image $`(f \otimes f) R` of an R-matrix under a surjective
  bialgebra morphism $`f`, in particular under a bialgebra equivalence.
* {forward}`TauCeti.RMatrix.ofIsCocomm`: the R-matrix $`1` of a cocommutative bialgebra.

## Main statements

* {forward}`TauCeti.RMatrix.comm_comul_eq`: $`\Delta^{\mathrm{op}}(h) = R \Delta(h) R^{-1}`.
* {forward}`TauCeti.RMatrix.includeLeft_mul_map_comul`:
  $`R_{12} (\Delta \otimes id)(y) = (\Delta^{\mathrm{op}} \otimes id)(y) R_{12}`.
* {forward}`TauCeti.RMatrix.projectRight_R` and {forward}`TauCeti.RMatrix.projectLeft_R`: the counit
  identities $`(\varepsilon \otimes id) R = 1` and $`(id \otimes \varepsilon) R = 1`. The same
  identities hold for $`R^{-1}`.
* {forward}`TauCeti.RMatrix.comul_left_inv`:
  $`(\Delta \otimes id) R^{-1} = R_{23}^{-1} R_{13}^{-1}`.
* {forward}`TauCeti.RMatrix.comul_right_inv`:
  $`(id \otimes \Delta) R^{-1} = R_{12}^{-1} R_{13}^{-1}`.
* {forward}`TauCeti.RMatrix.yang_baxter`: the Yang-Baxter equation
  $`R_{12} R_{13} R_{23} = R_{23} R_{13} R_{12}`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor Categories_, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 8.3.1.
* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open _root_.Algebra.TensorProduct in
/-- An R-matrix of a bialgebra {lean}`H` over {lean}`k`: a unit
{forward (full := TauCeti.RMatrix.R)}`R` of $`H \otimes_{k} H` with
$`\Delta^{\mathrm{op}}(h) R = R \Delta(h)` for all $`h`, $`(\Delta \otimes id) R = R_{13} R_{23}` in
$`(H \otimes_{k} H) \otimes_{k} H` and $`(id \otimes \Delta) R = R_{13} R_{12}` in
$`H \otimes_{k} (H \otimes_{k} H)`. -/
@[ext]
structure RMatrix (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] where
  /-- The R-matrix, a unit of $`H \otimes_{k} H`. -/
  R : (H ⊗[k] H)ˣ
  /-- The opposite comultiplication is the conjugate of the comultiplication by
  {name (full := TauCeti.RMatrix.R)}`R`. -/
  comm_comul_mul : ∀ h : H,
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) * R =
      R * Bialgebra.comulAlgHom k H h
  /-- $`(\Delta \otimes id) R = R_{13} R_{23}` in $`(H \otimes_{k} H) \otimes_{k} H`. -/
  comul_left :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (R : H ⊗[k] H) =
      map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (R : H ⊗[k] H)
  /-- $`(id \otimes \Delta) R = R_{13} R_{12}` in $`H \otimes_{k} (H \otimes_{k} H)`. -/
  comul_right :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (R : H ⊗[k] H) =
      map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H) *
        map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (R : H ⊗[k] H)

namespace RMatrix

open _root_.Algebra.TensorProduct

variable {k H H' : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring H']
  [Bialgebra k H']

/-- The opposite comultiplication is $`h \mapsto R \Delta(h) R^{-1}`. -/
theorem comm_comul_eq (r : RMatrix k H) (h : H) :
    Algebra.TensorProduct.comm k H H (Bialgebra.comulAlgHom k H h) =
      r.R * Bialgebra.comulAlgHom k H h * ↑r.R⁻¹ := by
  rw [← r.comm_comul_mul, mul_assoc, Units.mul_inv, mul_one]

/-- The counit identity $`(\varepsilon \otimes id) R = 1`. -/
@[simp]
theorem projectRight_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (r.R : H ⊗[k] H) = 1 := by
  let ψ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectRight : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `ψ ⊗ id` to `(Δ ⊗ id) R = R₁₃ R₂₃`: the result is `R = (1 ⊗ (ε ⊗ id) R) R`.
  have hΔ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) =
        includeRight (ψ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂₃ (z : H ⊗[k] H) :
      map ψ (AlgHom.id k H) (map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map ψ (AlgHom.id k H)) r.comul_left
  rw [hΔ, map_mul, h₁₃, h₂₃] at h
  have h₁ : includeRight (ψ r.R) = (1 : H ⊗[k] H) := r.R.isUnit.mul_eq_right.1 h.symm
  simpa [ψ] using congrArg ψ h₁

/-- The counit identity $`(id \otimes \varepsilon) R = 1`. -/
@[simp]
theorem projectLeft_R (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (r.R : H ⊗[k] H) = 1 := by
  let φ : H ⊗[k] H →ₐ[k] H :=
    (Bialgebra.TensorProduct.projectLeft : H ⊗[k] H →ₐc[k] H).toAlgHom
  -- Apply `id ⊗ φ` to `(id ⊗ Δ) R = R₁₃ R₁₂`: the result is `R = ((id ⊗ ε) R ⊗ 1) R`.
  have hΔ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₃ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) z) =
        (includeLeft : H →ₐ[k] H ⊗[k] H) (φ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁₂ (z : H ⊗[k] H) :
      map (AlgHom.id k H) φ (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (map (AlgHom.id k H) φ) r.comul_right
  rw [hΔ, map_mul, h₁₃, h₁₂] at h
  have h₁ : (includeLeft : H →ₐ[k] H ⊗[k] H) (φ r.R) = (1 : H ⊗[k] H) :=
    r.R.isUnit.mul_eq_right.1 h.symm
  simpa [φ] using congrArg φ h₁

/-- The counit identity $`(\varepsilon \otimes id) R^{-1} = 1`. -/
@[simp]
theorem projectRight_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectRight (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectRight r.R.inv_mul
  rwa [map_mul, r.projectRight_R, mul_one, map_one] at h

/-- The counit identity $`(id \otimes \varepsilon) R^{-1} = 1`. -/
@[simp]
theorem projectLeft_R_inv (r : RMatrix k H) :
    Bialgebra.TensorProduct.projectLeft (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
  have h := congrArg Bialgebra.TensorProduct.projectLeft r.R.inv_mul
  rwa [map_mul, r.projectLeft_R, mul_one, map_one] at h

/-- $`(\Delta \otimes id) R^{-1} = R_{23}^{-1} R_{13}^{-1}` in $`(H \otimes_{k} H) \otimes_{k} H`.
-/
theorem comul_left_inv (r : RMatrix k H) :
    map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (↑r.R⁻¹ : H ⊗[k] H) :=
  Units.map_inv_eq_mul_of_map_eq_mul _ _ _ r.R r.comul_left

/-- $`(id \otimes \Delta) R^{-1} = R_{12}^{-1} R_{13}^{-1}` in $`H \otimes_{k} (H \otimes_{k} H)`.
-/
theorem comul_right_inv (r : RMatrix k H) :
    map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) (↑r.R⁻¹ : H ⊗[k] H) =
      map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) *
        map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H) (↑r.R⁻¹ : H ⊗[k] H) :=
  Units.map_inv_eq_mul_of_map_eq_mul _ _ _ r.R r.comul_right

/-- Conjugation by $`R_{12}` turns $`\Delta \otimes id` into $`\Delta^{\mathrm{op}} \otimes id` on
$`H \otimes_{k} H`. -/
theorem includeLeft_mul_map_comul (r : RMatrix k H) (y : H ⊗[k] H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y =
      map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)
          (map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) y) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [map_tmul, includeLeft_apply, tmul_mul_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      r.comm_comul_mul, one_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]

/-- The Yang-Baxter equation $`R_{12} R_{13} R_{23} = R_{23} R_{13} R_{12}` in
$`(H \otimes_{k} H) \otimes_{k} H`. -/
theorem yang_baxter (r : RMatrix k H) :
    (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) =
      map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) (r.R : H ⊗[k] H) *
        (includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) r.R := by
  rw [mul_assoc, ← r.comul_left, r.includeLeft_mul_map_comul, r.comul_left, map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (AlgHom.congr_fun map_comm_comp_map_includeLeft _)
    (AlgHom.congr_fun map_comm_comp_map_includeRight _)) rfl

variable (k H) in
/-- For a cocommutative bialgebra, $`1` is an R-matrix. -/
def ofIsCocomm [Coalgebra.IsCocomm k H] : RMatrix k H where
  R := 1
  comm_comul_mul h := by
    rw [← AlgEquiv.coe_toLinearEquiv (Algebra.TensorProduct.comm k H H),
      Algebra.TensorProduct.comm_toLinearEquiv]
    simp
  comul_left := by simp
  comul_right := by simp

@[simp]
theorem ofIsCocomm_R [Coalgebra.IsCocomm k H] : (ofIsCocomm k H).R = 1 :=
  (rfl)

section Map

variable (r : RMatrix k H) (f : H →ₐc[k] H')

private theorem comm_comul_mul_map (hf : Function.Surjective f) (h' : H') :
    Algebra.TensorProduct.comm k H' H' (Bialgebra.comulAlgHom k H' h') *
        map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R =
      map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R * Bialgebra.comulAlgHom k H' h' := by
  obtain ⟨h, rfl⟩ := hf h'
  simp only [BialgHom.comulAlgHom_apply_map, comm_comp_map_apply, ← map_mul, r.comm_comul_mul]

private theorem comul_left_map :
    map (Bialgebra.comulAlgHom k H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) =
      map (includeLeft : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) *
        map (includeRight : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) := by
  -- Each leg map commutes with `f ⊗ f` up to `(f ⊗ f) ⊗ f`.
  rw [← AlgHom.comp_apply,
    map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (BialgHom.map_comp_comulAlgHom f),
    AlgHom.comp_apply, r.comul_left, map_mul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (map_comp_includeLeft _ _)) _).symm
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_left (f : H →ₐ[k] H') (map_comp_includeRight _ _)) _).symm

private theorem comul_right_map :
    map (AlgHom.id k H') (Bialgebra.comulAlgHom k H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) =
      map (AlgHom.id k H') (includeRight : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) *
        map (AlgHom.id k H') (includeLeft : H' →ₐ[k] H' ⊗[k] H')
      (map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R) := by
  -- Each leg map commutes with `f ⊗ f` up to `f ⊗ (f ⊗ f)`.
  rw [← AlgHom.comp_apply,
    map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (BialgHom.map_comp_comulAlgHom f),
    AlgHom.comp_apply, r.comul_right, map_mul]
  exact congrArg₂ (· * ·)
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeRight _ _)) _).symm
    (AlgHom.congr_fun
      (map_comp_map_of_comp_eq_right (f : H →ₐ[k] H') (map_comp_includeLeft _ _)) _).symm

/-- The image $`(f \otimes f) R` of an R-matrix {name}`R` of {lean}`H` under a surjective bialgebra
morphism {lean}`f : H →ₐc[k] H'`, as an R-matrix of {lean}`H'`. A bialgebra equivalence $`e` gives
{lean}`fun (e : H ≃ₐc[k] H') => r.map e.toBialgHom e.surjective`. -/
def map (hf : Function.Surjective f) : RMatrix k H' where
  R := Units.map
    (Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') : H ⊗[k] H →* H' ⊗[k] H') r.R
  comm_comul_mul := comm_comul_mul_map r f hf
  comul_left := comul_left_map r f
  comul_right := comul_right_map r f

@[simp]
theorem coe_map_R (hf : Function.Surjective f) :
    ((r.map f hf).R : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') r.R :=
  (rfl)

@[simp]
theorem coe_map_R_inv (hf : Function.Surjective f) :
    (↑(r.map f hf).R⁻¹ : H' ⊗[k] H') =
      Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H') ↑r.R⁻¹ :=
  (rfl)

end Map

end RMatrix

end TauCeti
