/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford involutions, the even part, and extension of scalars

This file records the structural properties of Mathlib's {name}`CliffordAlgebra.ofBaseChangeAux`,
the canonical map from a Clifford algebra into the Clifford algebra after extension of scalars: it
commutes with the grade involution and with Clifford conjugation, and it preserves the even
subalgebra. These are the compatibilities needed to transport twisted-conjugation actions and the
Lipschitz, Pin, and Spin subgroups along scalar extensions. It also transports isomorphisms of the
coefficient algebra, such as complex conjugation of $`\mathbb{C}` over $`\mathbb{R}`, to the
Clifford algebra after extension of scalars, and it records the universal property of the scalar
extension: an $`R`-algebra map out of $`C\ell(M, Q)` into an $`A`-algebra, such as a real Clifford
action on a complex vector space, extends uniquely to an $`A`-algebra map out of
$`C\ell(A \otimes M, Q_A)`. Finally, on the tensor carrier $`A \otimes_R C\ell(M, Q)` of Mathlib's
{name}`CliffordAlgebra.equivBaseChange`, it records the inverse-map forms of Mathlib's involution
and reversal laws for {name}`CliffordAlgebra.toBaseChange`, its naturality in quadratic isometries,
and identifies the $`\mathbb{Z}/2`-grading of $`C\ell(A \otimes M, Q_A)` with the scalar extension
of the grading of $`C\ell(M, Q)`.

## Main results

* {forward}`CliffordAlgebra.ofBaseChangeAux_involute` proves naturality of the grade involution.
* {forward}`CliffordAlgebra.ofBaseChangeAux_reverse` proves naturality of Clifford reversal.
* {forward}`CliffordAlgebra.ofBaseChangeAux_star` proves naturality of Clifford conjugation.
* {forward}`CliffordAlgebra.ofBaseChangeAux_mem_even` proves preservation of the even subalgebra.
* {forward}`CliffordAlgebra.ofBaseChangeAux_injective` proves injectivity for faithful flat
  extensions.
* {forward}`CliffordAlgebra.ofBaseChange_tmul`: {name}`CliffordAlgebra.ofBaseChange` sends
  $`a \otimes x` to $`a \cdot \operatorname{ofBaseChangeAux}(A, Q, x)`, and in particular
  $`1 \otimes x` to $`\operatorname{ofBaseChangeAux}(A, Q, x)`.
* {forward}`CliffordAlgebra.ofBaseChangeAux_baseChange` identifies direct and successive scalar
  extension.
* {forward}`CliffordAlgebra.baseChange_ringHom_ext`: a ring homomorphism out of
  $`C\ell(A \otimes M)` is determined by its values on the scalars of $`A` and on the vectors
  $`\iota(1 \otimes v)`.
* {forward}`CliffordAlgebra.baseChangeCongr` is the isomorphism
  $`C\ell(A \otimes M) \simeq C\ell(B \otimes M)` induced by an $`R`-algebra isomorphism
  ({name}`AlgEquiv`) $`A \simeq B` of coefficient algebras;
  {forward}`CliffordAlgebra.baseChangeCongr_unique` characterizes it, and it commutes with the grade
  involution, reversal and Clifford conjugation.
* {forward}`CliffordAlgebra.liftBaseChangeEquiv`: $`R`-algebra maps $`C\ell(M, Q) \to B` into an
  $`A`-algebra $`B` correspond to $`A`-algebra maps $`C\ell(A \otimes M, Q_A) \to B`;
  {forward}`CliffordAlgebra.eq_liftBaseChange_iff` characterizes the extension
  {forward}`CliffordAlgebra.liftBaseChange` by its restriction along
  {name}`CliffordAlgebra.ofBaseChangeAux`.
* {forward}`CliffordAlgebra.ofBaseChange_map_map` and {forward}`CliffordAlgebra.toBaseChange_map`:
  under {name}`CliffordAlgebra.ofBaseChange` and {name}`CliffordAlgebra.toBaseChange`, the algebra
  map induced by the extension {name}`QuadraticMap.Isometry.baseChange` of a quadratic isometry $`f`
  to $`A` corresponds to the scalar extension $`A \otimes \operatorname{map}(f)` of the algebra map
  induced by $`f`.
* {forward}`CliffordAlgebra.ofBaseChange_map_involute` and
  {forward}`CliffordAlgebra.ofBaseChange_map_reverse`: under {name}`CliffordAlgebra.ofBaseChange`,
  the grade involution and reversal of the right tensor factor become those of
  $`C\ell(A \otimes M, Q_A)`.
* {forward}`CliffordAlgebra.mem_baseChange_evenOdd_zero_iff` and
  {forward}`CliffordAlgebra.mem_baseChange_evenOdd_one_iff`: on the tensor carrier, the scalar
  extensions of the even and odd parts are the $`\pm1`-eigenspaces of the grade involution of the
  right factor.
* {forward}`CliffordAlgebra.toBaseChange_mem_baseChange_evenOdd_iff` and
  {forward}`CliffordAlgebra.ofBaseChange_mem_evenOdd_iff`: {name}`CliffordAlgebra.equivBaseChange`
  and its inverse match the parity-$`i` part of $`C\ell(A \otimes M, Q_A)` with the scalar extension
  of the parity-$`i` part of $`C\ell(M, Q)`.
* {forward}`TauCeti.span_ofBaseChangeAux_image_evenOdd`: the parity-$`i` part of
  $`C\ell(A \otimes M, Q_A)` is the $`A`-linear span of the image of the parity-$`i` part of
  $`C\ell(M, Q)`.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

universe u v w x

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- A pure tensor generator is the scalar multiple of the corresponding generator under the
canonical Clifford scalar-extension map. -/
theorem ι_baseChange_tmul_eq_smul_ofBaseChangeAux (Q : QuadraticForm R M) (a : A) (v : M) :
    ι (Q.baseChange A) (a ⊗ₜ v) = a • ofBaseChangeAux A Q (ι Q v) := by
  rw [ofBaseChangeAux_ι, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The canonical map to the Clifford algebra after extension of scalars commutes with the grade
involution. -/
@[simp]
theorem ofBaseChangeAux_involute (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    ofBaseChangeAux A Q (involute x) =
      involute (Q := Q.baseChange A) (ofBaseChangeAux A Q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- The canonical map to the Clifford algebra after extension of scalars commutes with Clifford
reversal. -/
@[simp]
theorem ofBaseChangeAux_reverse (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    ofBaseChangeAux A Q (reverse x) =
      reverse (Q := Q.baseChange A) (ofBaseChangeAux A Q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [reverse.commutes, (ofBaseChangeAux A Q).commutes]
      rw [IsScalarTower.algebraMap_apply R A (CliffordAlgebra (Q.baseChange A)),
        reverse.commutes]
  | ι m => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [reverse.map_mul, map_mul, hx, hy]

/-- The canonical map to the Clifford algebra after extension of scalars commutes with Clifford
conjugation. -/
@[simp]
theorem ofBaseChangeAux_star (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    ofBaseChangeAux A Q (star x) = star (ofBaseChangeAux A Q x) := by
  simp only [star_def, ofBaseChangeAux_reverse, ofBaseChangeAux_involute]

/-- The canonical map to the Clifford algebra after extension of scalars sends even elements to
even elements. -/
theorem ofBaseChangeAux_mem_even (Q : QuadraticForm R M) {x : CliffordAlgebra Q}
    (hx : x ∈ even Q) : ofBaseChangeAux A Q x ∈ even (Q.baseChange A) := by
  -- `even` is the subalgebra wrapper around degree zero of `evenOdd`, and `even_induction` is
  -- stated for the underlying graded submodule.
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hx
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
      simpa using one_le_evenOdd_zero (Q.baseChange A)
        (Submodule.mem_one.mpr ⟨algebraMap R A r,
          (IsScalarTower.algebraMap_apply R A (CliffordAlgebra (Q.baseChange A)) r).symm⟩)
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | ι_mul_ι_mul m n x _ hx =>
      simpa only [map_mul, ofBaseChangeAux_ι, zero_add] using
        SetLike.mul_mem_graded
          (ι_mul_ι_mem_evenOdd_zero (Q.baseChange A) (1 ⊗ₜ[R] m) (1 ⊗ₜ[R] n)) hx

/-- On the tensor carrier $`A \otimes_R C\ell(M, Q)`, {name}`CliffordAlgebra.ofBaseChange` sends a
pure tensor $`a \otimes x` to the {lean}`a`-multiple of the canonical image
{lean}`CliffordAlgebra.ofBaseChangeAux A Q x`. -/
theorem ofBaseChange_tmul {Q : QuadraticForm R M} (a : A) (x : CliffordAlgebra Q) :
    ofBaseChange A Q (a ⊗ₜ x) = a • ofBaseChangeAux A Q x := by
  unfold ofBaseChange
  exact (Algebra.TensorProduct.lift_tmul _ _ _ a x).trans <| by
    rw [Algebra.ofId_apply, Algebra.smul_def]

/-- On the pure tensors $`1 \otimes x`, {name}`CliffordAlgebra.ofBaseChange` restricts to the
canonical map {name}`CliffordAlgebra.ofBaseChangeAux`. -/
@[simp]
theorem ofBaseChange_one_tmul {Q : QuadraticForm R M} (x : CliffordAlgebra Q) :
    ofBaseChange A Q (1 ⊗ₜ x) = ofBaseChangeAux A Q x := by
  rw [ofBaseChange_tmul, one_smul]

/-- Under the identification $`C\ell(A \otimes M) \simeq A \otimes C\ell(M)` of
{name}`CliffordAlgebra.toBaseChange`, the canonical map to the Clifford algebra after extension of
scalars sends {lean}`x` to $`1 \otimes x`.
-/
@[simp]
theorem toBaseChange_ofBaseChangeAux (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    toBaseChange A Q (ofBaseChangeAux A Q x) = 1 ⊗ₜ x := by
  rw [← ofBaseChange_one_tmul, toBaseChange_ofBaseChange]

/-- The canonical map to the Clifford algebra after extension of scalars is injective when the
extension is faithful and the Clifford algebra is flat; in particular, for every extension of
fields with $`2` invertible in the base field. -/
theorem ofBaseChangeAux_injective [FaithfulSMul R A] (Q : QuadraticForm R M)
    [Module.Flat R (CliffordAlgebra Q)] :
    Function.Injective (ofBaseChangeAux A Q) := by
  intro x y hxy
  apply Algebra.TensorProduct.includeRight_injective (A := A)
    (FaithfulSMul.algebraMap_injective R A)
  simpa only [toBaseChange_ofBaseChangeAux, Algebra.TensorProduct.includeRight_apply] using
    congrArg (toBaseChange A Q) hxy

/-- The canonical Clifford scalar-extension map commutes with a quadratic isometry. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.ofBaseChangeAux_map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (f : Q →qᵢ Q')
    (z : CliffordAlgebra Q) :
    ofBaseChangeAux A Q' (CliffordAlgebra.map f z) =
      CliffordAlgebra.map (f.baseChange A) (ofBaseChangeAux A Q z) := by
  induction z using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | mul z w hz hw => simp only [map_mul, hz, hw]

/-- Under {name}`CliffordAlgebra.ofBaseChange`, the scalar extension
$`A \otimes \operatorname{map}(f)` of the algebra map induced by a quadratic isometry {lean}`f` is
the algebra map induced by the extended isometry {lean}`f.baseChange A`. -/
theorem ofBaseChange_comp_map_map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (f : Q →qᵢ Q') :
    (ofBaseChange A Q').comp (Algebra.TensorProduct.lTensor A (map f)) =
      (map (f.baseChange A)).comp (ofBaseChange A Q) := by
  ext v
  simp

/-- Pointwise form of {name}`CliffordAlgebra.ofBaseChange_comp_map_map`. -/
@[simp]
theorem ofBaseChange_map_map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (f : Q →qᵢ Q')
    (z : A ⊗[R] CliffordAlgebra Q) :
    ofBaseChange A Q' (Algebra.TensorProduct.lTensor (S := A) A (map f) z) =
      map (f.baseChange A) (ofBaseChange A Q z) :=
  DFunLike.congr_fun (ofBaseChange_comp_map_map f) z

/-- Under {name}`CliffordAlgebra.toBaseChange`, the algebra map induced by the extended isometry
{lean}`f.baseChange A` is the scalar extension $`A \otimes \operatorname{map}(f)` of the algebra map
induced by {lean}`f`. Since the forward map of {name}`CliffordAlgebra.equivBaseChange` is
{name}`toBaseChange`, this is the naturality square of {name}`equivBaseChange`. -/
@[simp]
theorem toBaseChange_map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (f : Q →qᵢ Q')
    (x : CliffordAlgebra (Q.baseChange A)) :
    toBaseChange A Q' (map (f.baseChange A) x) =
      Algebra.TensorProduct.lTensor (S := A) A (map f) (toBaseChange A Q x) := by
  rw [← toBaseChange_ofBaseChange A Q' (Algebra.TensorProduct.lTensor (S := A) A (map f) _),
    ofBaseChange_map_map, ofBaseChange_toBaseChange]

/-- Algebra-map form of {name}`CliffordAlgebra.toBaseChange_map`. -/
theorem toBaseChange_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (f : Q →qᵢ Q') :
    (toBaseChange A Q').comp (map (f.baseChange A)) =
      (Algebra.TensorProduct.lTensor A (map f)).comp (toBaseChange A Q) :=
  AlgHom.ext (toBaseChange_map f)

section ScalarTower

variable {B : Type x} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- Transporting a direct scalar extension of a Clifford element along the canonical scalar-tower
isometry agrees with extending the element successively. -/
@[simp]
theorem ofBaseChangeAux_baseChange (Q : QuadraticForm R M) (z : CliffordAlgebra Q) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    CliffordAlgebra.map
        (QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q).toIsometry
        (ofBaseChangeAux B Q z) =
      ofBaseChangeAux B (Q.baseChange A) (ofBaseChangeAux A Q z) := by
  let : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  induction z using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | mul z w hz hw => simp only [map_mul, hz, hw]

end ScalarTower

/-! ### Coefficient isomorphisms of a scalar extension -/

section Congr

variable {B : Type*} [CommRing B] [Algebra R B]

/-- Over {lean}`A`, the base-changed Clifford algebra is generated by the scalars
{lean}`algebraMap A` and the vectors $`\iota(1 \otimes v)` coming from {lean}`M`: ring homomorphisms
out of it are determined by these values. -/
theorem baseChange_ringHom_ext {S : Type*} [Semiring S] (Q : QuadraticForm R M)
    {f g : CliffordAlgebra (Q.baseChange A) →+* S}
    (halg : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hι : ∀ v : M, f (ι (Q.baseChange A) (1 ⊗ₜ v)) = g (ι (Q.baseChange A) (1 ⊗ₜ v))) :
    f = g := by
  ext x
  induction x using CliffordAlgebra.induction with
  | algebraMap a => exact halg a
  | ι w =>
      induction w using TensorProduct.inductionOn with
      | tmul a v =>
          have h : ι (Q.baseChange A) (a ⊗ₜ v) =
              algebraMap A _ a * ι (Q.baseChange A) (1 ⊗ₜ v) := by
            rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h, map_mul, map_mul, halg, hι]
      | add w w' hw hw' => simp only [map_add, hw, hw']
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- An {lean}`R`-algebra isomorphism {lean}`σ : A ≃ₐ[R] B` of coefficient algebras induces an
isomorphism of the base-changed Clifford algebras, acting by {lean}`σ` on the scalars and fixing the
vectors of {lean}`M`. It is $`\sigma \otimes id` transported along
{name}`CliffordAlgebra.equivBaseChange`. For complex conjugation of $`\mathbb{C}` over $`\mathbb{R}`
this is coefficientwise conjugation of the complexified Clifford algebra. -/
def baseChangeCongr (σ : A ≃ₐ[R] B) (Q : QuadraticForm R M) :
    CliffordAlgebra (Q.baseChange A) ≃ₐ[R] CliffordAlgebra (Q.baseChange B) :=
  ((equivBaseChange A Q).restrictScalars R).trans <|
    (Algebra.TensorProduct.congr σ AlgEquiv.refl).trans
      ((equivBaseChange B Q).symm.restrictScalars R)

variable (σ : A ≃ₐ[R] B) (Q : QuadraticForm R M)

/-- On the tensor carrier $`A \otimes_R C\ell(Q)`, {name}`CliffordAlgebra.baseChangeCongr` is
$`\sigma \otimes id`. -/
@[simp]
theorem toBaseChange_baseChangeCongr (x : CliffordAlgebra (Q.baseChange A)) :
    toBaseChange B Q (baseChangeCongr σ Q x) =
      Algebra.TensorProduct.congr σ AlgEquiv.refl (toBaseChange A Q x) := by
  simp [baseChangeCongr]

/-- {name}`CliffordAlgebra.baseChangeCongr` applied to an element of the tensor carrier
$`A \otimes_R C\ell(Q)`. -/
@[simp]
theorem baseChangeCongr_ofBaseChange (x : A ⊗[R] CliffordAlgebra Q) :
    baseChangeCongr σ Q (ofBaseChange A Q x) =
      ofBaseChange B Q (Algebra.TensorProduct.congr σ AlgEquiv.refl x) := by
  simp [baseChangeCongr]

/-- {name}`CliffordAlgebra.baseChangeCongr` acts on scalars by {lean}`σ`. -/
@[simp]
theorem baseChangeCongr_algebraMap (a : A) :
    baseChangeCongr σ Q (algebraMap A _ a) = algebraMap B _ (σ a) := by
  simp [baseChangeCongr]

/-- {name}`CliffordAlgebra.baseChangeCongr` acts on vectors by $`\sigma \otimes id`. -/
@[simp]
theorem baseChangeCongr_ι (w : A ⊗[R] M) :
    baseChangeCongr σ Q (ι (Q.baseChange A) w) =
      ι (Q.baseChange B) (LinearMap.rTensor M σ.toLinearMap w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => simp [baseChangeCongr]
  | add w w' hw hw' => simp only [map_add, hw, hw']

theorem baseChangeCongr_ι_tmul (a : A) (v : M) :
    baseChangeCongr σ Q (ι (Q.baseChange A) (a ⊗ₜ v)) = ι (Q.baseChange B) (σ a ⊗ₜ v) := by
  simp

/-- {name}`CliffordAlgebra.baseChangeCongr` is {lean}`σ`-semilinear for the coefficient actions. -/
@[simp]
theorem baseChangeCongr_smul (a : A) (x : CliffordAlgebra (Q.baseChange A)) :
    baseChangeCongr σ Q (a • x) = σ a • baseChangeCongr σ Q x := by
  rw [Algebra.smul_def, map_mul, baseChangeCongr_algebraMap, ← Algebra.smul_def]

/-- {name}`CliffordAlgebra.baseChangeCongr` fixes the image of the original Clifford algebra. -/
@[simp]
theorem baseChangeCongr_ofBaseChangeAux (x : CliffordAlgebra Q) :
    baseChangeCongr σ Q (ofBaseChangeAux A Q x) = ofBaseChangeAux B Q x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, AlgEquiv.commutes]
  | ι v => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- {name}`CliffordAlgebra.baseChangeCongr` is the unique ring homomorphism acting by {lean}`σ` on
scalars and fixing the vectors $`\iota(1 \otimes v)`. -/
theorem baseChangeCongr_unique (f : CliffordAlgebra (Q.baseChange A) →+*
      CliffordAlgebra (Q.baseChange B))
    (halg : ∀ a : A, f (algebraMap A _ a) = algebraMap B _ (σ a))
    (hι : ∀ v : M, f (ι (Q.baseChange A) (1 ⊗ₜ v)) = ι (Q.baseChange B) (1 ⊗ₜ v)) :
    f = (baseChangeCongr σ Q : CliffordAlgebra (Q.baseChange A) →+*
      CliffordAlgebra (Q.baseChange B)) :=
  baseChange_ringHom_ext Q (fun a ↦ by simp [halg]) (fun v ↦ by simp [hι])

/-- The identity of the coefficients induces the identity of the base-changed Clifford
algebra. -/
@[simp]
theorem baseChangeCongr_refl :
    baseChangeCongr (AlgEquiv.refl : A ≃ₐ[R] A) Q = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦
    (congr($(baseChangeCongr_unique _ Q (RingHom.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)) x)).symm

/-- {name}`CliffordAlgebra.baseChangeCongr` is compatible with composition of coefficient
isomorphisms. -/
@[simp]
theorem baseChangeCongr_trans {C : Type*} [CommRing C] [Algebra R C] (τ : B ≃ₐ[R] C) :
    (baseChangeCongr σ Q).trans (baseChangeCongr τ Q) = baseChangeCongr (σ.trans τ) Q :=
  AlgEquiv.ext fun x ↦ congr($(baseChangeCongr_unique (σ.trans τ) Q
    ((baseChangeCongr σ Q).trans (baseChangeCongr τ Q) : _ →+* _)
    (fun a ↦ by simp) (fun v ↦ by simp)) x)

/-- The inverse of {name}`CliffordAlgebra.baseChangeCongr` is induced by the inverse coefficient
isomorphism. -/
@[simp]
theorem baseChangeCongr_symm : (baseChangeCongr σ Q).symm = baseChangeCongr σ.symm Q := by
  ext x
  apply (baseChangeCongr σ Q).injective
  simp [← AlgEquiv.trans_apply]

/-- {name}`CliffordAlgebra.baseChangeCongr` commutes with the grade involution. -/
@[simp]
theorem baseChangeCongr_involute (x : CliffordAlgebra (Q.baseChange A)) :
    baseChangeCongr σ Q (involute x) = involute (baseChangeCongr σ Q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a => simp
  | ι w => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- {name}`CliffordAlgebra.baseChangeCongr` commutes with reversal. -/
@[simp]
theorem baseChangeCongr_reverse (x : CliffordAlgebra (Q.baseChange A)) :
    baseChangeCongr σ Q (reverse x) = reverse (baseChangeCongr σ Q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a => simp
  | ι w => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [reverse.map_mul, map_mul, hx, hy]

/-- {name}`CliffordAlgebra.baseChangeCongr` commutes with Clifford conjugation. -/
@[simp]
theorem baseChangeCongr_star (x : CliffordAlgebra (Q.baseChange A)) :
    baseChangeCongr σ Q (star x) = star (baseChangeCongr σ Q x) := by
  simp only [star_def, baseChangeCongr_reverse, baseChangeCongr_involute]

end Congr

/-! ### The universal property of extension of scalars -/

section LiftBaseChange

variable {B : Type*} [Semiring B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

variable (A) in
/-- *Extension of scalars of Clifford representations*: {lean}`R`-algebra maps $`C\ell(M, Q) \to B`
into an {lean}`A`-algebra {lean}`B` correspond to {lean}`A`-algebra maps
$`C\ell(A \otimes M, Q_A) \to B`. A map $`f` extends {lean}`A`-linearly by
$`a \otimes v \mapsto a \cdot f(\iota(v))` ({forward}`CliffordAlgebra.liftBaseChange_ι_tmul`), and
an {lean}`A`-algebra map is recovered from its restriction along
{name}`CliffordAlgebra.ofBaseChangeAux`. It is Mathlib's {name}`AlgHom.liftEquiv` for
$`A \otimes_R C\ell(M, Q)` transported along {name}`CliffordAlgebra.equivBaseChange`. -/
def liftBaseChangeEquiv (Q : QuadraticForm R M) :
    (CliffordAlgebra Q →ₐ[R] B) ≃ (CliffordAlgebra (Q.baseChange A) →ₐ[A] B) where
  toFun f := (AlgHom.liftEquiv R A (CliffordAlgebra Q) B f).comp (toBaseChange A Q)
  invFun g := (g.restrictScalars R).comp (ofBaseChangeAux A Q)
  left_inv f := by
    ext v
    simp
  right_inv g := by
    refine AlgHom.toRingHom_injective <| baseChange_ringHom_ext Q (fun a ↦ ?_) fun v ↦ ?_ <;>
      simp [← ofBaseChangeAux_ι]

variable (A) in
/-- The extension $`A`-algebra map $`C\ell(A \otimes M, Q_A) \to B` of a Clifford representation
$`f : C\ell(M, Q) \to B`, an $`R`-algebra map, into an {lean}`A`-algebra, given by
{name}`CliffordAlgebra.liftBaseChangeEquiv`. -/
abbrev liftBaseChange (Q : QuadraticForm R M) (f : CliffordAlgebra Q →ₐ[R] B) :
    CliffordAlgebra (Q.baseChange A) →ₐ[A] B :=
  liftBaseChangeEquiv A Q f

/-- The extension of a Clifford representation to the scalar extension acts on a pure tensor
$`a \otimes v` by {lean}`a • f (ι Q v)`. -/
@[simp]
theorem liftBaseChange_ι_tmul (Q : QuadraticForm R M) (f : CliffordAlgebra Q →ₐ[R] B) (a : A)
    (v : M) : liftBaseChange A Q f (ι (Q.baseChange A) (a ⊗ₜ v)) = a • f (ι Q v) := by
  simp [liftBaseChange, liftBaseChangeEquiv]

/-- The extension of a Clifford representation to the scalar extension restricts to the original
representation along {name}`CliffordAlgebra.ofBaseChangeAux`. -/
@[simp]
theorem liftBaseChange_ofBaseChangeAux (Q : QuadraticForm R M) (f : CliffordAlgebra Q →ₐ[R] B)
    (x : CliffordAlgebra Q) : liftBaseChange A Q f (ofBaseChangeAux A Q x) = f x :=
  AlgHom.congr_fun ((liftBaseChangeEquiv A Q).left_inv f) x

/-- The inverse of {name}`CliffordAlgebra.liftBaseChangeEquiv` restricts along
{name}`CliffordAlgebra.ofBaseChangeAux`. -/
@[simp]
theorem liftBaseChangeEquiv_symm_apply (Q : QuadraticForm R M)
    (g : CliffordAlgebra (Q.baseChange A) →ₐ[A] B) (x : CliffordAlgebra Q) :
    (liftBaseChangeEquiv A Q).symm g x = g (ofBaseChangeAux A Q x) :=
  (rfl)

/-- *Uniqueness of the extension*: an {lean}`A`-algebra map out of $`C\ell(A \otimes M, Q_A)` is the
extension of a Clifford representation {lean}`f` exactly when it agrees with {lean}`f` along
{name}`CliffordAlgebra.ofBaseChangeAux`. -/
theorem eq_liftBaseChange_iff (Q : QuadraticForm R M) (f : CliffordAlgebra Q →ₐ[R] B)
    (g : CliffordAlgebra (Q.baseChange A) →ₐ[A] B) :
    g = liftBaseChange A Q f ↔ ∀ x, g (ofBaseChangeAux A Q x) = f x := by
  rw [liftBaseChange, ← Equiv.symm_apply_eq, AlgHom.ext_iff]
  simp only [liftBaseChangeEquiv_symm_apply]

end LiftBaseChange

/-! ### The tensor carrier: inverse-map forms and the grading -/

section TensorCarrier

variable (Q : QuadraticForm R M)

/-- The inverse-map form of Mathlib's {name}`CliffordAlgebra.toBaseChange_involute`: on the tensor
carrier $`A \otimes_R C\ell(M, Q)`, the grade involution acts on the right factor only. -/
theorem ofBaseChange_map_involute (x : A ⊗[R] CliffordAlgebra Q) :
    ofBaseChange A Q (TensorProduct.map LinearMap.id involute.toLinearMap x) =
      involute (ofBaseChange A Q x) := by
  conv_lhs => rw [← toBaseChange_ofBaseChange A Q x, ← toBaseChange_involute,
    ofBaseChange_toBaseChange]

/-- The inverse-map form of Mathlib's {name}`CliffordAlgebra.toBaseChange_reverse`: on the tensor
carrier $`A \otimes_R C\ell(M, Q)`, reversal acts on the right factor only. -/
theorem ofBaseChange_map_reverse (x : A ⊗[R] CliffordAlgebra Q) :
    ofBaseChange A Q (TensorProduct.map LinearMap.id reverse x) =
      reverse (ofBaseChange A Q x) := by
  conv_lhs => rw [← toBaseChange_ofBaseChange A Q x, ← toBaseChange_reverse,
    ofBaseChange_toBaseChange]

variable {Q}

/-- The averaging projections $`z \mapsto \tfrac{1}{2} \cdot (z \pm \operatorname{involute}(z))` of
the tensor carrier land in the scalar extensions of the even and odd parts respectively. -/
private theorem invOf_two_smul_add_sub_map_involute_mem (z : A ⊗[R] CliffordAlgebra Q) :
    (⅟2 : R) • (z + TensorProduct.map LinearMap.id involute.toLinearMap z) ∈
        (evenOdd Q 0).baseChange A ∧
      (⅟2 : R) • (z - TensorProduct.map LinearMap.id involute.toLinearMap z) ∈
        (evenOdd Q 1).baseChange A := by
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.tmul_add,
      ← TensorProduct.tmul_sub, ← TensorProduct.tmul_smul]
    refine ⟨Submodule.tmul_mem_baseChange_of_mem a (involute_eq_self_iff.mp ?_),
      Submodule.tmul_mem_baseChange_of_mem a (involute_eq_neg_iff.mp ?_)⟩
    · simp [add_comm]
    · simp [smul_sub]
  | add z w hz hw =>
    rw [map_add, add_add_add_comm, add_sub_add_comm, smul_add, smul_add (⅟2 : R) (z - _)]
    exact ⟨add_mem hz.1 hw.1, add_mem hz.2 hw.2⟩

/-- *The even part of the tensor carrier is the fixed space of the grade involution*: an element
of $`A \otimes_R C\ell(M, Q)` lies in the scalar extension of the even part exactly when the grade
involution of the right factor fixes it. -/
theorem mem_baseChange_evenOdd_zero_iff {y : A ⊗[R] CliffordAlgebra Q} :
    y ∈ (evenOdd Q 0).baseChange A ↔
      TensorProduct.map LinearMap.id involute.toLinearMap y = y := by
  refine ⟨?_, fun hy => ?_⟩
  · intro hy
    obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' A _ hy
    clear hy
    induction t using TensorProduct.inductionOn with
    | tmul a c => simp [involute_eq_of_mem_even c.property]
    | add s t hs ht => simp only [map_add, Submodule.coe_add, hs, ht]
  · simpa [hy, ← two_smul R y, smul_smul] using (invOf_two_smul_add_sub_map_involute_mem y).1

/-- *The odd part of the tensor carrier is the $`-1`-eigenspace of the grade involution*: an element
of $`A \otimes_R C\ell(M, Q)` lies in the scalar extension of the odd part exactly when the grade
involution of the right factor negates it. -/
theorem mem_baseChange_evenOdd_one_iff {y : A ⊗[R] CliffordAlgebra Q} :
    y ∈ (evenOdd Q 1).baseChange A ↔
      TensorProduct.map LinearMap.id involute.toLinearMap y = -y := by
  refine ⟨?_, fun hy => ?_⟩
  · intro hy
    obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' A _ hy
    clear hy
    induction t using TensorProduct.inductionOn with
    | tmul a c => simp [involute_eq_of_mem_odd c.property, TensorProduct.tmul_neg]
    | add s t hs ht => simp only [map_add, Submodule.coe_add, hs, ht, neg_add]
  · simpa [hy, ← two_smul R y, smul_smul] using (invOf_two_smul_add_sub_map_involute_mem y).2

/-- *The $`\mathbb{Z}/2`-grading is compatible with extension of scalars*: an element of
$`C\ell(A \otimes M, Q_A)` is homogeneous of parity {lean}`i` exactly when its image under
{name}`CliffordAlgebra.toBaseChange` lies in the scalar extension of the parity-{lean}`i` part of
$`C\ell(M, Q)`. -/
@[simp]
theorem toBaseChange_mem_baseChange_evenOdd_iff {x : CliffordAlgebra (Q.baseChange A)}
    {i : ZMod 2} :
    toBaseChange A Q x ∈ (evenOdd Q i).baseChange A ↔ x ∈ evenOdd (Q.baseChange A) i := by
  let : Invertible (2 : A) := (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  have hinj : Function.Injective (toBaseChange A Q) :=
    Function.LeftInverse.injective (ofBaseChange_toBaseChange A Q)
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
  · rw [mem_baseChange_evenOdd_zero_iff, ← toBaseChange_involute, hinj.eq_iff,
      involute_eq_self_iff]
  · rw [mem_baseChange_evenOdd_one_iff, ← toBaseChange_involute, ← map_neg, hinj.eq_iff,
      involute_eq_neg_iff]

/-- *The $`\mathbb{Z}/2`-grading is compatible with extension of scalars*, in the direction of
{name}`CliffordAlgebra.ofBaseChange`: it maps the scalar extension of the parity-{lean}`i` part of
$`C\ell(M, Q)` exactly onto the parity-{lean}`i` part of $`C\ell(A \otimes M, Q_A)`. It is a
pre-simp rule, so that it applies before {name}`CliffordAlgebra.ofBaseChange_one_tmul` rewrites the
image of a unit tensor $`1 \otimes x`. -/
@[simp↓]
theorem ofBaseChange_mem_evenOdd_iff {y : A ⊗[R] CliffordAlgebra Q} {i : ZMod 2} :
    ofBaseChange A Q y ∈ evenOdd (Q.baseChange A) i ↔ y ∈ (evenOdd Q i).baseChange A := by
  rw [← toBaseChange_mem_baseChange_evenOdd_iff, toBaseChange_ofBaseChange]

/-- `simp` transfers parity membership of the image of a unit tensor `1 ⊗ x` to the tensor carrier
before evaluating that image by `CliffordAlgebra.ofBaseChange_one_tmul`. -/
example (x : CliffordAlgebra Q) (i : ZMod 2) :
    ofBaseChange A Q (1 ⊗ₜ x) ∈ evenOdd (Q.baseChange A) i ↔
      1 ⊗ₜ x ∈ (evenOdd Q i).baseChange A := by
  simp

variable (A Q) in
/-- *The parity-{lean}`i` part of $`C\ell(A \otimes M, Q_A)` is spanned by the parity-{lean}`i` part
of $`C\ell(M, Q)`*: its {lean}`A`-linear span under {name}`CliffordAlgebra.ofBaseChangeAux` is the
whole parity-{lean}`i` part: scalar extension preserves each parity part. For $`A = \mathbb{C}` over
$`R = \mathbb{R}` and $`i = 0`, this says that the complexification of the real even Clifford
algebra is the complex even Clifford algebra.

Consequently, an {lean}`A`-linear map on the parity-{lean}`i` part of $`C\ell(A \otimes M, Q_A)` is
determined by its values on the scalar-extended elements $`\operatorname{ofBaseChangeAux}(A, Q, x)`
with $`x` in the parity-{lean}`i` part of $`C\ell(M, Q)`. -/
theorem _root_.TauCeti.span_ofBaseChangeAux_image_evenOdd (i : ZMod 2) :
    Submodule.span A (ofBaseChangeAux A Q '' evenOdd Q i) = evenOdd (Q.baseChange A) i := by
  have hcomap : (evenOdd (Q.baseChange A) i).comap (ofBaseChange A Q).toLinearMap =
      (evenOdd Q i).baseChange A :=
    Submodule.ext fun _ ↦ ofBaseChange_mem_evenOdd_iff
  have himage : ⇑(ofBaseChange A Q) ''
      ((evenOdd Q i).map (TensorProduct.mk R A (CliffordAlgebra Q) 1) : Set _) =
      ofBaseChangeAux A Q '' evenOdd Q i := by
    rw [Submodule.map_coe, Set.image_image]
    exact Set.image_congr fun x _ ↦ ofBaseChange_one_tmul x
  calc
    _ = ((evenOdd Q i).baseChange A).map (ofBaseChange A Q).toLinearMap := by
      rw [Submodule.baseChange_eq_span, Submodule.map_span, AlgHom.coe_toLinearMap, himage]
    _ = _ := by
      rw [← hcomap]
      exact Submodule.map_comap_eq_of_surjective
        (Function.RightInverse.surjective (f := ofBaseChange A Q)
          (ofBaseChange_toBaseChange A Q)) _

end TensorCarrier

end CliffordAlgebra
