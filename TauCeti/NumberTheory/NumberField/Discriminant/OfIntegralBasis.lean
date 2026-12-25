/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.Embeddings
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant of a number field from an integral basis

If $`b` is (the image in $`K` of) a $`\mathbb{Z}`-basis of the ring of integers $`\mathcal{O}_K` —
an *integral basis* — then its rational trace-form discriminant is exactly the field discriminant,

$`\operatorname{disc}(b) = d_K` (over $`\mathbb{Q}`).

More usefully, this holds for any $`\mathbb{Q}`-basis $`b` of $`K` consisting of algebraic integers
whose $`\mathbb{Z}`-span inside $`\mathcal{O}_K` is everything: exhibiting such a spanning integral
basis and evaluating its discriminant computes $`d_K` on the nose. This is the exact-attainment half
of the effective discriminant bound $`|d_K| \le |\operatorname{disc}(b)|`
({name (scope := "TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic")}`NumberField.abs_discr_le_of_basis_isIntegral`),
which is strict exactly when the span has index $`m > 1` (then
$`\operatorname{disc}(b) = m^2 \cdot d_K`). It also drives concrete discriminant computations, e.g.
$`\{1, i\}` is a $`\mathbb{Z}`-basis of the Gaussian integers and
$`\operatorname{disc}\{1, i\} = -4` gives $`d_{\mathbb{Q}(i)} = -4`.

## Main results

* {forward}`NumberField.discr_eq_of_integralBasis`: for a $`\mathbb{Z}`-basis $`c` of
  $`\mathcal{O}_K`, the rational discriminant of its image in $`K` equals $`d_K`.
* {forward}`Submodule.discr_eq_cardQuot_sq_mul_discr`: the index formula
  $`\operatorname{disc}(b) = [\mathcal{O}_K : L]^2 \cdot d_K` for a $`\mathbb{Z}`-basis $`b` of a
  full-rank sublattice $`L` of $`\mathcal{O}_K`.
* {forward}`NumberField.discr_eq_of_basis_isIntegral_of_span_eq_top`: the same, phrased for a
  $`\mathbb{Q}`-basis $`b` of algebraic integers whose $`\mathbb{Z}`-span (inside $`\mathcal{O}_K`)
  is everything.
* {forward}`NumberField.abs_discr_eq_of_basis_isIntegral_of_span_eq_top`: the matching
  $`|d_K| = |\operatorname{disc}(b)|`, the equality companion of
  {name (scope := "TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic")}`NumberField.abs_discr_le_of_basis_isIntegral`.
* {forward}`NumberField.discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int`: the consumer
  form that turns an evaluated integer basis discriminant into $`d_K` exactly, with
  {forward}`NumberField.natAbs_discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int` its
  {name}`Int.natAbs` corollary.
* {forward}`NumberField.sq_det_mapRingHom_basis_eq_discr`: for a field $`F` of characteristic zero
  receiving all $`[K : \mathbb{Q}]` embeddings of $`K` and a $`\mathbb{Z}`-basis $`c` of
  $`\mathcal{O}_K`, the determinant of $`(\sigma(c_{\tau}))_{\sigma, \tau}` in $`\mathcal{O}_F`
  squares to $`d_K`.

## Provenance

No formal code is vendored. The equality is assembled from Mathlib's
{name}`Algebra.discr_localizationLocalization` and {name}`NumberField.discr_eq_discr`; the
$`\mathbb{Q}`-basis form constructs the $`\mathbb{Z}`-basis of $`\mathcal{O}_K` from the spanning
hypothesis. It is the exact-attainment companion of the bound
{name (scope := "TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic")}`NumberField.abs_discr_le_of_basis_isIntegral`,
whose source attribution (kim-em/erdos-unit-distance) is in
{module -checked}`TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic`.
-/

public section

open Module Matrix
open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *An integral basis attains the discriminant bound.* For a $`\mathbb{Z}`-basis {lean}`c` of the
ring of integers $`\mathcal{O}_K`, the rational discriminant of the induced $`\mathbb{Q}`-basis of
{lean}`K` is exactly the field discriminant $`d_K`. -/
theorem discr_eq_of_integralBasis (c : Basis ι ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (c i)) = (NumberField.discr K : ℚ) := by
  rw [← discr_eq_discr K c, ← eq_intCast (algebraMap ℤ ℚ),
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  congr 1
  ext i
  simp

/-- *The discriminant bound is an equality for a spanning integral basis.* If {lean}`b` is a
$`\mathbb{Q}`-basis of {lean}`K` consisting of algebraic integers whose $`\mathbb{Z}`-span inside
$`\mathcal{O}_K` is all of $`\mathcal{O}_K`, then $`\operatorname{disc}(b) = d_K` exactly (over
$`\mathbb{Q}`). -/
theorem discr_eq_of_basis_isIntegral_of_span_eq_top (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤) :
    Algebra.discr ℚ (b : ι → K) = (NumberField.discr K : ℚ) := by
  -- `algebraMap (𝓞 K) K ⟨x, hx⟩ = x` holds by `rfl` (`RingOfIntegers.map_mk`), so the image in
  -- `K` of the `𝓞 K`-valued family is `b` itself, which is `ℤ`-linearly independent.
  have hli : LinearIndependent ℤ fun i => (⟨b i, hb i⟩ : 𝓞 K) :=
    .of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
      (b.linearIndependent.restrict_scalars' ℤ)
  -- Package it as a `ℤ`-basis of `𝒪_K`, whose image in `K` is `b`.
  convert discr_eq_of_integralBasis (Basis.mk hli hspan.ge) using 3 with i
  exact ((congrArg (algebraMap (𝓞 K) K) (Basis.mk_apply hli hspan.ge i)).trans
    (RingOfIntegers.map_mk (b i) (hb i))).symm

/-- *The equality companion of the effective discriminant bound.* For a $`\mathbb{Q}`-basis of
algebraic integers that generates $`\mathcal{O}_K`, the effective bound
$`|d_K| \le |\operatorname{disc}(b)|` is an equality. -/
theorem abs_discr_eq_of_basis_isIntegral_of_span_eq_top
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤) :
    |(NumberField.discr K : ℚ)| = |Algebra.discr ℚ (b : ι → K)| := by
  rw [discr_eq_of_basis_isIntegral_of_span_eq_top b hb hspan]

/-- *Evaluating the discriminant through a spanning integral basis.* If the discriminant of a
generating basis of algebraic integers computes to an integer {lean}`d`, then $`d_K = d` exactly.
This is the consumer form used to read off $`d_K` from a concrete trace-form computation, as in the
$`\mathbb{Q}(i)` example ($`\operatorname{disc}\{1, i\} = -4`, whence $`d_{\mathbb{Q}(i)} = -4`). -/
theorem discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤)
    {d : ℤ} (hd : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) :
    NumberField.discr K = d :=
  Int.cast_injective (α := ℚ) <|
    (discr_eq_of_basis_isIntegral_of_span_eq_top b hb hspan).symm.trans hd

/-- *The absolute value of the discriminant from a spanning integral basis.* The {name}`Int.natAbs`
corollary of {name}`discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int`, reading off
$`|d_K|` from an evaluated integer basis discriminant (in the $`\mathbb{Q}(i)` example,
$`\operatorname{natAbs}(d_{\mathbb{Q}(i)}) = 4`). -/
theorem natAbs_discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i))
    (hspan : Submodule.span ℤ (Set.range fun i => (⟨b i, hb i⟩ : 𝓞 K)) = ⊤)
    {d : ℤ} (hd : Algebra.discr ℚ (b : ι → K) = (d : ℚ)) :
    (NumberField.discr K).natAbs = d.natAbs := by
  rw [discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int b hb hspan hd]

section Embeddings

variable {F : Type*} [Field F] [CharZero F] {ι : Type*}

/-- *The embedding determinant squares to the discriminant.* Let {lean}`F` be a field of
characteristic zero receiving all $`[K : \mathbb{Q}]` embeddings of {lean}`K`, let {lean}`c` be a
$`\mathbb{Z}`-basis of $`\mathcal{O}_K`, and let {lean}`e` match the embeddings {lean}`K →+* F` with
the index of {lean}`c`. Then the determinant of $`(\sigma(c (e \tau)))_{\sigma, \tau}` in
$`\mathcal{O}_F` squares to $`d_K`. -/
theorem sq_det_mapRingHom_basis_eq_discr [DecidableEq (K →+* F)]
    (hF : Fintype.card (K →+* F) = finrank ℚ K) (c : Basis ι ℤ (𝓞 K)) (e : (K →+* F) ≃ ι) :
    (Matrix.of fun σ τ : K →+* F ↦ RingOfIntegers.mapRingHom σ (c (e τ))).det ^ 2 =
      (discr K : 𝓞 F) := by
  classical
  let _ : Fintype ι := Fintype.ofEquiv _ e
  -- Work in `AlgebraicClosure F`, into which `𝓞 F` embeds through `F`.
  let ψ : 𝓞 F →+* AlgebraicClosure F := (algebraMap F _).comp (algebraMap (𝓞 F) F)
  have hψ : Function.Injective ψ :=
    (algebraMap F (AlgebraicClosure F)).injective.comp RingOfIntegers.coe_injective
  have hψ_apply (x : 𝓞 F) : ψ x = algebraMap F (AlgebraicClosure F) x := rfl
  let c' : Basis ι ℚ K := c.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have hc' (i : ι) : c' i = algebraMap (𝓞 K) K (c i) :=
    c.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K i
  -- The rational discriminant of `c'` is `d_K`, since `c'` is the image of the integral basis `c`.
  have hdisc : Algebra.discr ℚ (c'.reindex e.symm) = (discr K : ℚ) := by
    rw [Basis.coe_reindex, Algebra.discr_reindex, funext hc', discr_eq_of_integralBasis]
  -- Over `AlgebraicClosure F`, Mathlib's embeddings matrix of `c'` is the transpose of the
  -- image of `(σ(c (e τ)))` under `ψ`.
  have hM : Algebra.embeddingsMatrixReindex ℚ (AlgebraicClosure F) (c'.reindex e.symm)
      (TauCeti.NumberField.ringHomEquivAlgHomAlgebraicClosure hF) =
      (ψ.mapMatrix (Matrix.of fun σ τ : K →+* F ↦
        RingOfIntegers.mapRingHom σ (c (e τ)))).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix_apply, hc', hψ_apply]
  have hsq : ψ ((Matrix.of fun σ τ : K →+* F ↦ RingOfIntegers.mapRingHom σ (c (e τ))).det ^ 2) =
      ψ (discr K) := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ (AlgebraicClosure F)
      (c'.reindex e.symm) (TauCeti.NumberField.ringHomEquivAlgHomAlgebraicClosure hF)
    rw [hdisc, hM, Matrix.det_transpose, ← RingHom.map_det] at h
    simpa [hψ_apply] using h.symm
  exact hψ hsq

end Embeddings

end NumberField

section Index

open NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The index formula for a full-rank sublattice.* If {lean}`b` is a $`\mathbb{Z}`-basis of a
sublattice {lean}`L` of the ring of integers $`\mathcal{O}_K`, with as many vectors as the rank of
$`\mathcal{O}_K`, then the rational discriminant of its image in {lean}`K` is the square of the
index $`[\mathcal{O}_K : L]` times the field discriminant $`d_K`. -/
theorem Submodule.discr_eq_cardQuot_sq_mul_discr (L : Submodule ℤ (𝓞 K)) (b : Basis ι ℤ L)
    (hcard : Fintype.card ι = finrank ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (b i : 𝓞 K)) =
      (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  let bK : Basis ι ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex
    (Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex]; exact hcard.symm))
  -- The determinant of the change of basis from `bK` to `b` is the index, up to sign.
  have hdet : (L.cardQuot : ℚ) ^ 2 = (bK.det fun i => (b i : 𝓞 K) : ℚ) ^ 2 := by
    have h : (bK.det fun i => (b i : 𝓞 K)).natAbs = L.cardQuot :=
      Submodule.natAbs_det_basis_change bK L b
    rw [← h]
    simp
  -- Over `ℚ`, the images of `b` are obtained from those of `bK` by the change of basis matrix.
  have hv : (fun i => algebraMap (𝓞 K) K (b i : 𝓞 K)) =
      (fun i => algebraMap (𝓞 K) K (bK i)) ᵥ*
        ((bK.toMatrix fun i => (b i : 𝓞 K)).map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
    funext j
    rw [← congrFun (bK.toMatrix_map_vecMul fun i => (b i : 𝓞 K)) j]
    simp [Matrix.vecMul, dotProduct, map_sum, algebraMap_int_eq, map_intCast]
  rw [hv, Algebra.discr_of_matrix_vecMul, discr_eq_of_integralBasis bK, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, hdet]
  simp [Basis.det_apply]

end Index
