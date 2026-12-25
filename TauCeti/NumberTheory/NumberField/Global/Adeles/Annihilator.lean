/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A number field is its own annihilator in its adeles

Let $`K` be a number field with adele ring $`\mathbb{A} = K_\infty \times \mathbb{A}^f` and standard
additive character $`\psi = \operatorname{adeleAddChar}(K)`,
$`\psi(x) = \exp\left(-2\pi i \sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w\right) \cdot \psi_f(x_f)`,
which is trivial on $`K`. This file proves that $`K` is exactly its own annihilator under the
pairing $`(x, y) \mapsto \psi(x y)`: an adele $`y` with $`\psi(\xi y) = 1` for every $`\xi \in K`
lies in $`K`. It follows that the pairing is nondegenerate: $`\psi` is a primitive character, so it
is nontrivial and $`y \mapsto (x \mapsto \psi(x y))` is injective.

The proof is elementary and uses no Pontryagin duality.

* The values of $`\psi_f` are $`\exp(2\pi i q)` with $`q` rational
  ({name (full := TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar)}`exists_finiteAdeleAddChar_eq_fourierChar`),
  since by strong approximation every finite adele is an element of $`K` plus an integral finite
  adele. So if $`\psi(\xi y) = 1` for all $`\xi \in K`, every trace
  $`\sum_w \operatorname{Tr}_{K_w/\mathbb{R}} (\xi y_{\infty})_w` is rational.
* An infinite adele all of whose traces against $`K` are rational lies in $`K`. Read in the mixed
  space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, the trace of $`\xi y_{\infty}` is the Euclidean
  pairing of $`y_{\infty}` against $`\operatorname{traceToEuclidean}(K, \sigma(\xi))`
  ({forward (full := TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap_mul)}`infiniteAdeleTrace_algebraMap_mul`),
  and a point of the mixed space whose pairings against $`K` are rational lies in $`K`
  ({name (full := TauCeti.NumberField.mixedEmbedding.exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast)}`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast`,
  in {module}`TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual`).
* Subtracting that element of $`K`, the finite part $`z` satisfies $`\psi_f(\xi z) = 1` for every
  $`\xi \in K`, hence for every finite adele $`\xi` because $`K` is dense in $`\mathbb{A}^f`. By the
  annihilator of {forward_lean}`Ô` under $`\psi_f`
  ({name (full := TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff)}`forall_finiteAdeleAddChar_mul_eq_one_iff`),
  all multiples of $`z` lie in $`\mathfrak{D}^{-1} \hat{O}`; multiplying by an element of the
  different, all multiples of $`z` by elements of $`K` are integral, which forces $`z = 0`
  ({name}`IsDedekindDomain.FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one`:
  a finite adele $`z` with $`\psi_f(\xi z) = 1` for every $`\xi \in K` is zero.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap_mul`: the trace of $`\xi x` is
  the Euclidean pairing of $`x` against $`\operatorname{traceToEuclidean}(K, \sigma(\xi))` in the
  mixed space.
* {forward}`TauCeti.GlobalNumberFields.exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast`:
  an infinite adele whose traces against $`K` are all rational lies in $`K`.
* {forward}`TauCeti.GlobalNumberFields.forall_adeleAddChar_algebraMap_mul_eq_one_iff`:
  *$`K^\perp = K`*, an adele $`y` satisfies $`\psi(\xi y) = 1` for all $`\xi \in K` exactly when
  $`y \in K`.
* {forward}`TauCeti.GlobalNumberFields.forall_adeleAddChar_sum_mul_eq_one_iff`: the same for
  $`K^n \subset \mathbb{A}^n` with the pairing $`\psi\left(\sum_i \xi_i y_i\right)`.
* {forward}`TauCeti.GlobalNumberFields.isPrimitive_adeleAddChar`: the pairing $`\psi(x y)` on
  $`\mathbb{A}` is nondegenerate, that is, $`\psi` is primitive. Hence $`\psi` is nontrivial
  ({name (scope := "TauCeti.NumberTheory.LegendreSymbol.AddCharacter")}`AddChar.IsPrimitive.ne_one`)
  and $`y \mapsto (x \mapsto \psi(x y))` is injective
  ({name}`AddChar.to_mulShift_inj_of_isPrimitive`).

The character $`x \mapsto \psi (-x)` has the same kernel, so all statements here hold for it as
well.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, Thesis (1950), in
  J. W. S. Cassels and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), Theorem 4.1.4.

The argument follows grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC), file
[grh/src/Lib/Adelic/Adeles/StrongApproximation.lean][StrongApproximation], where it is proved for
totally complex fields through chosen complex embeddings; here it is stated for every number field.
In this file,
{forward (full := TauCeti.GlobalNumberFields.eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one)}`eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one`
adapts the source's lemma that finite adeles are determined by the values of $`\psi_f` on their
multiples,
{forward (full := TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap_mul)}`infiniteAdeleTrace_algebraMap_mul`
plays the role of the source's trace formula over the chosen complex embeddings,
{forward (full := TauCeti.GlobalNumberFields.exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast)}`exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast`
and
{forward (full := TauCeti.GlobalNumberFields.forall_adeleAddChar_algebraMap_mul_eq_one_iff)}`forall_adeleAddChar_algebraMap_mul_eq_one_iff`
adapt the source's lemma that adeles annihilated by the standard character are rational,
{forward (full := TauCeti.GlobalNumberFields.isPrimitive_adeleAddChar)}`isPrimitive_adeleAddChar`
adapts the source's nondegeneracy lemma for the standard character, and
{forward (full := TauCeti.GlobalNumberFields.forall_adeleAddChar_sum_mul_eq_one_iff)}`forall_adeleAddChar_sum_mul_eq_one_iff`
follows the single-entry reduction in
[isDualFamily\_ratMatrices][AdeleSelfDual-35]. The lemmas adapted from
grh-lean that live in other files credit it there:
{name (full := TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar)}`exists_finiteAdeleAddChar_eq_fourierChar`
(from the source's lemma expressing the values of $`\psi_f` through the Fourier character),
{name}`IsDedekindDomain.FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles` (from
the source's lemma that a finite adele whose multiples are all integral is zero),
{name (full := TauCeti.NumberField.mixedEmbedding.exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast)}`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast`
(from the source's lemma on points whose real-part trace sums are rational) and
{name}`Real.fourierChar_eq_one_iff` (the statement of
[New.fourierChar\_eq\_one\_iff][AdditiveCharacter-122]).

[StrongApproximation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/StrongApproximation.lean
[AdeleSelfDual-35]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/AdeleSelfDual.lean#L35
[AdditiveCharacter-122]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/AdditiveCharacter.lean#L122
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The finite part -/

/-- *The annihilator of {lean}`K` in $`\mathbb{A}^f` under $`\psi_f` is zero*: a finite adele
{lean}`z` with $`\psi_f(\xi z) = 1` for every $`\xi \in K` is zero. -/
theorem eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one {z : FiniteAdeleRing (𝓞 K) K}
    (hz : ∀ ξ : K, finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * z) = 1) :
    z = 0 := by
  -- by density of `K`, `ψ_f (t z) = 1` for every finite adele `t`
  have hall (t : FiniteAdeleRing (𝓞 K) K) : finiteAdeleAddChar K (t * z) = 1 :=
    (denseRange_algebraMap (𝓞 K) K).induction_on t
      (isClosed_eq (continuous_finiteAdeleAddChar.comp (continuous_id.mul continuous_const))
        continuous_const) hz
  -- a nonzero element `d` of the different multiplies every multiple `t z` into `Ô`
  obtain ⟨d, hdD, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (differentIdeal_ne_bot (A := ℤ)
    (B := 𝓞 K))
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  refine eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦ ?_
  have h := algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal
    (z := algebraMap K _ (x / d) * z) (fun u _ ↦ by rw [mul_right_comm]; exact hall _) hdD
  rwa [IsScalarTower.algebraMap_apply (𝓞 K) K, ← mul_assoc, ← map_mul,
    mul_div_cancel₀ _ hdK] at h

/-! ### The infinite part -/

open TauCeti.NumberField.mixedEmbedding in
/-- The trace of $`\xi x`, for $`\xi \in K` and an infinite adele {lean}`x`, is the Euclidean
pairing of {lean}`x`, read in the mixed space, against
$`\operatorname{traceToEuclidean}(K, \sigma(\xi))`. -/
theorem infiniteAdeleTrace_algebraMap_mul (ξ : K) (x : InfiniteAdeleRing K) :
    infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * x) =
      mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x)
        (traceToEuclidean K (mixedEmbedding K ξ)) := by
  classical
  rw [infiniteAdeleTrace_apply, ← Fintype.sum_subtype_add_sum_subtype IsReal,
    mixedInner_def]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mult_isReal w, Nat.cast_one, one_mul,
      ← Completion.extensionEmbeddingOfIsReal_apply w.property, Complex.ofReal_re]
    -- read the coordinate of `ξ x` in the mixed space, where it is `σ ξ * x`
    have hc := congr_arg (fun y ↦ y.1 w)
      (InfiniteAdeleRing.ringEquiv_mixedSpace_apply K (algebraMap K _ ξ * x))
    dsimp only at hc
    rw [← hc, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Prod.fst_mul,
      Pi.mul_apply, traceToEuclidean_apply_isReal, mul_comm]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex) _ _
      fun w ↦ ?_
    have hw : IsComplex w.val := not_isReal_iff_isComplex.mp w.property
    rw [hw.mult_eq_two, Nat.cast_ofNat]
    -- read the coordinate of `ξ x` in the mixed space, where it is `σ ξ * x`
    have hc := congr_arg (fun y ↦ y.2 ⟨w, hw⟩)
      (InfiniteAdeleRing.ringEquiv_mixedSpace_apply K (algebraMap K _ ξ * x))
    dsimp only at hc
    rw [Equiv.subtypeEquivRight_apply, ← hc, map_mul,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Prod.snd_mul, Pi.mul_apply,
      traceToEuclidean_apply_isComplex, map_mul, Complex.conj_conj, map_ofNat]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

open TauCeti.NumberField.mixedEmbedding in
/-- *An infinite adele with rational traces against {lean}`K` lies in {lean}`K`*: if
$`\sum_w \operatorname{Tr}_{K_w/\mathbb{R}} (\xi x)_w` is rational for every $`\xi \in K`, then
{lean}`x` is the image of an element of {lean}`K`. -/
theorem exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast
    {x : InfiniteAdeleRing K}
    (h : ∀ ξ : K, ∃ q : ℚ, infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * x) = q) :
    ∃ a : K, algebraMap K (InfiniteAdeleRing K) a = x := by
  obtain ⟨a, ha⟩ := exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast
    (y := InfiniteAdeleRing.ringEquiv_mixedSpace K x) fun ξ ↦ by
      simpa only [infiniteAdeleTrace_algebraMap_mul] using h ξ
  refine ⟨a, (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective ?_⟩
  rw [← ha, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-! ### The annihilator of $`K` in the adeles -/

/-- If {lean}`y` is in the annihilator of {lean}`K` and $`a \in K`, then so is $`y - a`. -/
private theorem forall_adeleAddChar_algebraMap_mul_sub_eq_one {y : 𝔸[K]}
    (h : ∀ ξ : K, adeleAddChar K (algebraMap K 𝔸[K] ξ * y) = 1) (a ξ : K) :
    adeleAddChar K (algebraMap K 𝔸[K] ξ * (y - algebraMap K 𝔸[K] a)) = 1 := by
  rw [mul_sub, ← map_mul, AddChar.map_sub_eq_div, h, adeleAddChar_algebraMap, div_one]

/-- *{lean}`K` is its own annihilator in the adeles* (Tate's thesis, Theorem 4.1.4): an adele
{lean}`y` satisfies $`\psi(\xi y) = 1` for every $`\xi \in K` exactly when $`y \in K`, where
$`\psi = \operatorname{adeleAddChar}(K)` is the standard character. -/
theorem forall_adeleAddChar_algebraMap_mul_eq_one_iff (y : 𝔸[K]) :
    (∀ ξ : K, adeleAddChar K (algebraMap K 𝔸[K] ξ * y) = 1) ↔
      y ∈ Set.range (algebraMap K 𝔸[K]) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨a, rfl⟩ ξ
    rw [← map_mul, adeleAddChar_algebraMap]
  -- the traces of the infinite part against `K` are rational, so it is some `a ∈ K`
  have hrat (ξ : K) : ∃ q : ℚ,
      infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * y.1) = q := by
    obtain ⟨q, hq⟩ := exists_finiteAdeleAddChar_eq_fourierChar
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * y.2)
    have h1 := h ξ
    rw [adeleAddChar_algebraMap_mul, hq, infiniteAdeleAddChar_apply, ← AddChar.map_add_eq_mul] at h1
    obtain ⟨n, hn⟩ := Real.fourierChar_eq_one_iff.mp h1
    exact ⟨q - n, by push_cast; linarith⟩
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast hrat
  -- `y - a` has infinite part zero, so its finite part is annihilated by `K` under `ψ_f`
  have hfst : (y - algebraMap K 𝔸[K] a).1 = 0 := by
    rw [Prod.fst_sub, AdeleRing.algebraMap_fst_def, ha, sub_self]
  have hsnd : (y - algebraMap K 𝔸[K] a).2 = 0 :=
    eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
      simpa [adeleAddChar_algebraMap_mul, hfst] using
        forall_adeleAddChar_algebraMap_mul_sub_eq_one h a ξ
  exact ⟨a, (sub_eq_zero.mp (Prod.ext hfst hsnd)).symm⟩

/-- *$`K^n` is its own annihilator in $`\mathbb{A}^n`*: for a finite family {lean}`y` of adeles,
$`\psi\left(\sum_i \xi_i y_i\right) = 1` for every family $`\xi` of elements of {lean}`K` exactly
when every $`y_i` lies in {lean}`K`. -/
theorem forall_adeleAddChar_sum_mul_eq_one_iff {ι : Type*} [Fintype ι] (y : ι → 𝔸[K]) :
    (∀ ξ : ι → K, adeleAddChar K (∑ i, algebraMap K 𝔸[K] (ξ i) * y i) = 1) ↔
      ∀ i, y i ∈ Set.range (algebraMap K 𝔸[K]) := by
  classical
  refine ⟨fun h i ↦ (forall_adeleAddChar_algebraMap_mul_eq_one_iff _).mp fun η ↦ ?_,
    fun h ξ ↦ ?_⟩
  · have hi := h (Pi.single i η)
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
      (by simp), Pi.single_eq_same] at hi
  · rw [AddChar.map_sum_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦
      (forall_adeleAddChar_algebraMap_mul_eq_one_iff (y i)).mpr (h i) (ξ i)

/-- *The pairing $`\psi(x y)` on the adeles is nondegenerate*: $`\psi` is primitive, that is, if
$`\psi(u y) = 1` for every adele $`u`, then $`y = 0`. -/
theorem isPrimitive_adeleAddChar : (adeleAddChar K).IsPrimitive := by
  intro y hy hψ
  have h (u : 𝔸[K]) : adeleAddChar K (u * y) = 1 := by
    rw [mul_comm, ← AddChar.mulShift_apply, hψ, _root_.one_apply]
  obtain ⟨a, rfl⟩ := (forall_adeleAddChar_algebraMap_mul_eq_one_iff y).mp fun ξ ↦ h _
  -- testing against the finite adeles shows that the finite part of `a` vanishes
  have hfin : algebraMap K (FiniteAdeleRing (𝓞 K) K) a = 0 :=
    eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
      have h1 := h (0, algebraMap K _ ξ)
      rw [adeleAddChar_apply, Prod.snd_mul, AdeleRing.algebraMap_snd_def] at h1
      simpa using h1
  refine hy ?_
  rw [(map_eq_zero_iff _ (FiniteAdeleRing.algebraMap_injective (R := 𝓞 K) (K := K)
    (RingOfIntegers.not_isField K))).mp hfin, map_zero]

end TauCeti.GlobalNumberFields
