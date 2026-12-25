/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine

import TauCeti.NumberTheory.Height.Affine
import TauCeti.NumberTheory.Height.NumberField
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov divisor of a point of projective space and its height

Let $`x = (x_i)_i` be a nonzero tuple over a number field $`K`, with point $`[x]` of projective
space, and let $`\mathfrak{b}` be the fractional ideal of $`\mathcal{O} K` spanned by its
coordinates. Pulling back $`O(1)` along $`[x] : \operatorname{Spec} \mathcal{O} K \to \mathbb{P}`
gives the invertible module $`\mathfrak{b}`, on which the linear form $`\mathcal{l}` has norm
$`|\mathcal{l}(x)|_v / \max_i |x_i|_v` for the sup metric. This hermitian line is $`O(D_x)` for the
Arakelov divisor $`D_x = (\mathfrak{b}^{-1}, v \mapsto \operatorname{mult}(v) \log \max_i |x_i|_v)`
({forward}`TauCeti.ArakelovDivisor.ofTuple`), and with the Fubini–Study metric
$`|\ell(x)|_v / (\sum_i |x_i|_v^2)^{1/2}` it is $`O(D_x^{FS})` for
$`D_x^{FS} = (\mathfrak{b}^{-1}, v \mapsto (\operatorname{mult}(v) / 2) \log \sum_i |x_i|_v^2)`
({forward}`TauCeti.ArakelovDivisor.ofTupleFubiniStudy`). This identification with the pullback of
$`O(1)` is informal motivation and is not formalized here: the results below are about $`D_x` and
$`D_x^{FS}`.

Their Arakelov degrees are the two relative heights of the tuple: $`\deg^{D_x}` is Mathlib's
logarithmic height {name}`Height.logHeight` of $`x` and $`\deg(D_x^{FS})` is the Euclidean height
{name}`TauCeti.arakelovLogHeight` of $`x`. The finite places contribute $`\log N(\mathfrak{b}^{-1})`
to both heights ({name}`NumberField.absNorm_spanFinset_mul_finprod_finitePlace_eq_one`). Rescaling
the tuple by $`c \in K^x` subtracts the principal divisor $`(c)`, so the class of $`D_x` in the
compactified Picard group depends only on the point $`[x]`
({forward}`Projectivization.arakelovClass`). Its degree is the height
{name}`Projectivization.logHeight` of $`[x]`, and its ideal class is the inverse of the ideal class
$`[\mathfrak{b}]` of the point ({name}`Projectivization.idealClass`).

## Main definitions

* {forward}`TauCeti.ArakelovDivisor.ofTuple`: the Arakelov divisor $`D_x` of a nonzero tuple, for
  the sup metric.
* {forward}`TauCeti.ArakelovDivisor.ofTupleFubiniStudy`: the Arakelov divisor $`D_x^{FS}` of a
  nonzero tuple, for the Fubini–Study metric.
* {forward}`Projectivization.arakelovClass`: the class of $`D_x` in the compactified Picard group,
  as a function of the point $`[x]`.

## Main results

* {forward}`TauCeti.ArakelovDivisor.ofTuple_smul`: $`D_{c x} = D_x - (c)`.
* {forward}`TauCeti.ArakelovDivisor.degree_ofTuple`: $`\deg(D_x)` equals {name}`Height.logHeight` of
  $`x`.
* {forward}`TauCeti.ArakelovDivisor.degree_ofTupleFubiniStudy`:
  $`\deg(D_x^{FS})` equals {name (full := TauCeti.arakelovLogHeight)}`arakelovLogHeight` of $`x`.
* {forward}`Projectivization.degree_arakelovClass`: the degree of the class of $`[x]` is the
  logarithmic height of $`[x]`.
* {forward}`Projectivization.toClassGroup_arakelovClass`: the ideal class of the class of $`[x]` is
  the inverse of the ideal class of $`[x]`.

## References

* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73
  (1983), §3, Lemma 3 and its proof.
* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616
  (1983/84), §1.7.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.ArakelovDivisor

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- The *Arakelov divisor of a nonzero tuple* {lean}`x` for the sup metric:
$`D_x = (\mathfrak{b}^{-1}, v \mapsto \operatorname{mult}(v) \log \max_i |x_i|_v)`, where
$`\mathfrak{b}` is the fractional ideal spanned by the coordinates of {lean}`x`. Its line $`O(D_x)`
is $`\mathfrak{b}` with the norms $`|t|_v / \max_i |x_i|_v`; informally, this models $`[x]^* O(1)`
with the sup metric under $`\mathcal{l} \mapsto \mathcal{l}(x)`, an identification not formalized
here. -/
def ofTuple (x : ι → K) (hx : x ≠ 0) : ArakelovDivisor K where
  finitePart := (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹
  infinitePart v := v.mult * Real.log (⨆ i, v (x i))

/-- The *Arakelov divisor of a nonzero tuple* {lean}`x` for the Fubini–Study metric:
$`D_x^{FS} = (\mathfrak{b}^{-1}, v \mapsto (\operatorname{mult}(v) / 2) \log \sum_i |x_i|_v^2)`,
where $`\mathfrak{b}` is the fractional ideal spanned by the coordinates of {lean}`x`. Its line
$`O(D_x^{FS})` is $`\mathfrak{b}` with the norms $`|t|_v / (\sum_i |x_i|_v^2)^{1/2}`; informally,
this models $`[x]^* O(1)` with the Fubini–Study metric under $`\mathcal{l} \mapsto \mathcal{l}(x)`,
an identification not formalized here. -/
def ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) : ArakelovDivisor K where
  finitePart := (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹
  infinitePart v := v.mult / 2 * Real.log (∑ i, ‖v.embedding (x i)‖ ^ 2)

@[simp] theorem finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (ofTuple x hx).finitePart =
      (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹ := (rfl)

@[simp] theorem infinitePart_ofTuple (x : ι → K) (hx : x ≠ 0) (v : InfinitePlace K) :
    (ofTuple x hx).infinitePart v = v.mult * Real.log (⨆ i, v (x i)) := (rfl)

@[simp] theorem finitePart_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) :
    (ofTupleFubiniStudy x hx).finitePart =
      (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹ := (rfl)

@[simp] theorem infinitePart_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) (v : InfinitePlace K) :
    (ofTupleFubiniStudy x hx).infinitePart v =
      v.mult / 2 * Real.log (∑ i, ‖v.embedding (x i)‖ ^ 2) := (rfl)

/-- The finite parts of $`D_x^{FS}` and $`D_x` agree: both are $`\mathfrak{b}^{-1}`. -/
theorem finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (ofTupleFubiniStudy x hx).finitePart = (ofTuple x hx).finitePart := (rfl)

/-- The norm of the finite part $`\mathfrak{b}^{-1}` of $`D_x` is the finite part
$`\prod_{v \text{ finite}} \max_i |x_i|_v` of the height of {lean}`x`. -/
theorem absNorm_finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (absNorm ((ofTuple x hx).finitePart : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [inv_eq_of_mul_eq_one_right (absNorm_spanFinset_mul_finprod_finitePlace_eq_one hx)]

/-- *Rescaling a tuple subtracts a principal divisor*: $`D_{c x} = D_x - (c)` for $`c \in K^x`. -/
theorem ofTuple_smul (x : ι → K) (hx : x ≠ 0) (c : Kˣ) :
    ofTuple ((c : K) • x) (smul_ne_zero c.ne_zero hx) =
      ofTuple x hx - principal K (Additive.ofMul c) := by
  ext1
  · simp only [finitePart_ofTuple, finitePart_sub, finitePart_principal, toMul_ofMul,
      div_eq_mul_inv, ← mul_inv, inv_inj]
    ext1
    simp [spanFinset_smul, mul_comm]
  · ext v
    have hc : 0 < v c := pos_iff.mpr c.ne_zero
    simp only [infinitePart_ofTuple, Pi.smul_apply, smul_eq_mul, map_mul, infinitePart_sub,
      Pi.sub_apply, infinitePart_principal, toMul_ofMul, ← Real.mul_iSup_of_nonneg hc.le,
      Real.log_mul hc.ne' (Height.iSup_apply_pos_iff.mpr hx).ne']
    ring

/-- *Rescaling a tuple subtracts a principal divisor*, for the Fubini–Study metric:
$`D_{c x}^{FS} = D_x^{FS} - (c)` for $`c \in K^x`. -/
theorem ofTupleFubiniStudy_smul (x : ι → K) (hx : x ≠ 0) (c : Kˣ) :
    ofTupleFubiniStudy ((c : K) • x) (smul_ne_zero c.ne_zero hx) =
      ofTupleFubiniStudy x hx - principal K (Additive.ofMul c) := by
  ext1
  · simpa only [finitePart_sub, finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple] using
      congrArg finitePart (ofTuple_smul x hx c)
  · ext v
    have hc : 0 < v c := pos_iff.mpr c.ne_zero
    have hsum : ∑ i, ‖v.embedding (((c : K) • x) i)‖ ^ 2 =
        v c ^ 2 * ∑ i, ‖v.embedding (x i)‖ ^ 2 := by
      simp [Finset.mul_sum, mul_pow, norm_embedding_eq]
    rw [infinitePart_ofTupleFubiniStudy, hsum,
      Real.log_mul (pow_pos hc 2).ne' (sum_norm_embedding_sq_pos hx v).ne', Real.log_pow]
    simp only [infinitePart_sub, Pi.sub_apply, infinitePart_ofTupleFubiniStudy,
      infinitePart_principal, toMul_ofMul]
    ring

/-- *The Arakelov degree of $`D_x` is the height of {lean}`x`*:
$`\deg(D_x)` equals {lean}`Height.logHeight x`, the logarithm of Mathlib's
relative multiplicative height. -/
@[simp]
theorem degree_ofTuple (x : ι → K) (hx : x ≠ 0) :
    degree K (ofTuple x hx) = Height.logHeight x := by
  rw [degree_apply, absNorm_finitePart_ofTuple, Height.logHeight_eq_log_mulHeight,
    mulHeight_eq hx]
  have hpos (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    pow_ne_zero _ (Height.iSup_apply_pos_iff.mpr hx).ne'
  simp [Real.log_mul, Real.log_prod, Finset.prod_ne_zero_iff, hpos,
    FinitePlace.finprod_iSup_ne_zero hx, add_comm]

/-- *The Arakelov degree of $`D_x^{FS}` is the Euclidean height of {lean}`x`*:
$`\deg(D_x^{FS})` equals {lean}`TauCeti.arakelovLogHeight x`. -/
@[simp]
theorem degree_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) :
    degree K (ofTupleFubiniStudy x hx) = arakelovLogHeight x := by
  -- `arakelovMulHeight_eq` sums over the `Fintype` instance `Fintype.ofFinite ι`.
  rw [degree_apply, finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple,
    absNorm_finitePart_ofTuple, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_eq hx, Subsingleton.elim (Fintype.ofFinite ι) ‹_›]
  have hpos (v : InfinitePlace K) := sum_norm_embedding_sq_pos hx v
  have hne (v : InfinitePlace K) : (∑ i, ‖v.embedding (x i)‖ ^ 2) ^ ((v.mult : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (hpos v) _).ne'
  simp [Real.log_mul, Real.log_prod, Real.log_rpow, Finset.prod_ne_zero_iff, hpos, hne,
    FinitePlace.finprod_iSup_ne_zero hx, add_comm]

end TauCeti.ArakelovDivisor

namespace Projectivization

open TauCeti
open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- *The class of a point of projective space in the compactified Picard group*: the class of
the Arakelov divisor $`D_x` of any representative $`x` of the point, which does not depend on $`x`
since $`D_{c x} = D_x - (c)`. Informally, $`D_x` models the pullback of $`O(1)` with the sup metric;
that identification is not formalized here. -/
def arakelovClass (p : ℙ K (ι → K)) : ArakelovPicardGroup K :=
  p.lift (fun x ↦ ArakelovPicardGroup.mk K (ArakelovDivisor.ofTuple x.val x.property)) <| by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ t (rfl : x = t • y)
    have ht : t ≠ 0 := by
      rintro rfl
      exact hx (zero_smul K y)
    simpa using congrArg (ArakelovPicardGroup.mk K)
      (ArakelovDivisor.ofTuple_smul y hy (Units.mk0 t ht))

/-- The class of the point $`[x]` is the class of the Arakelov divisor $`D_x`. -/
@[simp]
theorem arakelovClass_mk {x : ι → K} (hx : x ≠ 0) :
    (mk K x hx).arakelovClass = ArakelovPicardGroup.mk K (ArakelovDivisor.ofTuple x hx) :=
  Projectivization.lift_mk _ _ x hx

/-- *The degree of the class of a point is its height*: $`\deg^{[D_x]} = h([x])`, the
logarithmic height {name}`Projectivization.logHeight` of the point. -/
@[simp]
theorem degree_arakelovClass (p : ℙ K (ι → K)) :
    ArakelovPicardGroup.degree K p.arakelovClass = p.logHeight := by
  induction p with
  | h x hx => rw [arakelovClass_mk, ArakelovPicardGroup.degree_mk,
      ArakelovDivisor.degree_ofTuple, logHeight_mk]

/-- The ideal class of the class of a point $`[x]` is the inverse of the ideal class
$`[\mathfrak{b}]` of the point, $`\mathfrak{b}` being the fractional ideal spanned by the
coordinates of $`x`. -/
@[simp]
theorem toClassGroup_arakelovClass (p : ℙ K (ι → K)) :
    ArakelovPicardGroup.toClassGroup K p.arakelovClass =
      Additive.ofMul (p.idealClass (𝓞 K))⁻¹ := by
  induction p with
  | h x hx => simp

end Projectivization
