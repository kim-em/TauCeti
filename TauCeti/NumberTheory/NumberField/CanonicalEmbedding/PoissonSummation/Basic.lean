/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Poisson summation on the mixed space of a number field

The mixed space $`\operatorname{mixedSpace}(K) = \mathbb{R}^r_1 \times \mathbb{C}^r_2` of a number
field $`K` carries Mathlib's product sup norm, so it is not an inner product space and Poisson
summation for a lattice in a Euclidean space does not apply to it as it stands. This file fixes the
Euclidean structure on it once:

$`\operatorname{mixedInner}(K, x, y) = \sum_{w \text{ real}} x_w y_w + \sum_{w \text{ complex}} \operatorname{Re}(x_w \overline{y_w})`,

in which a complex coordinate counts once. It is the inner product of Mathlib's Euclidean model
{name}`NumberField.mixedEmbedding.euclidean.mixedSpace` of $`K`, carried to the mixed space by the
continuous linear equivalence
{name (full := NumberField.mixedEmbedding.euclidean.toMixed)}`euclidean.toMixed`
({forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner_toMixed)}`mixedInner_toMixed`).
That equivalence also carries {name (full := MeasureTheory.MeasureSpace.volume)}`volume` to
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` (Mathlib's
{name (full := NumberField.mixedEmbedding.euclidean.volumePreserving_toMixed)}`euclidean.volumePreserving_toMixed`),
so every Euclidean notion can be read on the mixed space:

* the Fourier transform
  $`\operatorname{mixedFourier}(K, f)(w) = \int \mathbf{e}(-\operatorname{mixedInner}(K, x, w)) \, f(x) \, dx`,
  with Mathlib's additive character {name}`Real.fourierChar`, Mathlib's sign convention and the
  measure {name (full := MeasureTheory.MeasureSpace.volume)}`volume`, is Mathlib's $`\mathcal{F}`
  read through {name (full := NumberField.mixedEmbedding.euclidean.toMixed)}`euclidean.toMixed`
  ({forward (full := TauCeti.NumberField.mixedEmbedding.mixedFourier_toMixed)}`mixedFourier_toMixed`);
* the dual $`\operatorname{mixedDual}(K, L)` of a $`\mathbb{Z}`-submodule $`L` of the mixed space,
  the points pairing integrally with every point of $`L` under
  {forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner)}`mixedInner`, is the dual lattice
  {name}`ZLattice.dual` of the pulled-back lattice
  ({forward (full := TauCeti.NumberField.mixedEmbedding.comap_mixedDual)}`comap_mixedDual`). Hence
  the dual of a full lattice is a full lattice, the dual of the dual is the lattice, and the
  covolume of the dual is the inverse covolume.

Poisson summation for a full lattice of a Euclidean space
({name}`SchwartzMap.tsum_eq_tsum_dual_fourier`) then reads, for a full lattice $`L` of the mixed
space, a Schwartz function $`f` and $`v` in the mixed space
({forward (full := TauCeti.NumberField.mixedEmbedding.tsum_eq_tsum_mixedDual_mixedFourier)}`tsum_eq_tsum_mixedDual_mixedFourier`),

$`\sum_{\ell \in L} f(v + \ell) = \operatorname{covolume}(L)^{-1} \sum_{m \in L^\vee} \operatorname{mixedFourier}(K, f)(m) \exp(2\pi i \langle v, m\rangle)`,

where $`L^\vee = \operatorname{mixedDual}(K, L)` and
$`\langle v, m\rangle = \operatorname{mixedInner}(K, v, m)`. Its instance at the lattice
$`\sigma(I)` (that is,
{name (full := NumberField.mixedEmbedding.idealLattice)}`mixedEmbedding.idealLattice` applied to
$`K` and $`I`) of a fractional ideal $`I` is the form of Poisson summation behind the theta
transformation of Hecke's proof of the functional equation of the Dedekind zeta function
({forward (full := TauCeti.NumberField.mixedEmbedding.tsum_idealLattice_eq_tsum_mixedDual_mixedFourier)}`tsum_idealLattice_eq_tsum_mixedDual_mixedFourier`);
the covolume of $`\sigma(I)` is evaluated by Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.Discriminant.Basic")}`NumberField.mixedEmbedding.covolume_idealLattice`.

The Euclidean pairing rather than the trace form is used because the trace form is not positive at a
complex place ($`\operatorname{Tr} (i \cdot i) = -2` over $`\mathbb{Q}(i)`), so it carries no
Gaussian.

## Main definitions

* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner`: the Euclidean pairing of the mixed
  space.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInnerBilin`: the same pairing as a bilinear
  form.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedFourier`: the Fourier transform of the mixed
  space.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedDual`: the dual of a $`\mathbb{Z}`-submodule of
  the mixed space.

## Main statements

* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner_def`: the coordinate formula for
  {forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner)}`mixedInner`.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner_eq_sum_stdBasis_repr`:
  {forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner)}`mixedInner` is the standard dot
  product in the coordinates of $`\operatorname{stdBasis}(K)`.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedInner_toMixed`:
  {name (full := NumberField.mixedEmbedding.euclidean.toMixed)}`euclidean.toMixed` carries the inner
  product to {forward (full := TauCeti.NumberField.mixedEmbedding.mixedInner)}`mixedInner`.
* {forward}`TauCeti.NumberField.mixedEmbedding.eq_of_forall_mixedInner_eq`: a point of the mixed
  space is determined by its pairings against a basis.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedFourier_toMixed`:
  {forward (full := TauCeti.NumberField.mixedEmbedding.mixedFourier)}`mixedFourier` is Mathlib's
  $`\mathcal{F}` in the Euclidean model.
* {forward}`TauCeti.NumberField.mixedEmbedding.mixedDual_mixedDual`,
  {forward}`TauCeti.NumberField.mixedEmbedding.covolume_mixedDual`: biduality of a discrete lattice
  and the covolume of the dual of a full lattice.
* {forward}`TauCeti.NumberField.mixedEmbedding.tsum_eq_tsum_mixedDual_mixedFourier`: Poisson
  summation over a full lattice of the mixed space.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §3.
-/

public section

open Complex MeasureTheory NumberField NumberField.mixedEmbedding
open LinearMap (BilinForm)
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform nonZeroDivisors

namespace TauCeti.NumberField.mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

/-! ### The Euclidean pairing -/

open scoped Classical in
/-- The Euclidean pairing of the mixed space,
$`\sum_{w \text{ real}} x_w y_w + \sum_{w \text{ complex}} \operatorname{Re}(x_w \overline{y_w})`,
in which a complex coordinate counts once. It is the inner product of Mathlib's Euclidean model of
the mixed space ({forward}`mixedInner_toMixed`). -/
noncomputable def mixedInner (x y : mixedSpace K) : ℝ :=
  ∑ w : {w : InfinitePlace K // w.IsReal}, x.1 w * y.1 w +
    ∑ w : {w : InfinitePlace K // w.IsComplex}, (x.2 w * (starRingEnd ℂ) (y.2 w)).re

open scoped Classical in
/-- The coordinate formula for the Euclidean pairing: the sum of the products of the real
coordinates plus the sum of the real parts $`\operatorname{Re}(x_w \cdot \operatorname{conj}(y_w))`
over the complex coordinates. -/
theorem mixedInner_def (x y : mixedSpace K) :
    mixedInner K x y = ∑ w : {w : InfinitePlace K // w.IsReal}, x.1 w * y.1 w +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, (x.2 w * (starRingEnd ℂ) (y.2 w)).re := by
  rw [mixedInner]

open scoped Classical in
/-- In the coordinates of {lean}`NumberField.mixedEmbedding.stdBasis K`, the Euclidean pairing
{name}`mixedInner` is the standard dot product. -/
theorem mixedInner_eq_sum_stdBasis_repr (x y : mixedSpace K) :
    mixedInner K x y = ∑ c : index K, (stdBasis K).repr x c * (stdBasis K).repr y c := by
  rw [mixedInner_def, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_two, stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_fst,
    stdBasis_apply_isComplex_snd, stdBasis_apply_isComplex_snd, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The Euclidean pairing is symmetric. -/
theorem mixedInner_comm (x y : mixedSpace K) : mixedInner K x y = mixedInner K y x := by
  simp only [mixedInner, mul_comm (x.1 _), Complex.mul_re, Complex.conj_re, Complex.conj_im]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplication by a point with real coordinates, {lean}`mixedSpaceOfRealSpace r`, is symmetric
for the Euclidean pairing: its coordinates are fixed by complex conjugation. -/
theorem mixedInner_mixedSpaceOfRealSpace_mul (r : realSpace K) (x y : mixedSpace K) :
    mixedInner K (mixedSpaceOfRealSpace r * x) y =
      mixedInner K x (mixedSpaceOfRealSpace r * y) := by
  simp only [mixedInner, mixedSpaceOfRealSpace_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    map_mul, Complex.conj_ofReal]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf

open NumberField.InfinitePlace in
/-- The squared Euclidean length is the sum of the squared absolute values at the infinite
places, each complex place counted once. -/
theorem mixedInner_self_eq_sum (x : mixedSpace K) :
    mixedInner K x x = ∑ w, normAtPlace w x ^ 2 := by
  classical
  rw [mixedInner_def,
    ← Equiv.sum_comp (Equiv.subtypeEquivRight (fun _ ↦ not_isReal_iff_isComplex)),
    ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K ↦ w.IsReal)]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    rw [normAtPlace_apply_of_isReal w.prop, Real.norm_eq_abs, sq_abs]
    ring
  · apply Finset.sum_congr rfl
    intro w _
    rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp w.prop)]
    simp only [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    -- The subtype equivalence preserves the place; subtype eta identifies its complex coordinate.
    rfl

open scoped Classical in
open NumberField.InfinitePlace in
/-- The squared sup norm is at most the Euclidean squared length, since the sup norm
is the maximum of the absolute values at the infinite places. -/
theorem norm_sq_le_mixedInner_self (x : mixedSpace K) : ‖x‖ ^ 2 ≤ mixedInner K x x := by
  classical
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w ↦ normAtPlace w x)
  rw [norm_eq_sup'_normAtPlace, hw, mixedInner_self_eq_sum]
  exact Finset.single_le_sum (fun v _ ↦ sq_nonneg (normAtPlace v x)) (Finset.mem_univ w)

open scoped Classical in
/-- The squared Euclidean length of a mixed-space vector is nonnegative. -/
theorem mixedInner_self_nonneg (x : mixedSpace K) : 0 ≤ mixedInner K x x :=
  (sq_nonneg ‖x‖).trans (norm_sq_le_mixedInner_self K x)

open scoped Classical in
/-- A nonzero mixed-space vector has positive squared Euclidean length. -/
theorem mixedInner_self_pos {x : mixedSpace K} (hx : x ≠ 0) : 0 < mixedInner K x x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (norm_sq_le_mixedInner_self K x)

variable {K} in
open NumberField.InfinitePlace in
/-- Nonzero vectors of a discrete lattice have uniformly positive squared Euclidean length
in the mixed embedding. The assertion also applies to the zero lattice. -/
theorem exists_pos_le_mixedInner (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    ∃ δ > 0, ∀ x : L, x ≠ 0 → δ ≤ mixedInner K x x := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 (by simp)
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx ↦ ?_⟩
  have hεx : ε ≤ ‖x‖ := le_of_not_gt fun h ↦ hx <| by
    have := hball (by simpa using h)
    simpa using this
  rw [← Submodule.norm_coe] at hεx
  exact (pow_le_pow_left₀ hε.le hεx 2).trans (norm_sq_le_mixedInner_self K x)

open scoped Classical in
/-- *The Euclidean model carries {name}`mixedInner`*: Mathlib's continuous linear equivalence
{name}`euclidean.toMixed` carries the inner product of {lean}`euclidean.mixedSpace K` to
{name}`mixedInner`. -/
@[simp]
theorem mixedInner_toMixed (x y : euclidean.mixedSpace K) :
    mixedInner K (euclidean.toMixed K x) (euclidean.toMixed K y) = ⟪x, y⟫ := by
  -- `euclidean.toMixed` only forgets the `WithLp` wrappers of the Euclidean model.
  have h (z : euclidean.mixedSpace K) :
      euclidean.toMixed K z = ((WithLp.ofLp z).1.ofLp, (WithLp.ofLp z).2.ofLp) := rfl
  simp only [mixedInner, h, WithLp.prod_inner_apply, PiLp.inner_apply, real_inner_eq_re_inner ℂ,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Classical in
/-- The Euclidean pairing {name}`mixedInner` as a bilinear form: the inner product of Mathlib's
Euclidean model of the mixed space, read through {name}`euclidean.toMixed`. -/
noncomputable def mixedInnerBilin : mixedSpace K →ₗ[ℝ] mixedSpace K →ₗ[ℝ] ℝ :=
  (innerₗ (euclidean.mixedSpace K)).compl₁₂ (euclidean.toMixed K).symm.toLinearMap
    (euclidean.toMixed K).symm.toLinearMap

@[simp]
theorem mixedInnerBilin_apply (x y : mixedSpace K) :
    mixedInnerBilin K x y = mixedInner K x y := by
  classical
  obtain ⟨x, rfl⟩ := (euclidean.toMixed K).surjective x
  obtain ⟨y, rfl⟩ := (euclidean.toMixed K).surjective y
  simp [mixedInnerBilin]

/-- The Euclidean pairing of the mixed space is negated with its second argument. -/
@[simp]
theorem mixedInner_neg_right (x y : mixedSpace K) :
    mixedInner K x (-y) = -mixedInner K x y := by
  rw [← mixedInnerBilin_apply, map_neg, mixedInnerBilin_apply]

/-- Two points of the mixed space with the same Euclidean pairing against every vector of a basis
are equal. -/
theorem eq_of_forall_mixedInner_eq {ι : Type*} (b : Module.Basis ι ℝ (mixedSpace K))
    {u v : mixedSpace K} (h : ∀ i, mixedInner K (b i) u = mixedInner K (b i) v) : u = v := by
  classical
  have hf : (mixedInnerBilin K).flip (u - v) = 0 :=
    b.ext fun i ↦ by simp [map_sub, h]
  have h0 : mixedInner K (u - v) (u - v) = 0 := by
    rw [← mixedInnerBilin_apply, ← LinearMap.flip_apply, hf, LinearMap.zero_apply]
  obtain ⟨z, hz⟩ := (euclidean.toMixed K).surjective (u - v)
  rw [← hz, mixedInner_toMixed, inner_self_eq_zero] at h0
  rw [← sub_eq_zero, ← hz, h0, map_zero]

/-! ### The Fourier transform -/

open scoped Classical in
/-- *The Fourier transform of the mixed space*,
$`\operatorname{mixedFourier}(K, f)(w) = \int \mathbf{e}(-\operatorname{mixedInner}(K, x, w)) \, f(x) \, dx`,
taken with Mathlib's additive character {name}`Real.fourierChar`, the Euclidean pairing
{name}`mixedInner` and the measure {name}`volume`. It is Mathlib's $`\mathcal{F}` in the Euclidean
model ({forward}`mixedFourier_toMixed`). -/
noncomputable def mixedFourier (f : mixedSpace K → ℂ) : mixedSpace K → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar volume (mixedInnerBilin K) f

open scoped Classical in
theorem mixedFourier_apply (f : mixedSpace K → ℂ) (w : mixedSpace K) :
    mixedFourier K f w = ∫ x, 𝐞 (-mixedInner K x w) • f x := by
  simp [mixedFourier, VectorFourier.fourierIntegral]

open scoped Classical in
/-- *The Fourier transform transports along the change of model*: read through
{name}`euclidean.toMixed`, which carries {name}`mixedInner` to the inner product
({name}`mixedInner_toMixed`) and {name}`volume` to {name}`volume`
({name}`euclidean.volumePreserving_toMixed`), {name}`mixedFourier` is Mathlib's $`\mathcal{F}`. -/
theorem mixedFourier_toMixed (f : mixedSpace K → ℂ) (y : euclidean.mixedSpace K) :
    mixedFourier K f (euclidean.toMixed K y) = 𝓕 (fun x ↦ f (euclidean.toMixed K x)) y := by
  rw [mixedFourier_apply, Real.fourier_eq,
    ← (euclidean.volumePreserving_toMixed K).integral_comp
      (euclidean.toMixed K).toHomeomorph.measurableEmbedding]
  simp

/-! ### The dual of a lattice -/

open scoped Classical in
/-- The dual of a $`\mathbb{Z}`-submodule {lean}`L` of the mixed space for the Euclidean pairing:
the points $`y` with $`\operatorname{mixedInner}(K, x, y) \in \mathbb{Z}` for every $`x \in L`
({forward}`mem_mixedDual`). It is Mathlib's {name}`BilinForm.dualSubmodule` of
{name}`mixedInnerBilin`, and the dual lattice {name}`ZLattice.dual` read on the mixed space
({forward}`comap_mixedDual`). -/
noncomputable def mixedDual (L : Submodule ℤ (mixedSpace K)) : Submodule ℤ (mixedSpace K) :=
  BilinForm.dualSubmodule (mixedInnerBilin K) L

variable {K} in
@[simp]
theorem mem_mixedDual {L : Submodule ℤ (mixedSpace K)} {y : mixedSpace K} :
    y ∈ mixedDual K L ↔ ∀ x ∈ L, ∃ n : ℤ, mixedInner K x y = n := by
  simp only [mixedDual, BilinForm.mem_dualSubmodule, Submodule.mem_one, mixedInnerBilin_apply,
    algebraMap_int_eq, eq_intCast, eq_comm, mixedInner_comm K y]

open scoped Classical in
/-- *The dual on the mixed space is the Euclidean dual lattice*: pulled back along
{name}`euclidean.toMixed`, the dual {lean}`mixedDual K L` is the dual lattice of the pulled-back
lattice. -/
theorem comap_mixedDual (L : Submodule ℤ (mixedSpace K)) :
    ZLattice.comap ℝ (mixedDual K L) (euclidean.toMixed K).toLinearMap =
      ZLattice.dual (ZLattice.comap ℝ L (euclidean.toMixed K).toLinearMap) := by
  ext y
  simp only [ZLattice.mem_comap, ZLattice.mem_dual, mem_mixedDual, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h _ hx
    exact ⟨n, by rw [← mixedInner_toMixed, mixedInner_comm, hn]⟩
  · obtain ⟨x, rfl⟩ := (euclidean.toMixed K).surjective x
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rw [mixedInner_toMixed, real_inner_comm, hn]⟩

open scoped Classical in
/-- The dual on the mixed space is the image of the Euclidean dual lattice of the pulled-back
lattice under {name}`euclidean.toMixed`. -/
theorem mixedDual_eq_comap (L : Submodule ℤ (mixedSpace K)) :
    mixedDual K L = ZLattice.comap ℝ
      (ZLattice.dual (ZLattice.comap ℝ L (euclidean.toMixed K).toLinearMap))
      (euclidean.toMixed K).symm.toLinearMap := by
  rw [← comap_mixedDual, ZLattice.comap_comp]
  ext
  simp

open scoped Classical in
instance (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (mixedDual K L) := by
  rw [mixedDual_eq_comap]
  infer_instance

open scoped Classical in
instance (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (mixedDual K L) where
  span_top := by
    rw [mixedDual_eq_comap]
    exact IsZLattice.span_top

open scoped Classical in
/-- *Biduality*: the dual of the dual of a discrete lattice of the mixed space is the lattice. -/
@[simp]
theorem mixedDual_mixedDual (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    mixedDual K (mixedDual K L) = L := by
  rw [mixedDual_eq_comap, comap_mixedDual, ZLattice.dual_dual, ZLattice.comap_comp]
  ext
  simp

open scoped Classical in
/-- The covolume of the dual of a full lattice of the mixed space is the inverse covolume. -/
@[simp]
theorem covolume_mixedDual (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] : ZLattice.covolume (mixedDual K L) = (ZLattice.covolume L)⁻¹ := by
  have he := euclidean.volumePreserving_toMixed K
  rw [← ZLattice.covolume_comap _ _ _ he, comap_mixedDual, ZLattice.covolume_dual,
    ZLattice.covolume_comap _ _ _ he]

/-! ### Poisson summation -/

open scoped Classical in
/-- *Poisson summation over a full lattice of the mixed space*: for a Schwartz function {lean}`f`
and {lean}`v` in the mixed space,
$`\sum_{\ell \in L} f(v + \ell) = \operatorname{covolume}(L)^{-1} \sum_{m \in L^\vee} \operatorname{mixedFourier}(K, f)(m) \exp(2\pi i \langle v, m\rangle)`,
with $`L^\vee = \operatorname{mixedDual}(K, L)` and
$`\langle v, m\rangle = \operatorname{mixedInner}(K, v, m)`. It is
{name}`SchwartzMap.tsum_eq_tsum_dual_fourier` in Mathlib's Euclidean model, read back through
{name}`mixedFourier_toMixed` and {name}`euclidean.volumePreserving_toMixed`. -/
theorem tsum_eq_tsum_mixedDual_mixedFourier (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (f : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    ∑' ℓ : L, f (v + ℓ) = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' m : mixedDual K L,
        mixedFourier K f m * cexp (2 * π * I * mixedInner K v m) := by
  let e := euclidean.toMixed K
  let L' := ZLattice.comap ℝ L e.toLinearMap
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  -- `e` identifies `L'` with `L`, and the dual of `L'` with `mixedDual K L`.
  let eL : L' ≃ L := e.toEquiv.subtypeEquiv fun x ↦ ZLattice.mem_comap ℝ L e.toLinearMap
  let eD : ZLattice.dual L' ≃ mixedDual K L :=
    e.toEquiv.subtypeEquiv fun m ↦ by
      rw [← comap_mixedDual]
      exact ZLattice.mem_comap ℝ _ e.toLinearMap
  have hcov : ZLattice.covolume L' = ZLattice.covolume L :=
    ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K)
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier g L' (e.symm v)
  rw [hcov] at h
  rw [← eL.tsum_eq, ← eD.tsum_eq]
  convert h using 3 with ℓ m
  · simp [eL, g, e, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv]
  · ext m
    simp only [eD, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [mixedFourier_toMixed, ← mixedInner_toMixed, e.apply_symm_apply]
    simp [g, e, Function.comp_def]

open scoped Classical in
/-- *Poisson summation over an ideal lattice*: the lattice $`\sigma(I)` of a fractional ideal
{name}`I` in the mixed space, at $`v = 0`. Its covolume {lean}`ZLattice.covolume (idealLattice K I)`
is $`N(I) \cdot 2^{-r_2} \cdot \sqrt{|d_K|}` by Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.Discriminant.Basic")}`NumberField.mixedEmbedding.covolume_idealLattice`.
-/
theorem tsum_idealLattice_eq_tsum_mixedDual_mixedFourier (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (f : 𝓢(mixedSpace K, ℂ)) :
    ∑' x : idealLattice K I, f x = (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ *
      ∑' m : mixedDual K (idealLattice K I), mixedFourier K f m := by
  simpa [← mixedInnerBilin_apply] using tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) f 0

end TauCeti.NumberField.mixedEmbedding
