/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.Enclosure.RootIsolation
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex embeddings of a number field pinned by isolating boxes

Let $`K` be a field over $`\mathbb{Q}` with a power basis $`\mathit{pb}`, generator $`\theta` and
minimal polynomial $`f = \operatorname{minpoly}(\mathbb{Q}, \theta)` of degree $`d`. A ring
homomorphism $`\sigma` from $`K` to $`\mathbb{C}` is determined by the root $`\sigma \theta` of
$`f`, so an archimedean embedding of $`K` is recorded exactly by a rational rectangle $`R \times I`
of $`\mathbb{C}` containing exactly one complex root $`z` of $`f`
({forward}`TauCeti.ComplexEmbeddingDatum` for $`\mathit{pb}` (pb)). Its embedding $`\sigma_c` is
{name}`PowerBasis.lift` applied to pb and $`z`, the unique embedding with $`\sigma_c \theta = z`; it
is also the only embedding sending $`\theta` into the rectangle. No numerical root is ever asserted
to be exact: the proof that the rectangle contains exactly one root is part of the datum.

For $`\alpha \in K` with power-basis coordinates $`(a_0, \ldots, a_{d-1})`,
$`\sigma_c \alpha = \Sigma_j a_j z^j`. If the rectangle lies in the square with rational center
$`w = w_1 + w_2 i` and half-width $`r`, and $`M = |w_1| + |w_2| + 2r`, then $`|z - w| \le 2r` and
$`|z|, |w| \le M`, so

$`|\sigma_c \alpha - \Sigma_j a_j w^j| \le 2r \cdot \Sigma_j j\cdot|a_j|\cdot M^{j-1}`.

The approximation $`\Sigma_j a_j w^j` lies in $`\mathbb{Q}(i)`, realised as
{lean}`QuadraticAlgebra ℚ (-1) 0`, so this gives a rational box enclosing $`\sigma_c \alpha`
({forward}`TauCeti.ComplexEmbeddingDatum.enclosure`). Bisecting the rectangle
({forward}`TauCeti.ComplexEmbeddingDatum.refine`) keeps the root and the embedding and makes the
enclosure of $`\sigma_c \alpha` as precise as desired. If the box of any
{forward_lean (ns := TauCeti.ComplexEmbeddingDatum)}`ComplexEnclosure` of $`\sigma_c \alpha`
excludes zero, then $`\alpha \ne 0`
({forward}`TauCeti.ComplexEmbeddingDatum.ne_zero_of_zero_notMem_box`).

Every embedding from $`K` to $`\mathbb{C}` has a datum, and a family of at least $`[K : \mathbb{Q}]`
data with pairwise disjoint rectangles lists every embedding of $`K`. A rectangle whose imaginary
side is symmetric about $`0` pins a real embedding, and two data define the same infinite place
exactly when their roots are equal or complex conjugate.

## Main definitions

* {forward}`TauCeti.ComplexEmbeddingDatum` for $`\mathit{pb}` (pb): rational intervals $`R` and $`I`
  such that exactly one complex root of $`\operatorname{minpoly}(\mathbb{Q}, \theta)` lies in the
  rectangle $`R \times I`.
* {forward}`TauCeti.ComplexEmbeddingDatum.root`, {forward}`TauCeti.ComplexEmbeddingDatum.embedding`:
  the root in the rectangle and the embedding {name}`PowerBasis.lift` applied to pb and the root, a
  ring homomorphism from $`K` to $`\mathbb{C}`.
* {forward}`TauCeti.ComplexEmbeddingDatum.toRootIsolation`,
  {forward}`TauCeti.ComplexEmbeddingDatum.ofRootIsolation`: a datum is a root isolation of $`\theta`
  by its minimal polynomial and a rectangle, and every root isolation of $`\theta` by a rectangle is
  a datum.
* {forward}`TauCeti.ComplexEmbeddingDatum.reEnclosure`,
  {forward}`TauCeti.ComplexEmbeddingDatum.imEnclosure`: the sides of the rectangle as real
  enclosures of the real and imaginary parts of $`\sigma_c \theta`.
* {forward}`TauCeti.ComplexEmbeddingDatum.reEnclosureOfIsReal`: for a real embedding $`\sigma_c`,
  the real side of the rectangle as a real enclosure of $`\sigma_c \theta` in $`\mathbb{R}`.
* {forward}`TauCeti.ComplexEmbeddingDatum.refine` applied to $`c` and $`k`: the datum whose
  rectangle is bisected $`k` times.
* {forward}`TauCeti.ComplexEmbeddingDatum.approx`,
  {forward}`TauCeti.ComplexEmbeddingDatum.errorBound`,
  {forward}`TauCeti.ComplexEmbeddingDatum.enclosure`: the approximation
  $`\Sigma_j a_j w^j \in \mathbb{Q}(i)` of $`\sigma_c \alpha` at the center $`w` of the rectangle,
  its rational error bound $`\rho`, and the complex enclosure of $`\sigma_c \alpha` with center
  $`\Sigma_j a_j w^j` and half-widths $`\rho`.

## Main results

* {forward}`TauCeti.ComplexEmbeddingDatum.eq_embedding_iff`: an embedding $`\sigma` from $`K` to
  $`\mathbb{C}` is $`\sigma_c` exactly when $`\sigma` applied to the generator
  {name}`PowerBasis.gen` of $`\mathit{pb}` lies in the rectangle.
* {forward}`TauCeti.ComplexEmbeddingDatum.exists_embedding_eq`: every embedding from $`K` to
  $`\mathbb{C}` has a datum.
* {forward}`TauCeti.ComplexEmbeddingDatum.exists_embedding_eq_of_pairwise_disjoint`: at least
  $`[K : \mathbb{Q}]` data with pairwise disjoint rectangles list every embedding of $`K`.
* {forward}`TauCeti.ComplexEmbeddingDatum.isReal_embedding`: a rectangle $`R \times [-b, b]` pins a
  real embedding.
* {forward}`TauCeti.ComplexEmbeddingDatum.mk_embedding_eq_mk_embedding_iff`: two data define the
  same infinite place exactly when their roots are equal or complex conjugate.
* {forward}`TauCeti.ComplexEmbeddingDatum.embedding_apply`: $`\sigma_c \alpha = \Sigma_j a_j z^j`.
* {forward}`TauCeti.ComplexEmbeddingDatum.exists_refine_length_le`: for every $`n` a refinement
  pinning the same embedding has both sides of width at most $`2^{-n}`.
* {forward}`TauCeti.ComplexEmbeddingDatum.norm_embedding_sub_sum_le`: the error bound
  $`|\sigma_c \alpha - \Sigma_j a_j w^j| \le 2r \cdot \Sigma_j j\cdot|a_j|\cdot M^{j-1}` for every
  rational square containing the rectangle.
* {forward}`TauCeti.ComplexEmbeddingDatum.width_enclosure`,
  {forward}`TauCeti.ComplexEmbeddingDatum.exists_hasPrecision_enclosure_refine`: the enclosure of
  $`\sigma_c \alpha` has width $`2\rho`, and the enclosure computed from a refined datum reaches
  every absolute precision.

The examples at the end check the datum $`[1, 2] \times [0, 0]` of the real embedding of
$`\mathbb{Q}(\sqrt{2})` sending $`\theta` to $`\sqrt{2}`.

## References

* J. R. Doyle, D. Krumm, _Computing algebraic numbers of bounded height_, arXiv:1111.4963, §4.1.
* B. M. M. de Weger, _Algorithms for Diophantine equations_, CWI Tract 65, 1989, §2.5, printed
  pp. 32–33.
* N. Tzanakis, B. M. M. de Weger, _On the practical solution of the Thue equation_, J. Number
  Theory 31 (1989), §II.1, printed pp. 102–103.
-/

public section

open Polynomial Complex NumberField Module ComplexConjugate

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- An _archimedean embedding datum_ for a power basis {lean}`pb` of {lean}`K` over $`\mathbb{Q}`:
closed rational intervals {name}`re` and {name}`im` such that exactly one complex root of
{lean}`minpoly ℚ pb.gen` lies in the rectangle
$`\{w : \operatorname{Re} w \in \mathit{re}, \operatorname{Im} w \in \mathit{im}\}`. It pins down
the embedding of {lean}`K` into $`\mathbb{C}` sending {lean}`pb.gen` to that root
({forward}`TauCeti.ComplexEmbeddingDatum.embedding`). -/
@[ext]
structure ComplexEmbeddingDatum (pb : PowerBasis ℚ K) where
  /-- The interval containing the real part of the root. -/
  re : NonemptyInterval ℚ
  /-- The interval containing the imaginary part of the root. -/
  im : NonemptyInterval ℚ
  /-- Exactly one complex root of the minimal polynomial of {lean}`pb.gen` lies in the rectangle. -/
  existsUnique_root : ∃! w : ℂ, w ∈ (RationalRegion.box re im).toSet ∧
    aeval w (minpoly ℚ pb.gen) = 0

namespace ComplexEmbeddingDatum

variable {pb : PowerBasis ℚ K} (c c' : ComplexEmbeddingDatum pb)

/-- The rectangle
$`\{w : \operatorname{Re} w \in \mathit{re}, \operatorname{Im} w \in \mathit{im}\}` of a datum, as
the rational region {lean}`RationalRegion.box c.re c.im`; membership is
{name}`RationalRegion.mem_toSet_box`. -/
noncomputable def box : Set ℂ :=
  (RationalRegion.box c.re c.im).toSet

/-- Combined with {name}`RationalRegion.mem_toSet_box`, this characterizes membership in the
rectangle by the endpoint bounds on the real and imaginary parts. -/
theorem box_def : c.box = (RationalRegion.box c.re c.im).toSet :=
  (rfl)

/-- The unique complex root of {lean}`minpoly ℚ pb.gen` in the rectangle of the datum. -/
noncomputable def root : ℂ :=
  c.existsUnique_root.exists.choose

/-- The root of a datum lies in its rectangle {lean}`c.box`. -/
theorem root_mem_box : c.root ∈ c.box :=
  c.existsUnique_root.exists.choose_spec.1

/-- The root of a datum is a root of the minimal polynomial {lean}`minpoly ℚ pb.gen`. -/
@[simp]
theorem aeval_root : aeval c.root (minpoly ℚ pb.gen) = 0 :=
  c.existsUnique_root.exists.choose_spec.2

/-- Every complex root of {lean}`minpoly ℚ pb.gen` in the rectangle is the root of the datum. -/
theorem eq_root_of_mem_box {w : ℂ} (hw : w ∈ c.box) (h : aeval w (minpoly ℚ pb.gen) = 0) :
    w = c.root :=
  c.existsUnique_root.unique ⟨hw, h⟩ ⟨c.root_mem_box, c.aeval_root⟩

/-- The embedding $`\sigma_c`, that is {name}`PowerBasis.lift` applied to {lean}`pb` and the root, a
ring homomorphism from $`K` to $`\mathbb{C}`, pinned by a datum: the unique ring homomorphism
sending {lean}`pb.gen` to the root of the datum. -/
noncomputable def embedding : K →+* ℂ :=
  (pb.lift c.root c.aeval_root).toRingHom

/-- The embedding of a datum sends the power-basis generator {lean}`pb.gen` to the root of the
datum. -/
@[simp]
theorem embedding_gen : c.embedding pb.gen = c.root :=
  pb.lift_gen _ _

/-- The embedding of a datum is the only one sending {lean}`pb.gen` into its rectangle. -/
theorem eq_embedding_iff {σ : K →+* ℂ} : σ = c.embedding ↔ σ pb.gen ∈ c.box := by
  refine ⟨fun h => h ▸ c.embedding_gen ▸ c.root_mem_box,
    fun h => (RingHom.equivRatAlgHom K ℂ).injective (pb.algHom_ext ?_)⟩
  simpa using c.eq_root_of_mem_box h (minpoly.aeval_algHom (f := σ.toRatAlgHom) (x := pb.gen))

/-- Two data define the same embedding exactly when they have the same root. -/
theorem embedding_eq_embedding_iff : c.embedding = c'.embedding ↔ c.root = c'.root :=
  ⟨fun h => by rw [← embedding_gen, h, embedding_gen],
    fun h => (RingHom.equivRatAlgHom K ℂ).injective (pb.algHom_ext (by simp [h]))⟩

/-- The image of {lean}`α` under the embedding of a datum, in terms of the power-basis coordinates
$`a_j` of {lean}`α` and the root $`z` of the datum: $`\sigma_c \alpha = \Sigma_j a_j z^j`. -/
theorem embedding_apply (α : K) :
    c.embedding α = ∑ j : Fin pb.dim, (pb.basis.repr α j : ℂ) * c.root ^ (j : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr α]
  simp [embedding, PowerBasis.coe_basis, Rat.smul_def]

/-- A datum is a root isolation of {lean}`pb.gen`, with respect to its own embedding, by the minimal
polynomial of {lean}`pb.gen` and the rectangle of the datum. -/
noncomputable def toRootIsolation : RootIsolation c.embedding pb.gen where
  poly := minpoly ℚ pb.gen
  squarefree_poly := (minpoly.irreducible pb.isIntegral_gen).squarefree
  aeval_poly := minpoly.aeval ℚ pb.gen
  region := .box c.re c.im
  mem_region := by
    rw [embedding_gen]
    exact c.root_mem_box
  eq_of_mem_region w hw h := by
    rw [embedding_gen]
    exact c.eq_root_of_mem_box hw h

@[simp]
theorem toRootIsolation_poly : c.toRootIsolation.poly = minpoly ℚ pb.gen :=
  (rfl)

@[simp]
theorem toRootIsolation_region : c.toRootIsolation.region = .box c.re c.im :=
  (rfl)

/-- The real enclosure of the real part of {lean}`c.embedding pb.gen` by the real side {lean}`c.re`
of the rectangle, the real part of {name}`RootIsolation.toComplexEnclosureOfBox`. For a real datum
({forward}`TauCeti.ComplexEmbeddingDatum.isReal_embedding`) it encloses $`\sigma_c` applied to the
generator {name}`PowerBasis.gen` of $`\mathit{pb}` itself. -/
noncomputable def reEnclosure : RealEnclosure (c.embedding pb.gen).re :=
  (c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).re

@[simp]
theorem reEnclosure_interval : c.reEnclosure.interval = c.re :=
  c.toRootIsolation.toComplexEnclosureOfBox_re_interval _

/-- The real enclosure of the imaginary part of {lean}`c.embedding pb.gen` by the imaginary side
{lean}`c.im` of the rectangle, the imaginary part of
{name}`RootIsolation.toComplexEnclosureOfBox`. -/
noncomputable def imEnclosure : RealEnclosure (c.embedding pb.gen).im :=
  (c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).im

@[simp]
theorem imEnclosure_interval : c.imEnclosure.interval = c.im :=
  c.toRootIsolation.toComplexEnclosureOfBox_im_interval _

/-- For a datum whose embedding $`\sigma_c` is real
({forward}`TauCeti.ComplexEmbeddingDatum.isReal_embedding`), the real side {lean}`c.re` of the
rectangle as a real enclosure of $`\sigma` applied to {lean}`pb.gen`, where $`\sigma`, a ring
homomorphism from $`K` to $`\mathbb{R}`, is the real embedding underlying $`\sigma_c`. -/
def reEnclosureOfIsReal (h : ComplexEmbedding.IsReal c.embedding) :
    RealEnclosure (h.embedding pb.gen) where
  interval := c.re
  fst_le := by
    simpa only [reEnclosure_interval, ← h.coe_embedding_apply, ofReal_re] using
      c.reEnclosure.fst_le
  le_snd := by
    simpa only [reEnclosure_interval, ← h.coe_embedding_apply, ofReal_re] using
      c.reEnclosure.le_snd

@[simp]
theorem reEnclosureOfIsReal_interval (h : ComplexEmbedding.IsReal c.embedding) :
    (c.reEnclosureOfIsReal h).interval = c.re :=
  (rfl)

/-- The datum given by a root isolation of {lean}`pb.gen` (by any squarefree polynomial) whose
region is a rectangle $`R \times J`. Its embedding is the embedding of the isolation
({forward}`TauCeti.ComplexEmbeddingDatum.embedding_ofRootIsolation`). -/
def ofRootIsolation {σ : K →+* ℂ} (D : RootIsolation σ pb.gen) {R J : NonemptyInterval ℚ}
    (h : D.region = .box R J) : ComplexEmbeddingDatum pb where
  re := R
  im := J
  existsUnique_root := by
    refine ⟨σ pb.gen, ⟨?_, minpoly.aeval_algHom (f := σ.toRatAlgHom) (x := pb.gen)⟩,
      fun w hw => D.eq_of_mem_region w ?_ ?_⟩
    · exact h ▸ D.mem_region
    · exact h ▸ hw.1
    · exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ pb.gen D.aeval_poly) hw.2

@[simp]
theorem ofRootIsolation_re {σ : K →+* ℂ} (D : RootIsolation σ pb.gen) {R J : NonemptyInterval ℚ}
    (h : D.region = .box R J) : (ofRootIsolation D h).re = R :=
  (rfl)

@[simp]
theorem ofRootIsolation_im {σ : K →+* ℂ} (D : RootIsolation σ pb.gen) {R J : NonemptyInterval ℚ}
    (h : D.region = .box R J) : (ofRootIsolation D h).im = J :=
  (rfl)

@[simp]
theorem embedding_ofRootIsolation {σ : K →+* ℂ} (D : RootIsolation σ pb.gen)
    {R J : NonemptyInterval ℚ} (h : D.region = .box R J) :
    (ofRootIsolation D h).embedding = σ :=
  ((ofRootIsolation D h).eq_embedding_iff.mpr (by
    rw [box_def]
    exact h ▸ D.mem_region)).symm

@[simp]
theorem ofRootIsolation_toRootIsolation :
    ofRootIsolation c.toRootIsolation c.toRootIsolation_region = c :=
  (rfl)

variable (pb) in
/-- Every embedding of {lean}`K` into $`\mathbb{C}` is pinned by a datum. -/
theorem exists_embedding_eq (σ : K →+* ℂ) : ∃ c : ComplexEmbeddingDatum pb, c.embedding = σ := by
  obtain ⟨R, J, D, -, hD, -⟩ := RootIsolation.exists_box (σ := σ)
    (minpoly.irreducible pb.isIntegral_gen).squarefree (minpoly.aeval ℚ pb.gen) Filter.univ_mem
  exact ⟨ofRootIsolation D hD, embedding_ofRootIsolation D hD⟩

/-- *Completeness of a list of data.* A family of at least $`[K : \mathbb{Q}]` data with pairwise
disjoint rectangles contains every embedding of {lean}`K` into $`\mathbb{C}`. -/
theorem exists_embedding_eq_of_pairwise_disjoint {ι : Type*} [Fintype ι]
    (c : ι → ComplexEmbeddingDatum pb) (hcard : finrank ℚ K ≤ Fintype.card ι)
    (hc : Pairwise fun i j => Disjoint (c i).box (c j).box) (σ : K →+* ℂ) :
    ∃ i, (c i).embedding = σ := by
  have hinj : Function.Injective fun i => RingHom.equivRatAlgHom K ℂ (c i).embedding := by
    intro i j h
    by_contra hij
    have hroot :=
      ((c i).embedding_eq_embedding_iff (c j)).mp ((RingHom.equivRatAlgHom K ℂ).injective h)
    exact Set.disjoint_left.mp (hc hij) (c i).root_mem_box (hroot ▸ (c j).root_mem_box)
  -- There are `[K : ℚ]` embeddings `K →ₐ[ℚ] ℂ`, as `ℂ` is algebraically closed.
  have : FiniteDimensional ℚ K := pb.finite
  obtain ⟨i, hi⟩ := (hinj.bijective_of_nat_card_le (by
    rwa [Nat.card_eq_fintype_card, AlgHom.card, Nat.card_eq_fintype_card])).surjective
      (RingHom.equivRatAlgHom K ℂ σ)
  exact ⟨i, (RingHom.equivRatAlgHom K ℂ).injective hi⟩

/-- *Real embeddings.* If the imaginary side of the rectangle is symmetric about $`0`, that is
$`\operatorname{im} = [-b, b]`, then the embedding of the datum is real. -/
theorem isReal_embedding (h : c.im.fst = -c.im.snd) : ComplexEmbedding.IsReal c.embedding := by
  have hconj : conj c.root = c.root := by
    refine c.eq_root_of_mem_box ?_ ?_
    · have hmem := RationalRegion.mem_toSet_box.mp c.root_mem_box
      refine RationalRegion.mem_toSet_box.mpr ⟨by simpa using hmem.1, ?_⟩
      simp only [conj_im, Set.mem_Icc, h, Rat.cast_neg] at hmem ⊢
      constructor <;> linarith [hmem.2.1, hmem.2.2]
    · simpa using aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom c.root (minpoly ℚ pb.gen)
  exact ComplexEmbedding.isReal_iff.mpr
    ((RingHom.equivRatAlgHom K ℂ).injective (pb.algHom_ext (by simpa using hconj)))

/-- Two data define the same infinite place exactly when their roots are equal or complex
conjugate. -/
theorem mk_embedding_eq_mk_embedding_iff :
    InfinitePlace.mk c.embedding = InfinitePlace.mk c'.embedding ↔
      c.root = c'.root ∨ conj c.root = c'.root := by
  rw [InfinitePlace.mk_eq_iff, embedding_eq_embedding_iff]
  refine or_congr_right ⟨fun h => ?_,
    fun h => (RingHom.equivRatAlgHom K ℂ).injective (pb.algHom_ext (by simpa using h))⟩
  simpa using congr($h pb.gen)

/-- *Error bound.* If the rectangle of the datum lies in the square with rational center
$`w = w_1 + w_2 i` and half-width {lean}`r`, then for $`\alpha \in K` with power-basis coordinates
$`a_j`, $`|\sigma_c \alpha - \Sigma_j a_j w^j| \le 2r \cdot \Sigma_j j\cdot|a_j|\cdot M^{j-1}` with
$`M = |w_1| + |w_2| + 2r`. -/
theorem norm_embedding_sub_sum_le (α : K) {w₁ w₂ r : ℚ} (h₁ : w₁ - r ≤ c.re.fst)
    (h₂ : c.re.snd ≤ w₁ + r) (h₃ : w₂ - r ≤ c.im.fst) (h₄ : c.im.snd ≤ w₂ + r) :
    ‖c.embedding α - ∑ j : Fin pb.dim, (pb.basis.repr α j : ℂ) * (w₁ + w₂ * I) ^ (j : ℕ)‖ ≤
      ((2 * r * ∑ j : Fin pb.dim,
        (j : ℚ) * |pb.basis.repr α j| * (|w₁| + |w₂| + 2 * r) ^ ((j : ℕ) - 1) : ℚ) : ℝ) := by
  set w : ℂ := w₁ + w₂ * I
  set M : ℝ := |(w₁ : ℝ)| + |(w₂ : ℝ)| + 2 * r
  have hmem := RationalRegion.mem_toSet_box.mp c.root_mem_box
  have h₁' : (w₁ - r : ℝ) ≤ c.re.fst := by exact_mod_cast h₁
  have h₂' : (c.re.snd : ℝ) ≤ w₁ + r := by exact_mod_cast h₂
  have h₃' : (w₂ - r : ℝ) ≤ c.im.fst := by exact_mod_cast h₃
  have h₄' : (c.im.snd : ℝ) ≤ w₂ + r := by exact_mod_cast h₄
  have hre : |c.root.re - w₁| ≤ r :=
    abs_sub_le_iff.mpr ⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩
  have him : |c.root.im - w₂| ≤ r :=
    abs_sub_le_iff.mpr ⟨by linarith [hmem.2.2], by linarith [hmem.2.1]⟩
  have hdist : ‖c.root - w‖ ≤ 2 * r := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [w, sub_re, sub_im, add_re, add_im, mul_re, mul_im, I_re, I_im, ratCast_re,
      ratCast_im]
    simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linarith
  have hw : ‖w‖ ≤ |(w₁ : ℝ)| + |(w₂ : ℝ)| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_ratCast]
  have hr : (0 : ℝ) ≤ r := by linarith [abs_nonneg (c.root.re - w₁)]
  have hwM : ‖w‖ ≤ M := by simp only [M]; linarith
  have hzM : ‖c.root‖ ≤ M := by
    calc ‖c.root‖ ≤ ‖w‖ + ‖c.root - w‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ M := by simp only [M]; linarith
  rw [embedding_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, norm_mul, norm_ratCast]
  calc |(pb.basis.repr α j : ℝ)| * ‖c.root ^ (j : ℕ) - w ^ (j : ℕ)‖
      ≤ |(pb.basis.repr α j : ℝ)| * ((j : ℕ) * M ^ ((j : ℕ) - 1) * (2 * r)) := by
        gcongr
        exact (norm_pow_sub_pow_le hzM hwM _).trans (by gcongr)
    _ = _ := by simp only [M]; ring

/-! ### Refinement -/

/-- The datum whose rectangle is the rectangle of {lean}`c` with both sides bisected {lean}`k`
times, keeping each time the half containing the root. It has the same root and embedding
({forward}`TauCeti.ComplexEmbeddingDatum.embedding_refine`), its rectangle lies in the rectangle of
{lean}`c`, and its sides have $`2^{-k}` times the widths of the sides of {lean}`c`. -/
noncomputable def refine (k : ℕ) : ComplexEmbeddingDatum pb :=
  ofRootIsolation (c.toRootIsolation.refineBox c.toRootIsolation_region k)
    (RootIsolation.refineBox_region _ _ _)

private theorem refine_re (k : ℕ) : (c.refine k).re =
    ((c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).re.refine k).interval :=
  (rfl)

private theorem refine_im (k : ℕ) : (c.refine k).im =
    ((c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).im.refine k).interval :=
  (rfl)

@[simp]
theorem embedding_refine (k : ℕ) : (c.refine k).embedding = c.embedding :=
  embedding_ofRootIsolation _ _

@[simp]
theorem root_refine (k : ℕ) : (c.refine k).root = c.root := by
  rw [← embedding_gen, embedding_refine, embedding_gen]

theorem refine_re_le (k : ℕ) : (c.refine k).re ≤ c.re := by
  simpa [refine_re] using
    (c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).re.refine_interval_le k

theorem refine_im_le (k : ℕ) : (c.refine k).im ≤ c.im := by
  simpa [refine_im] using
    (c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region).im.refine_interval_le k

@[simp]
theorem length_refine_re (k : ℕ) : (c.refine k).re.length = c.re.length / 2 ^ k := by
  simp [refine_re]

@[simp]
theorem length_refine_im (k : ℕ) : (c.refine k).im.length = c.im.length / 2 ^ k := by
  simp [refine_im]

/-- *Refinements of every precision.* For every {lean}`n` some refinement of the datum, which pins
the same embedding, has both sides of width at most $`2^{-n}`. -/
theorem exists_refine_length_le (n : ℕ) :
    ∃ k, (c.refine k).embedding = c.embedding ∧ (c.refine k).re.length ≤ (2 ^ n)⁻¹ ∧
      (c.refine k).im.length ≤ (2 ^ n)⁻¹ := by
  obtain ⟨k, hk⟩ := ComplexEnclosure.exists_hasPrecision_refine
    (c.toRootIsolation.toComplexEnclosureOfBox c.toRootIsolation_region) n
  rw [ComplexEnclosure.hasPrecision_iff, RealEnclosure.hasPrecision_iff,
    RealEnclosure.hasPrecision_iff, ComplexEnclosure.refine_re, ComplexEnclosure.refine_im,
    ← refine_re, ← refine_im] at hk
  exact ⟨k, c.embedding_refine k, hk.1, hk.2⟩

/-! ### Enclosures of the embedded values -/

/-- The center of the rectangle of a datum, as an element $`w_1 + w_2 i` of $`\mathbb{Q}(i)`. -/
def center : QuadraticAlgebra ℚ (-1) 0 :=
  ⟨(c.re.fst + c.re.snd) / 2, (c.im.fst + c.im.snd) / 2⟩

@[simp]
theorem re_center : c.center.re = (c.re.fst + c.re.snd) / 2 :=
  (rfl)

@[simp]
theorem im_center : c.center.im = (c.im.fst + c.im.snd) / 2 :=
  (rfl)

/-- Half the larger side of the rectangle of a datum: the rectangle lies in the square with
center {lean}`c.center` and this half-width. -/
def radius : ℚ :=
  max c.re.length c.im.length / 2

/-- The radius of a datum is half the larger of the widths of the two sides of its rectangle. -/
theorem radius_def : c.radius = max c.re.length c.im.length / 2 :=
  (rfl)

theorem radius_nonneg : 0 ≤ c.radius :=
  div_nonneg (le_max_of_le_left c.re.length_nonneg) zero_le_two

@[simp]
theorem radius_refine (k : ℕ) : (c.refine k).radius = c.radius / 2 ^ k := by
  rw [radius_def, radius_def, length_refine_re, length_refine_im, max_div_div_right (by positivity)]
  ring

/-- The approximation $`\Sigma_j a_j w^j \in \mathbb{Q}(i)` of $`\sigma_c \alpha`, where $`a_j` are
the power-basis coordinates of {lean}`α` and $`w` is the center of the rectangle. -/
def approx (α : K) : QuadraticAlgebra ℚ (-1) 0 :=
  ∑ j : Fin pb.dim, pb.basis.repr α j • c.center ^ (j : ℕ)

/-- The rational error bound $`\rho = 2r \cdot \Sigma_j j\cdot|a_j|\cdot M^{j-1}` of the
approximation of $`\sigma_c \alpha`, where $`r` is the radius of the datum, $`w_1 + w_2 i` its
center and $`M = |w_1| + |w_2| + 2r`. -/
def errorBound (α : K) : ℚ :=
  2 * c.radius * ∑ j : Fin pb.dim, (j : ℚ) * |pb.basis.repr α j| *
    (|c.center.re| + |c.center.im| + 2 * c.radius) ^ ((j : ℕ) - 1)

/-- The approximation of $`\sigma_c \alpha` is $`\Sigma_j a_j w^j`, computed in $`\mathbb{Q}(i)`
from the power-basis coordinates $`a_j` of {lean}`α` and the center $`w` of the rectangle. -/
theorem approx_def (α : K) :
    c.approx α = ∑ j : Fin pb.dim, pb.basis.repr α j • c.center ^ (j : ℕ) :=
  (rfl)

/-- The error bound is $`2r \cdot \Sigma_j j\cdot|a_j|\cdot M^{j-1}` with $`r` the radius,
$`w_1 + w_2 i` the center and $`M = |w_1| + |w_2| + 2r`; every term is a rational computed from the
datum and {lean}`α`. -/
theorem errorBound_def (α : K) :
    c.errorBound α = 2 * c.radius * ∑ j : Fin pb.dim, (j : ℚ) * |pb.basis.repr α j| *
      (|c.center.re| + |c.center.im| + 2 * c.radius) ^ ((j : ℕ) - 1) :=
  (rfl)

/-- The approximation of $`\sigma_c \alpha`, viewed in $`\mathbb{C}`, is $`\Sigma_j a_j w^j` for the
center $`w` of the rectangle. -/
theorem approx_re_add_im (α : K) :
    ((c.approx α).re : ℂ) + (c.approx α).im * I =
      ∑ j : Fin pb.dim, (pb.basis.repr α j : ℂ) * (c.center.re + c.center.im * I) ^ (j : ℕ) := by
  let ι : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨I, by simp⟩
  have hι (x : QuadraticAlgebra ℚ (-1) 0) : ι x = x.re + x.im * I := by
    simp [ι, Algebra.smul_def]
  rw [← hι, approx_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_pow, hι, Rat.smul_def]

/-- The approximation of $`\sigma_c \alpha` is within the error bound of $`\sigma_c \alpha`. -/
theorem norm_embedding_sub_approx_le (α : K) :
    ‖c.embedding α - ((c.approx α).re + (c.approx α).im * I)‖ ≤ c.errorBound α := by
  have hRr : c.re.length / 2 ≤ c.radius := by rw [radius_def]; gcongr; exact le_max_left _ _
  have hIr : c.im.length / 2 ≤ c.radius := by rw [radius_def]; gcongr; exact le_max_right _ _
  rw [NonemptyInterval.length] at hRr hIr
  rw [approx_re_add_im]
  exact c.norm_embedding_sub_sum_le α (by simp only [re_center]; linarith)
    (by simp only [re_center]; linarith) (by simp only [im_center]; linarith)
    (by simp only [im_center]; linarith)

/-- The complex enclosure of $`\sigma_c \alpha` with center the approximation $`\Sigma_j a_j w^j`
and half-widths the error bound $`\rho`: its intervals are
$`[\operatorname{Re} - \rho, \operatorname{Re} + \rho]` and
$`[\operatorname{Im} - \rho, \operatorname{Im} + \rho]`. -/
noncomputable def enclosure (α : K) : ComplexEnclosure (c.embedding α) where
  re := .ofAbsSubLe <| by
    simpa using (abs_re_le_norm _).trans (c.norm_embedding_sub_approx_le α)
  im := .ofAbsSubLe <| by
    simpa using (abs_im_le_norm _).trans (c.norm_embedding_sub_approx_le α)

/-- If the box of an enclosure {lean}`E` of {lean}`c.embedding α` excludes zero, then {lean}`α` is
nonzero. -/
theorem ne_zero_of_zero_notMem_box {α : K} (E : ComplexEnclosure (c.embedding α))
    (h : (0 : ℂ) ∉ E.box) : α ≠ 0 :=
  (map_ne_zero c.embedding).mp (E.ne_zero_of_zero_notMem_box h)

@[simp]
theorem fst_enclosure_re_interval (α : K) :
    (c.enclosure α).re.interval.fst = (c.approx α).re - c.errorBound α :=
  RealEnclosure.fst_ofAbsSubLe_interval _

@[simp]
theorem snd_enclosure_re_interval (α : K) :
    (c.enclosure α).re.interval.snd = (c.approx α).re + c.errorBound α :=
  RealEnclosure.snd_ofAbsSubLe_interval _

@[simp]
theorem fst_enclosure_im_interval (α : K) :
    (c.enclosure α).im.interval.fst = (c.approx α).im - c.errorBound α :=
  RealEnclosure.fst_ofAbsSubLe_interval _

@[simp]
theorem snd_enclosure_im_interval (α : K) :
    (c.enclosure α).im.interval.snd = (c.approx α).im + c.errorBound α :=
  RealEnclosure.snd_ofAbsSubLe_interval _

/-- The width of the enclosure of $`\sigma_c \alpha`, the larger of the widths of its two intervals,
is twice the error bound. -/
theorem width_enclosure (α : K) : (c.enclosure α).width = 2 * c.errorBound α := by
  simp [ComplexEnclosure.width_def, NonemptyInterval.length]
  ring

/-- The error bound of a datum {lean}`c'` whose rectangle lies in the rectangle of {lean}`c` and
whose radius is at most that of {lean}`c` is at most $`2r' \cdot \Sigma_j j\cdot|a_j|\cdot B^{j-1}`,
where $`r'` is the radius of {lean}`c'` and $`B` depends only on {lean}`c`. -/
private theorem errorBound_le_of_le (α : K) (hre : c'.re ≤ c.re) (him : c'.im ≤ c.im)
    (hr : c'.radius ≤ c.radius) :
    c'.errorBound α ≤ 2 * c'.radius * ∑ j : Fin pb.dim, (j : ℚ) * |pb.basis.repr α j| *
      (|c.re.fst| + |c.re.snd| + |c.im.fst| + |c.im.snd| + 2 * c.radius) ^ ((j : ℕ) - 1) := by
  have hr' := c'.radius_nonneg
  have hM : |c'.center.re| + |c'.center.im| + 2 * c'.radius ≤
      |c.re.fst| + |c.re.snd| + |c.im.fst| + |c.im.snd| + 2 * c.radius := by
    have := c'.re.abs_fst_add_snd_div_two_le_of_le hre
    have := c'.im.abs_fst_add_snd_div_two_le_of_le him
    simp only [re_center, im_center]
    linarith
  rw [errorBound_def]
  gcongr _ * ∑ j, _ * _ * ?_ ^ _

/-- *Enclosures of every precision.* For every $`\alpha \in K` and every {lean}`n`, the enclosure of
$`\sigma_c \alpha` computed from a sufficiently fine refinement of the datum (which pins the same
embedding) has absolute precision {lean}`n`: both of its widths are at most $`2^{-n}`. -/
theorem exists_hasPrecision_enclosure_refine (α : K) (n : ℕ) :
    ∃ k, ((c.refine k).enclosure α).HasPrecision n := by
  set S := ∑ j : Fin pb.dim, (j : ℚ) * |pb.basis.repr α j| *
    (|c.re.fst| + |c.re.snd| + |c.im.fst| + |c.im.snd| + 2 * c.radius) ^ ((j : ℕ) - 1)
  obtain ⟨k, hk⟩ := exists_div_pow_lt (4 * c.radius * S) one_lt_two
    (by positivity : (0 : ℚ) < (2 ^ n)⁻¹)
  refine ⟨k, ?_⟩
  have hle := errorBound_le_of_le c (c.refine k) α (c.refine_re_le k) (c.refine_im_le k)
    (by rw [radius_refine]; exact div_le_self c.radius_nonneg (one_le_pow₀ one_le_two))
  rw [radius_refine] at hle
  rw [ComplexEnclosure.hasPrecision_iff_width_le, width_enclosure]
  calc 2 * (c.refine k).errorBound α ≤ 2 * (2 * (c.radius / 2 ^ k) * S) := by gcongr
    _ = 4 * c.radius * S / 2 ^ k := by ring
    _ ≤ _ := hk.le

/-! ### Examples

In $`\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[X]/(X^2 - 2)`, with the power basis $`1, \theta` of
{name}`AdjoinRoot`, the rectangle $`[1, 2] \times [0, 0]` contains exactly one root of $`X^2 - 2`,
namely $`\sqrt{2}`. It pins the real embedding with $`\sigma_c \theta = \sqrt{2}` and
$`\sigma_c (1 + \theta) = 1 + \sqrt{2}`. -/

section Examples

private local instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
  ⟨by simpa using Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two⟩

/-- The power basis $`1, \theta` of $`\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[X]/(X^2 - 2)`. -/
private noncomputable def pbSqrtTwo : PowerBasis ℚ (AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) :=
  AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)

private theorem minpoly_pbSqrtTwo_gen : minpoly ℚ pbSqrtTwo.gen = X ^ 2 - C 2 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C 2 two_ne_zero)

/-- The datum $`[1, 2] \times [0, 0]` of $`\sqrt{2}` for the power basis of $`\mathbb{Q}(\sqrt{2})`.
-/
private noncomputable def sqrtTwoDatum : ComplexEmbeddingDatum pbSqrtTwo where
  re := ⟨(1, 2), by norm_num⟩
  im := NonemptyInterval.pure 0
  existsUnique_root := by
    simp only [minpoly_pbSqrtTwo_gen, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero,
      RationalRegion.mem_toSet_box]
    refine ⟨(√2 : ℝ), ⟨⟨?_, by simp [NonemptyInterval.pure]⟩, ?_⟩, fun w ⟨⟨hre, him⟩, h⟩ => ?_⟩
    · simp
    · rw [← ofReal_pow, Real.sq_sqrt zero_le_two]
      simp
    · simp only [NonemptyInterval.pure, Set.mem_Icc, Rat.cast_zero] at him
      have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [le_antisymm him.2 him.1])
      rw [hw] at h ⊢
      have h2 : w.re ^ 2 = 2 := by exact_mod_cast (by simpa using h : ((w.re : ℂ) ^ 2 = 2))
      have h0 : 0 ≤ w.re := le_trans (by norm_num) hre.1
      rw [← Real.sqrt_sq h0, h2]

example : sqrtTwoDatum.embedding pbSqrtTwo.gen = (√2 : ℝ) ∧
    sqrtTwoDatum.embedding (1 + pbSqrtTwo.gen) = 1 + (√2 : ℝ) ∧
    ComplexEmbedding.IsReal sqrtTwoDatum.embedding := by
  have hroot : sqrtTwoDatum.root = (√2 : ℝ) := by
    refine (sqrtTwoDatum.eq_root_of_mem_box ?_ ?_).symm
    · exact RationalRegion.mem_toSet_box.mpr ⟨by simp [sqrtTwoDatum],
        by simp [sqrtTwoDatum, NonemptyInterval.pure]⟩
    · simp [minpoly_pbSqrtTwo_gen, ← ofReal_pow]
  refine ⟨by rw [embedding_gen, hroot], by rw [map_add, map_one, embedding_gen, hroot], ?_⟩
  exact sqrtTwoDatum.isReal_embedding (by simp [sqrtTwoDatum, NonemptyInterval.pure])

end Examples

end ComplexEmbeddingDatum

end TauCeti
