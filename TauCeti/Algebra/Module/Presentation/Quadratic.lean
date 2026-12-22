/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.RingTheory.Ideal.RegularPrincipal
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic presentations

Let $`R` be a commutative ring. A _quadratic presentation_ of an $`R`-module $`N` is a presentation
with as many relations as generators: a square matrix $`\varphi` of size $`m \ge 1` and a surjection
$`\pi : R^m \to N` whose kernel is the image of $`\varphi : R^m \to R^m`, so that
$`N \cong \operatorname{coker}(\varphi)`. The size $`m \ge 1` is part of the data: the zero module
is presented by $`R \to(1) R`, not by the empty matrix.

The zeroth Fitting ideal of a quadratically presented module is computed by a single determinant,
$`\operatorname{Fitt}_0(N) = (\det \varphi)`, so it is principal. Dasgupta and Kakde state their
Fitting-ideal comparisons for quadratically presented modules over the coefficient orders of the
Brumer–Stark conjecture. Base change preserves quadratic presentations, with the relation matrix
mapped entrywise. A quotient $`R / I` is quadratically presented exactly when $`I` is principal,
since its zeroth Fitting ideal is $`I`.

Over a ring with finitely many maximal ideals, a presentation $`P_1 \to P_0 \to N \to 0` by finite
flat (for instance finite projective) modules of the same constant rank is quadratic: such modules
are free (Mathlib's {name}`Module.nonempty_basis_of_flat_of_finrank_eq`), and a choice of bases
turns the presentation into a square matrix. This applies to $`\mathbb{Z}_p[G]` for a finite abelian
group $`G`, a finite algebra over the local ring $`\mathbb{Z}_p`. Over a general ring it fails: for
a non-principal ideal $`I` of a Dedekind domain, $`I \to R \to R / I \to 0` is such a presentation
of rank one, but $`R / I` is not quadratically presented.

## Main definitions

* {forward}`TauCeti.QuadraticPresentation` of $`N` over $`R` (written with $`R` and $`N`): a
  quadratic presentation of $`N`, with its size {forward}`TauCeti.QuadraticPresentation.size` of
  $`P`, at least $`1`, its relation matrix {forward}`TauCeti.QuadraticPresentation.rel` of $`P` and
  its surjection {forward}`TauCeti.QuadraticPresentation.gen` of $`P`, a map $`R^m \to N`.
* {forward}`TauCeti.IsQuadraticallyPresented` $`R`, $`N`: $`N` has a quadratic presentation.
* {forward}`TauCeti.QuadraticPresentation.ofExact`: the quadratic presentation read off an exact
  sequence $`P_1 \to P_0 \to N \to 0` from bases of $`P_0` and $`P_1` of the same size.
* {forward}`TauCeti.QuadraticPresentation.cokernel`,
  {forward}`TauCeti.QuadraticPresentation.quotientSpanSingleton`,
  {forward}`TauCeti.QuadraticPresentation.ofSubsingleton`,
  {forward}`TauCeti.QuadraticPresentation.ofBasis`: the presentations of the cokernel of a square
  matrix, of $`R / (a)`, of the zero module, and of a free module of positive finite rank with zero
  relation matrix.
* {forward}`TauCeti.QuadraticPresentation.map`, {forward}`TauCeti.QuadraticPresentation.baseChange`:
  transport along a linear equivalence and base change along an algebra $`R \to S`.
* {forward}`TauCeti.QuadraticPresentation.extension`: the presentation of an extension
  $`0 \to A \to B \to C \to 0` of quadratically presented modules by the block upper triangular
  matrix $`[[\psi, -X], [0, \varphi]]`.

## Main results

* {forward}`TauCeti.QuadraticPresentation.fittingIdeal_eq`:
  $`\operatorname{Fitt}_0(N) = (\det \varphi)`.
* {forward}`TauCeti.QuadraticPresentation.det_mem_nonZeroDivisors_of_fittingIdeal_eq_span`: if
  $`\operatorname{Fitt}_0(N) = (x)` with $`x \in \operatorname{nonZeroDivisors}(R)`, then
  $`\det \varphi \in \operatorname{nonZeroDivisors}(R)`.
* {forward}`TauCeti.QuadraticPresentation.baseChange_rel`: the base change of a presentation by
  $`\varphi` is presented by the image of $`\varphi`.
* {forward}`TauCeti.isQuadraticallyPresented_iff_exists_linearEquiv`: $`N` is quadratically
  presented iff it is isomorphic to the cokernel of a square matrix of positive size.
* {forward}`TauCeti.isQuadraticallyPresented_quotient_iff`: $`R / I` is quadratically presented iff
  $`I` is principal.
* {forward}`TauCeti.isQuadraticallyPresented_of_finite_maximalSpectrum`: over a ring with finitely
  many maximal ideals, a presentation by finite flat modules of the same constant rank yields a
  quadratic presentation.
* {forward}`TauCeti.QuadraticPresentation.det_extension_rel`,
  {forward}`TauCeti.QuadraticPresentation.exists_extension`: an extension of quadratically presented
  modules of sizes $`n` and $`m` is quadratically presented, with size $`n + m` and relation
  determinant $`\det \psi \cdot \det \varphi`.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023),
  §2.3 (quadratically presented modules and their Fitting ideals), Lemma 2.6 (extensions) and
  Remark A.7 (locally quadratic presentations over $`\mathbb{Z}_p[G]`).
-/

public section

noncomputable section

open Module

open scoped Matrix TensorProduct

namespace TauCeti

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N']
  [Module R N']

variable (R N) in
/-- A quadratic presentation $`R^m \to\varphi R^m \to\pi N \to 0` of an {lean}`R`-module {lean}`N`:
a square matrix $`\varphi` of size $`m \ge 1` and a surjection $`\pi : R^m \to N` whose kernel is
the image of $`\varphi`. -/
@[ext]
structure QuadraticPresentation where
  /-- The number $`m \ge 1` of generators, which is also the number of relations. -/
  size : ℕ
  size_pos : 0 < size
  /-- The square relation matrix $`\varphi`; its columns span the relations among the generators. -/
  rel : Matrix (Fin size) (Fin size) R
  /-- The surjection $`\pi : R^m \to N` sending the standard basis vectors to the generators. -/
  gen : (Fin size → R) →ₗ[R] N
  gen_surjective : Function.Surjective gen
  range_rel_eq_ker : LinearMap.range (Matrix.toLin' rel) = LinearMap.ker gen

variable (R N) in
/-- {lean}`N` is quadratically presented over {lean}`R`: it has a quadratic presentation. -/
def IsQuadraticallyPresented : Prop :=
  Nonempty (QuadraticPresentation R N)

namespace QuadraticPresentation

variable (P : QuadraticPresentation R N)

/-- The presentation $`R^m \to\varphi R^m \to\pi N` is exact at the middle term. -/
theorem exact : Function.Exact (Matrix.toLin' P.rel) P.gen :=
  LinearMap.exact_iff.2 P.range_rel_eq_ker.symm

/-- The relations hold among the generators. -/
@[simp]
theorem gen_mulVec (v : Fin P.size → R) : P.gen (P.rel *ᵥ v) = 0 :=
  P.exact.apply_apply_eq_zero v

/-- A module with a quadratic presentation is quadratically presented. -/
theorem isQuadraticallyPresented (P : QuadraticPresentation R N) :
    IsQuadraticallyPresented R N :=
  ⟨P⟩

/-- A quadratically presented module is finite. -/
theorem finite (P : QuadraticPresentation R N) : Module.Finite R N :=
  Module.Finite.of_surjective P.gen P.gen_surjective

/-- A quadratically presented module is finitely presented. -/
theorem finitePresentation (P : QuadraticPresentation R N) : Module.FinitePresentation R N :=
  Module.finitePresentation_of_surjective P.gen P.gen_surjective <| by
    rw [← P.range_rel_eq_ker, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _

/-- The zeroth Fitting ideal of a quadratically presented module is generated by the determinant
of the relation matrix. -/
theorem fittingIdeal_eq (P : QuadraticPresentation R N) [Module.Finite R N] :
    fittingIdeal R N 0 = Ideal.span {P.rel.det} :=
  P.rel.fittingIdeal_zero_eq_span_det_of_ker_eq_range P.gen_surjective <| by
    rw [← P.range_rel_eq_ker, Matrix.toLin'_apply']

/-- If the zeroth Fitting ideal of {lean}`N` equals {lean}`Ideal.span {x}` for a non-zero-divisor
{lean}`x`, then the determinant of the relation matrix of any quadratic presentation of {lean}`N` is
also a non-zero-divisor.
-/
theorem det_mem_nonZeroDivisors_of_fittingIdeal_eq_span [Module.Finite R N] {x : R}
    (hx : x ∈ nonZeroDivisors R) (hfitt : fittingIdeal R N 0 = Ideal.span {x}) :
    P.rel.det ∈ nonZeroDivisors R :=
  Ideal.mem_nonZeroDivisors_of_span_eq_of_mem_spanSubmonoid
    (hfitt ▸ Ideal.span_singleton_mem_spanSubmonoid hx) P.fittingIdeal_eq.symm

/-- A quadratically presented module is the cokernel of its relation matrix. -/
def cokernelEquiv : ((Fin P.size → R) ⧸ LinearMap.range (Matrix.toLin' P.rel)) ≃ₗ[R] N :=
  (Submodule.quotEquivOfEq _ _ P.range_rel_eq_ker).trans
    (P.gen.quotKerEquivOfSurjective P.gen_surjective)

/-- The identification of the cokernel of {lean}`P.rel` with {lean}`N` sends the class of {lean}`v`
to {lean}`P.gen v`. -/
-- Not `@[simp]`: `Matrix.toLin'_apply'` rewrites the quotient by `range (toLin' P.rel)`
-- in the type of `P.cokernelEquiv`, so tagging this theorem is a `simpNF` violation.
theorem cokernelEquiv_mk (v : Fin P.size → R) :
    P.cokernelEquiv (Submodule.Quotient.mk v) = P.gen v :=
  (rfl)

/-- The quadratic presentation of the cokernel of a square matrix of positive size. -/
@[expose, simps]
def cokernel {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) R) :
    QuadraticPresentation R ((Fin m → R) ⧸ LinearMap.range (Matrix.toLin' A)) where
  size := m
  size_pos := hm
  rel := A
  gen := (LinearMap.range (Matrix.toLin' A)).mkQ
  gen_surjective := Submodule.mkQ_surjective _
  range_rel_eq_ker := (Submodule.ker_mkQ _).symm

/-- The transport of a quadratic presentation along a linear equivalence, with the same relation
matrix. -/
@[expose, simps]
def map (e : N ≃ₗ[R] N') : QuadraticPresentation R N' where
  size := P.size
  size_pos := P.size_pos
  rel := P.rel
  gen := e.toLinearMap ∘ₗ P.gen
  gen_surjective := e.surjective.comp P.gen_surjective
  range_rel_eq_ker := by rw [LinearEquiv.ker_comp, P.range_rel_eq_ker]

/-- The quadratic presentation $`R \to(1) R \to N \to 0` of a zero module. -/
@[expose, simps]
def ofSubsingleton [Subsingleton N] : QuadraticPresentation R N where
  size := 1
  size_pos := one_pos
  rel := 1
  gen := 0
  gen_surjective _ := ⟨0, Subsingleton.elim _ _⟩
  range_rel_eq_ker := by
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_one, LinearMap.range_id, LinearMap.ker_zero]

/-- The quadratic presentation $`R^m \to(0) R^m \to N \to 0` of a free module with a basis of
positive size {lean}`m`. -/
@[expose, simps]
def ofBasis {m : ℕ} (hm : 0 < m) (b : Basis (Fin m) R N) : QuadraticPresentation R N where
  size := m
  size_pos := hm
  rel := 0
  gen := b.equivFun.symm.toLinearMap
  gen_surjective := b.equivFun.symm.surjective
  range_rel_eq_ker := by rw [map_zero, LinearMap.range_zero, LinearEquiv.ker]

/-- The quadratic presentation $`R \to(a) R \to R / (a) \to 0` of size one. -/
@[expose, simps]
def quotientSpanSingleton (a : R) : QuadraticPresentation R (R ⧸ Ideal.span {a}) where
  size := 1
  size_pos := one_pos
  rel := !![a]
  gen := (Ideal.span {a}).mkQ ∘ₗ LinearMap.proj 0
  gen_surjective x := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨fun _ ↦ y, rfl⟩
  range_rel_eq_ker := by
    ext v
    simp only [LinearMap.mem_range, Matrix.toLin'_apply', Matrix.mulVecLin_apply, LinearMap.mem_ker,
      LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_proj, Function.eval, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, by simp [Matrix.mulVec, dotProduct, mul_comm]⟩
    · rintro ⟨c, hc⟩
      refine ⟨fun _ ↦ c, funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]

/-- The presentation of $`R / (a)` has determinant {lean}`a`. -/
theorem det_quotientSpanSingleton_rel (a : R) : (quotientSpanSingleton a).rel.det = a :=
  Matrix.det_fin_one_of a

variable {P₀ P₁ : Type*} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]

/-- The quadratic presentation read off an exact sequence $`P_1 \to f P_0 \to\pi N \to 0` from bases
of {lean}`P₁` and {lean}`P₀` of the same positive size: the relation matrix is the matrix of
{lean}`f` in these bases. -/
@[expose, simps]
def ofExact {m : ℕ} (hm : 0 < m) (b₁ : Basis (Fin m) R P₁) (b₀ : Basis (Fin m) R P₀)
    {f : P₁ →ₗ[R] P₀} {π : P₀ →ₗ[R] N} (hf : Function.Exact f π) (hπ : Function.Surjective π) :
    QuadraticPresentation R N where
  size := m
  size_pos := hm
  rel := LinearMap.toMatrix b₁ b₀ f
  gen := π ∘ₗ b₀.equivFun.symm.toLinearMap
  gen_surjective := hπ.comp b₀.equivFun.symm.surjective
  range_rel_eq_ker := by
    -- In coordinates, the relation matrix acts as `f` conjugated by the basis equivalences.
    have hrel : Matrix.toLin' (LinearMap.toMatrix b₁ b₀ f) =
        b₀.equivFun.toLinearMap ∘ₗ f ∘ₗ b₁.equivFun.symm.toLinearMap :=
      LinearMap.ext fun x ↦ by
        simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap,
          ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
          LinearMap.toMatrix_mulVec_repr b₁ b₀ f (b₁.equivFun.symm x)
    rw [hrel, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.ker_comp,
      LinearMap.exact_iff.1 hf, Submodule.map_equiv_eq_comap_symm]

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The base change $`S \otimes R^m \to S \otimes R^m \to S \otimes N \to 0` of a quadratic
presentation, in the bases $`1 \otimes e_i`; its relation matrix is the image of the original one
({forward}`baseChange_rel`). -/
@[expose]
def baseChange : QuadraticPresentation S (S ⊗[R] N) :=
  ofExact P.size_pos (Algebra.TensorProduct.basis S (Pi.basisFun R (Fin P.size)))
    (Algebra.TensorProduct.basis S (Pi.basisFun R (Fin P.size)))
    (f := (Matrix.toLin' P.rel).baseChange S) (π := P.gen.baseChange S)
    (lTensor_exact S P.exact P.gen_surjective)
    (LinearMap.lTensor_surjective S P.gen_surjective)

/-- The base change of a presentation has the same size. -/
@[simp]
theorem baseChange_size : (P.baseChange S).size = P.size :=
  rfl

/-- The relation matrix of the base change is the original relation matrix mapped entrywise along
{lean}`algebraMap R S`. -/
@[simp]
theorem baseChange_rel : (P.baseChange S).rel = P.rel.map (algebraMap R S) :=
  -- The relation matrix of `P.baseChange S` is by definition (`ofExact_rel`) the matrix of the
  -- base change of `toLin' P.rel` in the bases `1 ⊗ eᵢ`.
  (LinearMap.toMatrix_baseChange S (Matrix.toLin' P.rel) _ _).trans <| by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

/-- The generator map of the base change sends {lean}`v` to $`\sum_i v_i \otimes x_i`, where the
$`x_i` are the original generators. This is not a simp lemma: {name}`baseChange_size` rewrites the
index type {lean}`Fin (P.baseChange S).size` in its left-hand side. -/
theorem baseChange_gen_apply (v : Fin (P.baseChange S).size → S) :
    (P.baseChange S).gen v = ∑ i : Fin P.size, v i ⊗ₜ P.gen (Pi.single i 1) := by
  -- The generator map of `P.baseChange S` is by definition (`ofExact_gen`) the base change of
  -- `P.gen` composed with the coordinates in the basis `1 ⊗ eᵢ`.
  revert v
  change ∀ v : Fin P.size → S, P.gen.baseChange S
    ((Algebra.TensorProduct.basis S (Pi.basisFun R (Fin P.size))).equivFun.symm v) = _
  intro v
  simp [Basis.equivFun_symm_apply, TensorProduct.smul_tmul']

end QuadraticPresentation

namespace IsQuadraticallyPresented

/-- A quadratically presented module is finitely presented. -/
theorem finitePresentation (h : IsQuadraticallyPresented R N) : Module.FinitePresentation R N :=
  h.some.finitePresentation

/-- The zeroth Fitting ideal of a quadratically presented module is principal. -/
theorem isPrincipal_fittingIdeal [Module.Finite R N] (h : IsQuadraticallyPresented R N) :
    (fittingIdeal R N 0).IsPrincipal :=
  ⟨⟨h.some.rel.det, h.some.fittingIdeal_eq⟩⟩

/-- Being quadratically presented is invariant under linear equivalence. -/
theorem of_equiv (h : IsQuadraticallyPresented R N) (e : N ≃ₗ[R] N') :
    IsQuadraticallyPresented R N' :=
  (h.some.map e).isQuadraticallyPresented

/-- The zero module is quadratically presented, by $`R \to(1) R`. -/
theorem of_subsingleton [Subsingleton N] : IsQuadraticallyPresented R N :=
  QuadraticPresentation.ofSubsingleton.isQuadraticallyPresented

/-- The base change of a quadratically presented module is quadratically presented. -/
theorem baseChange (h : IsQuadraticallyPresented R N) (S : Type*) [CommRing S] [Algebra R S] :
    IsQuadraticallyPresented S (S ⊗[R] N) :=
  (h.some.baseChange S).isQuadraticallyPresented

variable {P₀ P₁ : Type*} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]

/-- A module presented by an exact sequence $`P_1 \to P_0 \to N \to 0` of free modules with bases of
the same size is quadratically presented; for the empty basis, {lean}`N` is zero. -/
theorem of_exact {m : ℕ} (b₁ : Basis (Fin m) R P₁) (b₀ : Basis (Fin m) R P₀)
    {f : P₁ →ₗ[R] P₀} {π : P₀ →ₗ[R] N} (hf : Function.Exact f π) (hπ : Function.Surjective π) :
    IsQuadraticallyPresented R N := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have : Subsingleton P₀ := b₀.equivFun.toEquiv.subsingleton
    have : Subsingleton N := hπ.subsingleton
    exact of_subsingleton
  · exact (QuadraticPresentation.ofExact hm b₁ b₀ hf hπ).isQuadraticallyPresented

/-- A finite free module is quadratically presented: by the zero relation matrix of
{name}`QuadraticPresentation.ofBasis` in positive rank, and by $`R \to(1) R` in rank zero. -/
theorem of_free [Module.Free R N] [Module.Finite R N] : IsQuadraticallyPresented R N := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R N
    exact of_subsingleton
  let b := Module.finBasis R N
  rcases (finrank R N).eq_zero_or_pos with h | h
  · have : Subsingleton N := (b.reindex (finCongr h)).equivFun.toEquiv.subsingleton
    exact of_subsingleton
  · exact (QuadraticPresentation.ofBasis h b).isQuadraticallyPresented

end IsQuadraticallyPresented

/-- A module is quadratically presented iff it is isomorphic to the cokernel of a square matrix
of positive size. -/
theorem isQuadraticallyPresented_iff_exists_linearEquiv :
    IsQuadraticallyPresented R N ↔ ∃ m, 0 < m ∧ ∃ A : Matrix (Fin m) (Fin m) R,
      Nonempty (((Fin m → R) ⧸ LinearMap.range (Matrix.toLin' A)) ≃ₗ[R] N) := by
  refine ⟨fun ⟨P⟩ ↦ ⟨P.size, P.size_pos, P.rel, ⟨P.cokernelEquiv⟩⟩, ?_⟩
  rintro ⟨m, hm, A, ⟨e⟩⟩
  exact ((QuadraticPresentation.cokernel hm A).map e).isQuadraticallyPresented

/-- A quotient $`R / I` is quadratically presented iff {lean}`I` is principal: its zeroth Fitting
ideal is {lean}`I`. -/
theorem isQuadraticallyPresented_quotient_iff (I : Ideal R) :
    IsQuadraticallyPresented R (R ⧸ I) ↔ I.IsPrincipal := by
  refine ⟨fun h ↦ fittingIdeal_quotient_zero I ▸ h.isPrincipal_fittingIdeal, fun hI ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hI.principal
  exact (QuadraticPresentation.quotientSpanSingleton a).isQuadraticallyPresented

/-- Over a ring with finitely many maximal ideals, a module presented by an exact sequence
$`P_1 \to P_0 \to N \to 0` of finite flat modules (for instance finite projective modules) whose
ranks at every maximal ideal are all equal to the same {lean}`r` is quadratically presented:
{lean}`P₀` and {lean}`P₁` are free of rank {lean}`r`. -/
theorem isQuadraticallyPresented_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    {P₀ P₁ : Type*} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    [Module.Finite R P₀] [Module.Flat R P₀] [Module.Finite R P₁] [Module.Flat R P₁]
    {f : P₁ →ₗ[R] P₀} {π : P₀ →ₗ[R] N} (hf : Function.Exact f π) (hπ : Function.Surjective π)
    {r : ℕ} (h₀ : ∀ 𝔪 : MaximalSpectrum R, rankAtStalk P₀ 𝔪.toPrimeSpectrum = r)
    (h₁ : ∀ 𝔪 : MaximalSpectrum R, rankAtStalk P₁ 𝔪.toPrimeSpectrum = r) :
    IsQuadraticallyPresented R N := by
  obtain ⟨b₀⟩ := Module.nonempty_basis_of_flat_of_finrank_eq R P₀ r fun 𝔪 ↦
    (finrank_quotient_tensorProduct_eq_rankAtStalk P₀ 𝔪).trans (h₀ 𝔪)
  obtain ⟨b₁⟩ := Module.nonempty_basis_of_flat_of_finrank_eq R P₁ r fun 𝔪 ↦
    (finrank_quotient_tensorProduct_eq_rankAtStalk P₁ 𝔪).trans (h₁ 𝔪)
  exact .of_exact b₁ b₀ hf hπ

section Extension

open LinearMap

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {q : B →ₗ[R] C}

namespace QuadraticPresentation

variable (PA : QuadraticPresentation R A) (PC : QuadraticPresentation R C)
  (hi : Function.Injective i) (hiq : Function.Exact i q) {c : (Fin PC.size → R) →ₗ[R] B}
  (hc : q ∘ₗ c = PC.gen) {X : Matrix (Fin PA.size) (Fin PC.size) R}
  (hX : (i ∘ₗ PA.gen) ∘ₗ Matrix.toLin' X = c ∘ₗ Matrix.toLin' PC.rel)

/-- *The quadratic presentation of an extension.* Let $`0 \to A \to i B \to q C` be exact with
{lean}`i` injective, and let {lean}`A` and {lean}`C` have quadratic presentations by $`\psi` and
$`\varphi`, of sizes $`n` and $`m`, with generators $`a_k` and $`\gamma_j`. Let $`c : R^m \to B`
lift the generator map of {lean}`C` through {lean}`q`, so that $`c_j = c e_j` lifts $`\gamma_j`, and
let {lean}`X` be an $`n \times m` matrix expressing the lifted relations through the generators of
{lean}`A`: $`\sum_j \varphi_{jl} c_j = \sum_k X_{kl}\, i(a_k)`. Then {lean}`B` is presented, with
size $`n + m`, by the generators $`i(a_1), \ldots, i(a_n), c_1, \ldots, c_m`
({forward}`extension_gen_castAdd`, {forward}`extension_gen_natAdd`) and the block upper triangular
matrix $`[[\psi, -X], [0, \varphi]]` ({forward}`extension_rel`), of determinant
$`\det \psi \cdot \det \varphi` ({forward}`det_extension_rel`). The presentation depends on the
choice of {lean}`c` and {lean}`X`; suitable choices exist when {lean}`q` is surjective
({forward}`exists_extension`). -/
@[expose]
def extension : QuadraticPresentation R B :=
  ofExact (m := PA.size + PC.size) (by have := PA.size_pos; omega)
    (((Pi.basisFun R (Fin PA.size)).prod (Pi.basisFun R (Fin PC.size))).reindex finSumFinEquiv)
    (((Pi.basisFun R (Fin PA.size)).prod (Pi.basisFun R (Fin PC.size))).reindex finSumFinEquiv)
    (f := ((fst R _ _ - Matrix.toLin' X ∘ₗ snd R _ _).prod (Matrix.toLin' PC.rel ∘ₗ snd R _ _)) ∘ₗ
      (Matrix.toLin' PA.rel).prodMap LinearMap.id)
    (π := (i ∘ₗ PA.gen).coprod c)
    (LinearMap.exact_iff.2 <| by
      rw [ker_coprod_eq_map_prod_top hi hiq.linearMap_comp_eq_zero PA.gen PC.range_rel_eq_ker hc
        hX, ← PA.range_rel_eq_ker, ← range_id, ← range_prodMap, range_comp])
    (Function.Exact.surjective_coprod hiq PA.gen_surjective PC.gen_surjective hc)

/-- The presentation of an extension has size $`n + m`. -/
@[simp]
theorem extension_size : (PA.extension PC hi hiq hc hX).size = PA.size + PC.size :=
  rfl

/-- The relation matrix of the presentation of an extension is the block upper triangular matrix
$`[[\psi, -X], [0, \varphi]]`, indexed through {forward_lean}`Fin n ⊕ Fin m ≃ Fin (n + m)`. -/
@[simp]
theorem extension_rel : (PA.extension PC hi hiq hc hX).rel =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks PA.rel (-X) 0 PC.rel) := by
  simp only [extension, ofExact_rel]
  ext k l
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
  obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective l
  rcases k with k | k <;> rcases l with l | l <;>
    simp [LinearMap.toMatrix_apply, Matrix.toLin'_apply']

/-- The relation matrix of the presentation of an extension has determinant
$`\det \psi \cdot \det \varphi`. -/
theorem det_extension_rel :
    (PA.extension PC hi hiq hc hX).rel.det = PA.rel.det * PC.rel.det := by
  have h := Matrix.det_fromBlocks_zero₂₁ PA.rel (-X) PC.rel
  rw [← Matrix.det_reindex_self finSumFinEquiv] at h
  exact (congrArg Matrix.det (PA.extension_rel PC hi hiq hc hX)).trans h

/-- The first $`n` generators of the presentation of an extension are the images of the generators
of {lean}`A`. -/
theorem extension_gen_castAdd (k : Fin PA.size) :
    (PA.extension PC hi hiq hc hX).gen (Pi.single (Fin.castAdd PC.size k) 1) =
      i (PA.gen (Pi.single k 1)) := by
  simp only [extension, ofExact_gen]
  -- The index type `Fin (PA.extension PC hi hiq hc hX).size` is `Fin (PA.size + PC.size)` only
  -- after unfolding `extension`, so the rewrites below match up to that unfolding.
  erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_single]
  simp

/-- The last $`m` generators of the presentation of an extension are the chosen lifts of the
generators of {lean}`C`. -/
theorem extension_gen_natAdd (j : Fin PC.size) :
    (PA.extension PC hi hiq hc hX).gen (Pi.single (Fin.natAdd PA.size j) 1) =
      c (Pi.single j 1) := by
  simp only [extension, ofExact_gen]
  -- The index type `Fin (PA.extension PC hi hiq hc hX).size` is `Fin (PA.size + PC.size)` only
  -- after unfolding `extension`, so the rewrites below match up to that unfolding.
  erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_single]
  simp

include hi hiq in
/-- *An extension of quadratically presented modules is quadratically presented* (Dasgupta–Kakde,
Lemma 2.6). For a short exact sequence $`0 \to A \to B \to C \to 0` and quadratic presentations of
{lean}`A` and {lean}`C` of sizes $`n` and $`m`, the module {lean}`B` has a quadratic presentation of
size $`n + m` whose relation matrix has determinant $`\det \psi \cdot \det \varphi`. -/
theorem exists_extension (hq : Function.Surjective q) :
    ∃ P : QuadraticPresentation R B,
      P.size = PA.size + PC.size ∧ P.rel.det = PA.rel.det * PC.rel.det := by
  obtain ⟨c, hc⟩ := Module.projective_lifting_property q PC.gen hq
  -- The lifted relations lie in `ker q = range (i ∘ PA.gen)`, so they factor through `i ∘ PA.gen`.
  obtain ⟨X, hX⟩ := exists_comp_eq_of_range_le (a := c ∘ₗ Matrix.toLin' PC.rel)
    (b := i ∘ₗ PA.gen) <| by
    rw [range_comp_of_range_eq_top i (range_eq_top.2 PA.gen_surjective), ← hiq.linearMap_ker_eq,
      range_le_ker_iff, ← comp_assoc, hc, PC.exact.linearMap_comp_eq_zero]
  refine ⟨PA.extension PC hi hiq hc (X := LinearMap.toMatrix' X) ?_, rfl, det_extension_rel ..⟩
  rwa [Matrix.toLin'_apply' (LinearMap.toMatrix' X), LinearMap.mulVecLin_toMatrix']

end QuadraticPresentation

/-- An extension of quadratically presented modules is quadratically presented. -/
theorem IsQuadraticallyPresented.of_injective_of_exact (hA : IsQuadraticallyPresented R A)
    (hC : IsQuadraticallyPresented R C) (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hq : Function.Surjective q) : IsQuadraticallyPresented R B :=
  ⟨(hA.some.exists_extension hC.some hi hiq hq).choose⟩

end Extension

end TauCeti
