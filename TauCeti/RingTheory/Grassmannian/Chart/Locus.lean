/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Basic

import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Flat.Generators
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard charts of the Grassmannian are open and cover it

Let $`M` be a module over a commutative ring $`R`, and let {name}`Module.Grassmannian.functor` $`k`
be the Grassmannian functor $`A \mapsto G(k, A \otimes_{R} M; A)` on commutative $`R`-algebras. For
{forward_lean}`(x : Fin k → M)`, the chart subfunctor {name}`Module.Grassmannian.chartFunctor` $`R`
$`x` consists over $`A` of the points $`N` for which the images of the $`1 \otimes x_i` form a basis
of $`(A \otimes_{R} M) / N`. This file proves the two properties of these charts from which the
Grassmannian scheme is glued: each chart is an open subfunctor, and the charts cover the
Grassmannian functor in the Zariski topology.

Openness is stated through an ideal. For a point $`N \in G(k, P; A)` of an $`A`-module $`P` and a
family {forward_lean}`(y : Fin k → P)`, the _chart locus_ {forward}`Module.Grassmannian.chartLocus`
$`N` $`y` is the zeroth Fitting ideal of the cokernel of $`A^k \to P / N`,
$`v \mapsto \sum_i v_i y_i`. Over $`\operatorname{Spec} A`, its open
$`D(\operatorname{chartLocus}(N, y))` is the open subscheme over which the images of the $`y_i` form
a basis of $`P / N`. Precisely, for a point $`N \in G(k, A \otimes_{R} M; A)` and an algebra map
$`f : A \to B`, the base change {name}`Module.Grassmannian.map` $`f` $`N` lies in the chart at $`x`
exactly when $`\operatorname{chartLocus}(N, 1 \otimes x)` extends to the unit ideal of $`B`
({forward}`Module.Grassmannian.map_mem_chart_iff`), that is, exactly when
$`\operatorname{Spec} B \longrightarrow \operatorname{Spec} A` factors through
$`D(\operatorname{chartLocus}(N, 1 \otimes x))`. This holds because the cokernel is finitely
generated, its Fitting ideals commute with base change, and its zeroth Fitting ideal is the unit
ideal exactly when it vanishes. Here $`D(I)` denotes the union of the basic opens $`D(f)` for
$`f \in I`.

The charts cover: for every point $`N \in G(k, A \otimes_{R} M; A)`, the chart loci
$`\operatorname{chartLocus}(N, 1 \otimes x)` over all {forward_lean}`(x : Fin k → M)` generate the
unit ideal of $`A` ({forward}`Module.Grassmannian.iSup_chartLocus_tmul_eq_top`), so the opens
$`D(\operatorname{chartLocus}(N, 1 \otimes x))` cover $`\operatorname{Spec} A`. At a maximal ideal
$`m` of $`A`, the fibre $`\kappa(m) \otimes_{A} ((A \otimes_{R} M) / N)` is a $`k`-dimensional
vector space spanned by the images of the $`1 \otimes m'`, so $`k` of them form a basis, and the
cokernel at the corresponding family vanishes at $`m`.

## Main definitions

* {forward}`Module.Grassmannian.chartLocus` $`N` $`y`: the zeroth Fitting ideal of the cokernel of
  $`A^k \to P / N`, $`v \mapsto \sum_i v_i y_i`.

## Main results

* {forward}`Module.Grassmannian.chartLocus_eq_top_iff`: the chart locus is the unit ideal exactly
  when $`N` lies in the chart at $`y`.
* {forward}`Module.Grassmannian.map_mem_chart_iff_rTensor`,
  {forward}`Module.Grassmannian.map_mem_chart_iff`: *the charts are open*; the base change of $`N`
  along $`f : A \to B` lies in the chart at a family exactly when the chart locus extends to the
  unit ideal of $`B`.
* {forward}`Module.Grassmannian.iSup_chartLocus_eq_top`: the chart loci at the $`k`-element
  subfamilies of a family generating $`P / N` generate the unit ideal.
* {forward}`Module.Grassmannian.iSup_chartLocus_tmul_eq_top`: *the charts cover*; for every
  $`N \in G(k, A \otimes_{R} M; A)` the chart loci at all {forward_lean}`(x : Fin k → M)` generate
  the unit ideal of $`A`.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor, and [Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA) for Fitting ideals.
-/

public section

universe w

open TensorProduct

namespace Module.Grassmannian

section ChartLocus

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P] {k : ℕ}

/-- The *chart locus* of $`N \in G(k, P; A)` at {lean}`y : Fin k → P`: the zeroth Fitting ideal of
the cokernel of $`A^k \to P / N`, $`v \mapsto \sum_i v_i y_i`. Its open in $`\operatorname{Spec} A`
is the locus over which the images of the $`y_i` form a basis of $`P / N`
({forward}`Module.Grassmannian.chartLocus_eq_top_iff`,
{forward}`Module.Grassmannian.map_mem_chart_iff`). -/
noncomputable def chartLocus (N : G(k, P; A)) (y : Fin k → P) : Ideal A :=
  TauCeti.fittingIdeal A
    ((P ⧸ N.toSubmodule) ⧸ Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))) 0

theorem chartLocus_def (N : G(k, P; A)) (y : Fin k → P) :
    chartLocus N y = TauCeti.fittingIdeal A
      ((P ⧸ N.toSubmodule) ⧸ Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))) 0 :=
  (rfl)

/-- The chart locus of {lean}`N` at {lean}`y` is the unit ideal exactly when {lean}`N` lies in the
chart at {lean}`y`. -/
@[simp]
theorem chartLocus_eq_top_iff {N : G(k, P; A)} {y : Fin k → P} :
    chartLocus N y = ⊤ ↔ N ∈ chart A y := by
  rw [chartLocus_def, TauCeti.fittingIdeal_zero_eq_top_iff, Submodule.Quotient.subsingleton_iff,
    Set.range_comp, ← Submodule.map_span, Submodule.map_mkQ_eq_top, mem_chart_iff_sup_eq_top]

/-- Let $`v : \iota \to P` be a family whose images generate $`P / N`. Then the chart loci of
{lean}`N` at the families $`v \circ y`, $`y : \operatorname{Fin}(k) \to \iota`, generate the unit
ideal of {lean}`A`: every point of $`\operatorname{Spec} A` has a neighbourhood over which the
images of {lean}`k` of the $`v(i)` form a basis of $`P / N`. -/
theorem iSup_chartLocus_eq_top (N : G(k, P; A)) {ι : Type*} (v : ι → P)
    (hv : N.toSubmodule ⊔ Submodule.span A (Set.range v) = ⊤) :
    ⨆ y : Fin k → ι, chartLocus N (v ∘ y) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hu : Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ v)) = ⊤ := by
    rwa [Set.range_comp, ← Submodule.map_span, Submodule.map_mkQ_eq_top]
  obtain ⟨y, hy⟩ := Module.exists_generators_annihilator_not_le _ hu ⟨m, hm.isPrime⟩
    (N.rankAtStalk_eq _)
  apply hy
  rw [← Module.mem_support_iff_of_finite,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  have hle' := (le_iSup (fun y : Fin k → ι ↦ chartLocus N (v ∘ y)) y).trans hle
  rw [chartLocus_def, TauCeti.fittingIdeal_le_iff_lt_finrank, finrank_pos_iff] at hle'
  exact hle'

end ChartLocus

section BaseChange

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- *The charts of the Grassmannian are open.* Let $`N \in G(k, A \otimes_{R} M; A)`,
{lean}`y : Fin k → A ⊗[R] M` and $`f : A \to B` an algebra map. The base change {lean}`map f N` lies
in the chart at the image of {lean}`y` exactly when the chart locus of {lean}`N` at {lean}`y`
extends to the unit ideal of {lean}`B`, that is, exactly when
$`\operatorname{Spec} B \longrightarrow \operatorname{Spec} A` factors through the open
$`D(\operatorname{chartLocus}(N, y))`. -/
theorem map_mem_chart_iff_rTensor (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A))
    (y : Fin k → A ⊗[R] M) :
    map f N ∈ chart B (fun i ↦ f.toLinearMap.rTensor M (y i)) ↔
      (chartLocus N y).map (f : A →+* B) = ⊤ := by
  algebraize [f.toRingHom]
  set Q := (A ⊗[R] M) ⧸ N.toSubmodule
  set g := baseChangeMkQ B N.toSubmodule
  -- `map f N` is the kernel of the surjection `g : B ⊗[R] M → B ⊗[A] Q`, so the chart condition
  -- says that the `g (f ⊗ 1) (y i) = 1 ⊗ₜ [y i]` span `B ⊗[A] Q`
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr (baseChangeMkQ_surjective _)
  rw [mem_chart_iff_sup_eq_top, map_toSubmodule f N, sup_comm, ← LinearMap.map_eq_top_iff hg,
    Submodule.map_span, ← Set.range_comp]
  -- and these vectors span the extension of scalars of the span of the `[y i]`
  have hspan : Submodule.span B (Set.range (g ∘ fun i ↦ f.toLinearMap.rTensor M (y i))) =
      (Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))).baseChange B := by
    rw [Submodule.baseChange_span, ← Set.range_comp]
    congr 2
    ext i
    exact baseChangeMkQ_rTensor (B := B) N.toSubmodule (y i)
  rw [hspan, Submodule.baseChange_eq_top_iff_subsingleton, chartLocus_def]
  exact (TauCeti.fittingIdeal_zero_map_eq_top_iff B).symm

/-- *The charts of the Grassmannian are open*, at families of pure tensors. The base change
{lean}`map f N` lies in the chart at {lean}`x : Fin k → M` exactly when the chart locus of {lean}`N`
at $`1 \otimes x` extends to the unit ideal of {lean}`B`. -/
theorem map_mem_chart_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) (x : Fin k → M) :
    map f N ∈ chart B (fun i ↦ (1 : B) ⊗ₜ[R] x i) ↔
      (chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i)).map (f : A →+* B) = ⊤ := by
  simpa using map_mem_chart_iff_rTensor f N fun i ↦ (1 : A) ⊗ₜ[R] x i

/-- *The charts of the Grassmannian cover it.* For every $`N \in G(k, A \otimes_{R} M; A)`, the
chart loci of {lean}`N` at the families $`1 \otimes x`, {forward_lean}`(x : Fin k → M)`, generate
the unit ideal of {lean}`A`, so the opens $`D(\operatorname{chartLocus}(N, 1 \otimes x))` cover
$`\operatorname{Spec} A`. -/
theorem iSup_chartLocus_tmul_eq_top (N : G(k, A ⊗[R] M; A)) :
    ⨆ x : Fin k → M, chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i) = ⊤ := by
  refine iSup_chartLocus_eq_top N (fun m : M ↦ (1 : A) ⊗ₜ[R] m) (eq_top_iff.mpr ?_)
  -- the `1 ⊗ₜ m` span `A ⊗[R] M` over `A`
  rw [← Submodule.baseChange_top A, ← Submodule.span_univ, Submodule.baseChange_span,
    Set.image_univ]
  exact le_sup_right

end BaseChange

end Module.Grassmannian
