/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.Analysis.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Banach space of data of a hermitian space

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`(j, \alpha, \upsilon)`, let $`n` be a
finite set and let $`s` be signs on $`n`. The _space of data_ $`\mathcal{S}(V)` of a hermitian space
$`V` of signature $`s` is the reproducing model of the adelic Heisenberg datum $`\beta_s` for the
adelic vacuum and the measure $`\mu` of the real and finite coordinates: the Banach space of
integrable functions on $`\mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n` reproduced by
$`\beta_s(y, x) \cdot \operatorname{vac}(x - y)`, with the $`L^1` norm. It depends on the space $`V`
only through its signature $`s`.

The adelic vacuum is a vacuum for $`\beta_s` and $`\mu`: in the real and finite coordinates
$`(y, z) \mapsto (\kappa y, \alpha z)` the datum, the vacuum and the measure all split as products
of their Fock and finite parts, so the adelic datum is the orthogonal sum of the Fock datum of the
signs $`(w, i) \mapsto s_i` and the finite datum $`\beta_f`, and the vacuum is the product of the
Gaussian and the finite vacuum.

## Main definitions

* {forward}`TauCeti.WeilData.adelicVacuum`: the adelic vacuum, read on
  $`E_{\infty}^n \times \mathbb{A}_f^n`.
* {forward}`TauCeti.WeilData.adelicOrthogonalSum`: the adelic datum as the orthogonal sum of the
  Fock datum and the finite datum along the real and finite coordinates.
* {forward}`TauCeti.WeilData.isVacuum_adelicVacuum`: the adelic vacuum is a vacuum for $`\beta_s`
  and $`\mu`.
* {forward}`TauCeti.WeilData.spaceOfData`: the space of data $`\mathcal{S}(V)`.
* {forward}`TauCeti.WeilData.dataVacuum`, {forward}`TauCeti.WeilData.dataHeisenbergRep`: the vacuum
  vector and the Heisenberg representation of the space of data.
* {forward}`TauCeti.WeilData.finHeisenbergOp`, {forward}`TauCeti.WeilData.finitePart`: the finite
  Heisenberg operators
  $`\varrho_f(z) = \operatorname{semi}(z) \cdot \varrho(\operatorname{finVec}(z))` and the finite
  part $`\mathcal{S}_f(V)`, the span of the vectors $`\varrho_f(z) \operatorname{vac}`.
* {forward}`TauCeti.WeilData.realIntegrated`, {forward}`TauCeti.WeilData.projReal`: the real
  insertion
  $`v \otimes f = \int v(y) \cdot \varrho(\operatorname{realVec}(y)) f \, d\mu_{\infty}(y)` and the
  real projection $`pr_{\infty} f = e_{\infty} \otimes f`.

## Main results

* {forward}`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_of_mem`:
  $`\varrho_f(x) \varrho_f(y) = \varrho_f(x + y)` for $`x, y \in \hat{O}^n`, and
  {forward}`TauCeti.WeilData.innerSL_finHeisenbergOp`: the operators $`\varrho_f(z)` are unitary.
* {forward}`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp_eq_smul_swap`:
  $`\varrho_f(x) \varrho_f(y) = \psi_0(y^* x) \cdot \varrho_f(y) \varrho_f(x)`, for the self-dual
  character $`\psi_0` of $`\mathbb{A}_f`.
* {forward}`TauCeti.WeilData.innerSL_finHeisenbergOp_dataVacuum`:
  $`\langle \varrho_f(y) \operatorname{vac}, \operatorname{vac} \rangle` is the indicator of
  $`\hat{O}^n` at $`y`, and $`\varrho_f(y) \operatorname{vac} = \operatorname{vac}` for
  $`y \in \hat{O}^n` ({forward}`TauCeti.WeilData.finHeisenbergOp_dataVacuum`).
* {forward}`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp`: $`\varrho_f(x) \varrho_f(y)` is a
  scalar multiple of $`\varrho_f(x + y)`, so $`\varrho_f(z) \operatorname{vac}` is a scalar multiple
  of $`\varrho_f(z + w) \operatorname{vac}` for $`w \in \hat{O}^n`
  ({forward}`TauCeti.WeilData.finHeisenbergOp_dataVacuum_eq_smul_add`).
* {forward}`TauCeti.WeilData.innerSL_finHeisenbergOp_rep_dataVacuum`,
  {forward}`TauCeti.WeilData.span_finHeisenbergOp_rep_dataVacuum`: for representatives $`r(q)` of
  $`\mathbb{A}_f^n / \hat{O}^n`, the vectors $`\varrho_f(r(q)) \operatorname{vac}` are orthonormal
  and span the finite part $`\mathcal{S}_f(V)`.
* {forward}`TauCeti.WeilData.finHeisenbergOp_mem_finitePart`,
  {forward}`TauCeti.WeilData.projReal_eq_self_of_mem_finitePart`: $`\mathcal{S}_f(V)` is stable
  under every $`\varrho_f(z)`, and $`pr_{\infty} f = f` for $`f \in \mathcal{S}_f(V)`.
* {forward}`TauCeti.WeilData.projReal_apply_coordEquiv`:
  $`(pr_{\infty} f)(\kappa y, \alpha z) = e_{\infty}(y) \cdot f(0, \alpha z)`.
* {forward}`TauCeti.WeilData.map_projReal_eq_integral_realVec`,
  {forward}`TauCeti.WeilData.projReal_projReal`:
  $`T(pr_{\infty} f) = \int e(y) T(\varrho(\operatorname{realVec}(y)) f) \, d\mu_{\infty}(y)` for
  bounded $`T`, and $`pr_{\infty}` is idempotent.
* {forward}`TauCeti.WeilData.dataHeisenbergRep_realIntegrated`:
  $`\varrho(x) (v \otimes f) = \varrho(\kappa^{-1} x_{\infty}) v \otimes \varrho(0, x_f) f`.

## Attribution

The space of data and its operators correspond to the source's space of data, the source's
Heisenberg representation, the source's vacuum vector, the source's integrated action, the source's
finite Heisenberg operator and the source's real projection in
[grh/src/Lib/Weil/Construction/AdelicRepresentation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean)
and to the source's finite part in
[grh/src/Lib/Weil/Construction/VacuumProjections.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/VacuumProjections.lean)
of grh-lean (https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statements and proofs here, through the
identification of the adelic datum with the product of its infinite and finite parts, were written
independently. The laws of the finite Heisenberg operators are ported from the source's lemma on the
finite Heisenberg operators at the vacuum and its neighbours, and the laws of the finite part from
the source's lemma that the finite part is stable under the finite Heisenberg operators, the
source's lemma on the integrated action of the finite Heisenberg operators and the source's lemma
that the real projection fixes the finite part, in
[src/Lib/Weil/Construction/VacuumProjections.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/Construction/VacuumProjections.lean)
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from grh-lean). The action of
$`\varrho(x)` on $`v \otimes f` for $`f` fixed by $`\varrho(0, x_f)` is adapted from a step of the
source's lemma expressing the Heisenberg representation through the real Heisenberg operator in
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean)
of the same repository. The orthonormality and span of the translates of the vacuum by
representatives are ported from the source's orthonormality lemma for the translates of the vacuum
by representatives and the source's span lemma for the translates of the vacuum by representatives
in
[grh/src/Lib/Weil/Construction/VacuumProjections.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/VacuumProjections.lean)
of grh-lean (https://github.com/lsernau/grh-lean, revision
72fead102f663d5c7a407964a13dc0cf9d977207).
{forward (full := TauCeti.WeilData.projReal_projReal)}`projReal_projReal` and
{forward (full := TauCeti.WeilData.map_projReal_eq_integral_realVec)}`map_projReal_eq_integral_realVec`
are steps of the source's lemma on the real projection under a mixed law and the source's lemma
writing a map applied to the real projection as an integral in
[src/Lib/Weil/MixedModel/RealTheta.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/MixedModel/RealTheta.lean)
of the community repository at [bc0e48a9c6][riemannhypothesis-bc0e48a].

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open NumberField.InfinitePlace.Completion MeasureTheory Measure Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The adelic vacuum on $`E_{\infty}^n \times \mathbb{A}_f^n` -/

variable (n) in
/-- The *adelic vacuum* on $`\mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n`: the vacuum function
$`\exp\left(-\pi \sum_{i,w} \operatorname{Im} \Phi_w(j) |x_{i,w}|^2\right) \cdot \psi_f\left(-\tfrac{1}{4} x_f^* x_f\right)`
on $`\alpha \hat{O}^n`, and $`0` off it, read on the product of the infinite and finite adeles
through {name}`TauCeti.adelicVectorEquiv`. -/
def adelicVacuum (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) : ℂ :=
  W.vacuum (adelicVectorEquiv (𝓞 E) E n x)

omit [DecidableEq n] in
open scoped Classical in
/-- *The adelic vacuum in coordinates*: at $`(\kappa y, \alpha z)` the adelic vacuum is the Gaussian
$`\exp(-|y|^2/2)` of the Fock model times the finite vacuum of {lean}`z`. -/
theorem adelicVacuum_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.adelicVacuum n (W.coordEquiv (y, z)) =
      Fock.gaussian (InfinitePlace E × n) y * W.finiteVacuum n z := by
  rw [adelicVacuum, W.vacuum_adelicVectorEquiv_coordEquiv]
  split_ifs with h
  · rw [W.finiteVacuum_of_mem (mem_piIntegralAdeles.2 h)]
  · rw [W.finiteVacuum_of_notMem (fun hz ↦ h (mem_piIntegralAdeles.1 hz)), mul_zero]

/-! ### The adelic datum as an orthogonal sum -/

/-- *The adelic Heisenberg datum as an orthogonal sum*: along the real and finite coordinates
$`(y, z) \mapsto (\kappa y, \alpha z)`, the adelic datum $`\beta_s` is the orthogonal sum of the
Fock datum of the signs $`(w, i) \mapsto s_i` and the finite datum $`\beta_f`, and the adelic vacuum
is the product of the Gaussian and the finite vacuum. -/
def adelicOrthogonalSum (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).OrthogonalSum
      (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s)) (W.finiteDatum n)
      (W.adelicVacuum n) (Fock.gaussian (InfinitePlace E × n)) (W.finiteVacuum n) where
  equiv := W.coordEquiv
  apply_equiv_equiv x y := by
    rw [W.adelicHeisenbergDatum_coordEquiv, ← W.finiteDatum_apply]
  vacuum_equiv x := W.adelicVacuum_coordEquiv x.1 x.2

/-- The identification underlying the orthogonal sum of the adelic datum is the real and finite
coordinate equivalence $`(y, z) \mapsto (\kappa y, \alpha z)`. -/
@[simp]
theorem adelicOrthogonalSum_equiv (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    (W.adelicOrthogonalSum s).equiv = W.coordEquiv :=
  (rfl)

/-- *The adelic vacuum is a vacuum* for the adelic Heisenberg datum $`\beta_s` and the measure
$`\mu` of the real and finite coordinates: it is the product of the Gaussian vacuum of the Fock
datum and the finite vacuum of the finite datum, along the orthogonal sum of the two data. -/
instance isVacuum_adelicVacuum (s : n → ℤˣ) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).IsVacuum
      (W.vacuumMeasure n) (W.adelicVacuum n) :=
  by
  classical
  rw [W.vacuumMeasure_def]
  exact (W.adelicOrthogonalSum s).isVacuum Fock.isVacuum_gaussian
    W.isVacuum_finiteVectorMeasure

/-! ### The space of data -/

/-- The *space of data* $`\mathcal{S}(V)` of a hermitian space $`V` of signature {lean}`s`: the
reproducing model of the adelic Heisenberg datum $`\beta_s` for the adelic vacuum and the measure
$`\mu`, that is, the Banach space of integrable functions on $`\mathbb{A}^n` reproduced by
$`\beta_s(y, x) \cdot \operatorname{vac}(x - y)` with the $`L^1` norm. It depends on $`V` only
through the signs {lean}`s`. -/
abbrev spaceOfData (s : n → ℤˣ) : Type _ :=
  ReproducingModel (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
    (W.vacuumMeasure n) (W.adelicVacuum n)

/-- The *vacuum vector* of the space of data: the adelic vacuum, as a vector of $`\mathcal{S}(V)`.
-/
def dataVacuum (s : n → ℤˣ) : W.spaceOfData s :=
  ReproducingModel.vacuum

/-- The vacuum vector of the space of data is the adelic vacuum function. -/
@[simp]
theorem dataVacuum_apply (s : n → ℤˣ) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.dataVacuum s x = W.adelicVacuum n x :=
  ReproducingModel.vacuum_apply x

/-- The vacuum vector of the space of data is the reproducing model's vacuum vector:
{name}`dataVacuum` is defined to be it. -/
theorem dataVacuum_eq (s : n → ℤˣ) :
    W.dataVacuum s = ReproducingModel.vacuum
      (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
      (μ := W.vacuumMeasure n) (e := W.adelicVacuum n) :=
  (rfl)

/-- *The reproducing property at the vacuum*: $`\langle \operatorname{vac}, u \rangle = u(0)`. -/
@[simp]
theorem innerSL_dataVacuum (s : n → ℤˣ) (u : W.spaceOfData s) :
    ReproducingModel.innerSL (W.dataVacuum s) u = u 0 := by
  rw [dataVacuum_eq, ReproducingModel.innerSL_vacuum]

/-- The *vacuum vector of the space of data is nonzero*: it takes the value $`1` at $`0`. -/
theorem dataVacuum_ne_zero (s : n → ℤˣ) : W.dataVacuum s ≠ 0 :=
  ReproducingModel.vacuum_ne_zero

/-- The *Heisenberg representation* of the adelic Heisenberg datum on the space of data:
$`y \mapsto \varrho(y)`. -/
def dataHeisenbergRep (s : n → ℤˣ) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).Representation
      (W.spaceOfData s) :=
  ReproducingModel.heisenbergRep

/-- The Heisenberg representation on the space of data acts by the kernel times the translate:
$`(\varrho(y) f)(x) = \beta_s(y, x) \cdot f(x - y)`. -/
@[simp]
theorem dataHeisenbergRep_apply (s : n → ℤˣ) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.dataHeisenbergRep s y f x =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s y x * f (x - y) :=
  ReproducingModel.heisenbergRep_apply ..

/-- The Heisenberg representation of the space of data is the reproducing model's
Heisenberg representation: {name}`dataHeisenbergRep` is defined to be it. -/
theorem dataHeisenbergRep_eq (s : n → ℤˣ) :
    W.dataHeisenbergRep s = ReproducingModel.heisenbergRep
      (β := adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s)
      (μ := W.vacuumMeasure n) (e := W.adelicVacuum n) := by
  rfl

/-- *The reproducing property* of the space of data:
$`\langle \varrho(a) \operatorname{vac}, u \rangle = u(a)`. -/
@[simp]
theorem innerSL_dataHeisenbergRep_dataVacuum (s : n → ℤˣ)
    (a : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) (u : W.spaceOfData s) :
    ReproducingModel.innerSL (W.dataHeisenbergRep s a (W.dataVacuum s)) u = u a := by
  rw [dataVacuum_eq, dataHeisenbergRep_eq, ReproducingModel.innerSL_heisenbergRep_vacuum]

/-- The adelic Heisenberg datum on two finite vectors is the finite datum:
$`\beta_s(\operatorname{finVec}(x), \operatorname{finVec}(y)) = \beta_f(x, y) = \psi_0(\tfrac{1}{2} y^* x)`.
-/
theorem adelicHeisenbergDatum_finVec_finVec (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.finVec x) (W.finVec y) =
      W.finiteDatum n x y := by
  classical
  have h := (W.adelicOrthogonalSum s).apply_equiv_equiv (0, x) (0, y)
  rw [adelicOrthogonalSum_equiv, HeisenbergDatum.zero_apply, one_mul] at h
  rwa [W.finVec_eq_coordEquiv, W.finVec_eq_coordEquiv]

/-- The datum $`\beta_s(2y, \operatorname{finVec}(z))` only sees the finite part of {lean}`y`:
$`\beta_s(y + y, \operatorname{finVec}(z)) = \psi_0(z^*(\alpha^{-1}, y_f))`. -/
theorem adelicHeisenbergDatum_add_self_finVec (s : n → ℤˣ)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) (z : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (y + y) (W.finVec z) =
      W.selfDualAddChar (star z ⬝ᵥ (W.α⁻¹ • y.2)) := by
  -- Split `y` into its infinite part, which pairs trivially with `finVec z`, and `finVec(α⁻¹ y_f)`.
  set x := W.α⁻¹ • y.2
  have hy : y = (y.1, 0) + W.finVec x := by
    ext1
    · simp [finVec_apply]
    · simp [finVec_apply, x]
  have h_two : algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star z ⬝ᵥ (x + x)) = star z ⬝ᵥ x := by
    rw [dotProduct_add, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2,
      ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
  have h_real : adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s
      ((y.1, 0) + (y.1, 0)) (W.finVec z) = 1 := by
    simp [finVec_apply]
  rw [hy, add_add_add_comm, ← finVec_add, HeisenbergDatum.map_add_left, h_real, one_mul,
    adelicHeisenbergDatum_finVec_finVec, finiteDatum_apply, h_two]

/-- The adelic Heisenberg datum is trivial between a real vector and a finite vector. -/
theorem adelicHeisenbergDatum_realVec_finVec (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.realVec y) (W.finVec z) =
      1 := by
  classical
  have h := (W.adelicOrthogonalSum s).apply_equiv_equiv (y, 0) (0, z)
  rw [adelicOrthogonalSum_equiv, HeisenbergDatum.apply_zero, HeisenbergDatum.zero_apply,
    one_mul] at h
  rwa [W.realVec_eq_coordEquiv, W.finVec_eq_coordEquiv]

/-- The Heisenberg operators of a real vector and of a finite vector commute. -/
theorem dataHeisenbergRep_realVec_finVec_comm (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.realVec y) (W.dataHeisenbergRep s (W.finVec z) f) =
      W.dataHeisenbergRep s (W.finVec z) (W.dataHeisenbergRep s (W.realVec y) f) := by
  have h := (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).apply_mul_apply_swap
    (W.realVec y) (W.finVec z)
  rw [adelicHeisenbergDatum_realVec_finVec, one_mul] at h
  rw [HeisenbergDatum.Representation.apply_apply, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_realVec_finVec, h, add_comm]

/-! ### The finite operators and the finite part -/

/-- The *finite Heisenberg operator*
$`\varrho_f(z) = \operatorname{semi}(z) \cdot \varrho(\operatorname{finVec}(z))` of a finite adelic
vector {lean}`z` on the space of data. -/
def finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) :
    W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  (W.semichar z : ℂ) • W.dataHeisenbergRep s (W.finVec z)

/-- The *finite part* $`\mathcal{S}_f(V)` of the space of data: the linear span (not its closure) of
the vectors $`\varrho_f(z) \operatorname{vac}`, for $`z \in \mathbb{A}_f^n`. -/
def finitePart (s : n → ℤˣ) : Submodule ℂ (W.spaceOfData s) :=
  Submodule.span ℂ (Set.range fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z (W.dataVacuum s))

/-- The finite Heisenberg operator is the semicharacter times the Heisenberg operator of the
finite vector. -/
@[simp]
theorem finHeisenbergOp_apply (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.finHeisenbergOp s z f = (W.semichar z : ℂ) • W.dataHeisenbergRep s (W.finVec z) f := by
  simp [finHeisenbergOp]

/-- The finite Heisenberg operator of the zero vector is the identity. -/
@[simp]
theorem finHeisenbergOp_zero (s : n → ℤˣ) :
    W.finHeisenbergOp s (0 : n → 𝔸ᶠ[E]) = ContinuousLinearMap.id ℂ _ := by
  ext f
  simp [semichar_zero]

/-- The Heisenberg operator of a finite vector is the inverse semicharacter times the finite
Heisenberg operator:
$`\varrho(\operatorname{finVec}(z)) f = \operatorname{semi}(z)^{-1} \cdot \varrho_f(z) f`. -/
theorem dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.finVec z) f =
      (((W.semichar z)⁻¹ : Circle) : ℂ) • W.finHeisenbergOp s z f := by
  rw [finHeisenbergOp_apply, ← Circle.smul_def, ← Circle.smul_def, inv_smul_smul]

/-- A finite Heisenberg operator preserves norms: $`\|\varrho_f(z) f\| = \|f\|`. -/
theorem norm_finHeisenbergOp_apply (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    ‖W.finHeisenbergOp s z f‖ = ‖f‖ := by
  rw [finHeisenbergOp_apply, norm_smul, Circle.norm_coe, one_mul,
    HeisenbergDatum.Representation.norm_apply]

/-- The finite Heisenberg translates $`z \mapsto \varrho_f(z) f` of a vector depend continuously on
$`z`. -/
@[fun_prop]
theorem continuous_finHeisenbergOp_apply (s : n → ℤˣ) (f : W.spaceOfData s) :
    Continuous fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z f := by
  simp only [finHeisenbergOp_apply]
  exact (continuous_subtypeVal.comp W.continuous_semichar).smul
    ((W.dataHeisenbergRep s).continuous_apply_apply W.continuous_finVec continuous_const)

/-- The finite Heisenberg operators preserve the inner product:
$`\langle\varrho_f(z) f, \varrho_f(z) f'\rangle = \langle f, f'\rangle`. -/
theorem innerSL_finHeisenbergOp (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) (f f' : W.spaceOfData s) :
    ReproducingModel.innerSL (W.finHeisenbergOp s z f) (W.finHeisenbergOp s z f') =
      ReproducingModel.innerSL f f' := by
  simp only [finHeisenbergOp_apply, map_smulₛₗ, smul_apply, smul_eq_mul, dataHeisenbergRep_eq,
    ReproducingModel.innerSL_heisenbergRep, ← mul_assoc, RingHom.id_apply,
    Circle.coe_mul_conj, one_mul]

/-- *The finite Heisenberg operators represent $`\hat{O}^n`*:
$`\varrho_f(x) \varrho_f(y) = \varrho_f(x + y)` for integral vectors {lean}`x` and {lean}`y`. -/
theorem finHeisenbergOp_finHeisenbergOp_of_mem (s : n → ℤˣ) {x y : n → 𝔸ᶠ[E]}
    (hx : x ∈ piIntegralAdeles (𝓞 E) E n) (hy : y ∈ piIntegralAdeles (𝓞 E) E n)
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) = W.finHeisenbergOp s (x + y) f := by
  rw [mem_piIntegralAdeles] at hx hy
  -- the semicharacter is additive on `Ôⁿ`
  simp only [finHeisenbergOp_apply, map_smul, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_finVec_finVec, finiteDatum_apply, smul_smul, finVec_add,
    W.semichar_add_of_forall_mem hx hy, Circle.coe_mul]
  ring_nf

/-- *The composition law of the finite Heisenberg operators*: $`\varrho_f(x) \varrho_f(y)` is
$`\varrho_f(x + y)` times the scalar
$`\operatorname{semi}(x) \operatorname{semi}(y) \beta_f(x, y) / \operatorname{semi}(x + y)`. -/
theorem finHeisenbergOp_finHeisenbergOp (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) =
      ((W.semichar x * W.semichar y / W.semichar (x + y) : Circle) * W.finiteDatum n x y : ℂ) •
        W.finHeisenbergOp s (x + y) f := by
  simp only [finHeisenbergOp_apply, map_smul, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_finVec_finVec, smul_smul, finVec_add]
  congr 1
  have h := Circle.coe_ne_zero (W.semichar (x + y))
  rw [Circle.coe_div, Circle.coe_mul]
  field_simp

/-- *Twisted commutation of the finite Heisenberg operators*:
$`\varrho_f(x) \varrho_f(y) = \psi_0(y^* x) \cdot \varrho_f(y) \varrho_f(x)`, where
$`y^* x = \sum_i \operatorname{conj}(y_i) x_i`. -/
theorem finHeisenbergOp_finHeisenbergOp_eq_smul_swap (s : n → ℤˣ) (x y : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.finHeisenbergOp s x (W.finHeisenbergOp s y f) =
      (W.selfDualAddChar (star y ⬝ᵥ x) : ℂ) • W.finHeisenbergOp s y (W.finHeisenbergOp s x f) := by
  have hswap := (W.finiteDatum n).apply_mul_apply_swap x y
  simp only [finHeisenbergOp_apply, map_smul, HeisenbergDatum.Representation.apply_apply,
    adelicHeisenbergDatum_finVec_finVec, smul_smul, ← W.finiteDatum_sq]
  rw [add_comm (W.finVec y) (W.finVec x)]
  congr 1
  -- `ψ₀(y* x) = β_f(x, y)²`, and one copy of `β_f(x, y)` cancels `β_f(y, x)` by `hswap`
  calc _ = (W.semichar x * W.semichar y * W.finiteDatum n x y : ℂ) *
        (W.finiteDatum n x y * W.finiteDatum n y x) := by rw [hswap, mul_one]; ring
    _ = _ := by ring

open scoped Classical in
/-- *The vacuum coefficient*: $`\langle \varrho_f(y) \operatorname{vac}, \operatorname{vac} \rangle`
is $`1` if $`y \in \hat{O}^n` and $`0` otherwise. -/
theorem innerSL_finHeisenbergOp_dataVacuum (s : n → ℤˣ) (y : n → 𝔸ᶠ[E]) :
    ReproducingModel.innerSL (W.finHeisenbergOp s y (W.dataVacuum s)) (W.dataVacuum s) =
      if y ∈ piIntegralAdeles (𝓞 E) E n then 1 else 0 := by
  classical
  -- `⟨ϱ(finVec y) vac, vac⟩` is the value of the vacuum at `finVec y`, which is `semi(y)` on
  -- `Ôⁿ` and `0` off it.
  have hval : W.dataVacuum s (W.finVec y) = W.finiteVacuum n y := by
    rw [dataVacuum_apply, finVec_eq_coordEquiv, W.adelicVacuum_coordEquiv, Fock.gaussian_zero,
      one_mul]
  rw [finHeisenbergOp_apply, map_smulₛₗ, smul_apply, smul_eq_mul,
    innerSL_dataHeisenbergRep_dataVacuum, hval]
  split_ifs with hy
  · rw [W.finiteVacuum_of_mem hy, Circle.conj_coe_mul_self]
  · rw [W.finiteVacuum_of_notMem hy, mul_zero]

/-- The vacuum is fixed by the finite Heisenberg operators of integral vectors:
$`\varrho_f(y) \operatorname{vac} = \operatorname{vac}` for $`y \in \hat{O}^n`. -/
theorem finHeisenbergOp_dataVacuum (s : n → ℤˣ) {y : n → 𝔸ᶠ[E]}
    (hy : y ∈ piIntegralAdeles (𝓞 E) E n) :
    W.finHeisenbergOp s y (W.dataVacuum s) = W.dataVacuum s := by
  -- `ϱ_f(y) vac` and `vac` are unit vectors with `⟨ϱ_f(y) vac, vac⟩ = 1`.
  have hvac : ReproducingModel.innerSL (W.dataVacuum s) (W.dataVacuum s) = 1 := by
    rw [dataVacuum_eq, ReproducingModel.innerSL_vacuum, ReproducingModel.vacuum_apply_zero]
  refine ReproducingModel.eq_of_innerSL_eq_one ?_ hvac ?_
  · rw [W.innerSL_finHeisenbergOp, hvac]
  · simpa [hy] using W.innerSL_finHeisenbergOp_dataVacuum s y

/-- Translating by an integral vector moves a translate of the vacuum only by a scalar:
$`\varrho_f(z) \operatorname{vac} = (\operatorname{semi}(z) \operatorname{semi}(w) \beta_f(z, w) / \operatorname{semi}(z + w)) \cdot \varrho_f(z + w) \operatorname{vac}`
for $`w \in \hat{O}^n`. -/
theorem finHeisenbergOp_dataVacuum_eq_smul_add (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) {w : n → 𝔸ᶠ[E]}
    (hw : w ∈ piIntegralAdeles (𝓞 E) E n) :
    W.finHeisenbergOp s z (W.dataVacuum s) =
      ((W.semichar z * W.semichar w / W.semichar (z + w) : Circle) * W.finiteDatum n z w : ℂ) •
        W.finHeisenbergOp s (z + w) (W.dataVacuum s) := by
  rw [← finHeisenbergOp_finHeisenbergOp, W.finHeisenbergOp_dataVacuum s hw]

/-- The finite part is the span of the finite Heisenberg translates of the vacuum. -/
theorem finitePart_def (s : n → ℤˣ) :
    W.finitePart s = Submodule.span ℂ
      (Set.range fun z : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s z (W.dataVacuum s)) :=
  (rfl)

/-- The finite Heisenberg translates of the vacuum lie in the finite part. -/
theorem finHeisenbergOp_vacuum_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) :
    W.finHeisenbergOp s z (W.dataVacuum s) ∈ W.finitePart s :=
  Submodule.subset_span ⟨z, rfl⟩

/-- The vacuum lies in the finite part. -/
theorem dataVacuum_mem_finitePart (s : n → ℤˣ) : W.dataVacuum s ∈ W.finitePart s := by
  simpa [finHeisenbergOp_apply] using W.finHeisenbergOp_vacuum_mem_finitePart s 0

/-- *The finite part is stable under the finite Heisenberg operators*:
$`\varrho_f(z) f \in \mathcal{S}_f(V)` for $`f \in \mathcal{S}_f(V)`. -/
theorem finHeisenbergOp_mem_finitePart (s : n → ℤˣ) (z : n → 𝔸ᶠ[E]) {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) : W.finHeisenbergOp s z f ∈ W.finitePart s := by
  rw [finitePart_def] at hf
  refine Submodule.span_le (p := (W.finitePart s).comap (W.finHeisenbergOp s z).toLinearMap)
    |>.2 (Set.range_subset_iff.2 fun y ↦ ?_) hf
  -- `ϱ_f(z) ϱ_f(y) vac` is a multiple of `ϱ_f(z + y) vac`
  simpa only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    finHeisenbergOp_finHeisenbergOp] using
    Submodule.smul_mem _ _ (W.finHeisenbergOp_vacuum_mem_finitePart s (z + y))

/-- The finite Heisenberg translates $`\varrho_f(y) \operatorname{vac}` and
$`\varrho_f(y') \operatorname{vac}` of the vacuum are orthogonal if $`y - y' \notin \hat{O}^n`. -/
theorem innerSL_finHeisenbergOp_dataVacuum_eq_zero (s : n → ℤˣ) {y y' : n → 𝔸ᶠ[E]}
    (h : y - y' ∉ piIntegralAdeles (𝓞 E) E n) :
    ReproducingModel.innerSL (W.finHeisenbergOp s y (W.dataVacuum s))
      (W.finHeisenbergOp s y' (W.dataVacuum s)) = 0 := by
  -- apply the unitary `ϱ_f(-y')`: up to scalars the vectors become `ϱ_f(y - y') vac` and `vac`
  rw [← W.innerSL_finHeisenbergOp s (-y'), finHeisenbergOp_finHeisenbergOp,
    finHeisenbergOp_finHeisenbergOp, neg_add_cancel, neg_add_eq_sub,
    W.finHeisenbergOp_dataVacuum s (zero_mem _)]
  have h0 := W.innerSL_finHeisenbergOp_dataVacuum s (y - y')
  rw [ite_eq_right h] at h0
  simp only [map_smulₛₗ, FunLike.coe_smul, Pi.smul_apply, h0, smul_zero]

open scoped Classical in
/-- *The translates of the vacuum by representatives are orthonormal*: if {lean}`r` picks a
representative of each class of $`\mathbb{A}_f^n / \hat{O}^n`, then
$`\langle \varrho_f(r(q)) \operatorname{vac}, \varrho_f(r(q')) \operatorname{vac} \rangle` is $`1`
if $`q = q'` and $`0` otherwise. -/
theorem innerSL_finHeisenbergOp_rep_dataVacuum (s : n → ℤˣ)
    {r : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n → n → 𝔸ᶠ[E]}
    (hr : ∀ q, (r q : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) = q)
    (q q' : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) :
    ReproducingModel.innerSL (W.finHeisenbergOp s (r q) (W.dataVacuum s))
      (W.finHeisenbergOp s (r q') (W.dataVacuum s)) = if q = q' then 1 else 0 := by
  split_ifs with h
  · rw [h, W.innerSL_finHeisenbergOp, dataVacuum_eq, ReproducingModel.innerSL_vacuum,
      ReproducingModel.vacuum_apply_zero]
  · refine W.innerSL_finHeisenbergOp_dataVacuum_eq_zero s fun hmem ↦ h ?_
    rw [← hr q, ← hr q']
    exact QuotientAddGroup.eq_iff_sub_mem.2 hmem

/-- *The translates of the vacuum by representatives span the finite part*: if {lean}`r` picks a
representative of each class of $`\mathbb{A}_f^n / \hat{O}^n`, the vectors
$`\varrho_f(r(q)) \operatorname{vac}` span $`\mathcal{S}_f(V)`. -/
theorem span_finHeisenbergOp_rep_dataVacuum (s : n → ℤˣ)
    {r : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n → n → 𝔸ᶠ[E]}
    (hr : ∀ q, (r q : (n → 𝔸ᶠ[E]) ⧸ piIntegralAdeles (𝓞 E) E n) = q) :
    Submodule.span ℂ (Set.range fun q ↦ W.finHeisenbergOp s (r q) (W.dataVacuum s)) =
      W.finitePart s := by
  rw [finitePart_def]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun q ↦
    Submodule.subset_span ⟨r q, rfl⟩)) (Submodule.span_le.2 ?_)
  -- `ϱ_f(z) vac` is a multiple of `ϱ_f(r z) vac`, since `r z - z ∈ Ôⁿ` fixes the vacuum
  rintro _ ⟨z, rfl⟩
  have hmem : r z - z ∈ piIntegralAdeles (𝓞 E) E n := QuotientAddGroup.eq_iff_sub_mem.1 (hr z)
  have h := W.finHeisenbergOp_dataVacuum_eq_smul_add s z hmem
  rw [add_sub_cancel] at h
  rw [SetLike.mem_coe]
  beta_reduce
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(z : _ ⧸ _), rfl⟩)

/-- A Heisenberg translate split along the real and finite coordinates:
$`\varrho(\kappa y, \alpha z) f = \operatorname{semi}(z)^{-1} \cdot \varrho(\operatorname{realVec}(y)) \varrho_f(z) f`.
-/
theorem dataHeisenbergRep_coordEquiv (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ)
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataHeisenbergRep s (W.coordEquiv (y, z)) f =
      (((W.semichar z)⁻¹ : Circle) : ℂ) • W.dataHeisenbergRep s (W.realVec y)
        (W.finHeisenbergOp s z f) := by
  rw [← map_smul, ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
    HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_realVec_finVec,
    realVec_add_finVec, one_smul]

/-! ### Real insertion -/

/-- The *real insertion*: for $`v` in the Fock space of the real coordinates and
$`f \in \mathcal{S}(V)`, the vector
$`v \otimes f = \int v(y) \cdot \varrho(\operatorname{realVec}(y)) f \, d\mu_{\infty}(y)`, as a
bounded bilinear map. It is the integrated action of the Fock model along the restriction of the
Heisenberg representation of the space of data to the real summand of the orthogonal sum. -/
def realIntegrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] :
    ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) →L[ℂ]
      W.spaceOfData s →L[ℂ] W.spaceOfData s :=
  by
  classical
  exact ((W.dataHeisenbergRep s).restrictLeft (W.adelicOrthogonalSum s)).integrated _ _

/-- The *real projection* $`pr_{\infty} f = e_{\infty} \otimes f`: the real insertion of the
Gaussian $`e_{\infty}`, the vacuum vector of the Fock space of the real coordinates. -/
def projReal (s : n → ℤˣ) : W.spaceOfData s →L[ℂ] W.spaceOfData s := by
  classical
  exact (W.realIntegrated s) ReproducingModel.vacuum

/-- Restricting the Heisenberg representation of the reproducing model of the space of data to the
real summand of the orthogonal-sum splitting acts along the real vectors: the restriction at a real
coordinate {lean}`y` is the Heisenberg operator at $`\operatorname{realVec}(y)`. The representation
of the space of data {name}`TauCeti.WeilData.dataHeisenbergRep` is defined to be this reproducing
model's representation, so this one statement serves both. It carries no global {attr}`@[simp]` tag:
the more general {name}`HeisenbergDatum.Representation.restrictLeft_apply` already rewrites the
left-hand side in a full {tactic}`simp`, so the lemma is used through targeted {tactic}`simp only`
at its consumers instead. -/
theorem heisenbergRep_restrictLeft_adelicOrthogonalSum_apply (s : n → ℤˣ)
    [DecidableEq (InfinitePlace E)] (y : InfinitePlace E × n → ℂ) (f : W.spaceOfData s) :
    (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)) y f =
      W.dataHeisenbergRep s (W.realVec y) f := by
  ext x
  rw [HeisenbergDatum.Representation.restrictLeft_apply, ReproducingModel.heisenbergRep_apply,
    ← W.dataHeisenbergRep_apply, adelicOrthogonalSum_equiv, coordEquiv_apply, finCoord_apply,
    smul_zero, ← realVec_apply]

/-- The real insertion is the integrated action, along the real summand of the orthogonal-sum
splitting, of the reproducing model's Heisenberg representation:
$`v \otimes f = \int v(y) \cdot \varrho(\varphi(y, 0)) f \, d\mu_{\infty}(y)`. This is the
definition of {name}`realIntegrated` once the decidability instance it is built under is the
classical one, as in {forward}`projReal_apply`. -/
theorem realIntegrated_eq_restrictLeft_integrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).integrated
        (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)) v f := by
  obtain rfl : ‹DecidableEq (InfinitePlace E)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The real insertion is the integral of the Heisenberg translates along the real vectors:
$`(v \otimes f) = \int v(y) \cdot \varrho(\operatorname{realVec}(y)) f \, d\mu_{\infty}(y)`. -/
theorem realIntegrated_apply (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s v f =
      ∫ y, v y • W.dataHeisenbergRep s (W.realVec y) f ∂(Fock.measure (InfinitePlace E × n)) := by
  rw [W.realIntegrated_eq_restrictLeft_integrated,
    HeisenbergDatum.Representation.integrated_apply]
  congr 1
  ext y
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply]

/-- Applying a bounded operator {lean}`T` to the real insertion $`v \otimes f` gives the integral
along the real vectors of the operator applied to the Heisenberg translates of {lean}`f`:
$`T(v \otimes f) = \int v(y) \cdot T(\varrho(\operatorname{realVec}(y)) f) \, d\mu_{\infty}(y)`,
where $`\varrho` is the Heisenberg representation of the space of data. -/
theorem map_realIntegrated_eq_integral_realVec (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s)
    (T : W.spaceOfData s →L[ℂ] X) :
    T (W.realIntegrated s v f) =
      ∫ y, v y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  have h := (ReproducingModel.heisenbergRep.restrictLeft (W.adelicOrthogonalSum s)).map_integrated
    (μ := Fock.measure (InfinitePlace E × n)) (e := Fock.gaussian (InfinitePlace E × n)) T v f
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply] at h
  rw [W.realIntegrated_eq_restrictLeft_integrated]
  exact h

/-- The real projection is the real insertion of the Gaussian vacuum of the Fock space of the
real coordinates: $`pr_{\infty} f = e_{\infty} \otimes f`. -/
@[simp]
theorem projReal_apply (s : n → ℤˣ) [DecidableEq (InfinitePlace E)] (f : W.spaceOfData s) :
    W.projReal s f = W.realIntegrated s ReproducingModel.vacuum f := by
  obtain rfl : ‹DecidableEq (InfinitePlace E)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- Applying a bounded operator {lean}`T` to the real projection gives the Gaussian integral along
the real vectors of {lean}`T` applied to the Heisenberg translates of {lean}`f`:
$`T(pr_{\infty} f) = \int e(y) \cdot T(\varrho(\operatorname{realVec}(y)) f) \, d\mu_{\infty}(y)`,
for {lean}`T` with values in a Banach space.
-/
theorem map_projReal_eq_integral_realVec (s : n → ℤˣ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : W.spaceOfData s →L[ℂ] X) (f : W.spaceOfData s) :
    T (W.projReal s f) =
      ∫ y, Fock.gaussian (InfinitePlace E × n) y • T (W.dataHeisenbergRep s (W.realVec y) f)
        ∂(Fock.measure (InfinitePlace E × n)) := by
  classical
  rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
  simp_rw [ReproducingModel.vacuum_apply]

/-- The real insertion commutes with the finite Heisenberg operators:
$`v \otimes \varrho_f(z) f = \varrho_f(z) (v \otimes f)`. -/
theorem realIntegrated_finHeisenbergOp (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (z : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.realIntegrated s v (W.finHeisenbergOp s z f) =
      W.finHeisenbergOp s z (W.realIntegrated s v f) := by
  rw [realIntegrated_eq_restrictLeft_integrated, realIntegrated_eq_restrictLeft_integrated]
  refine (HeisenbergDatum.Representation.map_integrated_of_intertwines _ _ v f
    fun y f ↦ ?_).symm
  simp only [W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply, finHeisenbergOp_apply,
    map_smul, W.dataHeisenbergRep_realVec_finVec_comm]

/-- The real insertion of a Fock translate $`\varrho(y) v` is the real Heisenberg operator of
{lean}`y` applied to the real insertion of {lean}`v`:
$`\varrho(y) v \otimes f = \varrho(\operatorname{realVec}(y)) (v \otimes f)`. -/
theorem realIntegrated_heisenbergRep (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (y : InfinitePlace E × n → ℂ)
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.realIntegrated s (ReproducingModel.heisenbergRep y v) f =
      W.dataHeisenbergRep s (W.realVec y) (W.realIntegrated s v f) := by
  rw [realIntegrated_eq_restrictLeft_integrated, realIntegrated_eq_restrictLeft_integrated,
    HeisenbergDatum.Representation.integrated_heisenbergRep,
    W.heisenbergRep_restrictLeft_adelicOrthogonalSum_apply]

/-- $`\varrho(x)` acts on $`v \otimes f` as the Fock translation of {lean}`v` by the real
coordinates $`\kappa^{-1} x_{\infty}` of {lean}`x`, tensored with the finite translation of
{lean}`f` by $`x_f`:
$`\varrho(x) (v \otimes f) = \varrho(\kappa^{-1} x_{\infty}) v \otimes \varrho(0, x_f) f`. -/
theorem dataHeisenbergRep_realIntegrated (s : n → ℤˣ) [DecidableEq (InfinitePlace E)]
    (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.dataHeisenbergRep s x (W.realIntegrated s v f) =
      W.realIntegrated s (ReproducingModel.heisenbergRep (W.realCoord.symm x.1) v)
        (W.dataHeisenbergRep s (0, x.2) f) := by
  conv_lhs => rw [← W.coordEquiv.apply_symm_apply x, coordEquiv_symm_apply]
  rw [dataHeisenbergRep_coordEquiv, ← realIntegrated_finHeisenbergOp, ← map_smul, ← map_smul,
    ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, finVec_apply, finCoord_symm_apply,
    smul_inv_smul, realIntegrated_heisenbergRep]

/-- *The values of the real projection*:
$`(pr_{\infty} f)(\kappa y, \alpha z) = e_{\infty}(y) \cdot f(0, \alpha z)`, for the Gaussian
$`e_{\infty}` of the Fock model of the real coordinates. -/
theorem projReal_apply_coordEquiv (s : n → ℤˣ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.projReal s f (W.coordEquiv (y, z)) =
      Fock.gaussian (InfinitePlace E × n) y * f (W.finVec z) := by
  classical
  rw [projReal_apply, realIntegrated_eq_restrictLeft_integrated,
    (W.adelicOrthogonalSum s).integrated_eq_tmul_restriction
      (μ₂ := finiteVectorMeasure (𝓞 E) E n),
    ← W.adelicOrthogonalSum_equiv s,
    HeisenbergDatum.OrthogonalSum.tmul_apply]
  simp [finVec_eq_coordEquiv]

/-- The real projection fixes the vacuum: $`pr_{\infty} \operatorname{vac} = \operatorname{vac}`. -/
@[simp]
theorem projReal_dataVacuum (s : n → ℤˣ) : W.projReal s (W.dataVacuum s) = W.dataVacuum s := by
  classical
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [projReal_apply_coordEquiv, dataVacuum_apply, dataVacuum_apply, finVec_eq_coordEquiv,
    adelicVacuum_coordEquiv, adelicVacuum_coordEquiv, Fock.gaussian_zero, one_mul]

/-- The real projection is idempotent: $`pr_{\infty} (pr_{\infty} f) = pr_{\infty} f`. -/
@[simp]
theorem projReal_projReal (s : n → ℤˣ) (f : W.spaceOfData s) :
    W.projReal s (W.projReal s f) = W.projReal s f := by
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [projReal_apply_coordEquiv, projReal_apply_coordEquiv, finVec_eq_coordEquiv,
    projReal_apply_coordEquiv, Fock.gaussian_zero, one_mul, finVec_eq_coordEquiv]

/-- *The real projection fixes the finite part*: $`pr_{\infty} f = f` for $`f \in \mathcal{S}_f(V)`.
-/
theorem projReal_eq_self_of_mem_finitePart (s : n → ℤˣ) {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) : W.projReal s f = f := by
  classical
  rw [finitePart_def] at hf
  refine LinearMap.eqOn_span (f := (W.projReal s).toLinearMap) (g := LinearMap.id) ?_ hf
  -- `pr_∞` commutes with `ϱ_f(z)` and fixes the vacuum
  rintro _ ⟨z, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, LinearMap.id_apply]
  rw [projReal_apply, realIntegrated_finHeisenbergOp, ← projReal_apply, projReal_dataVacuum]

end WeilData

end TauCeti
