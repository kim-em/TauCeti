/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import TauCeti.Analysis.HeisenbergModel.SelfDualLattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Fourier.CompactAbelian
import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta functionals on a reproducing model

Let $`\beta` be a Heisenberg datum on a locally compact abelian group $`W` with a vacuum $`e` for a
Haar measure $`\mu`, and let $`M(\beta, e)` be its reproducing model, with Heisenberg operators
$`\varrho x`. Let $`\varphi`, an additive homomorphism from $`I` to $`W`, be a self-dual lattice of
$`\beta` ({name}`TauCeti.HeisenbergDatum.IsSelfDualLattice`, in
{module}`TauCeti.Analysis.HeisenbergModel.SelfDualLattice`) with $`W / \Lambda` compact,
$`\Lambda = \varphi(I)`, and fix a right-invariant probability measure $`\nu` on $`W / \Lambda`. A
_theta functional_ is a bounded linear form $`\theta` on the model that is invariant under the
operators $`\varrho(\varphi(\gamma))` and normalised so that the mean of
$`|\theta(\varrho(x, e))|^2` over $`x \in W / \Lambda` is $`1`. This file proves:

* _summation_: for bounded forms $`\mathcal{l}`, $`\mathcal{l}'` invariant under
  $`\varrho(\varphi(\gamma))` and $`c` the mean of
  $`\mathcal{l}(\varrho(x, e)) \cdot \operatorname{conj}(\mathcal{l}'(\varrho(x, e)))`, the series
  $`\sum_\gamma c \cdot \langle f', \varrho(\varphi(\gamma), f)\rangle` converges absolutely to
  $`\mathcal{l}(f) \cdot \operatorname{conj}(\mathcal{l}'(f'))`;
* _existence and uniqueness_: theta functionals exist, and every invariant bounded form is the
  multiple of a theta functional $`\theta` by the mean of
  $`\mathcal{l}(\varrho(x, e)) \cdot \operatorname{conj}(\theta(\varrho(x, e)))`;
* _theta functions_: for a theta functional $`\theta`, $`f` is determined by
  $`x \mapsto \theta(\varrho(x, f))`, this function satisfies
  $`\theta(\varrho(x + \varphi(\gamma), f)) = \beta(x, \varphi(\gamma)) \cdot \theta(\varrho(x, f))`,
  and $`\langle f, f'\rangle` is the mean of
  $`\theta(\varrho(x, f')) \cdot \operatorname{conj}(\theta(\varrho(x, f)))`, over $`W / \Lambda`
  and more generally over any group that covers $`W / \Lambda`;
* _transport_: let $`a`, an additive map from $`W'` to $`W`, be a continuous homomorphism with
  $`a(W') + \Lambda = W`, carrying a lattice $`\Lambda' = \varphi'(I')` of a second Heisenberg datum
  $`\beta'` into $`\Lambda`, and $`T` a map between the models that intertwines $`\varrho x` with
  $`\varrho(a(x))` and carries the vacuum to a vector $`u` with $`\langle u, u\rangle = 1`. Then for
  a theta functional $`\theta` of $`\Lambda` and $`\sigma` the identity or complex conjugation,
  $`f \mapsto \sigma(\theta(T(f)))` is a theta functional of $`\Lambda'`. Together with uniqueness
  up to a phase, this compares the theta functionals of two models related by a change of
  coordinates.

The proof of the summation formula is Fourier inversion at $`0` on the compact group $`W / \Lambda`
({name}`AddChar.hasSum_addChar_mul`) for the function
$`x \mapsto \ell(\varrho(x, f)) \cdot \operatorname{conj}(\ell'(\varrho(x, f')))`, whose Fourier
coefficients are $`c \cdot \langle f', \varrho(\varphi(\gamma), f)\rangle` by Schur's lemma for the
invariant form obtained by averaging over $`W / \Lambda`
({name}`TauCeti.ReproducingModel.integral_form_eq_mul_innerSL`). The coefficients are summable by
Wiener's bound ({name}`TauCeti.ReproducingModel.summable_norm_innerSL`). Existence follows by
averaging the coefficients $`\langle u, \varrho(\varphi(\gamma), f)\rangle` over the lattice. The
mean over a cover $`G \to W / \Lambda` is computed from the same expansion: the integrand at $`g` is
the Fourier series
$`\sum_\gamma \beta(\varphi(\gamma), x)^2 \cdot \langle f, \varrho(\varphi(\gamma), f')\rangle` at a
lift $`x` of $`g`, by the commutation relation
$`\varrho(\varphi(\gamma)) \varrho(x) = \beta(\varphi(\gamma), x)^2 \cdot \varrho(x) \varrho(\varphi(\gamma))`,
and only its constant term survives integration ({name}`AddChar.tsum_eq_integral_tsum_smul`).
Transport reduces to this mean, along the cover $`W' / \Lambda' \to W / \Lambda` induced by $`a`.

## Main definitions

* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant`: bounded forms invariant under
  $`\varrho(\varphi(\gamma))`.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional`: theta functionals.
* {forward}`TauCeti.ReproducingModel.latticeSum`: the invariant form
  $`f \mapsto \sum_\gamma \langle u, \varrho(\varphi(\gamma), f)\rangle`.

## Main results

* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.hasSum_mul_innerSL`,
  {forward}`TauCeti.ReproducingModel.IsThetaFunctional.hasSum_innerSL`: the summation formula.
* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.apply_heisenbergRep_add`: quasi-periodicity.
* {forward}`TauCeti.ReproducingModel.exists_isThetaFunctional`: theta functionals exist.
* {forward}`TauCeti.ReproducingModel.isThetaFunctional_evalCLM_zero`: on a trivial group, evaluation
  at $`0` is a theta functional.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`: invariant bounded forms are
  multiples of a theta functional.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.injective_apply_heisenbergRep`: a vector is
  determined by its theta function.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`: the inner product is
  the mean of the product of theta functions.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.isThetaFunctional_iff_exists_smul`: theta
  functionals are unique up to a scalar of modulus one.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral_of_lift`: the inner
  product is the mean of the product of theta functions along any cover of $`W / \Lambda`.
* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.transport`,
  {forward}`TauCeti.ReproducingModel.IsThetaFunctional.transport`: transport of invariant forms and
  of theta functionals along an intertwining map.

## Attribution

Adapted from New.Space.IsRatInvariant, New.Space.IsThetaFunctional,
New.Space.summable\_modelInner, New.Space.IsRatInvariant.isContPeriodic,
New.Space.IsRatInvariant.quotMean\_eq\_mul\_modelInner, New.Space.IsRatInvariant.hasSum\_modelInner,
New.Space.exists\_isThetaFunctional, New.Space.IsThetaFunctional.exists\_eq\_apply\_smul,
New.Space.IsThetaFunctional.eq\_smul, New.Space.IsThetaFunctional.injective\_apply\_heisenbergOp,
New.Space.apply\_vecAtPoint\_add and New.Space.dataInner\_eq\_quotMean in
src/Lib/Weil/Construction/AdelicRepresentation.lean of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There they are stated for the lattice $`x^{-1} E^n` of a
hermitian space over a CM field; here they are stated for a self-dual lattice of any Heisenberg
datum. The statement of transport is that of New.Space.IsThetaFunctional.comp in
src/Lib/Weil/Construction/AdelicRepresentation.lean of grh-lean (commit
72fead102f663d5c7a407964a13dc0cf9d977207), for spaces of data of hermitian spaces; here it is
stated for reproducing models, and proved through the mean along a cover.

## References

The theory of theta functionals formalised here (existence and uniqueness up to a scalar, the
summation formula, and the reading of a vector as its theta function) is due to Weil and Mumford:

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.
* D. Mumford, _On the equations defining abelian varieties. I_, Invent. Math. 1 (1966), 287–354.
* D. Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {I : Type*} [AddCommGroup I]

namespace ReproducingModel

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ}
  [μ.IsAddHaarMeasure] [he : β.IsVacuum μ e] {φ : I →+ W}

/-! ### Invariant forms and theta functionals -/

variable (φ) in
/-- A bounded form {lean}`ℓ` on the reproducing model is *invariant under the lattice* $`\varphi(I)`
when $`\ell(\varrho(\varphi(\gamma), v)) = \ell(v)` for every $`\gamma` and $`v`. -/
def IsLatticeInvariant (ℓ : ReproducingModel β μ e →L[ℂ] ℂ) : Prop :=
  ∀ γ v, ℓ (heisenbergRep (φ γ) v) = ℓ v

/-- A bounded form is invariant under the lattice exactly when
$`\ell(\varrho(\varphi(\gamma), v)) = \ell(v)` for every $`\gamma` and $`v`. -/
theorem isLatticeInvariant_iff {ℓ : ReproducingModel β μ e →L[ℂ] ℂ} :
    IsLatticeInvariant φ ℓ ↔ ∀ γ v, ℓ (heisenbergRep (φ γ) v) = ℓ v :=
  Iff.rfl

variable (φ) in
/-- A *theta functional* for the lattice $`\varphi(I)` and the measure {lean}`ν` on
$`W / \varphi(I)`: a bounded form {lean}`θ` invariant under the lattice with
$`\int \|\theta(\varrho(x, e))\|^2 \, d\nu(x) = 1`, the integrand being evaluated at a
representative $`x` of each class. -/
structure IsThetaFunctional (ν : Measure (W ⧸ φ.range)) (θ : ReproducingModel β μ e →L[ℂ] ℂ) :
    Prop where
  /-- A theta functional is invariant under the lattice. -/
  isLatticeInvariant : IsLatticeInvariant φ θ
  /-- The mean of $`\|\theta(\varrho(x, e))\|^2` over $`W / \varphi(I)` is $`1`. -/
  integral_norm_sq_eq_one : ∫ q, ‖θ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν = 1

/-- On a trivial group, evaluation at $`0` is a theta functional for every probability measure on
the quotient. -/
theorem isThetaFunctional_evalCLM_zero [Subsingleton W] (ν : Measure (W ⧸ φ.range))
    [IsProbabilityMeasure ν] :
    IsThetaFunctional φ ν (evalCLM 0 : ReproducingModel β μ e →L[ℂ] ℂ) where
  isLatticeInvariant := isLatticeInvariant_iff.2 fun γ v ↦ by
    rw [Subsingleton.elim (φ γ) 0, HeisenbergDatum.Representation.zero_apply]
  integral_norm_sq_eq_one := by
    simp only [Subsingleton.elim (Quotient.out _) (0 : W),
      HeisenbergDatum.Representation.zero_apply, evalCLM_apply, vacuum_apply_zero, norm_one,
      one_pow, integral_const, probReal_univ, one_smul]

namespace IsLatticeInvariant

variable {ℓ ℓ' : ReproducingModel β μ e →L[ℂ] ℂ}

/-- A form invariant under the lattice takes the same value at $`\varrho(\varphi(\gamma), v)` and at
{lean}`v`. -/
@[simp]
theorem apply_heisenbergRep (hℓ : IsLatticeInvariant φ ℓ) (γ : I) (v : ReproducingModel β μ e) :
    ℓ (heisenbergRep (φ γ) v) = ℓ v :=
  hℓ γ v

/-- The sum of two forms invariant under the lattice is invariant under the lattice. -/
theorem add (hℓ : IsLatticeInvariant φ ℓ) (hℓ' : IsLatticeInvariant φ ℓ') :
    IsLatticeInvariant φ (ℓ + ℓ') :=
  isLatticeInvariant_iff.2 fun γ v ↦ by
    simp [hℓ.apply_heisenbergRep, hℓ'.apply_heisenbergRep]

/-- A scalar multiple of a form invariant under the lattice is invariant under the lattice. -/
theorem smul (hℓ : IsLatticeInvariant φ ℓ) (c : ℂ) : IsLatticeInvariant φ (c • ℓ) :=
  isLatticeInvariant_iff.2 fun γ v ↦ by simp [hℓ.apply_heisenbergRep]

/-- *Quasi-periodicity*: for a form invariant under the lattice,
$`\ell(\varrho(x + \varphi(\gamma), v)) = \beta(x, \varphi(\gamma)) \cdot \ell(\varrho(x, v))`. -/
theorem apply_heisenbergRep_add (hℓ : IsLatticeInvariant φ ℓ) (γ : I) (x : W)
    (v : ReproducingModel β μ e) :
    ℓ (heisenbergRep (x + φ γ) v) = β x (φ γ) * ℓ (heisenbergRep x v) := by
  have h := congrArg ℓ (heisenbergRep.apply_apply (φ γ) x v)
  rw [hℓ.apply_heisenbergRep, map_smul, smul_eq_mul, add_comm] at h
  rw [h, ← mul_assoc, β.apply_mul_apply_swap, one_mul]

/-- For forms {lean}`ℓ`, {lean}`ℓ'` invariant under the lattice,
$`x \mapsto \ell(\varrho(x, f)) \cdot \operatorname{conj}(\ell'(\varrho(x, f')))` is invariant under
translation by the lattice. -/
theorem apply_mul_conj_add (hℓ : IsLatticeInvariant φ ℓ) (hℓ' : IsLatticeInvariant φ ℓ')
    (f f' : ReproducingModel β μ e) (x v : W) (hv : v ∈ φ.range) :
    ℓ (heisenbergRep (x + v) f) * conj (ℓ' (heisenbergRep (x + v) f')) =
      ℓ (heisenbergRep x f) * conj (ℓ' (heisenbergRep x f')) := by
  obtain ⟨γ, rfl⟩ := hv
  rw [hℓ.apply_heisenbergRep_add, hℓ'.apply_heisenbergRep_add, β.mul_mul_conj_mul]

/-- The function $`q \mapsto \ell(\varrho(x, f)) \cdot \operatorname{conj}(\ell'(\varrho(x, f')))`,
$`x` the representative of $`q`, is continuous on $`W / \varphi(I)`. -/
theorem continuous_apply_mul_conj (hℓ : IsLatticeInvariant φ ℓ) (hℓ' : IsLatticeInvariant φ ℓ')
    (f f' : ReproducingModel β μ e) :
    Continuous fun q : W ⧸ φ.range ↦
      ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ' (heisenbergRep (Quotient.out q) f')) :=
  QuotientAddGroup.continuous_apply_out
    ((ℓ.continuous.comp (heisenbergRep.continuous_apply_apply continuous_id continuous_const)).mul
      (Complex.continuous_conj.comp
        (ℓ'.continuous.comp (heisenbergRep.continuous_apply_apply continuous_id continuous_const))))
    (hℓ.apply_mul_conj_add hℓ' f f')

variable [LocallyCompactSpace W] [OpensMeasurableSpace (W ⧸ φ.range)]
  [MeasurableAdd (W ⧸ φ.range)] {ν : Measure (W ⧸ φ.range)} [IsFiniteMeasure ν]
  [ν.IsAddRightInvariant]

/-- *The mean of an invariant pair of forms*: for forms {lean}`ℓ`, {lean}`ℓ'` invariant under the
lattice $`\varphi(I)` and a finite right-invariant measure on $`W / \varphi(I)`, the mean over
$`W / \varphi(I)` of
$`\mathcal{l}(\varrho(x, f)) \cdot \operatorname{conj}(\mathcal{l}'(\varrho(x, f')))` is
$`c \cdot \langle f', f\rangle`, where $`c` is the same mean for $`f = f' = e`. -/
theorem integral_eq_mul_innerSL (hℓ : IsLatticeInvariant φ ℓ)
    (hℓ' : IsLatticeInvariant φ ℓ') (f f' : ReproducingModel β μ e) :
    ∫ q, ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ' (heisenbergRep (Quotient.out q) f')) ∂ν =
      (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν) * innerSL f' f := by
  -- Schur's lemma for the forms `(v, w) ↦ conj (ℓ' (ϱ x v)) · ℓ (ϱ x w)`.
  let B (q : W ⧸ φ.range) : ReproducingModel β μ e →L⋆[ℂ] ReproducingModel β μ e →L[ℂ] ℂ :=
    (_root_.innerSL ℂ (E := ℂ)).bilinearComp (ℓ' ∘L heisenbergRep (Quotient.out q))
      (ℓ ∘L heisenbergRep (Quotient.out q))
  have hB (q : W ⧸ φ.range) (v w : ReproducingModel β μ e) :
      B q v w =
        ℓ (heisenbergRep (Quotient.out q) w) * conj (ℓ' (heisenbergRep (Quotient.out q) v)) := by
    simp [B, mul_comm]
  have h := integral_form_eq_mul_innerSL (ν := ν) B
    (fun v w ↦ by
      -- The integrand is continuous and bounded by `‖ℓ‖ ‖w‖ ‖ℓ'‖ ‖v‖`.
      simpa only [hB] using Integrable.of_bound
        (hℓ.continuous_apply_mul_conj hℓ' w v).aestronglyMeasurable (‖ℓ‖ * ‖w‖ * (‖ℓ'‖ * ‖v‖))
        (.of_forall fun q ↦ by
          rw [norm_mul, Complex.norm_conj]
          gcongr <;> exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
            (by rw [heisenbergRep.norm_apply])))
    (fun x v w ↦ ?_) f' f
  · simpa only [hB] using h
  -- Invariance: the factors `β (x', x)` cancel, and the mean is invariant under translation.
  simp only [hB]
  have h_shift (q : W ⧸ φ.range) :
      ℓ (heisenbergRep (Quotient.out q) (heisenbergRep x w)) *
          conj (ℓ' (heisenbergRep (Quotient.out q) (heisenbergRep x v))) =
        ℓ (heisenbergRep (Quotient.out (q + (x : W ⧸ φ.range))) w) *
          conj (ℓ' (heisenbergRep (Quotient.out (q + (x : W ⧸ φ.range))) v)) := by
    rw [heisenbergRep.apply_apply, heisenbergRep.apply_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, β.mul_mul_conj_mul, QuotientAddGroup.add_mk_eq_mk_out_add,
      QuotientAddGroup.apply_out_mk
        (f := fun y ↦ ℓ (heisenbergRep y w) * conj (ℓ' (heisenbergRep y v)))
        (hℓ.apply_mul_conj_add hℓ' w v)]
  simp only [h_shift]
  exact integral_add_right_eq_self (fun q : W ⧸ φ.range ↦
    ℓ (heisenbergRep (Quotient.out q) w) * conj (ℓ' (heisenbergRep (Quotient.out q) v))) _

end IsLatticeInvariant

/-! ### Lattice sums -/

variable [LocallyCompactSpace W] [T2Space W]

/-- The *lattice sum* of {lean}`u` in the model, for {lean}`φ` with finite preimages of compact
sets: the bounded form $`f \mapsto \sum_\gamma \langle u, \varrho(\varphi(\gamma), f)\rangle`. It is
invariant under the lattice when the lattice is isotropic
({forward}`isLatticeInvariant_latticeSum`). -/
def latticeSum (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite) (u : ReproducingModel β μ e) :
    ReproducingModel β μ e →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := ∑' γ, innerSL u (heisenbergRep (φ γ) f)
      map_add' f g := by
        simp only [map_add]
        exact (summable_norm_innerSL hφ u f).of_norm.tsum_add
          (summable_norm_innerSL hφ u g).of_norm
      map_smul' c f := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
    (exists_summable_norm_innerSL_and_tsum_le hφ u).choose fun f ↦
      (norm_tsum_le_tsum_norm (summable_norm_innerSL hφ u f)).trans
        ((exists_summable_norm_innerSL_and_tsum_le hφ u).choose_spec f).2

/-- The lattice sum of {lean}`u` at {lean}`f` is
$`\sum_\gamma \langle u, \varrho(\varphi(\gamma), f)\rangle`. -/
@[simp]
theorem latticeSum_apply (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (u f : ReproducingModel β μ e) :
    latticeSum hφ u f = ∑' γ, innerSL u (heisenbergRep (φ γ) f) :=
  (rfl)

/-- For an isotropic lattice, the lattice sum of {lean}`u` is invariant under the lattice:
translating by $`\varphi a` reindexes the series, the factors $`\beta(\varphi(\gamma), \varphi(a))`
being $`1`. -/
theorem isLatticeInvariant_latticeSum (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (hβ : ∀ a b, β (φ a) (φ b) = 1) (u : ReproducingModel β μ e) :
    IsLatticeInvariant φ (latticeSum hφ u) := isLatticeInvariant_iff.2 fun a f ↦ by
  simp only [latticeSum_apply, heisenbergRep.apply_apply, hβ, one_smul, ← map_add]
  exact (Equiv.addRight a).tsum_eq fun γ ↦ innerSL u (heisenbergRep (φ γ) f)

/-! ### The summation formula -/

variable [CompactSpace (W ⧸ φ.range)] [OpensMeasurableSpace (W ⧸ φ.range)]
  [MeasurableAdd (W ⧸ φ.range)] {ν : Measure (W ⧸ φ.range)} [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant]

omit [LocallyCompactSpace W] [T2Space W] [CompactSpace (W ⧸ φ.range)]
  [OpensMeasurableSpace (W ⧸ φ.range)] [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- The mean of $`\mathcal{l}(\varrho(x, f)) \cdot \operatorname{conj}(\mathcal{l}(\varrho(x, f)))`
is the mean of $`\|\ell(\varrho(x, f))\|^2`, as a complex number. -/
theorem integral_mul_conj_self (ℓ : ReproducingModel β μ e →L[ℂ] ℂ) (f : ReproducingModel β μ e) :
    ∫ q, ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ (heisenbergRep (Quotient.out q) f)) ∂ν =
      ((∫ q, ‖ℓ (heisenbergRep (Quotient.out q) f)‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj']
  exact_mod_cast integral_complex_ofReal

namespace IsLatticeInvariant

variable {ℓ ℓ' : ReproducingModel β μ e →L[ℂ] ℂ}

/-- *The summation formula.* For bounded forms {lean}`ℓ`, {lean}`ℓ'` invariant under the lattice,
let $`c` be the mean over $`W / \varphi(I)` of
$`\mathcal{l}(\varrho(x, e)) \cdot \operatorname{conj}(\mathcal{l}'(\varrho(x, e)))`. Then
$`\Sigma_{\gamma}(c) \cdot \langle f', \varrho(\varphi(\gamma), f)\rangle = \mathcal{l}(f) \cdot \operatorname{conj}(\mathcal{l}'(f'))`,
the series converging absolutely. -/
theorem hasSum_mul_innerSL (hφ : β.IsSelfDualLattice φ) (hℓ : IsLatticeInvariant φ ℓ)
    (hℓ' : IsLatticeInvariant φ ℓ') (f f' : ReproducingModel β μ e) :
    HasSum (fun γ ↦ (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν) * innerSL f' (heisenbergRep (φ γ) f))
      (ℓ f * conj (ℓ' f')) := by
  -- Fourier inversion at `0` for `x ↦ ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))`.
  have h := (hφ.characterFamily).hasSum_addChar_mul ν hφ.continuous_characterFamily_apply
    hφ.injective_characterFamily hφ.eq_zero_of_forall_characterFamily_eq_one
    (hℓ.continuous_apply_mul_conj hℓ' f f')
    ((summable_norm_innerSL hφ.finite_preimage f' f).of_norm.mul_left
      (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν)) (fun γ ↦ ?_) 0
  · have h_val := QuotientAddGroup.apply_out_mk
      (f := fun y ↦ ℓ (heisenbergRep y f) * conj (ℓ' (heisenbergRep y f')))
      (hℓ.apply_mul_conj_add hℓ' f f') (0 : W)
    rw [QuotientAddGroup.mk_zero] at h_val
    simpa [h_val] using h
  -- The coefficient at `γ` is the mean for the pair `ϱ (φ γ) f`, `f'`.
  rw [← hℓ.integral_eq_mul_innerSL hℓ']
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply, map_neg, β.neg_apply,
    heisenbergRep.apply_apply, map_smul, smul_eq_mul, hℓ.apply_heisenbergRep_add]
  ring

/-- *Normalisation.* A nonzero form {lean}`ℓ` invariant under the lattice, multiplied by the inverse
square root of the mean of $`\|\ell(\varrho(x, e))\|^2` over $`W / \varphi(I)`, is a theta
functional. -/
theorem isThetaFunctional_smul (hφ : β.IsSelfDualLattice φ) (hℓ : IsLatticeInvariant φ ℓ)
    (h_ne : ℓ ≠ 0) :
    IsThetaFunctional φ ν
      (((√(∫ q, ‖ℓ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν))⁻¹ : ℂ) • ℓ) := by
  have hm : ∫ q, ‖ℓ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν ≠ 0 := fun hm ↦
    h_ne <| ContinuousLinearMap.ext fun f ↦ by
      have h := (hℓ.hasSum_mul_innerSL (ν := ν) hφ hℓ f f).tsum_eq
      rw [integral_mul_conj_self, hm] at h
      have h' : (‖ℓ f‖ : ℂ) ^ 2 = 0 := by simpa [Complex.mul_conj', eq_comm] using h
      simpa using h'
  have hm_pos := (integral_nonneg fun _ ↦ by positivity).lt_of_ne' hm
  refine
    { isLatticeInvariant := hℓ.smul _,
      integral_norm_sq_eq_one := ?_ }
  simp only [_root_.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hm_pos.le, integral_const_mul]
  exact inv_mul_cancel₀ hm

end IsLatticeInvariant

/-- *Existence of theta functionals*: for a self-dual lattice $`\varphi(I)` with $`W / \varphi(I)`
compact, and a right-invariant probability measure {lean}`ν` on $`W / \varphi(I)`, there is a theta
functional. -/
theorem exists_isThetaFunctional (hφ : β.IsSelfDualLattice φ) :
    ∃ θ : ReproducingModel β μ e →L[ℂ] ℂ, IsThetaFunctional φ ν θ := by
  -- Some lattice sum `f ↦ Σ_γ ⟨ϱ x e, ϱ (φ γ) f⟩` is nonzero: otherwise its value at `ϱ x e`,
  -- a Fourier series in `x` with constant term `e 0 = 1`, would vanish identically.
  obtain ⟨x, hx⟩ : ∃ x : W, latticeSum hφ.finite_preimage (heisenbergRep x vacuum) ≠ 0 := by
    by_contra! h_zero
    -- At `x`, the series is `Σ_γ β (φ γ) x² · e (-φ γ)`.
    have h_series (q : W ⧸ φ.range) : ∑' γ, (hφ.characterFamily γ q : ℂ) • e (-φ γ) = 0 := by
      have h := DFunLike.congr_fun (h_zero (Quotient.out q))
        (heisenbergRep (Quotient.out q) (vacuum : ReproducingModel β μ e))
      rw [latticeSum_apply, _root_.zero_apply] at h
      rw [← h]
      refine tsum_congr fun γ ↦ ?_
      rw [innerSL_heisenbergRep_vacuum, heisenbergRep_apply, heisenbergRep_apply, vacuum_apply,
        HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply, β.map_sub_right,
        β.apply_self, one_mul, sub_sub_cancel_left, smul_eq_mul]
      ring
    -- Its mean is its constant term `e 0 = 1`.
    have h_mean := AddChar.tsum_eq_integral_tsum_smul ν
      (fun γ ↦ (hφ.continuous_characterFamily_apply γ).subtypeVal.aestronglyMeasurable)
      (c := fun γ ↦ e (-φ γ)) ?_ (S := {0})
      fun γ ↦ hφ.injective_characterFamily.eq_iff' (AddChar.map_zero_eq_one _)
    · simp only [h_series, integral_zero] at h_mean
      simp [he.apply_zero] at h_mean
    · refine (summable_norm_innerSL hφ.finite_preimage (vacuum : ReproducingModel β μ e)
        vacuum).congr fun γ ↦ ?_
      rw [innerSL_vacuum, heisenbergRep_apply, β.apply_zero, one_mul, vacuum_apply, zero_sub]
  exact ⟨_, (isLatticeInvariant_latticeSum hφ.finite_preimage hφ.apply_eq_one
    _).isThetaFunctional_smul hφ hx⟩

namespace IsThetaFunctional

variable {ℓ θ : ReproducingModel β μ e →L[ℂ] ℂ}

omit [LocallyCompactSpace W] [T2Space W] [CompactSpace (W ⧸ φ.range)]
  [OpensMeasurableSpace (W ⧸ φ.range)] [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- For a theta functional {lean}`θ`, the mean of
$`\theta(\varrho(x, e)) \cdot \operatorname{conj}(\theta(\varrho(x, e)))` is $`1`. -/
theorem integral_mul_conj_eq_one (hθ : IsThetaFunctional φ ν θ) :
    ∫ q, θ (heisenbergRep (Quotient.out q) vacuum) *
      conj (θ (heisenbergRep (Quotient.out q) vacuum)) ∂ν = 1 := by
  rw [integral_mul_conj_self, hθ.integral_norm_sq_eq_one, Complex.ofReal_one]

omit [LocallyCompactSpace W] [T2Space W] [CompactSpace (W ⧸ φ.range)]
  [OpensMeasurableSpace (W ⧸ φ.range)] [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- A theta functional is nonzero. -/
theorem ne_zero (hθ : IsThetaFunctional φ ν θ) : θ ≠ 0 := by
  rintro rfl
  simpa using hθ.integral_norm_sq_eq_one

/-- *The summation formula for a theta functional*:
$`\sum_\gamma \langle f', \varrho(\varphi(\gamma), f)\rangle = \theta(f) \cdot \operatorname{conj}(\theta(f'))`,
the series converging absolutely. -/
theorem hasSum_innerSL (hφ : β.IsSelfDualLattice φ) (hθ : IsThetaFunctional φ ν θ)
    (f f' : ReproducingModel β μ e) :
    HasSum (fun γ ↦ innerSL f' (heisenbergRep (φ γ) f)) (θ f * conj (θ f')) := by
  simpa [hθ.integral_mul_conj_eq_one] using
    hθ.isLatticeInvariant.hasSum_mul_innerSL (ν := ν) hφ hθ.isLatticeInvariant f f'

/-- *Uniqueness of theta functionals*: a bounded form {lean}`ℓ` invariant under the lattice is the
multiple of a theta functional {lean}`θ` by the mean of
$`\mathcal{l}(\varrho(x, e)) \cdot \operatorname{conj}(\theta(\varrho(x, e)))`. -/
theorem eq_smul (hφ : β.IsSelfDualLattice φ) (hθ : IsThetaFunctional φ ν θ)
    (hℓ : IsLatticeInvariant φ ℓ) :
    ℓ = (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
      conj (θ (heisenbergRep (Quotient.out q) vacuum)) ∂ν) • θ := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hθ.ne_zero
  ext f
  -- Compare the summation formulas of the pairs `ℓ, θ` and `θ, θ` at `f`, `u`.
  have h := (hℓ.hasSum_mul_innerSL (ν := ν) hφ hθ.isLatticeInvariant f u).unique
    ((hθ.hasSum_innerSL hφ f u).mul_left _)
  rw [_root_.smul_apply, smul_eq_mul]
  exact mul_right_cancel₀ ((map_ne_zero _).2 hu) (h.trans (mul_assoc ..).symm)

omit [T2Space W] [CompactSpace (W ⧸ φ.range)] [IsProbabilityMeasure ν] in
/-- For a finite right-invariant measure {lean}`ν` on $`W / \varphi(I)` and a theta functional
{lean}`θ`, $`\langle f, f'\rangle` is the mean of
$`\theta(\varrho(x, f')) \cdot \operatorname{conj}(\theta(\varrho(x, f)))`. -/
theorem innerSL_eq_integral [IsFiniteMeasure ν] (hθ : IsThetaFunctional φ ν θ)
    (f f' : ReproducingModel β μ e) :
    innerSL f f' = ∫ q, θ (heisenbergRep (Quotient.out q) f') *
      conj (θ (heisenbergRep (Quotient.out q) f)) ∂ν := by
  rw [hθ.isLatticeInvariant.integral_eq_mul_innerSL hθ.isLatticeInvariant,
    hθ.integral_mul_conj_eq_one, one_mul]

omit [T2Space W] [CompactSpace (W ⧸ φ.range)] [IsProbabilityMeasure ν] in
/-- *Theta functions determine vectors*: for a finite right-invariant measure {lean}`ν` on
$`W / \varphi(I)` and a theta functional {lean}`θ`, a vector $`f` of the model is determined by its
theta function $`x \mapsto \theta(\varrho(x, f))`. -/
theorem injective_apply_heisenbergRep [IsFiniteMeasure ν] (hθ : IsThetaFunctional φ ν θ) :
    Function.Injective fun (f : ReproducingModel β μ e) (x : W) ↦ θ (heisenbergRep x f) := by
  intro f₁ f₂ h
  rw [← sub_eq_zero]
  refine eq_zero_of_innerSL_self ?_
  have h_zero (x : W) : θ (heisenbergRep x (f₁ - f₂)) = 0 := by
    simp [congr_fun h x]
  rw [hθ.innerSL_eq_integral]
  simp only [h_zero, zero_mul, integral_zero]

end IsThetaFunctional

/-! ### Theta functionals up to a phase, means along a cover, and transport -/

namespace IsThetaFunctional

variable {θ θ' : ReproducingModel β μ e →L[ℂ] ℂ}

omit [LocallyCompactSpace W] [T2Space W] [CompactSpace (W ⧸ φ.range)]
  [OpensMeasurableSpace (W ⧸ φ.range)] [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- A theta functional multiplied by a scalar of modulus one is a theta functional. -/
theorem smul (hθ : IsThetaFunctional φ ν θ) {c : ℂ} (hc : ‖c‖ = 1) :
    IsThetaFunctional φ ν (c • θ) where
  isLatticeInvariant := hθ.isLatticeInvariant.smul c
  integral_norm_sq_eq_one := by
    simpa only [_root_.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] using
      hθ.integral_norm_sq_eq_one

/-- *Theta functionals are unique up to a phase*: given one theta functional {lean}`θ`, the theta
functionals for the same lattice and measure are the multiples $`c \cdot \theta` with $`\|c\| = 1`.
-/
theorem isThetaFunctional_iff_exists_smul (hφ : β.IsSelfDualLattice φ)
    (hθ : IsThetaFunctional φ ν θ) : IsThetaFunctional φ ν θ' ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ θ' = c • θ := by
  refine ⟨fun hθ' ↦ ?_, fun ⟨c, hc, h⟩ ↦ h ▸ hθ.smul hc⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, θ' = c • θ := ⟨_, hθ.eq_smul hφ hθ'.isLatticeInvariant⟩
  refine ⟨c, ?_, rfl⟩
  have h := hθ'.integral_norm_sq_eq_one
  simp only [_root_.smul_apply, smul_eq_mul, norm_mul, mul_pow, integral_const_mul,
    hθ.integral_norm_sq_eq_one, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h

/-- *The mean along a cover.* Let $`p`, an additive map from $`G` to $`W / \varphi(I)`, be a
continuous surjective homomorphism from a group {lean}`G` with a right-invariant probability measure
{lean}`ν'`, and $`y : G \to W` a lift of {lean}`p`. For a theta functional {lean}`θ` of the
self-dual lattice $`\varphi(I)`, $`\langle f, f'\rangle` is the mean over {lean}`G` of
$`\theta(\varrho(y(g), f')) \cdot \operatorname{conj}(\theta(\varrho(y(g), f)))`. For {lean}`p` the
identity of $`W / \varphi(I)` this is {name}`innerSL_eq_integral`. -/
theorem innerSL_eq_integral_of_lift (hφ : β.IsSelfDualLattice φ) (hθ : IsThetaFunctional φ ν θ)
    {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] (ν' : Measure G) [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {p : G →+ W ⧸ φ.range} (hp : Continuous p) (hp_surj : Function.Surjective p) {y : G → W}
    (hy : ∀ g, (y g : W ⧸ φ.range) = p g) (f f' : ReproducingModel β μ e) :
    innerSL f f' = ∫ g, θ (heisenbergRep (y g) f') * conj (θ (heisenbergRep (y g) f)) ∂ν' := by
  -- Expand the integrand in the characters `g ↦ β (φ γ) (y g) ^ 2` of `G` and keep the constant
  -- term, the term of `γ = 0`.
  let ψ (γ : I) : AddChar G Circle := (hφ.characterFamily γ).compAddMonoidHom p
  have hψ (γ : I) (g : G) : (ψ γ g : ℂ) = β (φ γ) (y g) ^ 2 := by
    simp [ψ, ← hy g]
  have h_one : (1 : AddChar (W ⧸ φ.range) Circle).compAddMonoidHom p = 1 := by
    ext
    simp
  have hψ_one (γ : I) : ψ γ = 1 ↔ γ ∈ ({0} : Set I) := by
    rw [Set.mem_singleton_iff, ← hφ.injective_characterFamily.eq_iff, AddChar.map_zero_eq_one,
      ← (AddChar.compAddMonoidHom_injective_left p hp_surj).eq_iff]
    simp only [ψ, h_one]
  have h := AddChar.tsum_eq_integral_tsum_smul ν'
    (fun γ ↦ (continuous_subtypeVal.comp
      ((hφ.continuous_characterFamily_apply γ).comp hp)).aestronglyMeasurable)
    (summable_norm_innerSL hφ.finite_preimage f f') hψ_one
  rw [tsum_singleton (0 : I) fun γ ↦ innerSL f (heisenbergRep (φ γ) f'), map_zero,
    HeisenbergDatum.Representation.zero_apply] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  refine (HasSum.tsum_eq ?_)
  convert hθ.hasSum_innerSL hφ (heisenbergRep (y g) f') (heisenbergRep (y g) f) using 1
  ext γ
  rw [smul_eq_mul, hψ, HeisenbergDatum.Representation.apply_apply_comm, map_smul, smul_eq_mul,
    innerSL_heisenbergRep]

end IsThetaFunctional

/-! ### Transport of theta functionals -/

variable {W' I' : Type*} [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W']
  [IsTopologicalAddGroup W'] [BorelSpace W'] [SecondCountableTopology W'] [AddCommGroup I']
  {β' : HeisenbergDatum W'} {μ' : Measure W'} {e' : W' → ℂ} [μ'.IsAddHaarMeasure]
  [he' : β'.IsVacuum μ' e'] {φ' : I' →+ W'} {σ : ℂ →+* ℂ}
  {T : ReproducingModel β' μ' e' → ReproducingModel β μ e} {a : W' →+ W}

omit [LocallyCompactSpace W] [T2Space W] [CompactSpace (W ⧸ φ.range)]
  [OpensMeasurableSpace (W ⧸ φ.range)] [MeasurableAdd (W ⧸ φ.range)] in
/-- *Transport of invariant forms.* Let {lean}`T` carry the model of {lean}`β'` to that of
{lean}`β`, intertwining each $`\varrho x` with $`\varrho(a(x))`, where {lean}`a` carries the lattice
$`\varphi'(I')` into $`\varphi(I)`. If {lean}`ℓ` is invariant under $`\varphi(I)`, every form
{lean}`ℓ'` with $`\ell'(f) = \sigma(\ell(T(f)))` is invariant under $`\varphi'(I')`. -/
theorem IsLatticeInvariant.transport {ℓ : ReproducingModel β μ e →L[ℂ] ℂ}
    (hℓ : IsLatticeInvariant φ ℓ) (hφa : ∀ γ', a (φ' γ') ∈ φ.range)
    (hT : ∀ x f, T (heisenbergRep x f) = heisenbergRep (a x) (T f))
    {ℓ' : ReproducingModel β' μ' e' →L[ℂ] ℂ} (hℓ' : ∀ f, ℓ' f = σ (ℓ (T f))) :
    IsLatticeInvariant φ' ℓ' := isLatticeInvariant_iff.2 fun γ' f ↦ by
  obtain ⟨γ, hγ⟩ := hφa γ'
  rw [hℓ', hℓ', hT, ← hγ, hℓ.apply_heisenbergRep]

/-- *Transport of theta functionals.* Let {lean}`a : W' →+ W` be a continuous homomorphism,
surjective onto $`W / \varphi(I)`, carrying the lattice $`\varphi'(I')` into the self-dual lattice
$`\varphi(I)`, and {lean}`T` a map from the model of {lean}`β'` to that of {lean}`β` that
intertwines each $`\varrho x` with $`\varrho(a(x))` and carries the vacuum to a vector $`u` with
$`\langle u, u\rangle = 1`. For a theta functional {lean}`θ` of $`\varphi(I)` and an isometric ring
endomorphism {lean}`σ` of $`\mathbb{C}` (the identity or complex conjugation), every form {lean}`θ'`
with $`\theta'(f) = \sigma(\theta(T(f)))` is a theta functional of $`\varphi'(I')`, for every
right-invariant probability measure on $`W' / \varphi'(I')`. -/
theorem IsThetaFunctional.transport [RingHomIsometric σ] (hφ : β.IsSelfDualLattice φ)
    {θ : ReproducingModel β μ e →L[ℂ] ℂ} (hθ : IsThetaFunctional φ ν θ)
    [OpensMeasurableSpace (W' ⧸ φ'.range)] [MeasurableAdd (W' ⧸ φ'.range)]
    (ν' : Measure (W' ⧸ φ'.range)) [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    (ha : Continuous a)
    (ha_surj : Function.Surjective fun w' ↦ (a w' : W ⧸ φ.range)) (hφa : ∀ γ', a (φ' γ') ∈ φ.range)
    (hT : ∀ x f, T (heisenbergRep x f) = heisenbergRep (a x) (T f))
    (hT_vacuum : innerSL (T vacuum) (T vacuum) = 1) {θ' : ReproducingModel β' μ' e' →L[ℂ] ℂ}
    (hθ' : ∀ f, θ' f = σ (θ (T f))) : IsThetaFunctional φ' ν' θ' := by
  refine ⟨hθ.isLatticeInvariant.transport hφa hT hθ', ?_⟩
  -- The cover `W' / φ'(I') → W / φ(I)` induced by `a`, with the lift `q ↦ a (out q)`.
  have hle : φ'.range ≤ φ.range.comap a := by
    rintro _ ⟨γ', rfl⟩
    exact hφa γ'
  let p : W' ⧸ φ'.range →+ W ⧸ φ.range := QuotientAddGroup.map _ _ a hle
  have hp : Continuous p := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (QuotientAddGroup.continuous_mk.comp ha)
  have hp_surj : Function.Surjective p :=
    QuotientAddGroup.map_surjective_of_surjective _ _ _ ha_surj hle
  have h := hθ.innerSL_eq_integral_of_lift hφ ν' hp hp_surj (y := fun q ↦ a (Quotient.out q))
    (fun q ↦ by rw [← QuotientAddGroup.map_mk _ _ a hle, QuotientAddGroup.out_eq'])
    (T vacuum) (T vacuum)
  have h_eq (q : W' ⧸ φ'.range) : ‖θ' (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 =
      ‖θ (heisenbergRep (a (Quotient.out q)) (T vacuum))‖ ^ 2 := by
    rw [hθ', hT, RingHomIsometric.norm_map]
  simp_rw [h_eq]
  rw [hT_vacuum] at h
  simp_rw [Complex.mul_conj'] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_one, h, ← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]

end ReproducingModel

end TauCeti
