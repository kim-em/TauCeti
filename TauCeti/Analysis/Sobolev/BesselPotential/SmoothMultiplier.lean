/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.TemperedDistribution.MulLeft
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by functions with bounded derivatives on $`H^{k,p}(\mathbb{R}^n)`

Let $`g` be a scalar function whose iterated derivatives of order at most $`|k|` are bounded. For
$`1 < p < \infty`, multiplication by $`g` maps the Bessel-potential space $`H^{k,p}` of integer
order $`k`, positive or negative, into itself: if a tempered distribution $`f` lies in $`H^{k,p}`,
then so does $`g f`. For $`k \ge 0` this is
{forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le`, and for negative
orders {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg`. Here
$`g f` is Mathlib's {name}`TemperedDistribution.smulLeftCLM`; if $`g` does not have temperate
growth, $`g f` is the junk value $`0`.

Unlike multiplication by Schwartz functions, the multiplier need not decay. Typical examples are
smooth functions which outside a ball agree with a winding phase $`(z / |z|)^m` or with a
coefficient of the angular form $`d\theta`, such as the reference fields of framed vortices on the
plane. These multipliers appear in the linear terms of nonlinear field equations on affine Sobolev
spaces centred at such a reference field. The same applies to scalar coefficients with bounded
derivatives, such as the coefficients of a differential operator.

Matrix-valued multipliers $`A`, a map from $`E` to the continuous $`\mathbb{C}`-linear maps from
$`F` to $`G`, between finite-dimensional spaces, such as the changes of frame of a vector bundle
read in a chart, act on tempered distributions by {name}`TemperedDistribution.mulLeftCLM` applied to
$`A`, which is $`\sum_i b_i (g_i f)` for the coordinates $`g_i` of $`A` in a basis $`(b_i)` of
$`F \to_{L[\mathbb{C}]} G` (a junk value when $`A` does not have temperate growth, since
coordinates without temperate growth contribute $`0`). For $`A` of class $`C^{|k|}` with bounded
derivatives up to order $`|k|`, the coordinates inherit the derivative bounds of $`A`, so the scalar
results give $`A f \in H^{k,p}(E, G)` for $`f \in H^{k,p}(E, F)`. The closed graph theorem turns
this into a bounded operator $`H^{k,p}(E, F) \to H^{k,p}(E, G)`, and pointwise inverse frame
changes of temperate growth give mutually inverse operators, hence a continuous
$`\mathbb{C}`-linear isomorphism $`H^{k,p}(E, F) \simeq_{L[\mathbb{C}]} H^{k,p}(E, G)`.

Both scalar results are proved by induction on $`k`, starting from $`H^{0,p} = L^p`, which a bounded
$`g` multiplies into itself ({forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_le`).
Going up, a distribution lies in $`H^{k+1,p}` exactly when it lies in $`L^p` and its directional
derivatives lie in $`H^{k,p}` ({name}`TemperedDistribution.memSobolev_natCast_add_one_iff`, which
uses $`1 < p < \infty`). By the Leibniz rule ({name}`TemperedDistribution.lineDerivOp_smulLeftCLM`)
$`\partial_v (g f) = (\partial_v g) f + g \partial_v f`, and both terms are of order $`k`:
$`\partial_v g` has bounded derivatives up to order $`k` and $`f \in H^{k,p}`, while
$`\partial_v f \in H^{k,p}`. Going down, a distribution lies in $`H^{-k-1,p}` exactly when it is
$`u + \sum_i \partial_i w_i` with $`u` and $`w_i` in $`H^{-k,p}`
({name}`TemperedDistribution.memSobolev_sub_one_iff`). The Leibniz rule turns $`g f` into
$`g u - \sum_i (\partial_i g) w_i + \sum_i \partial_i (g w_i)`, again of this form.

## Main results

* {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_le`: an essentially bounded function
  multiplies $`H^{0,p}` into itself, for every $`1 \le p \le \infty`.
* {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le`: a function with
  bounded derivatives up to order $`k` multiplies $`H^{k,p}` into itself, for $`1 < p < \infty`.
* {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg`: the same for
  the negative order $`H^{-k,p}`.
* {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_intCast`: the two
  combined, for $`H^{k,p}` with $`k \in \mathbb{Z}` and bounded derivatives up to order $`|k|`.
* {forward}`TemperedDistribution.MemSobolev.mulLeftCLM_of_forall_smulLeftCLM`: a matrix-valued
  multiplier $`A` preserves $`H^{s,p}` if each scalar multiplier $`\mathcal{l} \circ A` does.
* {forward}`TemperedDistribution.MemSobolev.mulLeftCLM_of_norm_iteratedFDeriv_le_intCast`: for a
  matrix-valued $`A` of class $`C^{|k|}` with bounded derivatives up to order $`|k|`,
  {name}`TemperedDistribution.mulLeftCLM` applied to $`A` maps $`H^{k,p}(E, F)` into
  $`H^{k,p}(E, G)`, for $`k \in \mathbb{Z}` and $`1 < p < \infty` (multiplication by $`A` when $`A`
  has temperate growth, and a junk value otherwise).
* {forward}`BesselPotentialSpace.smulLeftCLMOfNormIteratedFDerivLe`: multiplication by a scalar
  function with bounded derivatives up to order $`k`, as a bounded operator on $`H^{k,p}(E, F)` for
  $`k \in \mathbb{N}`, with $`L^p` function the pointwise product
  ({forward}`BesselPotentialSpace.coeFn_inclusionLp_smulLeftCLMOfNormIteratedFDerivLe_ae_eq`).
* {forward}`BesselPotentialSpace.mulLeftCLM`: {name}`TemperedDistribution.mulLeftCLM` applied to
  $`A` as a bounded operator from $`H^{k,p}(E, F)` to $`H^{k,p}(E, G)` (a continuous
  $`\mathbb{C}`-linear map) (multiplication by $`A` when $`A` has temperate growth, and a junk value
  otherwise).
* {forward}`BesselPotentialSpace.mulLeftEquiv`: for pointwise inverse $`A` and $`B` of temperate
  growth with bounded derivatives, the continuous $`\mathbb{C}`-linear isomorphism
  $`H^{k,p}(E, F) \simeq_{L[\mathbb{C}]} H^{k,p}(E, G)`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §5.2.3, Theorem 1 (the Leibniz formula for weak derivatives).
* J. Bergh and J. Löfström, _Interpolation Spaces_, Springer, 1976, §6.2 (the Bessel-potential
  spaces $`H^{s,p}` and the isomorphisms $`J^r : H^{s,p} \to H^{s-r,p}`).
-/

public section

namespace TemperedDistribution

open MeasureTheory
open scoped SchwartzMap LineDeriv ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *A bounded multiplier acts on $`H^{0,p} = L^p`.* If {lean}`g` is bounded almost everywhere, then
$`g f \in H^{0,p}` for every $`f \in H^{0,p}`. If {lean}`g` does not have temperate growth, $`g f`
is the junk value $`0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_le [NormedSpace ℂ F] [CompleteSpace F] {g : E → ℂ} {C : ℝ}
    (hC : ∀ᵐ x, ‖g x‖ ≤ C) {f : 𝓢'(E, F)} (hf : MemSobolev 0 p f) :
    MemSobolev 0 p (smulLeftCLM F g f) := by
  obtain ⟨f', rfl⟩ := memSobolev_zero_iff.1 hf
  obtain ⟨v, hv, -⟩ := Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le hC f'
  rw [hv]
  exact memSobolev_zero_iff.2 ⟨_, rfl⟩

section Reduction

variable [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

/-- *Reduction of matrix multipliers to scalar ones.* If multiplication by each scalar function
$`x \mapsto \ell(A(x))`, for $`\mathcal{l}` a linear functional on {lean}`F →L[ℂ] G`, sends
{lean}`f` into $`H^{s,p}(E, F)`, then $`A f \in H^{s,p}(E, G)`: $`A f = \sum_i b_i (g_i f)` for a
basis $`(b_i)` of {lean}`F →L[ℂ] G`, with coordinates $`g_i = b_i^* \circ A`. -/
theorem MemSobolev.mulLeftCLM_of_forall_smulLeftCLM {s : ℝ} {A : E → F →L[ℂ] G} {f : 𝓢'(E, F)}
    (h : ∀ ℓ : (F →L[ℂ] G) →L[ℂ] ℂ, MemSobolev s p (smulLeftCLM F (fun x ↦ ℓ (A x)) f)) :
    MemSobolev s p (mulLeftCLM A f) := by
  rw [mulLeftCLM_def]
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  exact MemSobolev.sum fun i _ ↦
    (h (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ (F →L[ℂ] G)).coord i))).postcomp _

end Reduction

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *Multipliers with bounded derivatives act on $`H^{k,p}`.* Let $`1 < p < \infty` and let
{lean}`g` be a function whose iterated derivatives of order at most {lean}`k` are bounded. Then
$`g f \in H^{k,p}` for every $`f \in H^{k,p}`. If {lean}`g` does not have temperate growth, $`g f`
is the junk value $`0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le (hp : 1 < p) (hp_top : p ≠ ∞) {k : ℕ}
    {g : E → ℂ} (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) {f : 𝓢'(E, F)}
    (hf : MemSobolev k p f) : MemSobolev k p (smulLeftCLM F g f) := by
  induction k generalizing g f with
  | zero =>
    obtain ⟨C, hC⟩ := hbd 0 le_rfl
    rw [Nat.cast_zero] at hf ⊢
    exact hf.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
  | succ k ih =>
    rw [Nat.cast_succ] at hf ⊢
    by_cases hg : g.HasTemperateGrowth
    swap
    · rw [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply]
      exact mem_sobolevSubmodule.1 (sobolevSubmodule E F _ p).zero_mem
    have hf' := (memSobolev_natCast_add_one_iff hp hp_top).1 hf
    refine (memSobolev_natCast_add_one_iff hp hp_top).2 ⟨?_, fun v ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hbd 0 (by omega)
      exact hf'.1.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
    -- `∂_v (g f) = (∂_v g) f + g ∂_v f`, and `∂_v g` has bounded derivatives up to order `k`.
    rw [lineDerivOp_smulLeftCLM hg]
    exact (ih (hg.1.exists_bound_iteratedFDeriv_fderiv_apply (by simp) hbd v)
      (hf.mono_of_one_lt hp hp_top (by linarith))).add
      (ih (fun n hn ↦ hbd n (by omega)) (hf'.2 v))

/-- *Multipliers with bounded derivatives act on $`H^{-k,p}`.* Let $`1 < p < \infty` and let
{lean}`g` be a function whose iterated derivatives of order at most {lean}`k` are bounded. Then
$`g f \in H^{-k,p}` for every $`f \in H^{-k,p}`. If {lean}`g` does not have temperate growth, $`g f`
is the junk value $`0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg (hp : 1 < p) (hp_top : p ≠ ∞)
    {k : ℕ} {g : E → ℂ} (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) {f : 𝓢'(E, F)}
    (hf : MemSobolev (-k) p f) : MemSobolev (-k) p (smulLeftCLM F g f) := by
  induction k generalizing g f with
  | zero =>
    obtain ⟨C, hC⟩ := hbd 0 le_rfl
    rw [Nat.cast_zero, neg_zero] at hf ⊢
    exact hf.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
  | succ k ih =>
    have hk : -((k + 1 : ℕ) : ℝ) = -k - 1 := by push_cast; ring
    rw [hk] at hf ⊢
    by_cases hg : g.HasTemperateGrowth
    swap
    · rw [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply]
      exact mem_sobolevSubmodule.1 (sobolevSubmodule E F _ p).zero_mem
    -- Write `f = u + ∑ᵢ ∂ᵢ wᵢ` with `u` and `wᵢ` in `H^{-k,p}`. Then
    -- `g f = g u + ∑ᵢ (∂ᵢ (g wᵢ) - (∂ᵢ g) wᵢ)`, each of whose terms lies in `H^{-k-1,p}`.
    have hbd' : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C := fun n hn ↦ hbd n (by omega)
    obtain ⟨u, w, hu, hw, rfl⟩ :=
      (memSobolev_sub_one_iff hp hp_top (stdOrthonormalBasis ℝ E)).1 hf
    refine (memSobolev_sub_one_iff hp hp_top (stdOrthonormalBasis ℝ E)).2
      ⟨smulLeftCLM F g u - ∑ i, smulLeftCLM F (fun x ↦ fderiv ℝ g x (stdOrthonormalBasis ℝ E i))
        (w i), fun i ↦ smulLeftCLM F g (w i), ?_, fun i ↦ ih hbd' (hw i), ?_⟩
    · exact (ih hbd' hu).sub (MemSobolev.sum fun i _ ↦
        ih (hg.1.exists_bound_iteratedFDeriv_fderiv_apply (by simp) hbd _) (hw i))
    · simp only [map_add, map_sum, lineDerivOp_smulLeftCLM hg]
      rw [Finset.sum_add_distrib]
      abel

/-- *Multipliers with bounded derivatives act on $`H^{k,p}` for every integer {lean}`k`.* Let
$`1 < p < \infty` and let {lean}`g` be a function whose iterated derivatives of order at most $`|k|`
are bounded. Then $`g f \in H^{k,p}` for every $`f \in H^{k,p}`. If {lean}`g` does not have
temperate growth, $`g f` is the junk value $`0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_intCast (hp : 1 < p) (hp_top : p ≠ ∞)
    {k : ℤ} {g : E → ℂ} (hbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    {f : 𝓢'(E, F)} (hf : MemSobolev k p f) : MemSobolev k p (smulLeftCLM F g f) := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hf.smulLeftCLM_of_norm_iteratedFDeriv_le hp hp_top (by simpa using hbd)
  · push_cast at hf ⊢
    exact hf.smulLeftCLM_of_norm_iteratedFDeriv_le_neg hp hp_top (by simpa using hbd)

section Matrix

variable [FiniteDimensional ℂ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G] [FiniteDimensional ℂ G]

/-- *Matrix multipliers with bounded derivatives act on $`H^{k,p}` for every integer {lean}`k`.* Let
$`1 < p < \infty`, let {lean}`F` and {lean}`G` be finite-dimensional, and let
{lean}`A : E → (F →L[ℂ] G)` be $`|k|` times continuously differentiable, with bounded iterated
derivatives of order at most $`|k|`. Then {lean}`mulLeftCLM A f` lies in $`H^{k,p}(E, G)` for every
$`f \in H^{k,p}(E, F)`. This is multiplication by {lean}`A` when {lean}`A` has temperate growth;
otherwise {lean}`mulLeftCLM A` is a junk value (see {name}`TemperedDistribution.mulLeftCLM`). -/
theorem MemSobolev.mulLeftCLM_of_norm_iteratedFDeriv_le_intCast (hp : 1 < p) (hp_top : p ≠ ∞)
    {k : ℤ} {A : E → F →L[ℂ] G} (hA : ContDiff ℝ k.natAbs A)
    (hbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C) {f : 𝓢'(E, F)}
    (hf : MemSobolev k p f) : MemSobolev k p (mulLeftCLM A f) :=
  -- Each scalar function `ℓ ∘ A` inherits the derivative bounds of `A`.
  MemSobolev.mulLeftCLM_of_forall_smulLeftCLM fun ℓ ↦
    hf.smulLeftCLM_of_norm_iteratedFDeriv_le_intCast hp hp_top
      (ℓ.exists_bound_iteratedFDeriv_comp_left hA hbd)

end Matrix

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

open scoped SchwartzMap ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℤ}

/-- *Multiplication by a matrix-valued function with bounded derivatives*, as a bounded operator
$`H^{k,p}(E, F) \to H^{k,p}(E, G)` for an integer {lean}`k`, $`1 < p < \infty` and {lean}`A` of
class $`C^{|k|}` whose iterated derivatives of order at most $`|k|` are bounded. On the underlying
tempered distributions it is {lean}`TemperedDistribution.mulLeftCLM A`
({forward}`BesselPotentialSpace.toDistr_mulLeftCLM`), which is multiplication by {lean}`A` when
{lean}`A` has temperate growth and a junk value otherwise (see
{name}`TemperedDistribution.mulLeftCLM`). -/
noncomputable def mulLeftCLM [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G] (hp : 1 < p) (hp_top : p ≠ ∞) {A : E → F →L[ℂ] G}
    (hA : ContDiff ℝ k.natAbs A) (hbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C) :
    H^{k, p}(E, F) →L[ℂ] H^{k, p}(E, G) :=
  mapCLM (TemperedDistribution.mulLeftCLM A) fun u ↦
    u.memSobolev_toDistr.mulLeftCLM_of_norm_iteratedFDeriv_le_intCast hp hp_top hA hbd

@[simp]
theorem toDistr_mulLeftCLM [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G] (hp : 1 < p) (hp_top : p ≠ ∞) {A : E → F →L[ℂ] G}
    (hA : ContDiff ℝ k.natAbs A) (hbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C)
    (u : H^{k, p}(E, F)) :
    (mulLeftCLM hp hp_top hA hbd u).toDistr = TemperedDistribution.mulLeftCLM A u.toDistr :=
  toDistr_mapCLM _ _ u

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

/-- *Changes of frame are isomorphisms of $`H^{k,p}`.* If {lean}`A : E → (F →L[ℂ] G)` and
{lean}`B : E → (G →L[ℂ] F)` are pointwise inverse functions of temperate growth whose iterated
derivatives of order at most $`|k|` are bounded, multiplication by {lean}`A` is an isomorphism
{lean}`H^{k,p}(E, F) ≃L[ℂ] H^{k,p}(E, G)`, with inverse multiplication by {lean}`B`. -/
noncomputable def mulLeftEquiv (hp : 1 < p) (hp_top : p ≠ ∞) {A : E → F →L[ℂ] G}
    {B : E → G →L[ℂ] F} (hA : A.HasTemperateGrowth) (hB : B.HasTemperateGrowth)
    (hAbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C)
    (hBbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤ C)
    (hBA : ∀ x, B x ∘L A x = ContinuousLinearMap.id ℂ F)
    (hAB : ∀ x, A x ∘L B x = ContinuousLinearMap.id ℂ G) :
    H^{k, p}(E, F) ≃L[ℂ] H^{k, p}(E, G) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mulLeftCLM hp hp_top (hA.1.of_le (mod_cast le_top)) hAbd)
    (mulLeftCLM hp hp_top (hB.1.of_le (mod_cast le_top)) hBbd)
    (ContinuousLinearMap.ext fun u ↦ ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toDistr_mulLeftCLM,
        toDistr_mulLeftCLM, mulLeftCLM_mulLeftCLM_apply hB hA, funext hAB,
        mulLeftCLM_id_apply])
    (ContinuousLinearMap.ext fun u ↦ ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toDistr_mulLeftCLM,
        toDistr_mulLeftCLM, mulLeftCLM_mulLeftCLM_apply hA hB, funext hBA,
        mulLeftCLM_id_apply])

@[simp]
theorem mulLeftEquiv_apply (hp : 1 < p) (hp_top : p ≠ ∞) {A : E → F →L[ℂ] G}
    {B : E → G →L[ℂ] F} (hA : A.HasTemperateGrowth) (hB : B.HasTemperateGrowth)
    (hAbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C)
    (hBbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤ C)
    (hBA : ∀ x, B x ∘L A x = ContinuousLinearMap.id ℂ F)
    (hAB : ∀ x, A x ∘L B x = ContinuousLinearMap.id ℂ G) (u : H^{k, p}(E, F)) :
    mulLeftEquiv hp hp_top hA hB hAbd hBbd hBA hAB u =
      mulLeftCLM hp hp_top (hA.1.of_le (mod_cast le_top)) hAbd u :=
  (rfl)

@[simp]
theorem mulLeftEquiv_symm_apply (hp : 1 < p) (hp_top : p ≠ ∞) {A : E → F →L[ℂ] G}
    {B : E → G →L[ℂ] F} (hA : A.HasTemperateGrowth) (hB : B.HasTemperateGrowth)
    (hAbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C)
    (hBbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤ C)
    (hBA : ∀ x, B x ∘L A x = ContinuousLinearMap.id ℂ F)
    (hAB : ∀ x, A x ∘L B x = ContinuousLinearMap.id ℂ G) (u : H^{k, p}(E, G)) :
    (mulLeftEquiv hp hp_top hA hB hAbd hBbd hBA hAB).symm u =
      mulLeftCLM hp hp_top (hB.1.of_le (mod_cast le_top)) hBbd u :=
  (rfl)

end BesselPotentialSpace

namespace BesselPotentialSpace

open MeasureTheory
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {g : E → ℂ}

/-- *Multiplication by a scalar function with bounded derivatives*, as a bounded operator on
$`H^{k,p}(E, F)` for a natural number {lean}`k` and $`1 < p < \infty`, when the iterated derivatives
of {lean}`g` of order at most {lean}`k` are bounded. On the underlying tempered distributions it is
{lean}`TemperedDistribution.smulLeftCLM F g`
({forward}`BesselPotentialSpace.toDistr_smulLeftCLMOfNormIteratedFDerivLe`), which is multiplication
by {lean}`g` when {lean}`g` has temperate growth and a junk value otherwise. -/
noncomputable def smulLeftCLMOfNormIteratedFDerivLe (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    H^{(k : ℝ), p}(E, F) →L[ℂ] H^{(k : ℝ), p}(E, F) :=
  mapCLM (TemperedDistribution.smulLeftCLM F g) fun u ↦
    u.memSobolev_toDistr.smulLeftCLM_of_norm_iteratedFDeriv_le hp hp_top hbd

@[simp]
theorem toDistr_smulLeftCLMOfNormIteratedFDerivLe (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) (u : H^{(k : ℝ), p}(E, F)) :
    (smulLeftCLMOfNormIteratedFDerivLe hp hp_top hbd u).toDistr =
      TemperedDistribution.smulLeftCLM F g u.toDistr :=
  toDistr_mapCLM _ _ u

/-- For {lean}`g` of temperate growth, the $`L^p` function of $`g u` is almost everywhere {lean}`g`
times that of {lean}`u`. -/
theorem coeFn_inclusionLp_smulLeftCLMOfNormIteratedFDerivLe_ae_eq (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) (hg : g.HasTemperateGrowth)
    (u : H^{(k : ℝ), p}(E, F)) :
    ⇑(inclusionLp k.cast_nonneg (smulLeftCLMOfNormIteratedFDerivLe hp hp_top hbd u)) =ᵐ[volume]
      fun x ↦ g x • inclusionLp k.cast_nonneg u x := by
  obtain ⟨C, hC⟩ := hbd 0 k.zero_le
  exact coeFn_inclusionLp_ae_eq_smul_of_toDistr_eq_smulLeftCLM _ _ hg (C := C)
    (fun x ↦ by simpa using hC x) (toDistr_smulLeftCLMOfNormIteratedFDerivLe hp hp_top hbd u)

end BesselPotentialSpace
