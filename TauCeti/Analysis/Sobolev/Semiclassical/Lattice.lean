/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Sobolev.Semiclassical.Localization
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Mixed
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizing semiclassical Sobolev norms to the boxes of a lattice

Let $`E` be a finite-dimensional real inner product space with an orthonormal basis $`b`, an
{name}`OrthonormalBasis` of $`E` indexed by $`\operatorname{Fin}(n)`, and $`h > 0` a length scale.
The integer translates of the smooth bump $`\chi =` {forward_lean}`TauCeti.latticeBump n` form a
partition of unity of $`\mathbb{R}^n` ({name}`TauCeti.hasSum_latticeBump_sub`) with overlap at most
$`3^n` ({name}`TauCeti.card_filter_sub_latticePoint_mem_tsupport_le`). Read in the coordinates of
$`b` and at scale $`h`, they give the *box cutoffs*

$`\chi_m(y) = \chi(\operatorname{repr}_b(h^{-1} y) - m)`,  $`m \in \mathbb{Z}^n`,

supported in the boxes of side $`2h` centred at the points of the lattice $`h b(\mathbb{Z}^n)`,
summing to one everywhere, with semiclassical derivative bounds
$`h^i \|D^i \chi_m\| \le \|D^i \chi\|_{\infty}` independent of $`h` and $`m`. They are a concrete
instance of the bounded-overlap covers by $`h`-balls of
{module}`TauCeti.Analysis.Sobolev.Semiclassical.Localization`, and this file records what the
general localization estimates give for them. With $`B` a bound for the derivatives of $`\chi`
through order $`k`, and uniformly in $`h`:

* *Upper bound.* $`\sum_m \|\chi_m f\|_{k,h}^2 \le (k + 1)^4 4^k B^2 3^n \|f\|_{k,h}^2` over every
  finite set of boxes ({forward}`TauCeti.sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`), so
  the localizations of $`f` to all the boxes are square-summable
  ({forward}`TauCeti.summable_sq_semiclassicalSobolevNorm_latticeBump_smul`,
  {forward}`TauCeti.tsum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`).
* *Lower bound.* $`\|f\|_{k,h}^2 \le (k + 1)^4 4^k 3^n \sum_m \|\chi_m f\|_{k,h}^2` over every
  finite set of boxes containing those that meet the support of $`f`
  ({forward}`TauCeti.sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul`), in particular over
  all boxes when $`f` has compact support
  ({forward}`TauCeti.sq_semiclassicalSobolevNorm_le_tsum_sq_latticeBump_smul`). No derivative bound
  for $`\chi` enters, since the partition of unity is $`\sum_m 1 \cdot \chi_m`.

So for compactly supported $`f` the squared semiclassical norm is the $`\mathcal{l}^2` sum of the
squared norms of the localizations to the boxes of the lattice at scale $`h`, up to constants
independent of $`h`; for general $`f` only the upper bound is proved.

*Tubes.* For a subspace $`V` of normal directions, the mixed semiclassical norm $`\|f\|_{j,h,V}`
({name}`Submodule.mixedSemiclassicalSobolevNorm`) weights only the normal derivatives by $`h`. Its
boxes have size comparable to $`h` in the normal directions and to one along the tube: the normal
dilation $`N_t =` {name}`Submodule.normalDilation` $`(V, t)` replaces the isotropic scaling, and the
box cutoffs are

$`\chi_m(y) = \chi(\operatorname{repr}_b(N_{h^{-1}} y) - m)`,

supported in the images under $`N_h` of the boxes of side $`2` of the lattice $`b(\mathbb{Z}^n)`.
When $`b` is adapted to the splitting $`E = V \oplus V^\perp`, these are boxes of side $`2h` in the
normal directions and $`2` along the tube.

After the change of variables $`y \mapsto N_h y`, these are the box cutoffs at scale one of
$`f \circ N_h`, and at scale one the mixed and isotropic norms are equivalent
({name}`Submodule.mixedSemiclassicalSobolevNorm_localization_le_mul`,
{name}`Submodule.semiclassicalSobolevNorm_localization_le_mul`). So the same two bounds hold for the
mixed norms, with constants $`(j + 1)^6 16^j B^2 3^n` and $`(j + 1)^6 16^j 3^n` independent of $`h`
({forward}`Submodule.sum_sq_mixedSemiclassicalSobolevNorm_latticeBump_smul_le`,
{forward}`Submodule.sq_mixedSemiclassicalSobolevNorm_le_sum_sq_latticeBump_smul`).

In Taubes's large-parameter analysis of the Seiberg–Witten equations near a pseudoholomorphic
curve, the natural length scale in the normal directions is $`h = (2r)^{-1/2}`; taken at that
scale, the tube boxes above are bounded-overlap covers of a tube by boxes of size comparable to $`h`
in the normal directions.

## References

* T. Kato, _The Cauchy problem for quasi-linear symmetric hyperbolic systems_, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} {h : ℝ} {f : E → F}

/-! ### The box cutoffs as rescaled translates of one cutoff -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Read in the coordinates of {lean}`b` at scale {lean}`h`, the translate of {lean}`y` by
{lean}`-h • b.repr.symm z` is the translate of the coordinates of {lean}`y` by $`-z`. This
identifies the box cutoff $`\chi(\operatorname{repr}_b(h^{-1} y) - m)` with the translate of the
rescaled cutoff $`\chi \circ \operatorname{repr}_b` centred at
$`h \cdot \operatorname{repr}_b^{-1}(m)`. -/
private theorem repr_inv_smul_sub_smul (hh : h ≠ 0) (z : EuclideanSpace ℝ (Fin n)) (y : E) :
    b.repr (h⁻¹ • (y - h • b.repr.symm z)) = b.repr (h⁻¹ • y) - z := by
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff $`\chi \circ \operatorname{repr}_b` is smooth. -/
private theorem contDiff_latticeBump_repr : ContDiff ℝ k fun z ↦ latticeBump n (b.repr z) :=
  contDiff_latticeBump.comp b.repr.contDiff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff $`\chi \circ \operatorname{repr}_b` has compact support. -/
private theorem hasCompactSupport_latticeBump_repr :
    HasCompactSupport fun z ↦ latticeBump n (b.repr z) :=
  hasCompactSupport_latticeBump.comp_homeomorph b.repr.toHomeomorph

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff $`\chi \circ \operatorname{repr}_b` has the derivative bounds of $`\chi`. -/
private theorem norm_iteratedFDeriv_latticeBump_repr_le {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) :
    ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (fun z ↦ latticeBump n (b.repr z)) z‖ ≤ B :=
  fun i hi z ↦ (b.repr.norm_iteratedFDeriv_comp_right (latticeBump n) z i).trans_le (hB i hi _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Every point lies in the closed supports of at most $`3^n` of the box cutoffs. -/
private theorem card_filter_inv_smul_sub_mem_tsupport_le (hh : h ≠ 0) (s : Finset (Fin n → ℤ))
    (y : E) :
    #{m ∈ s | h⁻¹ • (y - h • b.repr.symm (latticePoint m)) ∈
      tsupport fun z ↦ latticeBump n (b.repr z)} ≤ 3 ^ n := by
  have hts : tsupport (fun z ↦ latticeBump n (b.repr z)) = b.repr ⁻¹' tsupport (latticeBump n) :=
    tsupport_comp_eq_preimage (latticeBump n) b.repr.toHomeomorph
  have hmem (m : Fin n → ℤ) : h⁻¹ • (y - h • b.repr.symm (latticePoint m)) ∈
      tsupport (fun z ↦ latticeBump n (b.repr z)) ↔
        b.repr (h⁻¹ • y) - latticePoint m ∈ tsupport (latticeBump n) := by
    rw [hts, mem_preimage, repr_inv_smul_sub_smul b hh]
  simp only [hmem]
  exact card_filter_sub_latticePoint_mem_tsupport_le s _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
/-- A function whose support is covered by finitely many box cutoffs has compact support. -/
private theorem hasCompactSupport_of_forall_latticeBump_eq_zero {s : Finset (Fin n → ℤ)}
    (hh : h ≠ 0)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s,
      latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (s.isCompact_biUnion fun m _ ↦
    (isCompact_closedBall (latticePoint m) √n).image (f := fun z ↦ h • b.repr.symm z)
      (by fun_prop)) fun y hy ↦ ?_
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s)
    (f := fun m ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m))
    (by rw [sum_latticeBump_sub_eq_one_of_forall_notMem (hs y hy)]; exact one_ne_zero)
  refine mem_biUnion hm ⟨b.repr (h⁻¹ • y), mem_closedBall_of_latticeBump_sub_ne_zero hne, ?_⟩
  simp [smul_smul, mul_inv_cancel₀ hh]

/-! ### The lattice localization of the semiclassical norms -/

/-- *The localizations to finitely many boxes of a lattice are bounded by the norm.* Let {lean}`b`
be an orthonormal basis of {lean}`E`, {lean}`B` a bound for the derivatives of
$`\chi = \operatorname{latticeBump}(n)` through order {lean}`k`, and {lean}`s` a finite set of
lattice points. For $`h > 0` and {lean}`f` of class $`C^k` with square-integrable derivatives
through order {lean}`k`,

$`\sum_{m \in s} \|\chi(\operatorname{repr}_b(h^{-1} \cdot) - m) f\|_{k,h}^2 \le (k + 1)^4 4^k B^2 3^n \|f\|_{k,h}^2`.

The constant is independent of {lean}`h` and of {lean}`s`. -/
theorem sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le (s : Finset (Fin n → ℤ)) {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    ∑ m ∈ s, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 ≤
      (k + 1) ^ 4 * 4 ^ k * B ^ 2 * 3 ^ n * semiclassicalSobolevNorm k h f ^ 2 := by
  have := sum_sq_semiclassicalSobolevNorm_localization_le s
    (fun m ↦ h • b.repr.symm (latticePoint m)) (card_filter_inv_smul_sub_mem_tsupport_le b hh.ne' s)
    (contDiff_latticeBump_repr b) (norm_iteratedFDeriv_latticeBump_repr_le b hB) hf hfm hh
  simpa only [repr_inv_smul_sub_smul b hh.ne', Nat.cast_pow, Nat.cast_ofNat] using this

/-- *The localizations to all the boxes of a lattice are square-summable*, for $`h > 0` and
{lean}`f` of class $`C^k` with square-integrable derivatives through order {lean}`k`. -/
theorem summable_sq_semiclassicalSobolevNorm_latticeBump_smul (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    Summable fun m : Fin n → ℤ ↦ semiclassicalSobolevNorm k h
      (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  obtain ⟨B, -, hB⟩ := HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (hasCompactSupport_latticeBump (n := n)) (contDiff_latticeBump (k := k))
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
    sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB hf hfm hh

/-- *The $`\mathcal{l}^2` sum of the localizations to all the boxes of a lattice is bounded by the
norm*:
$`\sum_m \|\chi(\operatorname{repr}_b(h^{-1} \cdot) - m) f\|_{k,h}^2 \le (k + 1)^4 4^k B^2 3^n \|f\|_{k,h}^2`,
under the hypotheses of {name}`TauCeti.sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`. -/
theorem tsum_sq_semiclassicalSobolevNorm_latticeBump_smul_le {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    ∑' m : Fin n → ℤ, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 ≤
      (k + 1) ^ 4 * 4 ^ k * B ^ 2 * 3 ^ n * semiclassicalSobolevNorm k h f ^ 2 :=
  Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
    sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB hf hfm hh

/-- *The localizations to the boxes of a lattice control the norm.* Let {lean}`b` be an orthonormal
basis of {lean}`E` and {lean}`s` a finite set of lattice points containing every box that meets the
support of {lean}`f`: $`\chi(\operatorname{repr}_b(h^{-1} y) - m) = 0` whenever $`f y \ne 0` and
$`m \notin s`. For $`h > 0` and {lean}`f` of class $`C^k`,

$`\|f\|_{k,h}^2 \le (k + 1)^4 4^k 3^n \sum_{m \in s} \|\chi(\operatorname{repr}_b(h^{-1} \cdot) - m) f\|_{k,h}^2`.

The constant is independent of {lean}`h` and of {lean}`s`. -/
theorem sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul (s : Finset (Fin n → ℤ))
    (hf : ContDiff ℝ k f)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s, latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) = 0)
    (hh : 0 < h) :
    semiclassicalSobolevNorm k h f ^ 2 ≤ (k + 1) ^ 4 * 4 ^ k * 3 ^ n *
      ∑ m ∈ s, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  have := sq_semiclassicalSobolevNorm_le_sum_sq_localization s
    (fun m ↦ h • b.repr.symm (latticePoint m)) (card_filter_inv_smul_sub_mem_tsupport_le b hh.ne' s)
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) (ψ := fun _ ↦ 1)
    contDiff_const (fun i _ z ↦ (norm_iteratedFDeriv_const_le i (1 : ℝ) z).trans_eq norm_one) hf
    (fun y hy ↦ by
      simp only [one_mul, repr_inv_smul_sub_smul b hh.ne']
      exact sum_latticeBump_sub_eq_one_of_forall_notMem (hs y hy)) hh
  simpa only [repr_inv_smul_sub_smul b hh.ne', one_pow, mul_one, Nat.cast_pow,
    Nat.cast_ofNat] using this

/-- *The localizations to all the boxes of a lattice control the norm of a compactly supported
function*: for $`h > 0` and {lean}`f` of class $`C^k` with compact support,
$`\|f\|_{k,h}^2 \le (k + 1)^4 4^k 3^n \sum_m \|\chi(\operatorname{repr}_b(h^{-1} \cdot) - m) f\|_{k,h}^2`.
-/
theorem sq_semiclassicalSobolevNorm_le_tsum_sq_latticeBump_smul (hf : ContDiff ℝ k f)
    (hfc : HasCompactSupport f) (hh : 0 < h) :
    semiclassicalSobolevNorm k h f ^ 2 ≤ (k + 1) ^ 4 * 4 ^ k * 3 ^ n *
      ∑' m : Fin n → ℤ, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  obtain ⟨s, hs⟩ := exists_finset_forall_latticeBump_sub_eq_zero
    (hfc.image (f := fun y ↦ b.repr (h⁻¹ • y)) (by fun_prop)).isBounded
  refine (sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul b s hf
    (fun y hy m hm ↦ hs _ (mem_image_of_mem _ (subset_tsupport f hy)) m hm) hh).trans ?_
  gcongr
  exact (summable_sq_semiclassicalSobolevNorm_latticeBump_smul b hf
    (fun i hi ↦ hf.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hfc)
    hh).sum_le_tsum s fun _ _ ↦ sq_nonneg _

end TauCeti

/-! ### The lattice localization of the mixed norms in a tube -/

namespace Submodule

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Submodule ℝ E) [V.HasOrthogonalProjection] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
  {j : ℕ} {h : ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The box cutoff of a tube, $`\chi(\operatorname{repr}_b(N_{h^{-1}} y) - m)`, is the localization
of the cutoff $`\chi \circ \operatorname{repr}_b` about $`N_h(\operatorname{repr}_b^{-1}(m))` along
{lean}`V`. -/
private theorem latticeBump_repr_normalDilation_sub (hh : h ≠ 0) (m : Fin n → ℤ) (y : E) :
    latticeBump n (b.repr (V.normalDilation h⁻¹
        (y - V.normalDilation h (b.repr.symm (latticePoint m))))) =
      latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) := by
  rw [map_sub, V.normalDilation_inv_normalDilation hh, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Read in the rescaled normal coordinate, the localization of $`\chi \circ \operatorname{repr}_b`
about $`N_h(\operatorname{repr}_b^{-1}(m))` is the box cutoff at scale one. -/
private theorem latticeBump_repr_one_smul_sub (hh : h ≠ 0) (m : Fin n → ℤ) (y : E) :
    latticeBump n (b.repr ((1 : ℝ)⁻¹ •
        (y - V.normalDilation h⁻¹ (V.normalDilation h (b.repr.symm (latticePoint m)))))) =
      latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) := by
  rw [V.normalDilation_inv_normalDilation hh, inv_one, one_smul, one_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

/-- The constant $`16^j` of the tube bounds splits as $`4^j` from the isotropic bounds and
$`(2^j)^2` from the comparison of mixed and isotropic norms. -/
private theorem sixteen_pow_eq_four_pow_mul_sq_two_pow (j : ℕ) :
    (16 : ℝ) ^ j = 4 ^ j * (2 ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
  norm_num

/-- The localization of {lean}`f` to the box {lean}`m` of a tube, read in the rescaled normal
coordinate, is bounded by $`j + 1` times the localization of $`f \circ N_h` to the box {lean}`m` at
scale one. -/
private theorem mixedSemiclassicalSobolevNorm_latticeBump_smul_le (hf : ContDiff ℝ j f)
    (hh : 0 < h) (m : Fin n → ℤ) :
    V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ≤
      (j + 1) * semiclassicalSobolevNorm j 1 fun y ↦
        latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) • (f ∘ V.normalDilation h) y := by
  have := V.mixedSemiclassicalSobolevNorm_localization_le_mul
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) hf hh
    (V.normalDilation h (b.repr.symm (latticePoint m)))
  simpa only [Function.comp_apply, latticeBump_repr_normalDilation_sub V b hh.ne',
    latticeBump_repr_one_smul_sub V b hh.ne'] using this

/-- The localization of $`f \circ N_h` to the box {lean}`m` at scale one is bounded by $`2^j` times
the localization of {lean}`f` to the box {lean}`m` of the tube. -/
private theorem semiclassicalSobolevNorm_latticeBump_smul_le (hf : ContDiff ℝ j f) (hh : 0 < h)
    (m : Fin n → ℤ) :
    semiclassicalSobolevNorm j 1 (fun y ↦
        latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) • (f ∘ V.normalDilation h) y) ≤
      2 ^ j * V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) := by
  have := V.semiclassicalSobolevNorm_localization_le_mul
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) hf hh
    (V.normalDilation h (b.repr.symm (latticePoint m)))
  simpa only [Function.comp_apply, latticeBump_repr_normalDilation_sub V b hh.ne',
    latticeBump_repr_one_smul_sub V b hh.ne'] using this

/-- *The localizations to finitely many boxes of a tube are bounded by the norm.* Let {lean}`V` be
the normal subspace of a tube, {lean}`b` an orthonormal basis of {lean}`E`, {lean}`B` a bound for
the derivatives of $`\chi = \operatorname{latticeBump}(n)` through order {lean}`j`, and {lean}`s` a
finite set of lattice points. For $`h > 0` and {lean}`f` of class $`C^j` with square-integrable
mixed derivatives through total order {lean}`j`,

$`\sum_{m \in s} \|\chi(\operatorname{repr}_b(N_{h^{-1}} \cdot) - m) f\|_{j,h,V}^2 \le (j + 1)^6 16^j B^2 3^n \|f\|_{j,h,V}^2`,

where $`N_t = \operatorname{normalDilation}(V, t)`. The boxes are the images under $`N_h` of the
boxes of side $`2` of the lattice $`b(\mathbb{Z}^n)`; when {lean}`b` is adapted to
$`E = V \oplus V^\perp`, they have side $`2h` in the normal directions and $`2` along the tube. The
constant is independent of {lean}`h` and of {lean}`s`. -/
theorem sum_sq_mixedSemiclassicalSobolevNorm_latticeBump_smul_le (s : Finset (Fin n → ℤ)) {B : ℝ}
    (hB : ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ j f)
    (hfm : ∀ i ≤ j, ∀ a ≤ i, MemLp (V.mixedIteratedFDeriv i a f) 2) (hh : 0 < h) :
    ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2 ≤
      (j + 1) ^ 6 * 16 ^ j * B ^ 2 * 3 ^ n * V.mixedSemiclassicalSobolevNorm j h f ^ 2 := by
  -- The dilated field `f ∘ N_h` at scale one.
  obtain ⟨hgm, hg⟩ := V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le
    hf hfm hh
  have hiso := sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB
    (hf.comp (V.normalDilation h).contDiff) hgm one_pos
  calc ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
          (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2
      ≤ ∑ m ∈ s, ((j + 1) * semiclassicalSobolevNorm j 1 fun y ↦
          latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
            (f ∘ V.normalDilation h) y) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀
          (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _)
          (V.mixedSemiclassicalSobolevNorm_latticeBump_smul_le b hf hh m) 2
    _ = (j + 1) ^ 2 * ∑ m ∈ s, semiclassicalSobolevNorm j 1 (fun y ↦
          latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
            (f ∘ V.normalDilation h) y) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ mul_pow _ _ 2
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * B ^ 2 * 3 ^ n *
          semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) ^ 2) := by gcongr
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * B ^ 2 * 3 ^ n *
          (2 ^ j * V.mixedSemiclassicalSobolevNorm j h f) ^ 2) := by
        gcongr
        exact semiclassicalSobolevNorm_nonneg j zero_le_one _
    _ = _ := by
        rw [sixteen_pow_eq_four_pow_mul_sq_two_pow]
        ring

/-- *The localizations to the boxes of a tube control the norm.* Let {lean}`V` be the normal
subspace of a tube, {lean}`b` an orthonormal basis of {lean}`E` and {lean}`s` a finite set of
lattice points containing every box that meets the support of {lean}`f`:
$`\chi(\operatorname{repr}_b(N_{h^{-1}} y) - m) = 0` whenever $`f y \ne 0` and $`m \notin s`, where
$`N_t = \operatorname{normalDilation}(V, t)`. For $`h > 0` and {lean}`f` of class $`C^j`,

$`\|f\|_{j,h,V}^2 \le (j + 1)^6 16^j 3^n \sum_{m \in s} \|\chi(\operatorname{repr}_b(N_{h^{-1}} \cdot) - m) f\|_{j,h,V}^2`.

The constant is independent of {lean}`h` and of {lean}`s`. -/
theorem sq_mixedSemiclassicalSobolevNorm_le_sum_sq_latticeBump_smul (s : Finset (Fin n → ℤ))
    (hf : ContDiff ℝ j f)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s,
      latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) = 0)
    (hh : 0 < h) :
    V.mixedSemiclassicalSobolevNorm j h f ^ 2 ≤ (j + 1) ^ 6 * 16 ^ j * 3 ^ n *
      ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2 := by
  -- The dilated field `f ∘ N_h` is covered by the boxes `s` at scale one.
  have hg : ContDiff ℝ j (f ∘ V.normalDilation h) := hf.comp (V.normalDilation h).contDiff
  have hgs : ∀ y ∈ Function.support (f ∘ V.normalDilation h), ∀ m ∉ s,
      latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) = 0 := fun y hy m hm ↦ by
    simpa only [inv_one, one_smul, V.normalDilation_inv_normalDilation hh.ne'] using hs _ hy m hm
  have hgc := hasCompactSupport_of_forall_latticeBump_eq_zero b one_ne_zero hgs
  have hgm : ∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (f ∘ V.normalDilation h)) 2 := fun i hi ↦
    hg.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hgc
  have hiso := sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul b s hg hgs one_pos
  calc V.mixedSemiclassicalSobolevNorm j h f ^ 2
      ≤ ((j + 1) * semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h)) ^ 2 :=
        pow_le_pow_left₀ (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _)
          (V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
            hh hgm).2 2
    _ = (j + 1) ^ 2 * semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) ^ 2 := mul_pow _ _ 2
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * 3 ^ n * ∑ m ∈ s,
          semiclassicalSobolevNorm j 1 (fun y ↦
            latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
              (f ∘ V.normalDilation h) y) ^ 2) := by gcongr
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * 3 ^ n * ∑ m ∈ s,
          (2 ^ j * V.mixedSemiclassicalSobolevNorm j h (fun y ↦
            latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y)) ^ 2) := by
        gcongr with m
        · exact semiclassicalSobolevNorm_nonneg j zero_le_one _
        · exact V.semiclassicalSobolevNorm_latticeBump_smul_le b hf hh m
    _ = _ := by
        simp only [mul_pow, ← Finset.mul_sum]
        rw [sixteen_pow_eq_four_pow_mul_sq_two_pow]
        ring

end Submodule
