/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.L2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Truncation
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral truncation of the Laplacian of a closed product

Let $`M` and $`N` be closed manifolds with smooth Riemannian metrics, and give $`M \times N` the
product metric. Let $`u_i` and $`v_j` be smooth eigenfunctions, $`\Delta u_i = -\mu_i u_i` and
$`\Delta v_j = -\nu_j v_j`, whose classes form Hilbert bases $`b` of $`L^2(M)` and $`b'` of
$`L^2(N)`. The classes of the products $`u_i \boxtimes v_j : (x, y) \mapsto u_i(x) \cdot v_j(y)`
form the Hilbert basis

$`B = ` the image of {name}`HilbertBasis.tensorProduct` of $`b` and $`b'` under
{name}`HilbertBasis.mapₗᵢ` with {name}`TauCeti.Manifold.prodL2Equiv` $`I, M, J, N`

of $`L^2(M \times N)`, the image of the product basis of $`L^2(M) \hat{\otimes} L^2(N)`, and
$`u_i \boxtimes v_j` is an eigenfunction of $`-\Delta` on $`M \times N` with eigenvalue
$`\mu_i + \nu_j` ({name}`TauCeti.Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul`). Since the
rough Laplacian of the flat connection on the trivial line bundle is $`-\Delta`, the shifted
connection Laplacians $`L = 1 + \nabla\cdot\nabla` of $`M`, $`N` and $`M \times N` have the
eigenvalues $`1 + \mu_i`, $`1 + \nu_j` and $`(1 + \mu_i) + (1 + \nu_j) - 1 = \mu_i + \nu_j + 1` in
these bases. The spectral truncation of the product Laplacian at $`R^2` is the projection

$`\Pi_R = B.\operatorname{projection}\{(i, j) \mid \mu_i + \nu_j + 1 \le R^2\}`

onto the products of eigenfunctions with eigenvalue of $`L_{M \times N}` at most $`R^2`. This file
shows:

* only finitely many pairs $`(i, j)` are kept by $`\Pi_R`
  ({forward}`TauCeti.Manifold.SobolevH1.finite_setOf_add_add_one_le`), so $`\Pi_R` is the projection
  onto the {name}`Finset` of those pairs, to which the amplification formulas
  {name}`TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset` and
  {name}`TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset` of
  {module}`TauCeti.Geometry.Manifold.Riemannian.Prod.L2` apply;
* $`\Pi_R` has finite rank
  ({forward}`TauCeti.Manifold.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le`);
* every bounded operator $`T` on $`L^2(M \times N)` is approximated by $`T \circ \Pi_R` in the
  operator norm from $`H^1(M \times N)` to the target,
  $`\|T \circ J - T \circ \Pi_R \circ J\| \le \|T\| / R`, where
  $`J : H^1(M \times N) \to L^2(M \times N)` is the value map
  ({forward}`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le`).

Combined with the amplification formulas of {module}`TauCeti.Geometry.Manifold.Riemannian.Prod.L2`:
for the amplification $`S \otimes 1` of a bounded operator $`S` on $`L^2(M)`, read on
$`L^2(M \times N)` through the unitary $`L^2(M) \hat{\otimes} L^2(N) \simeq L^2(M \times N)`, the
truncation $`(S \otimes 1) \circ \Pi_R` is the finite sum of rank-one operators
$`f \mapsto \langle u_i \boxtimes v_j, f \rangle \, (S u_i) \boxtimes v_j` over the pairs kept by
$`\Pi_R` ({name}`TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset`), and
likewise for $`1 \otimes S'`
({name}`TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset`). When every
$`S b_i` is the class of a smooth function $`w_i`, as for a smoothing operator $`S`, this finite sum
is the integral operator of the smooth kernel

$`K((x, y), (x', y')) = \sum w_i(x) v_j(y) u_i(x') v_j(y')`

on $`(M \times N) \times (M \times N)`, for any finite set of pairs in place of those kept by
$`\Pi_R`
({forward}`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`),
and likewise for $`1 \otimes S'`
({forward}`TauCeti.Manifold.SobolevH1.exists_lTensorCompletion_comp_projection_eq_integralOperatorL2`).
This is the case $`M \times N` of the single-manifold statement
{name}`TauCeti.Manifold.SobolevH1.exists_comp_projection_eq_integralOperatorL2`.

Together these approximate the bounded amplified terms $`S \otimes 1` and $`1 \otimes S'` of an
operator on $`M \times N`, in the norm of $`H^1(M \times N) \to L^2(M \times N)`, by integral
operators with smooth kernels, with error at most $`\|S\| / R` (respectively $`\|S'\| / R`); the
statements record only that such kernels exist, while the proofs use the kernels of the truncations
above. To prove them, apply the truncation estimate to the amplification read on $`L^2(M \times N)`,
whose norm is at most $`\|S\|` by {name}`ContinuousLinearMap.norm_rTensorCompletion_le` (or
{name}`ContinuousLinearMap.norm_lTensorCompletion_le`) and the unitarity of
{name}`TauCeti.Manifold.prodL2Equiv`. These are
{forward (full := TauCeti.Manifold.SobolevH1.exists_norm_rTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le)}`exists_norm_rTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le`
and
{forward (full := TauCeti.Manifold.SobolevH1.exists_norm_lTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le)}`exists_norm_lTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le`
in the namespace {name}`TauCeti.Manifold.SobolevH1`. Such amplified terms arise as the smoothing
remainders of the factors of an external product of two elliptic operators.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators).
* M. Berger, P. Gauduchon, E. Mazet, _Le spectre d'une variété riemannienne_, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
-/

public section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N] [IsManifold J ∞ N]
  [T2Space N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {ι κ : Type*} {b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N))}
  {u : ι → C^∞⟮I, M; ℝ⟯} {v : κ → C^∞⟮J, N; ℝ⟯} {μ : ι → ℝ} {ν : κ → ℝ}

/-- *Finiteness of the product spectral truncation indices.* Let $`u_i` and $`v_j` be smooth
eigenfunctions, $`\Delta u_i = -\mu_i u_i` and $`\Delta v_j = -\nu_j v_j`, whose classes form
Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'` of $`L^2(N)`. Then only finitely many pairs
$`(i, j)` satisfy $`\mu_i + \nu_j + 1 \le C`. -/
theorem finite_setOf_add_add_one_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (C : ℝ) : {p : ι × κ | μ p.1 + ν p.2 + 1 ≤ C}.Finite :=
  finite_setOf_add_one_le (μ := fun p ↦ μ p.1 + ν p.2)
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) C

/-- *The spectral truncation of the product Laplacian has finite rank.* Let $`u_i` and $`v_j` be
smooth eigenfunctions, $`\Delta u_i = -\mu_i u_i` and $`\Delta v_j = -\nu_j v_j`, whose classes form
Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'` of $`L^2(N)`. In the product basis $`B` of
$`L^2(M \times N)`, the projection onto the products $`u_i \boxtimes v_j` with
$`\mu_i + \nu_j + 1 \le C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_add_one_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (C : ℝ) :
    ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ C} :
      Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →ₗ[ℝ]
        Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))).HasFiniteRange :=
  HilbertBasis.hasFiniteRange_projection _ _ (finite_setOf_add_add_one_le hu hμ hv hν C)

/-- *The spectral truncation estimate on a closed product.* Let $`u_i` and $`v_j` be smooth
eigenfunctions, $`\Delta u_i = -\mu_i u_i` and $`\Delta v_j = -\nu_j v_j`, whose classes form
Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'` of $`L^2(N)`, and let
$`\Pi_R = B.\operatorname{projection}\{(i, j) \mid \mu_i + \nu_j + 1 \le R^2\}` be the spectral
truncation at $`R^2` of the shifted Laplacian of $`M \times N` in the product basis $`B` of
$`L^2(M \times N)`. For every bounded operator {lean}`T` on $`L^2(M \times N)` and $`R > 0`,

$`\|T \circ J - T \circ \Pi_R \circ J\| \le \|T\| / R`

in the operator norm from $`H^1(M \times N)`, where $`J : H^1(M \times N) \to L^2(M \times N)` is
the value map. -/
theorem norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →L[ℝ] X) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp - T ∘L ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ R ^ 2}) ∘L
        (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖T‖ / R :=
  -- The ascription `(· :)` elaborates the term before comparing it with the goal; elaborating it
  -- against the goal unfolds the product basis and exhausts the heartbeat limit.
  (norm_comp_toLp_sub_comp_projection_comp_toLp_le (μ := fun p ↦ μ p.1 + ν p.2)
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) T hR :)

/-! ### Smooth kernels of the truncated amplifications -/

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] in
/-- The amplification $`S \otimes 1`, read on $`L^2(M \times N)`, sends the product basis vector
$`B(i, j)`, the class of $`u_i \boxtimes v_j`, to the class of $`f \boxtimes v_j` when $`S b_i` is
the class of the smooth function {lean}`f`. -/
private theorem rTensorCompletion_mapₗᵢ_tensorProduct (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) {p : ι × κ}
    {f : C^∞⟮I, M; ℝ⟯} (hf : S (b p.1) = toLp (ofSmooth f)) :
    (((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
        S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
        ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _))
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) =
      toLp (ofSmooth (f.comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd)) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', LinearIsometryEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.rTensorCompletion_tmul, prodL2Equiv_coe_tmul, hf, ← hv,
    toLp_ofSmooth_prod_mul]

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] in
/-- The amplification $`1 \otimes S'`, read on $`L^2(M \times N)`, sends the product basis vector
$`B(i, j)`, the class of $`u_i \boxtimes v_j`, to the class of $`u_i \boxtimes g` when $`S' b'_j` is
the class of the smooth function {lean}`g`. -/
private theorem lTensorCompletion_mapₗᵢ_tensorProduct (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N)) {p : ι × κ}
    {g : C^∞⟮J, N; ℝ⟯} (hg : S' (b' p.2) = toLp (ofSmooth g)) :
    (((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
        S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
        ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _))
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) =
      toLp (ofSmooth ((u p.1).comp ContMDiffMap.fst * g.comp ContMDiffMap.snd)) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', LinearIsometryEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.lTensorCompletion_tmul, prodL2Equiv_coe_tmul, hg, ← hu,
    toLp_ofSmooth_prod_mul]

omit [I.Boundaryless] [J.Boundaryless] in
/-- *The truncated amplification $`(S \otimes 1) \circ \Pi` has a smooth kernel.* Let the classes of
smooth functions $`u_i` and $`v_j` form Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'` of
$`L^2(N)`, let $`B` be the product basis of $`L^2(M \times N)` and {lean}`s` a finite set of pairs.
For a bounded operator {lean}`S` on $`L^2(M)` sending each $`b_i`, $`(i, j) \in s`, to the class of
a smooth function $`w_i`, as a smoothing operator does, the amplification $`S \otimes 1`, read on
$`L^2(M \times N)` and composed with the projection onto the $`B(i, j)`, $`(i, j) \in s`, is the
integral operator of the smooth kernel

$`K((x, y), (x', y')) = \sum_{(i, j) \in s} w_i(x) v_j(y) u_i(x') v_j(y')`

on $`(M \times N) \times (M \times N)`. -/
theorem exists_rTensorCompletion_comp_projection_eq_integralOperatorL2
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M))
    (s : Finset (ι × κ)) {w : ι → C^∞⟮I, M; ℝ⟯}
    (hw : ∀ p ∈ s, S (b p.1) = toLp (ofSmooth (w p.1))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      (∀ z z', K (z, z') = ∑ p ∈ s, w p.1 z.1 * v p.2 z.2 * (u p.1 z'.1 * v p.2 z'.2)) ∧
      ((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
          ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)).projection s =
        integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
          (riemannianVolume (I.prod J) (M × N))
          (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
            (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) := by
  obtain ⟨K, hK, hT⟩ := exists_comp_projection_eq_integralOperatorL2
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv) _ s
    fun p hp ↦ rTensorCompletion_mapₗᵢ_tensorProduct hv S (hw p hp)
  exact ⟨K, fun z z' ↦ by simp [hK, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply],
    by simpa only [ContinuousLinearMap.comp_assoc] using hT⟩

omit [I.Boundaryless] [J.Boundaryless] in
/-- *The truncated amplification $`(1 \otimes S') \circ \Pi` has a smooth kernel.* Let the classes
of smooth functions $`u_i` and $`v_j` form Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'` of
$`L^2(N)`, let $`B` be the product basis of $`L^2(M \times N)` and {lean}`s` a finite set of pairs.
For a bounded operator {lean}`S'` on $`L^2(N)` sending each $`b'_j`, $`(i, j) \in s`, to the class
of a smooth function $`w'_j`, the amplification $`1 \otimes S'`, read on $`L^2(M \times N)` and
composed with the projection onto the $`B(i, j)`, $`(i, j) \in s`, is the integral operator of the
smooth kernel

$`K((x, y), (x', y')) = \sum_{(i, j) \in s} u_i(x) w'_j(y) u_i(x') v_j(y')`

on $`(M \times N) \times (M \times N)`. -/
theorem exists_lTensorCompletion_comp_projection_eq_integralOperatorL2
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N))
    (s : Finset (ι × κ)) {w' : κ → C^∞⟮J, N; ℝ⟯}
    (hw' : ∀ p ∈ s, S' (b' p.2) = toLp (ofSmooth (w' p.2))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      (∀ z z', K (z, z') = ∑ p ∈ s, u p.1 z.1 * w' p.2 z.2 * (u p.1 z'.1 * v p.2 z'.2)) ∧
      ((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
          ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
          ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)).projection s =
        integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
          (riemannianVolume (I.prod J) (M × N))
          (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
            (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) := by
  obtain ⟨K, hK, hT⟩ := exists_comp_projection_eq_integralOperatorL2
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv) _ s
    fun p hp ↦ lTensorCompletion_mapₗᵢ_tensorProduct hu S' (hw' p hp)
  exact ⟨K, fun z z' ↦ by simp [hK, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply],
    by simpa only [ContinuousLinearMap.comp_assoc] using hT⟩

/-- *Approximation of $`S \otimes 1` by operators with smooth kernels in $`H^1(M \times N)`.* Let
$`u_i` and $`v_j` be smooth eigenfunctions, $`\Delta u_i = -\mu_i u_i` and
$`\Delta v_j = -\nu_j v_j`, whose classes form Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'`
of $`L^2(N)`, and let {lean}`S` be a bounded operator on $`L^2(M)` sending each $`b_i` with
$`\mu_i + 1 \le R^2` to the class of a smooth function, as a smoothing operator does. For $`R > 0`
there is an integral operator $`T_K` with a smooth kernel $`K` on
$`(M \times N) \times (M \times N)` approximating the amplification $`S \otimes 1`, read on
$`L^2(M \times N)`, in the operator norm from $`H^1(M \times N)`:

$`\|(S \otimes 1) \circ J - T_K \circ J\| \le \|S\| / R`,

where $`J : H^1(M \times N) \to L^2(M \times N)` is the value map. The statement records only that
such a $`K` exists. For the explicit smooth kernel of $`S \otimes 1` composed with the projection
onto finitely many vectors of the product basis, see
{name}`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`.
-/
theorem exists_norm_rTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) {R : ℝ} (hR : 0 < R)
    {w : ι → C^∞⟮I, M; ℝ⟯} (hw : ∀ i, μ i + 1 ≤ R ^ 2 → S (b i) = toLp (ofSmooth (w i))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      ‖(((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
            S.rTensorCompletion (Lp ℝ 2 (riemannianVolume J N)) ∘L
            ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _)) ∘L toLp -
          integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
            (riemannianVolume (I.prod J) (M × N))
            (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
              (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) ∘L
            (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖S‖ / R := by
  have hν₀ (j : κ) : 0 ≤ ν j :=
    nonneg_of_mem_weakEigenspace_of_toLp_ne_zero
      (ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hν j))
      (by rw [hv]; exact b'.orthonormal.ne_zero j)
  obtain ⟨K, hK⟩ := exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) _ hR
    fun p hp ↦ rTensorCompletion_mapₗᵢ_tensorProduct hv S (hw p.1 (by linarith [hν₀ p.2]))
  exact ⟨K, hK.trans (div_le_div_of_nonneg_right (by
    simpa only [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] using
      ContinuousLinearMap.norm_rTensorCompletion_le S) hR.le)⟩

/-- *Approximation of $`1 \otimes S'` by operators with smooth kernels in $`H^1(M \times N)`.* Let
$`u_i` and $`v_j` be smooth eigenfunctions, $`\Delta u_i = -\mu_i u_i` and
$`\Delta v_j = -\nu_j v_j`, whose classes form Hilbert bases {lean}`b` of $`L^2(M)` and {lean}`b'`
of $`L^2(N)`, and let {lean}`S'` be a bounded operator on $`L^2(N)` sending each $`b'_j` with
$`\nu_j + 1 \le R^2` to the class of a smooth function. For $`R > 0` there is an integral operator
$`T_K` with a smooth kernel $`K` on $`(M \times N) \times (M \times N)` approximating the
amplification $`1 \otimes S'`, read on $`L^2(M \times N)`, in the operator norm from
$`H^1(M \times N)`:

$`\|(1 \otimes S') \circ J - T_K \circ J\| \le \|S'\| / R`,

where $`J : H^1(M \times N) \to L^2(M \times N)` is the value map. The statement records only that
such a $`K` exists. For the explicit smooth kernel of $`1 \otimes S'` composed with the projection
onto finitely many vectors of the product basis, see
{name}`TauCeti.Manifold.SobolevH1.exists_lTensorCompletion_comp_projection_eq_integralOperatorL2`.
-/
theorem exists_norm_lTensorCompletion_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N)) {R : ℝ} (hR : 0 < R)
    {w' : κ → C^∞⟮J, N; ℝ⟯} (hw' : ∀ j, ν j + 1 ≤ R ^ 2 → S' (b' j) = toLp (ofSmooth (w' j))) :
    ∃ K : C^∞⟮(I.prod J).prod (I.prod J), (M × N) × (M × N); ℝ⟯,
      ‖(((prodL2Equiv I M J N).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
            S'.lTensorCompletion (Lp ℝ 2 (riemannianVolume I M)) ∘L
            ((prodL2Equiv I M J N).symm.toContinuousLinearEquiv : _ →L[ℝ] _)) ∘L toLp -
          integralOperatorL2 (riemannianVolume (I.prod J) (M × N))
            (riemannianVolume (I.prod J) (M × N))
            (ContinuousMap.toLp 2 ((riemannianVolume (I.prod J) (M × N)).prod
              (riemannianVolume (I.prod J) (M × N))) ℝ (ContinuousMap.ofClass K)) ∘L
            (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖S'‖ / R := by
  have hμ₀ (i : ι) : 0 ≤ μ i :=
    nonneg_of_mem_weakEigenspace_of_toLp_ne_zero
      (ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hμ i))
      (by rw [hu]; exact b.orthonormal.ne_zero i)
  obtain ⟨K, hK⟩ := exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le
    (toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct hu hv)
    (fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))) _ hR
    fun p hp ↦ lTensorCompletion_mapₗᵢ_tensorProduct hu S' (hw' p.2 (by linarith [hμ₀ p.1]))
  exact ⟨K, hK.trans (div_le_div_of_nonneg_right (by
    simpa only [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv] using
      ContinuousLinearMap.norm_lTensorCompletion_le S') hR.le)⟩

end TauCeti.Manifold.SobolevH1
