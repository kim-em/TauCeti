/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Fin.Tuple
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Singular.Sublevel
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
public import TauCeti.Geometry.Manifold.Morse.Bott.Index.One
public import TauCeti.Geometry.Manifold.Morse.Bott.RankDegreeHomology
public import TauCeti.Geometry.Manifold.Morse.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.Order.Sublevel
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Geometry.Manifold.Morse.Bott.Projectivization
import TauCeti.LinearAlgebra.ExtendByZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossing a critical hyperplane of real projective space

On $`\mathbb{RP}^N = \mathbb{P}(\mathbb{R}, \operatorname{Fin}(N + 1) \to \mathbb{R})` consider the
moment function with weight $`1` on the first $`N` homogeneous coordinates and weight $`0` on the
last one ({forward}`TauCeti.projectiveHyperplaneMomentFunction`),

$`f([v]) = \left(\sum_{i < N} v_i^2\right) / \sum_i v_i^2 = 1 - v_N^2 / \sum_i v_i^2`.

For $`N \ge 2` its weights are not distinct, so it is not a Morse function. Its critical set is the
point $`[e_N]`, where $`f` takes its minimum $`0`, together with the hyperplane $`\{v_N = 0\}`
({forward}`TauCeti.criticalPoints_projectiveHyperplaneMomentFunction`). For $`N \ge 1` this
hyperplane is a copy of $`\mathbb{RP}^{N-1}`, on which $`f` attains its maximum $`1`
({forward}`TauCeti.projectiveHyperplaneMomentFunction_eq_one_iff`).

The Morse index is $`1` at every point of the hyperplane
({forward}`TauCeti.manifoldMorseIndex_projectiveHyperplaneMomentFunction_of_notMem_affineOpen`): the
only weight below the value $`1` is the weight $`0` of the normal coordinate $`v_N`. Like every
projective moment function ({name}`TauCeti.exists_isMorseBottFamily_projectiveMomentFunction`), it
is Morse–Bott. For $`N \ge 1` the hyperplane is the image of $`\mathbb{RP}^{N-1}` under the smooth
embedding $`[v] \mapsto [v : 0]` ({forward}`TauCeti.projectiveHyperplaneEmbedding`, an instance of
the embedding {name}`Projectivization.isSmoothEmbedding_map` of a linear inclusion), and it is a
nondegenerate critical submanifold
({forward}`TauCeti.isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding`). The
hyperplane and the minimum, embedded as copies of $`\mathbb{RP}^{N-1}` and of the point
$`\mathbb{RP}^0`, form a Morse–Bott family
({forward}`TauCeti.isMorseBottFamily_projectiveHyperplaneMomentFunction`). These are the general
theorems {name}`TauCeti.isNondegenerateCriticalSubmanifold_projectiveMomentFunction` and
{name}`TauCeti.isMorseBottFamily_projectiveMomentFunction` for the weights $`1, \ldots, 1, 0`. Since
$`\mathbb{RP}^{N-1}` needs $`N \ge 1`, every declaration of the section on the critical components
is stated with ambient space $`\mathbb{RP}^{N+1}`, that is, with $`N + 1` in place of $`N`. The
negative normal bundle of the hyperplane is its normal line bundle in $`\mathbb{RP}^N`, the
tautological line bundle of $`\mathbb{RP}^{N-1}`; for $`N = 2` it is the Möbius line over the circle
$`\mathbb{RP}^1`. This identification of the bundle is background here; what is formalized below is
the property of it that the homology across the level sees, namely that it is not orientable for
$`N \ge 2`.

Below the top level, every sublevel $`\{f \le c\}` with $`0 \le c < 1` lies in the affine chart
where $`v_N \ne 0`, and in that chart it is the ball
$`\{z \mid \|z\|_2^2 / (1 + \|z\|_2^2) \le c\}`, so it is contractible
({forward}`TauCeti.contractibleSpace_sublevel_projectiveHyperplaneMomentFunction`). Hence for
$`1 \le d` the relative homology of the critical band
$`(\{f \le d\}, \{f \le c\}) = (\mathbb{RP}^N, \{f \le c\})` is the reduced homology of
$`\mathbb{RP}^N`: it vanishes in degree $`0`
({forward}`TauCeti.isZero_singularHomology_zero_sublevelPair_projectiveHyperplaneMomentFunction`)
and agrees with $`H_k(\mathbb{RP}^N)` in every positive degree $`k`
({name}`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`). With integer coefficients it
is $`\mathbb{Z}/2` in the odd degrees $`k < N`, and it vanishes in the even positive degrees for
every coefficient ring in which $`2` is right-regular.

This is a test of the Morse–Bott attachment formula
$`H_k(M_{c+\varepsilon}, M_{c-\varepsilon}) \cong H_{k-\lambda}(C; o(\nu^-))` for a critical
component $`C` of index $`\lambda`, whose coefficients are twisted by the orientation system
$`o(\nu^-)` of the negative normal bundle. For $`N = 2` the component is the circle, $`\lambda = 1`,
and the band has $`H_1(\mathbb{RP}^2, \{f \le c\}; \mathbb{Z}) \cong \mathbb{Z}/2`
({forward}`TauCeti.singularHomologyOneSublevelPairProjectiveHyperplaneMomentFunctionTwoLinearEquiv`),
the zeroth homology of the circle with coefficients twisted by the Möbius orientation system. It is
not $`\mathbb{Z}`, the zeroth homology of the circle with constant integer coefficients
({forward}`TauCeti.not_nonempty_linearEquiv_int_projectiveHyperplaneMomentFunction`), so the
integral formula cannot be stated with untwisted coefficients.

Read backwards through the integral identification of the homology across a Morse–Bott level in the
degree of the index
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_vectorBundleOrientation_iff_nonempty_singularHomology_sublevelPair_linearEquiv)}`nonempty_vectorBundleOrientation_iff_nonempty_singularHomology_sublevelPair_linearEquiv`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`), this
computation decides the orientability of the negative normal bundle: for every smooth fibre metric,
the negative normal bundle of the hyperplane $`\mathbb{RP}^N` of $`\mathbb{RP}^{N+1}` is orientable
exactly when $`N = 0`, that is, when the hyperplane is a point
({forward}`TauCeti.nonempty_vectorBundleOrientation_negativeNormalSpace_projectiveHyperplaneEmbedding_iff`).
For $`N = 1` this is the non-orientable Möbius line over the circle
$`\mathbb{RP}^1 \subset \mathbb{RP}^2`.

Read forwards in every degree, the same identification computes the homology of the hyperplane
$`\mathbb{RP}^N` with coefficients twisted by the orientation local system $`o(\nu^-)` of its
negative normal line: $`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R) \cong H_{k+1}(\mathbb{RP}^{N+1}; R)`
for every ring $`R`
({forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`).
It is $`R / 2R` in even degrees $`k < N`, the $`2`-torsion of $`R` in odd degrees $`k \le N`, $`R`
in degree $`N` when $`N` is even, and zero above $`N`. With integer coefficients
$`H_0(\mathbb{RP}^N; o(\nu^-)) \cong \mathbb{Z}/2` for $`N \ge 1`, which is not
$`H_0(\mathbb{RP}^N; \mathbb{Z}) \cong \mathbb{Z}`
({forward}`TauCeti.not_nonempty_twistedHomology_zero_projectiveHyperplaneEmbedding_iso_singularHomology`):
for the Möbius line over the circle, replacing the twisted coefficients of the integral Thom
comparison by constant ones gives the wrong group.

## Main results

* {forward}`TauCeti.criticalPoints_projectiveHyperplaneMomentFunction`: the critical set is the
  point $`[e_N]` together with the hyperplane $`\{v_N = 0\}`.
* {forward}`TauCeti.projectiveHyperplaneMomentFunction_eq_one_iff`: the hyperplane is the level set
  $`f^{-1}(1)`.
* {forward}`TauCeti.range_projectiveHyperplaneEmbedding`: the embedding $`[v] \mapsto [v : 0]` of
  $`\mathbb{RP}^N` into $`\mathbb{RP}^{N+1}` has image the hyperplane $`\{v_{N+1} = 0\}`.
* {forward}`TauCeti.isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding`: the
  hyperplane $`\{v_{N+1} = 0\}` of $`\mathbb{RP}^{N+1}` is a Morse–Bott critical submanifold.
* {forward}`TauCeti.manifoldMorseIndex_projectiveHyperplaneMomentFunction_of_notMem_affineOpen`: the
  Morse index at every point of the hyperplane is $`1`.
* {forward}`TauCeti.isMorseBottFamily_projectiveHyperplaneMomentFunction`: on $`\mathbb{RP}^{N+1}`,
  the hyperplane $`\{v_{N+1} = 0\}` and the minimum $`[e_{N+1}]` exhibit the moment function as a
  Morse–Bott function.
* {forward}`TauCeti.contractibleSpace_sublevel_projectiveHyperplaneMomentFunction`: the sublevels
  $`\{f \le c\}` with $`0 \le c < 1` are contractible.
* {forward}`TauCeti.isZero_singularHomology_zero_sublevelPair_projectiveHyperplaneMomentFunction`:
  the relative homology of a band crossing the top level vanishes in degree $`0`; in positive
  degrees it is the homology of $`\mathbb{RP}^N` by
  {name}`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`.
* {forward}`TauCeti.singularHomologySublevelPairProjectiveHyperplaneMomentFunctionIntLinearEquivOfOdd`
  and
  {forward}`TauCeti.isZero_singularHomology_sublevelPair_projectiveHyperplaneMomentFunction_of_even`:
  it is $`\mathbb{Z}/2` in odd degrees below $`N` with integer coefficients, and zero in even
  degrees when $`2` is right-regular in the coefficients.
* {forward}`TauCeti.singularHomologyOneSublevelPairProjectiveHyperplaneMomentFunctionTwoLinearEquiv`
  and {forward}`TauCeti.not_nonempty_linearEquiv_int_projectiveHyperplaneMomentFunction`: on
  $`\mathbb{RP}^2` the band crossing the critical circle has $`H_1 \cong \mathbb{Z}/2`, and for
  $`N \ge 2` the band crossing the critical hyperplane has $`H_1` not isomorphic to $`\mathbb{Z}`.
* {forward}`TauCeti.nonempty_vectorBundleOrientation_negativeNormalSpace_projectiveHyperplaneEmbedding_iff`:
  the negative normal bundle of the hyperplane $`\mathbb{RP}^N` of $`\mathbb{RP}^{N+1}` is
  orientable exactly when $`N = 0`.
* {forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`:
  the homology of the hyperplane $`\mathbb{RP}^N` twisted by the orientation system of its negative
  normal line is the homology of $`\mathbb{RP}^{N+1}` shifted down by one.
* {forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_linearEquiv_of_even`,
  {forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_int_linearEquiv_of_even`,
  {forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_linearEquiv_of_odd`,
  {forward}`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_top_linearEquiv_of_even`
  and {forward}`TauCeti.isZero_twistedHomology_projectiveHyperplaneEmbedding_of_lt`: this twisted
  homology in every degree.
* {forward}`TauCeti.not_nonempty_twistedHomology_zero_projectiveHyperplaneEmbedding_iso_singularHomology`:
  for $`N \ge 1` its integral $`H_0` is not the untwisted $`H_0(\mathbb{RP}^N; \mathbb{Z})`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse Theory_, course notes, 2006,
  Theorem 15.4, p. 146.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Example 2.42, and Section 3.H
  (homology with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

variable {N : ℕ}

variable (N) in
/-- The moment function on
$`\mathbb{RP}^N = \mathbb{P}(\mathbb{R}, \operatorname{Fin}(N + 1) \to \mathbb{R})` with weight $`1`
on the first {lean}`N` homogeneous coordinates and weight $`0` on the last one,
$`[v] \mapsto \left(\sum_{i < N} v_i^2\right) / \sum_i v_i^2`. Its critical set is the point
$`[e_N]` and the hyperplane $`\{v_N = 0\}`. -/
def projectiveHyperplaneMomentFunction : ℙ ℝ (Fin (N + 1) → ℝ) → ℝ :=
  projectiveMomentFunction ℝ fun i ↦ if i = Fin.last N then 0 else 1

/-- The moment function with weights $`1, \ldots, 1, 0` as a
{name}`TauCeti.projectiveMomentFunction`. -/
theorem projectiveHyperplaneMomentFunction_def :
    projectiveHyperplaneMomentFunction N =
      projectiveMomentFunction ℝ fun i ↦ if i = Fin.last N then 0 else 1 :=
  (rfl)

/-- The moment function is smooth. -/
theorem contMDiff_projectiveHyperplaneMomentFunction {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ) r (projectiveHyperplaneMomentFunction N) :=
  contMDiff_projectiveMomentFunction _

/-- The moment function in homogeneous coordinates: $`f([v]) = 1 - v_N^2 / \sum_i v_i^2`. -/
@[simp]
theorem projectiveHyperplaneMomentFunction_mk (v : Fin (N + 1) → ℝ) (hv : v ≠ 0) :
    projectiveHyperplaneMomentFunction N (mk ℝ v hv) =
      1 - v (Fin.last N) ^ 2 / ∑ i, v i ^ 2 := by
  have hsum : ∑ i, (if i = Fin.last N then (0 : ℝ) else 1) * v i ^ 2 =
      ∑ i, v i ^ 2 - v (Fin.last N) ^ 2 := by
    simp [Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
  rw [projectiveHyperplaneMomentFunction, projectiveMomentFunction_mk]
  simp only [Real.norm_eq_abs, sq_abs, hsum]
  rw [sub_div, div_self (by simpa using (sum_norm_sq_pos hv).ne')]

/-- The moment function is at most $`1`, its value on the critical hyperplane. -/
theorem projectiveHyperplaneMomentFunction_le_one (x : ℙ ℝ (Fin (N + 1) → ℝ)) :
    projectiveHyperplaneMomentFunction N x ≤ 1 := by
  rw [projectiveHyperplaneMomentFunction_def]
  exact projectiveMomentFunction_le (fun i ↦ by split_ifs <;> norm_num) x

/-- The level set $`f^{-1}(1)` is the hyperplane $`\{v_N = 0\}`, the complement of the affine open
where the last homogeneous coordinate is nonzero. -/
theorem projectiveHyperplaneMomentFunction_eq_one_iff {x : ℙ ℝ (Fin (N + 1) → ℝ)} :
    projectiveHyperplaneMomentFunction N x = 1 ↔ x ∉ affineOpen (Fin.last N) := by
  induction x using Projectivization.ind with | h v hv =>
  rw [projectiveHyperplaneMomentFunction_mk, mk_mem_affineOpen_iff, not_not, sub_eq_self,
    div_eq_zero_iff, or_iff_left (by simpa using (sum_norm_sq_pos hv).ne'),
    pow_eq_zero_iff two_ne_zero]

/-- In the affine chart where the last homogeneous coordinate is $`1`, the moment function is
$`z \mapsto \|z\|_2^2 / (1 + \|z\|_2^2)`. -/
theorem projectiveHyperplaneMomentFunction_affineChart_symm (z : Fin N → ℝ) :
    projectiveHyperplaneMomentFunction N ((affineChart (Fin.last N)).symm z) =
      (∑ j, z j ^ 2) / (1 + ∑ j, z j ^ 2) := by
  have h := congrFun (projectiveMomentFunction_comp_affineChart_symm (𝕜 := ℝ)
    (fun i ↦ if i = Fin.last N then 0 else 1) (Fin.last N)) z
  simp only [Function.comp_apply, ProjectiveMomentChart.model_apply, Fin.succAbove_last,
    Fin.castSucc_ne_last, ite_false, ite_true, one_mul, zero_add, Real.norm_eq_abs,
    sq_abs] at h
  exact h

/-- *The critical points.* The critical set of the moment function is the point $`[e_N]` together
with the hyperplane $`\{v_N = 0\}`, the complement of the affine open where $`v_N \ne 0`. -/
theorem criticalPoints_projectiveHyperplaneMomentFunction :
    criticalPoints 𝓘(ℝ, Fin N → ℝ) (projectiveHyperplaneMomentFunction N) =
      insert (mk ℝ (Pi.single (Fin.last N) 1) (by simp)) (affineOpen (Fin.last N))ᶜ := by
  ext x
  rw [mem_insert_iff, mem_compl_iff]
  by_cases hx : x ∈ affineOpen (Fin.last N)
  · -- In the affine open the weight `0` of the last coordinate is simple, so the only critical
    -- point there is `[e_N]`.
    rw [projectiveHyperplaneMomentFunction_def,
      mem_criticalPoints_projectiveMomentFunction_iff (fun i hi ↦ by simp [hi]) hx]
    simp [hx]
  · -- On the hyperplane the value is `1`, the weight of every coordinate that can be nonzero.
    simp only [hx, not_false_eq_true, or_true, iff_true]
    induction x using Projectivization.ind with | h v hv =>
    rw [projectiveHyperplaneMomentFunction_def, mk_mem_criticalPoints_projectiveMomentFunction_iff,
      ← projectiveHyperplaneMomentFunction_def, projectiveHyperplaneMomentFunction_eq_one_iff.2 hx]
    intro j
    by_cases hj : j = Fin.last N
    · exact .inl (by simpa [hj, mk_mem_affineOpen_iff] using hx)
    · exact .inr (by simp [hj])

/-- *The Morse index along the critical hyperplane.* At every point of the critical hyperplane
$`\{v_N = 0\}` the Morse index of the moment function is $`1`: the only weight below the value $`1`
is the weight $`0` of the normal coordinate $`v_N`. -/
theorem manifoldMorseIndex_projectiveHyperplaneMomentFunction_of_notMem_affineOpen
    {x : ℙ ℝ (Fin (N + 1) → ℝ)} (hx : x ∉ affineOpen (Fin.last N)) :
    manifoldMorseIndex 𝓘(ℝ, Fin N → ℝ) (projectiveHyperplaneMomentFunction N) x = 1 := by
  have hcrit : x ∈ criticalPoints 𝓘(ℝ, Fin N → ℝ) (projectiveHyperplaneMomentFunction N) := by
    rw [criticalPoints_projectiveHyperplaneMomentFunction]
    exact .inr hx
  rw [projectiveHyperplaneMomentFunction_def] at hcrit ⊢
  rw [manifoldMorseIndex_projectiveMomentFunction_of_mem_criticalPoints hcrit,
    ← projectiveHyperplaneMomentFunction_def, projectiveHyperplaneMomentFunction_eq_one_iff.2 hx,
    Module.finrank_self, one_mul]
  have : {i | (if i = Fin.last N then (0 : ℝ) else 1) < 1} = {Fin.last N} := by
    ext i
    by_cases hi : i = Fin.last N <;> simp [hi]
  rw [this, ncard_singleton]

/-! ### The critical components

The statements in this section are indexed by $`N + 1`: the ambient space is
$`\mathbb{RP}^{N+1} = \mathbb{P}(\mathbb{R}, \operatorname{Fin}(N + 2) \to \mathbb{R})`, with moment
function {forward_lean}`projectiveHyperplaneMomentFunction (N + 1)`, critical hyperplane
$`\{v_{N+1} = 0\}`, a copy of $`\mathbb{RP}^N`, and minimum $`[e_{N+1}]`. The circle
$`\mathbb{RP}^1` in $`\mathbb{RP}^2`, which is the case $`N = 2` in the module docstring, is the
case $`N = 1` here.
-/

section Components

/-- The homogeneous coordinates $`(v, 0)` of the point $`[v]` of $`\mathbb{RP}^N` on the hyperplane
$`\{v_{N+1} = 0\}` of $`\mathbb{RP}^{N+1}`, as a linear map. -/
private noncomputable def hyperplaneCoord : (Fin (N + 1) → ℝ) →ₗ[ℝ] Fin (N + 2) → ℝ :=
  Function.ExtendByZero.linearMap ℝ ℝ Fin.castSucc

private theorem injective_hyperplaneCoord : Function.Injective (hyperplaneCoord (N := N)) :=
  Function.extend_injective (Fin.castSucc_injective _) 0

/-- The coordinate of weight $`0` of the homogeneous coordinates $`(v, 0)` of a point of the
hyperplane vanishes. -/
private theorem hyperplaneCoord_apply_of_ne (v : Fin (N + 1) → ℝ) {i : Fin (N + 2)}
    (hi : (if i = Fin.last (N + 1) then (0 : ℝ) else 1) ≠ 1) : hyperplaneCoord v i = 0 := by
  obtain rfl : i = Fin.last (N + 1) := by
    by_contra h
    simp [h] at hi
  exact Function.ExtendByZero.linearMap_castSucc_last ℝ v

/-- Exactly $`N + 1` coordinates of $`\mathbb{RP}^{N+1}` have weight $`1`. -/
private theorem ncard_weight_eq_one :
    {i : Fin (N + 2) | (if i = Fin.last (N + 1) then (0 : ℝ) else 1) = 1}.ncard = N + 1 := by
  have : {i : Fin (N + 2) | (if i = Fin.last (N + 1) then (0 : ℝ) else 1) = 1} =
      {Fin.last (N + 1)}ᶜ := by
    ext i
    by_cases hi : i = Fin.last (N + 1) <;> simp [hi]
  rw [this, ncard_compl, ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

variable (N) in
/-- The critical hyperplane $`\{v_{N+1} = 0\}` of $`\mathbb{RP}^{N+1}` as a smooth embedding of
$`\mathbb{RP}^N`, sending $`[v]` to $`[v : 0]`. -/
noncomputable def projectiveHyperplaneEmbedding :
    SmoothEmbedding 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ (ℙ ℝ (Fin (N + 1) → ℝ))
      (ℙ ℝ (Fin (N + 2) → ℝ)) :=
  .ofIsSmoothEmbedding _ (isSmoothEmbedding_map (𝕜' := ℝ) _ injective_hyperplaneCoord (by simp))

private theorem coe_projectiveHyperplaneEmbedding :
    ⇑(projectiveHyperplaneEmbedding N) = map hyperplaneCoord injective_hyperplaneCoord :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The hyperplane embedding in homogeneous coordinates: $`[v] \mapsto [v : 0]`. -/
@[simp]
theorem projectiveHyperplaneEmbedding_mk (v : Fin (N + 1) → ℝ) (hv : v ≠ 0) :
    projectiveHyperplaneEmbedding N (mk ℝ v hv) =
      mk ℝ (Fin.snoc v 0) (Fin.snoc_ne_zero_iff.2 (.inl hv)) := by
  rw [coe_projectiveHyperplaneEmbedding, map_mk]
  simp only [hyperplaneCoord, Function.ExtendByZero.linearMap_castSucc_apply]

/-- The image of the hyperplane embedding is the hyperplane $`\{v_{N+1} = 0\}`, the complement of
the affine open where the last homogeneous coordinate is nonzero. -/
theorem range_projectiveHyperplaneEmbedding :
    range (projectiveHyperplaneEmbedding N) = (affineOpen (Fin.last (N + 1)))ᶜ := by
  rw [coe_projectiveHyperplaneEmbedding,
    range_map_eq_criticalPoints_inter_preimage_projectiveMomentFunction _ injective_hyperplaneCoord
      (fun v _ ↦ hyperplaneCoord_apply_of_ne v) ncard_weight_eq_one,
    ← projectiveHyperplaneMomentFunction_def, criticalPoints_projectiveHyperplaneMomentFunction]
  -- Inside the critical set, the level set `f⁻¹(1)` is the hyperplane.
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_compl_iff, mem_preimage, mem_singleton_iff,
    projectiveHyperplaneMomentFunction_eq_one_iff]
  exact ⟨And.right, fun hx ↦ ⟨.inr hx, hx⟩⟩

/-- The critical hyperplane lies on the top level $`f = 1` of the moment function on
$`\mathbb{RP}^{N+1}`. -/
@[simp]
theorem projectiveHyperplaneMomentFunction_projectiveHyperplaneEmbedding
    (s : ℙ ℝ (Fin (N + 1) → ℝ)) :
    projectiveHyperplaneMomentFunction (N + 1) (projectiveHyperplaneEmbedding N s) = 1 :=
  projectiveHyperplaneMomentFunction_eq_one_iff.2 <| by
    rw [← mem_compl_iff, ← range_projectiveHyperplaneEmbedding]
    exact mem_range_self s

/-- *The critical hyperplane is a Morse–Bott critical submanifold.* The hyperplane
$`\{v_{N+1} = 0\}`, a copy of $`\mathbb{RP}^N`, is a nondegenerate critical submanifold of the
moment function on $`\mathbb{RP}^{N+1}`, as the projective subspace of the weight space of $`1`. -/
theorem isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding :
    (projectiveHyperplaneEmbedding N).IsNondegenerateCriticalSubmanifold
      (projectiveHyperplaneMomentFunction (N + 1)) :=
  isNondegenerateCriticalSubmanifold_projectiveMomentFunction _ injective_hyperplaneCoord
    (fun v _ ↦ hyperplaneCoord_apply_of_ne v) ncard_weight_eq_one (by simp)

/-- The homogeneous coordinates $`c \cdot e_{N+1}` of the minimum $`[e_{N+1}]` of the moment
function on $`\mathbb{RP}^{N+1}`, as a linear map on $`\mathbb{R}^1`. -/
private noncomputable def minimumCoord : (Fin 1 → ℝ) →ₗ[ℝ] Fin (N + 2) → ℝ :=
  LinearMap.single ℝ (fun _ ↦ ℝ) (Fin.last (N + 1)) ∘ₗ LinearMap.proj 0

private theorem minimumCoord_apply (v : Fin 1 → ℝ) :
    minimumCoord (N := N) v = v 0 • Pi.single (Fin.last (N + 1)) 1 := by
  ext j
  by_cases hj : j = Fin.last (N + 1)
  · subst hj
    simp [minimumCoord]
  · simp [minimumCoord, hj]

private theorem injective_minimumCoord : Function.Injective (minimumCoord (N := N)) :=
  fun v w h ↦ funext fun j ↦ by
    rw [Subsingleton.elim j 0]
    simpa [minimumCoord] using h

/-- Every coordinate of weight $`1` of a point of the line through $`e_{N+1}` vanishes. -/
private theorem minimumCoord_apply_of_ne (v : Fin 1 → ℝ) {i : Fin (N + 2)}
    (hi : (if i = Fin.last (N + 1) then (0 : ℝ) else 1) ≠ 0) : minimumCoord v i = 0 := by
  have hi' : i ≠ Fin.last (N + 1) := by
    rintro rfl
    simp at hi
  simp [minimumCoord_apply, hi']

/-- Exactly one coordinate of $`\mathbb{RP}^{N+1}` has weight $`0`. -/
private theorem ncard_weight_eq_zero :
    {i : Fin (N + 2) | (if i = Fin.last (N + 1) then (0 : ℝ) else 1) = 0}.ncard = 0 + 1 := by
  have : {i : Fin (N + 2) | (if i = Fin.last (N + 1) then (0 : ℝ) else 1) = 0} =
      {Fin.last (N + 1)} := by
    ext i
    by_cases hi : i = Fin.last (N + 1) <;> simp [hi]
  rw [this, ncard_singleton]

variable (N) in
/-- The minimum $`[e_{N+1}]` of the moment function on $`\mathbb{RP}^{N+1}` as a smooth embedding of
the point $`\mathbb{RP}^0`. -/
noncomputable def projectiveMinimumEmbedding :
    SmoothEmbedding 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ (ℙ ℝ (Fin 1 → ℝ))
      (ℙ ℝ (Fin (N + 2) → ℝ)) :=
  .ofIsSmoothEmbedding _ (isSmoothEmbedding_map (𝕜' := ℝ) _ injective_minimumCoord (by simp))

private theorem coe_projectiveMinimumEmbedding :
    ⇑(projectiveMinimumEmbedding N) = map minimumCoord injective_minimumCoord :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The point embedding sends the point of $`\mathbb{RP}^0` to the minimum $`[e_{N+1}]`. -/
@[simp]
theorem projectiveMinimumEmbedding_apply (x : ℙ ℝ (Fin 1 → ℝ)) :
    projectiveMinimumEmbedding N x = mk ℝ (Pi.single (Fin.last (N + 1)) 1) (by simp) := by
  induction x using Projectivization.ind with | h v hv =>
  rw [coe_projectiveMinimumEmbedding, map_mk,
    mk_eq_mk_iff' ℝ _ _ _ (by simp)]
  exact ⟨v 0, (minimumCoord_apply v).symm⟩

/-- The homogeneous coordinates of the two critical components: those of the hyperplane for
{name}`true` and those of the minimum for {name}`false`. -/
private noncomputable def componentCoord :
    (b : Bool) → (Fin (cond b N 0 + 1) → ℝ) →ₗ[ℝ] Fin (N + 2) → ℝ
  | true => hyperplaneCoord
  | false => minimumCoord

variable (N) in
/-- The two critical components of the moment function on $`\mathbb{RP}^{N+1}`: for {name}`true` the
critical hyperplane $`\{v_{N+1} = 0\}`, a copy of $`\mathbb{RP}^N`, and for {name}`false` the
minimum $`[e_{N+1}]`, a copy of $`\mathbb{RP}^0`. -/
noncomputable def projectiveHyperplaneCriticalComponent :
    (b : Bool) → SmoothEmbedding 𝓘(ℝ, Fin (cond b N 0) → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞
      (ℙ ℝ (Fin (cond b N 0 + 1) → ℝ)) (ℙ ℝ (Fin (N + 2) → ℝ))
  | true => projectiveHyperplaneEmbedding N
  | false => projectiveMinimumEmbedding N

/-- The critical component indexed by {name}`true` is the critical hyperplane. -/
@[simp]
theorem projectiveHyperplaneCriticalComponent_true :
    projectiveHyperplaneCriticalComponent N true = projectiveHyperplaneEmbedding N :=
  (rfl)

/-- The critical component indexed by {name}`false` is the minimum. -/
@[simp]
theorem projectiveHyperplaneCriticalComponent_false :
    projectiveHyperplaneCriticalComponent N false = projectiveMinimumEmbedding N :=
  (rfl)

/-- *The moment function with weights $`1, \ldots, 1, 0` is a Morse–Bott function.* On
$`\mathbb{RP}^{N+1}` its critical components are the critical hyperplane $`\{v_{N+1} = 0\}`, a copy
of $`\mathbb{RP}^N`, and the minimum $`[e_{N+1}]`, a copy of $`\mathbb{RP}^0`. The index $`1` along
the hyperplane is
{name}`manifoldMorseIndex_projectiveHyperplaneMomentFunction_of_notMem_affineOpen`. -/
theorem isMorseBottFamily_projectiveHyperplaneMomentFunction :
    IsMorseBottFamily (projectiveHyperplaneCriticalComponent N)
      (projectiveHyperplaneMomentFunction (N + 1)) :=
  isMorseBottFamily_projectiveMomentFunction (c := fun b ↦ cond b 1 0) (m := fun b ↦ cond b N 0)
    (by rintro (_ | _) (_ | _) h <;> simp_all)
    (by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = Fin.last (N + 1)
      exacts [⟨false, by simp [hi]⟩, ⟨true, by simp [hi]⟩])
    componentCoord (by rintro (_ | _); exacts [injective_minimumCoord, injective_hyperplaneCoord])
    (by
      rintro (_ | _) v j hj
      exacts [minimumCoord_apply_of_ne v hj, hyperplaneCoord_apply_of_ne v hj])
    (by rintro (_ | _); exacts [ncard_weight_eq_zero, ncard_weight_eq_one])
    (by
      -- After unfolding the `Bool` matches, each goal is the coercion lemma of its embedding up to
      -- the type index `cond b N 0`, which reduces to `N` or `0` definitionally.
      rintro (_ | _) <;> simp only [projectiveHyperplaneCriticalComponent_true,
        projectiveHyperplaneCriticalComponent_false, componentCoord]
      exacts [coe_projectiveMinimumEmbedding, coe_projectiveHyperplaneEmbedding])

end Components

/-- Every sublevel below the top level lies in the affine open where the last homogeneous
coordinate is nonzero. -/
theorem sublevel_projectiveHyperplaneMomentFunction_subset_affineOpen {c : ℝ} (hc : c < 1) :
    {x | projectiveHyperplaneMomentFunction N x ≤ c} ⊆ affineOpen (Fin.last N) := fun x hx ↦ by
  rw [mem_ofPred_eq, projectiveHyperplaneMomentFunction_def] at hx
  by_contra h
  exact (lt_projectiveMomentFunction_of_notMem_affineOpen (fun i hi ↦ by simpa [hi] using hc) h
    |>.trans_le hx).false

/-- *The sublevels below the critical hyperplane are contractible.* For $`0 \le c < 1`, the
sublevel $`\{f \le c\}` is contractible. -/
theorem contractibleSpace_sublevel_projectiveHyperplaneMomentFunction {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c < 1) : ContractibleSpace {x | projectiveHyperplaneMomentFunction N x ≤ c} := by
  rw [projectiveHyperplaneMomentFunction_def]
  exact contractibleSpace_sublevel_projectiveMomentFunction (k := Fin.last N) (by simpa using hc₀)
    fun i hi ↦ by simpa [hi] using hc₁

/-! ### The relative homology of a band crossing the top level -/

section Homology

variable {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (R : A) {c d : ℝ}

/-- *A band in degree zero.* For $`0 \le c \le d`, the zeroth relative homology of the band
$`(\{f \le d\}, \{f \le c\})` vanishes, since $`\{f \le d\}` is path-connected (contractible for
$`d < 1`, and all of $`\mathbb{RP}^N` for $`1 \le d`) and $`\{f \le c\}` contains the minimum
$`[e_N]`. -/
theorem isZero_singularHomology_zero_sublevelPair_projectiveHyperplaneMomentFunction
    (hc₀ : 0 ≤ c) (hcd : c ≤ d) :
    IsZero ((sublevelPair (projectiveHyperplaneMomentFunction N) hcd).singularHomology R 0) :=
  have : PathConnectedSpace (sublevelPair (projectiveHyperplaneMomentFunction N) hcd).fst := by
    rcases lt_or_ge d 1 with hd | hd
    · have := contractibleSpace_sublevel_projectiveHyperplaneMomentFunction (N := N)
        (hc₀.trans hcd) hd
      exact inferInstanceAs (PathConnectedSpace {x | projectiveHyperplaneMomentFunction N x ≤ d})
    · have hle x := (projectiveHyperplaneMomentFunction_le_one (N := N) x).trans hd
      exact (sublevelHomeomorphUniv hle).symm.surjective.pathConnectedSpace
        (sublevelHomeomorphUniv hle).symm.continuous
  have : Nonempty (sublevelPair (projectiveHyperplaneMomentFunction N) hcd).snd :=
    ⟨⟨mk ℝ (Pi.single (Fin.last N) 1) (by simp), by
      rw [mem_ofPred_eq, projectiveHyperplaneMomentFunction_def,
        projectiveMomentFunction_mk_single]
      simpa using hc₀⟩⟩
  TopPair.isZero_singularHomology_zero _ R

/-- *Integral homology of a band crossing the top level in odd degrees.* For $`0 \le c < 1 \le d`
and odd $`k < N`, $`H_k(\{f \le d\}, \{f \le c\}; \mathbb{Z}) \cong \mathbb{Z}/2`. -/
def singularHomologySublevelPairProjectiveHyperplaneMomentFunctionIntLinearEquivOfOdd
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hd : 1 ≤ d) : ∀ {k : ℕ}, Odd k → k < N →
      (((sublevelPair (projectiveHyperplaneMomentFunction N) (hc₁.le.trans hd)).singularHomology
        (ModuleCat.of ℤ ℤ) k : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ZMod 2)
  | 0, hk, _ => (Nat.not_odd_zero hk).elim
  | k + 1, hk, hkN =>
    have := contractibleSpace_sublevel_projectiveHyperplaneMomentFunction (N := N) hc₀ hc₁
    (singularHomologyIsoSublevelPairOfContractibleSpace (hc₁.le.trans hd)
      (fun x ↦ (projectiveHyperplaneMomentFunction_le_one x).trans hd) _ k).symm.toLinearEquiv ≪≫ₗ
      RealProjectiveSpace.singularHomologyProjectivizationIntLinearEquivOfOdd hk hkN

/-- *Homology of a band crossing the top level in even degrees.* If $`2` is right-regular in
{lean}`S`, then for $`0 \le c < 1 \le d` and even {lean}`k`,
$`H_k(\{f \le d\}, \{f \le c\}; S) = 0`. -/
theorem isZero_singularHomology_sublevelPair_projectiveHyperplaneMomentFunction_of_even
    (S : Type) [Ring S] (h2 : IsRightRegular (2 : S)) (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hd : 1 ≤ d)
    {k : ℕ} (hk : Even k) :
    IsZero ((sublevelPair (projectiveHyperplaneMomentFunction N) (hc₁.le.trans hd)).singularHomology
      (ModuleCat.of S S) k) := by
  rcases k with _ | k
  · exact isZero_singularHomology_zero_sublevelPair_projectiveHyperplaneMomentFunction _ hc₀ _
  · have := contractibleSpace_sublevel_projectiveHyperplaneMomentFunction (N := N) hc₀ hc₁
    exact (RealProjectiveSpace.isZero_singularHomology_projectivization_of_even (N := N) S h2 hk
      k.succ_ne_zero).of_iso
        (singularHomologyIsoSublevelPairOfContractibleSpace (hc₁.le.trans hd)
          (fun x ↦ (projectiveHyperplaneMomentFunction_le_one x).trans hd) _ k).symm

/-- *The band crossing the critical circle of $`\mathbb{RP}^2`.* On $`\mathbb{RP}^2` the critical
hyperplane is the circle $`\mathbb{RP}^1`, and for $`0 \le c < 1 \le d` the band crossing it has
$`H_1(\{f \le d\}, \{f \le c\}; \mathbb{Z}) \cong \mathbb{Z}/2`. This is the zeroth homology of the
circle with coefficients twisted by the orientation system of the Möbius line, the normal bundle of
the circle. -/
def singularHomologyOneSublevelPairProjectiveHyperplaneMomentFunctionTwoLinearEquiv (hc₀ : 0 ≤ c)
    (hc₁ : c < 1) (hd : 1 ≤ d) :
    ((sublevelPair (projectiveHyperplaneMomentFunction 2) (hc₁.le.trans hd)).singularHomology
      (ModuleCat.of ℤ ℤ) 1 : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ZMod 2 :=
  singularHomologySublevelPairProjectiveHyperplaneMomentFunctionIntLinearEquivOfOdd hc₀ hc₁ hd
    odd_one one_lt_two

/-- *The band crossing the critical hyperplane of $`\mathbb{RP}^N`, $`N \ge 2`, does not have
untwisted homology.* For $`0 \le c < 1 \le d` the group
$`H_1(\{f \le d\}, \{f \le c\}; \mathbb{Z}) \cong \mathbb{Z}/2` of the band crossing the critical
hyperplane $`\mathbb{RP}^{N-1}` is not isomorphic to $`\mathbb{Z}`, the zeroth homology of
$`\mathbb{RP}^{N-1}` with constant integer coefficients. For $`N = 2` the hyperplane is the critical
circle. -/
theorem not_nonempty_linearEquiv_int_projectiveHyperplaneMomentFunction (hN : 1 < N)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hd : 1 ≤ d) :
    ¬ Nonempty (((sublevelPair (projectiveHyperplaneMomentFunction N)
      (hc₁.le.trans hd)).singularHomology (ModuleCat.of ℤ ℤ) 1 : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) := by
  rintro ⟨e⟩
  have : Finite ℤ :=
    .of_equiv _ ((singularHomologySublevelPairProjectiveHyperplaneMomentFunctionIntLinearEquivOfOdd
      hc₀ hc₁ hd odd_one hN).symm.trans e).toEquiv
  exact not_finite ℤ

end Homology

/-! ### Orientability of the negative normal bundle of the critical hyperplane

As in the section on the critical components, the ambient space is $`\mathbb{RP}^{N+1}` and the
critical hyperplane is a copy of $`\mathbb{RP}^N`.
-/

section Orientation

open SmoothEmbedding.IsNondegenerateCriticalSubmanifold

/-- Above a positive level the only critical points are those of the critical hyperplane: the other
critical point, the minimum $`[e_{N+1}]`, lies on the level $`f = 0`. -/
private theorem criticalPoints_inter_preimage_Icc_subset_range_projectiveHyperplaneEmbedding
    {a b : ℝ} (ha : 0 < a) :
    criticalPoints 𝓘(ℝ, Fin (N + 1) → ℝ) (projectiveHyperplaneMomentFunction (N + 1)) ∩
      projectiveHyperplaneMomentFunction (N + 1) ⁻¹' Icc a b ⊆
        range (projectiveHyperplaneEmbedding N) := by
  rintro x ⟨hx, hxI⟩
  rw [criticalPoints_projectiveHyperplaneMomentFunction] at hx
  rw [range_projectiveHyperplaneEmbedding]
  rcases hx with rfl | hx
  · rw [mem_preimage, projectiveHyperplaneMomentFunction_def,
      projectiveMomentFunction_mk_single] at hxI
    norm_num at hxI
    linarith [hxI.1]
  · exact hx

/-- *The negative normal bundle of the critical hyperplane is orientable only over a point.* Let
{lean}`g` be a smooth fibre metric on the normal bundle of the critical hyperplane $`\mathbb{RP}^N`
of $`\mathbb{RP}^{N+1}`, and suppose that the negative normal spaces relative to {lean}`g` have
continuous local frames of size $`1`, so that they form the negative normal bundle $`\nu^-`, a real
line bundle over $`\mathbb{RP}^N` (such frames exist since the Morse index along the hyperplane is
$`1`,
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace)}`IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).
Then $`\nu^-` is orientable if and only if $`N = 0`. For $`N = 1` it is the Möbius line over the
circle $`\mathbb{RP}^1 \subset \mathbb{RP}^2`. -/
theorem nonempty_vectorBundleOrientation_negativeNormalSpace_projectiveHyperplaneEmbedding_iff
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ W = Module.finrank ℝ (Fin (N + 1) → ℝ) - Module.finrank ℝ (Fin N → ℝ))
    (g : letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
      letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
      Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin N → ℝ) ∞ W
        fun s ↦ (projectiveHyperplaneEmbedding N).isImmersion.NormalSpace s hn)
    (hV : letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
      letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames W (Fin 1)
        (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric)) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty (VectorBundleOrientation (Fin 1 → ℝ)
        (fun s ↦
          isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
            g.toRiemannianMetric s) (Fin 1)) ↔ N = 0 := by
  have hc₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hd : (1 : ℝ) ≤ 2 := by norm_num
  rw [nonempty_vectorBundleOrientation_iff_nonempty_singularHomology_sublevelPair_linearEquiv
    hn isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding
    contMDiff_projectiveHyperplaneMomentFunction
    projectiveHyperplaneMomentFunction_projectiveHyperplaneEmbedding hc₁ (one_lt_two (α := ℝ))
    ((isClosed_Icc.preimage (contMDiff_projectiveHyperplaneMomentFunction (r := 0)).continuous
      ).isCompact)
    (criticalPoints_inter_preimage_Icc_subset_range_projectiveHyperplaneEmbedding (by norm_num))
    hdim g hV ℤ two_ne_zero]
  constructor
  · -- For `N ≥ 1` the band has `H₁ ≅ ℤ/2`.
    rintro he
    by_contra hN
    exact not_nonempty_linearEquiv_int_projectiveHyperplaneMomentFunction
      (Nat.succ_lt_succ (Nat.pos_of_ne_zero hN)) hc₀ hc₁ hd he
  · -- For `N = 0` the band has the homology `H₁(ℝℙ¹; ℤ) ≅ ℤ` of the circle.
    rintro rfl
    have := contractibleSpace_sublevel_projectiveHyperplaneMomentFunction (N := 1) hc₀ hc₁
    exact ⟨(singularHomologyIsoSublevelPairOfContractibleSpace (hc₁.le.trans hd)
        (fun x ↦ (projectiveHyperplaneMomentFunction_le_one x).trans hd) (ModuleCat.of ℤ ℤ)
          0).symm.toLinearEquiv ≪≫ₗ
      (RealProjectiveSpace.singularHomologyProjectivizationIso (N := 1) ℤ 1).symm.toLinearEquiv ≪≫ₗ
      RealProjectiveSpace.singularHomologyTopLinearEquivOfOdd ℤ odd_one⟩

end Orientation

/-! ### The twisted homology of the critical hyperplane

As in the section on the critical components, the ambient space is $`\mathbb{RP}^{N+1}` and the
critical hyperplane is a copy of $`\mathbb{RP}^N`. Its negative normal bundle $`\nu^-` is a real
line bundle, and Bott's identification of the homology across the top level in index one
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_sublevelPair_succ_iso_twistedHomology)}`nonempty_singularHomology_sublevelPair_succ_iso_twistedHomology`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`) gives
$`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R) \cong H_{k+1}(\mathbb{RP}^{N+1}; R)` for every ring $`R`.
The cellular computation of the homology of real projective space then computes the homology of
$`\mathbb{RP}^N` twisted by the orientation local system $`o(\nu^-)` in every degree.
-/

section TwistedHomology

open SmoothEmbedding.IsNondegenerateCriticalSubmanifold VectorBundleOrientationCover

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (hn : (∞ : ℕ∞ω) ≠ 0)
  (hdim : Module.finrank ℝ W = Module.finrank ℝ (Fin (N + 1) → ℝ) - Module.finrank ℝ (Fin N → ℝ))
  (g : letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin N → ℝ) ∞ W
      fun s ↦ (projectiveHyperplaneEmbedding N).isImmersion.NormalSpace s hn)
  (hV : letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    HasLocalSubbundleFrames W (Fin 1)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric))

include hV

/-- *The twisted homology of the critical hyperplane is the homology of $`\mathbb{RP}^{N+1}` shifted
by one.* Let {lean}`g` be a smooth fibre metric on the normal bundle of the critical hyperplane
$`\mathbb{RP}^N` of $`\mathbb{RP}^{N+1}`, and suppose that the negative normal spaces relative to
{lean}`g` have continuous local frames of size $`1`, so that they form the negative normal bundle
$`\nu^-`, a real line bundle over $`\mathbb{RP}^N` (such frames exist since the Morse index along
the hyperplane is $`1`,
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace)}`IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).
Then for every ring {lean}`R` and every degree {lean}`k`, the homology of $`\mathbb{RP}^N` with
coefficients in the orientation local system $`o(\nu^-)` is
$`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R) \cong H_{k+1}(\mathbb{RP}^{N+1}; R)`. -/
theorem nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ
    (R : Type) [Ring R] (k : ℕ) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) R
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology k ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (ℙ ℝ (Fin (N + 2) → ℝ)))) := by
  have hc₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hd : (1 : ℝ) ≤ 2 := by norm_num
  -- The band `({f ≤ 2}, {f ≤ 1/2})` crosses only the top level, where the critical hyperplane
  -- lies.
  obtain ⟨e⟩ := nonempty_singularHomology_sublevelPair_succ_iso_twistedHomology hn
    isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding
    contMDiff_projectiveHyperplaneMomentFunction
    projectiveHyperplaneMomentFunction_projectiveHyperplaneEmbedding hc₁ (one_lt_two (α := ℝ))
    ((isClosed_Icc.preimage (contMDiff_projectiveHyperplaneMomentFunction (r := 0)).continuous
      ).isCompact)
    (criticalPoints_inter_preimage_Icc_subset_range_projectiveHyperplaneEmbedding (by norm_num))
    hdim g hV R k
  have := contractibleSpace_sublevel_projectiveHyperplaneMomentFunction (N := N + 1) hc₀ hc₁
  exact ⟨e.symm ≪≫ (singularHomologyIsoSublevelPairOfContractibleSpace (hc₁.le.trans hd)
    (fun x ↦ (projectiveHyperplaneMomentFunction_le_one x).trans hd) (ModuleCat.of R R) k).symm⟩

/-- *The twisted homology of the critical hyperplane in even degrees.* With the negative normal
bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`, for even
$`k < N` and every ring {lean}`R`, $`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R) \cong R / 2R`. -/
theorem nonempty_twistedHomology_projectiveHyperplaneEmbedding_linearEquiv_of_even
    (R : Type) [Ring R] {k : ℕ} (hk : Even k) (hkN : k < N) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) R
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology k ≃ₗ[R]
      R ⧸ R ∙ (2 : R)) := by
  obtain ⟨e⟩ :=
    nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ hn hdim g hV
      R k
  exact ⟨e.toLinearEquiv ≪≫ₗ
    RealProjectiveSpace.singularHomologyProjectivizationLinearEquivOfOdd (N := N + 1) R hk.add_one
      (by omega)⟩

/-- *The integral twisted homology of the critical hyperplane in even degrees.* With the negative
normal bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`, for even
$`k < N`, $`H_k(\mathbb{RP}^N; o(\nu^-)) \cong \mathbb{Z}/2` with integer coefficients. -/
theorem nonempty_twistedHomology_projectiveHyperplaneEmbedding_int_linearEquiv_of_even {k : ℕ}
    (hk : Even k) (hkN : k < N) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) ℤ
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology k ≃ₗ[ℤ]
      ZMod 2) := by
  obtain ⟨e⟩ :=
    nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ hn hdim g hV
      ℤ k
  exact ⟨e.toLinearEquiv ≪≫ₗ
    RealProjectiveSpace.singularHomologyProjectivizationIntLinearEquivOfOdd (N := N + 1) hk.add_one
      (by omega)⟩

/-- *The twisted homology of the critical hyperplane in odd degrees.* With the negative normal
bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`, for odd
$`k \le N` and every ring {lean}`R`, $`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R)` is the $`2`-torsion
{lean}`{r : R | r * 2 = 0}` of {lean}`R`. In particular it vanishes with integer coefficients. -/
theorem nonempty_twistedHomology_projectiveHyperplaneEmbedding_linearEquiv_of_odd
    (R : Type) [Ring R] {k : ℕ} (hk : Odd k) (hkN : k ≤ N) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) R
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology k ≃ₗ[R]
      LinearMap.ker (LinearMap.toSpanSingleton R R 2)) := by
  obtain ⟨e⟩ :=
    nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ hn hdim g hV
      R k
  exact ⟨e.toLinearEquiv ≪≫ₗ
    (RealProjectiveSpace.singularHomologyProjectivizationIso (N := N + 1) R
      (k + 1)).symm.toLinearEquiv ≪≫ₗ
    RealProjectiveSpace.singularHomologyLinearEquivOfEven R hk.add_one k.succ_ne_zero (by omega)⟩

/-- *The top twisted homology of an even-dimensional critical hyperplane.* With the negative normal
bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`, for even
{lean}`N` and every ring {lean}`R`, $`H_N(\mathbb{RP}^N; o(\nu^-) \otimes R) \cong R`. -/
theorem nonempty_twistedHomology_projectiveHyperplaneEmbedding_top_linearEquiv_of_even
    (R : Type) [Ring R] (hN : Even N) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) R
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology N ≃ₗ[R]
      R) := by
  obtain ⟨e⟩ :=
    nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ hn hdim g hV
      R N
  exact ⟨e.toLinearEquiv ≪≫ₗ
    (RealProjectiveSpace.singularHomologyProjectivizationIso (N := N + 1) R
      (N + 1)).symm.toLinearEquiv ≪≫ₗ
    RealProjectiveSpace.singularHomologyTopLinearEquivOfOdd R hN.add_one⟩

/-- *The twisted homology of the critical hyperplane vanishes above its dimension.* With the
negative normal bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ`, for
$`k > N` and every ring {lean}`R`, $`H_k(\mathbb{RP}^N; o(\nu^-) \otimes R) = 0`. -/
theorem isZero_twistedHomology_projectiveHyperplaneEmbedding_of_lt
    (R : Type) [Ring R] {k : ℕ} (hk : N < k) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    IsZero ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) R
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology k) := by
  obtain ⟨e⟩ :=
    nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ hn hdim g hV
      R k
  exact ((RealProjectiveSpace.isZero_singularHomology_of_lt (N := N + 1) R (by omega)).of_iso
    (RealProjectiveSpace.singularHomologyProjectivizationIso (N := N + 1) R (k + 1)).symm).of_iso e

/-- *The integral twisted $`H_0` of the critical hyperplane is not the untwisted one.* With the
negative normal bundle $`\nu^-` as in
{name}`nonempty_twistedHomology_projectiveHyperplaneEmbedding_iso_singularHomology_succ` and
$`N \ge 1`, the group $`H_0(\mathbb{RP}^N; o(\nu^-)) \cong \mathbb{Z}/2` is not isomorphic to
$`H_0(\mathbb{RP}^N; \mathbb{Z}) \cong \mathbb{Z}`, the zeroth homology with constant integer
coefficients. For $`N = 1`, $`\nu^-` is the Möbius line over the circle
$`\mathbb{RP}^1 \subset \mathbb{RP}^2`: Bott's integral identification of the homology across the
top level, $`H_1 \cong H_0(\mathbb{RP}^1; o(\nu^-))`, cannot be stated with constant coefficients.
-/
theorem not_nonempty_twistedHomology_zero_projectiveHyperplaneEmbedding_iso_singularHomology
    (hN : N ≠ 0) :
    letI := (projectiveHyperplaneEmbedding N).normalSpaceFiberBundle hn hdim
    letI := (projectiveHyperplaneEmbedding N).normalSpaceVectorBundle hn hdim
    letI := subbundleTopology W (F' := Fin 1 → ℝ)
      (isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
        g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ¬ Nonempty ((signLocalSystem (Fin 1 → ℝ) (fun s ↦
        isNondegenerateCriticalSubmanifold_projectiveHyperplaneEmbedding.negativeNormalSpace hn
          g.toRiemannianMetric s) ℤ
        ((Fintype.card_fin 1).trans (Module.finrank_fin_fun ℝ).symm)).twistedHomology 0 ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))) := by
  rintro ⟨e⟩
  obtain ⟨e₂⟩ := nonempty_twistedHomology_projectiveHyperplaneEmbedding_int_linearEquiv_of_even hn
    hdim g hV .zero (Nat.pos_of_ne_zero hN)
  -- The twisted group is `ℤ/2`, while the untwisted one is `ℤ`, which is infinite.
  have : Finite ℤ := .of_equiv _ (e₂.symm ≪≫ₗ e.toLinearEquiv ≪≫ₗ
    (RealProjectiveSpace.singularHomologyProjectivizationIso (N := N) ℤ 0).symm.toLinearEquiv ≪≫ₗ
      RealProjectiveSpace.singularHomologyZeroLinearEquiv ℤ).toEquiv
  exact not_finite ℤ

end TwistedHomology

end TauCeti
