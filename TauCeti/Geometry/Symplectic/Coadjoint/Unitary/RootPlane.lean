/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Algebra.Lie.Unitary.Killing
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary
public import TauCeti.GroupTheory.Perm.Parabolic
import TauCeti.Data.Finset.Inversions
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The root-plane decomposition of $`\mathfrak{u}(n)` and the Morse indices of heights

Give the Lie algebra $`\mathfrak{u}(n)` of skew-Hermitian matrices its invariant inner product
$`B(X, Y) = \operatorname{Re} \operatorname{tr}(X Y^{H})` ({name}`LieSubalgebra.reTraceForm`,
invariant by {name}`TauCeti.lieInvariant_reTraceForm_unitaryLieAlgebra`), and let
$`\mathfrak{t} = \{i \operatorname{diag}(\theta)\}` be the Lie algebra of the diagonal torus
({forward}`TauCeti.unitaryTorusLieSubspace`). On $`\mathfrak{t}` the form $`B` is the dot product of
the angular coordinates, and it identifies $`i \operatorname{diag}(s)` with the covector
$`\langle\operatorname{diag}(s), \cdot\rangle` of the trace pairing
$`\langle H, X\rangle = -i tr(H X)` ({forward}`TauCeti.reTraceForm_unitaryTorusLieMap`). So the
adjoint orbit of $`i \operatorname{diag}(s)` is the coadjoint orbit through
$`\langle\operatorname{diag}(s), \cdot\rangle` studied in
{module}`TauCeti.Geometry.Symplectic.Coadjoint.Unitary`, and the height $`B(\cdot, X)` is the
pairing of that orbit with $`X`.

The torus rotates the root vectors $`z E_{j k} - \operatorname{conj}(z) E_{k j}`
({name}`TauCeti.unitaryRootVector`):

$`[i \operatorname{diag}(\theta), z E_{j k} - \operatorname{conj}(z) E_{k j}] = (\theta_j - \theta_k) (i z E_{j k} - \operatorname{conj}(i z) E_{k j})`

({forward}`TauCeti.lie_unitaryTorusLieMap_unitaryRootVector`). Hence, for $`j \ne k`, the plane of
these root vectors is a root plane of $`\mathfrak{t}` ({name}`TauCeti.IsRootPlane`), with root
$`\alpha_{j k}(i \operatorname{diag}(\theta)) = \theta_j - \theta_k`
({forward}`TauCeti.unitaryRoot`) and rotation $`z \mapsto i z`, the restriction of $`ad (i E_{j j})`
({forward}`TauCeti.unitaryRootRotation`, {forward}`TauCeti.isRootPlane_unitaryRootVector`). Distinct
root planes are $`B`-orthogonal, and every skew-Hermitian matrix is its diagonal part plus the root
vectors of its entries above the diagonal
({forward}`TauCeti.unitaryTorusLieMap_add_sum_unitaryRootVector`). So, for any linear order of the
indices, $`\mathfrak{t}` and the planes of the positive roots $`e_j - e_k`, $`j < k`, form a
root-plane decomposition of $`\mathfrak{u}(n)`
({forward}`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`).

The Hessian computations of {module}`TauCeti.Algebra.Lie.Coadjoint.Height` then apply. For
$`p = i \operatorname{diag}(s)` and $`X = i \operatorname{diag}(x)`:

* the Morse index at $`p` of the height of $`X` on the orbit of $`p` is
  $`2 \#\{j < k \mid (s_j - s_k) (x_j - x_k) > 0\}`
  ({forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap`);
* the critical point $`p` is nondegenerate, that is, the kernel of the Hessian is the centralizer of
  $`p`, exactly when $`x_j \ne x_k` for every pair with $`s_j \ne s_k`
  ({forward}`TauCeti.ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff`);
* for strictly antitone $`\mu` and $`x`, the Morse index at the torus point
  $`i \operatorname{diag}(\mu \circ \sigma)` of the full flag manifold through
  $`i \operatorname{diag}(\mu)` is twice the number of pairs $`j < k` that $`\sigma` keeps in order,
  the pairs that are not inversions of $`\sigma`
  ({forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm`);
* for antitone $`\mu`, possibly on a wall of the Weyl chamber, the Weyl translates
  $`w \cdot \mu = i \operatorname{diag}(\mu \circ w^{-1})` correspond to the cosets of the
  stabilizer $`W_{\mu}` of $`\mu`, the standard parabolic subgroup of the simple reflections fixing
  $`\mu` ({name}`TauCeti.parabolic_levelParabolicSet_eq_fiberSubgroup`), and each coset has exactly
  one minimal representative $`w`. For strictly antitone $`x`, at $`w \cdot \mu` the Morse index is
  $`\dim O_{\mu} - 2 \mathcal{l}(w)`, with $`\mathcal{l}` the Coxeter length
  ({forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length`),
  and for strictly monotone $`x` it is $`2 \mathcal{l}(w)`
  ({forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono`).
  Only the roots not vanishing on $`\mu` contribute, so these are the length formulas on
  $`W / W_{\mu}`, not the full-flag formula.

Two examples check the formulas: on the projective space $`\mathbb{C}P^{n-1}`, the orbit through
$`i E_{j j}` on a wall of the Weyl chamber, the indices are $`2 (n - 1 - j)`, twice the number of
pairs inverted by $`E_j` ({name}`Finset.card_univ_inversions_single`,
{forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_single`), and on the full
flag manifold of $`U(3)` they are $`6, 4, 4, 2, 2, 0`
({forward}`TauCeti.map_sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_fin_three`), as the
Poincaré polynomial $`1 + 2 t^2 + 2 t^4 + t^6` requires.

The indices are those of the Hessian pulled back to $`\mathfrak{u}(n)` along the orbit derivative
$`A \mapsto [A, p]`; {module -checked}`TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel` descends
it to the tangent model $`\mathfrak{u}(n) / \mathfrak{u}(n)_{\nu}` of the orbit with the same
indices.

## Main results

* {forward}`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`: the root-plane decomposition of
  $`\mathfrak{u}(n)`.
* {forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap`: the Morse index of a
  height at a torus point.
* {forward}`TauCeti.ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff`: nondegeneracy.
* {forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm`: the Morse
  indices on the full flag manifold.
* {forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length`,
  {forward}`TauCeti.sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono`:
  the length formulas for the Morse indices on any coadjoint orbit through the closed Weyl chamber.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
-/

public section

noncomputable section

open Matrix Module Complex ComplexConjugate Finset LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The trace form on the torus and on the root vectors -/

/-- *The trace form identifies $`i \operatorname{diag}(s)` with the covector
$`\langle\operatorname{diag}(s), \cdot\rangle`*: for the trace pairing
$`\langle H, X\rangle = -i tr(H X)` of $`\mathfrak{u}(n)^*` with the Hermitian matrices,
$`\operatorname{Re} \operatorname{tr}(i \operatorname{diag}(s) X^{H})` is
$`\langle\operatorname{diag}(s), X\rangle`. -/
theorem reTraceForm_unitaryTorusLieMap (s : ι → ℝ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieMap ι s) = unitaryTorusDualInclusion ι s := by
  ext X
  rw [unitaryTorusDualInclusion_apply_apply, LieSubalgebra.reTraceForm_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [diagonal_apply_ne _ (Ne.symm hb)])
    (by simp)]
  simp [diagonal_apply_eq]

/-- *The trace form on the Lie algebra of the diagonal torus* is the dot product of the angular
coordinates:
$`\operatorname{Re} \operatorname{tr}(i \operatorname{diag}(\theta) (i \operatorname{diag}(\varphi))^{H}) = \theta \cdot \varphi`.
-/
theorem reTraceForm_unitaryTorusLieMap_unitaryTorusLieMap (θ φ : ι → ℝ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieMap ι θ) (unitaryTorusLieMap ι φ) =
      θ ⬝ᵥ φ := by
  simp [reTraceForm_unitaryTorusLieMap, unitaryTorusDualInclusion_apply_apply, dotProduct]

/-- *The diagonal torus rotates the root vectors*:
$`[i \operatorname{diag}(\theta), z E_{j k} - \operatorname{conj}(z) E_{k j}]` is
$`\theta_j - \theta_k` times the root vector of $`i z`. -/
@[simp]
theorem lie_unitaryTorusLieMap_unitaryRootVector (θ : ι → ℝ) (j k : ι) (z : ℂ) :
    ⁅unitaryTorusLieMap ι θ, unitaryRootVector j k z⁆ =
      (θ j - θ k) • unitaryRootVector j k (I * z) := by
  refine Subtype.ext ?_
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, coe_unitaryTorusLieMap_apply,
    SetLike.val_smul, coe_unitaryRootVector_apply, Matrix.mul_sub, Matrix.sub_mul,
    diagonal_mul_single, single_mul_diagonal, smul_sub, smul_single]
  have hsub (a b : ι) (c d : ℂ) : single a b c - single a b d = single a b (c - d) :=
    (map_sub (singleAddMonoidHom a b) c d).symm
  rw [sub_sub_sub_comm, hsub, hsub]
  congr 2 <;> simp only [Complex.real_smul, ofReal_sub, map_mul, conj_I] <;> ring

/-- The root plane of a pair $`j \ne k` is two-dimensional. -/
theorem finrank_range_unitaryRootVector {j k : ι} (hjk : j ≠ k) :
    finrank ℝ (LinearMap.range (unitaryRootVector j k)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (unitaryRootVector_injective hjk),
    Complex.finrank_real_complex]

/-- *Distinct root planes are orthogonal*: the root vectors of $`(j, k)` and $`(l, m)` are
orthogonal for the trace form unless $`(j, k)` is $`(l, m)` or $`(m, l)`. -/
theorem reTraceForm_unitaryRootVector_unitaryRootVector {j k l m : ι} (h₁ : ¬(j = l ∧ k = m))
    (h₂ : ¬(j = m ∧ k = l)) (z w : ℂ) :
    (unitaryLieAlgebra ι).reTraceForm (unitaryRootVector j k z) (unitaryRootVector l m w) = 0 := by
  rw [LieSubalgebra.reTraceForm_apply_eq_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  -- The two root vectors have disjoint supports `{(j, k), (k, j)}` and `{(l, m), (m, l)}`.
  by_cases hx : (j = a ∧ k = b) ∨ (k = a ∧ j = b)
  · have hy : ¬(l = a ∧ m = b) ∧ ¬(m = a ∧ l = b) := by
      constructor <;> rintro ⟨rfl, rfl⟩ <;> rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    simp [coe_unitaryRootVector_apply_apply, hy.1, hy.2]
  · rw [not_or] at hx
    simp [coe_unitaryRootVector_apply_apply, hx.1, hx.2]

/-- *The decomposition of $`\mathfrak{u}(n)` into the torus and the root vectors.* With respect to a
linear order of the indices, every skew-Hermitian {lean}`X` is
$`i \operatorname{diag}(\operatorname{Im} X_{11}, \ldots, \operatorname{Im} X_{nn})` plus the sum of
the root vectors of its entries $`X_{j k}` above the diagonal. -/
theorem unitaryTorusLieMap_add_sum_unitaryRootVector [LinearOrder ι] (X : unitaryLieAlgebra ι) :
    unitaryTorusLieMap ι (fun a ↦ ((X : Matrix ι ι ℂ) a a).im) +
        ∑ p : {p : ι × ι // p.1 < p.2},
          unitaryRootVector p.val.1 p.val.2 ((X : Matrix ι ι ℂ) p.val.1 p.val.2) = X := by
  refine Subtype.ext ?_
  ext a b
  simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, Matrix.add_apply,
    Matrix.sum_apply, coe_unitaryTorusLieMap_apply, coe_unitaryRootVector_apply_apply,
    Finset.sum_sub_distrib]
  -- The pair `p` contributes to the entry `(a, b)` exactly when `p = (a, b)` or `p = (b, a)`.
  have hne {c d : ι} (hcd : ¬c < d) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = c ∧ p.val.2 = d then z p else 0) = 0 :=
    Fintype.sum_eq_zero _ fun p ↦ ite_eq_right_iff.mpr fun h ↦ (hcd (h.1 ▸ h.2 ▸ p.property)).elim
  have heq {c d : ι} (hcd : c < d) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = c ∧ p.val.2 = d then z p else 0) =
        z ⟨(c, d), hcd⟩ := by
    rw [Fintype.sum_eq_single ⟨(c, d), hcd⟩ fun p hp ↦ ite_eq_right_iff.mpr fun h ↦
      (hp (Subtype.ext (Prod.ext h.1 h.2))).elim]
    simp
  have hswap (c d : ι) (z : {p : ι × ι // p.1 < p.2} → ℂ) :
      ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.2 = c ∧ p.val.1 = d then z p else 0) =
        ∑ p : {p : ι × ι // p.1 < p.2}, (if p.val.1 = d ∧ p.val.2 = c then z p else 0) :=
    Fintype.sum_congr _ _ fun p ↦ by simp only [and_comm]
  rw [hswap]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [heq hab, hne hab.not_gt]
    simp [diagonal_apply_ne _ hab.ne]
  · rw [hne (lt_irrefl a), hne (lt_irrefl a)]
    apply Complex.ext <;> simp
  · rw [hne hab.not_gt, heq hab]
    simp [diagonal_apply_ne _ hab.ne', coe_unitaryLieAlgebra_apply_swap X b a]

/-! ### The roots and root planes -/

variable (ι) in
/-- The Lie algebra $`\mathfrak{t} = \{i \operatorname{diag}(\theta)\}` of the diagonal torus of
$`U(n)`. -/
abbrev unitaryTorusLieSubspace : Submodule ℝ (unitaryLieAlgebra ι) :=
  LinearMap.range (unitaryTorusLieMap ι)

/-- The *root* $`\alpha_{j k}` of $`\mathfrak{u}(n)` on the Lie algebra of the diagonal torus,
$`\alpha_{j k}(i \operatorname{diag}(\theta)) = \theta_j - \theta_k`
({forward}`TauCeti.unitaryRoot_mk`): the trace form paired with the coroot direction
$`i (E_{j j} - E_{k k})`. -/
def unitaryRoot (j k : ι) : Dual ℝ (unitaryTorusLieSubspace ι) :=
  ((unitaryLieAlgebra ι).reTraceForm
    (unitaryTorusLieMap ι (Pi.single j 1 - Pi.single k 1))).domRestrict _

@[simp]
theorem unitaryRoot_mk (j k : ι) (θ : ι → ℝ)
    (h : unitaryTorusLieMap ι θ ∈ unitaryTorusLieSubspace ι) :
    unitaryRoot j k ⟨unitaryTorusLieMap ι θ, h⟩ = θ j - θ k := by
  simp [unitaryRoot, Pi.single_apply]

/-- The torus element $`i E_{j j}` preserves the root plane of $`(j, k)`. -/
private theorem lie_mem_range_unitaryRootVector (j k : ι) {v : unitaryLieAlgebra ι}
    (hv : v ∈ LinearMap.range (unitaryRootVector j k)) :
    ⁅unitaryTorusLieMap ι (Pi.single j 1), v⁆ ∈ LinearMap.range (unitaryRootVector j k) := by
  obtain ⟨z, rfl⟩ := hv
  rw [lie_unitaryTorusLieMap_unitaryRootVector, ← map_smul]
  exact LinearMap.mem_range_self _ _

/-- The *rotation* $`J_{j k} = ad (i E_{j j})` of the root plane of $`(j, k)`: for $`j \ne k` it
sends the root vector of $`z` to the root vector of $`i z`
({forward}`TauCeti.unitaryRootRotation_mk`). -/
def unitaryRootRotation (j k : ι) : Module.End ℝ (LinearMap.range (unitaryRootVector j k)) :=
  (ad ℝ (unitaryLieAlgebra ι) (unitaryTorusLieMap ι (Pi.single j 1))).restrict
    fun _ ↦ lie_mem_range_unitaryRootVector j k

@[simp]
theorem coe_unitaryRootRotation_apply (j k : ι) (v : LinearMap.range (unitaryRootVector j k)) :
    (unitaryRootRotation j k v : unitaryLieAlgebra ι) =
      ⁅unitaryTorusLieMap ι (Pi.single j 1), (v : unitaryLieAlgebra ι)⁆ :=
  (rfl)

/-- For $`j \ne k` the rotation $`J_{j k}` multiplies the parameter of a root vector by $`i`. -/
theorem unitaryRootRotation_mk {j k : ι} (hjk : j ≠ k) (z : ℂ)
    (h : unitaryRootVector j k z ∈ LinearMap.range (unitaryRootVector j k)) :
    unitaryRootRotation j k ⟨unitaryRootVector j k z, h⟩ =
      ⟨unitaryRootVector j k (I * z), LinearMap.mem_range_self _ _⟩ :=
  Subtype.ext (by simp [Ne.symm hjk])

/-- *The root plane of a pair $`j \ne k`.* For the trace form, the plane of the root vectors
$`z E_{j k} - \operatorname{conj}(z) E_{k j}` is a root plane of the Lie algebra of the diagonal
torus, with root $`\alpha_{j k}(i \operatorname{diag}(\theta)) = \theta_j - \theta_k` and rotation
$`z \mapsto i z`. -/
theorem isRootPlane_unitaryRootVector {j k : ι} (hjk : j ≠ k) :
    IsRootPlane (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieSubspace ι) (unitaryRoot j k)
      (LinearMap.range (unitaryRootVector j k)) (unitaryRootRotation j k) where
  apply_apply v := by
    obtain ⟨_, hv⟩ := v
    obtain ⟨z, rfl⟩ := id hv
    rw [unitaryRootRotation_mk hjk, unitaryRootRotation_mk hjk]
    exact Subtype.ext (by simp [← mul_assoc])
  apply_left _ _ := lieInvariant_reTraceForm_unitaryLieAlgebra _ _ _
  lie_apply H v := by
    obtain ⟨_, hH⟩ := H
    obtain ⟨θ, rfl⟩ := id hH
    obtain ⟨_, hv⟩ := v
    obtain ⟨z, rfl⟩ := id hv
    rw [unitaryRoot_mk, unitaryRootRotation_mk hjk, lie_unitaryTorusLieMap_unitaryRootVector]

/-! ### The root-plane decomposition and the Morse indices of heights -/

section LinearOrder

variable [LinearOrder ι]

/-- *The root-plane decomposition of $`\mathfrak{u}(n)`.* For the trace form
$`\operatorname{Re} \operatorname{tr}(X Y^{H})` and a linear order of the indices, the Lie algebra
of the diagonal torus and the root planes of the pairs $`j < k`, with roots
$`\alpha_{j k}(i \operatorname{diag}(\theta)) = \theta_j - \theta_k` and rotations $`z \mapsto i z`,
form a root-plane decomposition of $`\mathfrak{u}(n)`. -/
theorem isRootPlaneDecomposition_unitaryLieAlgebra :
    IsRootPlaneDecomposition (unitaryLieAlgebra ι).reTraceForm (unitaryTorusLieSubspace ι)
      (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryRoot p.val.1 p.val.2)
      (fun p ↦ LinearMap.range (unitaryRootVector p.val.1 p.val.2))
      (fun p ↦ unitaryRootRotation p.val.1 p.val.2) where
  isRootPlane p := isRootPlane_unitaryRootVector p.property.ne
  le_orthogonal {p q} hpq := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨z, rfl⟩
    refine reTraceForm_unitaryRootVector_unitaryRootVector (fun h ↦ hpq (Subtype.ext ?_))
      (fun h ↦ ?_) z w
    · exact Prod.ext h.1 h.2
    · exact (h.2 ▸ h.1 ▸ p.property).not_gt q.property
  pos _ _ _ hv0 := (unitaryLieAlgebra ι).posDef_reTraceForm _ hv0
  lie_eq_zero := by
    rintro _ _ ⟨θ, rfl⟩ ⟨φ, rfl⟩
    exact lie_unitaryTorusLieMap_unitaryTorusLieMap θ φ
  sup_eq_top := eq_top_iff.mpr fun X _ ↦ Submodule.mem_sup.mpr
    ⟨_, LinearMap.mem_range_self _ _, _, Submodule.sum_mem _ fun p _ ↦
      Submodule.mem_iSup_of_mem p (LinearMap.mem_range_self _ _),
      unitaryTorusLieMap_add_sum_unitaryRootVector X⟩

/-- *The Morse index of a height on a coadjoint orbit of $`U(n)`.* For
$`p = i \operatorname{diag}(s)` and $`X = i \operatorname{diag}(x)`, the negative index of the
Hessian $`h_{p,X}(A, C) = -\operatorname{Re} \operatorname{tr}([A, p] [C, X]^{H})` of the height
$`\langle\cdot, X\rangle` at $`p` on the orbit of $`p` is twice the number of positive roots
$`\alpha_{j k} = e_j - e_k`, $`j < k`, with $`\alpha_{j k}(p) \alpha_{j k}(X) > 0`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap (s x : ι → ℝ) :
    sigNeg ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι s)
        (unitaryTorusLieMap ι x)).toQuadraticMap =
      2 * #{p : {p : ι × ι // p.1 < p.2} |
        0 < (s p.val.1 - s p.val.2) * (x p.val.1 - x p.val.2)} := by
  have h :=
    isRootPlaneDecomposition_unitaryLieAlgebra.sigNeg_toQuadraticMap_heightHessian_eq_two_mul_card
    (fun p ↦ finrank_range_unitaryRootVector p.property.ne) ⟨_, LinearMap.mem_range_self _ s⟩
    ⟨_, LinearMap.mem_range_self _ x⟩
  simpa only [unitaryRoot_mk] using h

/-- *The Morse indices of a regular height on the full flag manifold of $`U(n)`.* Let {lean}`μ` and
{lean}`x` be strictly antitone, so that $`X = i \operatorname{diag}(x)` is regular and
$`i \operatorname{diag}(\mu)` lies in the same open Weyl chamber. At the point
$`i \operatorname{diag}(\mu \circ \sigma)` of the orbit of $`i \operatorname{diag}(\mu)`, the Morse
index of the height of $`X` is twice the number of pairs $`j < k` kept in order by {lean}`σ`: this
is $`\dim - 2 \mathcal{l}(\sigma)`, where $`\dim = n(n - 1)` and $`\mathcal{l}(\sigma)` is the
number of inversions of {lean}`σ`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm {μ x : ι → ℝ}
    (hμ : StrictAnti μ) (hx : StrictAnti x) (σ : Equiv.Perm ι) :
    sigNeg ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι (μ ∘ σ))
        (unitaryTorusLieMap ι x)).toQuadraticMap =
      2 * #{p : {p : ι × ι // p.1 < p.2} | σ p.val.1 < σ p.val.2} := by
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap]
  congr 2
  refine Finset.filter_congr fun p _ ↦ ?_
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx p.property)), sub_pos, Function.comp_apply,
    Function.comp_apply, hμ.lt_iff_gt]

omit [DecidableEq ι] in
/-- Reindexing the positive roots by a permutation {lean}`w`: the roots $`e_j - e_k`, $`j < k`,
positive on $`(s \circ w^{-1}, x)` correspond to the pairs $`(a, b) = (w^{-1} j, w^{-1} k)` kept in
order by {lean}`w`. -/
private theorem card_filter_mul_pos_comp_inv (s x : ι → ℝ) (w : Equiv.Perm ι) :
    #{p : {p : ι × ι // p.1 < p.2} |
        0 < ((s ∘ ⇑w⁻¹) p.val.1 - (s ∘ ⇑w⁻¹) p.val.2) * (x p.val.1 - x p.val.2)} =
      #{p : ι × ι | w p.1 < w p.2 ∧ 0 < (s p.1 - s p.2) * (x (w p.1) - x (w p.2))} := by
  refine Finset.card_bij' (fun q _ ↦ (w⁻¹ q.val.1, w⁻¹ q.val.2))
    (fun p hp ↦ ⟨(w p.1, w p.2), (Finset.mem_filter.mp hp).2.1⟩) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    (fun q _ ↦ by simp) (fun p _ ↦ by simp)
  · rw [Finset.mem_filter] at hq ⊢
    simpa using ⟨q.property, hq.2⟩
  · rw [Finset.mem_filter] at hp ⊢
    simpa using hp.2.2

/-- A minimal coset representative for the level indices of {lean}`μ` is one for those of the
order dual {lean}`OrderDual.toDual ∘ μ`, whose level sets are the same. -/
private theorem isMinimalCosetRep_levelParabolicSet_toDual {n : ℕ} {μ : Fin n → ℝ}
    {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet (⇑OrderDual.toDual ∘ μ)) w := by
  rwa [levelParabolicSet_comp OrderDual.toDual.injective]

/-- *The length formula for the Morse indices of a positive regular height on a coadjoint orbit of
$`U(n)`.* Let {lean}`μ` be antitone, so that $`i \operatorname{diag}(\mu)` lies in the closed
positive Weyl chamber, possibly on a wall, and let {lean}`x` be strictly antitone, so that
$`X = i \operatorname{diag}(x)` lies in the open positive chamber. Let {lean}`w` be a minimal coset
representative for the stabilizer $`W_{\mu}` of {lean}`μ`, the parabolic subgroup generated by the
simple reflections fixing {lean}`μ`. At the torus point
$`w \cdot \mu = i \operatorname{diag}(\mu \circ w^{-1})` of the orbit of
$`i \operatorname{diag}(\mu)`, the Morse index of the height of $`X` is
$`\dim O_{\mu} - 2 \mathcal{l}(w)`, stated as
$`\operatorname{index} + 2 \mathcal{l}(w) = \dim O_{\mu}` with $`\dim O_{\mu}` the dimension of the
tangent model $`\mathfrak{u}(n) / \mathfrak{u}(n)_{\nu}` at
$`\nu = \langle\operatorname{diag}(\mu), \cdot\rangle`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_add_two_mul_length
    {n : ℕ} {μ x : Fin n → ℝ} (hμ : Antitone μ) (hx : StrictAnti x) {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (μ ∘ ⇑w⁻¹)) (unitaryTorusLieMap (Fin n) x)).toQuadraticMap +
        2 * (permCoxeterSystem n).length w =
      finrank ℝ (unitaryLieAlgebra (Fin n) ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra (Fin n))
          (unitaryTorusDualInclusion (Fin n) μ)).toSubmodule) := by
  have h := card_filter_lt_and_lt_add_permCoxeterSystem_length hμ.dual_right
    (isMinimalCosetRep_levelParabolicSet_toDual hw)
  simp only [Function.comp_apply, OrderDual.toDual_lt_toDual] at h
  -- Since `x` is strictly antitone, `w a < w b` makes `x (w a) - x (w b)` positive.
  have hA : #{p : Fin n × Fin n | w p.1 < w p.2 ∧ 0 < (μ p.1 - μ p.2) * (x (w p.1) - x (w p.2))} =
      #{p : Fin n × Fin n | μ p.2 < μ p.1 ∧ w p.1 < w p.2} := by
    refine congrArg Finset.card (Finset.filter_congr fun p _ ↦
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, ?_⟩⟩)
    · rwa [mul_pos_iff_of_pos_right (sub_pos.mpr (hx h₁)), sub_pos] at h₂
    · rwa [mul_pos_iff_of_pos_right (sub_pos.mpr (hx h₂)), sub_pos]
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap, card_filter_mul_pos_comp_inv, hA,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_eq_two_mul, Fintype.card_subtype,
    ← h, mul_add]

/-- *The Morse indices of a negative regular height on a coadjoint orbit of $`U(n)`.* Let {lean}`μ`
be antitone and let {lean}`x` be strictly monotone, so that $`X = i \operatorname{diag}(x)` lies in
the open negative Weyl chamber. For a minimal coset representative {lean}`w` of the stabilizer
$`W_{\mu}` of {lean}`μ`, the Morse index of the height of $`X` at the torus point
$`w \cdot \mu = i \operatorname{diag}(\mu \circ w^{-1})` of the orbit of
$`i \operatorname{diag}(\mu)` is $`2 \mathcal{l}(w)`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_inv_of_strictMono {n : ℕ}
    {μ x : Fin n → ℝ} (hμ : Antitone μ) (hx : StrictMono x) {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) w) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (μ ∘ ⇑w⁻¹)) (unitaryTorusLieMap (Fin n) x)).toQuadraticMap =
      2 * (permCoxeterSystem n).length w := by
  -- Since `x` is strictly monotone, `w a < w b` makes `x (w a) - x (w b)` negative; the pairs
  -- counted are the transposes of the inversions of `w`.
  have hB : #{p : Fin n × Fin n | w p.1 < w p.2 ∧ 0 < (μ p.1 - μ p.2) * (x (w p.1) - x (w p.2))} =
      #{p : Fin n × Fin n | w p.1 < w p.2 ∧ μ p.1 < μ p.2} :=
    congrArg Finset.card (Finset.filter_congr fun p _ ↦ and_congr_right fun h ↦ by
      rw [← neg_mul_neg, neg_sub, neg_sub, mul_pos_iff_of_pos_right (sub_pos.mpr (hx h)), sub_pos])
  rw [permCoxeterSystem_length_eq_card_of_isMinimalCosetRep_levelParabolicSet hμ.dual_right
      (isMinimalCosetRep_levelParabolicSet_toDual hw),
    sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap, card_filter_mul_pos_comp_inv, hB]
  exact congrArg (2 * ·) (Finset.card_equiv (Equiv.prodComm _ _) fun p ↦ by simp [and_comm])

end LinearOrder

/-- *Nondegenerate critical points of heights on the coadjoint orbits of $`U(n)`.* The Hessian of
the height of $`X = i \operatorname{diag}(x)` at $`p = i \operatorname{diag}(s)` has kernel exactly
the centralizer of $`p`, so that it descends to a nondegenerate form on the tangent model of the
orbit, exactly when $`x_j \ne x_k` for every pair with $`s_j \ne s_k`. -/
theorem ker_heightHessian_unitaryTorusLieMap_eq_ker_ad_iff (s x : ι → ℝ) :
    LinearMap.ker ((unitaryLieAlgebra ι).reTraceForm.heightHessian (unitaryTorusLieMap ι s)
        (unitaryTorusLieMap ι x)) =
        LinearMap.ker (ad ℝ (unitaryLieAlgebra ι) (unitaryTorusLieMap ι s)) ↔
      ∀ j k, s j ≠ s k → x j ≠ x k := by
  -- Any linear order of the indices gives a root-plane decomposition.
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hF (p : {p : ι × ι // p.1 < p.2}) :
      LinearMap.range (unitaryRootVector p.val.1 p.val.2) ≠ ⊥ :=
    Submodule.one_le_finrank_iff.mp
      (one_le_two.trans (finrank_range_unitaryRootVector p.property.ne).ge)
  have h := isRootPlaneDecomposition_unitaryLieAlgebra.ker_heightHessian_eq_ker_ad_iff
    ⟨_, LinearMap.mem_range_self _ s⟩ ⟨_, LinearMap.mem_range_self _ x⟩
  simp only [unitaryRoot_mk, sub_ne_zero] at h
  rw [h]
  refine ⟨fun h j k hs ↦ ?_, fun h p _ ↦ h p.val.1 p.val.2⟩
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact h ⟨(j, k), hjk⟩ (hF _) hs
  · exact absurd rfl hs
  · exact (h ⟨(k, j), hjk⟩ (hF _) hs.symm).symm

/-! ### Examples -/

/-- *The heights on $`\mathbb{C}P^{n-1}`.* The coadjoint orbit of $`U(n)` through $`i E_{j j}`, the
projective space $`\mathbb{C}P^{n-1}`, lies on a wall of the Weyl chamber. At its torus point
$`i E_{j j}` the height of a regular $`X = i \operatorname{diag}(x)`, with {lean}`x` strictly
antitone, has Morse index $`2 (n - 1 - j)`. So the indices over the {lean}`n` torus points are
$`0, 2, \ldots, 2 n - 2`. -/
theorem sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_single {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictAnti x) (j : Fin n) :
    sigNeg ((unitaryLieAlgebra (Fin n)).reTraceForm.heightHessian
        (unitaryTorusLieMap (Fin n) (Pi.single j 1))
        (unitaryTorusLieMap (Fin n) x)).toQuadraticMap =
      2 * (n - 1 - j) := by
  rw [sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap,
    ← Finset.card_univ_inversions_single (zero_lt_one' ℝ) j, Finset.inversions_univ,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  -- Since `x` is strictly antitone, a pair `a < b` counts when `E_j` inverts it.
  refine congrArg (2 * ·) (Fintype.card_congr ((Equiv.subtypeEquivRight fun q ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : Fin n × Fin n ↦
      (Pi.single j 1 : Fin n → ℝ) p.2 < (Pi.single j 1 : Fin n → ℝ) p.1)))
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx q.property)), sub_pos]

/-- *The Poincaré polynomial check for $`U(3)`.* For strictly antitone {lean}`μ` and {lean}`x` in
$`\mathbb{R}^3`, the Morse indices of the height of $`i \operatorname{diag}(x)` at the six torus
points $`i \operatorname{diag}(\mu \circ \sigma)` of the full flag manifold $`U(3) / T` are
$`6, 4, 4, 2, 2, 0`, matching the Poincaré polynomial $`1 + 2 t^2 + 2 t^4 + t^6` of $`U(3) / T`. -/
theorem map_sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_fin_three {μ x : Fin 3 → ℝ}
    (hμ : StrictAnti μ) (hx : StrictAnti x) :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map (fun σ : Equiv.Perm (Fin 3) ↦
        sigNeg ((unitaryLieAlgebra (Fin 3)).reTraceForm.heightHessian
          (unitaryTorusLieMap (Fin 3) (μ ∘ ⇑σ)) (unitaryTorusLieMap (Fin 3) x)).toQuadraticMap) =
      {0, 2, 2, 4, 4, 6} := by
  rw [Multiset.map_congr rfl fun σ _ ↦
    sigNeg_toQuadraticMap_heightHessian_unitaryTorusLieMap_comp_perm hμ hx σ]
  decide

end TauCeti
