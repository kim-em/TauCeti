/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.RootPlane
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Dimension.DirectSum
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical points and Hessians of heights on coadjoint orbits

Let $`L` be a Lie algebra with an invariant bilinear form $`B`, so that $`p \mapsto B p` maps the
adjoint orbit of $`p \in L` onto the coadjoint orbit of $`B(p)`. For $`X \in L` the *height*
$`f_X = B(\cdot, X)` restricts to the orbit. Its tangent vectors at $`p` are the values
$`q_p(A) = [A, p]` of the orbit derivative, and the derivative of $`f_X` at $`p` in the direction
$`q_p A` is $`B([A, p], X)`. So $`p` is a critical point of $`f_X` on its orbit exactly when
$`[X, p] = 0`, for a separating form ({forward}`LinearMap.BilinForm.forall_apply_lie_eq_zero_iff`).

At such a critical point the second derivative of $`f_X` along
$`t \mapsto \operatorname{Ad}_{\exp(tA)}(p)` is $`-B([A, p], [A, X])`
({module -checked}`TauCeti.Geometry.Lie.Adjoint.Exponential.Height`). This file studies the bilinear
form

$`h_{p,X}(A, C) = -B([A, p], [C, X])`

on $`L` ({forward}`LinearMap.BilinForm.heightHessian`). For an invariant form and $`[X, p] = 0` it
is symmetric ({forward}`LinearMap.BilinForm.isSymm_heightHessian`), and it is the Hessian of $`f_X`
at $`p` pulled back to $`L` along the orbit derivative $`A \mapsto [A, p]`, whose kernel, the
centralizer of $`p`, lies in the kernel of $`h_{p,X}`
({forward}`LinearMap.BilinForm.ker_ad_le_ker_heightHessian`). Since the orbit derivative is onto the
tangent space, the indices of inertia of $`h_{p,X}` are those of the Hessian on the orbit
({name}`QuadraticForm.sigNeg_comp_of_surjective`): its negative index is the Morse index of $`f_X`
at $`p`. The critical point is nondegenerate exactly when the kernel of $`h_{p,X}` is the
centralizer of $`p`.

These invariants are computed from a *root-plane decomposition*
({forward}`TauCeti.IsRootPlaneDecomposition` of $`B, t, \alpha, E, J`): an abelian subspace $`t` and
pairwise orthogonal root planes $`E_i` of $`t` ({name}`TauCeti.IsRootPlane`), with roots
$`\alpha_i`, on which $`B` is positive definite, such that $`t` and the $`E_i` span $`L`.
For a compact Lie algebra with a positive invariant form, a maximal abelian subalgebra and
one plane for each pair of roots
$`\pm\alpha` form such a decomposition. For $`p, X \in t` the form $`h_{p,X}` is diagonal: $`t` lies
in its kernel, distinct planes do not interact, and on $`E_i` it is $`-\alpha_i(p) \alpha_i(X) B`
({forward}`TauCeti.IsRootPlaneDecomposition.heightHessian_add_sum_add_sum`). Hence, by Sylvester's
law of inertia,

* the Morse index is $`\Sigma \dim E_i` over the planes with $`\alpha_i(p) \alpha_i(X) > 0`
  ({forward}`TauCeti.IsRootPlaneDecomposition.sigNeg_toQuadraticMap_heightHessian`), that is
  $`2 \#\{i \mid \alpha_i(p) \alpha_i(X) > 0\}` for planes of dimension two
  ({forward}`TauCeti.IsRootPlaneDecomposition.sigNeg_toQuadraticMap_heightHessian_eq_two_mul_card`);
* the positive index is $`\Sigma \dim E_i` over the planes with $`\alpha_i(p) \alpha_i(X) < 0`
  ({forward}`TauCeti.IsRootPlaneDecomposition.sigPos_toQuadraticMap_heightHessian`);
* the critical point is nondegenerate, meaning the kernel of $`h_{p,X}` is the centralizer of $`p`,
  exactly when $`\alpha_i(X) \ne 0` for every nonzero plane with $`\alpha_i(p) \ne 0`
  ({forward}`TauCeti.IsRootPlaneDecomposition.ker_heightHessian_eq_ker_ad_iff`). This holds at every
  $`p \in t` when $`\alpha_i(X) \ne 0` for every nonzero plane.

The index formula
$`\operatorname{index}_p(f_X) = 2 \#\{\alpha \in \Phi^+ \mid \alpha(p) \ne 0, \alpha(X) \alpha(p) > 0\}`
is the one behind Bott's computation of the homology of flag manifolds. The decomposition, its
positivity and the dimension of the planes are hypotheses here; the height-Hessian formulas
themselves are linear algebra over an ordered field and use neither the invariance nor the symmetry
of $`B`.

For an invariant $`B`, the same decomposition computes the Kirillov form
$`(Z, Z') \mapsto B(p)([Z, Z'])` of $`B(p)`, $`p \in t`, on the sum of the root planes: it is
$`\Sigma \alpha_i(p) B(J_i u_i, v_i)` on $`\Sigma u_i` and $`\Sigma v_i`
({forward}`TauCeti.IsRootPlaneDecomposition.apply_lie_sum_sum`), it pairs $`t` with the planes to
zero ({forward}`TauCeti.IsRootPlaneDecomposition.apply_lie_eq_zero_of_mem_iSup`), and it is
nondegenerate on the planes when $`p` is regular, $`\alpha_i(p) \ne 0` for every $`i`
({forward}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero`). More generally it
is nondegenerate on the sum of the planes $`E_i`, $`i \in s`, whenever $`\alpha_i(p) \ne 0` for
$`i \in s`
({forward}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup`). For
an arbitrary $`p \in t`, possibly on a wall of a Weyl chamber, the planes moved by $`p` span the
image of $`\operatorname{ad}(p)`, $`[p, L] = \bigsqcup \{E_i \mid \alpha_i(p) \ne 0\}`
({forward}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`), the tangent space of the orbit of
$`p`. The covectors $`B(q)`, $`q \in t`, vanish on every sum of planes of nonzero roots
({forward}`TauCeti.IsRootPlaneDecomposition.apply_mem_dualAnnihilator_biSup`). This is the linear
algebra of the symplectic cross-sections of a Hamiltonian action, in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Basic` and
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall`.

The decomposition of $`\operatorname{so}(3)` into a line and its orthogonal plane is worked out in
{module -checked}`TauCeti.Algebra.Lie.Orthogonal.CrossProduct.RootPlane`. The descent of the Hessian
to the tangent model $`L / L_{\nu}` of the orbit, and the dimension of the orbit, are in
{module -checked}`TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel`.

## Main definitions

* {forward}`LinearMap.BilinForm.heightHessian` applied to $`B`, $`p` and $`X`: the form
  $`(A, C) \mapsto -B([A, p], [C, X])`.
* {forward}`TauCeti.IsRootPlaneDecomposition` of $`B, t, \alpha, E, J`: $`L` is spanned by the
  abelian subspace $`t` and the pairwise orthogonal, positive root planes $`E_i` with roots
  $`\alpha_i` and rotations $`J_i`.

## Main results

* {forward}`LinearMap.BilinForm.forall_apply_lie_eq_zero_iff`: the critical points of a height.
* {forward}`LinearMap.BilinForm.isSymm_heightHessian`: the Hessian is symmetric at a critical point.
* {forward}`TauCeti.IsRootPlane.heightHessian_apply`: the Hessian on a root plane.
* {forward}`TauCeti.IsRootPlaneDecomposition.heightHessian_add_sum_add_sum`: the Hessian is diagonal
  in a root-plane decomposition.
* {forward}`TauCeti.IsRootPlaneDecomposition.map`: a root-plane decomposition transports along a Lie
  algebra isomorphism.
* {forward}`TauCeti.IsRootPlaneDecomposition.sigNeg_toQuadraticMap_heightHessian`,
  {forward}`TauCeti.IsRootPlaneDecomposition.sigPos_toQuadraticMap_heightHessian`: the Morse index
  and the positive index.
* {forward}`TauCeti.IsRootPlaneDecomposition.ker_heightHessian_eq_ker_ad_iff`: nondegeneracy.
* {forward}`TauCeti.IsRootPlaneDecomposition.exists_mem_apply_ne_zero`: with nonzero roots, a
  separating invariant form stays separating on $`t`.
* {forward}`TauCeti.IsRootPlaneDecomposition.isCompl_iSup`: with nonzero roots and an invariant
  form, $`L = t \oplus \bigsqcup_i E_i`.
* {forward}`TauCeti.IsRootPlaneDecomposition.apply_lie_sum_sum`,
  {forward}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero`: the Kirillov form
  of a torus point on the root planes, nondegenerate when the point is regular.
* {forward}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup`: the
  Kirillov form of a torus point is nondegenerate on the planes of the roots not vanishing at it.
* {forward}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`: the image of
  $`\operatorname{ad}(p)` is the sum of the planes of the roots not vanishing at $`p`.
* {forward}`TauCeti.IsRootPlaneDecomposition.lie_eq_zero_iff_mem_dualAnnihilator_iSup`,
  {forward}`TauCeti.IsRootPlaneDecomposition.lie_lie_dual_eq_zero_iff`: a regular element fixes the
  covectors vanishing on the planes, and fixes no nonzero orbit direction there.
* {forward}`TauCeti.IsRootPlaneDecomposition.apply_mem_dualAnnihilator_biSup`: the covectors of $`t`
  vanish on every sum of planes of nonzero roots.
* {forward}`TauCeti.IsRootPlaneDecomposition.apply_mem_dualAnnihilator`,
  {forward}`TauCeti.IsRootPlaneDecomposition.exists_eq_of_mem_dualAnnihilator`,
  {forward}`TauCeti.IsRootPlaneDecomposition.mem_dualAnnihilator_iff`: with nonzero roots and a
  separating form, the covectors vanishing on the root planes are the covectors $`B(p)`, $`p \in t`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
-/

public section

open Module (Dual finrank)
open Finset QuadraticMap

/-! ### Critical points and the Hessian of a height -/

namespace LinearMap.BilinForm

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The *Hessian of the height* $`f_X = B(\cdot, X)` at {lean}`p`, pulled back to {lean}`L` along
the orbit derivative $`A \mapsto [A, p]`: the bilinear form $`(A, C) \mapsto -B([A, p], [C, X])`.
When {lean}`B` is invariant and {lean}`⁅X, p⁆ = 0`, its value at $`(A, A)` is the second derivative
of $`t \mapsto B(\operatorname{Ad}_{\exp(tA)}(p), X)` at $`t = 0`. -/
def heightHessian (B : LinearMap.BilinForm R L) (p X : L) : LinearMap.BilinForm R L :=
  -B.compl₁₂ (LieAlgebra.ad R L p) (LieAlgebra.ad R L X)

variable {B : LinearMap.BilinForm R L} {p X : L}

@[simp]
theorem heightHessian_apply (A C : L) : B.heightHessian p X A C = -B ⁅A, p⁆ ⁅C, X⁆ := by
  simp only [heightHessian, LinearMap.neg_apply, compl₁₂_apply, LieAlgebra.ad_apply]
  rw [← lie_skew A p, ← lie_skew C X]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- The Hessian of the height $`f_{-X}` is the negative of that of $`f_X`. -/
@[simp]
theorem heightHessian_neg_right : B.heightHessian p (-X) = -B.heightHessian p X := by
  ext A C
  simp only [heightHessian_apply, lie_neg, map_neg, LinearMap.neg_apply]

/-- *The critical points of a height.* For an invariant form {lean}`B` which is separating, the
derivative $`B([A, p], X)` of the height $`f_X` at {lean}`p` in the direction of the tangent vector
$`[A, p]` of the orbit vanishes for every $`A` exactly when {lean}`⁅X, p⁆ = 0`. -/
theorem forall_apply_lie_eq_zero_iff (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) :
    (∀ A : L, B ⁅A, p⁆ X = 0) ↔ ⁅X, p⁆ = 0 := by
  -- By invariance, `B(⁅A, p⁆, X) = -B(⁅X, p⁆, A)`.
  have key (A : L) : B ⁅A, p⁆ X = -B ⁅X, p⁆ A := by
    rw [hB A p X, hB X p A, ← lie_skew X A, map_neg, neg_neg]
  refine ⟨fun h ↦ hsep _ fun A ↦ ?_, fun h A ↦ by simp [key, h]⟩
  rw [← neg_eq_zero, ← key, h]

/-- The centralizer of {lean}`p` lies in the kernel of the Hessian of every height at {lean}`p`: the
Hessian descends to the tangent model of the orbit. -/
theorem ker_ad_le_ker_heightHessian :
    LinearMap.ker (LieAlgebra.ad R L p) ≤ LinearMap.ker (B.heightHessian p X) := fun A hA ↦ by
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero] at hA
  ext C
  simp [hA]

/-- *The Hessian of a height is symmetric at a critical point.* For an invariant form {lean}`B` and
{lean}`⁅X, p⁆ = 0`, the form $`(A, C) \mapsto -B([A, p], [C, X])` is symmetric
({name}`LinearMap.BilinForm.lieInvariant.apply_lie_lie_comm`). No symmetry of {lean}`B` is needed.
-/
theorem isSymm_heightHessian (hB : B.lieInvariant L) (hXp : ⁅X, p⁆ = 0) :
    (B.heightHessian p X).IsSymm := by
  refine ⟨fun A C ↦ ?_⟩
  simp only [heightHessian_apply, neg_inj]
  exact hB.apply_lie_lie_comm hXp A C

/-- *The height Hessian as a form on generators of the coadjoint orbit.* For an invariant form,
$`h_{p,X}(A, C) = B(p)([[X, C], A])`. When {lean}`⁅X, p⁆ = 0`, the right side is the Hessian of the
height $`f_X` at the critical point {lean}`B p` of the coadjoint orbit, evaluated on the generators
of {lean}`A` and {lean}`C`. -/
theorem heightHessian_apply_eq_apply_lie_lie (hB : B.lieInvariant L) (A C : L) :
    B.heightHessian p X A C = B p ⁅⁅X, C⁆, A⁆ := by
  rw [heightHessian_apply, ← lie_skew C X, map_neg, hB A p, ← lie_skew ⁅X, C⁆ A, map_neg, neg_neg]

end LinearMap.BilinForm

namespace TauCeti

namespace IsRootPlane

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LinearMap.BilinForm R L}
  {t : Submodule R L} {α : Dual R t} {E : Submodule R L} {J : Module.End R E}

/-- *The height Hessian on a root plane.* For $`p, X \in t` and $`A, C` in a root plane with root
{lean}`α`, the height Hessian is $`h_{p,X}(A, C) = -\alpha(p) \alpha(X) B(A, C)`. -/
theorem heightHessian_apply (h : IsRootPlane B t α E J) (p X : t) (v w : E) :
    B.heightHessian p X v w = -(α p * α X * B v w) := by
  rw [LinearMap.BilinForm.heightHessian_apply, h.apply_lie_lie]

end IsRootPlane

/-! ### Root-plane decompositions -/

variable {R L : Type*} [CommRing R] [PartialOrder R] [LieRing L] [LieAlgebra R L]

/-- A *root-plane decomposition* of {lean}`L` for the bilinear form {lean}`B`: the subspace
{lean}`t` is abelian, the planes $`E_i` are root planes of {lean}`t` with roots $`\alpha i` and
rotations $`J_i` ({name}`TauCeti.IsRootPlane`), pairwise orthogonal for {lean}`B`, {lean}`B` is
positive definite on each of them, and {lean}`t` and the planes span {lean}`L`. For a compact Lie
algebra with a positive invariant form, a maximal abelian subalgebra and one real plane for each
pair of roots $`\pm\alpha` form such a decomposition. The sum is not required to be direct. -/
structure IsRootPlaneDecomposition {ι : Type*} (B : LinearMap.BilinForm R L) (t : Submodule R L)
    (α : ι → Dual R t) (E : ι → Submodule R L) (J : ∀ i, Module.End R (E i)) : Prop where
  /-- Each plane is a root plane. -/
  isRootPlane (i : ι) : IsRootPlane B t (α i) (E i) (J i)
  /-- Distinct planes are orthogonal. -/
  le_orthogonal {i j : ι} (hij : i ≠ j) : E j ≤ B.orthogonal (E i)
  /-- The form is positive definite on each plane. -/
  pos (i : ι) {v : L} (hv : v ∈ E i) (hv0 : v ≠ 0) : 0 < B v v
  /-- The subspace {lean}`t` is abelian. -/
  lie_eq_zero {H H' : L} (hH : H ∈ t) (hH' : H' ∈ t) : ⁅H, H'⁆ = 0
  /-- The subspace {lean}`t` and the planes span {lean}`L`. -/
  sup_eq_top : t ⊔ ⨆ i, E i = ⊤

namespace IsRootPlaneDecomposition

variable {ι : Type*} {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : ι → Dual R t}
  {E : ι → Submodule R L} {J : ∀ i, Module.End R (E i)}

/-- Two vectors of distinct planes of a root-plane decomposition are orthogonal. -/
theorem apply_eq_zero (hD : IsRootPlaneDecomposition B t α E J) {i j : ι} (hij : i ≠ j)
    {v w : L} (hv : v ∈ E i) (hw : w ∈ E j) : B v w = 0 :=
  hD.le_orthogonal hij hw v hv

/-- The form is nonnegative on each plane of a root-plane decomposition. -/
theorem apply_self_nonneg (hD : IsRootPlaneDecomposition B t α E J) {i : ι} {v : L}
    (hv : v ∈ E i) : 0 ≤ B v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact (hD.pos i hv hv0).le

/-- A vector of a plane of a root-plane decomposition with $`B(v, v) = 0` is zero. -/
theorem eq_zero_of_apply_self_eq_zero (hD : IsRootPlaneDecomposition B t α E J) {i : ι}
    {v : L} (hv : v ∈ E i) (h : B v v = 0) : v = 0 := by
  by_contra hv0
  exact (hD.pos i hv hv0).ne' h

/-- The planes of a root-plane decomposition are independent. -/
theorem iSupIndep (hD : IsRootPlaneDecomposition B t α E J) : iSupIndep E :=
  B.iSupIndep_of_restrict_separatingRight (fun _ _ hij _ hv _ hw ↦ hD.apply_eq_zero hij hv hw)
    fun _ v hv ↦ Subtype.ext (hD.eq_zero_of_apply_self_eq_zero v.property (hv v))

/-- Removing the zero planes leaves a root-plane decomposition with the same base. -/
theorem subtype_ne_bot (hD : IsRootPlaneDecomposition B t α E J) :
    IsRootPlaneDecomposition B t (fun i : {i // E i ≠ ⊥} ↦ α i) (fun i ↦ E i) (fun i ↦ J i) where
  isRootPlane i := hD.isRootPlane i
  le_orthogonal h := hD.le_orthogonal (fun e ↦ h (Subtype.ext e))
  pos i := hD.pos i
  lie_eq_zero := hD.lie_eq_zero
  sup_eq_top := by rw [iSup_ne_bot_subtype, hD.sup_eq_top]

/-- *Transport of a root-plane decomposition along a Lie algebra isomorphism.* If $`e : L \simeq L'`
carries the form {lean}`B` to {lean}`B'`, then the images $`e(t)` and $`e(E_i)` form a root-plane
decomposition of {lean}`L'` for {lean}`B'`, with roots $`\alpha_i \circ e^{-1}` and rotations
$`e \circ J_i \circ e^{-1}`. -/
protected theorem map {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (hD : IsRootPlaneDecomposition B t α E J) (e : L ≃ₗ⁅R⁆ L') {B' : LinearMap.BilinForm R L'}
    (hB : ∀ x y, B' (e x) (e y) = B x y) :
    IsRootPlaneDecomposition B' (t.map e.toLinearEquiv.toLinearMap)
      (fun i ↦ α i ∘ₗ (e.toLinearEquiv.submoduleMap t).symm.toLinearMap)
      (fun i ↦ (E i).map e.toLinearEquiv.toLinearMap)
      (fun i ↦ (e.toLinearEquiv.submoduleMap (E i)).conj (J i)) where
  isRootPlane i := (hD.isRootPlane i).map e hB _ (LinearEquiv.submoduleMap_apply _ _) _
    (LinearEquiv.submoduleMap_apply _ _)
  le_orthogonal {i j} hij := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (hB v w).trans (hD.apply_eq_zero hij hv hw)
  pos i := by
    rintro _ ⟨v, hv, rfl⟩ hv0
    exact (hB v v).symm ▸ hD.pos i hv fun h ↦ hv0 (by simp [h])
  lie_eq_zero := by
    rintro _ _ ⟨H, hH, rfl⟩ ⟨H', hH', rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, ← LieEquiv.map_lie,
      hD.lie_eq_zero hH hH', map_zero]
  sup_eq_top := by
    rw [← Submodule.map_iSup, ← Submodule.map_sup, hD.sup_eq_top, Submodule.map_top,
      LinearEquiv.range]

/-- For $`p, X \in t` and vectors $`v \in E_i`, $`w \in E_j` of a root-plane decomposition,
$`B([v, p], [w, X])` is $`\alpha_i(p) \alpha_i(X) B(v, w)` when $`i = j` and zero otherwise. -/
theorem apply_lie_lie_of_mem [DecidableEq ι] (hD : IsRootPlaneDecomposition B t α E J)
    (p X : t) {i j : ι} {v w : L} (hv : v ∈ E i) (hw : w ∈ E j) :
    B ⁅v, (p : L)⁆ ⁅w, (X : L)⁆ = if i = j then α i p * α i X * B v w else 0 := by
  split_ifs with hij
  · subst hij
    exact (hD.isRootPlane i).apply_lie_lie p X ⟨v, hv⟩ ⟨w, hw⟩
  · exact (hD.isRootPlane i).apply_lie_lie_eq_zero_of_le_orthogonal (hD.isRootPlane j)
      (hD.le_orthogonal hij) p X ⟨v, hv⟩ ⟨w, hw⟩

/-- Every vector is the sum of a vector of {lean}`t` and one vector of each plane. -/
theorem exists_eq_add_sum [Fintype ι] (hD : IsRootPlaneDecomposition B t α E J) (x : L) :
    ∃ H ∈ t, ∃ a : ∀ i, E i, x = H + ∑ i, (a i : L) := by
  have hx : x ∈ t ⊔ ⨆ i ∈ (univ : Finset ι), E i := by
    simp only [mem_univ, iSup_true, hD.sup_eq_top, Submodule.mem_top]
  obtain ⟨H, hH, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E y).mp hy
  exact ⟨H, hH, a, rfl⟩

/-- *The Kirillov form of a torus point on the root planes.* For an invariant form, $`p \in t`, an
injective reindexing $`f : \kappa \to \iota` of (some of) the planes and $`u_k, v_k \in E_{f k}`,
$`B(p)([\Sigma u_k, \Sigma v_k]) = \Sigma \alpha_{f(k)}(p) B(J_{f(k)} u_k, v_k)`: distinct planes do
not interact, and on $`E_i` the form is $`\alpha_i(p) B(J_i \cdot, \cdot)`
({name}`TauCeti.IsRootPlane.apply_lie`). Take $`f = \operatorname{id}` for all the planes. -/
theorem apply_lie_sum_sum {κ : Type*} [Fintype κ] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) {f : κ → ι} (hf : Function.Injective f) (p : t)
    (u v : ∀ k, E (f k)) :
    B p ⁅∑ k, (u k : L), ∑ k, (v k : L)⁆ = ∑ k, α (f k) p * B (J (f k) (u k)) (v k) := by
  classical
  rw [sum_lie, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hD.isRootPlane (f k)).apply_lie hB, map_sum,
    Finset.sum_eq_single k (fun j _ hjk ↦ hD.apply_eq_zero (hf.ne hjk.symm) (J (f k) (u k)).property
      (v j).property) (by simp)]

/-- *The torus pairs to zero with the root planes in the Kirillov form.* For an invariant form,
{lean}`B p ⁅H, Z⁆ = 0` for $`p, H \in t` and {lean}`Z` in the sum of the root planes: {lean}`H`
moves {lean}`Z` within the planes, which a nonzero root makes orthogonal to {lean}`p`, while a zero
root kills {lean}`Z`. -/
theorem apply_lie_eq_zero_of_mem_iSup [NoZeroDivisors R] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) {H : L} (hH : H ∈ t) {Z : L}
    (hZ : Z ∈ ⨆ i, E i) : B p ⁅H, Z⁆ = 0 := by
  lift H to t using hH
  refine Submodule.iSup_induction E (motive := fun Z ↦ B p ⁅(H : L), Z⁆ = 0) hZ
    (fun i v hv ↦ ?_) (by rw [lie_zero, map_zero])
    fun Z Z' hZ hZ' ↦ by rw [lie_add, map_add, hZ, hZ', add_zero]
  lift v to E i using hv
  rw [(hD.isRootPlane i).lie_apply H v, map_smul]
  rcases eq_or_ne (α i) 0 with hα | hα
  · rw [hα, LinearMap.zero_apply, zero_smul]
  · rw [(hD.isRootPlane i).apply_eq_zero_of_forall_lie_eq_zero hB hα
      (fun H' ↦ hD.lie_eq_zero H'.property p.property), smul_zero]

/-- *A separating invariant form stays separating on {lean}`t`.* In a root-plane decomposition with
nonzero roots for a separating invariant form {lean}`B`, every nonzero $`v \in t` pairs nontrivially
with some element of {lean}`t`: the root planes are orthogonal to {lean}`t`
({name}`TauCeti.IsRootPlane.apply_eq_zero_of_forall_lie_eq_zero`), so {lean}`t` carries all of
{lean}`B v`. -/
theorem exists_mem_apply_ne_zero [NoZeroDivisors R] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) {v : L} (hv : v ∈ t)
    (hv0 : v ≠ 0) : ∃ H ∈ t, B v H ≠ 0 := by
  by_contra! h
  -- `B v` vanishes on `t` and on every plane, hence on `t ⊔ ⨆ i, E i = L`.
  have hle : t ⊔ ⨆ i, E i ≤ LinearMap.ker (B v) :=
    sup_le (fun H hH ↦ LinearMap.mem_ker.2 (h H hH)) <| iSup_le fun i w hw ↦
      LinearMap.mem_ker.2 <| (hD.isRootPlane i).apply_eq_zero_of_forall_lie_eq_zero hB (hα i)
        (fun H' ↦ hD.lie_eq_zero H'.property hv) ⟨w, hw⟩
  exact hv0 (hsep v fun w ↦ LinearMap.mem_ker.1 (hle (hD.sup_eq_top ▸ Submodule.mem_top)))

/-- *The root planes are a complement of {lean}`t`.* In a root-plane decomposition with nonzero
roots for an invariant form, $`L = t \oplus \bigsqcup_i E_i`. A vector $`x = \Sigma v_i` of
{lean}`t` lying in the sum of the planes is orthogonal to every plane
({name}`TauCeti.IsRootPlane.apply_eq_zero_of_forall_lie_eq_zero`), so $`B(v_j, v_j) = B(x, v_j) = 0`
by orthogonality of distinct planes, and positivity gives $`v_j = 0`. -/
theorem isCompl_iSup [NoZeroDivisors R] [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hα : ∀ i, α i ≠ 0) : IsCompl t (⨆ i, E i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Submodule.disjoint_def.mpr fun x hxt hxE ↦ ?_, codisjoint_iff.mpr hD.sup_eq_top⟩
  have hxE' : x ∈ ⨆ i ∈ (univ : Finset ι), E i := by simpa only [mem_univ, iSup_true] using hxE
  obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E x).mp hxE'
  refine Finset.sum_eq_zero fun j _ ↦ hD.eq_zero_of_apply_self_eq_zero (v j).property ?_
  have hj := (hD.isRootPlane j).apply_eq_zero_of_forall_lie_eq_zero hB (hα j)
    (fun H ↦ hD.lie_eq_zero H.property hxt) (v j)
  rwa [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ hD.apply_eq_zero hij (v i).property (v j).property) (by simp)] at hj

/-- Pairing a finite sum of root-plane components with a vector $`b \in E_j` under the
height Hessian picks out the {lean}`j`-th component, with factor $`-\alpha_j(p) \alpha_j(X)`. -/
theorem heightHessian_add_sum_apply (hD : IsRootPlaneDecomposition B t α E J) (p X : t)
    {H : L} (hH : H ∈ t) {s : Finset ι} (a : ∀ i, E i) {j : ι} (hj : j ∈ s) (b : E j) :
    B.heightHessian p X (H + ∑ i ∈ s, (a i : L)) b = -(α j p * α j X * B (a j) b) := by
  simp [hD.lie_eq_zero hH p.property,
    Finset.sum_eq_single_of_mem j hj (fun i _ hij ↦
      (hD.isRootPlane i).apply_lie_lie_eq_zero_of_le_orthogonal (hD.isRootPlane j)
        (hD.le_orthogonal hij) p X (a i) b),
    (hD.isRootPlane j).apply_lie_lie p X (a j) b]

/-- *The Hessian of a height in a root-plane decomposition is diagonal.* For $`p, X \in t`,
vectors $`H, H'` of {lean}`t` and $`a, b` with one vector in each plane $`E_i`, $`i \in s`,
$`h_{p,X}(H + \Sigma a_i, H' + \Sigma b_i) = -\Sigma \alpha_i(p) \alpha_i(X) B(a_i, b_i)`. -/
theorem heightHessian_add_sum_add_sum (hD : IsRootPlaneDecomposition B t α E J) (p X : t)
    {H H' : L} (hH : H ∈ t) (hH' : H' ∈ t) (s : Finset ι) (a b : ∀ i, E i) :
    B.heightHessian p X (H + ∑ i ∈ s, (a i : L)) (H' + ∑ i ∈ s, (b i : L)) =
      -∑ i ∈ s, α i p * α i X * B (a i) (b i) := by
  have hzero : B.heightHessian p X (H + ∑ i ∈ s, (a i : L)) H' = 0 := by
    rw [LinearMap.BilinForm.heightHessian_apply, hD.lie_eq_zero hH' X.property, map_zero,
      neg_zero]
  rw [map_add, hzero, zero_add, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ hD.heightHessian_add_sum_apply p X hH a hj (b j)

/-- The value of the Hessian quadratic form of a height on $`H + \Sigma a_i` in a root-plane
decomposition:
$`h_{p,X}(H + \Sigma a_i, H + \Sigma a_i) = -\Sigma \alpha_i(p) \alpha_i(X) B(a_i, a_i)`. -/
theorem toQuadraticMap_heightHessian_add_sum (hD : IsRootPlaneDecomposition B t α E J) (p X : t)
    {H : L} (hH : H ∈ t) (s : Finset ι) (a : ∀ i, E i) :
    (B.heightHessian p X).toQuadraticMap (H + ∑ i ∈ s, (a i : L)) =
      -∑ i ∈ s, α i p * α i X * B (a i) (a i) := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, hD.heightHessian_add_sum_add_sum p X hH hH s a a]

/-- *Nondegenerate critical points of a height.* The kernel of the Hessian $`h_{p,X}` is the
centralizer of {lean}`p` exactly when $`\alpha_i(X) \ne 0` on every nonzero plane with
$`\alpha_i(p) \ne 0`. The index type may be infinite and the coefficient ring need only have no zero
divisors. -/
theorem ker_heightHessian_eq_ker_ad_iff [NoZeroDivisors R]
    (hD : IsRootPlaneDecomposition B t α E J) (p X : t) :
    LinearMap.ker (B.heightHessian p X) = LinearMap.ker (LieAlgebra.ad R L p) ↔
      ∀ i, E i ≠ ⊥ → α i p ≠ 0 → α i X ≠ 0 := by
  classical
  constructor
  · intro h i hi hp hX
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    -- If the root vanishes at X, the entire plane lies in the Hessian kernel.
    have hker : v ∈ LinearMap.ker (B.heightHessian p X) := by
      rw [LinearMap.mem_ker]
      ext y
      have hy : y ∈ t ⊔ ⨆ j, E j := hD.sup_eq_top.ge Submodule.mem_top
      obtain ⟨H, hH, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      rw [LinearMap.BilinForm.heightHessian_apply, add_lie, hD.lie_eq_zero hH X.property,
        zero_add, LinearMap.zero_apply, neg_eq_zero]
      refine Submodule.iSup_induction E (motive := fun z ↦ B ⁅v, (p : L)⁆ ⁅z, (X : L)⁆ = 0)
        hw (fun j z hz ↦ ?_) (by simp) fun _ _ h₁ h₂ ↦ by simp [add_lie, h₁, h₂]
      simp [hD.apply_lie_lie_of_mem p X hv hz, hX]
    rw [h, LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero] at hker
    have hval := (hD.isRootPlane i).apply_lie_lie_self p ⟨v, hv⟩ ⟨v, hv⟩
    rw [hker, map_zero] at hval
    exact mul_ne_zero (pow_ne_zero _ hp) (hD.pos i hv hv0).ne' hval.symm
  · intro hX
    refine le_antisymm (fun x hx ↦ ?_) LinearMap.BilinForm.ker_ad_le_ker_heightHessian
    have hx' : x ∈ t ⊔ ⨆ i, E i := hD.sup_eq_top.ge Submodule.mem_top
    obtain ⟨H, hH, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hv
    obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E v).mp hs
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, lie_add, lie_sum, hD.lie_eq_zero p.property hH,
      zero_add]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [(hD.isRootPlane i).lie_apply]
    by_cases hp : α i p = 0
    · rw [hp, zero_smul]
    by_cases ha : a i = 0
    · simp [ha]
    -- Pair with the i-th component to isolate its diagonal term.
    have hne : (a i : L) ≠ 0 := fun h ↦ ha (Subtype.ext h)
    have hE : E i ≠ ⊥ := fun h ↦ hne ((Submodule.mem_bot R).mp (h.le (a i).property))
    have hval := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (a i : L)
    rw [hD.heightHessian_add_sum_apply p X hH a hi, LinearMap.zero_apply, neg_eq_zero] at hval
    exact (mul_ne_zero (mul_ne_zero hp (hX i hE hp)) (hD.pos i (a i).property hne).ne' hval).elim

/-- In a root-plane decomposition, {lean}`B` detects brackets with an element of {lean}`t` even when
the form is degenerate. -/
theorem apply_lie_eq_zero_iff [NoZeroDivisors R] (hD : IsRootPlaneDecomposition B t α E J)
    (p : t) (ξ : L) : B ⁅(p : L), ξ⁆ = 0 ↔ ⁅(p : L), ξ⁆ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  -- At X = p the root condition is automatic, so the Hessian kernel is the centralizer of p.
  have hker := (hD.ker_heightHessian_eq_ker_ad_iff p p).mpr (fun _ _ ↦ id)
  rw [← LieAlgebra.ad_apply R, ← LinearMap.mem_ker, ← hker, LinearMap.mem_ker]
  ext y
  rw [LinearMap.BilinForm.heightHessian_apply, ← lie_skew ξ (p : L), map_neg, h]
  simp

/-- A covector vanishing on {lean}`t` and on the sum of the root planes is zero. -/
theorem eq_zero_of_mem_dualAnnihilator (hD : IsRootPlaneDecomposition B t α E J)
    {ν : Dual R L} (ht : ν ∈ t.dualAnnihilator) (hE : ν ∈ (⨆ i, E i).dualAnnihilator) :
    ν = 0 := by
  have hmem : ν ∈ t.dualAnnihilator ⊓ (⨆ i, E i).dualAnnihilator := ⟨ht, hE⟩
  rwa [← Submodule.dualAnnihilator_sup_eq, hD.sup_eq_top, Submodule.dualAnnihilator_top,
    Submodule.mem_bot] at hmem

/-- *The covectors of {lean}`t` vanish on the planes of nonzero roots.* In a root-plane
decomposition, for an invariant form {lean}`B` and a set {lean}`s` of indices whose roots are
nonzero, the covector {lean}`B p` of every point $`p \in t` vanishes on $`\bigsqcup_{i \in s} E_i`.
-/
theorem apply_mem_dualAnnihilator_biSup [NoZeroDivisors R]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) {s : Set ι}
    (hs : ∀ i ∈ s, α i ≠ 0) (p : t) : B p ∈ (⨆ i ∈ s, E i).dualAnnihilator := by
  refine (Submodule.mem_dualAnnihilator _).2 fun w hw ↦ LinearMap.mem_ker.1 <|
    (iSup₂_le fun i hi v hv ↦ ?_ : (⨆ i ∈ s, E i) ≤ LinearMap.ker (B p)) hw
  exact LinearMap.mem_ker.2 <| (hD.isRootPlane i).apply_eq_zero_of_forall_lie_eq_zero hB (hs i hi)
    (fun H' ↦ hD.lie_eq_zero H'.property p.property) ⟨v, hv⟩

/-- *The covectors of {lean}`t` vanish on the root planes.* In a root-plane decomposition
$`L = t + \Sigma E_i` with nonzero roots, for an invariant form {lean}`B`, the covector {lean}`B p`
of every point $`p \in t` vanishes on the sum of the root planes. -/
theorem apply_mem_dualAnnihilator [NoZeroDivisors R] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hα : ∀ i, α i ≠ 0) (p : t) : B p ∈ (⨆ i, E i).dualAnnihilator := by
  simpa only [Set.mem_univ, iSup_true] using
    hD.apply_mem_dualAnnihilator_biSup hB (s := Set.univ) (fun i _ ↦ hα i) p

end IsRootPlaneDecomposition

/-! ### Covectors vanishing on the root planes -/

namespace IsRootPlaneDecomposition

variable {K L : Type*} [Field K] [PartialOrder K] [LieRing L] [LieAlgebra K L] {ι : Type*}
  {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t} {E : ι → Submodule K L}
  {J : ∀ i, Module.End K (E i)}

/-- *Covectors vanishing on the root planes.* In a root-plane decomposition $`L = t + \Sigma E_i` of
a finite-dimensional Lie algebra with nonzero roots, for a separating invariant form {lean}`B`,
every covector vanishing on the sum of the root planes is the covector $`B(p)` of a point
$`p \in t`.
-/
theorem exists_eq_of_mem_dualAnnihilator [Finite ι] [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) (hsep : B.SeparatingLeft)
    (hα : ∀ i, α i ≠ 0) {ν : Dual K L} (hν : ν ∈ (⨆ i, E i).dualAnnihilator) :
    ∃ p : t, ν = B p := by
  have := Fintype.ofFinite ι
  -- `B` is injective since it is separating, hence onto `L*` by counting dimensions.
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep)
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj ν
  obtain ⟨p, hp, a, rfl⟩ := hD.exists_eq_add_sum w
  -- Pairing with `a j`, only the `j`-th summand survives, so `B (a j) (a j) = 0` and `a j = 0`.
  have ha (j : ι) : (a j : L) = 0 := by
    refine hD.eq_zero_of_apply_self_eq_zero (a j).property ?_
    have h0 : B (p + ∑ i, (a i : L)) (a j) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hν _ (Submodule.mem_iSup_of_mem j (a j).property)
    have hp0 : B p (a j) = 0 := (hD.isRootPlane j).apply_eq_zero_of_forall_lie_eq_zero hB (hα j)
      (fun H' ↦ hD.lie_eq_zero H'.property hp) (a j)
    simpa [hp0, Finset.sum_eq_single j (fun i _ hij ↦
      hD.apply_eq_zero hij (a i).property (a j).property)] using h0
  exact ⟨⟨p, hp⟩, by simp [ha]⟩

/-- *The covectors vanishing on the root planes are the covectors of {lean}`t`.* In a root-plane
decomposition $`L = t + \Sigma E_i` of a finite-dimensional Lie algebra with nonzero roots, for a
separating invariant form {lean}`B`, a covector vanishes on the sum of the root planes exactly when
it is the covector $`B(p)` of a point $`p \in t`. -/
theorem mem_dualAnnihilator_iff [Finite ι] [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) (hsep : B.SeparatingLeft)
    (hα : ∀ i, α i ≠ 0) {ν : Dual K L} :
    ν ∈ (⨆ i, E i).dualAnnihilator ↔ ∃ p : t, ν = B p :=
  ⟨hD.exists_eq_of_mem_dualAnnihilator hB hsep hα, by
    rintro ⟨p, rfl⟩
    exact hD.apply_mem_dualAnnihilator hB hα p⟩

end IsRootPlaneDecomposition

/-! ### The planes moved by a torus point -/

namespace IsRootPlaneDecomposition

variable {K L : Type*} [Field K] [PartialOrder K] [LieRing L] [LieAlgebra K L] {ι : Type*}
  {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t} {E : ι → Submodule K L}
  {J : ∀ i, Module.End K (E i)}

/-- *The image of $`\operatorname{ad}(p)` is the sum of the planes of the roots not vanishing at
{lean}`p`.* In a root-plane decomposition, $`[p, L] = \bigsqcup \{E_i \mid \alpha_i(p) \ne 0\}` for
$`p \in t`: the bracket with {lean}`p` kills {lean}`t` and acts on $`E_i` by $`\alpha_i(p) J_i`, and
$`J_i` is invertible. -/
theorem range_ad_eq_biSup (hD : IsRootPlaneDecomposition B t α E J) (p : t) :
    LinearMap.range (LieAlgebra.ad K L p) = ⨆ i ∈ {i | α i p ≠ 0}, E i := by
  refine le_antisymm ?_ (iSup₂_le fun i hi v hv ↦ LinearMap.mem_range.2 ?_)
  · rw [← Submodule.map_top, ← hD.sup_eq_top, Submodule.map_le_iff_le_comap]
    refine sup_le (fun H hH ↦ ?_) (iSup_le fun i v hv ↦ ?_)
    · rw [Submodule.mem_comap, LieAlgebra.ad_apply, hD.lie_eq_zero p.property hH]
      exact Submodule.zero_mem _
    rw [Submodule.mem_comap, LieAlgebra.ad_apply, (hD.isRootPlane i).lie_apply p ⟨v, hv⟩]
    by_cases hi : α i p = 0
    · rw [hi, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.smul_mem _ _ (J i ⟨v, hv⟩).property))
  · -- `v = ⁅p, -α_i(p)⁻¹ J_i v⁆`, since `J_i² = -1`.
    refine ⟨-(α i p)⁻¹ • (J i ⟨v, hv⟩ : L), ?_⟩
    simp [lie_smul, (hD.isRootPlane i).lie_apply, (hD.isRootPlane i).apply_apply, smul_smul,
      inv_mul_cancel₀ hi]

/-- A covector is fixed infinitesimally by {lean}`p` exactly when it vanishes on the planes moved
by {lean}`p`. -/
theorem lie_eq_zero_iff_mem_dualAnnihilator_biSup (hD : IsRootPlaneDecomposition B t α E J)
    (p : t) (ν : Dual K L) :
    ⁅(p : L), ν⁆ = 0 ↔ ν ∈ (⨆ i ∈ {i | α i p ≠ 0}, E i).dualAnnihilator := by
  rw [← hD.range_ad_eq_biSup, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
  simp [Module.Dual.lie_apply]

/-- The covectors fixed infinitesimally by a regular element of {lean}`t` are precisely those
vanishing on the sum of the root planes. -/
theorem lie_eq_zero_iff_mem_dualAnnihilator_iSup (hD : IsRootPlaneDecomposition B t α E J)
    {p : t} (hp : ∀ i, E i ≠ ⊥ → α i p ≠ 0) (ν : Dual K L) :
    ⁅(p : L), ν⁆ = 0 ↔ ν ∈ (⨆ i, E i).dualAnnihilator := by
  rw [hD.lie_eq_zero_iff_mem_dualAnnihilator_biSup]
  have heq : (⨆ i ∈ {i | α i p ≠ 0}, E i) = ⨆ i, E i := by
    refine le_antisymm (iSup₂_le fun i _ ↦ le_iSup E i) (iSup_le fun i ↦ ?_)
    by_cases hi : E i = ⊥
    · exact hi.le.trans bot_le
    exact le_biSup E (hp i hi)
  rw [heq]

/-- If {lean}`p` fixes a covector {lean}`ν` and $`\alpha_i(p) \ne 0` on every nonzero plane, then
the only infinitesimal orbit direction {lean}`⁅ξ, ν⁆` fixed by {lean}`p` is zero. -/
theorem lie_lie_dual_eq_zero_iff (hD : IsRootPlaneDecomposition B t α E J)
    {p : t} (hp : ∀ i, E i ≠ ⊥ → α i p ≠ 0) {ν : Dual K L} (hν : ⁅(p : L), ν⁆ = 0)
    (ξ : L) : ⁅(p : L), ⁅ξ, ν⁆⁆ = 0 ↔ ⁅ξ, ν⁆ = 0 := by
  rw [hD.lie_eq_zero_iff_mem_dualAnnihilator_iSup hp] at hν ⊢
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ Submodule.zero_mem _⟩
  have ht : ⁅ξ, ν⁆ ∈ t.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).mpr fun H hH ↦ ?_
    have hfix : ⁅H, ν⁆ = 0 :=
      (hD.lie_eq_zero_iff_mem_dualAnnihilator_biSup ⟨H, hH⟩ ν).mpr
        (Submodule.dualAnnihilator_anti (iSup₂_le fun i _ ↦ le_iSup E i) hν)
    rw [Module.Dual.lie_apply, ← lie_skew, map_neg, ← Module.Dual.lie_apply, hfix]
    simp
  exact hD.eq_zero_of_mem_dualAnnihilator ht h

end IsRootPlaneDecomposition

/-! ### The indices of inertia -/

namespace IsRootPlaneDecomposition

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {ι : Type*} [Fintype ι] {B : LinearMap.BilinForm K L} {t : Submodule K L}
  {α : ι → Dual K t} {E : ι → Submodule K L} {J : ∀ i, Module.End K (E i)}

omit [Fintype ι] in
/-- The Hessian $`h_{p,X}` is negative definite on the planes $`E_i` with
$`\alpha_i(p) \alpha_i(X) > 0`. -/
theorem toQuadraticMap_heightHessian_neg (hD : IsRootPlaneDecomposition B t α E J)
    (p X : t) {s : Finset ι} (hs : ∀ i ∈ s, 0 < α i p * α i X) {x : L} (hx : x ∈ ⨆ i ∈ s, E i)
    (hx0 : x ≠ 0) : (B.heightHessian p X).toQuadraticMap x < 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E x).mp hx
  have hQ := hD.toQuadraticMap_heightHessian_add_sum p X t.zero_mem s a
  rw [zero_add] at hQ
  rw [hQ, neg_lt_zero]
  obtain ⟨i, hi, hai⟩ : ∃ i ∈ s, (a i : L) ≠ 0 := by
    by_contra! h
    exact hx0 (Finset.sum_eq_zero h)
  exact Finset.sum_pos' (fun j hj ↦ mul_nonneg (hs j hj).le (hD.apply_self_nonneg (a j).property))
    ⟨i, hi, mul_pos (hs i hi) (hD.pos i (a i).property hai)⟩

omit [Fintype ι] in
/-- The Hessian $`h_{p,X}` is nonnegative on {lean}`t` and the planes $`E_i` with
$`\alpha_i(p) \alpha_i(X) \le 0`. -/
private theorem toQuadraticMap_heightHessian_nonneg (hD : IsRootPlaneDecomposition B t α E J)
    (p X : t) {s : Finset ι} (hs : ∀ i ∈ s, α i p * α i X ≤ 0) {x : L}
    (hx : x ∈ t ⊔ ⨆ i ∈ s, E i) : 0 ≤ (B.heightHessian p X).toQuadraticMap x := by
  obtain ⟨H, hH, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E y).mp hy
  rw [hD.toQuadraticMap_heightHessian_add_sum p X hH, neg_nonneg]
  exact Finset.sum_nonpos fun i hi ↦
    mul_nonpos_of_nonpos_of_nonneg (hs i hi) (hD.apply_self_nonneg (a i).property)

omit [Fintype ι] in
/-- *Sylvester's law of inertia for a root-plane decomposition.* Let {lean}`s` be a set of planes.
If the Hessian $`h_{p,X}` is negative on $`E_i` for $`i \in s` and nonnegative on the other planes,
its negative index is $`\Sigma_{i \in s} \dim E_i`. -/
private theorem sigNeg_toQuadraticMap_heightHessian_of_forall [Finite ι] [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (p X : t) (s : Finset ι)
    (hs : ∀ i ∈ s, 0 < α i p * α i X) (hsc : ∀ i ∉ s, α i p * α i X ≤ 0) :
    sigNeg (B.heightHessian p X).toQuadraticMap = ∑ i ∈ s, finrank K (E i) := by
  classical
  have := Fintype.ofFinite ι
  set Q := (B.heightHessian p X).toQuadraticMap
  set A := ⨆ i ∈ s, E i
  set W := t ⊔ ⨆ i ∈ sᶜ, E i
  have hA : ((-Q).restrict A).PosDef := fun x hx0 ↦ by
    rw [QuadraticMap.restrict_apply, neg_apply, neg_pos]
    exact hD.toQuadraticMap_heightHessian_neg p X hs x.property fun h ↦ hx0 (Subtype.ext h)
  have hW : ∀ x ∈ W, 0 ≤ Q x := fun x hx ↦
    hD.toQuadraticMap_heightHessian_nonneg p X (fun i hi ↦ hsc i (Finset.mem_compl.mp hi)) hx
  -- The two subspaces span `L`.
  have hsup : A ⊔ W = ⊤ := by
    refine eq_top_iff.mpr (hD.sup_eq_top.symm.le.trans (sup_le ?_ (iSup_le fun i ↦ ?_)))
    · exact le_sup_of_le_right le_sup_left
    · by_cases hi : i ∈ s
      · exact le_sup_of_le_left (le_biSup E hi)
      · exact le_sup_of_le_right (le_sup_of_le_right (le_biSup E (Finset.mem_compl.mpr hi)))
  -- They are complementary, since `Q` is negative on nonzero vectors of `A` and nonnegative on `W`.
  have hAW : IsCompl A W := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxA hxW ↦ ?_, codisjoint_iff.mpr hsup⟩
    by_contra hx0
    exact (hD.toQuadraticMap_heightHessian_neg p X hs hxA hx0).not_ge (hW x hxW)
  exact (QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAW hA hW).trans
    (finrank_biSup_eq_sum_finrank_of_iSupIndep hD.iSupIndep s)

/-- *The Morse index of a height at a torus point.* In a root-plane decomposition, the negative
index of the Hessian $`h_{p,X}` of the height $`f_X` at $`p \in t`, for $`X \in t`, is the sum of
the dimensions of the planes with $`\alpha_i(p) \alpha_i(X) > 0`. -/
theorem sigNeg_toQuadraticMap_heightHessian [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (p X : t) :
    sigNeg (B.heightHessian p X).toQuadraticMap =
      ∑ i with 0 < α i p * α i X, finrank K (E i) :=
  hD.sigNeg_toQuadraticMap_heightHessian_of_forall p X _ (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    fun i hi ↦ not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- *The positive index of the Hessian of a height at a torus point.* In a root-plane decomposition,
the positive index of the Hessian $`h_{p,X}` at $`p \in t`, for $`X \in t`, is the sum of the
dimensions of the planes with $`\alpha_i(p) \alpha_i(X) < 0`. -/
theorem sigPos_toQuadraticMap_heightHessian [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (p X : t) :
    sigPos (B.heightHessian p X).toQuadraticMap =
      ∑ i with α i p * α i X < 0, finrank K (E i) := by
  -- The Hessian of `f_(-X)` is the negative of that of `f_X`.
  have hneg : (B.heightHessian p (-X : t)).toQuadraticMap =
      -(B.heightHessian p X).toQuadraticMap := by
    rw [Submodule.coe_neg, LinearMap.BilinForm.heightHessian_neg_right,
      LinearMap.BilinMap.toQuadraticMap_neg]
  rw [← sigNeg_neg, ← hneg, hD.sigNeg_toQuadraticMap_heightHessian]
  simp only [map_neg, mul_neg, Left.neg_pos_iff]

/-- *The Morse index of a height at a torus point, for planes of dimension two.* In a root-plane
decomposition whose planes have dimension two, as for a compact Lie algebra, the Morse index of the
height $`f_X` at $`p \in t` is $`2 \#\{i \mid \alpha_i(p) \alpha_i(X) > 0\}`. -/
theorem sigNeg_toQuadraticMap_heightHessian_eq_two_mul_card [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (hE : ∀ i, finrank K (E i) = 2) (p X : t) :
    sigNeg (B.heightHessian p X).toQuadraticMap = 2 * #{i | 0 < α i p * α i X} := by
  rw [hD.sigNeg_toQuadraticMap_heightHessian, Finset.sum_congr rfl fun i _ ↦ hE i,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- *The positive index of the Hessian of a height, for planes of dimension two.* -/
theorem sigPos_toQuadraticMap_heightHessian_eq_two_mul_card [FiniteDimensional K L]
    (hD : IsRootPlaneDecomposition B t α E J) (hE : ∀ i, finrank K (E i) = 2) (p X : t) :
    sigPos (B.heightHessian p X).toQuadraticMap = 2 * #{i | α i p * α i X < 0} := by
  rw [hD.sigPos_toQuadraticMap_heightHessian, Finset.sum_congr rfl fun i _ ↦ hE i,
    Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- *The Kirillov form of a torus point is nondegenerate on the planes of its nonvanishing roots.*
For an invariant form, a set {lean}`s` of indices and $`p \in t` with $`\alpha_i(p) \ne 0` for every
$`i \in s`, an element {lean}`Z` of $`\bigsqcup_{i \in s} E_i` with $`B(p)([Z, Z']) = 0` for every
$`Z'` there is zero: pairing $`Z = \Sigma u_i` with $`\Sigma \alpha_i(p) J_i u_i` gives
$`\Sigma \alpha_i(p)^2 B(u_i, u_i)`, positive unless $`Z = 0`. -/
theorem eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup [Finite ι]
    (hD : IsRootPlaneDecomposition B t α E J) (hB : B.lieInvariant L) {s : Set ι} {p : t}
    (hp : ∀ i ∈ s, α i p ≠ 0) {Z : L} (hZ : Z ∈ ⨆ i ∈ s, E i)
    (h : ∀ Z' ∈ ⨆ i ∈ s, E i, B p ⁅Z, Z'⁆ = 0) : Z = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ)
    (fun i ↦ ⨆ (_ : i ∈ s), E i) Z).1 (by simpa only [Finset.mem_univ, iSup_true] using hZ)
  -- Read the components in the planes `E_i`; those with `i ∉ s` vanish.
  let w : ∀ i, E i := fun i ↦
    ⟨u i, (show (⨆ (_ : i ∈ s), E i) ≤ E i from iSup_le fun _ ↦ le_rfl) (u i).property⟩
  have hw (i : ι) (hi : i ∉ s) : w i = 0 :=
    Subtype.ext ((Submodule.mem_bot K).1
      ((show (⨆ (_ : i ∈ s), E i) = ⊥ from iSup_neg hi).le (u i).property))
  let v : ∀ i, E i := fun i ↦ α i p • J i (w i)
  have hv (i : ι) : (v i : L) ∈ ⨆ i ∈ s, E i := by
    by_cases hi : i ∈ s
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (v i).property)
    · simp [v, hw i hi]
  have hval := h (∑ i, (v i : L)) (Submodule.sum_mem _ fun i _ ↦ hv i)
  -- `w i` is `u i` read in `E i`, so the two sums agree by definition.
  rw [show ∑ i, ((u i : _) : L) = ∑ i, (w i : L) from rfl,
    hD.apply_lie_sum_sum hB Function.injective_id] at hval
  simp only [id_eq, v, SetLike.val_smul, map_smul, smul_eq_mul, (hD.isRootPlane _).apply_map_map,
    ← mul_assoc, ← pow_two] at hval
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (hD.apply_self_nonneg (w i).property)] at hval
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases his : i ∈ s
  · exact hD.eq_zero_of_apply_self_eq_zero (w i).property <|
      (mul_eq_zero.1 (hval i hi)).resolve_left (pow_ne_zero 2 (hp i his))
  · exact congrArg Subtype.val (hw i his)

omit [Fintype ι] in
/-- *The Kirillov form of a regular torus point is nondegenerate on the root planes.* For an
invariant form and $`p \in t` with $`\alpha_i(p) \ne 0` for every $`i`, an element {lean}`Z` of the
sum of the root planes with $`B(p)([Z, Z']) = 0` for every $`Z'` there is zero. This is
{name}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup` for the
set of all indices. -/
theorem eq_zero_of_forall_apply_lie_eq_zero [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) {p : t} (hp : ∀ i, α i p ≠ 0) {Z : L} (hZ : Z ∈ ⨆ i, E i)
    (h : ∀ Z' ∈ ⨆ i, E i, B p ⁅Z, Z'⁆ = 0) : Z = 0 :=
  hD.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup hB (s := Set.univ) (fun i _ ↦ hp i)
    (by simpa only [Set.mem_univ, iSup_true] using hZ)
    (by simpa only [Set.mem_univ, iSup_true] using h)

end IsRootPlaneDecomposition

end TauCeti
