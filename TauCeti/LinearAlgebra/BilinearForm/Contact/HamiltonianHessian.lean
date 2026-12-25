/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.LeftAdjoint
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hessian of a quadratic Hamiltonian on normal data

Let $`B` be a bilinear form on a space $`V`, and let $`(S, \omega)` be normal data: a
finite-dimensional space $`S` with a nondegenerate bilinear form $`\omega`, and a linear map
$`t : S \to V`. This is the shape of the conformal symplectic normal data of an isotropic
submanifold $`N` of a contact manifold $`(M, \alpha)` at a point $`x`: $`V = T_x M`,
$`B = d\alpha_x`, and $`t` lifts the conformal symplectic normal space $`S`, with its form $`\omega`
induced by $`d\alpha_x`, into the contact hyperplane.

The *normal projection* $`P : V \to S` is the left adjoint of $`t` for the flipped forms,
$`P = \operatorname{leftAdjoint}_{B^{\mathrm{flip}}}(t)` ({name}`LinearMap.BilinForm.leftAdjoint`):
it is determined by

$`\omega(y, P(v)) = B(t(y), v)` for all $`y \in S` and $`v \in V`.

It kills exactly the vectors $`v` with $`B(t(y), v) = 0` for every $`y`. When $`t` lands in the
$`B`-orthogonal of $`T_x N` these include the tangent vectors of $`N`, and for an alternating $`B`
whose kernel is spanned by the Reeb vector they include the Reeb vector. When $`t` pulls $`B` back
to $`\omega`, $`P` is a left inverse of $`t`. For the symplectic normal space $`W^\perp / W` of an
isotropic subspace $`W`, with $`t` given by a section of the quotient map, $`P` restricts to the
quotient map on $`W^\perp` ({forward}`LinearMap.BilinForm.leftAdjoint_flip_apply_eq_mk`).

For an endomorphism $`K` of $`S`, the *Hamiltonian Hessian* of $`K`
({forward}`LinearMap.BilinForm.hamiltonianHessian`) is the bilinear form

$`H(v, w) = -\omega(K(P(v)), P(w))` on $`V`.

When $`\omega` is alternating and $`K` is infinitesimally symplectic, that is skew-adjoint for
$`\omega`, the Hamiltonian Hessian is symmetric
({forward}`LinearMap.BilinForm.isSymm_hamiltonianHessian`), so it is the polarization of the
quadratic Hamiltonian $`v \mapsto -\tfrac{1}{2}\,\omega(K(P(v)), P(v))`. It vanishes as soon as one
argument is killed by $`P` ({forward}`LinearMap.BilinForm.hamiltonianHessian_apply_eq_zero_of_left`,
{forward}`LinearMap.BilinForm.hamiltonianHessian_apply_eq_zero_of_right`). Its defining property is
that the composite $`t \circ K \circ P` represents $`-H` through $`B`:

$`B(t(K(P(v))), w) = -H(v, w)` for all $`v` and $`w`

({forward}`LinearMap.BilinForm.apply_apply_eq_neg_hamiltonianHessian`). The linearization $`L` of a
contact Hamiltonian vector field at a second-order zero $`x` of its Hamiltonian lies in the contact
hyperplane and is determined there by $`d\alpha_x(L(v), w) = -\operatorname{Hess}(v, w)` for $`w` in
the contact hyperplane
({name (scope := "TauCeti.Geometry.Contact.Hamiltonian.Linearization")}`TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`,
in the namespace
{name (scope := "TauCeti.Geometry.Contact.Basic")}`TauCeti.SmoothForm.IsContactForm`). So a
Hamiltonian with Hessian $`H` at $`x` has linearization $`t \circ K \circ P`, which kills the
vectors killed by $`P` and acts on the normal data by $`K`, since $`P \circ t` is the identity. This
is the infinitesimal statement behind the correcting flow of the isotropic neighbourhood theorem,
which realizes a prescribed path of conformal symplectic normal maps by a contact Hamiltonian flow.

## Main definitions

* {forward}`LinearMap.BilinForm.hamiltonianHessian`: the form $`-\omega (K (P \cdot)) (P \cdot)`.

## Main results

* {forward}`LinearMap.BilinForm.leftAdjoint_flip_apply_eq_mk`: for the symplectic normal space,
  the normal projection is the quotient map on the orthogonal.
* {forward}`LinearMap.BilinForm.isSymm_hamiltonianHessian`: the Hamiltonian Hessian of an
  infinitesimally symplectic map is symmetric.
* {forward}`LinearMap.BilinForm.apply_apply_eq_neg_hamiltonianHessian`: $`t \circ K \circ P`
  represents $`-H` through $`B`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, _Neighborhood classification of isotropic embeddings_, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

namespace LinearMap.BilinForm

variable {𝕜 V S : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup S] [Module 𝕜 S]
  [FiniteDimensional 𝕜 S] {B : LinearMap.BilinForm 𝕜 V} {ω : LinearMap.BilinForm 𝕜 S}
  {t : S →ₗ[𝕜] V} {hω : ω.Nondegenerate}

/-! ### The normal projection on the symplectic normal space -/

/-- *The normal projection on the symplectic normal space.* Let {lean}`D` be a subspace of {lean}`V`
on which {lean}`B` restricts to a reflexive form, let $`W \subseteq D` and let {lean}`l` be a
section of the quotient map from the orthogonal $`W^\perp` of {lean}`W` in {lean}`D` onto the
symplectic normal space $`W^\perp / (W \cap W^\perp)`. For the normal data given by {lean}`l`, with
the form induced by {lean}`B` on the symplectic normal space, the normal projection
{name}`LinearMap.BilinForm.leftAdjoint` for {lean}`B.flip` restricts to the quotient map on
$`W^\perp`. -/
theorem leftAdjoint_flip_apply_eq_mk [FiniteDimensional 𝕜 V] {D : Submodule 𝕜 V}
    {W : Submodule 𝕜 D}
    (hB : (B.domRestrict₁₂ D D).IsRefl)
    (l : SymplecticNormal (B.domRestrict₁₂ D D) W →ₗ[𝕜] W.orthogonalBilin (B.domRestrict₁₂ D D))
    (hl : ∀ y, Submodule.Quotient.mk (l y) = y) (hω : (hB.symplecticNormalForm W).Nondegenerate)
    (u : W.orthogonalBilin (B.domRestrict₁₂ D D)) :
    B.flip.leftAdjoint (D.subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l)
      (Nondegenerate.flip hω) (u : D) = Submodule.Quotient.mk u := by
  refine ((eq_leftAdjoint_iff _ _ _).2 fun y ↦ ?_).symm
  conv_lhs => rw [flip_apply, ← hl y, IsRefl.symplecticNormalForm_mk]
  simp [LinearMap.domRestrict₁₂_apply]

/-! ### The Hamiltonian Hessian -/

variable (B t) in
/-- The *Hamiltonian Hessian* of an endomorphism {lean}`K` of the normal data: the bilinear form
$`v, w \mapsto -\omega(K(P(v)), P(w))` on {lean}`V`, for the normal projection
$`P = \operatorname{leftAdjoint}_{B^{\mathrm{flip}}}(t)`, determined by
$`\omega(y, P(v)) = B(t(y), v)`. When {lean}`K` is skew-adjoint for an alternating {lean}`ω` it is
symmetric ({forward}`LinearMap.BilinForm.isSymm_hamiltonianHessian`), and then it is the
polarization, hence the Hessian, of the quadratic Hamiltonian
$`v \mapsto -\tfrac{1}{2}\,\omega(K(P(v)), P(v))`. -/
def hamiltonianHessian (hω : ω.Nondegenerate) (K : Module.End 𝕜 S) : LinearMap.BilinForm 𝕜 V :=
  -ω.compl₁₂ (K ∘ₗ B.flip.leftAdjoint t hω.flip) (B.flip.leftAdjoint t hω.flip)

@[simp]
theorem hamiltonianHessian_apply (K : Module.End 𝕜 S) (v w : V) :
    B.hamiltonianHessian t hω K v w =
      -ω (K (B.flip.leftAdjoint t hω.flip v)) (B.flip.leftAdjoint t hω.flip w) :=
  (rfl)

/-- *The Hamiltonian Hessian is represented by $`t \circ K \circ P`*:
$`B(t(K(P(v))), w) = -H(v, w)`.
-/
theorem apply_apply_eq_neg_hamiltonianHessian (K : Module.End 𝕜 S) (v w : V) :
    B (t (K (B.flip.leftAdjoint t hω.flip v))) w = -B.hamiltonianHessian t hω K v w := by
  rw [hamiltonianHessian_apply, neg_neg]
  exact (apply_leftAdjoint (B := B.flip) (t := t) hω.flip w _).symm

/-- The Hamiltonian Hessian vanishes when its first argument is killed by the normal projection. -/
theorem hamiltonianHessian_apply_eq_zero_of_left (K : Module.End 𝕜 S) {v : V}
    (hv : B.flip.leftAdjoint t hω.flip v = 0) (w : V) :
    B.hamiltonianHessian t hω K v w = 0 := by
  simp [hv]

/-- The Hamiltonian Hessian vanishes when its second argument is killed by the normal projection. -/
theorem hamiltonianHessian_apply_eq_zero_of_right (K : Module.End 𝕜 S) (v : V) {w : V}
    (hw : B.flip.leftAdjoint t hω.flip w = 0) : B.hamiltonianHessian t hω K v w = 0 := by
  simp [hw]

/-- *The Hamiltonian Hessian of an infinitesimally symplectic map is symmetric.* If {lean}`ω` is
alternating and {lean}`K` is skew-adjoint for {lean}`ω`, then $`-\omega (K (P \cdot)) (P \cdot)` is
a symmetric bilinear form. -/
theorem isSymm_hamiltonianHessian (hωa : ω.IsAlt) {K : Module.End 𝕜 S} (hK : ω.IsSkewAdjoint K) :
    (B.hamiltonianHessian t hω K).IsSymm := by
  refine LinearMap.BilinForm.isSymm_iff_flip.2 (LinearMap.ext₂ fun v w ↦ ?_)
  simp only [flip_apply, hamiltonianHessian_apply, neg_inj]
  rw [hK, Pi.neg_apply, map_neg, hωa.neg_eq]

end LinearMap.BilinForm
