/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import TauCeti.Geometry.Symplectic.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard almost complex structure on a product of two circles

For positive periods $`p` and $`q`, the torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` is the quotient of the plane
$`\mathbb{R} \times \mathbb{R}` by the lattice $`p\mathbb{Z} \times q\mathbb{Z}`, and the quotient
map $`(s, t) \mapsto ([s], [t])` is a surjective smooth local diffeomorphism whose differential is
the identity in the real coordinates of the two circles. The standard complex structure
$`(a, b) \mapsto (-b, a)` of the plane is invariant under translations, so it descends to a smooth
almost complex structure on the torus, {forward}`TauCeti.SmoothAlmostComplexStructure.addCircleProd`
applied to $`p` and $`q`. It sends the direction $`\partial_s` of the first circle to the direction
$`\partial_t` of the second, and $`\partial_t` to $`-\partial_s`.

These are the source tori $`(s, t) \mapsto (s, [t, x])` over periodic orbits in a symplectic
suspension $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, which are pseudoholomorphic for the
block almost complex structures sending $`\partial_s` to the suspension vector field.

## Main definitions

* {forward}`TauCeti.SmoothAlmostComplexStructure.addCircleProd` applied to $`p` and $`q`: the almost
  complex structure $`a \partial_s + b \partial_t \mapsto -b \partial_s + a \partial_t` on
  $`\operatorname{AddCircle}(p) \times \operatorname{AddCircle}(q)`.

## Main results

* {forward}`TauCeti.SmoothAlmostComplexStructure.addCircleProd_apply_symm`: its value in the real
  coordinates of the two circles, which determines it.
* {forward}`TauCeti.SmoothAlmostComplexStructure.addCircleProd_apply`: the same formula
  {lean}`fun v : ℝ × ℝ ↦ (-v.2, v.1)` for a tangent vector viewed directly as a pair, in simp-normal
  form.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_prodMap_coe`: the quotient map
  $`\mathbb{R} \times \mathbb{R} \to \operatorname{AddCircle}(p) \times \operatorname{AddCircle}(q)`
  is pseudoholomorphic for the standard structure of the plane.
* {forward}`TauCeti.SmoothAlmostComplexStructure.eq_addCircleProd_iff`: the standard structure is
  the only almost complex structure on the torus for which the quotient map is pseudoholomorphic.
* {forward}`TauCeti.SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_addCircleProd`:
  its complex frames $`(e, J e)` are positive for the product of the positive orientations of the
  two circles.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.2 (almost complex structures and the standard structure of the plane).
-/

public noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- The standard structure of the plane respects the identifications of the quotient map
{lean}`ℝ × ℝ → AddCircle p × AddCircle q`. -/
private theorem product_respects ⦃z z' : ℝ × ℝ⦄ (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) z)
    (v' : TangentSpace 𝓘(ℝ, ℝ × ℝ) z')
    (_ : Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) z =
      Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) z')
    (hvv' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z' v') :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z (product ℝ z v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z' (product ℝ z' v') := by
  -- Both differentials are the identity, so `v = v'` and the claim is `J v = J v'`. The identity
  -- of `ℝ × ℝ` is applied here to tangent vectors, which `ContinuousLinearMap.id_apply` does not
  -- match syntactically; it reduces to them by definition.
  simp only [AddCircle.mfderiv_prodMap_coe] at hvv' ⊢
  exact (product_apply z v).trans
    ((congrArg (fun w : ℝ × ℝ ↦ (-w.2, w.1)) hvv').trans (product_apply z' v').symm)

/-- The standard almost complex structure on the product {lean}`AddCircle p × AddCircle q` of two
circles: in the real coordinates of the circles it sends $`a \partial_s + b \partial_t` to
$`-b \partial_s + a \partial_t`
({forward}`TauCeti.SmoothAlmostComplexStructure.addCircleProd_apply_symm`). It is the descent of the
standard structure $`(a, b) \mapsto (-b, a)` of the plane along $`(s, t) \mapsto ([s], [t])`. -/
def addCircleProd : SmoothAlmostComplexStructure (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) :=
  descend (AddCircle.isLocalDiffeomorph_prodMap_coe p q ∞) (AddCircle.prodMap_coe_surjective p q)
    (product ℝ) (product_respects p q)

/-- In the real coordinates of the two circles, the standard almost complex structure of
{lean}`AddCircle p × AddCircle q` sends $`a \partial_s + b \partial_t` to
$`-b \partial_s + a \partial_t`. -/
-- Not a `simp` lemma: `simp` first erases `Manifold.tangentSpaceProdEquiv` from the left-hand side
-- through `Manifold.tangentSpaceProdEquiv_symm_apply`.
theorem addCircleProd_apply_symm (x : AddCircle p × AddCircle q) (a b : ℝ) :
    addCircleProd p q x ((Manifold.tangentSpaceProdEquiv x).symm (a, b)) =
      (Manifold.tangentSpaceProdEquiv x).symm (-b, a) := by
  obtain ⟨z, rfl⟩ := AddCircle.prodMap_coe_surjective p q x
  have h := descend_apply_mfderiv (AddCircle.isLocalDiffeomorph_prodMap_coe p q ∞)
    (AddCircle.prodMap_coe_surjective p q) (product ℝ) (product_respects p q) z (a, b)
  rw [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply]
  -- Both differentials in `h` are the identity of `ℝ × ℝ`, which reduces to its argument.
  simp only [AddCircle.mfderiv_prodMap_coe] at h
  exact h.trans (product_apply z (a, b))

/-- The standard almost complex structure of {lean}`AddCircle p × AddCircle q` sends a tangent
vector $`v = (a, b)`, written in the real coordinates of the two circles, to $`(-b, a)`. This is the
simp-normal form of {name}`TauCeti.SmoothAlmostComplexStructure.addCircleProd_apply_symm`. -/
@[simp]
theorem addCircleProd_apply (x : AddCircle p × AddCircle q)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    addCircleProd p q x v = (-v.2, v.1) := by
  have h := addCircleProd_apply_symm p q x v.1 v.2
  rw [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply] at h
  -- `h` is the claim for the pair `(v.1, v.2)`, which is `v` by eta.
  exact h

/-- The quotient map {lean}`ℝ × ℝ → AddCircle p × AddCircle q` is pseudoholomorphic, for the
standard structure of the plane and the standard structure of the torus. -/
theorem isPseudoholomorphic_prodMap_coe :
    IsPseudoholomorphic (product ℝ) (addCircleProd p q)
      (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) :=
  isPseudoholomorphic_descend _ _ _ (product_respects p q)

/-- The standard structure is the only almost complex structure on the torus for which the
quotient map {lean}`ℝ × ℝ → AddCircle p × AddCircle q` is pseudoholomorphic. -/
theorem eq_addCircleProd_iff
    (K : SmoothAlmostComplexStructure (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q)) :
    K = addCircleProd p q ↔
      IsPseudoholomorphic (product ℝ) K
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) :=
  eq_descend_iff_isPseudoholomorphic _ _ _ (product_respects p q) K

/-- *The torus is oriented by its complex frames.* Every frame $`(e, J e)` of the standard almost
complex structure of {lean}`AddCircle p × AddCircle q` is positive for the product of the positive
orientations of the two circles: if $`e = (a, b)` in the real coordinates of the circles, then
$`J e = (-b, a)`, and the standard symplectic form $`ds \land dt` of the plane, which induces the
orientation of the standard frame $`((1, 0), (0, 1))`, tames this structure
({name}`Module.Basis.orientation_eq_finTwoProd_of_apply_one_eq`). -/
theorem orientation_eq_orientationAt_of_apply_one_eq_addCircleProd (x : AddCircle p × AddCircle q)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x))
    (hb : b 1 = addCircleProd p q x (b 0)) :
    b.orientation = ((AddCircle.orientation p).prod (AddCircle.orientation q)).orientationAt x := by
  rw [AddCircle.orientationAt_orientation_prod_orientation]
  -- The tangent planes of the torus are `ℝ × ℝ`.
  exact b.orientation_eq_finTwoProd_of_apply_one_eq (hb.trans (addCircleProd_apply p q x _))

end TauCeti.SmoothAlmostComplexStructure
