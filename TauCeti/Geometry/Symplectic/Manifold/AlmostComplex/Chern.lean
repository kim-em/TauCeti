/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.VectorBundle.Complex.ChernCocycle
public import TauCeti.Topology.VectorBundle.Complex.RealStructure
public import TauCeti.Topology.VectorBundle.Complex.LinearPart
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Symplectic.Cayley.Basic
import TauCeti.Geometry.Symplectic.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of a symplectic manifold on spheres and tori

Let $`\sigma` be a fiberwise nondegenerate two-form on a manifold $`M`, for instance a symplectic
form. An almost complex structure $`J` tamed by $`\sigma` makes the tangent bundle a complex vector
bundle $`(TM, J)`, and its clutching number on spheres is the first Chern number $`c_1(TM, J)` on
the second homotopy group $`\pi_2(M, x)` ({name}`TauCeti.clutchingNumberHom`). This file shows that
it does not depend on $`J`, and so defines the first Chern number of $`\sigma` on spheres.

* *Independence of $`J`.* If $`J` and $`K` are both tamed by $`\sigma`, then $`1 - K J` is
  invertible on every tangent space
  ({name}`TauCeti.SmoothTwoForm.Tames.isUnit_one_sub_toEndomorphism_mul`, from the linear
  {name}`TauCeti.SymplecticForm.Tames.isUnit_one_sub_mul`): a vector with $`K(J(v)) = v` has
  $`K(v) = -J(v)`, and $`\sigma(v, K v) = -\sigma(v, J v)` cannot be positive together with
  $`\sigma(v, J v)` unless $`v = 0`
  ({forward}`TauCeti.SmoothTwoForm.Tames.eq_zero_of_apply_apply_eq`). So the complex-linear part
  $`v \mapsto (v - K(J(v))) / 2` of the identity is an isomorphism of complex vector bundles
  $`(TM, J) \simeq (TM, K)`
  ({name}`TauCeti.Bundle.ContinuousComplexStructure.complexLinearPartEquiv`), and the clutching
  numbers of $`(TM, J)` and $`(TM, K)` agree
  ({forward}`TauCeti.SmoothTwoForm.Tames.clutchingNumberHom_eq`), for any complex model fibres and
  any smoothness levels at which $`J` and $`K` are regarded.
* *The first Chern number of $`\sigma`.* On a Hausdorff σ-compact manifold every fiberwise
  nondegenerate two-form has a compatible, in particular tame, smooth almost complex structure
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`). The first Chern number of
  $`\sigma` on $`\pi_2(M, x)` ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom`) is
  the clutching number homomorphism of $`(TM, J)` for one such $`J`, with model fibre
  $`\mathbb{C}^n`, $`2n = \dim M`. By independence it is the clutching number homomorphism of
  $`(TM, J)` for every tame $`J` and every complex model fibre
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_clutchingNumberHom`).
* *Independence of the base point.* Transporting a class of $`\pi_2(M, x)` along a path from $`x` to
  $`y` does not change its first Chern number
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_homotopyGroupTransport`), because
  clutching numbers do not ({name}`TauCeti.clutchingNumberHom_homotopyGroupTransport`). In
  particular the first Chern number is invariant under the action of the fundamental group on
  $`\pi_2(M, x)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_fundamentalGroup_smul`).
* *Symplectic and anti-symplectic diffeomorphisms.* If a diffeomorphism $`h : M \to N` pulls a
  nondegenerate two-form $`\sigma'` back to $`\sigma`, it carries the first Chern number of
  $`\sigma` on a class $`a \in \pi_2(M, x)` to that of $`\sigma'` on $`h_* a`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq`): for $`J'`
  tamed by $`\sigma'`, the pulled-back structure $`h^* J'` is tamed by $`\sigma` and the
  differential of $`h` is a complex-linear isomorphism $`(TM, h^* J') \simeq (TN, J')` covering
  $`h`, so clutching numbers are preserved
  ({name}`TauCeti.clutchingNumber_map_of_continuousLinearEquiv`). If instead
  $`h^* \sigma' = -\sigma`, the structure $`-h^* J'` is tamed by $`\sigma` and the differential is
  conjugate linear, so the first Chern number changes sign
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq_neg`, through
  {name}`TauCeti.clutchingNumber_map_of_conjugateLinear`). Consequently, if an anti-symplectic
  diffeomorphism of $`M` is homotopic to the identity, a sphere and its image have both the same and
  opposite first Chern numbers, so the first Chern number of $`\sigma` vanishes
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_zero_of_mpullback_eq_neg`). The
  fibre negation of a cotangent bundle is such a map.
* *Factorization through homology.* The first Chern numbers at all base points come from one
  additive map $`H_2(M; \mathbb{Z}) \to \mathbb{Z}` on integral singular homology, composed with the
  Hurewicz map
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_addMonoidHom_hurewiczIntHom_eq_firstChernHom`),
  as clutching numbers do
  ({name}`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_clutchingNumberHom`). So the first Chern
  number of a sphere only depends on its Hurewicz class.
* *Complex manifolds.* On a complex manifold $`M` modelled on $`E`, if $`\sigma` tames the complex
  structure {name}`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` of $`E` and $`M`,
  multiplication by $`i`, then the complex vector bundle $`(TM, i)` is the holomorphic tangent
  bundle: the identity of $`E` on the fibres is complex linear, and continuous on total spaces
  ({name}`TangentBundle.restrictScalarsHomeomorph`). So the first Chern number of $`\sigma` is the
  clutching number homomorphism of the holomorphic tangent bundle
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_clutchingNumberHom_tangentSpace`).

* *Tori.* The same arguments apply to the clutching number of a map of the torus
  ({name}`TauCeti.torusClutchingNumber`), read as a map of the square agreeing on opposite edges: it
  does not depend on the tame almost complex structure
  ({forward}`TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq`), and it vanishes on every map of
  the torus when an anti-symplectic diffeomorphism is homotopic to the identity
  ({forward}`TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq_zero_of_mpullback_eq_neg`). So it
  defines the first Chern number of $`\sigma` on tori
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber`), which on a sphere is the
  first Chern number of its class
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_firstChernHom`). Its
  vanishing, together with that of the symplectic area of tori, is symplectic atoroidality.

The first Chern number on spheres and the symplectic area of spheres
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere")}`TauCeti.sphereIntegralHom`)
are the two periods of capped Hamiltonian Floer theory: the grading and the action of a capped
periodic orbit change by $`2 c_1(B)` and $`\omega(B)` when a sphere $`B` is glued to its cap. The
first Chern number here is the clutching description on spheres; no comparison with a cohomological
first Chern class is made.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom`: the first Chern number
  $`\pi_2(M, x) \to \mathbb{Z}` of a fiberwise nondegenerate two-form.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber`: the first Chern number of a
  fiberwise nondegenerate two-form on a map of the torus.

## Main results

* {forward}`TauCeti.SmoothTwoForm.Tames.clutchingNumberHom_eq`: two almost complex structures tamed
  by the same two-form give the same clutching numbers.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_clutchingNumberHom`: the first
  Chern number is the clutching number homomorphism of the tangent bundle for any tame almost
  complex structure.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_homotopyGroupTransport`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_fundamentalGroup_smul`: the first
  Chern number does not depend on the base point.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq_neg`: symplectic
  diffeomorphisms preserve the first Chern number and anti-symplectic ones reverse it.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_zero_of_mpullback_eq_neg`: an
  anti-symplectic diffeomorphism homotopic to the identity forces the first Chern number to vanish.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_addMonoidHom_hurewiczIntHom_eq_firstChernHom`:
  the first Chern number factors through the Hurewicz map $`\pi_2(M, x) \to H_2(M; \mathbb{Z})`,
  uniformly in $`x`.
* {forward}`TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq`,
  {forward}`TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq_zero_of_mpullback_eq_neg`: the same
  for the clutching numbers of maps of the torus.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_torusClutchingNumber`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_firstChernHom`: the first
  Chern number of a torus is its clutching number for any tame almost complex structure, and on
  spheres it is the first Chern number of their classes.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_clutchingNumberHom_tangentSpace`:
  on a complex manifold, for a two-form taming the complex structure, it is the clutching number
  homomorphism of the holomorphic tangent bundle.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford (2017),
  Section 2.6 (the space of tame complex structures and the first Chern class of a symplectic
  manifold) and Section 2.7 (the first Chern number of a symplectic bundle over a surface).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching).
-/

public section

noncomputable section

open Bundle Module Topology
open scoped ContDiff Manifold Topology.Homotopy

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J K : SmoothAlmostComplexStructure I M}

variable [FiniteDimensional ℝ E]
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- *Tame structures are nowhere inverse to each other.* If {lean}`J` and {lean}`K` are both tamed
by {lean}`σ`, regarded at any smoothness levels {lean}`n` and {lean}`m`, then no nonzero tangent
vector {lean}`v` has $`K(J(v)) = v`: the endomorphism $`1 - K J` of every tangent space is
invertible.
-/
theorem Tames.eq_zero_of_apply_apply_eq (hJ : σ.Tames J) (hK : σ.Tames K) (n m : ℕ∞) {y : M}
    {v : TangentSpace I y} (hv : (K.toContMDiff m).toContinuousComplexStructure y
      ((J.toContMDiff n).toContinuousComplexStructure y v) = v) : v = 0 := by
  have hunit := hJ.isUnit_one_sub_toEndomorphism_mul hK y
  apply (ContinuousLinearEquiv.unitsEquiv ℝ _ hunit.unit).injective
  simpa [sub_eq_zero] using hv.symm

/-- *Independence of the tame almost complex structure.* If {lean}`J` and {lean}`K` are both tamed
by {lean}`σ`, the tangent bundles $`(TM, J)` and $`(TM, K)` have the same clutching number
homomorphism $`\pi_2(M, x) \to \mathbb{Z}`, for any complex model fibres {lean}`G` and {lean}`G'`
and any smoothness levels {lean}`n` and {lean}`m` at which {lean}`J` and {lean}`K` are regarded. -/
theorem Tames.clutchingNumberHom_eq (hJ : σ.Tames J) (hK : σ.Tames K) (n m : ℕ∞) (x : M) :
    clutchingNumberHom G' (K.toContMDiff m).toContinuousComplexStructure.Fiber x =
      clutchingNumberHom G (J.toContMDiff n).toContinuousComplexStructure.Fiber x :=
  Bundle.ContinuousComplexStructure.clutchingNumberHom_fiber_eq
    (fun _ _ ↦ hJ.eq_zero_of_apply_apply_eq hK n m) G G' x

namespace IsNondegenerate

variable [T2Space M] [SigmaCompactSpace M]

/-- The model space {lean}`E` of a manifold with a fiberwise nondegenerate two-form has even
dimension, so $`\mathbb{C}^n` with $`n = \dim E / 2` is a complex model fibre for its tangent
bundle. -/
theorem two_mul_finrank_euclideanSpace (h : σ.IsNondegenerate) (x : M) :
    finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) := by
  rw [finrank_euclideanSpace_fin, Nat.two_mul_div_two_of_even]
  exact ((exists_compatible h).choose.almostComplexStructureAt x).even_finrank_real

/-- The *first Chern number* $`c_1 : \pi_2(M, x) \to \mathbb{Z}` of a fiberwise nondegenerate
two-form {lean}`σ` on a Hausdorff σ-compact manifold: the clutching number homomorphism of the
tangent bundle, made a complex vector bundle by an almost complex structure compatible with
{lean}`σ`. It does not depend on that structure, nor on the complex model fibre: it is the clutching
number homomorphism for every almost complex structure tamed by {lean}`σ`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_clutchingNumberHom`). -/
def firstChernHom (h : σ.IsNondegenerate) (x : M) : Additive (π_ 2 M x) →+ ℤ :=
  haveI : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace h x⟩
  clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))
    ((exists_compatible h).choose.toContMDiff ⊤).toContinuousComplexStructure.Fiber x

/-- *The first Chern number from any tame almost complex structure.* The first Chern number of
{lean}`σ` on $`\pi_2(M, x)` is the clutching number homomorphism of the tangent bundle $`(TM, J)`,
for every almost complex structure {lean}`J` tamed by {lean}`σ` and every complex model fibre
{lean}`G`. -/
theorem firstChernHom_eq_clutchingNumberHom (h : σ.IsNondegenerate) (hJ : σ.Tames J) (n : ℕ∞)
    (x : M) :
    h.firstChernHom x =
      clutchingNumberHom G (J.toContMDiff n).toContinuousComplexStructure.Fiber x := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace h x⟩
  exact Tames.clutchingNumberHom_eq _ _ hJ (exists_compatible h).choose_spec.tames n ⊤ x

/-- The first Chern number of {lean}`σ` on the class of a sphere {lean}`p` is the clutching number
of {lean}`p` for the tangent bundle $`(TM, J)`, for every almost complex structure {lean}`J` tamed
by {lean}`σ` and every complex model fibre {lean}`G`. -/
theorem firstChernHom_apply_mk (h : σ.IsNondegenerate) (hJ : σ.Tames J) (n : ℕ∞) {x : M}
    (p : Ω^ (Fin 2) M x) :
    h.firstChernHom x (Additive.ofMul (Quotient.mk _ p)) =
      clutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber p := by
  rw [firstChernHom_eq_clutchingNumberHom G h hJ n x, clutchingNumberHom_apply_mk]

/-- *Base-point change.* The first Chern number at {lean}`y`, on the transport of a class of
$`\pi_2(M, x)` along a path from {lean}`x` to {lean}`y`, is the first Chern number at {lean}`x` on
that class. -/
@[simp]
theorem firstChernHom_homotopyGroupTransport (h : σ.IsNondegenerate) {x y : M} (γ : Path x y)
    (a : π_ 2 M x) :
    h.firstChernHom y (Additive.ofMul (homotopyGroupTransport γ a)) =
      h.firstChernHom x (Additive.ofMul a) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace h x⟩
  have hJ := (exists_compatible h).choose_spec.tames
  rw [firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h hJ ⊤ y,
    firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h hJ ⊤ x,
    clutchingNumberHom_homotopyGroupTransport]

/-- The first Chern number is invariant under the action of the fundamental group on
$`\pi_2(M, x)`. -/
theorem firstChernHom_fundamentalGroup_smul (h : σ.IsNondegenerate) {x : M}
    (g : FundamentalGroup M x) (a : π_ 2 M x) :
    h.firstChernHom x (Additive.ofMul (g • a)) = h.firstChernHom x (Additive.ofMul a) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [fundamentalGroup_smul_eq_transport hp.symm, firstChernHom_homotopyGroupTransport]

/-! ### Symplectic and anti-symplectic diffeomorphisms -/

section Diffeomorph

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {σ' : SmoothTwoForm I' N}

/-- The differential of a diffeomorphism $`h : M \to N` at {lean}`x`, as a real-linear isomorphism
from the tangent space of {lean}`M` with a complex structure {lean}`K` to the tangent space of
{lean}`N` with {lean}`J'`. -/
private def mfderivFiberRealEquiv
    (K : Bundle.ContinuousComplexStructure E (TangentSpace I : M → Type _))
    (h : M ≃ₘ⟮I, I'⟯ N) (J' : SmoothAlmostComplexStructure I' N) (x : M) :
    K.Fiber x ≃L[ℝ] (J'.toContMDiff ⊤).toContinuousComplexStructure.Fiber (h x) :=
  (K.fiberEquiv x).trans ((h.mfderivToContinuousLinearEquiv (by simp) x).trans
    ((J'.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (h x)).symm)

/-- {name}`mfderivFiberRealEquiv` as a {lean}`σ`-semilinear isomorphism, given its compatibility
with complex scalars. -/
private def mfderivFiberEquivₛₗ {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (K : Bundle.ContinuousComplexStructure E (TangentSpace I : M → Type _))
    (h : M ≃ₘ⟮I, I'⟯ N) (J' : SmoothAlmostComplexStructure I' N) (x : M)
    (hsmul : ∀ (z : ℂ) (v : K.Fiber x),
      mfderivFiberRealEquiv K h J' x (z • v) = σ z • mfderivFiberRealEquiv K h J' x v) :
    K.Fiber x ≃SL[σ] (J'.toContMDiff ⊤).toContinuousComplexStructure.Fiber (h x) :=
  let A := mfderivFiberRealEquiv K h J' x
  { toFun := A
    invFun := A.symm
    map_add' := map_add A
    map_smul' := hsmul
    left_inv := A.left_inv
    right_inv := A.right_inv
    continuous_toFun := A.continuous
    continuous_invFun := A.symm.continuous }

/-- The differential of a diffeomorphism $`h : M \to N` at {lean}`x`, as a complex-linear
isomorphism from the tangent space of {lean}`M` with the pulled-back complex structure $`h^* J'` to
the tangent space of {lean}`N` with {lean}`J'`. -/
private def mfderivFiberEquiv (h : M ≃ₘ⟮I, I'⟯ N) (J' : SmoothAlmostComplexStructure I' N)
    (x : M) :
    ((J'.pullback h).toContMDiff ⊤).toContinuousComplexStructure.Fiber x ≃L[ℂ]
      (J'.toContMDiff ⊤).toContinuousComplexStructure.Fiber (h x) :=
  mfderivFiberEquivₛₗ _ h J' x fun z v ↦ by
    apply ((J'.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (h x)).injective
    simp only [mfderivFiberRealEquiv, ContinuousLinearEquiv.trans_apply, RingHom.id_apply,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul, ContinuousLinearEquiv.apply_symm_apply,
      map_add, map_smul]
    simp

/-- The differential of a diffeomorphism $`h : M \to N` at {lean}`x`, as a conjugate-linear
isomorphism from the tangent space of {lean}`M` with the complex structure $`-h^* J'` to the tangent
space of {lean}`N` with {lean}`J'`. -/
private def mfderivConjFiberEquiv (h : M ≃ₘ⟮I, I'⟯ N) (J' : SmoothAlmostComplexStructure I' N)
    (x : M) :
    ((-J'.pullback h).toContMDiff ⊤).toContinuousComplexStructure.Fiber x ≃L⋆[ℂ]
      (J'.toContMDiff ⊤).toContinuousComplexStructure.Fiber (h x) :=
  mfderivFiberEquivₛₗ _ h J' x fun z v ↦ by
    apply ((J'.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (h x)).injective
    simp only [mfderivFiberRealEquiv, ContinuousLinearEquiv.trans_apply,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul, ContinuousLinearEquiv.apply_symm_apply,
      map_add, map_smul]
    simp [SmoothAlmostComplexStructure.mfderiv_pullback_apply]

omit [T2Space M] [SigmaCompactSpace M] in
/-- On total spaces, {name}`mfderivFiberRealEquiv` is the tangent map of {lean}`h`, hence
continuous. The complex-linear and conjugate-linear versions have the same underlying map. -/
private theorem continuous_mfderivFiberRealEquiv (G G' : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
    (K : Bundle.ContinuousComplexStructure E (TangentSpace I : M → Type _))
    (h : M ≃ₘ⟮I, I'⟯ N) (J' : SmoothAlmostComplexStructure I' N) :
    Continuous fun v : TotalSpace G K.Fiber ↦
      TotalSpace.mk' G' (h v.proj) (mfderivFiberRealEquiv K h J' v.proj v.snd) := by
  refine (((J'.toContMDiff ⊤).toContinuousComplexStructure.totalSpaceHomeomorph
    G').symm.continuous.comp (h.contMDiff.continuous_tangentMap (by simp))).comp
      (K.totalSpaceHomeomorph G).continuous |>.congr fun v ↦ ?_
  simp [mfderivFiberRealEquiv, tangentMap]

variable [T2Space N] [SigmaCompactSpace N]

/-- *Symplectomorphisms preserve the first Chern number.* If a diffeomorphism $`h : M \to N` pulls
{lean}`σ'` back to {lean}`σ`, then the first Chern number of {lean}`σ'` on the image
$`h_* a \in \pi_2(N, h(x))` of a class $`a \in \pi_2(M, x)` is the first Chern number of {lean}`σ`
on {lean}`a`. -/
theorem firstChernHom_map_of_mpullback_eq (hσ : σ.IsNondegenerate) (hσ' : σ'.IsNondegenerate)
    (h : M ≃ₘ⟮I, I'⟯ N) (hh : SmoothForm.mpullback h h.contMDiff σ' = σ) (x : M)
    (a : π_ 2 M x) :
    hσ'.firstChernHom (h x) (.ofMul (HomotopyGroup.map ⟨h, h.continuous⟩ rfl a)) =
      hσ.firstChernHom x (.ofMul a) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ x⟩
  have : Fact (finrank ℝ E' = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ' (h x)⟩
  obtain ⟨J', hJ'⟩ := exists_compatible hσ'
  have hJ : σ.Tames (J'.pullback h) := hh ▸ hJ'.tames.pullback h
  rw [hσ'.firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2)))
      hJ'.tames ⊤,
    hσ.firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hJ ⊤]
  exact clutchingNumberHom_map_of_continuousLinearEquiv ⟨h, h.continuous⟩ (mfderivFiberEquiv h J')
    (continuous_mfderivFiberRealEquiv _ _ _ h J') rfl a

/-- *Anti-symplectic diffeomorphisms reverse the first Chern number.* If a diffeomorphism
$`h : M \to N` pulls {lean}`σ'` back to $`-\sigma`, then the first Chern number of {lean}`σ'` on the
image $`h_* a \in \pi_2(N, h(x))` of a class $`a \in \pi_2(M, x)` is the negative of the first Chern
number of {lean}`σ` on {lean}`a`. Indeed $`-h^* J'` is tamed by {lean}`σ` whenever $`J'` is tamed by
{lean}`σ'`, and the differential of {lean}`h` is conjugate linear from $`-h^* J'` to $`J'`. -/
theorem firstChernHom_map_of_mpullback_eq_neg (hσ : σ.IsNondegenerate)
    (hσ' : σ'.IsNondegenerate) (h : M ≃ₘ⟮I, I'⟯ N)
    (hh : SmoothForm.mpullback h h.contMDiff σ' = -σ) (x : M) (a : π_ 2 M x) :
    hσ'.firstChernHom (h x) (.ofMul (HomotopyGroup.map ⟨h, h.continuous⟩ rfl a)) =
      -hσ.firstChernHom x (.ofMul a) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ x⟩
  have : Fact (finrank ℝ E' = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ' (h x)⟩
  obtain ⟨J', hJ'⟩ := exists_compatible hσ'
  have hJ : σ.Tames (-J'.pullback h) := (hh ▸ hJ'.tames.pullback h).neg
  rw [hσ'.firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E' / 2)))
      hJ'.tames ⊤,
    hσ.firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hJ ⊤]
  exact clutchingNumberHom_map_of_conjugateLinear ⟨h, h.continuous⟩ (mfderivConjFiberEquiv h J')
    (continuous_mfderivFiberRealEquiv _ _ _ h J') rfl a

end Diffeomorph

/-- *An anti-symplectic diffeomorphism homotopic to the identity kills the first Chern number.* If a
diffeomorphism {lean}`h` of {lean}`M` pulls {lean}`σ` back to $`-\sigma` and is homotopic to the
identity, then the first Chern number of {lean}`σ` vanishes on $`\pi_2(M, x)` for every {lean}`x`. A
sphere $`p` and its image $`h \circ p` have the same first Chern number, since the homotopy moves
one into the other through spheres, and opposite first Chern numbers, since {lean}`h` is
anti-symplectic. -/
theorem firstChernHom_eq_zero_of_mpullback_eq_neg (hσ : σ.IsNondegenerate) (h : M ≃ₘ⟮I, I⟯ M)
    (hh : SmoothForm.mpullback h h.contMDiff σ = -σ)
    (H : (ContinuousMap.id M).Homotopy ⟨h, h.continuous⟩) (x : M) : hσ.firstChernHom x = 0 := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace hσ x⟩
  obtain ⟨J, hJ⟩ := exists_compatible hσ
  refine AddMonoidHom.ext fun a ↦ ?_
  induction a using Additive.rec with
  | ofMul a =>
    induction a using Quotient.inductionOn with
    | h p =>
      have hneg := hσ.firstChernHom_map_of_mpullback_eq_neg hσ h hh x ⟦p⟧
      rw [HomotopyGroup.map_mk, firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ
        hJ.tames ⊤, firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ
        hJ.tames ⊤] at hneg
      have hhom := clutchingNumber_eq_of_homotopyAlong
        (F := EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))
        (E := (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)
        (GenLoop.homotopyAlongMap H rfl rfl p)
      rw [GenLoop.map_id] at hhom
      rw [firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ hJ.tames ⊤,
        AddMonoidHom.zero_apply]
      -- `hhom` is stated at the base point `ContinuousMap.id M x` and `hneg` at `x`, which agree
      -- by definition; ascribing the type at `x` lets `omega` see one atom.
      have hp : clutchingNumber (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))
          (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber p =
            -clutchingNumber (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))
              (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber p :=
        hhom.symm.trans hneg
      omega

end IsNondegenerate

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open AlgebraicTopology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}

/-- *The first Chern number factors through the Hurewicz map.* For a fiberwise nondegenerate
two-form {lean}`σ` on a Hausdorff σ-compact manifold {lean}`M`, for instance a symplectic form,
there is an additive map $`c : H_2(M; \mathbb{Z}) \to \mathbb{Z}` whose value on the Hurewicz class
of every $`a \in \pi_2(M, x)`, at every base point $`x`, is the first Chern number of {lean}`σ` on
$`a`. -/
theorem exists_addMonoidHom_hurewiczIntHom_eq_firstChernHom (h : σ.IsNondegenerate) :
    ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of M) →+ ℤ,
      ∀ (x : M) (a : Additive (π_ 2 M x)),
        c (HomotopyGroup.hurewiczIntHom M x 1 a) = h.firstChernHom x a := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨two_mul_finrank_euclideanSpace h x₀⟩
  -- The first Chern number is the clutching number of the tangent bundle with a compatible `J`.
  set J := (exists_compatible h).choose
  obtain ⟨c, hc⟩ := exists_addMonoidHom_hurewiczIntHom_eq_clutchingNumberHom
    (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber
  refine ⟨c, fun x a ↦ ?_⟩
  rw [hc, firstChernHom_eq_clutchingNumberHom (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h
    (exists_compatible h).choose_spec.tames ⊤ x]

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### Complex manifolds -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open SmoothAlmostComplexStructure
open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real dimension of a complex normed space is twice its complex dimension, so {lean}`E` is a
complex model fibre for the tangent bundle of a complex manifold modelled on {lean}`E`. -/
private local instance : Fact (finrank ℝ E = 2 * finrank ℂ E) := ⟨finrank_real_of_complex E⟩

/-- On a complex manifold, the fibre of the real tangent bundle with the complex structure $`i` is
the fibre of the holomorphic tangent bundle, by the identity of {lean}`E`. -/
private def holomorphicTangentEquiv (n : ℕ∞) (x : M) :
    ((ofComplexManifold E M).toContMDiff n).toContinuousComplexStructure.Fiber x ≃L[ℂ]
      TangentSpace 𝓘(ℂ, E) x :=
  let J := ((ofComplexManifold E M).toContMDiff n).toContinuousComplexStructure
  { toFun v := (J.fiberEquiv x v : E)
    invFun v := (J.fiberEquiv x).symm v
    map_add' := map_add (J.fiberEquiv x)
    map_smul' z v := by
      -- In the fibre `z • v = re z • v + im z • J v`, and `J` is multiplication by `i` on `E`.
      set w : E := J.fiberEquiv x v
      have hJ : J x w = Complex.I • w :=
        (DFunLike.congr_fun (toContMDiff_toContinuousComplexStructure_apply _ n x) w).trans
          (ofComplexManifold_apply x w)
      exact (J.fiberEquiv_smul x z v).trans
        ((congrArg (z.re • w + z.im • ·) hJ).trans (Complex.re_smul_add_im_smul z w))
    left_inv v := (J.fiberEquiv x).symm_apply_apply v
    right_inv v := (J.fiberEquiv x).apply_symm_apply v
    continuous_toFun := (J.fiberEquiv x).continuous
    continuous_invFun := (J.fiberEquiv x).symm.continuous }

private theorem holomorphicTangentEquiv_apply (n : ℕ∞) (x : M)
    (v : ((ofComplexManifold E M).toContMDiff n).toContinuousComplexStructure.Fiber x) :
    holomorphicTangentEquiv n x v =
      (((ofComplexManifold E M).toContMDiff n).toContinuousComplexStructure.fiberEquiv x v : E) :=
  (rfl)

variable [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]

/-- *The first Chern number of a complex manifold.* If a fiberwise nondegenerate two-form {lean}`σ`
on a complex manifold {lean}`M` tames its complex structure (multiplication by $`i` on the tangent
spaces), for instance a Kähler form, then its first Chern number on $`\pi_2(M, x)` is the clutching
number homomorphism of the holomorphic tangent bundle of {lean}`M`. -/
theorem firstChernHom_eq_clutchingNumberHom_tangentSpace {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h : σ.IsNondegenerate) (hJ : σ.Tames (ofComplexManifold E M)) (x : M) :
    h.firstChernHom x = clutchingNumberHom E (TangentSpace 𝓘(ℂ, E)) x := by
  set J := ((ofComplexManifold E M).toContMDiff ⊤).toContinuousComplexStructure
  rw [h.firstChernHom_eq_clutchingNumberHom E hJ ⊤ x]
  refine (clutchingNumberHom_eq_of_continuousLinearEquiv (holomorphicTangentEquiv ⊤) ?_ x).symm
  -- On total spaces the identification is the identity of the real tangent bundle, followed by
  -- the identity from the real onto the holomorphic tangent bundle.
  refine ((TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) M).symm.continuous.comp
    (J.totalSpaceHomeomorph E).continuous).congr fun v ↦ ?_
  rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply,
    TangentBundle.restrictScalarsHomeomorph_symm_apply, holomorphicTangentEquiv_apply]
  -- The identifications `tangentSpaceCastModel` of tangent spaces with `E` are the identity by
  -- definition, and Mathlib states no evaluation lemma for them.
  rfl

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### Tori -/

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J K : SmoothAlmostComplexStructure I M}
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- *Independence of the tame almost complex structure, on tori.* If {lean}`J` and {lean}`K` are
both tamed by {lean}`σ`, the tangent bundles $`(TM, J)` and $`(TM, K)` have the same clutching
number on every map {lean}`u` of the torus, read as a map of the square agreeing on opposite edges,
for any complex model fibres {lean}`G` and {lean}`G'` and any smoothness levels {lean}`n` and
{lean}`m` at which {lean}`J` and {lean}`K` are regarded. -/
theorem Tames.torusClutchingNumber_eq (hJ : σ.Tames J) (hK : σ.Tames K) (n m : ℕ∞)
    (u : C(Fin 2 → unitInterval, M)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' (K.toContMDiff m).toContinuousComplexStructure.Fiber u =
      torusClutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber u :=
  Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq
    (fun _ _ ↦ hJ.eq_zero_of_apply_apply_eq hK n m) G G' u hR hT

/-- *An anti-symplectic diffeomorphism homotopic to the identity kills the first Chern number on
tori.* If a diffeomorphism {lean}`h` of {lean}`M` pulls {lean}`σ` back to $`-\sigma` and is
homotopic to the identity, then for every almost complex structure {lean}`J` tamed by {lean}`σ`, the
clutching number of $`(TM, J)` vanishes on every map {lean}`u` of the torus. The maps {lean}`u` and
$`h \circ u` have the same clutching number, since the homotopy moves one into the other through
maps of the torus, and opposite clutching numbers, since the differential of {lean}`h` is conjugate
linear from $`(TM, -h^* J)` to $`(TM, J)` and $`-h^* J` is tamed by {lean}`σ`. -/
theorem Tames.torusClutchingNumber_eq_zero_of_mpullback_eq_neg (hJ : σ.Tames J) (n : ℕ∞)
    (h : M ≃ₘ⟮I, I⟯ M) (hh : SmoothForm.mpullback h h.contMDiff σ = -σ)
    (H : (ContinuousMap.id M).Homotopy ⟨h, h.continuous⟩) (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber u = 0 := by
  have hK : σ.Tames (-J.pullback h) := (hh ▸ hJ.pullback h).neg
  -- The differential of `h` reverses the clutching number, from `-h^* J` to `J`.
  have hneg := torusClutchingNumber_map_of_conjugateLinear (F := G) (F' := G) ⟨h, h.continuous⟩
    (IsNondegenerate.mfderivConjFiberEquiv h J)
    (IsNondegenerate.continuous_mfderivFiberRealEquiv G G _ h J) u hR hT
  -- The homotopy from the identity to `h`, along `u`, is a homotopy through maps of the torus.
  let Hu : C(unitInterval × (Fin 2 → unitInterval), M) :=
    ⟨fun q ↦ H (q.1, u q.2), H.continuous.comp (continuous_fst.prodMk (u.continuous.comp
      continuous_snd))⟩
  have hhom := torusClutchingNumber_eq_of_homotopy (F := G)
    (E := (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) Hu
    (fun r t ↦ congrArg (fun x ↦ H (r, x)) (hR t)) fun r s ↦ congrArg (fun x ↦ H (r, x)) (hT s)
  have h0 : Hu.curry 0 = u := ContinuousMap.ext fun y ↦ H.apply_zero (u y)
  have h1 : Hu.curry 1 = (⟨h, h.continuous⟩ : C(M, M)).comp u :=
    ContinuousMap.ext fun y ↦ H.apply_one (u y)
  rw [h0, h1, hneg, Tames.torusClutchingNumber_eq G G hJ hK ⊤ ⊤ u hR hT] at hhom
  rw [Tames.torusClutchingNumber_eq G G hJ hJ ⊤ n u hR hT]
  omega

end TauCeti.SmoothTwoForm

/-! ### The first Chern number of a torus -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}
  {J : SmoothAlmostComplexStructure I M}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- The *first Chern number of a torus* $`c_1(u^* TM)[T^2]` for a fiberwise nondegenerate two-form
{lean}`σ` on a Hausdorff σ-compact manifold: the torus clutching number of the tangent bundle along
a map {lean}`u` of the square agreeing on opposite edges, made a complex vector bundle by an almost
complex structure compatible with {lean}`σ`. It does not depend on that structure, nor on the
complex model fibre
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_torusClutchingNumber`). On a
sphere it is the first Chern number of its class in $`\pi_2(M, x)`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_firstChernHom`). On a map of
the square that is not a map of the torus it is $`0`. -/
def torusChernNumber (h : σ.IsNondegenerate) (u : C(Fin 2 → unitInterval, M)) : ℤ :=
  haveI : Fact _ := ⟨h.two_mul_finrank_euclideanSpace (u 0)⟩
  torusClutchingNumber (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))
    ((exists_compatible h).choose.toContMDiff ⊤).toContinuousComplexStructure.Fiber u

/-- *The first Chern number of a torus from any tame almost complex structure.* It is the torus
clutching number of the tangent bundle $`(TM, J)`, for every almost complex structure {lean}`J`
tamed by {lean}`σ`, every complex model fibre {lean}`G` and every smoothness level {lean}`n` at
which {lean}`J` is regarded. -/
theorem torusChernNumber_eq_torusClutchingNumber (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (n : ℕ∞) (u : C(Fin 2 → unitInterval, M)) :
    h.torusChernNumber u =
      torusClutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber u := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace (u 0)⟩
  by_cases hu : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
  · exact Tames.torusClutchingNumber_eq G (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hJ
      (exists_compatible h).choose_spec.tames n ⊤ u hu.1 hu.2
  · rw [torusChernNumber, torusClutchingNumber_eq_zero_of_not_periodic hu,
      torusClutchingNumber_eq_zero_of_not_periodic hu]

/-- The first Chern number of a map of the square that does not agree on opposite edges, and so is
not a map of the torus, is $`0`. -/
theorem torusChernNumber_eq_zero_of_not_periodic (h : σ.IsNondegenerate)
    {u : C(Fin 2 → unitInterval, M)}
    (hu : ¬((∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0])) :
    h.torusChernNumber u = 0 := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace (u 0)⟩
  exact torusClutchingNumber_eq_zero_of_not_periodic hu

/-- *Comparison with spheres.* A sphere {lean}`p` based at {lean}`x` is a map of the torus, and its
first Chern number as a torus is the first Chern number of its class in $`\pi_2(M, x)`. -/
theorem torusChernNumber_eq_firstChernHom (h : σ.IsNondegenerate) {x : M} (p : Ω^ (Fin 2) M x) :
    h.torusChernNumber p.val = h.firstChernHom x (Additive.ofMul (Quotient.mk _ p)) := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  obtain ⟨J, hJ⟩ := exists_compatible h
  rw [torusChernNumber_eq_torusClutchingNumber (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h
      hJ.tames ⊤, torusClutchingNumber_eq_clutchingNumber,
    firstChernHom_apply_mk (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h hJ.tames ⊤]

end TauCeti.SmoothTwoForm.IsNondegenerate
