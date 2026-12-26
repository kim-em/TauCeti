/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit
public import TauCeti.RepresentationTheory.SU2.LieAlgebra
public import TauCeti.RepresentationTheory.SU2.StandardBasis
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbits of $`\operatorname{SU}(2)`

The adjoint representation of $`\operatorname{SU}(2)` on its Lie algebra $`\mathfrak{su}(2)`
({name}`TauCeti.SU2.adjointRepresentation`) is, in the basis $`-i\sigma_a/2` of
{name}`TauCeti.suTwoEquiv`, the rotation of $`\mathbb{R}^3` by the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` ({name}`TauCeti.SU2.toSO3`):

$`\operatorname{Ad}_g(\operatorname{suTwoEquiv}(x)) = \operatorname{suTwoEquiv}(\operatorname{toSO3}(g)(x))`

({forward}`TauCeti.SU2.adjointRepresentation_suTwoEquiv`). Equivalently, the Lie algebra isomorphism
$`\mathfrak{su}(2) \simeq \operatorname{so}(3)` of {name}`TauCeti.suTwoLieEquivSoThree` intertwines
$`\operatorname{Ad}_g` with the adjoint action of {forward_lean (ns := TauCeti.SU2)}`toSO3 g`
({forward}`TauCeti.SU2.suTwoLieEquivSoThree_adjointRepresentation`). The *coadjoint representation*
$`\operatorname{Ad}^*_g \nu = \nu \circ \operatorname{Ad}_{g^{-1}}`
({forward}`TauCeti.SU2.coadjointRepresentation`) is its dual, and pulling functionals back along
$`\mathfrak{su}(2) \simeq \operatorname{so}(3)` intertwines it with the coadjoint representation of
$`\operatorname{SO}(3)` through the double cover:

$`\operatorname{Ad}^*_g(\nu \circ e) = (\operatorname{Ad}^*_{\operatorname{toSO3}(g)} \nu) \circ e`,
where {forward_lean (ns := TauCeti.SU2)}`e = suTwoLieEquivSoThree`

({forward}`TauCeti.SU2.coadjointRepresentation_comp_suTwoLieEquivSoThree`). This is the passage of
coadjoint orbits through the discrete central cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3) = \operatorname{SU}(2) / \{\pm 1\}`:

* since {forward_lean (ns := TauCeti.SU2)}`toSO3` is surjective, the coadjoint orbit of
  $`\operatorname{SU}(2)` through $`\nu \circ e` is the image of the coadjoint orbit of
  $`\operatorname{SO}(3)` through $`\nu`
  ({forward}`TauCeti.SU2.range_coadjointRepresentation_comp`);
* the coadjoint stabilizer of $`\nu \circ e` is the preimage under
  {forward_lean (ns := TauCeti.SU2)}`toSO3` of the coadjoint stabilizer of $`\nu`
  ({forward}`TauCeti.SU2.stabilizer_coadjointRepresentation_comp`), so it contains the kernel
  $`\{\pm 1\}`;
* an element of $`\operatorname{SU}(2)` acts trivially on $`\mathfrak{su}(2)^*` exactly when it is
  central ({forward}`TauCeti.SU2.coadjointRepresentation_eq_one_iff`).

In the dot-product coordinates $`\nu_n(\operatorname{suTwoEquiv}(x)) = n \cdot x` of
{name}`TauCeti.suTwoDualEquiv`, which are those of the invariant inner product
$`B(X, Y) = -2 \operatorname{tr}(XY)` making the basis $`-i\sigma_a/2` orthonormal, the coadjoint
action is the rotation $`\operatorname{Ad}^*_g \nu_n = \nu_{\operatorname{toSO3}(g)(n)}`
({forward}`TauCeti.SU2.coadjointRepresentation_suTwoDualEquiv`). Hence the coadjoint stabilizer of
$`\nu_n` is the set of $`g` whose rotation fixes $`n`
({forward}`TauCeti.SU2.mem_stabilizer_coadjointRepresentation_suTwoDualEquiv_iff`), and *the
coadjoint orbit of $`\operatorname{SU}(2)` through $`\nu_m` is the sphere of radius
$`\sqrt{m \cdot m}`*:

$`\{\operatorname{Ad}^*_g \nu_m \mid g \in \operatorname{SU}(2)\} = \{\nu_p \mid p \cdot p = m \cdot m\}`

({forward}`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv`), so each orbit is symmetric
under $`\nu \mapsto -\nu` ({forward}`TauCeti.SU2.neg_mem_range_coadjointRepresentation`). These are
the same spheres as the coadjoint orbits of $`\operatorname{SO}(3)`
({name}`TauCeti.range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`), while their
isotropy groups are the preimages of those of $`\operatorname{SO}(3)` and contain the center
$`\{\pm 1\}`. Concretely, the rotation {forward_lean (ns := TauCeti.SU2)}`toSO3 g` fixes $`e_3`
exactly when $`g` is diagonal ({name}`TauCeti.SU2.toSO3_mulVec_single_two_eq_self_iff`), so the
stabilizer of $`\nu_{c e_3}`, $`c \ne 0`, is the maximal torus
$`T = \{\operatorname{diag}(z, z^{-1})\}`
({forward}`TauCeti.SU2.stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two`), the
covectors fixed by all of $`T` are exactly the $`\nu_{c e_3}`, $`c \in \mathbb{R}`
({forward}`TauCeti.SU2.forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff`), and the
stabilizer of any nonzero $`\nu` is a conjugate $`g T g^{-1}`
({forward}`TauCeti.SU2.exists_stabilizer_coadjointRepresentation_eq_torus_map_conj`). The two groups
differ in the period of the torus generator $`-i\sigma_3/2`, which is $`4\pi` in
$`\operatorname{SU}(2)` and $`2\pi` in $`\operatorname{SO}(3)`
({name}`TauCeti.lieExp_smul_suTwoEquiv_single_two_eq_one_iff`,
{name}`TauCeti.toSO3_eq_one_iff_of_coe_eq_lieExp`), not in their coadjoint orbits.

The general statements for a homomorphism of Lie groups, through the Lie algebra map of its
differential, are in {module -checked}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map`.
They do not apply here directly: $`\operatorname{SU}(2)` is the special unitary matrix subgroup,
whose Lie algebra is the Lie subalgebra {name}`TauCeti.SU2.lieAlgebra` of the Lie algebra of
$`\operatorname{GL}(2, \mathbb{C})`, and $`\operatorname{SO}(3)` is the special orthogonal matrix
group acting on the skew-symmetric matrices $`\operatorname{so}(3)` by conjugation. This file proves
the corresponding statements for these concrete models, through
{forward_lean (ns := TauCeti.SU2)}`suTwoLieEquivSoThree`.

## Main definitions

* {forward}`TauCeti.SU2.coadjointRepresentation`: the coadjoint representation of
  $`\operatorname{SU}(2)` on $`\mathfrak{su}(2)^*`.

## Main results

* {forward}`TauCeti.SU2.adjointRepresentation_suTwoEquiv`: the adjoint action in the basis
  $`-i\sigma_a/2`.
* {forward}`TauCeti.SU2.coadjointRepresentation_comp_suTwoLieEquivSoThree`: the coadjoint actions of
  $`\operatorname{SU}(2)` and $`\operatorname{SO}(3)` correspond through the double cover.
* {forward}`TauCeti.SU2.range_coadjointRepresentation_comp`,
  {forward}`TauCeti.SU2.stabilizer_coadjointRepresentation_comp`: orbits and stabilizers through the
  double cover.
* {forward}`TauCeti.SU2.coadjointRepresentation_eq_one_iff`: the kernel of the coadjoint
  representation is the center.
* {forward}`TauCeti.SU2.coadjointRepresentation_suTwoDualEquiv`: the coadjoint action in dot-product
  coordinates.
* {forward}`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv`: the coadjoint orbits of
  $`\operatorname{SU}(2)` are the spheres about the origin.
* {forward}`TauCeti.SU2.stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two`,
  {forward}`TauCeti.SU2.exists_stabilizer_coadjointRepresentation_eq_torus_map_conj`: the coadjoint
  stabilizer of a nonzero point is a maximal torus.
* {forward}`TauCeti.SU2.forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff`: the
  $`T`-fixed covectors are the $`\nu_{c e_3}`.

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Texts in
  Applied Mathematics 17, Springer, 1999, Sections 9.2 and 14.2 ($`\operatorname{SU}(2)`,
  $`\operatorname{SO}(3)` and their coadjoint orbits).
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

open Matrix Module LieAlgebra.Orthogonal
open scoped Manifold Matrix.Norms.Operator

noncomputable section

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- for which the Lie algebra of `SU(2)` carries the topology of its adjoint representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti.SU2

/-! ### The adjoint representation in the basis $`-i\sigma_a/2` -/

/-- *The adjoint action of $`\operatorname{SU}(2)` is the rotation by its image in
$`\operatorname{SO}(3)`* in the basis $`-i\sigma_a/2`:
$`\operatorname{Ad}_g(\operatorname{suTwoEquiv}(x)) = \operatorname{suTwoEquiv}(\operatorname{toSO3}(g)(x))`.
-/
@[simp]
theorem adjointRepresentation_suTwoEquiv (g : SU2) (x : Fin 3 → ℝ) :
    adjointRepresentation g (suTwoEquiv x) =
      suTwoEquiv ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) :=
  Subtype.ext ((coe_adjointRepresentation_apply g _).trans (Ad_toUnits_inclusion_suTwoEquiv g x))

/-- The isomorphism $`\mathfrak{su}(2) \simeq \operatorname{so}(3)` intertwines the adjoint action
of $`g \in \operatorname{SU}(2)` with the adjoint action of its image
$`\operatorname{toSO3}(g) \in \operatorname{SO}(3)`. -/
theorem suTwoLieEquivSoThree_adjointRepresentation (g : SU2) (X : lieAlgebra) :
    suTwoLieEquivSoThree (adjointRepresentation g X) =
      specialOrthogonalAdjointRepresentation (Fin 3) ℝ (toSO3 g) (suTwoLieEquivSoThree X) := by
  obtain ⟨x, rfl⟩ := suTwoEquiv.surjective X
  simp

/-! ### The coadjoint representation -/

/-- The *coadjoint representation* of $`\operatorname{SU}(2)` on the dual of its Lie algebra,
$`(\operatorname{Ad}^*_g \nu)(X) = \nu(\operatorname{Ad}_{g^{-1}}(X))`, the dual of the adjoint
representation. -/
def coadjointRepresentation : Representation ℝ SU2 (Dual ℝ lieAlgebra) :=
  adjointRepresentation.toRepresentation.dual

/-- The coadjoint action evaluated at a Lie algebra element. It is not a {tactic}`simp` lemma:
stated under the local matrix topology above, its right-hand side
{lean}`adjointRepresentation g⁻¹ X` sends {tactic}`simp` into a failing instance search once that
local instance is gone. -/
theorem coadjointRepresentation_apply_apply (g : SU2) (ν : Dual ℝ lieAlgebra) (X : lieAlgebra) :
    coadjointRepresentation g ν X = ν (adjointRepresentation g⁻¹ X) :=
  (rfl)

/-- *The coadjoint actions of $`\operatorname{SU}(2)` and $`\operatorname{SO}(3)` correspond through
the double cover.* Pulling a functional {lean}`ν` on $`\operatorname{so}(3)` back along
$`e : \mathfrak{su}(2) \simeq \operatorname{so}(3)` intertwines the coadjoint action of
{lean}`toSO3 g` with that of {lean}`g`:
$`\operatorname{Ad}^*_g(\nu \circ e) = (\operatorname{Ad}^*_{\operatorname{toSO3}(g)} \nu) \circ e`.
-/
theorem coadjointRepresentation_comp_suTwoLieEquivSoThree (g : SU2)
    (ν : Dual ℝ (so (Fin 3) ℝ)) :
    coadjointRepresentation g (ν ∘ₗ (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ)) =
      specialOrthogonalCoadjointRepresentation (Fin 3) ℝ (toSO3 g) ν ∘ₗ
        (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ) := by
  refine LinearMap.ext fun X ↦ ?_
  simp [coadjointRepresentation_apply_apply, suTwoLieEquivSoThree_adjointRepresentation]

/-- *Coadjoint orbits through the double cover.* The coadjoint orbit of $`\operatorname{SU}(2)`
through the pullback $`\nu \circ e` of a functional {lean}`ν` on $`\operatorname{so}(3)` along
$`e : \mathfrak{su}(2) \simeq \operatorname{so}(3)` is the pullback of the coadjoint orbit of
$`\operatorname{SO}(3)` through {lean}`ν`. -/
theorem range_coadjointRepresentation_comp (ν : Dual ℝ (so (Fin 3) ℝ)) :
    Set.range (fun g ↦ coadjointRepresentation g
        (ν ∘ₗ (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ))) =
      (fun μ : Dual ℝ (so (Fin 3) ℝ) ↦
          μ ∘ₗ (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ)) ''
        Set.range (fun h ↦ specialOrthogonalCoadjointRepresentation (Fin 3) ℝ h ν) := by
  rw [← Set.range_comp]
  simp_rw [coadjointRepresentation_comp_suTwoLieEquivSoThree]
  exact toSO3_surjective.range_comp
    (fun h ↦ specialOrthogonalCoadjointRepresentation (Fin 3) ℝ h ν ∘ₗ
      (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ))

/-- *Coadjoint stabilizers through the double cover.* The coadjoint stabilizer in
$`\operatorname{SU}(2)` of the pullback $`\nu \circ e` of a functional {lean}`ν` on
$`\operatorname{so}(3)` is the preimage under {name}`toSO3` of the coadjoint stabilizer of {lean}`ν`
in $`\operatorname{SO}(3)`. In particular it contains the kernel $`\{\pm 1\}` of {name}`toSO3`. -/
theorem stabilizer_coadjointRepresentation_comp (ν : Dual ℝ (so (Fin 3) ℝ)) :
    coadjointRepresentation.stabilizer
        (ν ∘ₗ (suTwoLieEquivSoThree : lieAlgebra →ₗ[ℝ] so (Fin 3) ℝ)) =
      ((specialOrthogonalCoadjointRepresentation (Fin 3) ℝ).stabilizer ν).comap toSO3 := by
  ext g
  rw [Subgroup.mem_comap, Representation.mem_stabilizer, Representation.mem_stabilizer,
    coadjointRepresentation_comp_suTwoLieEquivSoThree,
    LinearMap.cancel_right suTwoLieEquivSoThree.toLinearEquiv.surjective]

/-! ### Dot-product coordinates -/

/-- *The coadjoint action of $`\operatorname{SU}(2)` is the rotation by its image in
$`\operatorname{SO}(3)`*: $`\operatorname{Ad}^*_g \nu_n = \nu_{\operatorname{toSO3}(g)(n)}` for the
functional $`\nu_n(\operatorname{suTwoEquiv}(x)) = n \cdot x`. -/
@[simp]
theorem coadjointRepresentation_suTwoDualEquiv (g : SU2) (n : Fin 3 → ℝ) :
    coadjointRepresentation g (suTwoDualEquiv n) =
      suTwoDualEquiv ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n) := by
  rw [← soThreeDualEquiv_comp_suTwoLieEquivSoThree, ← soThreeDualEquiv_comp_suTwoLieEquivSoThree,
    coadjointRepresentation_comp_suTwoLieEquivSoThree,
    specialOrthogonalCoadjointRepresentation_soThreeDualEquiv]

/-- *The coadjoint stabilizer of $`\nu_n` in $`\operatorname{SU}(2)`* consists of the elements whose
rotation in $`\operatorname{SO}(3)` fixes {lean}`n`. -/
theorem mem_stabilizer_coadjointRepresentation_suTwoDualEquiv_iff {g : SU2} {n : Fin 3 → ℝ} :
    g ∈ coadjointRepresentation.stabilizer (suTwoDualEquiv n) ↔
      (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ n = n := by
  rw [Representation.mem_stabilizer, coadjointRepresentation_suTwoDualEquiv,
    suTwoDualEquiv.injective.eq_iff]

/-- *The coadjoint orbits of $`\operatorname{SU}(2)` are the spheres about the origin*: in
dot-product coordinates, the coadjoint orbit through $`\nu_m` is the sphere of radius
{lean}`√(m ⬝ᵥ m)`, the same sphere as the coadjoint orbit of $`\operatorname{SO}(3)`. For $`m = 0`
it is the single point $`0`. -/
theorem range_coadjointRepresentation_suTwoDualEquiv (m : Fin 3 → ℝ) :
    Set.range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m)) =
      suTwoDualEquiv '' {p | p ⬝ᵥ p = m ⬝ᵥ m} := by
  rw [← soThreeDualEquiv_comp_suTwoLieEquivSoThree, range_coadjointRepresentation_comp,
    range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv, Set.image_image]
  simp_rw [soThreeDualEquiv_comp_suTwoLieEquivSoThree]

/-- *The coadjoint orbit test of $`\operatorname{SU}(2)`*: in dot-product coordinates, $`\nu_p` lies
on the coadjoint orbit through $`\nu_m` exactly when {lean}`p` and {lean}`m` have the same length.
-/
theorem suTwoDualEquiv_mem_range_coadjointRepresentation_iff {m p : Fin 3 → ℝ} :
    suTwoDualEquiv p ∈ Set.range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m)) ↔
      p ⬝ᵥ p = m ⬝ᵥ m := by
  rw [range_coadjointRepresentation_suTwoDualEquiv, suTwoDualEquiv.injective.mem_set_image,
    Set.mem_ofPred_eq]

/-- *The coadjoint orbits of $`\operatorname{SU}(2)` are symmetric*: $`-\nu` lies on the coadjoint
orbit through {lean}`ν`, since the antipode of a point of a sphere about the origin lies on the same
sphere. -/
theorem neg_mem_range_coadjointRepresentation (ν : Dual ℝ lieAlgebra) :
    -ν ∈ Set.range (fun g ↦ coadjointRepresentation g ν) := by
  obtain ⟨m, rfl⟩ := suTwoDualEquiv.surjective ν
  rw [← map_neg, suTwoDualEquiv_mem_range_coadjointRepresentation_iff, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- *The coadjoint stabilizer of $`\nu_{c e_3}`, $`c \ne 0`, is the maximal torus*
$`T = \{\operatorname{diag}(z, z^{-1})\}` of $`\operatorname{SU}(2)`. -/
theorem stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two {c : ℝ} (hc : c ≠ 0) :
    coadjointRepresentation.stabilizer (suTwoDualEquiv (c • Pi.single 2 1)) = torus := by
  ext g
  rw [mem_stabilizer_coadjointRepresentation_suTwoDualEquiv_iff, mulVec_smul,
    (smul_right_injective _ hc).eq_iff, toSO3_mulVec_single_two_eq_self_iff]

/-- *The torus-fixed covectors of $`\mathfrak{su}(2)^*` are the multiples of $`\nu_{e_3}`*: $`\nu_p`
is fixed by the coadjoint action of every element of the maximal torus $`T` exactly when {lean}`p`
lies on the axis $`\mathbb{R} e_3`. This identifies $`\mathfrak{t}^*` with the $`T`-fixed covectors.
-/
theorem forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff {p : Fin 3 → ℝ} :
    (∀ t ∈ torus, coadjointRepresentation t (suTwoDualEquiv p) = suTwoDualEquiv p) ↔
      ∃ c : ℝ, p = c • Pi.single 2 1 := by
  constructor
  · intro h
    -- The torus element `diag (z, z⁻¹)` with `z² = i` rotates by a quarter turn about `e₃`.
    have hz : ((Circle.exp (Real.pi / 4) : ℂ) ^ 2) = Complex.I := by
      rw [Circle.coe_exp, sq, ← Complex.exp_add]
      convert Complex.exp_pi_div_two_mul_I using 2
      push_cast
      ring
    have hp := h _ (torusHom_mem_torus (Circle.exp (Real.pi / 4)))
    rw [coadjointRepresentation_suTwoDualEquiv, suTwoDualEquiv.injective.eq_iff,
      coe_toSO3_torusHom, hz, Complex.I_re, Complex.I_im] at hp
    -- The quarter turn sends `(p₀, p₁, p₂)` to `(p₁, -p₀, p₂)`, so `p₀ = p₁ = -p₀`.
    have hrot : !![0, 1, 0; -1, 0, 0; 0, 0, 1] *ᵥ p = ![p 1, -p 0, p 2] := by
      ext i
      fin_cases i <;> simp [mulVec, vecHead, vecTail]
    rw [hrot] at hp
    have h0 : p 1 = p 0 := by simpa using congrFun hp 0
    have h1 : -p 0 = p 1 := by simpa using congrFun hp 1
    have hp0 : p 0 = 0 := by linarith
    have hp1 : p 1 = 0 := by linarith
    exact ⟨p 2, by ext i; fin_cases i <;> simp [hp0, hp1]⟩
  · rintro ⟨c, rfl⟩ t ht
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [← stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two hc] at ht
      exact Representation.mem_stabilizer.1 ht

/-- *The coadjoint stabilizer of a nonzero point of $`\mathfrak{su}(2)^*` is a maximal torus*: a
conjugate $`g T g^{-1}` of the diagonal torus. -/
theorem exists_stabilizer_coadjointRepresentation_eq_torus_map_conj {ν : Dual ℝ lieAlgebra}
    (hν : ν ≠ 0) : ∃ g : SU2, coadjointRepresentation.stabilizer ν = torus.map (MulAut.conj g) := by
  obtain ⟨n, rfl⟩ := suTwoDualEquiv.surjective ν
  have hn : n ≠ 0 := by rintro rfl; exact hν (map_zero _)
  -- `ν_n` lies on the coadjoint orbit through `ν_(c e₃)` for `c = √(n ⬝ᵥ n) ≠ 0`.
  have h0 := dotProduct_self_nonneg n
  have hc : √(n ⬝ᵥ n) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (h0.lt_of_ne (Ne.symm (dotProduct_self_eq_zero.not.mpr hn)))
  obtain ⟨g, hg⟩ := (suTwoDualEquiv_mem_range_coadjointRepresentation_iff
    (m := √(n ⬝ᵥ n) • Pi.single 2 1) (p := n)).mpr <| by
      simp [Real.mul_self_sqrt h0]
  refine ⟨g, ?_⟩
  rw [← hg, Representation.stabilizer_conj,
    stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two hc]

/-! ### The kernel of the coadjoint representation -/

/-- *The kernel of the coadjoint representation of $`\operatorname{SU}(2)` is its center
$`\{\pm 1\}`*: an element of $`\operatorname{SU}(2)` acts trivially on $`\mathfrak{su}(2)^*` exactly
when it is central, that is, when its rotation in $`\operatorname{SO}(3)` is the identity. So the
coadjoint representation factors faithfully through the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`. -/
theorem coadjointRepresentation_eq_one_iff (g : SU2) :
    coadjointRepresentation g = 1 ↔ g ∈ Subgroup.center SU2 := by
  rw [← ker_toSO3, MonoidHom.mem_ker]
  constructor
  · intro h
    -- The rotation `toSO3 g` fixes every vector, so it is the identity matrix.
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun n ↦ ?_))
    have hn := LinearMap.congr_fun h (suTwoDualEquiv n)
    rw [coadjointRepresentation_suTwoDualEquiv, one_apply_eq_self,
      suTwoDualEquiv.injective.eq_iff] at hn
    simpa using hn
  · intro h
    refine LinearMap.ext fun ν ↦ ?_
    obtain ⟨n, rfl⟩ := suTwoDualEquiv.surjective ν
    simp [h]

end TauCeti.SU2
