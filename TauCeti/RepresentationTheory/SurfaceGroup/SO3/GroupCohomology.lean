/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
public import TauCeti.RepresentationTheory.SurfaceGroup.SO3
import TauCeti.RepresentationTheory.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The deformation cohomology of flat $`\operatorname{SO}(n)`-connections on a closed surface

A tuple $`y = (A_1, B_1, \ldots, A_g, B_g)` of rotations with $`[A_1, B_1] \cdots [A_g, B_g] = 1` is
the holonomy $`\rho : \pi \to \operatorname{SO}(n)`, $`a_j \mapsto A_j^{-1}`,
$`b_j \mapsto B_j^{-1}`, of a flat $`\operatorname{SO}(n)`-connection on the closed oriented surface
of genus $`g`, whose fundamental group is
$`\pi = S^+(g, 0) = \langle a_1, b_1, \ldots, a_g, b_g | a_1^{-1} b_1^{-1} a_1 b_1 \cdots a_g^{-1} b_g^{-1} a_g b_g\rangle`
({forward_lean}`TauCeti.SurfaceGroup.Orientable g 0`). Composing with the adjoint action
$`\operatorname{Ad}_R X = R X R^{\top}` of $`\operatorname{SO}(n)` on its Lie algebra
$`\operatorname{so}(n)` ({name}`TauCeti.specialOrthogonalAdjointRepresentation`) gives the
representation $`\operatorname{so}(n)_{\operatorname{Ad} \rho}` of $`\pi`
({forward}`TauCeti.SpecialOrthogonalDeformation.adjointRepresentation`). Over $`\mathbb{R}`, its
group cohomology is the deformation cohomology of the connection:
$`H^0(\pi, \operatorname{so}(n)_{\operatorname{Ad} \rho})`, the invariants, is the Lie algebra of
the centralizer of the holonomy, the one-cocycles
$`Z^1(\pi, \operatorname{so}(n)_{\operatorname{Ad} \rho})` are the Zariski tangent space of the
representation variety $`\operatorname{Hom}(\pi, \operatorname{SO}(n))` at $`\rho`, and
$`H^1(\pi, \operatorname{so}(n)_{\operatorname{Ad} \rho})` is the tangent space of the moduli of
flat connections at a smooth point.

The invariants are the elements of $`\operatorname{so}(n)` fixed by the adjoint action of every
entry of $`y`
({forward}`TauCeti.SpecialOrthogonalDeformation.mem_invariants_adjointRepresentation_iff`). For
$`n = 3`, over a field $`K` with $`2 \ne 0`, identify $`\operatorname{so}(3)` with $`K^3` by the hat
map ({name}`TauCeti.soThreeEquiv`). The adjoint action is then the rotation of $`K^3`, so the dot
product of $`K^3` is a nondegenerate invariant form on
$`\operatorname{so}(3)_{\operatorname{Ad} \rho}`
({forward}`TauCeti.SpecialOrthogonalDeformation.isInvariantForm_adjointRepresentation_soThreeForm`),
and the dimension formulas for self-dual representations of surface groups give

$`\dim Z^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 3 + \dim H^0`,
$`\dim H^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 6 + 2 \dim H^0`

({forward}`TauCeti.SpecialOrthogonalDeformation.finrank_cocycles₁_adjointRepresentation_add_three`,
{forward}`TauCeti.SpecialOrthogonalDeformation.finrank_H1_adjointRepresentation_add_six`).

*The class $`w_2 \ne 0`.* Lift the entries of $`y` along the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`. The commutator product of the lift is $`1` or
$`-1`; the tuples whose lifts have commutator product $`-1` form the class
{forward_lean}`TauCeti.relationSetSO3 (-1) g` of the flat $`\operatorname{SO}(3)`-bundle with second
Stiefel–Whitney class $`w_2 \ne 0`. For such a tuple the invariants vanish
({forward (full := TauCeti.SpecialOrthogonalDeformation.invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3)}`invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3`,
in the namespace TauCeti.SpecialOrthogonalDeformation). Indeed, the rotation of an element $`g` of
$`\operatorname{SU}(2)` fixes $`u \in \mathbb{R}^3` exactly when $`g` commutes with the traceless
Hermitian matrix {forward_lean (ns := TauCeti.SpecialOrthogonalDeformation)}`pauli u`
({name}`TauCeti.SU2.toSO3_mulVec_eq_self_iff`), and a traceless matrix commuting with every entry of
a lift with commutator product $`-1` is zero
({name}`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`). Hence every flat
$`\operatorname{SO}(3)`-connection in the class $`w_2 \ne 0` is irreducible in the infinitesimal
sense, and

$`\dim Z^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 3`,
$`\dim H^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 6`

({forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3)}`finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3`
and
{forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_H1_adjointRepresentation_of_mem_relationSetSO3)}`finrank_H1_adjointRepresentation_of_mem_relationSetSO3`,
in the namespace TauCeti.SpecialOrthogonalDeformation). This holds without assuming that the
stabilizer of $`y` in $`\operatorname{SO}(3)` is trivial: it is a finite group
({name}`TauCeti.finite_stabilizer_toSO3Tuple`), which may be a Klein four-group
({name}`TauCeti.exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv`), and a finite group
has zero Lie algebra, in accordance with $`H^0 = 0`. In genus one the formulas give $`H^1 = 0` and
$`\dim Z^1 = 3 = \dim \operatorname{SO}(3)`: there the deformations of $`y` are infinitesimal
conjugations.

## Main definitions

* {forward}`TauCeti.SpecialOrthogonalDeformation.adjointRepresentation` applied to $`y` and $`hy`:
  the representation $`\operatorname{so}(n)_{\operatorname{Ad} \rho}` of $`S^+(g, 0)`, with $`a_j`
  acting by $`\operatorname{Ad}(A_j^{-1})` and $`b_j` by $`\operatorname{Ad}(B_j^{-1})`.

## Main results

All declarations are in the namespace TauCeti.SpecialOrthogonalDeformation.

* {forward (full := TauCeti.SpecialOrthogonalDeformation.mem_invariants_adjointRepresentation_iff)}`mem_invariants_adjointRepresentation_iff`:
  the invariants are the elements of $`\operatorname{so}(n)` fixed by the adjoint action of every
  entry of $`y`.
* {forward (full := TauCeti.SpecialOrthogonalDeformation.isInvariantForm_adjointRepresentation_soThreeForm)}`isInvariantForm_adjointRepresentation_soThreeForm`:
  the dot product on $`\operatorname{so}(3)` is invariant.
* {forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_cocycles₁_adjointRepresentation_add_three)}`finrank_cocycles₁_adjointRepresentation_add_three`,
  {forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_H1_adjointRepresentation_add_six)}`finrank_H1_adjointRepresentation_add_six`:
  the dimensions of $`Z^1` and $`H^1` for $`\operatorname{SO}(3)`.
* {forward (full := TauCeti.SpecialOrthogonalDeformation.invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3)}`invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3`:
  in the class $`w_2 \ne 0` the invariants vanish.
* {forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3)}`finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3`,
  {forward (full := TauCeti.SpecialOrthogonalDeformation.finrank_H1_adjointRepresentation_of_mem_relationSetSO3)}`finrank_H1_adjointRepresentation_of_mem_relationSetSO3`:
  in the class $`w_2 \ne 0`, $`\dim Z^1 = 6g - 3` and $`\dim H^1 = 6g - 6`.

## References

* W. M. Goldman, _The symplectic nature of fundamental groups of surfaces_, Advances in Mathematics
  54 (1984), 200–225, §1 (the Zariski tangent space
  $`Z^1(\pi; \mathfrak{g}_{\operatorname{Ad} \rho})` and the dimension of $`H^1`).
* W. M. Goldman, _Topological components of spaces of representations_, Inventiones
  Mathematicae 93 (1988), 557–607, §§2–3 (the obstruction class $`w_2` of an $`\operatorname{SO}(3)`
  representation).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2.
-/

public section

open Matrix LieAlgebra.Orthogonal groupCohomology Module TauCeti.SurfaceGroup
open scoped commutatorElement

namespace TauCeti

namespace SpecialOrthogonalDeformation

section Representation

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {g : ℕ}

/-- *The adjoint representation of the surface group at a flat $`\operatorname{SO}(n)`-connection.*
For a tuple $`y = (A_1, B_1, \ldots, A_g, B_g)` of rotations with
$`[A_1, B_1] \cdots [A_g, B_g] = 1`, the representation
$`\operatorname{so}(n)_{\operatorname{Ad} \rho}` of $`S^+(g, 0)` in which $`a_j` acts by
$`\operatorname{Ad}(A_j^{-1})` and $`b_j` by $`\operatorname{Ad}(B_j^{-1})`: the adjoint
representation of the holonomy $`\rho : a_j \mapsto A_j^{-1}, b_j \mapsto B_j^{-1}`. -/
noncomputable def adjointRepresentation
    (y : Fin g → specialOrthogonalGroup n R × specialOrthogonalGroup n R)
    (hy : commutatorProduct g y = 1) : Representation R (Orientable g 0) (so n R) :=
  (specialOrthogonalAdjointRepresentation n R).comp <|
    Orientable.lift (fun j ↦ (y j).1⁻¹) (fun j ↦ (y j).2⁻¹) Fin.elim0 <|
      (orientableWord_inv_eq_commutatorProduct y).trans hy

variable (y : Fin g → specialOrthogonalGroup n R × specialOrthogonalGroup n R)
  (hy : commutatorProduct g y = 1)

/-- The generator $`a_j` acts by $`\operatorname{Ad}(A_j^{-1})`. -/
@[simp]
theorem adjointRepresentation_a (j : Fin g) :
    adjointRepresentation y hy (Orientable.a g 0 j) =
      specialOrthogonalAdjointRepresentation n R (y j).1⁻¹ := by
  simp [adjointRepresentation]

/-- The generator $`b_j` acts by $`\operatorname{Ad}(B_j^{-1})`. -/
@[simp]
theorem adjointRepresentation_b (j : Fin g) :
    adjointRepresentation y hy (Orientable.b g 0 j) =
      specialOrthogonalAdjointRepresentation n R (y j).2⁻¹ := by
  simp [adjointRepresentation]

/-- The inverse $`a_j^{-1}` acts by $`\operatorname{Ad}(A_j)`. -/
@[simp]
theorem adjointRepresentation_inv_a (j : Fin g) :
    adjointRepresentation y hy (Orientable.a g 0 j)⁻¹ =
      specialOrthogonalAdjointRepresentation n R (y j).1 := by
  simp [adjointRepresentation]

/-- The inverse $`b_j^{-1}` acts by $`\operatorname{Ad}(B_j)`. -/
@[simp]
theorem adjointRepresentation_inv_b (j : Fin g) :
    adjointRepresentation y hy (Orientable.b g 0 j)⁻¹ =
      specialOrthogonalAdjointRepresentation n R (y j).2 := by
  simp [adjointRepresentation]

/-- *The invariants of $`\operatorname{so}(n)_{\operatorname{Ad} \rho}`* are the elements of
$`\operatorname{so}(n)` fixed by the adjoint action of every entry of the tuple. -/
theorem mem_invariants_adjointRepresentation_iff (X : so n R) :
    X ∈ (adjointRepresentation y hy).invariants ↔
      ∀ j, specialOrthogonalAdjointRepresentation n R (y j).1 X = X ∧
        specialOrthogonalAdjointRepresentation n R (y j).2 X = X := by
  -- Invariance is tested on the generators `a_j`, `b_j`, and an operator fixes `X` exactly when
  -- its inverse does.
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ (PresentedGroup.closure_range_of _)]
  have hfix (R' : specialOrthogonalGroup n R) :
      specialOrthogonalAdjointRepresentation n R R'⁻¹ X = X ↔
        specialOrthogonalAdjointRepresentation n R R' X = X := by
    rw [Representation.inv_apply_eq_iff, eq_comm]
  simp only [Set.forall_mem_range]
  constructor
  · intro h j
    exact ⟨(hfix _).1 (by simpa [← Orientable.a_def] using h (.a j)),
      (hfix _).1 (by simpa [← Orientable.b_def] using h (.b j))⟩
  · rintro h (j | j | k)
    · simpa [← Orientable.a_def, hfix] using (h j).1
    · simpa [← Orientable.b_def, hfix] using (h j).2
    · exact k.elim0

end Representation

/-! ### The adjoint representation of $`\operatorname{SO}(3)` -/

section Three

variable {K : Type} [Field K] [NeZero (2 : K)] {g : ℕ}
  (y : Fin g → specialOrthogonalGroup (Fin 3) K × specialOrthogonalGroup (Fin 3) K)
  (hy : commutatorProduct g y = 1)

/-- *The invariants of $`\operatorname{so}(3)_{\operatorname{Ad} \rho}`, in $`K^3`*: the vectors
fixed by every entry of the tuple. -/
theorem soThreeEquiv_mem_invariants_adjointRepresentation_iff (u : Fin 3 → K) :
    soThreeEquiv K u ∈ (adjointRepresentation y hy).invariants ↔
      ∀ j, ((y j).1 : Matrix (Fin 3) (Fin 3) K) *ᵥ u = u ∧
        ((y j).2 : Matrix (Fin 3) (Fin 3) K) *ᵥ u = u := by
  rw [mem_invariants_adjointRepresentation_iff]
  simp [(soThreeEquiv K).injective.eq_iff]

/-- *The dot product is an invariant form on $`\operatorname{so}(3)_{\operatorname{Ad} \rho}`*:
rotations preserve the dot product of $`K^3`. -/
theorem isInvariantForm_adjointRepresentation_soThreeForm :
    TauCeti.Representation.IsInvariantForm (adjointRepresentation y hy) (soThreeForm K) :=
  isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm.comp _

/-- *The framed dimension for $`\operatorname{SO}(3)`*:
$`\dim Z^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) + 3 = 6g + \dim H^0(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho})`.
-/
theorem finrank_cocycles₁_adjointRepresentation_add_three :
    finrank K (cocycles₁ (Rep.of (adjointRepresentation y hy))) + 3 =
      6 * g + finrank K (adjointRepresentation y hy).invariants := by
  have := Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm
    (adjointRepresentation y hy) (isInvariantForm_adjointRepresentation_soThreeForm y hy)
    nondegenerate_soThreeForm
  rw [finrank_so_three] at this
  omega

/-- *The Euler formula for $`\operatorname{SO}(3)`*:
$`\dim H^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) + 6 = 6g + 2 \dim H^0(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho})`.
-/
theorem finrank_H1_adjointRepresentation_add_six :
    finrank K (H1 (Rep.of (adjointRepresentation y hy))) + 6 =
      6 * g + 2 * finrank K (adjointRepresentation y hy).invariants := by
  have := Representation.finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm
    (adjointRepresentation y hy) (isInvariantForm_adjointRepresentation_soThreeForm y hy)
    nondegenerate_soThreeForm
  rw [finrank_so_three] at this
  omega

end Three

/-! ### The class $`w_2 \ne 0` -/

section SecondStiefelWhitney

variable {g : ℕ} {y : Fin g → specialOrthogonalGroup (Fin 3) ℝ × specialOrthogonalGroup (Fin 3) ℝ}
  (hy : commutatorProduct g y = 1)

/-- *Flat $`\operatorname{SO}(3)`-connections in the class $`w_2 \ne 0` are infinitesimally
irreducible*: if the lifts of {lean}`y` to $`\operatorname{SU}(2)` have commutator product $`-1`,
then no nonzero element of $`\operatorname{so}(3)` is fixed by the adjoint action of every entry of
{lean}`y`. -/
theorem invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    (adjointRepresentation y hy).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun X hX ↦ ?_
  obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective X
  obtain ⟨x, hx, rfl⟩ := mem_relationSetSO3.mp h
  simp only [soThreeEquiv_mem_invariants_adjointRepresentation_iff, toSO3Tuple_apply] at hX
  -- `pauli u` is traceless and commutes with every entry of the lift `x`, so it is zero.
  have hpauli : pauli u = 0 :=
    eq_zero_of_commute_relationSet_of_trace_eq_zero (IsPrimitiveRoot.neg_one 0 (by norm_num)) hx
      (pauli u) (fun j ↦ ⟨(SU2.toSO3_mulVec_eq_self_iff.mp (hX j).1).symm,
        (SU2.toSO3_mulVec_eq_self_iff.mp (hX j).2).symm⟩) (trace_pauli u)
  rw [pauli_injective (hpauli.trans (map_zero pauli).symm), map_zero]

/-- *The framed dimension in the class $`w_2 \ne 0`*:
$`\dim Z^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 3`. -/
theorem finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    finrank ℝ (cocycles₁ (Rep.of (adjointRepresentation y hy))) = 6 * g - 3 := by
  have := finrank_cocycles₁_adjointRepresentation_add_three y hy
  rw [invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3 hy h, finrank_bot] at this
  omega

/-- *The deformation space in the class $`w_2 \ne 0` has dimension $`6g - 6`*:
$`\dim H^1(\pi, \operatorname{so}(3)_{\operatorname{Ad} \rho}) = 6g - 6` for every flat
$`\operatorname{SO}(3)`-connection on the bundle with $`w_2 \ne 0`. -/
theorem finrank_H1_adjointRepresentation_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    finrank ℝ (H1 (Rep.of (adjointRepresentation y hy))) = 6 * g - 6 := by
  have := finrank_H1_adjointRepresentation_add_six y hy
  rw [invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3 hy h, finrank_bot] at this
  omega

end SecondStiefelWhitney

end SpecialOrthogonalDeformation

end TauCeti
