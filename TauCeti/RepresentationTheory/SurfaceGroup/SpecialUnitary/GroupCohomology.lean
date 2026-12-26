/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation
import scripts.DocRoles

set_option doc.verso true

/-!
# The deformation complex of the $`\operatorname{SU}(r)` relation is surface group cohomology

Let $`x = (A_1, B_1, \ldots, A_g, B_g)` be a point of the twisted relation set
{forward_lean}`TauCeti.relationSet r ζ g`, so that $`[A_1, B_1] \cdots [A_g, B_g] = \zeta \cdot 1`
with Mathlib's commutators $`[A, B] = A B A^{-1} B^{-1}`. The closed surface group
$`\pi = S^+(g, 0) = \langle a_1, b_1, \ldots, a_g, b_g | a_1^{-1} b_1^{-1} a_1 b_1 \cdots a_g^{-1} b_g^{-1} a_g b_g\rangle`
({forward_lean}`TauCeti.SurfaceGroup.Orientable g 0`) acts on $`\mathfrak{su}(r)` through the
adjoint action of $`x`:

$`a_j \mapsto \operatorname{Ad}(A_j^{-1})`, $`b_j \mapsto \operatorname{Ad}(B_j^{-1})`,
$`\operatorname{Ad}_u Y = u Y u^{-1}`

({forward}`TauCeti.SpecialUnitaryDeformation.adjointRepresentation`). This is well defined because
the relator goes to $`\operatorname{Ad}(\zeta \cdot 1) = 1`: the word $`a^{-1} b^{-1} a b` goes to
$`[A, B]` under $`a \mapsto A^{-1}`, $`b \mapsto B^{-1}`, and scalars act trivially. For
$`\zeta = 1` it is the adjoint representation $`\mathfrak{su}(r)_{\operatorname{Ad} \rho}` of the
holonomy representation $`\rho : \pi \to \operatorname{SU}(r)`, $`a_j \mapsto A_j^{-1}`,
$`b_j \mapsto B_j^{-1}`; for a nontrivial twist $`\rho` is only a projective representation, but its
adjoint representation still is a representation.

This file shows that the deformation complex
$`\mathfrak{su}(r) \xrightarrow{\delta} \mathfrak{su}(r)^{2g} \xrightarrow{L} \mathfrak{su}(r)` of
{module}`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation` computes the group
cohomology of $`\pi` with coefficients in this representation, in degrees zero and one.

* *The Fox map is the linearized relation.* For values $`v` at the generators, the Fox map of the
  relator of $`\pi` ({name}`Representation.foxMap`), the value at the relator of the free cocycle
  with values $`v`, is minus the linearized relation $`L` at the tuple $`(v a_j, v b_j)_j`
  ({forward}`TauCeti.SpecialUnitaryDeformation.foxMap_adjointRepresentation_orientableRelator`). The
  $`j`-th handle contributes the Fox derivative of $`a_j^{-1} b_j^{-1} a_j b_j`, moved by the prefix
  product $`[A_1, B_1] \cdots [A_{j-1}, B_{j-1}]`; these are the four terms of the $`j`-th summand
  of $`L`.
* *$`Z^1`.* Since a one-cocycle of $`\pi` is its tuple of values at the generators, subject to the
  vanishing of the Fox map of the relator ({name}`Representation.presentedCocyclesEquiv`),
  evaluation at the generators identifies $`Z^1(\pi, \mathfrak{su}(r))` with the kernel of $`L`, the
  space of first-order deformations of $`x` preserving the commutator product
  ({forward}`TauCeti.SpecialUnitaryDeformation.surfaceCocyclesEquiv`).
* *$`B^1`.* The degree-zero coboundary $`\delta` of the deformation complex is the coboundary
  $`Y \mapsto (h \mapsto h \cdot Y - Y)` read at the generators, so the equivalence carries the
  infinitesimal conjugations onto the coboundaries $`B^1(\pi, \mathfrak{su}(r))`
  ({forward}`TauCeti.SpecialUnitaryDeformation.coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff`), and
  it descends to a linear equivalence between the first deformation cohomology $`Z^1 / B^1`
  ({name}`TauCeti.SpecialUnitaryDeformation.SurfaceH1`) and the group cohomology
  $`H^1(\pi, \mathfrak{su}(r))` ({forward}`TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`).
* *$`H^0`.* The kernel of $`\delta`, the trace-free infinitesimal centralizer of $`x`, is the space
  of invariants of the representation
  ({forward}`TauCeti.SpecialUnitaryDeformation.invariants_adjointRepresentation`).

So the kernel of $`L` is the Zariski tangent space
$`Z^1(\pi_1\Sigma; \mathfrak{su}(r)_{\operatorname{Ad} \rho})` of the framed representation variety
at $`x`, as in Goldman's description of the tangent spaces of $`\operatorname{Hom}(\pi_1\Sigma, K)`,
and the dimension formulas proved there by the trace pairing are those of the group cohomology of
surface groups in {module}`TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup`.

## Main definitions

All declarations are in the namespace TauCeti.SpecialUnitaryDeformation.

* {forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`adjointRepresentation x`: the
  representation of $`S^+(g, 0)` on $`\mathfrak{su}(r)` with $`a_j` acting by
  $`\operatorname{Ad}(A_j^{-1})` and $`b_j` by $`\operatorname{Ad}(B_j^{-1})`.
* {forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`surfaceCocyclesEquiv x`: the linear
  equivalence between the kernel of the linearized relation and $`Z^1(S^+(g, 0), \mathfrak{su}(r))`.
* {forward_lean (ns := TauCeti.SpecialUnitaryDeformation)}`surfaceH1Equiv x`: the linear equivalence
  between the first deformation cohomology and $`H^1(S^+(g, 0), \mathfrak{su}(r))`.

## Main results

* {forward (full := TauCeti.SpecialUnitaryDeformation.foxMap_adjointRepresentation_orientableRelator)}`foxMap_adjointRepresentation_orientableRelator`:
  the Fox map of the surface relator is minus the linearized relation.
* {forward (full := TauCeti.SpecialUnitaryDeformation.coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff)}`coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff`:
  the equivalence matches infinitesimal conjugations with coboundaries.
* {forward (full := TauCeti.SpecialUnitaryDeformation.invariants_adjointRepresentation)}`invariants_adjointRepresentation`:
  the invariants are the kernel of $`\delta`.

## References

* W. M. Goldman, _The symplectic nature of fundamental groups of surfaces_, Advances in Mathematics
  54 (1984), 200–225, §1.2–§1.4 (the Zariski tangent space
  $`Z^1(\pi; \mathfrak{g}_{\operatorname{Ad} \rho})` and its cohomology) and §3.
* R. H. Fox, _Free differential calculus. I. Derivation in the free group ring_, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

open Matrix CategoryTheory groupCohomology TauCeti.SurfaceGroup
open scoped commutatorElement

namespace TauCeti

namespace SpecialUnitaryDeformation

variable {r g : ℕ} {ζ : ℂ}

/-! ### The adjoint representation of the surface group -/

/-- The holonomy of a tuple {lean}`x` on the free group of the surface: $`a_j \mapsto A_j^{-1}`,
$`b_j \mapsto B_j^{-1}`. -/
private noncomputable def freeHolonomy
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    FreeGroup (OrientableGenerator g 0) →* specialUnitaryGroup (Fin r) ℂ :=
  FreeGroup.lift fun
    | .a j => (x j).1⁻¹
    | .b j => (x j).2⁻¹
    | .peripheral k => k.elim0

private theorem freeHolonomy_of_a
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (FreeGroup.of (.a j)) = (x j).1⁻¹ :=
  FreeGroup.lift_apply_of

private theorem freeHolonomy_of_b
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (FreeGroup.of (.b j)) = (x j).2⁻¹ :=
  FreeGroup.lift_apply_of

private theorem freeHolonomy_orientableHandle
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (orientableHandle g 0 j) = ⁅(x j).1, (x j).2⁆ := by
  simp [map_orientableHandle, freeHolonomy_of_a, freeHolonomy_of_b, commutatorElement_def]

/-- The holonomy of the product of the first {lean}`n` handles is the prefix product of the first
{lean}`n` commutators. -/
private theorem freeHolonomy_prod_take
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (n : ℕ) :
    freeHolonomy x ((List.ofFn (orientableHandle g 0)).take n).prod = commutatorPrefix x n := by
  rw [map_list_prod, List.map_take, List.map_ofFn, commutatorPrefix_def,
    show freeHolonomy x ∘ orientableHandle g 0 = fun j ↦ ⁅(x j).1, (x j).2⁆ from
      funext (freeHolonomy_orientableHandle x)]

/-- *The adjoint representation of the surface group at a point of the relation set.* For
$`x = (A_1, B_1, \ldots, A_g, B_g)` with $`[A_1, B_1] \cdots [A_g, B_g] = \zeta \cdot 1`, the
representation of $`S^+(g, 0)` on $`\mathfrak{su}(r)` in which $`a_j` acts by
$`\operatorname{Ad}(A_j^{-1})` and $`b_j` by $`\operatorname{Ad}(B_j^{-1})`. The relator acts by
$`\operatorname{Ad}(\zeta \cdot 1) = 1`. -/
noncomputable def adjointRepresentation (x : relationSet r ζ g) :
    Representation ℝ (Orientable g 0) (specialUnitaryLieAlgebra (Fin r)) :=
  (Units.coeHom _).comp <| Orientable.lift
    (fun j ↦ (specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits (x.val j).1⁻¹)
    (fun j ↦ (specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits (x.val j).2⁻¹)
    Fin.elim0 <| by
      rw [Subsingleton.elim Fin.elim0
          ((specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits ∘ Fin.elim0),
        Function.comp_def, ← map_orientableWord, orientableWord_inv_eq_commutatorProduct]
      exact Units.ext (specialUnitaryGroupAdjointRepresentation_eq_one_of_coe_eq_smul_one
        (mem_relationSet.mp x.property))

/-- The generator $`a_j` acts by $`\operatorname{Ad}(A_j^{-1})`. -/
theorem adjointRepresentation_a (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.a g 0 j) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1⁻¹ := by
  rw [adjointRepresentation, MonoidHom.comp_apply, Orientable.lift_a, Units.coeHom_apply,
    MonoidHom.coe_toHomUnits]

/-- The generator $`b_j` acts by $`\operatorname{Ad}(B_j^{-1})`. -/
theorem adjointRepresentation_b (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.b g 0 j) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).2⁻¹ := by
  rw [adjointRepresentation, MonoidHom.comp_apply, Orientable.lift_b, Units.coeHom_apply,
    MonoidHom.coe_toHomUnits]

/-- The inverse $`a_j^{-1}` acts by $`\operatorname{Ad}(A_j)`. -/
theorem adjointRepresentation_inv_a (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.a g 0 j)⁻¹ =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1 := by
  rw [adjointRepresentation, MonoidHom.comp_apply, map_inv, Orientable.lift_a, ← map_inv,
    Units.coeHom_apply, MonoidHom.coe_toHomUnits, inv_inv]

/-- The inverse $`b_j^{-1}` acts by $`\operatorname{Ad}(B_j)`. -/
theorem adjointRepresentation_inv_b (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.b g 0 j)⁻¹ =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).2 := by
  rw [adjointRepresentation, MonoidHom.comp_apply, map_inv, Orientable.lift_b, ← map_inv,
    Units.coeHom_apply, MonoidHom.coe_toHomUnits, inv_inv]

/-- The adjoint representation pulled back to the free group is the adjoint action of the
holonomy. -/
private theorem adjointRepresentation_comp_mk (x : relationSet r ζ g) :
    (adjointRepresentation x).comp (PresentedGroup.mk _) =
      (specialUnitaryGroupAdjointRepresentation (Fin r)).comp (freeHolonomy x.val) :=
  -- `PresentedGroup.mk _ (FreeGroup.of s)` is the generator `PresentedGroup.of s` by definition.
  FreeGroup.ext_hom _ _ fun
    | .a j => (congrArg _ (Orientable.a_def g 0 j).symm).trans <|
        (adjointRepresentation_a x j).trans (congrArg _ (freeHolonomy_of_a x.val j).symm)
    | .b j => (congrArg _ (Orientable.b_def g 0 j).symm).trans <|
        (adjointRepresentation_b x j).trans (congrArg _ (freeHolonomy_of_b x.val j).symm)
    | .peripheral k => k.elim0

private theorem adjointRepresentation_mk (x : relationSet r ζ g)
    (w : FreeGroup (OrientableGenerator g 0)) :
    adjointRepresentation x (PresentedGroup.mk _ w) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (freeHolonomy x.val w) :=
  DFunLike.congr_fun (adjointRepresentation_comp_mk x) w

/-- The generator $`a_j` acts on $`\mathfrak{su}(r)` by $`Y \mapsto A_j^{-1} Y A_j`. -/
@[simp]
theorem coe_adjointRepresentation_a_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.a g 0 j) Y : Matrix (Fin r) (Fin r) ℂ) =
      star ((x.val j).1 : Matrix (Fin r) (Fin r) ℂ) * Y * (x.val j).1 := by
  rw [adjointRepresentation_a, coe_specialUnitaryGroupAdjointRepresentation_apply]
  simp [← Matrix.star_eq_inv]

/-- The generator $`b_j` acts on $`\mathfrak{su}(r)` by $`Y \mapsto B_j^{-1} Y B_j`. -/
@[simp]
theorem coe_adjointRepresentation_b_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.b g 0 j) Y : Matrix (Fin r) (Fin r) ℂ) =
      star ((x.val j).2 : Matrix (Fin r) (Fin r) ℂ) * Y * (x.val j).2 := by
  rw [adjointRepresentation_b, coe_specialUnitaryGroupAdjointRepresentation_apply]
  simp [← Matrix.star_eq_inv]

/-- The inverse $`a_j^{-1}` acts on $`\mathfrak{su}(r)` by $`Y \mapsto A_j Y A_j^{-1}`. -/
@[simp]
theorem coe_adjointRepresentation_inv_a_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.a g 0 j)⁻¹ Y : Matrix (Fin r) (Fin r) ℂ) =
      (x.val j).1 * Y * star ((x.val j).1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [adjointRepresentation_inv_a, coe_specialUnitaryGroupAdjointRepresentation_apply]

/-- The inverse $`b_j^{-1}` acts on $`\mathfrak{su}(r)` by $`Y \mapsto B_j Y B_j^{-1}`. -/
@[simp]
theorem coe_adjointRepresentation_inv_b_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.b g 0 j)⁻¹ Y : Matrix (Fin r) (Fin r) ℂ) =
      (x.val j).2 * Y * star ((x.val j).2 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [adjointRepresentation_inv_b, coe_specialUnitaryGroupAdjointRepresentation_apply]

/-! ### The Fox map of the relator -/

/-- The linearized relation as a sum of adjoint actions. -/
private theorem commutatorProductLinearizationSpecialUnitary_eq_sum
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    commutatorProductLinearizationSpecialUnitary x w = ∑ j : Fin g,
      (specialUnitaryGroupAdjointRepresentation (Fin r) (commutatorPrefix x j * (x j).1) (w j).1 -
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x j * (x j).1 * (x j).2) (w j).1 +
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x j * (x j).1 * (x j).2) (w j).2 -
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x (j + 1) * (x j).2) (w j).2) := by
  apply Subtype.ext
  simp only [coe_commutatorProductLinearizationSpecialUnitary_apply,
    commutatorProductLinearization_apply, AddSubmonoidClass.coe_finsetSum,
    AddSubgroupClass.coe_sub, AddMemClass.coe_add,
    coe_specialUnitaryGroupAdjointRepresentation_apply]

/-- The Fox derivative of the {lean}`j`-th handle $`a_j^{-1} b_j^{-1} a_j b_j`, for the adjoint
representation. -/
private theorem foxMap_orientableHandle (x : relationSet r ζ g) (j : Fin g)
    (v : OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) :
    Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableHandle g 0 j) v =
      specialUnitaryGroupAdjointRepresentation (Fin r)
          ((x.val j).1 * (x.val j).2 * (x.val j).1⁻¹) (v (.b j)) +
        specialUnitaryGroupAdjointRepresentation (Fin r) ((x.val j).1 * (x.val j).2) (v (.a j)) -
        specialUnitaryGroupAdjointRepresentation (Fin r) ((x.val j).1 * (x.val j).2) (v (.b j)) -
        specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1 (v (.a j)) := by
  rw [Representation.foxMap_apply, Representation.freeCocycle_orientableHandle]
  simp only [adjointRepresentation_a, adjointRepresentation_inv_a, adjointRepresentation_inv_b,
    ← mul_apply_eq_comp, ← map_mul, mul_assoc]
  abel

/-- *The Fox map of the surface relator is minus the linearized relation.* For values {lean}`v` at
the generators of $`S^+(g, 0)`, the value at the relator
$`a_1^{-1} b_1^{-1} a_1 b_1 \cdots a_g^{-1} b_g^{-1} a_g b_g` of the free cocycle with values
{lean}`v`, for the adjoint representation of {lean}`x`, is $`-L(\xi, \eta)` with $`\xi_j = v a_j`
and $`\eta_j = v b_j`. -/
theorem foxMap_adjointRepresentation_orientableRelator (x : relationSet r ζ g)
    (v : OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) :
    Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableRelator g 0) v =
      -commutatorProductLinearizationSpecialUnitary x.val fun j ↦ (v (.a j), v (.b j)) := by
  -- Expand the relator as the product of the handles and apply the product rule.
  rw [congrArg (fun w ↦ Representation.foxMap _ w v) (orientableRelator_zero_eq_prod g),
    Representation.foxMap_prod_ofFn, commutatorProductLinearizationSpecialUnitary_eq_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MonoidHom.comp_apply, adjointRepresentation_mk, freeHolonomy_prod_take,
    foxMap_orientableHandle]
  -- The last term of `L` is conjugated by `p_(j+1) B_j = p_j A_j B_j A_j⁻¹`.
  have hd : commutatorPrefix x.val (j + 1) * (x.val j).2 =
      commutatorPrefix x.val j * ((x.val j).1 * (x.val j).2 * (x.val j).1⁻¹) := by
    rw [commutatorPrefix_succ, commutatorElement_def]
    group
  simp only [map_add, map_sub, ← mul_apply_eq_comp, ← map_mul, hd, mul_assoc]
  abel

/-! ### One-cocycles -/

private theorem ker_foxMap_eq (x : relationSet r ζ g) :
    LinearMap.ker (Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableRelator g 0)) =
      (surfaceCocycles x).map ((OrientableGenerator.piLinearEquiv ℝ
        (specialUnitaryLieAlgebra (Fin r)) g 0).trans LinearEquiv.prodUnique).symm.toLinearMap := by
  ext v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearMap.mem_ker,
    foxMap_adjointRepresentation_orientableRelator, neg_eq_zero, LinearMap.mem_ker,
    LinearEquiv.trans_apply, OrientableGenerator.piLinearEquiv_apply, LinearEquiv.prodUnique_apply]

/-- *The first-order deformations of {lean}`x` are the one-cocycles of the surface group.*
Evaluation at the generators $`a_j`, $`b_j` identifies $`Z^1(S^+(g, 0), \mathfrak{su}(r))`, for the
adjoint representation of {lean}`x`, with the kernel of the linearized relation $`L` on
$`\mathfrak{su}(r)^{2g}`. This is the inverse map, sending $`(\xi, \eta)` to the cocycle with values
$`\xi_j` at $`a_j` and $`\eta_j` at $`b_j`. -/
noncomputable def surfaceCocyclesEquiv (x : relationSet r ζ g) :
    surfaceCocycles x ≃ₗ[ℝ] cocycles₁ (Rep.of (adjointRepresentation x)) :=
  (LinearEquiv.ofSubmodules
      ((OrientableGenerator.piLinearEquiv ℝ _ g 0).trans LinearEquiv.prodUnique).symm _ _
      (ker_foxMap_eq x).symm).trans <|
    (LinearEquiv.ofEq _ _ (iInf_singleton (b := orientableRelator g 0)
      (f := fun w ↦ LinearMap.ker (Representation.foxMap
        ((adjointRepresentation x).comp (PresentedGroup.mk _)) w))).symm).trans
      (Representation.presentedCocyclesEquiv (adjointRepresentation x)).symm

/-- The cocycle of a deformation $`(\xi, \eta)` takes the value $`\xi_j` at $`a_j`. -/
@[simp]
theorem surfaceCocyclesEquiv_apply_a (x : relationSet r ζ g) (w : surfaceCocycles x)
    (j : Fin g) : surfaceCocyclesEquiv x w (Orientable.a g 0 j) = (w.val j).1 := by
  simp [surfaceCocyclesEquiv, Orientable.a_def]

/-- The cocycle of a deformation $`(\xi, \eta)` takes the value $`\eta_j` at $`b_j`. -/
@[simp]
theorem surfaceCocyclesEquiv_apply_b (x : relationSet r ζ g) (w : surfaceCocycles x)
    (j : Fin g) : surfaceCocyclesEquiv x w (Orientable.b g 0 j) = (w.val j).2 := by
  simp [surfaceCocyclesEquiv, Orientable.b_def]

/-- The deformation of a one-cocycle {lean}`f` is the tuple $`(f a_j, f b_j)_j` of its values at the
generators. -/
@[simp]
theorem coe_surfaceCocyclesEquiv_symm_apply (x : relationSet r ζ g)
    (f : cocycles₁ (Rep.of (adjointRepresentation x))) (j : Fin g) :
    ((surfaceCocyclesEquiv x).symm f).val j = (f (Orientable.a g 0 j), f (Orientable.b g 0 j)) := by
  conv_rhs => rw [← (surfaceCocyclesEquiv x).apply_symm_apply f]
  rw [surfaceCocyclesEquiv_apply_a, surfaceCocyclesEquiv_apply_b]

/-! ### Coboundaries and first cohomology -/

/-- *Infinitesimal conjugations are coboundaries.* The cocycle of the infinitesimal conjugation
$`\delta Y` is the coboundary $`h \mapsto h \cdot Y - Y`. -/
theorem coe_surfaceCocyclesEquiv_surfaceCoboundary (x : relationSet r ζ g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (surfaceCocyclesEquiv x (surfaceCoboundary x Y) : Orientable g 0 → _) =
      (d₀₁ (Rep.of (adjointRepresentation x))).hom Y := by
  suffices h : surfaceCocyclesEquiv x (surfaceCoboundary x Y) =
      ⟨_, d₀₁_apply_mem_cocycles₁ Y⟩ from
    (congrArg DFunLike.coe h).trans (cocycles₁.coe_mk _ _)
  -- Both are cocycles, so it suffices to compare them at the generators.
  refine cocycles₁_ext_of_closure_eq_top (PresentedGroup.closure_range_of _) ?_
  rintro _ ⟨s, rfl⟩
  refine Subtype.ext ?_
  rcases s with j | j | k
  · rw [← Orientable.a_def, surfaceCocyclesEquiv_apply_a, cocycles₁.coe_mk, d₀₁_hom_apply]
    simp
  · rw [← Orientable.b_def, surfaceCocyclesEquiv_apply_b, cocycles₁.coe_mk, d₀₁_hom_apply]
    simp
  · exact k.elim0

/-- *The equivalence matches infinitesimal conjugations with coboundaries*: the cocycle of a
deformation {lean}`w` of {lean}`x` is a coboundary exactly when {lean}`w` is tangent to the
conjugation orbit of {lean}`x`. -/
theorem coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff (x : relationSet r ζ g)
    (w : surfaceCocycles x) :
    ⇑(surfaceCocyclesEquiv x w) ∈ coboundaries₁ (Rep.of (adjointRepresentation x)) ↔
      w ∈ LinearMap.range (surfaceCoboundary x) := by
  rw [coboundaries₁, LinearMap.mem_range, LinearMap.mem_range]
  refine exists_congr fun Y ↦ ?_
  rw [← coe_surfaceCocyclesEquiv_surfaceCoboundary, DFunLike.coe_fn_eq,
    (surfaceCocyclesEquiv x).injective.eq_iff]

private theorem ker_H1π_comp_surfaceCocyclesEquiv (x : relationSet r ζ g) :
    LinearMap.ker ((H1π (Rep.of (adjointRepresentation x))).hom ∘ₗ
      (surfaceCocyclesEquiv x).toLinearMap) = LinearMap.range (surfaceCoboundary x) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, H1π_eq_zero_iff,
    coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff]

private theorem surjective_H1π_comp_surfaceCocyclesEquiv (x : relationSet r ζ g) :
    Function.Surjective ((H1π (Rep.of (adjointRepresentation x))).hom ∘ₗ
      (surfaceCocyclesEquiv x).toLinearMap) := by
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp (surfaceCocyclesEquiv x).surjective

/-- *The first deformation cohomology is the first cohomology of the surface group.* The equivalence
{name}`TauCeti.SpecialUnitaryDeformation.surfaceCocyclesEquiv` descends to a linear equivalence
between $`Z^1 / B^1`, the first-order deformations of {lean}`x` modulo infinitesimal conjugations,
and $`H^1(S^+(g, 0), \mathfrak{su}(r))` for the adjoint representation of {lean}`x`. -/
noncomputable def surfaceH1Equiv (x : relationSet r ζ g) :
    SurfaceH1 x ≃ₗ[ℝ] H1 (Rep.of (adjointRepresentation x)) :=
  (Submodule.quotEquivOfEq _ _ (ker_H1π_comp_surfaceCocyclesEquiv x).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_H1π_comp_surfaceCocyclesEquiv x))

@[simp]
theorem surfaceH1Equiv_mk (x : relationSet r ζ g) (w : surfaceCocycles x) :
    surfaceH1Equiv x (Submodule.Quotient.mk w) =
      H1π (Rep.of (adjointRepresentation x)) (surfaceCocyclesEquiv x w) := by
  simp [surfaceH1Equiv]

/-! ### Invariants -/

/-- The infinitesimal conjugation $`\delta Y` vanishes exactly when the coboundary
$`h \mapsto h \cdot Y - Y` does. -/
private theorem surfaceCoboundary_eq_zero_iff (x : relationSet r ζ g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    surfaceCoboundary x Y = 0 ↔ (d₀₁ (Rep.of (adjointRepresentation x))).hom Y = 0 := by
  rw [← coe_surfaceCocyclesEquiv_surfaceCoboundary, ← cocycles₁.val_eq_coe,
    Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- *The invariants are the infinitesimal centralizer.* The elements of $`\mathfrak{su}(r)` fixed by
the adjoint representation of {lean}`x` form the kernel of the coboundary $`\delta`, the trace-free
matrices commuting with every entry of {lean}`x`
({name}`TauCeti.mem_ker_commutatorProductCoboundary_iff`).
-/
theorem invariants_adjointRepresentation (x : relationSet r ζ g) :
    (adjointRepresentation x).invariants = LinearMap.ker (commutatorProductCoboundary x.val) := by
  ext Y
  rw [← Rep.of_ρ _ (adjointRepresentation x), ← d₀₁_ker_eq_invariants, LinearMap.mem_ker,
    LinearMap.mem_ker, ← surfaceCoboundary_eq_zero_iff, ← Submodule.coe_eq_zero,
    coe_surfaceCoboundary_apply]

end SpecialUnitaryDeformation

end TauCeti
