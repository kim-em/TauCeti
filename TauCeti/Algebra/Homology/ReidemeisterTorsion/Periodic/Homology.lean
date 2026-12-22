/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion of a based two-periodic complex with based homology

Let $`C` be a two-periodic complex of vector spaces over a field $`F`, indexed by {lean}`ZMod 2`
with differentials $`d_0 : C_0 \to C_1` and $`d_1 : C_1 \to C_0`, such as a Floer complex graded
only modulo two. Fix ordered bases $`c_0`, $`c_1` of the chain spaces and $`h_0`, $`h_1` of the
homology. The bracket {name}`HomologicalComplex.torsionBracketWithHomology` of a degree $`j` is the
determinant with respect to $`c_j` of a basis $`b_j` of the boundaries, followed by cycles $`z_j`
representing $`h_j` and by lifts $`s_j` of a basis of the boundaries of the other degree. The
torsion of $`C` is the quotient

$`\tau(C, c, h) = [b_1 z_1 s_1 / c_1] \cdot [b_0 z_0 s_0 / c_0]^{-1}`

of the odd bracket by the even one ({forward}`HomologicalComplex.parityTorsionWithHomology`), with
the normalization of {name}`HomologicalComplex.parityTorsion`. It needs no boundedness condition and
is never $`0` ({forward}`HomologicalComplex.parityTorsionWithHomology_ne_zero`), so it keeps a
nonzero scalar for complexes that are not acyclic, where {name}`HomologicalComplex.parityTorsion` is
$`0`. It does not depend on the choices
({forward}`HomologicalComplex.parityTorsionWithHomology_eq`), it is
{name}`HomologicalComplex.parityTorsion` for an acyclic complex
({forward}`HomologicalComplex.parityTorsionWithHomology_eq_parityTorsion`), and replacing the bases
multiplies it by $`[c'_0 / c_0] \cdot [c'_1 / c_1]^{-1}` for the chain bases and by
$`[h'_1 / h_1] \cdot [h'_0 / h_0]^{-1}` for the homology bases, where $`[x / y]` denotes the
determinant of the basis $`x` with respect to the basis $`y`. When both differentials vanish it is
$`[z_1 / c_1] \cdot [z_0 / c_0]^{-1}` for cycles $`z` representing the homology bases
({forward}`HomologicalComplex.parityTorsionWithHomology_of_d_eq_zero`).

## Main declarations

* {forward}`HomologicalComplex.parityTorsionWithHomology`: the torsion $`\tau(C, c, h)` of a
  two-periodic complex.
* {forward}`HomologicalComplex.parityTorsionWithHomology_eq`: the torsion is the quotient of the
  brackets for any boundary bases, representatives and lifts.
* {forward}`HomologicalComplex.parityTorsionWithHomology_ne_zero`: the torsion is nonzero.
* {forward}`HomologicalComplex.parityTorsionWithHomology_eq_parityTorsion`: for an acyclic complex
  it is the torsion of the based acyclic complex.
* {forward}`HomologicalComplex.parityTorsionWithHomology_eq_mul_det` and
  {forward}`HomologicalComplex.parityTorsionWithHomology_eq_mul_det_homology`: the change of the
  torsion under a change of the chain bases and of the homology bases.
* {forward}`HomologicalComplex.parityTorsionWithHomology_of_d_eq_zero`: the torsion of a complex
  whose differentials vanish.

## References

* J. Milnor, _Whitehead torsion_, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, _Introduction to combinatorial torsions_, Birkhäuser 2001, §1.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F]

variable {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i)) {m : ZMod 2 → ℕ}
  (h : ∀ i, Basis (Fin (m i)) F (C.homology i))

variable (C) in
/-- The torsion $`\tau(C, c, h)` of a two-periodic complex of vector spaces with ordered bases
{lean}`c 0` of the even space and {lean}`c 1` of the odd space, and ordered bases {lean}`h 0`,
{lean}`h 1` of its even and odd homology: the quotient
$`[b_1 z_1 s_1 / c_1] \cdot [b_0 z_0 s_0 / c_0]^{-1}` of the odd bracket by the even bracket, for a
choice of bases $`b_0`, $`b_1` of the boundaries, of cycles $`z_0`, $`z_1` representing {lean}`h 0`,
{lean}`h 1`, and of lifts $`s_0`, $`s_1`. The quotient does not depend on these choices
({forward}`parityTorsionWithHomology_eq`). -/
def parityTorsionWithHomology : F :=
  torsionBracketWithHomology c ((ComplexShape.up _).prev_eq' (zero_add 1))
      ((ComplexShape.up _).next_eq' (CharTwo.add_self_eq_zero 1)) (chosenBoundaryBasis C c 0 1)
      (h 1) (chosenCycle C h 1) (chosenCycle_spec C h 1) (chosenBoundaryBasis C c 1 0)
      (chosenBoundaryLift C c 1 0) (chosenBoundaryLift_spec C c 1 0) *
    (torsionBracketWithHomology c ((ComplexShape.up _).prev_eq' (CharTwo.add_self_eq_zero 1))
      ((ComplexShape.up _).next_eq' (zero_add 1)) (chosenBoundaryBasis C c 1 0) (h 0)
      (chosenCycle C h 0) (chosenCycle_spec C h 0) (chosenBoundaryBasis C c 0 1)
      (chosenBoundaryLift C c 0 1) (chosenBoundaryLift_spec C c 0 1))⁻¹

/-- The torsion $`\tau(C, c, h)` of a two-periodic complex is the quotient
$`[b_1 z_1 s_1 / c_1] \cdot [b_0 z_0 s_0 / c_0]^{-1}` of its odd bracket by its even bracket, for
any bases {lean}`b₀` of the even boundaries $`B_0 = im d_1` and {lean}`b₁` of the odd boundaries
$`B_1 = im d_0`, any cycles {lean}`z₀`, {lean}`z₁` representing the homology bases {lean}`h 0`,
{lean}`h 1`, and any lifts {lean}`s₁` of {lean}`b₀` through $`d_1` and {lean}`s₀` of {lean}`b₁`
through $`d_0`. -/
theorem parityTorsionWithHomology_eq {p q : ℕ}
    (b₀ : Basis (Fin p) F (LinearMap.range (C.d 1 0).hom))
    (b₁ : Basis (Fin q) F (LinearMap.range (C.d 0 1).hom))
    (z₀ : Fin (m 0) → C.cycles 0) (hz₀ : ∀ l, C.homologyπ 0 (z₀ l) = h 0 l)
    (z₁ : Fin (m 1) → C.cycles 1) (hz₁ : ∀ l, C.homologyπ 1 (z₁ l) = h 1 l)
    (s₀ : Fin q → C.X 0) (hs₀ : ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l)
    (s₁ : Fin p → C.X 1) (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l) :
    C.parityTorsionWithHomology c h =
      torsionBracketWithHomology c ((ComplexShape.up _).prev_eq' (zero_add 1))
          ((ComplexShape.up _).next_eq' (CharTwo.add_self_eq_zero 1)) b₁ (h 1) z₁ hz₁ b₀ s₁
          hs₁ *
        (torsionBracketWithHomology c ((ComplexShape.up _).prev_eq' (CharTwo.add_self_eq_zero 1))
          ((ComplexShape.up _).next_eq' (zero_add 1)) b₀ (h 0) z₀ hz₀ b₁ s₀ hs₀)⁻¹ := by
  have hp : finrank F (LinearMap.range (C.d 1 0).hom) = p := by
    rw [finrank_eq_card_basis b₀, Fintype.card_fin]
  have hq : finrank F (LinearMap.range (C.d 0 1).hom) = q := by
    rw [finrank_eq_card_basis b₁, Fintype.card_fin]
  -- Reindex the chosen boundary bases to `Fin p` and `Fin q`, then replace them by `b₀` and `b₁`,
  -- the chosen cycles by `z₀` and `z₁`, and the chosen lifts by `s₀` and `s₁`.
  rw [parityTorsionWithHomology,
    ← torsionBracketWithHomology_reindex c _ _ _ (h 1) _ _ _ _ (chosenBoundaryLift_spec C c 1 0)
      hq hp,
    ← torsionBracketWithHomology_reindex c _ _ _ (h 0) _ _ _ _ (chosenBoundaryLift_spec C c 0 1)
      hp hq,
    torsionBracketWithHomology_eq_mul c _ _ b₁ (h 1) z₁ hz₁ b₀ s₁ hs₁,
    torsionBracketWithHomology_eq_mul c _ _ b₀ (h 0) z₀ hz₀ b₁ s₀ hs₀, Basis.det_self,
    Basis.det_self, mul_one, mul_one]
  -- Both brackets are multiplied by the same nonzero product of determinants, which cancels.
  have h₀ := (b₀.isUnit_det ((chosenBoundaryBasis C c 1 0).reindex (finCongr hp))).ne_zero
  have h₁ := (b₁.isUnit_det ((chosenBoundaryBasis C c 0 1).reindex (finCongr hq))).ne_zero
  field_simp

/-- The torsion $`\tau(C, c, h)` of a two-periodic complex is nonzero. -/
theorem parityTorsionWithHomology_ne_zero : C.parityTorsionWithHomology c h ≠ 0 :=
  mul_ne_zero (torsionBracketWithHomology_ne_zero c _ _ _ _ _ _ _ _ _)
    (inv_ne_zero (torsionBracketWithHomology_ne_zero c _ _ _ _ _ _ _ _ _))

/-- For an acyclic two-periodic complex, whose homology bases are necessarily empty, the torsion
$`\tau(C, c, h)` is the torsion {name}`HomologicalComplex.parityTorsion` of the based acyclic
complex. -/
theorem parityTorsionWithHomology_eq_parityTorsion (hC : C.Acyclic) :
    C.parityTorsionWithHomology c h = C.parityTorsion c := by
  rw [parityTorsionWithHomology, parityTorsion_eq hC (chosenBoundaryBasis C c 1 0)
      (chosenBoundaryBasis C c 0 1) (chosenBoundaryLift C c 0 1) (chosenBoundaryLift_spec C c 0 1)
      (chosenBoundaryLift C c 1 0) (chosenBoundaryLift_spec C c 1 0),
    torsionBracketWithHomology_eq_torsionBracket c _ _ _ _ _ _ _ _ _ (hC 1),
    torsionBracketWithHomology_eq_torsionBracket c _ _ _ _ _ _ _ _ _ (hC 0)]

/-- The torsion $`\tau(C, c, h)` of a two-periodic complex whose two differentials vanish: every
element is a cycle and the homology is the whole complex, and $`\tau(C, c, h)` is the quotient
$`[z_1 / c_1] \cdot [z_0 / c_0]^{-1}` of the determinants of the cycles {lean}`z₀`, {lean}`z₁`
representing the homology bases with respect to the chain bases. For instance the complex {lean}`F`
placed in even degree, with the basis $`1` and the homology basis its class, has torsion $`1`,
whereas its torsion {name}`HomologicalComplex.parityTorsion` is $`0`. -/
theorem parityTorsionWithHomology_of_d_eq_zero (hd₀ : C.d 0 1 = 0) (hd₁ : C.d 1 0 = 0)
    (z₀ : Fin (m 0) → C.cycles 0) (hz₀ : ∀ l, C.homologyπ 0 (z₀ l) = h 0 l)
    (z₁ : Fin (m 1) → C.cycles 1) (hz₁ : ∀ l, C.homologyπ 1 (z₁ l) = h 1 l)
    (hn₀ : n 0 = m 0) (hn₁ : n 1 = m 1) :
    C.parityTorsionWithHomology c h =
      (c 1).det (fun l ↦ C.iCycles 1 (z₁ (Fin.cast hn₁ l))) *
        ((c 0).det fun l ↦ C.iCycles 0 (z₀ (Fin.cast hn₀ l)))⁻¹ := by
  -- The boundaries vanish, so the boundary bases and the lifts are empty.
  have : Subsingleton (LinearMap.range (C.d 1 0).hom) := by
    rw [hd₁, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance
  have : Subsingleton (LinearMap.range (C.d 0 1).hom) := by
    rw [hd₀, ModuleCat.hom_zero, LinearMap.range_zero]
    infer_instance
  rw [parityTorsionWithHomology_eq c h (Basis.empty _) (Basis.empty _) z₀ hz₀ z₁ hz₁ Fin.elim0
      (fun l ↦ l.elim0) Fin.elim0 (fun l ↦ l.elim0),
    torsionBracketWithHomology_eq_det_append c _ _ _ _ _ _ _ _ _ (by simpa using hn₁),
    torsionBracketWithHomology_eq_det_append c _ _ _ _ _ _ _ _ _ (by simpa using hn₀)]
  congr 3 <;> ext l <;> simp [Fin.append_left_nil _ _ rfl]

/-- The basis-change formula for the chain bases: replacing the bases $`c_i` of {lean}`C` by $`c'_i`
multiplies the torsion $`\tau(C, c, h)` by $`[c'_0 / c_0] \cdot [c'_1 / c_1]^{-1}`, where
$`[c'_i / c_i]` is the determinant of $`c'_i` with respect to $`c_i`. -/
theorem parityTorsionWithHomology_eq_mul_det (c' : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    C.parityTorsionWithHomology c' h =
      C.parityTorsionWithHomology c h * ((c 0).det (c' 0) * ((c 1).det (c' 1))⁻¹) := by
  -- Compute both torsions with the same boundary bases, cycles and lifts.
  rw [parityTorsionWithHomology_eq (c := c') h (chosenBoundaryBasis C c 1 0)
      (chosenBoundaryBasis C c 0 1) (chosenCycle C h 0) (chosenCycle_spec C h 0)
      (chosenCycle C h 1) (chosenCycle_spec C h 1) (chosenBoundaryLift C c 0 1)
      (chosenBoundaryLift_spec C c 0 1) (chosenBoundaryLift C c 1 0)
      (chosenBoundaryLift_spec C c 1 0),
    parityTorsionWithHomology,
    torsionBracketWithHomology_eq_det_mul c _ _ _ _ _ _ _ _ _ c',
    torsionBracketWithHomology_eq_det_mul c _ _ _ _ _ _ _ _ _ c']
  simp only [← (c 0).det_inv (c' 0), ← (c 1).det_inv (c' 1), Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, mul_inv, inv_inv]
  ring

/-- The basis-change formula for the homology bases: replacing the bases $`h_i` of the homology
$`H_i(C)` by $`h'_i` multiplies the torsion $`\tau(C, c, h)` by
$`[h'_1 / h_1] \cdot [h'_0 / h_0]^{-1}`, where $`[h'_i / h_i]` is the determinant of $`h'_i` with
respect to $`h_i`. -/
theorem parityTorsionWithHomology_eq_mul_det_homology
    (h' : ∀ i, Basis (Fin (m i)) F (C.homology i)) :
    C.parityTorsionWithHomology c h' =
      C.parityTorsionWithHomology c h * ((h 1).det (h' 1) * ((h 0).det (h' 0))⁻¹) := by
  -- Compute both torsions with the same boundary bases and lifts.
  rw [parityTorsionWithHomology, parityTorsionWithHomology,
    torsionBracketWithHomology_eq_mul c _ _ (chosenBoundaryBasis C c 0 1) _ _
      (chosenCycle_spec C h 1) _ _ (chosenBoundaryLift_spec C c 1 0) _ (h' 1),
    torsionBracketWithHomology_eq_mul c _ _ (chosenBoundaryBasis C c 1 0) _ _
      (chosenCycle_spec C h 0) _ _ (chosenBoundaryLift_spec C c 0 1) _ (h' 0)]
  simp only [Basis.det_self, one_mul, mul_one, mul_inv]
  ring

end HomologicalComplex
