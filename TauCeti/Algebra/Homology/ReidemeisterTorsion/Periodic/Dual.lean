/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.ModuleCat
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.SignRefined
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Transpose
import TauCeti.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality and parity shift of the torsions of a two-periodic complex

Let $`C` be a two-periodic complex of modules over a commutative ring $`A`, graded by
{lean}`ZMod 2`, with ordered bases $`c(i)`, and let $`f \colon A \to Q` be a ring homomorphism into
a reduced Artinian ring, such as the total ring of fractions of a Novikov ring. The componentwise
torsion {name}`HomologicalComplex.componentwiseParityTorsion` of $`c` and $`f` is the element of
$`Q` whose component in each residue field $`Q / m` is the torsion of the coordinate base change of
$`C` to that field; the component is $`0` exactly where that base change is not acyclic.

Over a field, the torsion of the based dual complex is the inverse of the torsion
({name}`HomologicalComplex.parityTorsion_eq_inv_of_toMatrix_eq_transpose`), and an odd parity shift
inverts the torsion up to the sign $`(-1)^n_0`, where $`n_0` is the rank of the even term
({name}`HomologicalComplex.parityTorsion_shift_of_odd`). In $`Q` these become formulas for the
componentwise inverse $`x \mapsto x^+` of $`Q` ({name}`IsArtinianRing.componentwiseInv`), which
inverts the nonzero field components and keeps the zero ones. It is not {name}`Ring.inverse`, which
sends every non-unit to $`0`: a complex acyclic over one field component of $`Q` and not over
another has torsion of the form $`(a, 0)`, and its dual has torsion $`(a^{-1}, 0)`, not $`0`
({name}`IsArtinianRing.componentwiseInv_prodMk`).

* *Duality.* Let $`D` be a based two-periodic complex over $`A'` whose differentials have, in the
  bases $`e(i)`, the transposes of the images under $`h \colon A \to A'` of the matrices of the
  differentials of $`C` in the opposite directions. This is the coordinate form of the dual complex,
  with the dual bases, read through a change of coefficients $`h` such as the involution
  $`g \mapsto g^{-1}` of a group ring. Then the componentwise torsion of $`D` along $`f` is the
  componentwise inverse of that of $`C` along $`f \circ h`
  ({forward}`HomologicalComplex.componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`).
* *Parity shift.* Shifting by an even integer $`k`, with the bases $`c(i + k)` of
  $`C[\![k]\!]_i = C_{i+k}`, does not change the componentwise torsion
  ({forward}`HomologicalComplex.componentwiseParityTorsion_shift_of_even`), while an odd shift
  multiplies the componentwise inverse by $`(-1)^n_0`
  ({forward}`HomologicalComplex.componentwiseParityTorsion_shift_of_odd`).

Torsions of Floer–Novikov complexes are well defined only modulo signed deck monomials
({name}`TauCeti.TorsionClass`), and the componentwise inverse descends to these classes
({name}`TauCeti.TorsionClass.componentwiseInv`). On classes the sign of an odd shift disappears: the
class of the torsion of an odd shift is the componentwise inverse of the class of the torsion
({forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_shift_of_odd`).

The sign-refined torsion $`\tau'(C) = (-1)^{r_0 r_1} \cdot \tau(C)`
({name}`HomologicalComplex.signRefinedParityTorsion`), where $`r_0` and $`r_1` are the ranks of the
two differentials, obeys the same two laws. Transposition and an odd shift exchange $`r_0` and
$`r_1`, and an even shift keeps them, so the refining sign is the same on both sides of each
formula:

* the sign-refined torsion of the dual complex is the inverse of the sign-refined torsion, over a
  field ({forward}`HomologicalComplex.signRefinedParityTorsion_eq_inv_of_toMatrix_eq_transpose`) and
  componentwise (in the namespace {name}`HomologicalComplex`,
  {forward (full := HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose)}`componentwiseSignRefinedParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`);
* an even shift does not change it, and an odd shift inverts it up to the sign $`(-1)^n_0`
  ({forward}`HomologicalComplex.signRefinedParityTorsion_shift_of_even`,
  {forward}`HomologicalComplex.signRefinedParityTorsion_shift_of_odd`, and their componentwise
  forms). The sign $`(-1)^n_0` is the same in every field component, so on classes modulo signed
  deck monomials an odd shift is the componentwise inverse
  ({forward}`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`).

## Main results

* {forward}`HomologicalComplex.componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`:
  the componentwise torsion of the dual complex is the componentwise inverse of the torsion.
* {forward}`HomologicalComplex.componentwiseParityTorsion_shift_of_even`,
  {forward}`HomologicalComplex.componentwiseParityTorsion_shift_of_odd`: the componentwise torsion
  of a parity shift.
* {forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_shift_of_odd`: modulo signed deck
  monomials, an odd shift takes the componentwise inverse of the torsion class.
* {forward}`HomologicalComplex.signRefinedParityTorsion_eq_inv_of_toMatrix_eq_transpose` and, in the
  namespace {name}`HomologicalComplex`,
  {forward (full := HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose)}`componentwiseSignRefinedParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`:
  the sign-refined torsion of the dual complex.
* {forward}`HomologicalComplex.signRefinedParityTorsion_shift_of_even`,
  {forward}`HomologicalComplex.signRefinedParityTorsion_shift_of_odd`,
  {forward}`HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_even`,
  {forward}`HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd`,
  {forward}`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`: the
  sign-refined torsion of a parity shift.

## References

* J. Milnor, _Whitehead torsion_, Bull. Amer. Math. Soc. 72 (1966), §3 (the torsion of the dual
  complex).
* V. Turaev, _Introduction to combinatorial torsions_, Birkhäuser 2001, §I.1 and §I.3 (duality of
  torsions over products of fields) and §I.18 (the sign-refined torsion, its duality and its
  behaviour under shifts).
* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions of a Novikov ring, with zero components).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (torsion of two-periodic Floer–Novikov complexes).
-/

public section

open CategoryTheory Module
open scoped Matrix

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A A' Q : Type*} [CommRing A] [CommRing A'] [CommRing Q] [IsArtinianRing Q]
  [IsReduced Q] {n : ZMod 2 → ℕ}

/-! ### The dual complex -/

section Dual

variable {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {D : HomologicalComplex (ModuleCat A') (ComplexShape.up (ZMod 2))}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {e : ∀ i, Basis (Fin (n i)) A' (D.X i)}

/-- *The componentwise torsion of the dual complex.* Let $`(D, e)` be a based two-periodic complex
over {lean}`A'` whose differentials have the transposes of the images under {lean}`h : A →+* A'` of
the matrices of the differentials of $`(C, c)` in the opposite directions, as the dual complex in
the dual bases does. Then the componentwise torsion of {lean}`D` along {lean}`f : A' →+* Q` is the
componentwise inverse of the componentwise torsion of {lean}`C` along $`f \circ h`: each component
on which {lean}`C` is acyclic is inverted, and the others stay $`0`. -/
theorem componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose (h : A →+* A')
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      ((LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom).map h)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      ((LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom).map h)ᵀ)
    (f : A' →+* Q) :
    D.componentwiseParityTorsion e f =
      IsArtinianRing.componentwiseInv (C.componentwiseParityTorsion c (f.comp h)) := by
  refine (eq_componentwiseParityTorsion_iff.2 fun m ↦ ?_).symm
  rw [IsArtinianRing.mk_componentwiseInv, mk_componentwiseParityTorsion]
  -- In each residue field the base changes have transposed matrices, so the field case applies.
  refine (parityTorsion_eq_inv_of_toMatrix_eq_transpose ?_ ?_).symm <;>
    simp only [toMatrix_matrixBaseChange_d, h₀₁, h₁₀, Matrix.transpose_map, Matrix.map_map,
      RingHom.coe_comp, Function.comp_assoc]

/-- *The sign-refined torsion of the dual complex.* Over a field, if the differentials of $`(D, e)`
have the transposes of the matrices of the differentials of $`(C, c)` in the opposite directions,
then the sign-refined torsion of {lean}`D` is the inverse of that of {lean}`C`, with no sign:
transposition exchanges the ranks $`r_0` and $`r_1` of the two differentials, so the sign
$`(-1)^{r_0 r_1}` is the same on both sides. -/
theorem signRefinedParityTorsion_eq_inv_of_toMatrix_eq_transpose {F : Type*} [Field F]
    {C D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
    {c : ∀ i, Basis (Fin (n i)) F (C.X i)} {e : ∀ i, Basis (Fin (n i)) F (D.X i)}
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ) :
    D.signRefinedParityTorsion e = (C.signRefinedParityTorsion c)⁻¹ := by
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def,
    parityTorsion_eq_inv_of_toMatrix_eq_transpose h₀₁ h₁₀,
    LinearMap.finrank_range_eq_of_toMatrix_eq_transpose h₀₁,
    LinearMap.finrank_range_eq_of_toMatrix_eq_transpose h₁₀, mul_inv, ← inv_pow, inv_neg, inv_one,
    Nat.mul_comm]

/-- *The componentwise sign-refined torsion of the dual complex.* In the setting of
{name}`HomologicalComplex.componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`,
the componentwise sign-refined torsion of {lean}`D` along {lean}`f` is the componentwise inverse of
that of {lean}`C` along $`f \circ h`, with no sign. -/
theorem componentwiseSignRefinedParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose
    (h : A →+* A')
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      ((LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom).map h)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      ((LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom).map h)ᵀ)
    (f : A' →+* Q) :
    D.componentwiseSignRefinedParityTorsion e f =
      IsArtinianRing.componentwiseInv (C.componentwiseSignRefinedParityTorsion c (f.comp h)) := by
  refine (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ ?_).symm
  rw [IsArtinianRing.mk_componentwiseInv, mk_componentwiseSignRefinedParityTorsion]
  -- In each residue field the base changes have transposed matrices, so the field case applies.
  refine (signRefinedParityTorsion_eq_inv_of_toMatrix_eq_transpose ?_ ?_).symm <;>
    simp only [toMatrix_matrixBaseChange_d, h₀₁, h₁₀, Matrix.transpose_map, Matrix.map_map,
      RingHom.coe_comp, Function.comp_assoc]

end Dual

/-! ### The parity shift -/

section ShiftField

variable {F : Type*} [Field F] {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {c : ∀ i, Basis (Fin (n i)) F (C.X i)}

/-- *The sign-refined torsion of an even shift.* Shifting a based two-periodic complex of vector
spaces by an even integer {lean}`k`, with the bases $`c(i + k)` of its terms
$`C[\![k]\!]_i = C_{i+k}`, does not change its sign-refined torsion. -/
theorem signRefinedParityTorsion_shift_of_even {k : ℤ} (hk : Even k) :
    (C⟦k⟧).signRefinedParityTorsion (fun i ↦ c (i + k)) = C.signRefinedParityTorsion c := by
  have hk' : (k : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 hk
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def,
    parityTorsion_shift_of_even (hk := hk), finrank_range_shift_d, finrank_range_shift_d, hk',
    add_zero, add_zero]

/-- *The sign-refined torsion of an odd shift.* Shifting a based two-periodic complex of vector
spaces by an odd integer {lean}`k`, for instance by $`1`, exchanges its even and odd terms, and its
sign-refined torsion becomes $`(-1)^n_0 \cdot \tau'(C, c)^{-1}`, where $`n_0` is the dimension of
$`C_0`, as for the torsion ({name}`HomologicalComplex.parityTorsion_shift_of_odd`): the shift
exchanges the ranks $`r_0` and $`r_1` of the two differentials, which leaves the sign
$`(-1)^{r_0 r_1}` unchanged. Both sides are $`0` when {lean}`C` is not acyclic. -/
theorem signRefinedParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) :
    (C⟦k⟧).signRefinedParityTorsion (fun i ↦ c (i + k)) =
      (-1) ^ n 0 * (C.signRefinedParityTorsion c)⁻¹ := by
  have hk' : (k : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hk
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def,
    parityTorsion_shift_of_odd (hk := hk), finrank_range_shift_d, finrank_range_shift_d, hk',
    zero_add, CharTwo.add_self_eq_zero, mul_inv, ← inv_pow, inv_neg, inv_one, Nat.mul_comm]
  ring

end ShiftField

section Shift

variable {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)}

/-- The coordinate base change of the shift {lean}`C⟦k⟧` along {lean}`φ : A →+* K` has the torsion
of the shift of the coordinate base change of {lean}`C`. -/
private theorem parityTorsion_matrixBaseChange_shift {K : Type*} [Field K] (φ : A →+* K) (k : ℤ) :
    ((C⟦k⟧).matrixBaseChange (fun i ↦ c (i + k)) φ).parityTorsion
        ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ) =
      ((C.matrixBaseChange c φ)⟦k⟧).parityTorsion
        (fun i ↦ C.matrixBaseChangeBasis c φ (i + k)) :=
  (map_parityTorsion (RingHom.id K) fun i j ↦ by
    rw [toMatrix_matrixBaseChange_shift_d, RingHom.coe_id, Matrix.map_id]).symm

/-- The coordinate base change of the shift {lean}`C⟦k⟧` along {lean}`φ : A →+* K` has the
sign-refined torsion of the shift of the coordinate base change of {lean}`C`. -/
private theorem signRefinedParityTorsion_matrixBaseChange_shift {K : Type*} [Field K]
    (φ : A →+* K) (k : ℤ) :
    ((C⟦k⟧).matrixBaseChange (fun i ↦ c (i + k)) φ).signRefinedParityTorsion
        ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ) =
      ((C.matrixBaseChange c φ)⟦k⟧).signRefinedParityTorsion
        (fun i ↦ C.matrixBaseChangeBasis c φ (i + k)) :=
  (map_signRefinedParityTorsion (RingHom.id K) fun i j ↦ by
    rw [toMatrix_matrixBaseChange_shift_d, RingHom.coe_id, Matrix.map_id]).symm

/-- *The componentwise torsion of an even shift.* Shifting a based two-periodic complex by an even
integer {lean}`k`, with the bases $`c(i + k)` of $`C[\![k]\!]_i = C_{i+k}`, does not change its
componentwise torsion. -/
theorem componentwiseParityTorsion_shift_of_even {k : ℤ} (hk : Even k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f = C.componentwiseParityTorsion c f :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseParityTorsion, parityTorsion_matrixBaseChange_shift,
      parityTorsion_shift_of_even _ hk]).symm

/-- *The componentwise torsion of an odd shift.* Shifting a based two-periodic complex by an odd
integer {lean}`k`, for instance by $`1`, exchanges its even and odd terms. Its componentwise torsion
is $`(-1)^n_0` times the componentwise inverse of the componentwise torsion of {lean}`C`, where
$`n_0` is the rank of the even term of {lean}`C`: each component on which {lean}`C` is acyclic is
inverted up to that sign, and the others stay $`0`. -/
theorem componentwiseParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f =
      (-1) ^ n 0 * IsArtinianRing.componentwiseInv (C.componentwiseParityTorsion c f) :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    simp only [map_mul, map_pow, map_neg, map_one, IsArtinianRing.mk_componentwiseInv,
      mk_componentwiseParityTorsion]
    rw [parityTorsion_matrixBaseChange_shift, parityTorsion_shift_of_odd _ hk]).symm

/-- *The componentwise sign-refined torsion of an even shift.* Shifting a based two-periodic complex
by an even integer {lean}`k`, with the bases $`c(i + k)` of $`C[\![k]\!]_i = C_{i+k}`, does not
change its componentwise sign-refined torsion. -/
theorem componentwiseSignRefinedParityTorsion_shift_of_even {k : ℤ} (hk : Even k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f =
      C.componentwiseSignRefinedParityTorsion c f :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseSignRefinedParityTorsion, signRefinedParityTorsion_matrixBaseChange_shift,
      signRefinedParityTorsion_shift_of_even hk]).symm

/-- *The componentwise sign-refined torsion of an odd shift.* Shifting a based two-periodic complex
by an odd integer {lean}`k` multiplies the componentwise inverse of its componentwise sign-refined
torsion by $`(-1)^n_0`, where $`n_0` is the rank of the even term of {lean}`C`. The sign is the same
in every residue field of {lean}`Q`. -/
theorem componentwiseSignRefinedParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f =
      (-1) ^ n 0 *
        IsArtinianRing.componentwiseInv (C.componentwiseSignRefinedParityTorsion c f) :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    simp only [map_mul, map_pow, map_neg, map_one, IsArtinianRing.mk_componentwiseInv,
      mk_componentwiseSignRefinedParityTorsion]
    rw [signRefinedParityTorsion_matrixBaseChange_shift,
      signRefinedParityTorsion_shift_of_odd hk]).symm

end Shift

end HomologicalComplex

namespace TauCeti.TorsionClass

open HomologicalComplex

variable {G A Q : Type*} [Group G] [CommRing A] [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {m' : G →* Qˣ} {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} {c : ∀ i, Basis (Fin (n i)) A (C.X i)}

/-- *Torsion classes of an odd shift.* Modulo signed deck monomials, the componentwise torsion of
the shift of a based two-periodic complex by an odd integer is the componentwise inverse of the
componentwise torsion of the complex: the sign $`(-1)^n_0` of
{name}`HomologicalComplex.componentwiseParityTorsion_shift_of_odd` disappears in the class. -/
theorem mk_componentwiseParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    mk m' ((C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f) =
      componentwiseInv m' (mk m' (C.componentwiseParityTorsion c f)) := by
  simp [componentwiseParityTorsion_shift_of_odd hk]

/-- *Sign-refined torsion classes of an odd shift.* Modulo signed deck monomials, the
componentwise sign-refined torsion of the shift of a based two-periodic complex by an odd integer
is the componentwise inverse of its componentwise sign-refined torsion. -/
theorem mk_componentwiseSignRefinedParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    mk m' ((C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f) =
      componentwiseInv m' (mk m' (C.componentwiseSignRefinedParityTorsion c f)) := by
  simp [componentwiseSignRefinedParityTorsion_shift_of_odd hk]

end TauCeti.TorsionClass
