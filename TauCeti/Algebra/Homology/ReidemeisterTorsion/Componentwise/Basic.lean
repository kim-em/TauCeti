/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Ambiguity
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.MatrixBaseChange
public import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Componentwise torsion over a finite product of fields

Let $`C` be a $`\mathbb{Z}`-graded chain complex of modules over a commutative ring $`A`, with an
ordered basis $`c_i` of $`C_i` in each degree $`i`, a {name}`Module.Basis` indexed by
{name}`Fin` $`n(i)`. For a ring homomorphism $`\varphi : A \to K` into a field, the coordinate base
change of $`C` along $`\varphi`, {name}`HomologicalComplex.matrixBaseChange` applied to $`c` and
$`\varphi`, is the chain complex of $`K`-vector spaces $`K^{n(i)}`
whose differentials are the matrices of the differentials of $`C` in the bases $`c`, with $`\varphi`
applied to every entry.

A reduced Artinian ring $`Q`, such as the total ring of fractions of a reduced Noetherian ring, is
the finite product of its residue fields $`Q / m` over its maximal ideals $`m`
({name}`IsArtinianRing.equivPi`). For a ring homomorphism $`f : A \to Q`, the _componentwise
torsion_ {forward}`HomologicalComplex.componentwiseReidemeisterTorsion` of $`c` and $`f` in $`Q` is
the element whose component in $`Q / m` is the torsion of the coordinate base change of $`C` along
$`A \to Q \to Q / m` ({forward}`HomologicalComplex.mk_componentwiseReidemeisterTorsion`). For a
bounded complex a component vanishes exactly when the corresponding base change is not acyclic
({forward}`HomologicalComplex.mk_componentwiseReidemeisterTorsion_eq_zero_iff`), so the
componentwise torsion keeps track of partial acyclicity: it is a unit exactly when every component
complex is acyclic ({forward}`HomologicalComplex.isUnit_componentwiseReidemeisterTorsion_iff`), and
it is $`0` exactly when none is
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_zero_iff`). A single global zero
convention would forget the components on which the complex is acyclic. The componentwise torsion of
an unbounded complex is $`0`
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_of_not_finite`).

When $`Q` is a field $`F`, the componentwise torsion along $`f : A \to F` is the torsion of the
coordinate base change of $`C` along $`f`
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_reidemeisterTorsion_matrixBaseChange`);
for a based complex over $`F` and $`f` equal to {name}`RingHom.id` of $`F` it is the torsion
{name}`HomologicalComplex.reidemeisterTorsion` of the based complex itself
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_id`). The componentwise torsion is
natural under ring homomorphisms $`g : Q \to Q'` between reduced Artinian rings
({forward}`HomologicalComplex.map_componentwiseReidemeisterTorsion`): $`g` sends the componentwise
torsion along $`f` to the componentwise torsion along $`g \circ f`. The proof compares components
through the residue field homomorphism $`Q / g^{-1}(m') \to Q' / m'`, using that every prime ideal
of an Artinian ring is maximal. It is also invariant under a change of coefficient ring of the
complex that preserves the matrices of the differentials
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_of_toMatrix_eq`).

These two compatibilities compare torsions of the same based complex computed in different reduced
Artinian rings. For instance, suppose that a based complex over a group ring $`\mathbb{Z}[H]` and
its base change to a completion $`R` of $`\mathbb{Z}[H]` are given componentwise torsions along ring
homomorphisms $`\mathbb{Z}[H] \to Q` and $`R \to Q'` into reduced Artinian rings. Then any ring
homomorphism $`Q \to Q'` compatible with the completion map carries the first torsion to the second.

The same construction applies to a based two-periodic complex $`C`, graded by {lean}`ZMod 2`, with
the torsion {name}`HomologicalComplex.parityTorsion` of its coordinate base changes to the residue
fields ({forward}`HomologicalComplex.componentwiseParityTorsion`). Floer–Novikov complexes of
symplectomorphisms are two-periodic complexes over Novikov rings, and when the total quotient ring
of the Novikov ring is a finite product of fields their torsion is read in the whole of it, with
zero components exactly where the complex is not acyclic
({forward}`HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff`). No boundedness condition
is needed. The componentwise torsion of a two-periodic complex has the same characterization, zero
pattern, field case and naturality as that of a $`\mathbb{Z}`-graded complex
({forward}`HomologicalComplex.componentwiseParityTorsion_id`,
{forward}`HomologicalComplex.map_componentwiseParityTorsion`,
{forward}`HomologicalComplex.componentwiseParityTorsion_eq_of_toMatrix_eq`). The coordinate base
change of a two-periodic complex to each residue field also has a determinant readout
({name (scope := "TauCeti.Algebra.Homology.ReidemeisterTorsion.DeterminantLine")}`HomologicalComplex.parityDetLineEquiv`),
defined whether or not it is acyclic. On an acyclic component the readout of the standard bases is
the component of the componentwise torsion times the standard generator of the trivial homology
lines ({forward}`HomologicalComplex.mk_componentwiseParityTorsion` with
{name (scope := "TauCeti.Algebra.Homology.ReidemeisterTorsion.DeterminantLine")}`HomologicalComplex.parityDetLineEquiv_tmul_eq_parityTorsion_smul`).
On a component that is not acyclic the torsion component is $`0`, while the readout is still an
isomorphism onto the determinant lines of the nonzero homology.

Changing the bases $`c_i` of $`C` to $`c'_i` multiplies the componentwise torsion by the image under
$`f` of a unit of $`A` built from the determinants $`[c'_i / c_i]` of the new bases with respect to
the old ones: $`[c'_0 / c_0] \cdot [c_1 / c'_1]` for a two-periodic complex
({forward}`HomologicalComplex.componentwiseParityTorsion_eq_mul_det`) and
$`\prod_i [c'_i / c_i]^{(-1)^i}` for a $`\mathbb{Z}`-graded one
({forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_mul_finprod_det`). Bases of
Floer–Novikov complexes are fixed only up to the order of the generators, their signs, and the deck
transformations of the chosen lifts, which change these determinants by signed deck monomials. So
the componentwise torsion is well defined as a class modulo signed deck monomials
({name}`TauCeti.TorsionClass`): if every determinant $`[c'_i / c_i]` has trivial class, the torsions
in the two bases have the same class, whether or not some of their components vanish
({forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_mk_det_eq_one`,
{forward}`TauCeti.TorsionClass.mk_componentwiseReidemeisterTorsion_eq_of_mk_det_eq_one`). This is
the case when the new basis vectors are signed deck monomials times a permutation of the old ones
({forward}`TauCeti.TorsionClass.mk_det_eq_one_of_eq_smul`), and the images of these determinants
under a ring homomorphism have trivial classes when the basis is rescaled by units whose images have
trivial classes ({forward}`TauCeti.TorsionClass.mk_map_det_unitsSMul_self_eq_one`,
{forward}`TauCeti.TorsionClass.mk_map_det_unitsSMul_eq_one`). The componentwise torsion of a
two-periodic complex is invariant under isomorphisms of based complexes
({forward}`HomologicalComplex.componentwiseParityTorsion_map`), so two isomorphic complexes whose
bases correspond in this way, possibly indexed by different finite sets, have the same torsion class
({forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_iso`). The componentwise inverse
$`a \mapsto a^+` of $`Q` ({name}`IsArtinianRing.componentwiseInv`), which inverts each nonzero field
component and keeps the zero ones, descends to these classes, since it sends $`\pm m(g) \cdot a` to
$`\pm m(g^{-1}) \cdot a^+` ({forward}`TauCeti.TorsionClass.componentwiseInv`), and it commutes with
transporting classes along ring homomorphisms
({forward}`TauCeti.TorsionClass.map_componentwiseInv`).

## Main definitions

* {forward}`HomologicalComplex.componentwiseReidemeisterTorsion` of $`c` and $`f`: the componentwise
  torsion in a reduced Artinian ring.
* {forward}`HomologicalComplex.componentwiseParityTorsion` of $`c` and $`f`: the componentwise
  torsion of a based two-periodic complex in a reduced Artinian ring.
* {forward}`TauCeti.TorsionClass.componentwiseInv`: the componentwise inverse of $`Q`, on classes
  modulo signed deck monomials.

## Main results

* {forward}`HomologicalComplex.mk_componentwiseReidemeisterTorsion`: the components of the
  componentwise torsion.
* {forward}`HomologicalComplex.isUnit_componentwiseReidemeisterTorsion_iff`,
  {forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_zero_iff`: for a bounded complex,
  units and zero detect acyclicity of every component, respectively of no component.
* {forward}`HomologicalComplex.componentwiseReidemeisterTorsion_id`: over a field, the componentwise
  torsion is the torsion.
* {forward}`HomologicalComplex.map_componentwiseReidemeisterTorsion`: naturality in the reduced
  Artinian ring.
* {forward}`HomologicalComplex.mk_componentwiseParityTorsion`,
  {forward}`HomologicalComplex.isUnit_componentwiseParityTorsion_iff`,
  {forward}`HomologicalComplex.componentwiseParityTorsion_eq_zero_iff`,
  {forward}`HomologicalComplex.componentwiseParityTorsion_id`,
  {forward}`HomologicalComplex.map_componentwiseParityTorsion`: the same results for two-periodic
  complexes.
* {forward}`HomologicalComplex.componentwiseParityTorsion_eq_one`: the zero two-periodic complex has
  componentwise torsion $`1`.
* {forward}`HomologicalComplex.componentwiseParityTorsion_eq_zero_of_ne`: a two-periodic complex
  whose even and odd bases have different sizes has componentwise torsion $`0`.
* {forward}`HomologicalComplex.componentwiseReidemeisterTorsion_eq_mul_finprod_det`,
  {forward}`HomologicalComplex.componentwiseParityTorsion_eq_mul_det`: the change of the
  componentwise torsion under a change of the bases.
* {forward}`HomologicalComplex.componentwiseParityTorsion_reindex`: reordering the bases multiplies
  the componentwise torsion by the signs of the permutations, and so does enumerating the same bases
  differently
  ({forward}`HomologicalComplex.componentwiseParityTorsion_reindex_eq_reindex_mul_sign`).
* {forward}`TauCeti.TorsionClass.mk_componentwiseReidemeisterTorsion_eq_of_mk_det_eq_one`,
  {forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_mk_det_eq_one`: the class of
  the componentwise torsion modulo signed deck monomials does not change when the bases change by
  signed deck monomials.
* {forward}`TauCeti.TorsionClass.map_componentwiseInv`: naturality of the componentwise inverse of
  torsion classes.
* {forward}`HomologicalComplex.componentwiseParityTorsion_map`: the componentwise torsion of a
  two-periodic complex is invariant under isomorphisms of based complexes.
* {forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_eq_of_iso`: isomorphic two-periodic
  complexes whose bases correspond up to signed deck monomials and a bijection of the index sets
  have the same torsion class.
* {forward}`TauCeti.TorsionClass.mk_componentwiseParityTorsion_reindex`: reordering the bases of a
  based two-periodic complex does not change the class of its componentwise torsion.
* {forward}`TauCeti.TorsionClass.mk_map_det_unitsSMul_self_eq_one`,
  {forward}`TauCeti.TorsionClass.mk_map_det_unitsSMul_eq_one`:
  rescaling a basis by units whose images have trivial classes changes it by determinants whose
  images have trivial classes.

## References

* V. Turaev, _Introduction to combinatorial torsions_, Birkhäuser 2001, §I.2 and §I.3 (torsions
  of chain complexes over rings that are finite products of fields).
* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions of a Novikov ring, with zero components on
  the components where the complex is not acyclic).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (torsion of two-periodic Floer–Novikov complexes).
-/

public section

open CategoryTheory Module

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]

section Graded

variable (C : ChainComplex (ModuleCat A) ℤ) {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) A (C.X i))
  (f : A →+* Q)

/-- The componentwise torsion of a based complex {lean}`C` over {lean}`A` along a ring homomorphism
{lean}`f : A →+* Q` into a reduced Artinian ring, which is the finite product of its residue fields
$`Q / m`: the element of {lean}`Q` whose component in $`Q / m` is the torsion of the coordinate base
change of {lean}`C` along $`A \to Q \to Q / m`. A component is $`0` exactly when that base change is
not acyclic, or when {lean}`C` is unbounded. -/
noncomputable def componentwiseReidemeisterTorsion : Q :=
  (IsArtinianRing.equivPi Q).symm fun m ↦
    (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).reidemeisterTorsion
      (C.matrixBaseChangeBasis c _)

/-- The component of the componentwise torsion in the residue field $`Q / m` is the torsion of the
coordinate base change of {lean}`C` along $`A \to Q \to Q / m`. -/
@[simp]
theorem mk_componentwiseReidemeisterTorsion (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseReidemeisterTorsion c f) =
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).reidemeisterTorsion
        (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.mk_equivPi_symm _ m

variable {C c f}

/-- The componentwise torsion is characterized by its components: an element of {lean}`Q` is the
componentwise torsion exactly when its component in each residue field $`Q / m` is the torsion of
the coordinate base change of {lean}`C` along $`A \to Q \to Q / m`. -/
theorem eq_componentwiseReidemeisterTorsion_iff {x : Q} :
    x = C.componentwiseReidemeisterTorsion c f ↔ ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal x =
        (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).reidemeisterTorsion
          (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.eq_equivPi_symm_iff

/-- The componentwise torsion of an unbounded complex is $`0`. -/
@[simp]
theorem componentwiseReidemeisterTorsion_of_not_finite (hn : ¬{i | n i ≠ 0}.Finite) :
    C.componentwiseReidemeisterTorsion c f = 0 :=
  (eq_componentwiseReidemeisterTorsion_iff.2 fun m ↦ by
    rw [map_zero, reidemeisterTorsion_of_not_finite _ _ hn]).symm

/-- For a bounded complex, the component of the componentwise torsion in $`Q / m` vanishes exactly
when the coordinate base change of {lean}`C` along $`A \to Q \to Q / m` is not acyclic. -/
theorem mk_componentwiseReidemeisterTorsion_eq_zero_iff (hn : {i | n i ≠ 0}.Finite)
    (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseReidemeisterTorsion c f) = 0 ↔
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [mk_componentwiseReidemeisterTorsion, reidemeisterTorsion_eq_zero_iff _ _ hn]

/-- The componentwise torsion of a bounded complex is a unit exactly when the coordinate base
change of {lean}`C` to every residue field of {lean}`Q` is acyclic. -/
theorem isUnit_componentwiseReidemeisterTorsion_iff (hn : {i | n i ≠ 0}.Finite) :
    IsUnit (C.componentwiseReidemeisterTorsion c f) ↔ ∀ m : MaximalSpectrum Q,
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseReidemeisterTorsion, IsArtinianRing.isUnit_equivPi_symm_iff]
  exact forall_congr' fun m ↦ (reidemeisterTorsion_eq_zero_iff _ _ hn).not_left

/-- The componentwise torsion of a bounded complex is $`0` exactly when the coordinate base change
of {lean}`C` to no residue field of {lean}`Q` is acyclic. -/
theorem componentwiseReidemeisterTorsion_eq_zero_iff (hn : {i | n i ≠ 0}.Finite) :
    C.componentwiseReidemeisterTorsion c f = 0 ↔ ∀ m : MaximalSpectrum Q,
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseReidemeisterTorsion, IsArtinianRing.equivPi_symm_eq_zero_iff]
  exact forall_congr' fun m ↦ reidemeisterTorsion_eq_zero_iff _ _ hn

/-- In a field {lean}`F`, the componentwise torsion along {lean}`f : A →+* F` is the torsion of the
coordinate base change of {lean}`C` along {lean}`f`. -/
theorem componentwiseReidemeisterTorsion_eq_reidemeisterTorsion_matrixBaseChange {F : Type*}
    [Field F] (f : A →+* F) :
    C.componentwiseReidemeisterTorsion c f =
      (C.matrixBaseChange c f).reidemeisterTorsion (C.matrixBaseChangeBasis c f) :=
  (eq_componentwiseReidemeisterTorsion_iff.2 fun m ↦
    map_reidemeisterTorsion_matrixBaseChange f (Ideal.Quotient.mk m.asIdeal)).symm

/-- Over a field {lean}`F`, the componentwise torsion along the identity is the torsion of the based
complex. -/
@[simp]
theorem componentwiseReidemeisterTorsion_id {F : Type*} [Field F]
    {C : ChainComplex (ModuleCat F) ℤ} {c : ∀ i, Basis (Fin (n i)) F (C.X i)} :
    C.componentwiseReidemeisterTorsion c (RingHom.id F) = C.reidemeisterTorsion c :=
  (eq_componentwiseReidemeisterTorsion_iff.2 fun m ↦
    map_reidemeisterTorsion (Ideal.Quotient.mk m.asIdeal) fun i ↦ by
      rw [toMatrix_matrixBaseChange_d, RingHom.comp_id]).symm

/-- *Naturality of the componentwise torsion.* A ring homomorphism {lean}`g : Q →+* Q'` between
reduced Artinian rings sends the componentwise torsion along {lean}`f` to the componentwise torsion
along $`g \circ f`. -/
theorem map_componentwiseReidemeisterTorsion {Q' : Type*} [CommRing Q'] [IsArtinianRing Q']
    [IsReduced Q'] (g : Q →+* Q') :
    g (C.componentwiseReidemeisterTorsion c f) = C.componentwiseReidemeisterTorsion c (g.comp f) :=
  eq_componentwiseReidemeisterTorsion_iff.2 fun m' ↦ by
    obtain ⟨p, ψ, hψ⟩ := IsArtinianRing.exists_quotient_ringHom_mk_comp g m'
    rw [hψ, mk_componentwiseReidemeisterTorsion, map_reidemeisterTorsion_matrixBaseChange,
      show (Ideal.Quotient.mk m'.asIdeal).comp (g.comp f) =
        ψ.comp ((Ideal.Quotient.mk p.asIdeal).comp f) from RingHom.ext fun x ↦ hψ (f x)]

/-- The componentwise torsion is invariant under a change of coefficient ring of the complex which
preserves the matrices of the differentials: if the differentials of a based complex $`(C', c')`
over {lean}`A'` have the images under {lean}`h : A →+* A'` of the matrices of the differentials of
{lean}`C`, then the componentwise torsion of {lean}`C'` along {lean}`f'` is the componentwise
torsion of {lean}`C` along $`f' \circ h`. -/
theorem componentwiseReidemeisterTorsion_eq_of_toMatrix_eq {A' : Type*} [CommRing A']
    {C' : ChainComplex (ModuleCat A') ℤ} {c' : ∀ i, Basis (Fin (n i)) A' (C'.X i)}
    (h : A →+* A')
    (hd : ∀ i, LinearMap.toMatrix (c' (i + 1)) (c' i) (C'.d (i + 1) i).hom =
      (LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map h)
    (f' : A' →+* Q) :
    C'.componentwiseReidemeisterTorsion c' f' = C.componentwiseReidemeisterTorsion c (f'.comp h) :=
  eq_componentwiseReidemeisterTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseReidemeisterTorsion]
    -- Both coordinate base changes have the same differential matrices, so their torsions agree
    -- by scalar extension along the identity.
    exact (map_reidemeisterTorsion (RingHom.id _) fun i ↦ by
      simp [hd, Matrix.map_map, Function.comp_assoc]).symm

/-- The basis-change formula for the componentwise torsion: replacing the bases $`c_i` of {lean}`C`
by $`c'_i` multiplies the componentwise torsion by the image under {lean}`f` of the unit
$`\prod_i [c'_i / c_i]^{(-1)^i}` of {lean}`A`, where $`[c'_i / c_i]` is the determinant of $`c'_i`
with respect to $`c_i`. This holds for every complex, both sides being $`0` when {lean}`C` is
unbounded.
-/
theorem componentwiseReidemeisterTorsion_eq_mul_finprod_det
    (c' : ∀ i, Basis (Fin (n i)) A (C.X i)) :
    C.componentwiseReidemeisterTorsion c' f = C.componentwiseReidemeisterTorsion c f *
      f ↑(∏ᶠ i : ℤ, ((c i).isUnit_det (c' i)).unit ^ (i.negOnePow : ℤ)) := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · simp [componentwiseReidemeisterTorsion_of_not_finite hn]
  -- The unit factors are `1` in the degrees where `C` vanishes.
  have hfin : Function.HasFiniteMulSupport fun i : ℤ ↦
      ((c i).isUnit_det (c' i)).unit ^ (i.negOnePow : ℤ) :=
    hn.subset <| Function.mulSupport_subset_iff'.2 fun i hi ↦ by
      have : IsEmpty (Fin (n i)) := by rw [show n i = 0 by simpa using hi]; infer_instance
      ext
      simp
  refine (eq_componentwiseReidemeisterTorsion_iff.2 fun m ↦ ?_).symm
  rw [map_mul, mk_componentwiseReidemeisterTorsion,
    reidemeisterTorsion_matrixBaseChange_eq_mul_finprod_det _ c c']
  congr 1
  -- Read the image of the unit in the residue field through `Units.map`.
  have hψ (u : Aˣ) : Ideal.Quotient.mk m.asIdeal (f u) =
      ((Units.coeHom _).comp (Units.map ((Ideal.Quotient.mk m.asIdeal).comp f).toMonoidHom)) u := by
    simp
  rw [hψ, map_finprod _ hfin]
  simp [Units.val_zpow_eq_zpow_val]

end Graded

section Periodic

/-! ### Two-periodic complexes -/

variable (C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))) {n : ZMod 2 → ℕ}
  (c : ∀ i, Basis (Fin (n i)) A (C.X i)) (f : A →+* Q)

/-- The componentwise torsion of a based two-periodic complex {lean}`C` over {lean}`A` along a ring
homomorphism {lean}`f : A →+* Q` into a reduced Artinian ring, which is the finite product of its
residue fields $`Q / m`: the element of {lean}`Q` whose component in $`Q / m` is the torsion of the
coordinate base change of {lean}`C` along $`A \to Q \to Q / m`. A component is $`0` exactly when
that base change is not acyclic. -/
noncomputable def componentwiseParityTorsion : Q :=
  (IsArtinianRing.equivPi Q).symm fun m ↦
    (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).parityTorsion
      (C.matrixBaseChangeBasis c _)

/-- The component of the componentwise torsion of a two-periodic complex in the residue field
$`Q / m` is the torsion of the coordinate base change of {lean}`C` along $`A \to Q \to Q / m`. -/
@[simp]
theorem mk_componentwiseParityTorsion (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) =
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).parityTorsion
        (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.mk_equivPi_symm _ m

variable {C c f}

/-- The componentwise torsion of a two-periodic complex is characterized by its components: an
element of {lean}`Q` is the componentwise torsion exactly when its component in each residue field
$`Q / m` is the torsion of the coordinate base change of {lean}`C` along $`A \to Q \to Q / m`. -/
theorem eq_componentwiseParityTorsion_iff {x : Q} :
    x = C.componentwiseParityTorsion c f ↔ ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal x =
        (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).parityTorsion
          (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.eq_equivPi_symm_iff

/-- The component of the componentwise torsion of a two-periodic complex in $`Q / m` vanishes
exactly when the coordinate base change of {lean}`C` along $`A \to Q \to Q / m` is not acyclic. -/
theorem mk_componentwiseParityTorsion_eq_zero_iff (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) = 0 ↔
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [mk_componentwiseParityTorsion, parityTorsion_eq_zero_iff]

/-- The componentwise torsion of a two-periodic complex is a unit exactly when the coordinate base
change of {lean}`C` to every residue field of {lean}`Q` is acyclic. -/
theorem isUnit_componentwiseParityTorsion_iff :
    IsUnit (C.componentwiseParityTorsion c f) ↔ ∀ m : MaximalSpectrum Q,
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseParityTorsion, IsArtinianRing.isUnit_equivPi_symm_iff]
  exact forall_congr' fun m ↦ parityTorsion_eq_zero_iff.not_left

/-- The componentwise torsion of a two-periodic complex is $`0` exactly when the coordinate base
change of {lean}`C` to no residue field of {lean}`Q` is acyclic. -/
theorem componentwiseParityTorsion_eq_zero_iff :
    C.componentwiseParityTorsion c f = 0 ↔ ∀ m : MaximalSpectrum Q,
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseParityTorsion, IsArtinianRing.equivPi_symm_eq_zero_iff]
  exact forall_congr' fun m ↦ parityTorsion_eq_zero_iff

/-- The zero two-periodic complex, with the empty bases, has componentwise torsion $`1`. -/
theorem componentwiseParityTorsion_eq_one (h₀ : n 0 = 0) (h₁ : n 1 = 0) :
    C.componentwiseParityTorsion c f = 1 :=
  (eq_componentwiseParityTorsion_iff.2 fun _ ↦ by rw [map_one, parityTorsion_eq_one h₀ h₁]).symm

/-- A based two-periodic complex whose even and odd bases have different sizes has componentwise
torsion $`0`: no coordinate base change to a field is acyclic. -/
theorem componentwiseParityTorsion_eq_zero_of_ne (h : n 0 ≠ n 1) :
    C.componentwiseParityTorsion c f = 0 :=
  componentwiseParityTorsion_eq_zero_iff.2 fun _ ↦
    parityTorsion_eq_zero_iff.1 (parityTorsion_eq_zero_of_ne (c := C.matrixBaseChangeBasis c _) h)

/-- In a field {lean}`F`, the componentwise torsion of a two-periodic complex along
{lean}`f : A →+* F` is the torsion of the coordinate base change of {lean}`C` along {lean}`f`. -/
theorem componentwiseParityTorsion_eq_parityTorsion_matrixBaseChange {F : Type*} [Field F]
    (f : A →+* F) :
    C.componentwiseParityTorsion c f =
      (C.matrixBaseChange c f).parityTorsion (C.matrixBaseChangeBasis c f) :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦
    map_parityTorsion_matrixBaseChange f (Ideal.Quotient.mk m.asIdeal)).symm

/-- Over a field {lean}`F`, the componentwise torsion of a two-periodic complex along the identity
is the torsion of the based complex. -/
@[simp]
theorem componentwiseParityTorsion_id {F : Type*} [Field F]
    {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
    {c : ∀ i, Basis (Fin (n i)) F (C.X i)} :
    C.componentwiseParityTorsion c (RingHom.id F) = C.parityTorsion c :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦
    map_parityTorsion (Ideal.Quotient.mk m.asIdeal) fun i j ↦ by
      rw [toMatrix_matrixBaseChange_d, RingHom.comp_id]).symm

/-- *Naturality of the componentwise torsion of a two-periodic complex.* A ring homomorphism
{lean}`g : Q →+* Q'` between reduced Artinian rings sends the componentwise torsion along {lean}`f`
to the componentwise torsion along $`g \circ f`. -/
theorem map_componentwiseParityTorsion {Q' : Type*} [CommRing Q'] [IsArtinianRing Q']
    [IsReduced Q'] (g : Q →+* Q') :
    g (C.componentwiseParityTorsion c f) = C.componentwiseParityTorsion c (g.comp f) :=
  eq_componentwiseParityTorsion_iff.2 fun m' ↦ by
    obtain ⟨p, ψ, hψ⟩ := IsArtinianRing.exists_quotient_ringHom_mk_comp g m'
    rw [hψ, mk_componentwiseParityTorsion, map_parityTorsion_matrixBaseChange,
      show (Ideal.Quotient.mk m'.asIdeal).comp (g.comp f) =
        ψ.comp ((Ideal.Quotient.mk p.asIdeal).comp f) from RingHom.ext fun x ↦ hψ (f x)]

/-- The componentwise torsion of a two-periodic complex is invariant under a change of coefficient
ring of the complex which preserves the matrices of the differentials: if the differentials of a
based two-periodic complex $`(C', c')` over {lean}`A'` have the images under {lean}`h : A →+* A'` of
the matrices of the differentials of {lean}`C`, then the componentwise torsion of {lean}`C'` along
{lean}`f'` is the componentwise torsion of {lean}`C` along $`f' \circ h`. -/
theorem componentwiseParityTorsion_eq_of_toMatrix_eq {A' : Type*} [CommRing A']
    {C' : HomologicalComplex (ModuleCat A') (ComplexShape.up (ZMod 2))}
    {c' : ∀ i, Basis (Fin (n i)) A' (C'.X i)} (h : A →+* A')
    (hd : ∀ i j, LinearMap.toMatrix (c' i) (c' j) (C'.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map h)
    (f' : A' →+* Q) :
    C'.componentwiseParityTorsion c' f' = C.componentwiseParityTorsion c (f'.comp h) :=
  eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseParityTorsion]
    -- Both coordinate base changes have the same differential matrices, so their torsions agree
    -- by scalar extension along the identity.
    exact (map_parityTorsion (RingHom.id _) fun i j ↦ by
      simp [hd, Matrix.map_map, Function.comp_assoc]).symm

/-- The basis-change formula for the componentwise torsion of a two-periodic complex: replacing the
bases $`c_i` of {lean}`C` by $`c'_i` multiplies the componentwise torsion by
$`f [c'_0 / c_0] \cdot f [c_1 / c'_1]`, where $`[c'_i / c_i]` is the determinant of $`c'_i` with
respect to $`c_i`. -/
theorem componentwiseParityTorsion_eq_mul_det (c' : ∀ i, Basis (Fin (n i)) A (C.X i)) :
    C.componentwiseParityTorsion c' f = C.componentwiseParityTorsion c f *
      (f ((c 0).det (c' 0)) * f ((c' 1).det (c 1))) :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    rw [map_mul, map_mul, mk_componentwiseParityTorsion,
      parityTorsion_matrixBaseChange_eq_mul_det _ c c', RingHom.comp_apply,
      RingHom.comp_apply]).symm

/-- Reordering the bases $`c_i` of a two-periodic complex by permutations $`\sigma i` multiplies the
componentwise torsion by the product of the signs of {lean}`σ 0` and {lean}`σ 1`. -/
theorem componentwiseParityTorsion_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.componentwiseParityTorsion (fun i ↦ (c i).reindex (σ i)) f =
      C.componentwiseParityTorsion c f *
        (((Equiv.Perm.sign (σ 0) * Equiv.Perm.sign (σ 1) : ℤˣ) : ℤ) : Q) := by
  rw [componentwiseParityTorsion_eq_mul_det (c := c), Basis.det_reindex_self,
    Basis.reindex_det_self, map_intCast, map_intCast, Units.val_mul, Int.cast_mul]

/-- Enumerating bases $`b_i` of a two-periodic complex by bijections $`\sigma i` instead of
$`\sigma' i` multiplies the componentwise torsion by the product of the signs of the permutations
$`\sigma_i \circ (\sigma'_i)^{-1}` of $`\operatorname{Fin}(n(i))`, for $`i = 0, 1`. -/
theorem componentwiseParityTorsion_reindex_eq_reindex_mul_sign {κ : ZMod 2 → Type*}
    (b : ∀ i, Basis (κ i) A (C.X i)) (σ σ' : ∀ i, κ i ≃ Fin (n i)) :
    C.componentwiseParityTorsion (fun i ↦ (b i).reindex (σ i)) f =
      C.componentwiseParityTorsion (fun i ↦ (b i).reindex (σ' i)) f *
        (((Equiv.Perm.sign ((σ' 0).symm.trans (σ 0)) *
          Equiv.Perm.sign ((σ' 1).symm.trans (σ 1)) : ℤˣ) : ℤ) : Q) := by
  have h := componentwiseParityTorsion_reindex (c := fun i ↦ (b i).reindex (σ' i)) (f := f)
    fun i ↦ (σ' i).symm.trans (σ i)
  simp only [Basis.reindex_reindex, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans] at h
  exact h

/-- *Invariance of the componentwise torsion under isomorphisms of based complexes.* Transporting
the bases $`c_i` of a two-periodic complex {lean}`C` along an isomorphism $`e : C \cong D` gives
bases of {lean}`D` in which {lean}`D` has the componentwise torsion of {lean}`C`. -/
theorem componentwiseParityTorsion_map
    {D : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} (e : C ≅ D) :
    D.componentwiseParityTorsion (fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv) f =
      C.componentwiseParityTorsion c f := by
  rw [componentwiseParityTorsion_eq_of_toMatrix_eq (c := c) (RingHom.id A)
    (fun i j ↦ by rw [toMatrix_map_isoApp_d, RingHom.coe_id, Matrix.map_id]) f, RingHom.comp_id]

end Periodic

end HomologicalComplex

namespace TauCeti.TorsionClass

/-! ### Torsion classes modulo signs and deck monomials -/

open HomologicalComplex

variable {G A Q : Type*} [Group G] [CommRing A] [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {m : G →* Aˣ} {m' : G →* Qˣ} {f : A →+* Q}

variable (m') in
/-- *The componentwise inverse of torsion classes.* The componentwise inverse of the reduced
Artinian ring {lean}`Q` ({name}`IsArtinianRing.componentwiseInv`), $`a \mapsto a^+`, which inverts
each nonzero field component and keeps the zero components, descends to classes modulo signed deck
monomials, since it sends $`\pm m(g) \cdot a` to $`\pm m(g^{-1}) \cdot a^+`. -/
noncomputable def componentwiseInv : TorsionClass m' →*₀ TorsionClass m' where
  __ := lift m' ((mk m').comp IsArtinianRing.componentwiseInv.toMonoidHom) (by simp)
    fun g a ↦ by simp [← map_inv]
  map_zero' := by
    rw [← mk_zero m']
    exact (lift_mk ..).trans (congrArg (mk m') (map_zero IsArtinianRing.componentwiseInv))

/-- The componentwise inverse of the class of {lean}`a` is the class of the componentwise inverse of
{lean}`a`. -/
@[simp]
theorem componentwiseInv_mk (a : Q) :
    componentwiseInv m' (mk m' a) = mk m' (IsArtinianRing.componentwiseInv a) :=
  lift_mk ..

/-- The componentwise inverse of torsion classes is an involution. -/
@[simp]
theorem componentwiseInv_componentwiseInv (a : TorsionClass m') :
    componentwiseInv m' (componentwiseInv m' a) = a := by
  obtain ⟨a, rfl⟩ := mk_surjective m' a
  simp

/-- *Naturality of the componentwise inverse of torsion classes*: transporting classes along a
ring homomorphism {lean}`g : Q →+* Q'` between reduced Artinian rings that respects deck monomials
commutes with the componentwise inverses ({name}`IsArtinianRing.map_componentwiseInv`). -/
theorem map_componentwiseInv {Q' : Type*} [CommRing Q'] [IsArtinianRing Q'] [IsReduced Q']
    {n' : G →* Q'ˣ} (g : Q →+* Q') (hg : ∀ h, Units.map g (m' h) = n' h)
    (a : TorsionClass m') :
    map g hg (componentwiseInv m' a) = componentwiseInv n' (map g hg a) := by
  obtain ⟨a, rfl⟩ := mk_surjective m' a
  simp [IsArtinianRing.map_componentwiseInv]

/-- *Torsion classes do not depend on bases chosen up to signed deck monomials.* If the determinant
of each $`c'_i` with respect to $`c_i` has trivial class, that is, is a signed deck monomial of
{lean}`A` ({name}`TauCeti.TorsionClass.mk_eq_mk_iff`), then the componentwise torsions of a based
two-periodic complex in the bases {lean}`c` and {lean}`c'` have the same class modulo the signed
deck monomials of {lean}`Q`, for a ring homomorphism {lean}`f : A →+* Q` sending deck monomials to
deck monomials. -/
theorem mk_componentwiseParityTorsion_eq_of_mk_det_eq_one
    {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
    {c c' : ∀ i, Basis (Fin (n i)) A (C.X i)} (hf : ∀ g, Units.map f (m g) = m' g)
    (h : ∀ i, mk m ((c i).det (c' i)) = 1) :
    mk m' (C.componentwiseParityTorsion c' f) = mk m' (C.componentwiseParityTorsion c f) := by
  -- The inverse change of bases has trivial class as well.
  have h₁ : mk m ((c' 1).det (c 1)) = 1 := by
    rw [← (c 1).det_inv (c' 1), mk_coe_eq_one_iff]
    exact inv_mem ((mk_coe_eq_one_iff m _).1 (h 1))
  rw [componentwiseParityTorsion_eq_mul_det (c := c) c', map_mul, map_mul, ← map_mk f hf,
    ← map_mk f hf, h 0, h₁, map_one, mul_one, mul_one]

/-- *Torsion classes do not depend on bases chosen up to signed deck monomials.* If the determinant
of each $`c'_i` with respect to $`c_i` has trivial class, that is, is a signed deck monomial of
{lean}`A` ({name}`TauCeti.TorsionClass.mk_eq_mk_iff`), then the componentwise torsions of a based
complex in the bases {lean}`c` and {lean}`c'` have the same class modulo the signed deck monomials
of {lean}`Q`, for a ring homomorphism {lean}`f : A →+* Q` sending deck monomials to deck monomials.
-/
theorem mk_componentwiseReidemeisterTorsion_eq_of_mk_det_eq_one
    {C : ChainComplex (ModuleCat A) ℤ} {n : ℤ → ℕ} {c c' : ∀ i, Basis (Fin (n i)) A (C.X i)}
    (hf : ∀ g, Units.map f (m g) = m' g) (h : ∀ i, mk m ((c i).det (c' i)) = 1) :
    mk m' (C.componentwiseReidemeisterTorsion c' f) =
      mk m' (C.componentwiseReidemeisterTorsion c f) := by
  rw [componentwiseReidemeisterTorsion_eq_mul_finprod_det (c := c) c', map_mul, ← map_mk f hf]
  -- The units whose class is trivial are the signed deck monomials, which contain the product.
  have hU : (∏ᶠ i : ℤ, ((c i).isUnit_det (c' i)).unit ^ (i.negOnePow : ℤ)) ∈
      signedMonomialSubgroup m :=
    finprod_induction (· ∈ signedMonomialSubgroup m) (one_mem _) (fun _ _ ↦ mul_mem)
      fun i ↦ zpow_mem ((mk_coe_eq_one_iff m _).1 (h i)) _
  rw [(mk_coe_eq_one_iff m _).2 hU, map_one, mul_one]

/-- *Signed monomial permutations of a basis.* If each vector $`v(j)` is a signed deck monomial
times the basis vector $`b(\tau(j))`, for a permutation {lean}`τ`, then the determinant of {lean}`v`
in the basis {lean}`b` has trivial class modulo signed deck monomials. -/
theorem mk_det_eq_one_of_eq_smul {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module A M] (b : Basis ι A M) {v : ι → M} (τ : Equiv.Perm ι) {u : ι → Aˣ}
    (hu : ∀ j, u j ∈ signedMonomialSubgroup m) (hv : ∀ j, v j = (u j : A) • b (τ j)) :
    mk m (b.det v) = 1 := by
  -- `v` is the basis `b` rescaled by the units `u ∘ τ⁻¹` and permuted by `τ`.
  have hv' : v = (b.unitsSMul (u ∘ τ.symm)) ∘ τ := funext fun j ↦ by
    simp [hv, Basis.unitsSMul_apply, Units.smul_def]
  rw [hv', AlternatingMap.map_perm, Basis.det_unitsSMul_self, Units.smul_def, zsmul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
  · simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      mk_neg, ← Units.coe_prod]
    exact (mk_coe_eq_one_iff m _).2 (prod_mem fun j _ ↦ hu _)

omit [IsArtinianRing Q] [IsReduced Q] in
/-- *Rescaled bases.* If the images under {lean}`f` of the units $`w(r)` have trivial classes modulo
signed deck monomials, then so does the image of the determinant of a basis {lean}`b` rescaled by
{lean}`w` with respect to {lean}`b`. -/
theorem mk_map_det_unitsSMul_self_eq_one {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module A M] (b : Basis ι A M) {w : ι → Aˣ}
    (hw : ∀ r, mk m' (f (w r)) = 1) :
    mk m' (f (b.det (b.unitsSMul w))) = 1 := by
  rw [Basis.det_unitsSMul_self, map_prod, map_prod]
  exact Finset.prod_eq_one fun r _ ↦ hw r

omit [IsArtinianRing Q] [IsReduced Q] in
/-- *Rescaled bases.* If the images under {lean}`f` of the units $`w(r)` have trivial classes modulo
signed deck monomials, then so does the image of the determinant of a basis {lean}`b` with respect
to {lean}`b` rescaled by {lean}`w`. -/
theorem mk_map_det_unitsSMul_eq_one {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module A M] (b : Basis ι A M) {w : ι → Aˣ} (hw : ∀ r, mk m' (f (w r)) = 1) :
    mk m' (f ((b.unitsSMul w).det b)) = 1 := by
  -- The determinant is the inverse of the unit `∏ r, w r`, whose image has trivial class.
  have h : (b.unitsSMul w).det b = ↑(∏ r, w r)⁻¹ := by
    rw [Basis.det_unitsSMul, smul_apply, Basis.det_self, smul_eq_mul, mul_one]
  have h' := (mk_inv_eq_one_iff m' (Units.map (f : A →* Q) (∏ r, w r))).2 <| by
    rw [Units.coe_map, MonoidHom.coe_ofClass, Units.coe_prod, ← Basis.det_unitsSMul_self b]
    exact mk_map_det_unitsSMul_self_eq_one b hw
  rwa [Units.coe_map_inv, MonoidHom.coe_ofClass, ← h] at h'

/-- *Torsion classes of isomorphic based complexes.* Let $`e : C \cong D` be an isomorphism of
two-periodic complexes with bases {lean}`c` and {lean}`c'`, which sends each basis vector $`c_i(j)`
to a signed deck monomial times the basis vector $`c'_i(\tau_i(j))`, along bijections $`\tau i` of
the index sets. Then the componentwise torsions of $`(C, c)` and $`(D, c')` have the same class
modulo the signed deck monomials of {lean}`Q`, for a ring homomorphism {lean}`f : A →+* Q` sending
deck monomials to deck monomials. -/
theorem mk_componentwiseParityTorsion_eq_of_iso
    {C D : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n n' : ZMod 2 → ℕ}
    {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {c' : ∀ i, Basis (Fin (n' i)) A (D.X i)}
    (hf : ∀ g, Units.map f (m g) = m' g) (e : C ≅ D) (τ : ∀ i, Fin (n i) ≃ Fin (n' i))
    {u : ∀ i, Fin (n i) → Aˣ} (hu : ∀ i j, u i j ∈ signedMonomialSubgroup m)
    (he : ∀ i j, (e.hom.f i).hom (c i j) = (u i j : A) • c' i (τ i j)) :
    mk m' (D.componentwiseParityTorsion c' f) = mk m' (C.componentwiseParityTorsion c f) := by
  obtain rfl : n = n' := funext fun i ↦ by simpa using Fintype.card_congr (τ i)
  rw [← componentwiseParityTorsion_map (c := c) (f := f) e]
  refine mk_componentwiseParityTorsion_eq_of_mk_det_eq_one hf fun i ↦ ?_
  -- The bases `c'` are the transported bases `c` up to signed deck monomials and the bijections.
  refine mk_det_eq_one_of_eq_smul _ (τ i).symm (u := fun j ↦ (u i ((τ i).symm j))⁻¹)
    (fun j ↦ inv_mem (hu i _)) fun j ↦ ?_
  rw [Basis.map_apply, Iso.toLinearEquiv_apply, Hom.isoApp_hom, he, smul_smul,
    Equiv.apply_symm_apply, Units.inv_mul, one_smul]

/-- *Reordering bases.* Reordering the bases of a based two-periodic complex by permutations
$`\pi i` does not change the class of its componentwise torsion modulo signed deck monomials: the
torsion only changes by the signs of the permutations. -/
theorem mk_componentwiseParityTorsion_reindex
    {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
    (c : ∀ i, Basis (Fin (n i)) A (C.X i)) (π : ∀ i, Equiv.Perm (Fin (n i))) (f : A →+* Q) :
    mk m' (C.componentwiseParityTorsion (fun i ↦ (c i).reindex (π i)) f) =
      mk m' (C.componentwiseParityTorsion c f) := by
  -- Reordering a basis by `π` multiplies its determinant by `sign π = ±1`.
  rw [componentwiseParityTorsion_eq_mul_det (c := c), map_mul, map_mul]
  simp [Basis.coe_reindex, Basis.det_reindex, AlternatingMap.map_perm, Units.smul_def,
    Basis.det_self]

end TauCeti.TorsionClass
