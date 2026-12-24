/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Semisimple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical
public import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of a spherical category is ribbon

Let $`C` be a rigid monoidal category with a pivotal structure $`\varphi`. Its Drinfeld centre
$`\operatorname{Center}(C)` is braided, rigid and pivotal
({name}`CategoryTheory.Center.pivotalCategory`), so it carries the twist
{name}`TauCeti.balancedOfBraidedPivotal` of $`\operatorname{Center}(C)`, which compares $`\varphi`
with the Drinfeld isomorphism $`u_X : X \cong X^{\vee\vee}` of the braiding of the centre. Both are
computed from data in $`C`: the braiding of the centre at $`(X, \beta)` is the half-braiding
$`\beta`, so $`u_X` contracts $`X` against $`X^{\vee}` through $`\beta(X^{\vee})`, and the inverse
twist of $`(X, \beta)` is the loop

$`X \to X \otimes X^{\vee} \otimes X \to X^{\vee} \otimes X \otimes X \to X`

that inserts the coevaluation $`\mathbb{1}_C \to X^{\vee} \otimes X` of the pivotal pairing of $`C`,
moves $`X` past $`X^{\vee}` with $`\beta(X^{\vee})`, and evaluates.

These computations are {name}`CategoryTheory.Center.drinfeldIso_hom_f` and
{name}`CategoryTheory.Center.balancedOfBraidedPivotal_twist_inv_app_f`, which need only the rigid
and pivotal structures and are stated with them in
{module}`TauCeti.CategoryTheory.Monoidal.Center.Rigid` and
{module}`TauCeti.CategoryTheory.Monoidal.Center.Pivotal`.

When $`C` is spherical, so is its centre ({name}`CategoryTheory.Center.sphericalCategory`). If
moreover the centre is a finite semisimple category over an algebraically closed field whose simple
objects have finite-dimensional endomorphisms, sphericity makes the induced twist ribbon (Müger).
The unit of the centre need not be simple. The semisimplicity of the centre is a hypothesis here: it
does not follow from that of $`C` alone (for a fusion category it also needs the global dimension of
$`C` to be nonzero), and it cannot simply be dropped, since in a non-semisimple braided category a
spherical pivotal structure need not induce a ribbon twist. When $`C` is a spherical fusion category
over an algebraically closed field $`k` with $`\operatorname{globalDim}(C) \ne 0` — and
unconditionally when $`\operatorname{char}(k) = 0`, where {name}`TauCeti.globalDim_ne_zero` applies
because $`C` is pivotal — finite semisimplicity of $`\operatorname{Center}(C)` is supplied by
{module}`TauCeti.CategoryTheory.Monoidal.Center.Semisimple`, giving
{forward (full := CategoryTheory.Center.ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero)}`ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero`
and
{forward (full := CategoryTheory.Center.ribbonCategory_of_sphericalCategory_of_charZero)}`ribbonCategory_of_sphericalCategory_of_charZero`.

## Main declarations

* {forward}`CategoryTheory.Center.ribbonCategory_of_sphericalCategory`: the twist induced on the
  centre of a spherical category is ribbon, when the centre is split finite semisimple;
* {forward}`CategoryTheory.Center.ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero`: the
  centre of a spherical fusion category with $`\operatorname{globalDim}(C) \ne 0` is ribbon;
* {forward}`CategoryTheory.Center.ribbonCategory_of_sphericalCategory_of_charZero`: the centre of a
  spherical fusion category in characteristic zero is ribbon.

## References

* M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra 180 (2003), Theorem 3.16
* P. Etingof, D. Nikshych, V. Ostrik, _On fusion categories_, Ann. of Math. *162* (2005),
  Theorem 2.15
* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.2,
  eq. (3) and Appendix A.2
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §§7.13, 8.10,
  9.3
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

section CenterSemisimple

variable (k : Type*) [Field k] [IsAlgClosed k] [SphericalCategory C] [Abelian C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory (Center C)]
  [hfin : ∀ (X : Center C) [Simple X], FiniteDimensional k (X ⟶ X)]

include hfin in
/-- *The centre of a spherical category is ribbon* (Müger). For a spherical category {lean}`C` whose
centre is a split finite semisimple category, the twist induced on {lean}`Center C` by its braiding
and its pivotal structure is ribbon. The twist is the one built from the pivotal structure induced
from {lean}`C`, not an arbitrary twist of the centre, and the abelian, linear, rigid and pivotal
structures of the centre are the canonical ones.

The finite-dimensionality of the endomorphisms of the simple objects of the centre is found by
instance search when {lean}`C` has finite-dimensional morphism spaces
({name}`CategoryTheory.Center.instFiniteDimensionalHom`). -/
theorem ribbonCategory_of_sphericalCategory :
    letI := balancedOfBraidedPivotal (Center C)
    RibbonCategory (Center C) :=
  TauCeti.ribbonCategory_of_sphericalCategory fun S _ ↦ (bijective_algebraMap_end_of_simple k S).2

end CenterSemisimple

section Fusion

variable (k : Type*) [Field k] [IsAlgClosed k] [SphericalCategory C] [Abelian C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

include k in
/-- *The centre of a spherical fusion category of nonzero global dimension is ribbon* (Müger,
Etingof–Nikshych–Ostrik). For a spherical fusion category {lean}`C` over an algebraically closed
field {lean}`k` with {lean}`globalDim C ≠ 0`, the twist induced on {lean}`Center C` by its braiding
and pivotal structure is ribbon. -/
theorem ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero [Fintype (SimpleClasses C)]
    (hdim : globalDim C ≠ 0) :
    letI := balancedOfBraidedPivotal (Center C)
    RibbonCategory (Center C) := by
  have := isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  exact ribbonCategory_of_sphericalCategory (hfin := inferInstance) k

include k in
/-- *The centre of a spherical fusion category in characteristic zero is ribbon* (Müger,
Etingof–Nikshych–Ostrik). For a spherical fusion category {lean}`C` over an algebraically closed
field {lean}`k` of characteristic zero, the twist induced on {lean}`Center C` by its braiding and
pivotal structure is ribbon. -/
theorem ribbonCategory_of_sphericalCategory_of_charZero [CharZero k] [Finite (SimpleClasses C)] :
    letI := balancedOfBraidedPivotal (Center C)
    RibbonCategory (Center C) := by
  classical
  let _ := Fintype.ofFinite (SimpleClasses C)
  exact ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero k (TauCeti.globalDim_ne_zero k C)

end Fusion

end CategoryTheory.Center
