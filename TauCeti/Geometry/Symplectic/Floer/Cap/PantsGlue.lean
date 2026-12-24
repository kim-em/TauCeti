/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing caps of periodic orbits along seamed pairs of pants and cylinders

The generators of the capped Floer complex of a closed manifold $`M` are the contractible
one-periodic orbits $`x` with a cap class $`q`, a class of discs bounding $`x` with the orientation
of discs ({name}`TauCeti.Floer.OrbitCapClass`, {name}`TauCeti.Floer.CappedOrbit`). The coefficient
of a pair of pants $`u` with inputs $`x_1`, $`x_2` and output $`x_0` in the pair-of-pants product is
indexed by its class $`A = D_0 + u - D_1 - D_2` in the spherical period group $`\Gamma`, relative to
caps $`D_1`, $`D_2`, $`D_0` of the three orbits. This file constructs the gluing of caps of the
inputs along $`u` for actual orbits, which in general have three different base points, proves that
it is equivariant in each input, and deduces that the topological energy and the index of a pair of
pants do not depend on the caps. It does the same for cylinders between two orbits.

*Seamed pairs of pants.* Cut along two seams $`p_1` and $`p_2` running from the base points of the
inputs to the base point of the output, a pair of pants is a homotopy of loops at the base point
$`x_0 0` of the output, from the loop of $`x_0` to the concatenation of the input loops conjugated
along their seams. Its homotopy class is a morphism

a morphism $`P` from $`x_0` to the concatenation of the conjugate of $`x_1` along $`p_1` and the
conjugate of $`x_2` along $`p_2`

in the fundamental groupoid of the loop space $`\Omega M (x_0 0)`. Caps of the inputs are
transported along the seams ({name}`TauCeti.Floer.SphericalCapClass.transport`) and glued side by
side on top of $`P` ({name}`TauCeti.Floer.SphericalCapClass.pantsGlue`). This is
{forward}`TauCeti.Floer.OrbitCapClass.pantsGlue` applied to $`p_1`, $`p_2` and $`P`, the gluing map
of the class of a pair of pants of capped Hamiltonian Floer theory:
$`\operatorname{productClass}(\operatorname{pantsGlue}(p_1, p_2, P), q_1, q_2, q_0)` is the class
$`A`.

The seams are auxiliary: only their homotopy classes matter. Moving the seams along homotopies
$`H_1` and $`H_2` relative to their end points cuts the same pair of pants into $`P` followed, on
each input, by the path of loops traced by conjugation along the homotopy
({name}`Path.Homotopy.conjLoop`), and gluing along the new seamed pair of pants gives the same cap
classes ({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_pantsGlue`), hence the same class $`A`.

*Equivariance.* On a path-connected $`M`, transport and gluing commute with recapping, so the gluing
map is equivariant in each input for the recapping of orbit cap classes
({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
{forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`): gluing a class $`B` to the disc of an
input cap glues $`B` to the disc of the glued cap. The orbit cap classes glue $`B` to the disc
oriented from its centre to the orbit, the reverse of the orientation of
{name (full := TauCeti.Floer.SphericalCapClass)}`SphericalCapClass`, so the class of a pair of pants
is minus the class formed with the cap classes of the loops
({forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`). With equivariance, the
product-class laws of {module}`TauCeti.Geometry.Symplectic.Floer.Cap.Basic` and
{module}`TauCeti.Geometry.Symplectic.Floer.Cap.Sewing` apply to actual capped orbits: recapping the
output by $`B` adds $`B` to $`A`, recapping an input subtracts it, and $`A` at arbitrary caps is its
value at reference caps corrected by the recapping classes.

*Energy and index.* For a closed $`C^1` two-form $`\sigma` whose integral over spheres is $`\omega`,
and Hamiltonians $`\operatorname{Ham}_1`, $`\operatorname{Ham}_2`, $`\operatorname{Ham}_0` whose
fields have the orbits $`x_1`, $`x_2`, $`x_0`, the topological energy

$`A_{\operatorname{Ham}_1}(x_1, q_1) + A_{\operatorname{Ham}_2}(x_2, q_2) - A_{\operatorname{Ham}_0}(x_0, q_0) + \omega(A)`

of a pair of pants does not depend on the caps
({forward}`TauCeti.Floer.CappedOrbit.action_add_sub_add_area_productClass_eq`), since recapping
raises the capped action by the area ({name}`TauCeti.Floer.CappedOrbit.action_vadd`). For
Hamiltonian vector fields of a symplectic form, with $`c` the first Chern number on spherical
classes, the expected index $`\mu_1 + \mu_2 - \mu_0 + 2 c_1(A)` of the gradings of the capped orbits
does not depend on the caps either
({forward}`TauCeti.Floer.CappedOrbit.grading_add_sub_add_two_mul_chern_productClass_eq`); the
expected Fredholm index of the pair of pants in class $`A` is this number minus half the dimension
of $`M`.

*Cylinders.* A cylinder from an orbit $`x_1` to an orbit $`x_0`, such as a Floer cylinder or a
continuation cylinder, is a free homotopy of loops $`F` from the loop of $`x_1` to that of $`x_0`,
whose base point moves along a seam. Caps of $`x_1` lift along $`F` to caps of $`x_0`
({name}`TauCeti.Floer.SphericalCapClass.transportAlong`), equivariantly for the orbit cap classes
({forward}`TauCeti.Floer.OrbitCapClass.transportAlong_vadd`). So the class of the cylinder relative
to caps $`q_1` and $`q_0`,
$`\operatorname{cylinderClass}(\operatorname{transportAlong}(F), q_1, q_0)`, obeys the cylinder laws
of {module}`TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder`, and the topological energy
$`A_{\operatorname{Ham}_1}(x_1, q_1) - A_{\operatorname{Ham}_0}(x_0, q_0) + \omega(A)` and the index
$`\mu_1 - \mu_0 + 2 c_1(A)` of a cylinder do not depend on the caps
({forward}`TauCeti.Floer.CappedOrbit.action_sub_add_area_cylinderClass_eq`,
{forward}`TauCeti.Floer.CappedOrbit.grading_sub_add_two_mul_chern_cylinderClass_eq`).

*Cylinders glued into each other.* Two cylinders $`F` from $`x_1` to $`x'` and $`G` from $`x'` to
$`x_0`, such as the two Floer cylinders into which a cylinder breaks at the orbit $`x'`, glue into
the cylinder {name}`ContinuousMap.HomotopyWith.trans` of $`F` and $`G`. Lifting caps along it is
lifting them along $`F` and then along $`G`
({forward}`TauCeti.Floer.OrbitCapClass.transportAlong_trans`, from
{name}`TauCeti.Floer.SphericalCapClass.transportAlong_trans`), so its class is the class of $`F`
plus the class of $`G`, whatever cap class is chosen at $`x'`
({forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong_trans`).

*Cylinders glued into an input.* A cylinder $`F` from an orbit $`x_1'` to the first input $`x_1` of
a seamed pair of pants $`P`, such as a Floer cylinder breaking off at that input, glues to $`P` into
a seamed pair of pants with inputs $`x_1'` and $`x_2`: its first seam is the seam of $`F` followed
by $`p_1`, and its homotopy of loops is $`P` followed by the based homotopy built from $`F` and the
seam $`p_1` on the first input. Lifting cap classes along $`F` and then gluing along $`P` is gluing
along this composite, for loops in any space
({forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`) and for orbits
({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`, and
{forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right` at the second input), and the
class of the composite is the class of $`P` plus the class of $`F`, whatever cap class is chosen at
the intermediate orbit
({forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_left`,
{forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_right`).

*Cylinders glued into the output.* A cylinder $`F` from the output $`x_0` of a seamed pair of pants
$`P` to an orbit $`x_0'`, such as a Floer cylinder breaking off at the output, glues to $`P` into a
seamed pair of pants with output $`x_0'`: its seams are $`p_1` and $`p_2` followed by the seam
{name (full := ContinuousMap.HomotopyWith.basepointPath)}`basepointPath` of $`F`. Its homotopy of
loops at $`x_0' 0`, {forward}`ContinuousMap.HomotopyWith.pantsTransHom` applied to $`F`, $`p_1`,
$`p_2` and $`P`, is the reverse of
{name (full := ContinuousMap.HomotopyWith.conjLoopHom)}`conjLoopHom` for $`F`, then $`P` moved
along the seam of $`F` ({forward}`Path.pantsConjHom`): $`P` conjugated along the seam, then the
comparison {name}`Path.conjLoopTransHom` of the conjugate of a concatenation of loops with the
concatenation of the conjugates, then on each input the reverse of the reparametrization
{name}`Path.conjLoopTransPath` between conjugation along a concatenated path and successive
conjugation. Gluing along $`P` and then lifting the cap class along $`F` is gluing along this
composite, for loops in any space
({forward}`TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue_transport`, from the same
statement for transport along a path,
{forward}`TauCeti.Floer.SphericalCapClass.transport_pantsGlue_transport`) and for orbits
({forward}`TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`), and the class of the composite is
the class of $`P` plus the class of $`F`, whatever cap class is chosen at the intermediate orbit
$`x_0` ({forward}`TauCeti.Floer.OrbitCapClass.productClass_transportAlong_pantsGlue`). With the
input ends, this makes the class of a configuration additive whichever end of the pair of pants a
cylinder breaks off at.

*Seamed cylinders.* A cylinder from an orbit $`x_1` to an orbit $`x_0` cut along a seam $`p` is a
homotopy class $`C` of homotopies of loops at $`x_0 0` from the loop of $`x_0` to the loop of $`x_1`
conjugated along $`p`. Caps of $`x_1` glue along it to caps of $`x_0`
({forward}`TauCeti.Floer.OrbitCapClass.cylinderGlue` applied to $`p` and $`C`), equivariantly
({forward}`TauCeti.Floer.OrbitCapClass.cylinderGlue_vadd`), and lifting caps along a free homotopy
of loops is the case of its own seam
({forward}`TauCeti.Floer.OrbitCapClass.transportAlong_eq_cylinderGlue`).

*Discs glued into an input.* A disc capping the first input of a seamed pair of pants $`P`, such as
a plane of the PSS maps asymptotic to $`x_1`, leaves a seamed cylinder from the second input to the
output: if the cap class $`q_1` is the class of a raw cap $`D_1`, gluing $`q_1` along $`P` is gluing
along the cylinder with seam $`p_2` obtained by capping $`P` with $`D_1` transported along $`p_1`
({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_left`, and
{forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_right` at the second input). The
disc is counted in the class $`r_1 -_{v} q_1` relative to a reference cap class $`r_1`, and the
class of the cylinder is the class of $`P` relative to $`r_1` plus the class of the disc
({forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_cylinderGlue_pantsCapLeft`,
{forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_cylinderGlue_pantsCapRight`).

## Main definitions

* {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue`: gluing caps of the inputs along a seamed pair of
  pants.
* {forward}`TauCeti.Floer.OrbitCapClass.transportAlong`: lifting caps along a cylinder between two
  orbits.
* {forward}`TauCeti.Floer.OrbitCapClass.cylinderGlue`: gluing caps along a seamed cylinder.
* {forward}`Path.pantsConjHom` applied to $`p`, $`p_1`, $`p_2` and $`P`: a pair of pants $`P` with
  seams $`p_1` and $`p_2`, moved along a path $`p` out of the base point of its output onto the
  concatenated seams.
* {forward}`ContinuousMap.HomotopyWith.pantsTransHom` applied to $`F`, $`p_1`, $`p_2` and $`P`: a
  pair of pants $`P` with seams $`p_1` and $`p_2`, moved along a free homotopy of loops $`F` out of
  its output onto the concatenated seams.

## Main results

* {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
  {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`: gluing along a seamed pair of pants
  is equivariant in each input.
* {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_pantsGlue`: moving the seams within their
  homotopy classes does not change the gluing map.
* {forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`: the class of a pair of pants
  relative to orbit cap classes, in terms of the cap classes of the loops.
* {forward}`TauCeti.Floer.OrbitCapClass.transportAlong_vadd`: lifting caps along a cylinder is
  equivariant.
* {forward}`TauCeti.Floer.OrbitCapClass.transportAlong_trans`,
  {forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong_trans`: lifting caps along two
  cylinders glued at an orbit is lifting them along each in turn, and their classes add.
* {forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`,
  {forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_right`: for loops in
  any space, a free homotopy of loops glued into an input of a pair of pants with seams gives a pair
  of pants with the concatenated seam.
* {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`,
  {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right`: a cylinder glued into an
  input of a seamed pair of pants gives a seamed pair of pants.
* {forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_left`,
  {forward}`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_right`: the classes of
  the pair of pants and of the cylinder add.
* {forward}`TauCeti.Floer.SphericalCapClass.transport_pantsGlue_transport`,
  {forward}`TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue_transport`: for loops in any
  space, a path or a free homotopy of loops glued onto the output of a pair of pants with seams
  gives a pair of pants with the concatenated seams.
* {forward}`TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`: a cylinder glued into the output
  of a seamed pair of pants gives a seamed pair of pants.
* {forward}`TauCeti.Floer.OrbitCapClass.productClass_transportAlong_pantsGlue`: the classes of the
  pair of pants and of the cylinder add.
* {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_left`,
  {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_right`: a disc glued into an input
  of a seamed pair of pants gives a seamed cylinder.
* {forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_cylinderGlue_pantsCapLeft`,
  {forward}`TauCeti.Floer.OrbitCapClass.cylinderClass_cylinderGlue_pantsCapRight`: the classes of
  the pair of pants and of the disc add.
* {forward}`TauCeti.Floer.CappedOrbit.action_add_sub_add_area_productClass_eq`,
  {forward}`TauCeti.Floer.CappedOrbit.grading_add_sub_add_two_mul_chern_productClass_eq`: the
  topological energy and the index of a pair of pants do not depend on the caps.
* {forward}`TauCeti.Floer.CappedOrbit.action_sub_add_area_cylinderClass_eq`,
  {forward}`TauCeti.Floer.CappedOrbit.grading_sub_add_two_mul_chern_cylinderClass_eq`: the same for
  a cylinder.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the classes of
  connecting cylinders.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their boundary orbits.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap AlgebraicTopology HomotopyGroup
-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
open scoped Manifold Topology Topology.Homotopy

/-! ### Pairs of pants moved along a path or a free homotopy of loops out of their output -/

namespace Path

-- The loops are bound after the path `p`: a loop in `Ω X x` is a `Path x x`, so as an earlier
-- implicit argument it would receive `p` in the dot notation `p.pantsConjHom`.
variable {X : Type*} [TopologicalSpace X] {x y₁ y₂ z : X}

/-- *A pair of pants moved along a path out of its base point.* For a homotopy {lean}`P` from
{lean}`γ₀` to {lean}`(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)` at {lean}`x` and a path {lean}`p` from
{lean}`x` to {lean}`z`, the morphism, in the fundamental groupoid of {lean}`Ω X z`, from the
conjugate {lean}`p.conjLoop γ₀` to the concatenation of the conjugates of {lean}`γ₁` and {lean}`γ₂`
along the concatenated seams $`p_1 \cdot p` and $`p_2 \cdot p`. It is {lean}`P` conjugated along
{lean}`p`, then the comparison {name}`Path.conjLoopTransHom` of the conjugate of a concatenation
with the concatenation of the conjugates, then on each input the reverse of the reparametrization
{name}`Path.conjLoopTransPath`. This is {lean}`P` re-based along {lean}`p`, the piece that enters
the four-holed sphere when {lean}`P` is sewn into an input of another pair of pants whose seam there
is {lean}`p` (see
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.SeamedFourHoledSphere")}`TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_left`).
-/
def pantsConjHom (p : Path x z) {γ₀ : Ω X x} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂} (p₁ : Path y₁ x)
    (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    (⟨p.conjLoop γ₀⟩ : FundamentalGroupoid (Ω X z)) ⟶
      ⟨((p₁.trans p).conjLoop γ₁).trans ((p₂.trans p).conjLoop γ₂)⟩ :=
  (FundamentalGroupoid.map p.conjLoop).map P ≫ p.conjLoopTransHom _ _ ≫
    HSpace.pathHmul
      (Groupoid.inv (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₁ p γ₁))))
      (Groupoid.inv (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₂ p γ₂))))

theorem pantsConjHom_def (p : Path x z) {γ₀ : Ω X x} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂}
    (p₁ : Path y₁ x) (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    p.pantsConjHom p₁ p₂ P =
      (FundamentalGroupoid.map p.conjLoop).map P ≫ p.conjLoopTransHom _ _ ≫
        HSpace.pathHmul
          (Groupoid.inv (FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₁ p γ₁))))
          (Groupoid.inv (FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₂ p γ₂)))) :=
  (rfl)

end Path

namespace ContinuousMap.HomotopyWith

variable {X : Type*} [TopologicalSpace X] {x y₁ y₂ z : X} {γ₀ : Ω X x} {γ₀' : Ω X z}
  {γ₁ : Ω X y₁} {γ₂ : Ω X y₂} (F : HomotopyWith γ₀.toContinuousMap γ₀'.toContinuousMap
      fun g => g 0 = g 1)

/-- *A pair of pants moved along a free homotopy of loops out of its output.* For a homotopy
{lean}`P` from {lean}`γ₀` to {lean}`(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)` and a free homotopy of
loops {lean}`F` from {lean}`γ₀` to {lean}`γ₀'`, the morphism, in the fundamental groupoid of
{lean}`Ω X z`, from {lean}`γ₀'` to the concatenation of the conjugates of {lean}`γ₁` and {lean}`γ₂`
along the concatenated seams {lean}`p₁.trans F.basepointPath` and {lean}`p₂.trans F.basepointPath`.
It is the reverse of {lean}`F.conjLoopHom`, then {lean}`P` moved along the seam
{lean}`F.basepointPath` ({name}`Path.pantsConjHom`). -/
def pantsTransHom (p₁ : Path y₁ x) (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    (⟨γ₀'⟩ : FundamentalGroupoid (Ω X z)) ⟶
      ⟨((p₁.trans F.basepointPath).conjLoop γ₁).trans ((p₂.trans F.basepointPath).conjLoop γ₂)⟩ :=
  inv F.conjLoopHom ≫ F.basepointPath.pantsConjHom p₁ p₂ P

theorem pantsTransHom_def (p₁ : Path y₁ x) (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    F.pantsTransHom p₁ p₂ P = inv F.conjLoopHom ≫ F.basepointPath.pantsConjHom p₁ p₂ P :=
  (rfl)

end ContinuousMap.HomotopyWith

namespace TauCeti.Floer

/-! ### Free homotopies of loops glued into an input of a pair of pants -/

namespace SphericalCapClass

section InputHomotopy

variable {X : Type} [TopologicalSpace X] {x y₁ y₂ y₃ : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ δ : Ω X x} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂} {γ₃ : Ω X y₃}

/-- *A free homotopy of loops glued into the first input of a pair of pants.* Lifting a cap class
{lean}`q₃` of {lean}`γ₃` along a free homotopy of loops {lean}`F` from {lean}`γ₃` to {lean}`γ₁`,
transporting it along a seam {lean}`p₁` and gluing it along a pair of pants {lean}`P` is gluing
along {lean}`P` followed by the based homotopy {lean}`F.conjLoopTransHom p₁` on the first input,
after transport along the concatenated seam {lean}`F.basepointPath.trans p₁`. -/
theorem pantsGlue_transport_transportAlong_left (p₁ : Path y₁ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans δ⟩)
    (F : HomotopyWith γ₃.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (q₃ : SphericalCapClass ω c γ₃) (q : SphericalCapClass ω c δ) :
    pantsGlue P (transport p₁ (transportAlong F q₃)) q =
      pantsGlue (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _))
        (transport (F.basepointPath.trans p₁) q₃) q := by
  rw [transport_transportAlong, ← pantsGlue_glue_glue, glue_id]

/-- *A free homotopy of loops glued into the second input of a pair of pants.* Lifting a cap class
{lean}`q₃` of {lean}`γ₃` along a free homotopy of loops {lean}`F` from {lean}`γ₃` to {lean}`γ₂`,
transporting it along a seam {lean}`p₂` and gluing it along a pair of pants {lean}`P` is gluing
along {lean}`P` followed by the based homotopy {lean}`F.conjLoopTransHom p₂` on the second input,
after transport along the concatenated seam {lean}`F.basepointPath.trans p₂`. -/
theorem pantsGlue_transport_transportAlong_right (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith γ₃.toContinuousMap γ₂.toContinuousMap fun g => g 0 = g 1)
    (q : SphericalCapClass ω c δ) (q₃ : SphericalCapClass ω c γ₃) :
    pantsGlue P q (transport p₂ (transportAlong F q₃)) =
      pantsGlue (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q
        (transport (F.basepointPath.trans p₂) q₃) := by
  rw [transport_transportAlong, ← pantsGlue_glue_glue, glue_id]

end InputHomotopy

section OutputHomotopy

variable {X : Type} [TopologicalSpace X] {x y₁ y₂ z : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ : Ω X x} {γ₀' : Ω X z} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂}

/-- *A path glued onto the output of a pair of pants.* Gluing cap classes {lean}`q₁` and {lean}`q₂`,
transported along seams {lean}`p₁` and {lean}`p₂`, along a pair of pants {lean}`P`, and transporting
the result along a path {lean}`p` out of the base point of the output, is gluing them along a pair
of pants with the concatenated seams $`p_1 \cdot p` and $`p_2 \cdot p`, whose homotopy of loops is
{lean}`p.pantsConjHom p₁ p₂ P`. -/
theorem transport_pantsGlue_transport (p : Path x z) (p₁ : Path y₁ x) (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    transport p (pantsGlue P (transport p₁ q₁) (transport p₂ q₂)) =
      pantsGlue (p.pantsConjHom p₁ p₂ P) (transport (p₁.trans p) q₁)
        (transport (p₂.trans p) q₂) := by
  rw [transport_pantsGlue, transport_transport, transport_transport, pantsGlue_glue_glue,
    Path.pantsConjHom_def]
  -- the middle object of `HSpace.pathHmul` agrees with the concatenation `γ₁ ⬝ γ₂` only after
  -- unfolding the H-space structure of the loop space, so the reassociation is written as a term
  exact congrArg (fun Q => pantsGlue Q _ _) (Category.assoc _ _ _)

/-- *A free homotopy of loops glued into the output of a pair of pants.* Gluing cap classes
{lean}`q₁` and {lean}`q₂`, transported along seams {lean}`p₁` and {lean}`p₂`, along a pair of pants
{lean}`P`, and lifting the result along a free homotopy of loops {lean}`F` out of the output, is
gluing them along a pair of pants with the concatenated seams {lean}`p₁.trans F.basepointPath` and
{lean}`p₂.trans F.basepointPath`, whose homotopy of loops is {lean}`F.pantsTransHom p₁ p₂ P`. -/
theorem transportAlong_pantsGlue_transport (p₁ : Path y₁ x) (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith γ₀.toContinuousMap γ₀'.toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    transportAlong F (pantsGlue P (transport p₁ q₁) (transport p₂ q₂)) =
      pantsGlue (F.pantsTransHom p₁ p₂ P) (transport (p₁.trans F.basepointPath) q₁)
        (transport (p₂.trans F.basepointPath) q₂) := by
  rw [transportAlong_def, transport_pantsGlue_transport, glue_pantsGlue,
    HomotopyWith.pantsTransHom_def]

end OutputHomotopy

end SphericalCapClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X₀ X₁ X₂ : ℝ → (x : M) → TangentSpace I x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x₀ : contractiblePeriodicSolutions X₀ 1} {x₁ : contractiblePeriodicSolutions X₁ 1}
  {x₂ : contractiblePeriodicSolutions X₂ 1}

/-! ### Seamed pairs of pants -/

namespace OrbitCapClass

section PairOfPants

variable (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- *Gluing caps of orbits along a seamed pair of pants.* For seams {lean}`p₁` and {lean}`p₂` from
the base points of the input orbits {lean}`x₁` and {lean}`x₂` to the base point of the output orbit
{lean}`x₀`, and a pair of pants {lean}`P`, a homotopy class of homotopies of loops at $`x_0 0` from
the loop of {lean}`x₀` to the concatenation of the input loops conjugated along the seams, the cap
class of {lean}`x₀` obtained by transporting cap classes {lean}`q₁` of {lean}`x₁` and {lean}`q₂` of
{lean}`x₂` along the seams and gluing them side by side on top of {lean}`P`. -/
def pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) : OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm <| SphericalCapClass.pantsGlue P
    (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
    (SphericalCapClass.transport p₂ (toSphericalCapClass q₂))

/-- The glued cap class is computed on the cap classes of the loops by transport along the seams
and {name}`TauCeti.Floer.SphericalCapClass.pantsGlue`. -/
@[simp]
theorem toSphericalCapClass_pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    toSphericalCapClass (pantsGlue p₁ p₂ P q₁ q₂) =
      SphericalCapClass.pantsGlue P (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
        (SphericalCapClass.transport p₂ (toSphericalCapClass q₂)) :=
  Equiv.apply_symm_apply _ _

/-- *Changing the seams within their homotopy classes.* Let {lean}`H₁` and {lean}`H₂` be homotopies
relative to the end points from the seams {lean}`p₁`, {lean}`p₂` to seams {lean}`p₁'`, {lean}`p₂'`.
Cutting the same pair of pants along the new seams gives the pair of pants {lean}`P` followed, on
each input, by the trace of conjugation along the homotopy ({name}`Path.Homotopy.conjLoop`), the
path of loops from {lean}`p₁.conjLoop (orbitLoop x₁)` to {lean}`p₁'.conjLoop (orbitLoop x₁)` and
from {lean}`p₂.conjLoop (orbitLoop x₂)` to {lean}`p₂'.conjLoop (orbitLoop x₂)`. Gluing cap classes
along the two seamed pairs of pants gives the same cap class of the output, so the gluing map, and
with it the class {name}`TauCeti.Floer.productClass` of the pair of pants, depends on the seams only
through their homotopy classes. -/
theorem pantsGlue_eq_pantsGlue {p₁' : Path (x₁.val 0) (x₀.val 0)}
    {p₂' : Path (x₂.val 0) (x₀.val 0)} (H₁ : Path.Homotopy p₁ p₁') (H₂ : Path.Homotopy p₂ p₂') :
    pantsGlue (ω := ω) (c := c) p₁ p₂ P =
      pantsGlue p₁' p₂' (P ≫ HSpace.pathHmul
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          (H₁.conjLoop.evalAt (orbitLoop x₁))))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          (H₂.conjLoop.evalAt (orbitLoop x₂))))) := by
  funext q₁ q₂
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue,
    SphericalCapClass.transport_eq_glue_transport H₁,
    SphericalCapClass.transport_eq_glue_transport H₂, SphericalCapClass.pantsGlue_glue_glue]

variable [PathConnectedSpace M]

/-- *The class of a seamed pair of pants* relative to orbit cap classes {lean}`q₁`, {lean}`q₂`,
{lean}`q₀` is minus its class relative to the corresponding cap classes of the loops, since orbit
cap classes glue classes of the period group to the disc with the opposite orientation. -/
theorem productClass_pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ =
      -productClass (SphericalCapClass.pantsGlue P)
        (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
        (SphericalCapClass.transport p₂ (toSphericalCapClass q₂)) (toSphericalCapClass q₀) := by
  rw [productClass_def, productClass_def, vsub_def, toSphericalCapClass_pantsGlue]

/-- *Gluing along a seamed pair of pants is equivariant in the first input*: gluing a class
{lean}`B` of the period group to the disc of the first input cap glues {lean}`B` to the disc of the
glued cap. -/
@[simp]
theorem pantsGlue_vadd_left (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) : pantsGlue p₁ p₂ P (B +ᵥ q₁) q₂ = B +ᵥ pantsGlue p₁ p₂ P q₁ q₂ :=
  toSphericalCapClass.injective (by simp)

/-- *Gluing along a seamed pair of pants is equivariant in the second input*: gluing a class
{lean}`B` of the period group to the disc of the second input cap glues {lean}`B` to the disc of the
glued cap. -/
@[simp]
theorem pantsGlue_vadd_right (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) : pantsGlue p₁ p₂ P q₁ (B +ᵥ q₂) = B +ᵥ pantsGlue p₁ p₂ P q₁ q₂ :=
  toSphericalCapClass.injective (by simp)

/-- Changing the first input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_left (q₁' q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P q₁' q₂ -ᵥ pantsGlue p₁ p₂ P q₁ q₂ = q₁' -ᵥ q₁ := by
  rw [← vsub_vadd q₁' q₁, pantsGlue_vadd_left, vadd_vsub, vsub_vadd]

/-- Changing the second input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_right (q₁ : OrbitCapClass ω c x₁) (q₂' q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P q₁ q₂' -ᵥ pantsGlue p₁ p₂ P q₁ q₂ = q₂' -ᵥ q₂ := by
  rw [← vsub_vadd q₂' q₂, pantsGlue_vadd_right, vadd_vsub, vsub_vadd]

end PairOfPants

/-! ### Cylinders between orbits -/

section Cylinder

variable (F : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
    fun g => g 0 = g 1)

/-- *Lifting caps of orbits along a cylinder.* For a free homotopy of loops {lean}`F` from the loop
of the orbit {lean}`x₁` to that of the orbit {lean}`x₀`, such as a Floer cylinder, the cap class of
{lean}`x₀` obtained by following a cap class of {lean}`x₁` along the loops of {lean}`F`
({name}`TauCeti.Floer.SphericalCapClass.transportAlong`). -/
def transportAlong (q : OrbitCapClass ω c x₁) : OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm (SphericalCapClass.transportAlong F (toSphericalCapClass q))

/-- The lifted cap class is computed on the cap classes of the loops by
{name}`TauCeti.Floer.SphericalCapClass.transportAlong`. -/
@[simp]
theorem toSphericalCapClass_transportAlong (q : OrbitCapClass ω c x₁) :
    toSphericalCapClass (transportAlong F q) =
      SphericalCapClass.transportAlong F (toSphericalCapClass q) :=
  Equiv.apply_symm_apply _ _

/-- Two cylinders which lift the cap classes of the loops alike lift the cap classes of the orbits
alike. -/
theorem transportAlong_eq_of_sphericalCapClass_transportAlong_eq
    {G : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
      fun g => g 0 = g 1}
    (h : SphericalCapClass.transportAlong (ω := ω) (c := c) F =
      SphericalCapClass.transportAlong G) :
    transportAlong (ω := ω) (c := c) F = transportAlong G :=
  funext fun q => toSphericalCapClass.injective (by
    rw [toSphericalCapClass_transportAlong, toSphericalCapClass_transportAlong, h])

/-- Lifting caps along a cylinder preserves the class of the period group by which two cap classes
differ. -/
@[simp]
theorem transportAlong_vsub_transportAlong (q' q : OrbitCapClass ω c x₁) :
    transportAlong F q' -ᵥ transportAlong F q = q' -ᵥ q := by
  rw [vsub_def, vsub_def, toSphericalCapClass_transportAlong, toSphericalCapClass_transportAlong,
    SphericalCapClass.transportAlong_vsub_transportAlong]

variable [PathConnectedSpace M]

/-- *The class of a cylinder* relative to orbit cap classes {lean}`q₁` and {lean}`q₀` is minus its
class relative to the corresponding cap classes of the loops. -/
theorem cylinderClass_transportAlong (q₁ : OrbitCapClass ω c x₁) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (transportAlong F) q₁ q₀ =
      -cylinderClass (SphericalCapClass.transportAlong F) (toSphericalCapClass q₁)
        (toSphericalCapClass q₀) := by
  rw [cylinderClass_def, cylinderClass_def, vsub_def, toSphericalCapClass_transportAlong]

/-- *Lifting caps along a cylinder is equivariant*: gluing a class {lean}`B` of the period group to
the disc of a cap class of {lean}`x₁` glues {lean}`B` to the disc of the lifted cap class. -/
@[simp]
theorem transportAlong_vadd (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x₁) :
    transportAlong F (B +ᵥ q) = B +ᵥ transportAlong F q :=
  toSphericalCapClass.injective (by simp)

end Cylinder

/-! ### Cylinders glued into each other -/

section BrokenCylinder

variable {X' : ℝ → (x : M) → TangentSpace I x} {x' : contractiblePeriodicSolutions X' 1}
  (F : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x').toContinuousMap
    fun g => g 0 = g 1)
  (G : HomotopyWith (orbitLoop x').toContinuousMap (orbitLoop x₀).toContinuousMap
    fun g => g 0 = g 1)

/-- *Lifting caps along two cylinders glued at an orbit* is lifting them along each in turn: for
cylinders {lean}`F` from {lean}`x₁` to {lean}`x'` and {lean}`G` from {lean}`x'` to {lean}`x₀`, such
as two Floer cylinders into which a cylinder breaks at {lean}`x'`, lifting a cap class of {lean}`x₁`
along the glued cylinder {lean}`F.trans G` is lifting it along {lean}`F` and then along {lean}`G`.
-/
@[simp]
theorem transportAlong_trans (q : OrbitCapClass ω c x₁) :
    transportAlong (F.trans G) q = transportAlong G (transportAlong F q) :=
  toSphericalCapClass.injective (by simp)

variable [PathConnectedSpace M]

/-- *Classes add when a cylinder breaks into two cylinders.* The class of the cylinder glued from
{lean}`F` and {lean}`G` at the orbit {lean}`x'`, relative to caps {lean}`q₁` of {lean}`x₁` and
{lean}`q₀` of {lean}`x₀`, is the class of {lean}`F` plus the class of {lean}`G`, for any cap class
{lean}`q'` of the intermediate orbit {lean}`x'`. -/
theorem cylinderClass_transportAlong_trans (q₁ : OrbitCapClass ω c x₁)
    (q' : OrbitCapClass ω c x') (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (transportAlong (F.trans G)) q₁ q₀ =
      cylinderClass (transportAlong F) q₁ q' + cylinderClass (transportAlong G) q' q₀ := by
  rw [funext (transportAlong_trans (ω := ω) (c := c) F G)]
  exact (cylinderClass_comp (transportAlong F) (transportAlong G) (transportAlong_vadd G) q₁ q'
    q₀).trans (add_comm _ _)

end BrokenCylinder

/-! ### Seamed cylinders -/

section SeamedCylinder

variable (p : Path (x₁.val 0) (x₀.val 0))
  (C : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶ ⟨p.conjLoop (orbitLoop x₁)⟩)

/-- *Gluing caps of orbits along a seamed cylinder.* For a seam {lean}`p` from the base point of an
orbit {lean}`x₁` to the base point of an orbit {lean}`x₀`, and a cylinder {name}`C` cut along it, a
homotopy class of homotopies of loops at $`x_0 0` from the loop of {lean}`x₀` to the loop of
{lean}`x₁` conjugated along {lean}`p`, the cap class of {lean}`x₀` obtained by transporting a cap
class of {lean}`x₁` along {lean}`p` and gluing it on top of {name}`C`. Lifting caps along a free
homotopy of loops is the case of its own seam and based class
({forward}`TauCeti.Floer.OrbitCapClass.transportAlong_eq_cylinderGlue`); a pair of pants with a
capped input is another ({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_left`). -/
def cylinderGlue (q : OrbitCapClass ω c x₁) : OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm <|
    SphericalCapClass.glue C (SphericalCapClass.transport p (toSphericalCapClass q))

/-- The cap class glued along a seamed cylinder is computed on the cap classes of the loops by
transport along the seam and {name}`TauCeti.Floer.SphericalCapClass.glue`. -/
@[simp]
theorem toSphericalCapClass_cylinderGlue (q : OrbitCapClass ω c x₁) :
    toSphericalCapClass (cylinderGlue p C q) =
      SphericalCapClass.glue C (SphericalCapClass.transport p (toSphericalCapClass q)) :=
  Equiv.apply_symm_apply _ _

/-- *Lifting caps along a cylinder is gluing along a seamed cylinder*: the seam is the path
{lean}`F.basepointPath` traced by the base point of the loops of {lean}`F`, and the cylinder is the
reverse of the based homotopy class {lean}`F.conjLoopHom`. -/
theorem transportAlong_eq_cylinderGlue
    (F : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
      fun g => g 0 = g 1) :
    transportAlong (ω := ω) (c := c) F = cylinderGlue F.basepointPath (inv F.conjLoopHom) :=
  funext fun q => toSphericalCapClass.injective <| by
    rw [toSphericalCapClass_transportAlong, toSphericalCapClass_cylinderGlue,
      SphericalCapClass.transportAlong_def]

/-- Gluing along a seamed cylinder preserves the class of the period group by which two cap
classes differ. -/
@[simp]
theorem cylinderGlue_vsub_cylinderGlue (q' q : OrbitCapClass ω c x₁) :
    cylinderGlue p C q' -ᵥ cylinderGlue p C q = q' -ᵥ q := by
  rw [vsub_def, vsub_def, toSphericalCapClass_cylinderGlue, toSphericalCapClass_cylinderGlue,
    SphericalCapClass.glue_vsub_glue, SphericalCapClass.transport_vsub_transport]

variable [PathConnectedSpace M]

/-- *Gluing along a seamed cylinder is equivariant*: gluing a class {lean}`B` of the period group to
the disc of a cap class of {lean}`x₁` glues {lean}`B` to the disc of the glued cap class. -/
@[simp]
theorem cylinderGlue_vadd (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x₁) :
    cylinderGlue p C (B +ᵥ q) = B +ᵥ cylinderGlue p C q :=
  toSphericalCapClass.injective (by simp)

end SeamedCylinder

/-! ### Cylinders glued into an input -/

section InputCylinder

variable {X₁' X₂' : ℝ → (x : M) → TangentSpace I x} {x₁' : contractiblePeriodicSolutions X₁' 1}
  {x₂' : contractiblePeriodicSolutions X₂' 1}
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- *A cylinder glued into the first input of a seamed pair of pants* gives a seamed pair of pants:
lifting a cap class of {lean}`x₁'` along a cylinder {lean}`F` from {lean}`x₁'` to {lean}`x₁` and
then gluing it along {lean}`P` is gluing along the composite pair of pants, whose first seam is the
seam of {lean}`F` followed by {lean}`p₁` and whose homotopy of loops is {lean}`P` followed by the
based homotopy {lean}`F.conjLoopTransHom p₁` on the first input. -/
theorem pantsGlue_transportAlong_left
    (F : HomotopyWith (orbitLoop x₁').toContinuousMap (orbitLoop x₁).toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁') (q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P (transportAlong F q₁) q₂ =
      pantsGlue (F.basepointPath.trans p₁) p₂
        (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _)) q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_transportAlong, SphericalCapClass.pantsGlue_transport_transportAlong_left]

/-- *A cylinder glued into the second input of a seamed pair of pants* gives a seamed pair of pants:
lifting a cap class of {lean}`x₂'` along a cylinder {lean}`F` from {lean}`x₂'` to {lean}`x₂` and
then gluing it along {lean}`P` is gluing along the composite pair of pants, whose second seam is the
seam of {lean}`F` followed by {lean}`p₂` and whose homotopy of loops is {lean}`P` followed by the
based homotopy {lean}`F.conjLoopTransHom p₂` on the second input. -/
theorem pantsGlue_transportAlong_right
    (F : HomotopyWith (orbitLoop x₂').toContinuousMap (orbitLoop x₂).toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂') :
    pantsGlue p₁ p₂ P q₁ (transportAlong F q₂) =
      pantsGlue p₁ (F.basepointPath.trans p₂)
        (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_transportAlong, SphericalCapClass.pantsGlue_transport_transportAlong_right]

variable [PathConnectedSpace M]

/-- *Classes add when a cylinder is glued into the first input.* The class of the composite seamed
pair of pants of {name}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`, relative to caps
{lean}`q₁'` of {lean}`x₁'`, {lean}`q₂` of {lean}`x₂` and {lean}`q₀` of {lean}`x₀`, is the class of
{lean}`P` plus the class of the cylinder {lean}`F`, for any cap class {lean}`q₁` of the intermediate
orbit {lean}`x₁`. -/
theorem productClass_pantsGlue_transportAlong_left
    (F : HomotopyWith (orbitLoop x₁').toContinuousMap (orbitLoop x₁).toContinuousMap
      fun g => g 0 = g 1)
    (q₁' : OrbitCapClass ω c x₁') (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue (F.basepointPath.trans p₁) p₂
        (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _))) q₁' q₂ q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₁' q₁ := by
  have h : (pantsGlue (F.basepointPath.trans p₁) p₂
      (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _)) · q₂) =
        fun q₁' => pantsGlue p₁ p₂ P (transportAlong F q₁') q₂ :=
    funext fun q₁' => (pantsGlue_transportAlong_left p₁ p₂ P F q₁' q₂).symm
  rw [productClass_eq_cylinderClass_fst, h, productClass_eq_cylinderClass_fst]
  exact cylinderClass_comp (transportAlong F) (pantsGlue p₁ p₂ P · q₂)
    (pantsGlue_vadd_left p₁ p₂ P · · q₂) q₁' q₁ q₀

/-- *Classes add when a cylinder is glued into the second input.* The class of the composite seamed
pair of pants of {name}`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right`, relative to
caps {lean}`q₁` of {lean}`x₁`, {lean}`q₂'` of {lean}`x₂'` and {lean}`q₀` of {lean}`x₀`, is the class
of {lean}`P` plus the class of the cylinder {lean}`F`, for any cap class {lean}`q₂` of the
intermediate orbit {lean}`x₂`. -/
theorem productClass_pantsGlue_transportAlong_right
    (F : HomotopyWith (orbitLoop x₂').toContinuousMap (orbitLoop x₂).toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂' : OrbitCapClass ω c x₂') (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue p₁ (F.basepointPath.trans p₂)
        (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂))) q₁ q₂' q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₂' q₂ := by
  have h : pantsGlue p₁ (F.basepointPath.trans p₂)
      (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q₁ =
        fun q₂' => pantsGlue p₁ p₂ P q₁ (transportAlong F q₂') :=
    funext fun q₂' => (pantsGlue_transportAlong_right p₁ p₂ P F q₁ q₂').symm
  rw [productClass_eq_cylinderClass_snd, h, productClass_eq_cylinderClass_snd]
  exact cylinderClass_comp (transportAlong F) (pantsGlue p₁ p₂ P q₁)
    (pantsGlue_vadd_right p₁ p₂ P · q₁) q₂' q₂ q₀

end InputCylinder

/-! ### Cylinders glued into the output -/

section OutputCylinder

variable {X₀' : ℝ → (x : M) → TangentSpace I x} {x₀' : contractiblePeriodicSolutions X₀' 1}
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- *A cylinder glued into the output of a seamed pair of pants* gives a seamed pair of pants:
gluing cap classes of {lean}`x₁` and {lean}`x₂` along {lean}`P` and then lifting the result along a
cylinder {lean}`F` from {lean}`x₀` to {lean}`x₀'` is gluing along the composite pair of pants, whose
seams are {lean}`p₁` and {lean}`p₂` followed by the seam of {lean}`F`, and whose homotopy of loops
is {lean}`F.pantsTransHom p₁ p₂ P`. -/
theorem transportAlong_pantsGlue
    (F : HomotopyWith (orbitLoop x₀).toContinuousMap (orbitLoop x₀').toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    transportAlong F (pantsGlue p₁ p₂ P q₁ q₂) =
      pantsGlue (p₁.trans F.basepointPath) (p₂.trans F.basepointPath)
        (F.pantsTransHom p₁ p₂ P) q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_transportAlong, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_pantsGlue, SphericalCapClass.transportAlong_pantsGlue_transport]

variable [PathConnectedSpace M]

/-- *Classes add when a cylinder is glued into the output.* The class of the composite seamed pair
of pants of {name}`TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`, relative to caps
{lean}`q₁` of {lean}`x₁`, {lean}`q₂` of {lean}`x₂` and {lean}`q₀'` of {lean}`x₀'`, is the class of
{lean}`P` plus the class of the cylinder {lean}`F`, for any cap class {lean}`q₀` of the intermediate
orbit {lean}`x₀`. -/
theorem productClass_transportAlong_pantsGlue
    (F : HomotopyWith (orbitLoop x₀).toContinuousMap (orbitLoop x₀').toContinuousMap
      fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₀ : OrbitCapClass ω c x₀)
    (q₀' : OrbitCapClass ω c x₀') :
    productClass (pantsGlue (p₁.trans F.basepointPath) (p₂.trans F.basepointPath)
        (F.pantsTransHom p₁ p₂ P)) q₁ q₂ q₀' =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₀ q₀' := by
  rw [← funext₂ fun q₁ q₂ => transportAlong_pantsGlue p₁ p₂ P F q₁ q₂]
  exact (productClass_comp_out (pantsGlue p₁ p₂ P) (transportAlong F) (transportAlong_vadd F) q₁ q₂
    q₀ q₀').trans (add_comm _ _)

end OutputCylinder

/-! ### Discs glued into an input -/

section CappedInput

variable (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- *A disc glued into the first input of a seamed pair of pants* gives a seamed cylinder from the
second input to the output. If the cap class {lean}`q₁` of {lean}`x₁` is the class of a raw cap
{lean}`D₁` of its loop, gluing {lean}`q₁` and a cap class of {lean}`x₂` along {lean}`P` is gluing
the cap class of {lean}`x₂` along the cylinder with seam {lean}`p₂` left by capping the first input
of {lean}`P` with {lean}`D₁` transported along {lean}`p₁`
({name}`TauCeti.Floer.RawCap.pantsCapLeft`). -/
theorem pantsGlue_eq_cylinderGlue_left {q₁ : OrbitCapClass ω c x₁} {D₁ : RawCap (orbitLoop x₁)}
    (hq₁ : toSphericalCapClass q₁ = SphericalCapClass.mk ω c D₁) :
    pantsGlue p₁ p₂ P q₁ = cylinderGlue p₂ (RawCap.pantsCapLeft P (RawCap.transport p₁ D₁)) :=
  funext fun q₂ => toSphericalCapClass.injective <| by
    rw [toSphericalCapClass_pantsGlue, hq₁, SphericalCapClass.transport_mk,
      SphericalCapClass.pantsGlue_mk_left, toSphericalCapClass_cylinderGlue]

/-- *A disc glued into the second input of a seamed pair of pants* gives a seamed cylinder from the
first input to the output. If the cap class {lean}`q₂` of {lean}`x₂` is the class of a raw cap
{lean}`D₂` of its loop, gluing a cap class of {lean}`x₁` and {lean}`q₂` along {lean}`P` is gluing
the cap class of {lean}`x₁` along the cylinder with seam {lean}`p₁` left by capping the second input
of {lean}`P` with {lean}`D₂` transported along {lean}`p₂`
({name}`TauCeti.Floer.RawCap.pantsCapRight`). -/
theorem pantsGlue_eq_cylinderGlue_right {q₂ : OrbitCapClass ω c x₂} {D₂ : RawCap (orbitLoop x₂)}
    (hq₂ : toSphericalCapClass q₂ = SphericalCapClass.mk ω c D₂) :
    (pantsGlue p₁ p₂ P · q₂) = cylinderGlue p₁ (RawCap.pantsCapRight P (RawCap.transport p₂ D₂)) :=
  funext fun q₁ => toSphericalCapClass.injective <| by
    rw [toSphericalCapClass_pantsGlue, hq₂, SphericalCapClass.transport_mk,
      SphericalCapClass.pantsGlue_mk_right, toSphericalCapClass_cylinderGlue]

variable [PathConnectedSpace M]

/-- *Classes add when a disc is glued into the first input.* Let the cap class {lean}`q₁` of
{lean}`x₁` be the class of a raw cap {lean}`D₁`, a disc counted in the class {lean}`r₁ -ᵥ q₁`
relative to a reference cap class {lean}`r₁`. The class of the seamed cylinder of
{name}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_left`, relative to caps {lean}`q₂` of
{lean}`x₂` and {lean}`q₀` of {lean}`x₀`, is the class of {lean}`P` relative to {lean}`r₁`,
{lean}`q₂`, {lean}`q₀` plus the class of the disc. -/
theorem cylinderClass_cylinderGlue_pantsCapLeft {q₁ : OrbitCapClass ω c x₁}
    {D₁ : RawCap (orbitLoop x₁)} (hq₁ : toSphericalCapClass q₁ = SphericalCapClass.mk ω c D₁)
    (r₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (cylinderGlue p₂ (RawCap.pantsCapLeft P (RawCap.transport p₁ D₁))) q₂ q₀ =
      productClass (pantsGlue p₁ p₂ P) r₁ q₂ q₀ + (r₁ -ᵥ q₁) := by
  rw [← pantsGlue_eq_cylinderGlue_left p₁ p₂ P hq₁, ← productClass_eq_cylinderClass_snd,
    ← vsub_vadd q₁ r₁, productClass_vadd_fst (pantsGlue_vadd_left p₁ p₂ P), vsub_vadd,
    sub_eq_add_neg, neg_vsub_eq_vsub_rev]

/-- *Classes add when a disc is glued into the second input.* Let the cap class {lean}`q₂` of
{lean}`x₂` be the class of a raw cap {lean}`D₂`, a disc counted in the class {lean}`r₂ -ᵥ q₂`
relative to a reference cap class {lean}`r₂`. The class of the seamed cylinder of
{name}`TauCeti.Floer.OrbitCapClass.pantsGlue_eq_cylinderGlue_right`, relative to caps {lean}`q₁` of
{lean}`x₁` and {lean}`q₀` of {lean}`x₀`, is the class of {lean}`P` relative to {lean}`q₁`,
{lean}`r₂`, {lean}`q₀` plus the class of the disc. -/
theorem cylinderClass_cylinderGlue_pantsCapRight {q₂ : OrbitCapClass ω c x₂}
    {D₂ : RawCap (orbitLoop x₂)} (hq₂ : toSphericalCapClass q₂ = SphericalCapClass.mk ω c D₂)
    (r₂ : OrbitCapClass ω c x₂) (q₁ : OrbitCapClass ω c x₁) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (cylinderGlue p₁ (RawCap.pantsCapRight P (RawCap.transport p₂ D₂))) q₁ q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ r₂ q₀ + (r₂ -ᵥ q₂) := by
  rw [← pantsGlue_eq_cylinderGlue_right p₁ p₂ P hq₂, ← productClass_eq_cylinderClass_fst,
    ← vsub_vadd q₂ r₂, productClass_vadd_snd (pantsGlue_vadd_right p₁ p₂ P), vsub_vadd,
    sub_eq_add_neg, neg_vsub_eq_vsub_rev]

end CappedInput

end OrbitCapClass

/-! ### The topological energy and the index do not depend on the caps -/

namespace CappedOrbit

section Action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M]
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- *The topological energy of a pair of pants does not depend on the caps.* For a seamed pair of
pants {lean}`P` with inputs {lean}`x₁`, {lean}`x₂` and output {lean}`x₀`, and Hamiltonians
{lean}`Ham₁`, {lean}`Ham₂`, {lean}`Ham₀`, the topological energy
$`A_{\operatorname{Ham}_1}(x_1, q_1) + A_{\operatorname{Ham}_2}(x_2, q_2) - A_{\operatorname{Ham}_0}(x_0, q_0) + \omega(A)`
of {lean}`P` in its class $`A` relative to the caps {lean}`q₁`, {lean}`q₂`, {lean}`q₀` takes the
same value for all choices of caps. -/
theorem action_add_sub_add_area_productClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₂ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    (Ham₁ Ham₂ Ham₀ : ℝ → M → ℝ) (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p₂ : Path (x₂.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₂ q₂' : OrbitCapClass ω c x₂)
    (q₀ q₀' : OrbitCapClass ω c x₀) :
    action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁⟩ + action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q₂⟩ -
        action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀⟩ +
        PeriodGroup.area _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ q₂ q₀) =
      action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁'⟩ + action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q₂'⟩ -
          action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀'⟩ +
        PeriodGroup.area _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁' q₂' q₀') :=
  add_sub_add_map_productClass_eq (PeriodGroup.area _ _)
    (f₁ := fun q ↦ action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q⟩)
    (f₂ := fun q ↦ action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q⟩)
    (f₀ := fun q ↦ action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q⟩)
    (OrbitCapClass.pantsGlue_vadd_left p₁ p₂ P) (OrbitCapClass.pantsGlue_vadd_right p₁ p₂ P)
    (fun _ _ ↦ by rw [action_vadd, add_comm]) (fun _ _ ↦ by rw [action_vadd, add_comm])
    (fun _ _ ↦ by rw [action_vadd, add_comm]) q₁ q₁' q₂ q₂' q₀ q₀'

/-- *The topological energy of a cylinder does not depend on the caps.* For a free homotopy of loops
{lean}`F` from the orbit {lean}`x₁` to the orbit {lean}`x₀`, and Hamiltonians {lean}`Ham₁` and
{lean}`Ham₀`, the topological energy
$`A_{\operatorname{Ham}_1}(x_1, q_1) - A_{\operatorname{Ham}_0}(x_0, q_0) + \omega(A)` of {lean}`F`
in its class $`A` relative to the caps {lean}`q₁` and {lean}`q₀` takes the same value for all
choices of caps. -/
theorem action_sub_add_area_cylinderClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    (Ham₁ Ham₀ : ℝ → M → ℝ)
    (F : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
      fun g => g 0 = g 1)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₀ q₀' : OrbitCapClass ω c x₀) :
    action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁⟩ - action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀⟩ +
        PeriodGroup.area _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁ q₀) =
      action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁'⟩ - action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀'⟩ +
        PeriodGroup.area _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁' q₀') :=
  sub_add_map_cylinderClass_eq (PeriodGroup.area _ _)
    (f₁ := fun q ↦ action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q⟩)
    (f₀ := fun q ↦ action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q⟩)
    (OrbitCapClass.transportAlong_vadd F) (fun _ _ ↦ by rw [action_vadd, add_comm])
    (fun _ _ ↦ by rw [action_vadd, add_comm]) q₁ q₁' q₀ q₀'

end Action

section Grading

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- *The index of a pair of pants does not depend on the caps.* For a seamed pair of pants {lean}`P`
with inputs {lean}`x₁`, {lean}`x₂` and output {lean}`x₀`, orbits of the Hamiltonian vector fields of
{lean}`Ham₁`, {lean}`Ham₂`, {lean}`Ham₀` for a symplectic form {lean}`σ`, and {lean}`c` the first
Chern number of {lean}`σ` on spherical classes, the number
$`\mu_1(q_1) + \mu_2(q_2) - \mu_0(q_0) + 2 c_1(A)` of the gradings of the capped orbits and the
class $`A` of {lean}`P` relative to the caps takes the same value for all choices of caps. -/
theorem grading_add_sub_add_two_mul_chern_productClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₂ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    {Ham₁ Ham₂ Ham₀ : ℝ → M → ℝ} (hXH₁ : ∀ t, σ.IsHamiltonianVectorField (Ham₁ t) (X₁ t))
    (hXH₂ : ∀ t, σ.IsHamiltonianVectorField (Ham₂ t) (X₂ t))
    (hXH₀ : ∀ t, σ.IsHamiltonianVectorField (Ham₀ t) (X₀ t))
    (hHam₁ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₁ t)) (hHam₂ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₂ t))
    (hHam₀ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₀ t)) (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p₂ : Path (x₂.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₂ q₂' : OrbitCapClass ω c x₂)
    (q₀ q₀' : OrbitCapClass ω c x₀) :
    grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁⟩ + grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q₂⟩ -
        grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀⟩ +
        2 * PeriodGroup.chern _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ q₂ q₀) =
      grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁'⟩ + grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q₂'⟩ -
          grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀'⟩ +
        2 * PeriodGroup.chern _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁' q₂' q₀') :=
  add_sub_add_two_mul_chern_productClass_eq
    (m₁ := fun q ↦ grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q⟩)
    (m₂ := fun q ↦ grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q⟩)
    (m₀ := fun q ↦ grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q⟩)
    (OrbitCapClass.pantsGlue_vadd_left p₁ p₂ P) (OrbitCapClass.pantsGlue_vadd_right p₁ p₂ P)
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm]) q₁ q₁' q₂ q₂' q₀ q₀'

/-- *The index of a cylinder does not depend on the caps.* For a free homotopy of loops {lean}`F`
from the orbit {lean}`x₁` to the orbit {lean}`x₀` of the Hamiltonian vector fields of {lean}`Ham₁`
and {lean}`Ham₀` for a symplectic form {lean}`σ`, and {lean}`c` the first Chern number of {lean}`σ`
on spherical classes, the number $`\mu_1(q_1) - \mu_0(q_0) + 2 c_1(A)` of the gradings of the capped
orbits and the class $`A` of {lean}`F` relative to the caps takes the same value for all choices of
caps. -/
theorem grading_sub_add_two_mul_chern_cylinderClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    {Ham₁ Ham₀ : ℝ → M → ℝ} (hXH₁ : ∀ t, σ.IsHamiltonianVectorField (Ham₁ t) (X₁ t))
    (hXH₀ : ∀ t, σ.IsHamiltonianVectorField (Ham₀ t) (X₀ t))
    (hHam₁ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₁ t)) (hHam₀ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₀ t))
    (F : HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
      fun g => g 0 = g 1)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₀ q₀' : OrbitCapClass ω c x₀) :
    grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁⟩ - grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀⟩ +
        2 * PeriodGroup.chern _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁ q₀) =
      grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁'⟩ - grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀'⟩ +
        2 * PeriodGroup.chern _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁' q₀') :=
  sub_add_two_mul_chern_cylinderClass_eq
    (m₁ := fun q ↦ grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q⟩)
    (m₀ := fun q ↦ grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q⟩)
    (OrbitCapClass.transportAlong_vadd F)
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm]) q₁ q₁' q₀ q₀'

end Grading

end CappedOrbit

end TauCeti.Floer
