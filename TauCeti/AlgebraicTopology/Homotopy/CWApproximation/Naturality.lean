/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of CW approximation up to homotopy

A map $`\varphi : X \to Y` of path-connected spaces lifts to a map $`\Gamma\varphi` between their CW
approximations $`\Gamma X` = {forward_lean (ns := TauCeti)}`TauCeti.cwApproximation X x` and
$`\Gamma Y` = {forward_lean (ns := TauCeti)}`TauCeti.cwApproximation Y y`
({forward_lean (ns := TauCeti)}`TauCeti.cwApproximationLift x y φ`), for which the square

```
ΓX --Γφ--> ΓY
 |          |
 v          v
 X ---φ---> Y
```

commutes up to homotopy ({forward}`TauCeti.comp_cwApproximationLift_homotopic`), and
$`\Gamma\varphi` is determined up to homotopy by this property
({forward}`TauCeti.homotopic_cwApproximationLift`). This is Hatcher's Proposition 4.18: the vertical
maps are weak homotopy equivalences out of spaces of CW type, so $`\Gamma\varphi` exists by the
surjectivity half and is unique by the injectivity half of Proposition 4.22. The results here
specialise the lift through an arbitrary weak homotopy equivalence
({name}`ContinuousMap.IsWeakHomotopyEquivalence.lift`) and its API in
{module}`TauCeti.AlgebraicTopology.Homotopy.Whitehead`.

Uniqueness makes the construction functorial up to homotopy: homotopic maps have homotopic lifts
({forward}`TauCeti.cwApproximationLift_homotopic_of_homotopic`), the identity lifts to a map
homotopic to the identity ({forward}`TauCeti.cwApproximationLift_id_homotopic`), and a composite
lifts to the composite of the lifts ({forward}`TauCeti.cwApproximationLift_comp_homotopic`). By two
out of three, $`\Gamma\varphi` is a weak homotopy equivalence exactly when $`\varphi` is
({forward}`TauCeti.isWeakHomotopyEquivalence_cwApproximationLift_iff`), so for a weak homotopy
equivalence $`\varphi` it is a homotopy equivalence by Whitehead's theorem; applied to the identity
of $`X`, this compares the CW approximations of $`X` at two base points.

Any two CW approximations of a space are homotopy equivalent compatibly with their maps
to it ({name}`ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_comp_homotopic`, in
{module}`TauCeti.AlgebraicTopology.Homotopy.Whitehead`).

## Main definitions

* {forward_lean (ns := TauCeti)}`TauCeti.cwApproximationLift x y φ`: the map of CW
  approximations induced by $`\varphi`.

## Main results

* {forward}`TauCeti.comp_cwApproximationLift_homotopic` and
  {forward}`TauCeti.homotopic_cwApproximationLift`: the square commutes up to homotopy, and this
  determines $`\Gamma\varphi` up to homotopy.
* {forward}`TauCeti.cwApproximationLift_id_homotopic` and
  {forward}`TauCeti.cwApproximationLift_comp_homotopic`: functoriality up to homotopy.
* {forward}`TauCeti.isWeakHomotopyEquivalence_cwApproximationLift_iff`: $`\Gamma\varphi` is a weak
  homotopy equivalence exactly when $`\varphi` is.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.18 and the uniqueness of CW approximations stated after it, and
  Proposition 4.22.
-/

public section

noncomputable section

universe u

open ContinuousMap

namespace TauCeti

variable {X Y Z : TopCat.{u}} (x : X) (y : Y) (z : Z)

/-- The map $`\Gamma\varphi : \Gamma X \to \Gamma Y` of CW approximations induced by a map
$`\varphi : X \to Y` into a path-connected space: a lift of {lean}`φ ∘ cwApproximationMap X x`
through the weak homotopy equivalence {lean}`cwApproximationMap Y y`
({name}`ContinuousMap.IsWeakHomotopyEquivalence.lift`), so that the square of {lean}`φ` and
$`\Gamma\varphi` with the two CW approximation maps commutes up to homotopy
({forward}`TauCeti.comp_cwApproximationLift_homotopic`). It is determined up to homotopy by this
property ({forward}`TauCeti.homotopic_cwApproximationLift`). -/
def cwApproximationLift [PathConnectedSpace Y] (φ : C(X, Y)) :
    C(cwApproximation X x, cwApproximation Y y) :=
  (isWeakHomotopyEquivalence_cwApproximationMap Y y).lift (cwApproximationMap X x).hom φ

/-- *The CW approximation square commutes up to homotopy* (Hatcher, Proposition 4.18):
$`\operatorname{cwApproximationMap}(Y, y) \circ \Gamma\varphi \simeq \varphi \circ \operatorname{cwApproximationMap}(X, x)`.
-/
theorem comp_cwApproximationLift_homotopic [PathConnectedSpace Y] (φ : C(X, Y)) :
    ((cwApproximationMap Y y).hom.comp (cwApproximationLift x y φ)).Homotopic
      (φ.comp (cwApproximationMap X x).hom) :=
  (isWeakHomotopyEquivalence_cwApproximationMap Y y).comp_lift_homotopic _ φ

/-- *Uniqueness of the induced map* (Hatcher, Proposition 4.18). Every map
$`\psi : \Gamma X \to \Gamma Y` for which the CW approximation square of {lean}`φ` commutes up to
homotopy is homotopic to $`\Gamma\varphi`. -/
theorem homotopic_cwApproximationLift [PathConnectedSpace Y] {φ : C(X, Y)}
    {ψ : C(cwApproximation X x, cwApproximation Y y)}
    (hψ : ((cwApproximationMap Y y).hom.comp ψ).Homotopic (φ.comp (cwApproximationMap X x).hom)) :
    ψ.Homotopic (cwApproximationLift x y φ) :=
  (isWeakHomotopyEquivalence_cwApproximationMap Y y).homotopic_lift hψ

/-- Homotopic maps induce homotopic maps of CW approximations. -/
theorem cwApproximationLift_homotopic_of_homotopic [PathConnectedSpace Y] {φ φ' : C(X, Y)}
    (h : φ.Homotopic φ') : (cwApproximationLift x y φ).Homotopic (cwApproximationLift x y φ') :=
  (isWeakHomotopyEquivalence_cwApproximationMap Y y).lift_homotopic_of_homotopic _ h

/-- *The identity induces the identity up to homotopy.* -/
theorem cwApproximationLift_id_homotopic [PathConnectedSpace X] :
    (cwApproximationLift x x (ContinuousMap.id X)).Homotopic (ContinuousMap.id _) :=
  (isWeakHomotopyEquivalence_cwApproximationMap X x).lift_id_homotopic

/-- *Composites induce composites up to homotopy*:
$`\Gamma(\chi \circ \varphi) \simeq \Gamma\chi \circ \Gamma\varphi`. -/
theorem cwApproximationLift_comp_homotopic [PathConnectedSpace Y] [PathConnectedSpace Z]
    (χ : C(Y, Z)) (φ : C(X, Y)) :
    (cwApproximationLift x z (χ.comp φ)).Homotopic
      ((cwApproximationLift y z χ).comp (cwApproximationLift x y φ)) :=
  (isWeakHomotopyEquivalence_cwApproximationMap Y y).lift_comp_homotopic
    (isWeakHomotopyEquivalence_cwApproximationMap Z z) _ χ φ

/-- *$`\Gamma\varphi` is a weak homotopy equivalence exactly when {lean}`φ` is*, for path-connected
{lean}`X` and {lean}`Y`. Since the CW approximations have CW type, $`\Gamma\varphi` is then a
homotopy equivalence by Whitehead's theorem
({name}`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`). -/
@[simp]
theorem isWeakHomotopyEquivalence_cwApproximationLift_iff [PathConnectedSpace X]
    [PathConnectedSpace Y] {φ : C(X, Y)} :
    (cwApproximationLift x y φ).IsWeakHomotopyEquivalence ↔ φ.IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_cwApproximationMap X x).isWeakHomotopyEquivalence_lift_iff
    (isWeakHomotopyEquivalence_cwApproximationMap Y y)

end TauCeti
