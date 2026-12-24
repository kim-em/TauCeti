/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.Combinatorics.Configuration.Collinear
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.LinearAlgebra.Projectivization.Desargues
import TauCeti.LinearAlgebra.Projectivization.Pappus
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective plane over a field is Desarguesian and Pappian

Mathlib makes $`\mathbb{P}(K, \operatorname{Fin}(3) \to K)`, for a field $`K`, a projective plane
({name}`Configuration.ProjectivePlane`) whose points and lines are both points of
$`\mathbb{P}(K, \operatorname{Fin}(3) \to K)`: a line is represented by its normal, and a point $`v`
lies on the line $`w` when {name}`Projectivization.orthogonal` $`v` $`w`
({name}`Configuration.ofField.mem_iff`).

For this plane, a set of points lies on one line exactly when it is collinear in the sense of
{name}`Projectivization.IsCollinear`
({forward}`Configuration.ofField.planeCollinear_iff_isCollinear`), by
{name}`Projectivization.isCollinear_iff_exists_orthogonal`. So Desargues' theorem
({name}`Projectivization.desargues`) and Pappus' theorem over a field
({name}`Projectivization.isPappian`) in the projective space
$`\mathbb{P}(K, \operatorname{Fin}(3) \to K)` give the corresponding properties of the abstract
plane.

## Main statements

* {forward}`Configuration.ofField.planeCollinear_iff_isCollinear`: collinearity in the plane over a
  field is collinearity in $`\mathbb{P}(K, \operatorname{Fin}(3) \to K)`.
* {forward}`Configuration.ofField.isDesarguesianPlane`: the plane over a field is Desarguesian.
* {forward}`Configuration.ofField.isPappianPlane`: the plane over a field is Pappian.

## References

* R. Hartshorne, _Foundations of Projective Geometry_, Theorems 6.1 and 6.9.
* R. Schultz, _Essential Concepts of Projective Geometry_, Theorems V.18 and V.19.
-/

public section

open scoped LinearAlgebra.Projectivization

open Projectivization

namespace Configuration.ofField

variable {K : Type*} [Field K]

/-- In the projective plane over a field, a set of points lies on one line exactly when it is
collinear in the projective space {lean}`ℙ K (Fin 3 → K)`. -/
@[simp]
theorem planeCollinear_iff_isCollinear (s : Set (ℙ K (Fin 3 → K))) :
    PlaneCollinear (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) s ↔ IsCollinear s := by
  simp only [planeCollinear_def, mem_iff, isCollinear_iff_exists_orthogonal]

variable (K) in
/-- *Desargues' theorem* in the projective plane over a field: the plane
{lean}`ℙ K (Fin 3 → K)` with incidence {name}`Projectivization.orthogonal` is Desarguesian. -/
theorem isDesarguesianPlane : IsDesarguesianPlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  simp only [isDesarguesianPlane_def, planeCollinear_iff_isCollinear]
  exact fun _ _ _ _ _ _ _ _ _ _ => desargues

variable (K) in
/-- *Pappus' theorem* in the projective plane over a field: the plane {lean}`ℙ K (Fin 3 → K)` with
incidence {name}`Projectivization.orthogonal` is Pappian. -/
theorem isPappianPlane : IsPappianPlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  simp only [isPappianPlane_def, planeCollinear_iff_isCollinear]
  exact isPappian_def.1 (isPappian K (Fin 3 → K))

end Configuration.ofField
