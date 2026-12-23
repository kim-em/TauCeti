/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.MittagLeffler
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Twist
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of basic sheaves on a curve and of divisor sheaves on $`\mathbb{P}^1`

This file computes the Čech cohomology of three basic sheaves of complex vector spaces on a complex
curve, the structure sheaf, a point skyscraper and the zero sheaf, and of the divisor sheaves
$`\mathcal{O}(-P)` and $`\mathcal{O}(-2P)` on the Riemann sphere $`\mathbb{P}^1`, with the six-term
sequence of the point twist $`\mathcal{O}(-P) \to \mathcal{O}`. The computations show that the curve
must be nonempty for $`H^0(\mathcal{O}) = \mathbb{C}`, and that the skyscraper $`\mathbb{C}_x`
cannot be replaced by the zero sheaf, as it would be if its support were empty. On $`\mathbb{P}^1`
they give the dimensions in the point-twist sequence and $`\chi(\mathcal{O}(-2P)) = -2 + 1`.

* *The structure sheaf.* On a nonempty compact connected complex curve the degree-zero Čech
  cohomology of the holomorphic structure sheaf $`\mathcal{O}` is one-dimensional, since global
  holomorphic functions are constant. On the empty curve every Čech cohomology group of every
  presheaf vanishes ({name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`), so
  $`H^0(\mathcal{O}) = 0 \ne \mathbb{C}`: nonemptiness is essential.
* *The point skyscraper.* For the skyscraper sheaf $`\mathbb{C}_x` with stalk $`\mathbb{C}` at a
  point $`x`, which is the cokernel sheaf in the point-twist sequence
  $`0 \to \mathcal{O}(D) \to \mathcal{O}(D + x) \to \mathbb{C}_x \to 0`, the degree-zero Čech
  cohomology is one-dimensional and every positive-degree group vanishes
  ({name}`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`). In particular
  $`H^0(\mathbb{C}_x)` is not zero.
* *The zero sheaf.* A presheaf all of whose sections are zero has vanishing Čech cohomology in every
  degree ({name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`). This is what treating the
  support of $`\mathbb{C}_x` as empty would produce, and it disagrees with
  $`H^0(\mathbb{C}_x) = \mathbb{C}`.
* *The Mittag-Leffler obstruction on $`\mathbb{P}^1`.* The principal parts of $`1/z` relative to the
  zero divisor are a nonzero Mittag-Leffler distribution, and their obstruction
  {name}`TauCeti.RiemannSurface.mittagLefflerConnecting` vanishes because $`1/z` is a global
  meromorphic function realizing them.
* *$`\mathbb{P}^1`.* The structure sheaf has $`(h^0, h^1) = (1, 0)`, and the zero sheaf has
  $`(0, 0)`. In the six-term sequence of the point twist $`\mathcal{O}(-P) \to \mathcal{O}`,
  $`0 \to H^0(\mathcal{O}(-P)) \to H^0(\mathcal{O}) \to H^0(\mathbb{C}_P) \to H^1(\mathcal{O}(-P)) \to H^1(\mathcal{O}) \to H^1(\mathbb{C}_P) \to 0`,
  the dimensions are $`0, 1, 1, 0, 0, 0`, and the map $`H^0(\mathcal{O}) \to \mathbb{C}` sends the
  constant section $`c` to $`c`: in the trivialization of $`\mathcal{O}` by constants, evaluation at
  $`P` is the identity. The divisor sheaf $`\mathcal{O}(-2P)` has $`(h^0, h^1) = (0, 1)` and
  $`\chi = -1 = -2 + 1`, and $`\mathcal{O}(-P)` has $`(0, 0)`.

No compactness, connectedness or separation is used for the skyscraper and zero-sheaf
statements.

## Main results

* {forward}`TauCeti.RiemannSurface.finrank_cechCohomology_zero_holomorphicStructureSheafModules`:
  $`\dim H^0(X, \mathcal{O}) = 1` on a nonempty compact connected complex curve.
* {forward}`TauCeti.RiemannSurface.finrank_cechCohomology_holomorphicStructureSheafModules_of_isEmpty`:
  on the empty curve $`\dim H^n(X, \mathcal{O}) = 0` for every $`n`, in particular
  $`\dim H^0(X, \mathcal{O}) = 0`. The vanishing itself is
  {name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`.
* {forward}`TauCeti.RiemannSurface.finrank_cechCohomology_zero_skyscraperSheaf`:
  $`\dim H^0(X, \mathbb{C}_x) = 1`.
* {forward}`TauCeti.RiemannSurface.finrank_cechCohomology_succ_skyscraperSheaf`:
  $`\dim H^{n+1}(X, \mathbb{C}_x) = 0`. The vanishing itself is
  {name}`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`.
* {forward}`TauCeti.RiemannSurface.finrank_cechCohomology_of_isZero_sections`: a presheaf with zero
  sections has $`\dim H^n = 0` for every $`n`. The vanishing itself is
  {name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`.
* {forward}`TauCeti.RiemannSurface.MeromorphicFunction.principalParts_coordinate_inv_ne_zero`: on
  $`\mathbb{P}^1`, the principal parts of $`1/z` relative to the zero divisor are nonzero.

## References

* O. Forster, _Lectures on Riemann Surfaces_, GTM 81, §§12, 16.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X]

/-! ### The structure sheaf -/

section StructureSheaf

variable [ChartedSpace ℂ X]

/-- On a nonempty compact connected complex curve the degree-zero Čech cohomology of the
holomorphic structure sheaf is one-dimensional: it is identified with the global holomorphic
functions, which are the constants. -/
theorem finrank_cechCohomology_zero_holomorphicStructureSheafModules [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [PreconnectedSpace X] [Nonempty X] :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) = 1 := by
  rw [← (cechCohomologyZeroIso (holomorphicStructureSheafModules 𝓘(ℂ) X)).toLinearEquiv.finrank_eq]
  exact holomorphicStructureSheafModules.finrank_globalSections 𝓘(ℂ) X

/-- *Nonemptiness is essential for $`H^0(\mathcal{O}) = \mathbb{C}`.* On an empty complex curve
every Čech cohomology group of the holomorphic structure sheaf has dimension zero. In degree zero
this gives dimension zero, not one, although the curve is compact and preconnected. Nonemptiness is
the extra condition that makes a preconnected space connected. Compare
{name}`finrank_cechCohomology_zero_holomorphicStructureSheafModules`. The groups themselves vanish
by {name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`, which applies to every presheaf on
the empty space; this statement records the dimension. -/
theorem finrank_cechCohomology_holomorphicStructureSheafModules_of_isEmpty [IsEmpty X] (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) = 0 :=
  have : IsEmpty (TopCat.of X) := inferInstanceAs (IsEmpty X)
  ModuleCat.finrank_eq_zero_of_isZero (isZero_cechCohomology_obj_of_isEmpty _ _ n _)

end StructureSheaf

/-! ### The point skyscraper -/

variable (x : X)

open Classical in
/-- *The point skyscraper has $`H^0 = \mathbb{C}`.* The degree-zero Čech cohomology of the
skyscraper sheaf with stalk $`\mathbb{C}` at {lean}`x`, the cokernel of the point twist
$`\mathcal{O}(D) \to \mathcal{O}(D + x)`, is one-dimensional. -/
theorem finrank_cechCohomology_zero_skyscraperSheaf :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) = 1 := by
  rw [← (pointTwistCoefficientCechIso x).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

open Classical in
/-- The degree-zero Čech cohomology of the point skyscraper is not zero. -/
theorem not_isZero_cechCohomology_zero_skyscraperSheaf :
    ¬ IsZero ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) := fun h ↦ by
  simpa [ModuleCat.finrank_eq_zero_of_isZero h] using finrank_cechCohomology_zero_skyscraperSheaf x

open Classical in
/-- Every positive-degree Čech cohomology group of the skyscraper sheaf with stalk $`\mathbb{C}` at
{lean}`x` has dimension zero. The acyclicity of the skyscraper, that is the vanishing of these
groups, is {name}`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`, for any coefficient
object; this statement records the dimension. -/
theorem finrank_cechCohomology_succ_skyscraperSheaf (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) (n + 1)).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) = 0 :=
  ModuleCat.finrank_eq_zero_of_isZero
    (isZero_cechCohomology_skyscraperPresheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ)) n)

/-! ### The zero sheaf -/

/-- If every section of {lean}`P` is zero, every Čech cohomology group of {lean}`P` has dimension
zero. This is the answer that treating the support of the point skyscraper as empty would give,
which {name}`not_isZero_cechCohomology_zero_skyscraperSheaf` rules out in degree zero. The vanishing
of these groups is {name}`TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`; this statement
records the dimension. -/
theorem finrank_cechCohomology_of_isZero_sections
    (P : (Opens (TopCat.of X))ᵒᵖ ⥤ ModuleCat.{0} ℂ) (hP : ∀ U, IsZero (P.obj U)) (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj P) = 0 :=
  ModuleCat.finrank_eq_zero_of_isZero (isZero_cechCohomology_obj_of_isZero _ _ n _ hP)

section Sphere

open MeromorphicFunction

/-- On $`\mathbb{P}^1`, the principal parts of $`1/z` relative to the zero divisor are nonzero,
since $`1/z` has a pole at the origin. -/
theorem MeromorphicFunction.principalParts_coordinate_inv_ne_zero :
    principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹ ≠ 0 := fun h ↦ by
  have h0 := principalParts_apply_eq_zero_iff.1 (DFinsupp.ext_iff.1 h ((0 : ℂ) : OnePoint ℂ))
  rw [AddValuation.map_inv, order_coordinate_zero] at h0
  exact absurd h0 (by decide)

/-- On `ℙ¹`, the nonzero Mittag-Leffler distribution of principal parts of `1/z` has zero
Mittag-Leffler obstruction. -/
example :
    principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹ ≠ 0 ∧
      mittagLefflerConnecting 0 (principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹) =
        0 :=
  ⟨principalParts_coordinate_inv_ne_zero, mittagLefflerConnecting_principalParts _⟩

/-- *`𝒪` on `ℙ¹` has `(h⁰, h¹) = (1, 0)`, and the zero sheaf has `(0, 0)`.* The global
holomorphic functions on `ℙ¹` are the constants, and `H¹(ℙ¹, 𝒪) = 0`
(`isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere`). A presheaf whose sections
are all zero has both groups zero. -/
example :
    Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) (OnePoint ℂ)).obj) = 1 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) (OnePoint ℂ)).obj) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        ((Functor.const _).obj (ModuleCat.of ℂ PUnit))) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        ((Functor.const _).obj (ModuleCat.of ℂ PUnit))) = 0 :=
  ⟨finrank_cechCohomology_zero_holomorphicStructureSheafModules,
    ModuleCat.finrank_eq_zero_of_isZero
      isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere,
    finrank_cechCohomology_of_isZero_sections _
      (fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ PUnit)) 0,
    finrank_cechCohomology_of_isZero_sections _
      (fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ PUnit)) 1⟩

open Classical in
/-- *The sequence of `𝒪(-P) → 𝒪` on `ℙ¹` has dimensions `0, 1, 1, 0, 0, 0`.* These are the
dimensions of `H⁰(𝒪(-P))`, `H⁰(𝒪)`, `H⁰(ℂ_P)`, `H¹(𝒪(-P))`, `H¹(𝒪)` and `H¹(ℂ_P)` in the
six-term sequence of the point twist `𝒪(-P) → 𝒪(-P + P) = 𝒪`, whose maps are the inclusion,
`pointTwistGlobalCoefficient`, `pointTwistConnecting` and `pointTwistCohomologyMap`. -/
example (p : OnePoint ℂ) :
    Module.finrank ℂ ((divisorSheaf (-WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ
        ((divisorSheaf (-WeilDivisor.ofPoint p + WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        (skyscraperSheaf (X := TopCat.of (OnePoint ℂ)) p (ModuleCat.of ℂ (ULift ℂ))).obj) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (-WeilDivisor.ofPoint p) 1) = 0 ∧
      Module.finrank ℂ
        (divisorCechCohomology (-WeilDivisor.ofPoint p + WeilDivisor.ofPoint p) 1) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        (skyscraperSheaf (X := TopCat.of (OnePoint ℂ)) p (ModuleCat.of ℂ (ULift ℂ))).obj) = 0 := by
  refine ⟨?_, ?_, finrank_cechCohomology_zero_skyscraperSheaf p, by simp, by simp,
    finrank_cechCohomology_succ_skyscraperSheaf p 0⟩ <;>
  · rw [finrank_divisorSheaf_globalSections_sphere]
    simp

/-- *On `ℙ¹`, evaluation at `P` is the identity in the constant trivialization.* The map
`H⁰(𝒪(-P + P)) → ℂ` of the point-twist sequence sends the constant section `c`
(`pointTwistConstSection`) to `c`. -/
example (p : OnePoint ℂ) (c : ℂ) :
    pointTwistGlobalCoefficient (-WeilDivisor.ofPoint p) p (pointTwistConstSection p c) = c :=
  pointTwistGlobalCoefficient_pointTwistConstSection p c

/-- *`𝒪(-2)` on `ℙ¹` has `(h⁰, h¹) = (0, 1)` and `χ = -1 = -2 + 1`, and `𝒪(-1)` has `(0, 0)`.*
Here `𝒪(-2) = 𝒪(-2P)` and `𝒪(-1) = 𝒪(-P)` for a point `P`. -/
example (p : OnePoint ℂ) :
    Module.finrank ℂ ((divisorSheaf ((-2 : ℤ) • WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ (divisorCechCohomology ((-2 : ℤ) • WeilDivisor.ofPoint p) 1) = 1 ∧
      (Module.finrank ℂ ((divisorSheaf ((-2 : ℤ) • WeilDivisor.ofPoint p)).obj.obj (op ⊤)) : ℤ) -
          Module.finrank ℂ (divisorCechCohomology ((-2 : ℤ) • WeilDivisor.ofPoint p) 1) = -1 ∧
      WeilDivisor.degree ((-2 : ℤ) • WeilDivisor.ofPoint p) + 1 = -1 ∧
      Module.finrank ℂ ((divisorSheaf (-WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ (divisorCechCohomology (-WeilDivisor.ofPoint p) 1) = 0 := by
  rw [finrank_divisorSheaf_globalSections_sphere, finrank_divisorSheaf_globalSections_sphere]
  simp

end Sphere

end TauCeti.RiemannSurface
