/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder
import scripts.DocRoles

set_option doc.verso true

/-!
# Cap classes add under Floer breaking

Let $`X` be a path-connected space with a base point $`x`, and let $`\omega`, $`c` be homomorphisms
on $`H_2(X; \mathbb{Z})`, for the symplectic area and the first Chern number. A homotopy of loops
$`p : \gamma_0 \longrightarrow \gamma_1` in the fundamental groupoid of the loop space $`\Omega X x`
is a cylinder with output $`\gamma_0` and input $`\gamma_1`; gluing cap classes of $`\gamma_1` to it
is {name}`TauCeti.Floer.SphericalCapClass.glue` $`p`, and its class relative to cap classes $`q_1`
of the input and $`q_0` of the output is {name}`TauCeti.Floer.cylinderClass` applied to
{name (full := TauCeti.Floer.SphericalCapClass.glue)}`glue` $`p`, $`q_1` and $`q_0`, the class
$`A = D_0 + u - D_1` of the sphere by which $`q_0` differs from the glued cap
({forward}`TauCeti.Floer.SphericalCapClass.cylinderClass_glue_mk`). A pair of pants
$`P : \gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` has the class
{name}`TauCeti.Floer.productClass` applied to
{name (full := TauCeti.Floer.SphericalCapClass.pantsGlue)}`pantsGlue` $`P`, $`q_1`, $`q_2` and
$`q_0`.

This file proves that these classes add up under every way a cylinder or a pair of pants breaks
at an orbit, whatever cap class is chosen at the orbit where it breaks:

* *a cylinder breaks into two cylinders*: for $`p : \gamma_0 \longrightarrow \gamma'` and
  $`p' : \gamma' \longrightarrow \gamma_1`, the class of $`p \gg p'` is the class of $`p` plus the
  class of $`p'` ({forward}`TauCeti.Floer.SphericalCapClass.cylinderClass_glue_comp`);
* *a pair of pants breaks off a cylinder at its output*: the class of $`p \gg P` is the class of
  the cylinder $`p` plus the class of the pair of pants $`P`
  ({forward}`TauCeti.Floer.SphericalCapClass.productClass_pantsGlue_comp`);
* *a pair of pants breaks off cylinders at its inputs*: for cylinders
  $`p_1 : \gamma_1 \longrightarrow \gamma_1'` and $`p_2 : \gamma_2 \longrightarrow \gamma_2'` into
  the inputs of $`P`, placed side by side as $`p_1 \wedge p_2` ({name}`HSpace.pathHmul`), the class
  of $`P \gg (p_1 \wedge p_2)` is the class of $`P` plus the classes of $`p_1` and $`p_2`
  ({forward}`TauCeti.Floer.SphericalCapClass.productClass_pantsGlue_comp_pathHmul`);
* *a cylinder bubbles off a sphere*: gluing a sphere $`a` to a cylinder adds the class of $`a` to
  its class ({forward}`TauCeti.Floer.SphericalCapClass.cylinderClass_glue_insertSphere`), as
  {name}`TauCeti.Floer.SphericalCapClass.productClass_pantsGlue_insertSphere` does for a pair of
  pants.

The class of a configuration therefore determines the classes of the pieces it breaks into only up
to their sum: this is the bookkeeping that makes the boundary of a one-dimensional moduli space in
class $`A` the union of the broken configurations with classes summing to $`A`, and the symplectic
area and first Chern number of $`A`, which give its energy and index, additive under breaking. A PSS
plane is a cap of its orbit, and its breaking off a cylinder is the change of caps
{name}`TauCeti.Floer.cylinderClass_eq_add_sub`. These are statements about homotopy classes; no
moduli space or convergence theorem is used.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, the chapters on Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy HSpaces

namespace TauCeti.Floer.SphericalCapClass

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ γ₁ γ₂ : Ω X x}

/-- The class $`A = D_0 + u - D_1` of a cylinder $`p : \gamma_0 \longrightarrow \gamma_1` relative
to caps {lean}`D₁` of its input and {lean}`D₀` of its output is the class of the sphere
{lean}`D₀ -ᵥ (p ≫ D₁)` by which the output cap differs from the glued cap. -/
@[simp]
theorem cylinderClass_glue_mk [Nonempty (RawCap γ₀)]
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩) (D₁ : RawCap γ₁) (D₀ : RawCap γ₀) :
    (cylinderClass (glue p) (mk ω c D₁) (mk ω c D₀) : SphericalPeriodGroup ω c) =
      SphericalPeriodGroup.ofHomotopyGroup ω c x (D₀ -ᵥ (p ≫ D₁ : RawCap γ₀)) := by
  rw [cylinderClass_def, glue_mk, mk_vsub_mk]

/-- *A cylinder breaks into two cylinders.* The class of the composite $`p \gg p'` of cylinders
$`p : \gamma_0 \longrightarrow \gamma'` and $`p' : \gamma' \longrightarrow \gamma_1` is the class of
{lean}`p` plus the class of {lean}`p'`, for any cap class {lean}`q'` of the intermediate loop
{lean}`γ'`. -/
theorem cylinderClass_glue_comp {γ' : Ω X x} [Nonempty (RawCap γ')] [Nonempty (RawCap γ₀)]
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ'⟩)
    (p' : (⟨γ'⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q' : SphericalCapClass ω c γ') (q₀ : SphericalCapClass ω c γ₀) :
    (cylinderClass (glue (p ≫ p')) q₁ q₀ : SphericalPeriodGroup ω c) =
      cylinderClass (glue p) q' q₀ + cylinderClass (glue p') q₁ q' := by
  rw [← cylinderClass_comp (glue p') (glue p) (glue_vadd p) q₁ q' q₀]
  simp only [← glue_comp]

/-- *A pair of pants breaks off a cylinder at its output.* The class of the composite $`p \gg P` of
a cylinder $`p : \gamma_0 \longrightarrow \gamma_0'` and a pair of pants
$`P : \gamma_0' \longrightarrow \gamma_1 \cdot \gamma_2` is the class of {lean}`p` plus the class of
{lean}`P`, for any cap class {lean}`q₀'` of the intermediate loop {lean}`γ₀'`. -/
theorem productClass_pantsGlue_comp {γ₀' : Ω X x} [Nonempty (RawCap γ₀')] [Nonempty (RawCap γ₀)]
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₀'⟩)
    (P : (⟨γ₀'⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₀' : SphericalCapClass ω c γ₀')
    (q₀ : SphericalCapClass ω c γ₀) :
    (productClass (pantsGlue (p ≫ P)) q₁ q₂ q₀ : SphericalPeriodGroup ω c) =
      cylinderClass (glue p) q₀' q₀ + productClass (pantsGlue P) q₁ q₂ q₀' := by
  rw [← productClass_comp_out (pantsGlue P) (glue p) (glue_vadd p) q₁ q₂ q₀' q₀]
  simp only [glue_pantsGlue]

/-- *A pair of pants breaks off cylinders at its inputs.* The class of the pair of pants
$`P \gg (p_1 \wedge p_2)` obtained from $`P : \gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` and
cylinders $`p_1 : \gamma_1 \longrightarrow \gamma_1'` and
$`p_2 : \gamma_2 \longrightarrow \gamma_2'` into its inputs is the class of {lean}`P` plus the
classes of {lean}`p₁` and {lean}`p₂`, for any cap classes {lean}`q₁` and {lean}`q₂` of the
intermediate loops {lean}`γ₁` and {lean}`γ₂`. Breaking at a single input is the case of the identity
cylinder at the other, whose class vanishes for equal caps. -/
theorem productClass_pantsGlue_comp_pathHmul {γ₁' γ₂' : Ω X x} [Nonempty (RawCap γ₁)]
    [Nonempty (RawCap γ₂)] [Nonempty (RawCap γ₀)]
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (p₁ : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁'⟩)
    (p₂ : (⟨γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂'⟩) (q₁' : SphericalCapClass ω c γ₁')
    (q₂' : SphericalCapClass ω c γ₂') (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₀ : SphericalCapClass ω c γ₀) :
    (productClass (pantsGlue (P ≫ HSpace.pathHmul p₁ p₂)) q₁' q₂' q₀ :
        SphericalPeriodGroup ω c) =
      productClass (pantsGlue P) q₁ q₂ q₀ + cylinderClass (glue p₁) q₁' q₁ +
        cylinderClass (glue p₂) q₂' q₂ := by
  rw [← productClass_comp_in (glue p₁) (glue p₂) (pantsGlue P) (pantsGlue_vadd_left P)
    (pantsGlue_vadd_right P) q₁' q₂' q₁ q₂ q₀]
  simp only [pantsGlue_glue_glue]

/-- *Classes split off with sphere bubbles on cylinders.* The class of a cylinder
$`p : \gamma_0 \longrightarrow \gamma_1` relative to cap classes {lean}`q₁` of its input and
{lean}`q₀` of its output increases by the class of a sphere {lean}`a` glued to {lean}`p` in the
spherical period group. -/
@[simp]
theorem cylinderClass_glue_insertSphere [Nonempty (RawCap γ₀)] (a : Additive (π_ 2 X x))
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₀ : SphericalCapClass ω c γ₀) :
    (cylinderClass (glue (insertSphere a p)) q₁ q₀ : SphericalPeriodGroup ω c) =
      cylinderClass (glue p) q₁ q₀ + SphericalPeriodGroup.ofHomotopyGroup ω c x a := by
  rw [cylinderClass_eq_sub_of_eq_vadd (glue_insertSphere a p q₁) q₀, sub_neg_eq_add]

end TauCeti.Floer.SphericalCapClass
