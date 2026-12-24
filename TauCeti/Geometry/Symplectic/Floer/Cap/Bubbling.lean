/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
import scripts.DocRoles

set_option doc.verso true

/-!
# Spheres glued to cylinders and pairs of pants

Let $`X` be a space with a base point $`x`. A homotopy of loops
$`p : \gamma_1 \longrightarrow \gamma_2` in the fundamental groupoid of the loop space $`\Omega X x`
is a cylinder whose seam stays at $`x`; when $`\gamma_2 = \gamma \cdot \gamma'` it is a pair of
pants with inputs $`\gamma`, $`\gamma'` and output $`\gamma_1`. A sphere $`a \in \pi_2(X, x)` is a
loop of loops at the constant loop ({name}`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`).
Concatenating a loop of loops $`\mathcal{l}` pointwise with $`p` in the loop space,
$`s \mapsto \mathcal{l}_s \cdot p_s`, and reading the result back through the left unit homotopy of
$`\Omega X x` gives a homotopy of loops {name}`HSpace.loopHmul` applied to ℓ and $`p` with the same
ends.

{forward}`TauCeti.Floer.insertSphere` applied to $`a` and $`p` is {name}`HSpace.loopHmul` applied to
the loop of loops $`-a`: it is the cylinder or pair of pants $`p` with the sphere $`a` glued to it,
oriented as a Floer surface. The sign is forced by the conventions for caps. A pair of pants
$`P : \gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` enters the glued cap
$`\operatorname{pantsGlue}(P, D_1, D_2)` with the same orientation as the caps $`D_1`, $`D_2`, while
in the class $`A = D_0 + u - D_1 - D_2` of {name}`TauCeti.Floer.productClass` the pair of pants $`u`
enters with the opposite sign to $`D_1`, $`D_2`. As an oriented surface $`u` is $`P` reversed,
running from the inputs to the output, so gluing $`a` to $`u` is gluing $`-a` along $`P`. This
models the topological type of a configuration in which a sphere bubble has split off at an interior
point of a Floer cylinder or pair of pants, the degeneration in which a sequence of Floer solutions
loses the energy of a sphere.

Inserting spheres is an action of $`\pi_2(X, x)` ({forward}`TauCeti.Floer.insertSphere_zero`,
{forward}`TauCeti.Floer.insertSphere_add`) commuting with composition of homotopies of loops on both
sides ({forward}`TauCeti.Floer.insertSphere_comp`, {forward}`TauCeti.Floer.comp_insertSphere`).

For caps, the class bookkeeping is the following.

* A raw cap $`D` of $`\gamma` is a homotopy of loops from $`\gamma` to the constant loop, and the
  recapping $`a +_v D` glues $`a` at the centre of $`D` with the orientation of the cap. So gluing
  $`a` to $`D` as above is recapping by $`-a`
  ({forward}`TauCeti.Floer.RawCap.insertSphere_eq_vadd`).
* Gluing a cap to a cylinder with the sphere $`a` glued to it, or caps to a pair of pants with $`a`
  glued to it, recaps the glued cap by $`-a`
  ({forward}`TauCeti.Floer.RawCap.insertSphere_comp_eq_vadd`,
  {forward}`TauCeti.Floer.RawCap.pantsGlue_insertSphere`), and the same holds for cap classes, with
  the class of the sphere in the spherical period group
  ({forward}`TauCeti.Floer.SphericalCapClass.glue_insertSphere`,
  {forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_insertSphere`).
* Consequently the product class
  $`\operatorname{productClass}(\operatorname{pantsGlue}(P), q_1, q_2, q_0) = q_0 -_v \operatorname{pantsGlue}(P, q_1, q_2)`
  of the pair of pants $`P` relative to cap classes $`q_1`, $`q_2` of its inputs and $`q_0` of its
  output increases by the class of the sphere glued to $`P`
  ({forward}`TauCeti.Floer.SphericalCapClass.productClass_pantsGlue_insertSphere`, an instance of
  {name}`TauCeti.Floer.productClass_eq_sub_of_eq_vadd`). So a sphere of positive area adds its area
  to the topological energy of the pair of pants. Bubbling at the centre of an input cap instead is
  the equivariance {name}`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_left`,
  {name}`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_right`.

These are statements about homotopy classes; no moduli space, energy or compactness theorem is
used, and the identification of a geometric bubble tree with the sphere inserted here is not
proved.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Chapter 4 (bubbling and the additivity of homology
  classes under Gromov convergence).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes of pairs of pants relative to caps of their boundary orbits.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy HSpaces

namespace TauCeti.Floer

section Raw

variable {X : Type*} [TopologicalSpace X] {x : X} {γ γ₀ γ₁ γ₂ : Ω X x}

/-- *Gluing a sphere to a homotopy of loops.* For a sphere $`a \in \pi_2(X, x)` and a homotopy class
{lean}`p` of homotopies of loops from {lean}`γ₁` to {lean}`γ₂`, the class of the pointwise
concatenation $`s \mapsto (-a)_s \cdot p_s` of the loop of loops $`-a` at the constant loop with
{lean}`p`, read back as a homotopy of loops from {lean}`γ₁` to {lean}`γ₂` through the left unit
homotopy of the loop space. The sign glues {lean}`a` with the orientation of the Floer surface,
which runs opposite to {lean}`p`: the class $`A = D_0 + u - D_1 - D_2` of
{name}`TauCeti.Floer.productClass` then increases by {lean}`a`
({forward}`TauCeti.Floer.SphericalCapClass.productClass_pantsGlue_insertSphere`). -/
def insertSphere (a : Additive (π_ 2 X x)) (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩ :=
  HSpace.loopHmul (fundamentalGroupLoopSpaceMulEquiv.symm (-a).toMul).asHom p

theorem insertSphere_def (a : Additive (π_ 2 X x))
    (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    insertSphere a p =
      HSpace.loopHmul (fundamentalGroupLoopSpaceMulEquiv.symm (-a).toMul).asHom p :=
  (rfl)

/-- Gluing the trivial sphere does not change a homotopy of loops. -/
@[simp]
theorem insertSphere_zero (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    insertSphere 0 p = p := by
  rw [insertSphere_def, neg_zero, toMul_zero, _root_.map_one, End.one_asHom]
  -- the neutral element of the loop space is the constant loop
  exact HSpace.loopHmul_id p

/-- Gluing two spheres one after the other is gluing their sum. -/
theorem insertSphere_add (a b : Additive (π_ 2 X x))
    (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    insertSphere (a + b) p = insertSphere a (insertSphere b p) := by
  rw [insertSphere_def, insertSphere_def, insertSphere_def, HSpace.loopHmul_loopHmul, neg_add,
    toMul_add, _root_.map_mul, End.mul_asHom]

/-- Gluing a sphere commutes with composing homotopies of loops on the right. -/
@[reassoc]
theorem insertSphere_comp (a : Additive (π_ 2 X x))
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩)
    (q : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    insertSphere a (p ≫ q) = insertSphere a p ≫ q :=
  HSpace.loopHmul_comp _ p q

/-- Gluing a sphere commutes with composing homotopies of loops on the left. -/
@[reassoc]
theorem comp_insertSphere (a : Additive (π_ 2 X x))
    (p : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩)
    (q : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    p ≫ insertSphere a q = insertSphere a (p ≫ q) :=
  HSpace.comp_loopHmul _ p q

namespace RawCap

/-- *On a cap, gluing a sphere is recapping.* Gluing a sphere {lean}`a` to a raw cap, a homotopy of
loops from {lean}`γ` to the constant loop, is recapping it by $`-a`: the recapping {lean}`a +ᵥ D`
glues {lean}`a` with the orientation of the cap, opposite to that of the Floer surface. -/
@[simp]
theorem insertSphere_eq_vadd (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    insertSphere a D = -a +ᵥ D := by
  rw [insertSphere_def, HSpace.loopHmul_eq_comp_loop, vadd_def]

/-- *A sphere glued to a cylinder recaps the glued cap.* Gluing a cap of {lean}`γ₂` to a homotopy of
loops from {lean}`γ₁` to {lean}`γ₂` with a sphere {lean}`a` glued to it gives the glued cap,
recapped by $`-a`. -/
@[simp]
theorem insertSphere_comp_eq_vadd (a : Additive (π_ 2 X x))
    (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) (D : RawCap γ₂) :
    (insertSphere a p ≫ D : RawCap γ₁) = -a +ᵥ (p ≫ D) := by
  rw [← insertSphere_comp, insertSphere_eq_vadd]

/-- *A sphere glued to a pair of pants recaps the glued cap.* Gluing caps of the inputs to a
pair of pants with a sphere {lean}`a` glued to it gives the glued cap of the output, recapped by
$`-a`. -/
@[simp]
theorem pantsGlue_insertSphere (a : Additive (π_ 2 X x))
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) : pantsGlue (insertSphere a P) D₁ D₂ = -a +ᵥ pantsGlue P D₁ D₂ := by
  rw [pantsGlue_def, pantsGlue_def, ← insertSphere_comp, insertSphere_eq_vadd]

end RawCap

end Raw

section Spherical

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

namespace SphericalCapClass

variable {γ₀ γ₁ γ₂ : Ω X x}

/-- *A sphere glued to a cylinder recaps the glued cap class* by minus the class of the sphere
in the spherical period group. -/
@[simp]
theorem glue_insertSphere (a : Additive (π_ 2 X x))
    (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) (q : SphericalCapClass ω c γ₂) :
    glue (insertSphere a p) q = -SphericalPeriodGroup.ofHomotopyGroup ω c x a +ᵥ glue p q := by
  induction q using induction_on with
  | h D =>
    rw [glue_mk, glue_mk, ← map_neg, ofHomotopyGroup_vadd_mk, RawCap.insertSphere_comp_eq_vadd]

/-- *A sphere glued to a pair of pants recaps the glued cap class* by minus the class of the
sphere in the spherical period group. -/
@[simp]
theorem pantsGlue_insertSphere (a : Additive (π_ 2 X x))
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    pantsGlue (insertSphere a P) q₁ q₂ =
      -SphericalPeriodGroup.ofHomotopyGroup ω c x a +ᵥ pantsGlue P q₁ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ =>
    rw [pantsGlue_mk, pantsGlue_mk, ← map_neg, ofHomotopyGroup_vadd_mk,
      RawCap.pantsGlue_insertSphere]

/-- *Classes split off with sphere bubbles.* The product class {lean}`q₀ -ᵥ pantsGlue P q₁ q₂` of a
pair of pants $`P : \gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` relative to cap classes
{lean}`q₁`, {lean}`q₂` of its inputs and {lean}`q₀` of its output, the class
$`A = D_0 + u - D_1 - D_2` of the pair of pants, increases by the class of a sphere {lean}`a` glued
to {lean}`P` in the spherical period group. -/
@[simp]
theorem productClass_pantsGlue_insertSphere [Nonempty (RawCap γ₀)] (a : Additive (π_ 2 X x))
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₀ : SphericalCapClass ω c γ₀) :
    productClass (ω := ω.comp (sphericalClasses X 1).subtype)
        (c := c.comp (sphericalClasses X 1).subtype) (pantsGlue (insertSphere a P)) q₁ q₂ q₀ =
      productClass (ω := ω.comp (sphericalClasses X 1).subtype)
          (c := c.comp (sphericalClasses X 1).subtype) (pantsGlue P) q₁ q₂ q₀ +
        SphericalPeriodGroup.ofHomotopyGroup ω c x a := by
  rw [productClass_eq_sub_of_eq_vadd (pantsGlue_insertSphere a P q₁ q₂) q₀, sub_neg_eq_add]

end SphericalCapClass

end Spherical

end TauCeti.Floer
