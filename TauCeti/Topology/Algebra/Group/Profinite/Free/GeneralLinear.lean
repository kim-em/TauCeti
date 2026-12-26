/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.MulAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Automorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous automorphisms of a free pro-$`p` group and $`\operatorname{GL}_n(\mathbb{F}_p)`

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a finite
type $`X`, and $`\Phi(F)` its Frattini subgroup. The Frattini quotient $`F / \Phi(F)` is an
$`\mathbb{F}_p`-vector space with basis the classes of the generators
({name}`TauCeti.freeProP.frattiniQuotientBasis`), and a continuous automorphism $`\varphi` of $`F`
induces an automorphism of it ({name}`TauCeti.ContinuousAut.mapQuotient`), which is
$`\mathbb{F}_p`-linear ({name}`TauCeti.mulAutEquivZModLinearEquiv`). Its matrix in the basis of
generator classes ({name}`Module.Basis.toGL`) defines a group homomorphism

  the monoid homomorphism from $`\operatorname{ContinuousAut}(F)` to
  $`\operatorname{GL}_X(\mathbb{F}_p)`,

whose $`j`-th column holds the coordinates of the class of $`\varphi(\operatorname{of}(j))`.

This homomorphism is surjective: every automorphism of the Frattini quotient lifts to a continuous
automorphism of $`F` ({name}`TauCeti.freeProP.mapQuotient_proPFrattini_surjective`, by Burnside's
basis theorem and the Hopf property). For {forward_lean}`X = Fin 2` this is the surjection from
$`\operatorname{ContinuousAut}(F)` onto $`\operatorname{GL}_2(\mathbb{F}_p)` (a monoid
homomorphism). Its kernel is the group of continuous automorphisms acting trivially on the Frattini
quotient, which is open and pro-$`p` in the congruence topology
({name (scope := "TauCeti.Topology.Algebra.Group.ContinuousAut.ProP")}`TauCeti.ContinuousAut.isOpen_ker_mapQuotient_proPFrattini`,
{name (scope := "TauCeti.Topology.Algebra.Group.ContinuousAut.ProP")}`TauCeti.IsProP.isProP_ker_mapQuotient_proPFrattini`).

## Main definitions

* {forward}`TauCeti.freeProP.continuousAutToGL`: the matrix of the action of a continuous
  automorphism of {forward_lean (ns := TauCeti.freeProP)}`freeProP p X` on its Frattini quotient, as
  a homomorphism to $`\operatorname{GL}(X, \operatorname{ZMod}(p))`.

## Main results

* {forward}`TauCeti.freeProP.continuousAutToGL_apply`: the $`(i, j)` entry of the matrix of
  $`\varphi` is the $`i`-th coordinate of the class of $`\varphi(\operatorname{of}(j))`.
* {forward}`TauCeti.freeProP.continuousAutToGL_surjective`: every matrix in
  $`\operatorname{GL}(X, \operatorname{ZMod}(p))` is the matrix of a continuous automorphism.
* {forward}`TauCeti.freeProP.ker_continuousAutToGL`: the kernel consists of the automorphisms acting
  trivially on the Frattini quotient.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Section 4.5.
-/

public section

namespace TauCeti

universe u

namespace freeProP

variable (p : ℕ) [Fact p.Prime] (X : Type u) [Fintype X] [DecidableEq X]

/-- The action of a continuous automorphism of the free pro-{lean}`p` group on {lean}`X` on its
Frattini quotient, as an invertible matrix over $`\mathbb{F}_p` in the basis of the classes of the
generators. -/
noncomputable def continuousAutToGL : ContinuousAut (freeProP p X) →* GL X (ZMod p) :=
  (frattiniQuotientBasis p X).toGL.toMonoidHom.comp
    ((mulAutEquivZModLinearEquiv p _).toMonoidHom.comp
      (ContinuousAut.mapQuotient (isTopCharacteristic_proPFrattini (G := freeProP p X) p)))

variable {p X}

/-- The $`(i, j)` entry of the matrix of {lean}`φ` is the {lean}`i`-th coordinate of the class of
{lean}`φ (of j)` in the basis of the classes of the generators. -/
@[simp]
theorem continuousAutToGL_apply (φ : ContinuousAut (freeProP p X)) (i j : X) :
    (continuousAutToGL p X φ : Matrix X X (ZMod p)) i j =
      (frattiniQuotientBasis p X).repr
        (Additive.ofMul (φ (of j) : freeProP p X ⧸ proPFrattini p (freeProP p X))) i := by
  simp [continuousAutToGL, LinearMap.toMatrix_apply]

/-- *Every invertible matrix over $`\mathbb{F}_p` comes from a continuous automorphism* of the free
pro-{lean}`p` group of finite rank: the automorphism of the Frattini quotient it defines lifts. -/
theorem continuousAutToGL_surjective : Function.Surjective (continuousAutToGL p X) :=
  (frattiniQuotientBasis p X).toGL.surjective.comp
    ((mulAutEquivZModLinearEquiv p _).surjective.comp mapQuotient_proPFrattini_surjective)

/-- The kernel of {name}`continuousAutToGL` is the group of continuous automorphisms acting
trivially on the Frattini quotient. -/
@[simp]
theorem ker_continuousAutToGL :
    (continuousAutToGL p X).ker =
      (ContinuousAut.mapQuotient (isTopCharacteristic_proPFrattini (G := freeProP p X) p)).ker := by
  ext φ
  simp [continuousAutToGL]

end freeProP

end TauCeti
