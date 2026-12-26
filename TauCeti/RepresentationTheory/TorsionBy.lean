/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.RepresentationTheory.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion of a representation, and the connecting map of multiplication by a scalar

For a representation $`\rho` of a monoid $`G` on a module $`V` over a commutative ring $`k` and an
element $`r : k`, every operator $`\rho g` is $`k`-linear and so preserves the $`r`-torsion $`V[r]`,
i.e. {name}`Submodule.torsionBy` applied to $`k`, $`V` and $`r`. The representation therefore
restricts to it; this is {forward}`Representation.torsionBy`, the kernel counterpart of the
reduction {name}`Representation.quotSMulTop` on the cokernel $`V / rV`. An intertwining map
restricts to the torsion ({forward}`Representation.IntertwiningMap.torsionBy`), as it reduces modulo
$`r` ({name}`Representation.IntertwiningMap.quotSMulTop`).

For a short exact sequence $`0 \to V_1 \to V_2 \to V_3 \to 0` of representations, the snake lemma
for multiplication by $`r` gives the six-term exact sequence

$`0 \to V_1[r] \to V_2[r] \to V_3[r] \to V_1 / rV_1 \to V_2 / rV_2 \to V_3 / rV_3 \to 0`

of {module}`TauCeti.Algebra.Module.Torsion.Snake`. Each $`g : G` acts on the short exact sequence by
a morphism of short exact sequences, so naturality of the connecting map
({name}`TauCeti.torsionByδ_comp_torsionByMap`) makes it intertwining
({forward}`Representation.IntertwiningMap.torsionByδ`): the whole six-term sequence is a sequence of
representations. For $`k = \mathbb{Z}`, $`r = \mathcal{l}` a prime and $`G` a group acting on
abelian groups, this is the sequence of $`G`-modules behind the comparison of $`V / \ell V` with
$`V[\mathcal{l}]` in Neukirch–Schmidt–Wingberg, _Cohomology of Number Fields_, (7.3.3).

Every operator $`\rho g` also preserves the whole torsion submodule, so $`\rho` descends to the
quotient of $`V` by its torsion, {forward}`Representation.quotientTorsion`. For $`k = \mathbb{Z}`
this is the action on a finitely generated abelian group modulo its torsion, a lattice.

The vectors annihilated by an ideal $`I` similarly carry a representation over $`k / I`,
{forward}`Representation.torsionByIdeal`, functorial in intertwining maps. For the maximal ideal of
a local coefficient ring this gives the representation on the socle over the residue field.

## Main definitions

* {forward}`Representation.torsionBySubrepresentation`: the $`r`-torsion $`V[r]` as a
  subrepresentation.
* {forward}`Representation.torsionBy`: the representation induced by $`\rho` on the $`r`-torsion
  $`V[r]`.
* {forward}`Representation.quotientTorsion`: the representation induced by $`\rho` on $`V` modulo
  its torsion.
* {forward}`Representation.IntertwiningMap.torsionBy`: the restriction of an intertwining map to the
  $`r`-torsion.
* {forward}`Representation.IntertwiningMap.torsionByδ`: the connecting map $`V_3[r] \to V_1 / rV_1`
  of a short exact sequence of representations, as an intertwining map.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  §VII.3, (7.3.3).
-/

public section

open Function

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The {lean}`r`-torsion $`V[r]`, i.e. {name}`Submodule.torsionBy` applied to $`k`, $`V` and $`r`
as a subrepresentation of {lean}`ρ`: it is {lean}`G`-stable because every operator $`\rho g` is
{lean}`k`-linear. -/
def torsionBySubrepresentation (ρ : Representation k G V) (r : k) : Subrepresentation ρ where
  toSubmodule := Submodule.torsionBy k V r
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]

/-- The submodule underlying the {lean}`r`-torsion subrepresentation is
{lean}`Submodule.torsionBy k V r`. -/
@[simp]
theorem toSubmodule_torsionBySubrepresentation (ρ : Representation k G V) (r : k) :
    (ρ.torsionBySubrepresentation r).toSubmodule = Submodule.torsionBy k V r :=
  (rfl)

/-- A vector lies in the {lean}`r`-torsion subrepresentation exactly when {lean}`r` kills it. -/
@[simp]
theorem mem_torsionBySubrepresentation {ρ : Representation k G V} {r : k} {x : V} :
    x ∈ ρ.torsionBySubrepresentation r ↔ r • x = 0 :=
  Submodule.mem_torsionBy_iff r x

/-- The representation induced by {lean}`ρ` on the {lean}`r`-torsion $`V[r]`, i.e.
{name}`Submodule.torsionBy` applied to $`k`, $`V` and $`r`: Mathlib's subrepresentation on the
{lean}`G`-stable submodule $`V[r]` ({name}`Representation.torsionBySubrepresentation`). Its
operators are the restrictions {lean}`fun g : G => TauCeti.torsionByMap r (ρ g)`
({forward}`Representation.torsionBy_apply`). -/
noncomputable def torsionBy (ρ : Representation k G V) (r : k) :
    Representation k G (Submodule.torsionBy k V r) :=
  ρ.subrepresentation (Submodule.torsionBy k V r)
    (ρ.torsionBySubrepresentation r).apply_mem_toSubmodule

/-- The operators of {lean}`ρ.torsionBy r` are the restrictions
{lean}`TauCeti.torsionByMap r (ρ g)`. -/
@[simp]
theorem torsionBy_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.torsionBy r g = TauCeti.torsionByMap r (ρ g) := by
  ext x
  rw [TauCeti.coe_torsionByMap_apply]
  rfl

/-- {lean}`ρ.torsionBy r g` acts on an {lean}`r`-torsion vector as {lean}`ρ g`. -/
theorem coe_torsionBy_apply (ρ : Representation k G V) (r : k) (g : G)
    (x : Submodule.torsionBy k V r) : (ρ.torsionBy r g x : V) = ρ g x :=
  (rfl)

/-- The representation induced by {lean}`ρ` on the quotient {lean}`V ⧸ Submodule.torsion k V` of
{lean}`V` by its torsion, which every {lean}`k`-linear operator $`\rho g` preserves. -/
noncomputable def quotientTorsion (ρ : Representation k G V) :
    Representation k G (V ⧸ Submodule.torsion k V) :=
  ρ.quotient _ fun g ↦ (ρ g).le_comap_torsion

/-- {lean}`ρ.quotientTorsion g` sends the class of {lean}`x` to the class of {lean}`ρ g x`. -/
@[simp]
theorem quotientTorsion_mk (ρ : Representation k G V) (g : G) (x : V) :
    ρ.quotientTorsion g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

section IdealTorsion

open Submodule

variable {A G V W : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

/-- The action on the vectors killed by {lean}`I`, as a representation over the quotient ring. -/
def torsionByIdeal (ρ : Representation A G V) (I : Ideal A) :
    Representation (A ⧸ I) G (torsionBySet A V I) where
  toFun g := (ρ g).torsionByIdeal I
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Module.End.mul_eq_comp]

@[simp]
theorem torsionByIdeal_apply (ρ : Representation A G V) (I : Ideal A) (g : G) :
    ρ.torsionByIdeal I g = (ρ g).torsionByIdeal I := (rfl)

/-- An intertwiner induces an intertwiner of the quotient-ring representations on ideal
torsion. -/
def IntertwiningMap.torsionByIdeal {ρ : Representation A G V} {σ : Representation A G W}
    (f : ρ.IntertwiningMap σ) (I : Ideal A) :
    (ρ.torsionByIdeal I).IntertwiningMap (σ.torsionByIdeal I) where
  toLinearMap := f.toLinearMap.torsionByIdeal I
  isIntertwining' g := by
    simp only [torsionByIdeal_apply, ← LinearMap.torsionByIdeal_comp, f.isIntertwining']

@[simp]
theorem IntertwiningMap.toLinearMap_torsionByIdeal {ρ : Representation A G V}
    {σ : Representation A G W} (f : ρ.IntertwiningMap σ) (I : Ideal A) :
    (f.torsionByIdeal I).toLinearMap = f.toLinearMap.torsionByIdeal I := (rfl)

@[simp]
theorem IntertwiningMap.coe_torsionByIdeal_apply {ρ : Representation A G V}
    {σ : Representation A G W} (f : ρ.IntertwiningMap σ) (I : Ideal A) (v : torsionBySet A V I) :
    (f.torsionByIdeal I v : W) = f v :=
  LinearMap.coe_torsionByIdeal_apply _ _ _

end IdealTorsion

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- *Restriction of an intertwining map to the {lean}`r`-torsion*:
{lean}`TauCeti.torsionByMap r f.toLinearMap` intertwines {lean}`ρ.torsionBy r` and
{lean}`σ.torsionBy r`. -/
noncomputable def torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.torsionBy r) (σ.torsionBy r) where
  toLinearMap := TauCeti.torsionByMap r f.toLinearMap
  isIntertwining' g := by
    rw [torsionBy_apply, torsionBy_apply, ← TauCeti.torsionByMap_comp,
      ← TauCeti.torsionByMap_comp, f.isIntertwining']

/-- The linear map underlying the restriction of an intertwining map is
{name}`TauCeti.torsionByMap`. -/
@[simp]
theorem toLinearMap_torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    (f.torsionBy r).toLinearMap = TauCeti.torsionByMap r f.toLinearMap :=
  (rfl)

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
  {ρ₃ : Representation k G V₃} {f : IntertwiningMap ρ₁ ρ₂} {g : IntertwiningMap ρ₂ ρ₃}

/-- *The connecting map of a short exact sequence of representations* for multiplication by
{lean}`r`: the snake-lemma map {name}`TauCeti.torsionByδ` $`V_3[r] \to V_1 / rV_1` of
$`0 \to V_1 \to V_2 \to V_3 \to 0` intertwines {lean}`ρ₃.torsionBy r` and {lean}`ρ₁.quotSMulTop r`.
Each $`\gamma : G` acts on the sequence by the morphism
$`(\rho_1 \gamma, \rho_2 \gamma, \rho_3 \gamma)`, which the connecting map commutes with by
naturality. -/
noncomputable def torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    IntertwiningMap (ρ₃.torsionBy r) (ρ₁.quotSMulTop r) where
  toLinearMap := TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg
  isIntertwining' γ := by
    rw [torsionBy_apply, quotSMulTop_apply]
    exact TauCeti.torsionByδ_comp_torsionByMap hfg hf hg hfg hf hg (f.isIntertwining' γ).symm
      (g.isIntertwining' γ).symm

/-- The linear map underlying the connecting map of representations is {name}`TauCeti.torsionByδ`.
-/
@[simp]
theorem toLinearMap_torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) :
    (torsionByδ r hfg hf hg).toLinearMap =
      TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg :=
  (rfl)

end IntertwiningMap

end Representation
