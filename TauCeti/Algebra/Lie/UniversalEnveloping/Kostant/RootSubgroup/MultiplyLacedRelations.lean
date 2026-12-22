/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.DoublyLaced
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.ChevalleyRelations
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiply-laced Chevalley relations for represented Kostant root subgroups

For roots $`\alpha` and $`\beta` whose positive rank-two root string has length two, this file
proves, under the displayed bracket and nilpotence hypotheses, Steinberg's element-commutator
relations in both root orders:
$`[x_{\alpha}(t), x_{\beta}(u)] = x_{\alpha+\beta}(c t u)\, x_{2\alpha+\beta}(d t^2 u)` for
$`\{\alpha + \beta, 2\alpha + \beta\}`, and
$`[x_{\alpha}(t), x_{\beta}(u)] = x_{\alpha+\beta}(c t u)\, x_{\alpha+2\beta}(-d t u^2)` for
$`\{\alpha + \beta, \alpha + 2\beta\}`.

{module}`TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.DoublyLaced` proves the underlying
divided-power one-parameter subgroup commutator identities; no $`[e_{\beta}, e_{2\alpha+\beta}] = 0`
or $`[e_{\alpha}, e_{\alpha+2\beta}] = 0` hypothesis is needed because
$`\rho(\iota \mathbb{Q} (e_{\beta}))` commutes with
$`d \cdot \rho(\iota \mathbb{Q} (e_{2\alpha+\beta}))` (and similarly in the reversed order) in
$`\operatorname{End}_{\mathbb{Q}}(V)`. This file transports those relations to Kostant root-subgroup
points and through any finite integral basis to the represented general linear group; for the
corresponding scheme relations see
{module -checked}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.MultiplyLacedRelations`.

## Main declarations

* {forward (full := TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq)}`commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq`
  and
  {forward (full := TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq)}`commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq`:
  the multiply-laced relations for divided-power root-subgroup actions in both root orders.
* {forward (full := TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq)}`commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq`
  and
  {forward (full := TauCeti.UniversalEnvelopingAlgebra.commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq)}`commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq`:
  the same relations in an arbitrary finite integral basis.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Sections 26--27.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
-/

public section

open TauCeti.AdditiveGroup (gaPointsMulEquiv)
open Multiplicative (ofAdd toAdd)
open TensorProduct WithConv
open _root_.UniversalEnvelopingAlgebra (ι)
open scoped commutatorElement

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {I : Type w} {κ : Type*}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : I → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)

-- Match tensor products to the `ℤ`-algebra structure used by scalar extension.
attribute [local instance high] Algebra.toModule

section Points

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- *The multiply-laced Chevalley commutator relation for Kostant root-subgroup actions.* Suppose
the distinguished root vectors form the chain $`\beta`, $`\alpha + \beta`, $`2\alpha + \beta`, with
the first and second iterated brackets scaled by {lean}`c` and $`2 \cdot d`. If {lean}`p` and
{lean}`q` have parameters $`c t u` and $`d t^2 u`, then $`[x_i(t), x_j(u)] = x_k(p)\, x_l(q)`. -/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq
    {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) p) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g)))
    (hq : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) q) =
      (d : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f,
        kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk p *
        kostantRootSubgroupPoints e h ρ M hM l hl q := by
  refine Units.ext ?_
  simpa only [commutatorElement_def, ← map_inv, Units.val_mul, kostantRootSubgroupPoints_val,
    LinearEquiv.coe_toLinearMap_mul, baseChangeExpHom_toLinearMap, toAdd_ofAdd, hp, hq] using
    congrArg LinearEquiv.toLinearMap
      (commutatorElement_baseChangeExpHom_of_lie_lie_eq ρ M hij hiij hil hjk
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM j n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM k n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM l n hv)
        hi hj hk hl (gaPointsMulEquiv f) (gaPointsMulEquiv g))

/-- The multiply-laced Chevalley commutator relation with the two output points written out at
parameters $`c t u` and $`d t^2 u`. -/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq'
    {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f,
        kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupPoints e h ρ M hM l hl
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((d : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) :=
  commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq e h ρ M hM
    hij hiij hil hjk hi hj hk hl f g _ _
      (congrArg Multiplicative.toAdd
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
      (congrArg Multiplicative.toAdd
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- *Steinberg's reversed multiply-laced Chevalley commutator relation for Kostant root-subgroup
actions.* For {lean}`e i`, {lean}`e j`, {lean}`e k`, {lean}`e l` corresponding to
$`\alpha, \beta, \alpha + \beta, \alpha + 2\beta` with {lean}`⁅e i, e j⁆ = c • e k`,
{lean}`⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l`, and $`[e(j), e(l)] = [e(i), e(k)] = 0`, if {lean}`p` and
{lean}`q` have parameters $`c t u` and $`-d t u^2`, then $`[x_i(f), x_j(g)] = x_k(p)\, x_l(q)`. -/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hjji : ⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l)
    (hjl : ⁅e j, e l⁆ = 0) (hik : ⁅e i, e k⁆ = 0)
    (hi : IsNilpotent (ρ (ι ℚ (e i)))) (hj : IsNilpotent (ρ (ι ℚ (e j))))
    (hk : IsNilpotent (ρ (ι ℚ (e k)))) (hl : IsNilpotent (ρ (ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : toAdd (gaPointsMulEquiv p) =
      (c : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g)))
    (hq : toAdd (gaPointsMulEquiv q) =
      (-d : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g) ^ 2)) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f, kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk p *
        kostantRootSubgroupPoints e h ρ M hM l hl q := by
  refine Units.ext ?_
  simpa only [commutatorElement_def, ← map_inv, Units.val_mul, kostantRootSubgroupPoints_val,
    LinearEquiv.coe_toLinearMap_mul, baseChangeExpHom_toLinearMap, toAdd_ofAdd, hp, hq] using
    congrArg LinearEquiv.toLinearMap
      (commutatorElement_baseChangeExpHom_of_lie_lie_rev_eq ρ M hij hjji hjl hik
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM j n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM k n hv)
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM l n hv)
        hi hj hk hl (gaPointsMulEquiv f) (gaPointsMulEquiv g))

/-- The reversed multiply-laced Chevalley commutator relation with both output points written out
at parameters $`c t u` and $`-d t u^2`. -/
theorem commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq' {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hjji : ⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l)
    (hjl : ⁅e j, e l⁆ = 0) (hik : ⁅e i, e k⁆ = 0)
    (hi : IsNilpotent (ρ (ι ℚ (e i)))) (hj : IsNilpotent (ρ (ι ℚ (e j))))
    (hk : IsNilpotent (ρ (ι ℚ (e k)))) (hl : IsNilpotent (ρ (ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    ⁅kostantRootSubgroupPoints e h ρ M hM i hi f, kostantRootSubgroupPoints e h ρ M hM j hj g⁆ =
      kostantRootSubgroupPoints e h ρ M hM k hk ((gaPointsMulEquiv (R := ℤ) (A := A)).symm
        (ofAdd ((c : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g))))) *
      kostantRootSubgroupPoints e h ρ M hM l hl ((gaPointsMulEquiv (R := ℤ) (A := A)).symm
        (ofAdd ((-d : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g) ^ 2)))) :=
  commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq e h ρ M hM
    hij hjji hjl hik hi hj hk hl f g _ _
    (congrArg toAdd ((gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
    (congrArg toAdd ((gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

end Points

section Matrices

variable {A : Type*} [CommRing A]
variable {η : Type*} [Fintype η] [DecidableEq η] (b : Module.Basis η ℤ M)

/-- *The multiply-laced Chevalley commutator relation in an integral basis.* The matrix
commutator of the first two represented root subgroups is the product of the next two root
subgroups, at parameters $`c t u` and $`d t^2 u`. -/
theorem commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq
    {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) p) =
      (c : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g)))
    (hq : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) q) =
      (d : A) * (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))) :
    ⁅kostantRootSubgroupMatrix e h ρ M hM i hi b f,
        kostantRootSubgroupMatrix e h ρ M hM j hj b g⁆ =
      kostantRootSubgroupMatrix e h ρ M hM k hk b p *
        kostantRootSubgroupMatrix e h ρ M hM l hl b q := by
  rw [kostantRootSubgroupMatrix_def, kostantRootSubgroupMatrix_def,
    kostantRootSubgroupMatrix_def, kostantRootSubgroupMatrix_def]
  simpa only [MonoidHom.comp_apply, map_commutatorElement, map_mul] using
    congrArg (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom)
      (commutatorElement_kostantRootSubgroupPoints_of_lie_lie_eq e h ρ M hM
        hij hiij hil hjk hi hj hk hl f g p q hp hq)

/-- The multiply-laced matrix commutator relation with both output points written out. -/
theorem commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq'
    {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hiij : ⁅e i, ⁅e i, e j⁆⁆ = (2 * d) • e l)
    (hil : ⁅e i, e l⁆ = 0) (hjk : ⁅e j, e k⁆ = 0)
    (hi : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (hj : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e j))))
    (hk : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))))
    (hl : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    ⁅kostantRootSubgroupMatrix e h ρ M hM i hi b f,
        kostantRootSubgroupMatrix e h ρ M hM j hj b g⁆ =
      kostantRootSubgroupMatrix e h ρ M hM k hk b
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((c : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) *
        kostantRootSubgroupMatrix e h ρ M hM l hl b
          ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
            (Multiplicative.ofAdd ((d : A) *
              (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f) ^ 2 *
                Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g))))) :=
  commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq e h ρ M hM b
    hij hiij hil hjk hi hj hk hl f g _ _
      (congrArg Multiplicative.toAdd
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
      (congrArg Multiplicative.toAdd
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

/-- *Steinberg's reversed multiply-laced Chevalley commutator relation in an integral basis.* For
{lean}`e i`, {lean}`e j`, {lean}`e k`, {lean}`e l` corresponding to
$`\alpha, \beta, \alpha + \beta, \alpha + 2\beta` with {lean}`⁅e i, e j⁆ = c • e k`,
{lean}`⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l`, and $`[e(j), e(l)] = [e(i), e(k)] = 0`, if {lean}`p` and
{lean}`q` have parameters $`c t u` and $`-d t u^2`, then $`[x_i(f), x_j(g)] = x_k(p)\, x_l(q)` in
$`\operatorname{GL}_{\eta}(A)`. -/
theorem commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hjji : ⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l)
    (hjl : ⁅e j, e l⁆ = 0) (hik : ⁅e i, e k⁆ = 0)
    (hi : IsNilpotent (ρ (ι ℚ (e i)))) (hj : IsNilpotent (ρ (ι ℚ (e j))))
    (hk : IsNilpotent (ρ (ι ℚ (e k)))) (hl : IsNilpotent (ρ (ι ℚ (e l))))
    (f g p q : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hp : toAdd (gaPointsMulEquiv p) =
      (c : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g)))
    (hq : toAdd (gaPointsMulEquiv q) =
      (-d : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g) ^ 2)) :
    ⁅kostantRootSubgroupMatrix e h ρ M hM i hi b f, kostantRootSubgroupMatrix e h ρ M hM j hj b g⁆ =
      kostantRootSubgroupMatrix e h ρ M hM k hk b p *
        kostantRootSubgroupMatrix e h ρ M hM l hl b q := by
  repeat rw [kostantRootSubgroupMatrix_def]
  simpa only [MonoidHom.comp_apply, map_commutatorElement, map_mul] using
    congrArg (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom)
      (commutatorElement_kostantRootSubgroupPoints_of_lie_lie_rev_eq e h ρ M hM
        hij hjji hjl hik hi hj hk hl f g p q hp hq)

/-- The reversed multiply-laced matrix commutator relation with both output points written out. -/
theorem commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq' {i j k l : I} {c d : ℤ}
    (hij : ⁅e i, e j⁆ = c • e k) (hjji : ⁅e j, ⁅e j, e i⁆⁆ = (2 * d) • e l)
    (hjl : ⁅e j, e l⁆ = 0) (hik : ⁅e i, e k⁆ = 0)
    (hi : IsNilpotent (ρ (ι ℚ (e i)))) (hj : IsNilpotent (ρ (ι ℚ (e j))))
    (hk : IsNilpotent (ρ (ι ℚ (e k)))) (hl : IsNilpotent (ρ (ι ℚ (e l))))
    (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)) :
    ⁅kostantRootSubgroupMatrix e h ρ M hM i hi b f, kostantRootSubgroupMatrix e h ρ M hM j hj b g⁆ =
      kostantRootSubgroupMatrix e h ρ M hM k hk b ((gaPointsMulEquiv (R := ℤ) (A := A)).symm
        (ofAdd ((c : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g))))) *
      kostantRootSubgroupMatrix e h ρ M hM l hl b ((gaPointsMulEquiv (R := ℤ) (A := A)).symm
        (ofAdd ((-d : A) * (toAdd (gaPointsMulEquiv f) * toAdd (gaPointsMulEquiv g) ^ 2)))) :=
  commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq e h ρ M hM b
    hij hjji hjl hik hi hj hk hl f g _ _
    (congrArg toAdd ((gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))
    (congrArg toAdd ((gaPointsMulEquiv (R := ℤ) (A := A)).apply_symm_apply _))

end Matrices

end TauCeti.UniversalEnvelopingAlgebra
