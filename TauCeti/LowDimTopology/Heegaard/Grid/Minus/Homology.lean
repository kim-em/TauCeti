/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Unblocked
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the Heegaard diagram of a grid diagram with $`X = 0`

Let $`G` be an $`n \times n` grid diagram and $`H` its multi-pointed genus-one Heegaard diagram
({name}`TauCeti.GridDiagram.heegaardRegionSystem`), whose basepoints are the $`n` markings $`O`, the
$`w`'s, and the $`n` markings $`X`, the $`z`'s, with Euler characteristic $`1` on every square. Its
full differential records the multiplicity of a counted domain at each marking by its own variable.
Keeping the variable $`V_c` of the $`O`-marking of each column $`c` and setting the variables of the
$`X`-markings to $`0` ({name}`TauCeti.HeegaardRegionSystem.aevalFullDifferential`) gives the minus
link Floer differential of $`H`, with domains counted in place of holomorphic disks: an
$`\mathbb{F}_2[V_0, \ldots, V_{n-1}]`-linear endomorphism of the free module on the generators.
Under the identification of grid states with generators it is the unblocked grid differential
$`\partial^-`, and so it squares to zero
({name}`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_domLCongr` and
{name}`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero`, in
{module}`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential`).

This file passes that identification to homology: the homology of the $`X = 0` specialization is the
unblocked grid homology $`\operatorname{GH}^-(G)` as a module over
$`\mathbb{F}_2[V_0, \ldots, V_{n-1}]`
({forward}`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`), the class of a
cycle going to the class of the corresponding chain of grid states. So the action of the variables
on $`\operatorname{GH}^-(G)` is that on the homology of $`H`. In particular two variables whose
$`O`-markings lie on the same component of the link act identically on the homology of $`H`
({forward}`TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`), the property
which lets the homology of a knot grid be read as a module over $`\mathbb{F}_2[U]`.

The comparison is combinatorial: it identifies complexes whose differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* {forward}`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`: the homology
  of the full differential with $`X = 0` is $`\operatorname{GH}^-(G)`.

## Main results

* {forward}`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology_mk` and its
  inverse form
  {forward (full := TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass)}`aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass`:
  the identification on classes of cycles.
* {forward}`TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`: variables of
  the same component act identically on the homology.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, _A combinatorial description of knot Floer homology_,
  Ann. of Math. *169* (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the knot Floer complex of the multi-pointed Heegaard diagram of a grid diagram, with one
  variable for each $`O`-marking, is identified with the grid complex.
* P. Ozsváth, A. Stipsicz and Z. Szabó, _Grid Homology for Knots and Links_, Mathematical Surveys
  and Monographs *208*, AMS, 2015, Chapter 4, for the unblocked grid complex and the action of
  the variables on $`\operatorname{GH}^-` (Lemma 4.6.9).
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### Homology -/

/-- *The homology of the Heegaard diagram of a grid diagram with $`X = 0` is the unblocked grid
homology $`\operatorname{GH}^-(G)`.* Under the identification of grid states with generators, the
homology of the full differential with the variable of each {name}`O`-marking kept and those of the
{name}`X`-markings set to $`0` is $`\operatorname{GH}^-(G)`, as a module over
$`\mathbb{F}_2[V_0, \ldots, V_{n-1}]`.
-/
noncomputable def aevalFullDifferentialHomologyEquivUnblockedHomology :
    (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero ≃ₗ[A]
      G.unblockedHomology 𝔽 :=
  ((ι).homologyEquiv (G.unblockedDifferential_comp_self_eq_zero 𝔽)
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero
      G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm).symm.trans
    (G.unblockedHomologyIso 𝔽).symm.toLinearEquiv

/-- The chain of grid states of a cycle of the full differential with $`X = 0` is a cycle of the
unblocked grid differential. -/
theorem domLCongr_symm_mem_ker_unblockedDifferential
    {z : G.heegaardRegionSystem.Generator →₀ A}
    (hz : z ∈ LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    (ι).symm z ∈ LinearMap.ker (G.unblockedDifferential 𝔽) :=
  LinearMap.map_mem_ker_of_comp_eq _ G.domLCongr_symm_comp_aevalFullDifferential_sumElim_X_zero hz

/-- The inverse identification sends the class in $`\operatorname{GH}^-` of a cycle {lean}`z` of
$`\partial^-` to the class of its chain of generators. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential 𝔽)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology.symm (G.unblockedHomologyClass 𝔽 z) =
      Submodule.Quotient.mk ⟨ι z, LinearMap.map_mem_ker_of_comp_eq _
        G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm z.property⟩ := by
  simp only [aevalFullDifferentialHomologyEquivUnblockedHomology, LinearEquiv.symm_trans_apply,
    ← Iso.toLinearEquiv_symm, LinearEquiv.symm_symm]
  rw [Iso.toLinearEquiv_apply, unblockedHomologyIso_hom_unblockedHomologyClass]
  simp

/-- The identification of the homology with $`X = 0` with $`\operatorname{GH}^-` sends the class of
a cycle {lean}`z` to the class of its chain of grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_mk
    (z : LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology (Submodule.Quotient.mk z) =
      G.unblockedHomologyClass 𝔽
        ⟨(ι).symm z, G.domLCongr_symm_mem_ker_unblockedDifferential z.property⟩ := by
  rw [← LinearEquiv.eq_symm_apply,
    aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass]
  simp only [LinearEquiv.apply_symm_apply]

/-- *Variables of the same link component act identically on the homology with $`X = 0`.* On the
homology of the full differential of the Heegaard diagram of a grid diagram with $`X = 0`, the
variables of two {name}`O`-markings whose columns lie on the same component of the link act
identically.
-/
theorem X_smul_aevalFullDifferentialHomology_eq_of_sameCycle {c c' : Fin n}
    (h : G.componentPerm.SameCycle c c')
    (x : (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) :
    (MvPolynomial.X c : A) • x = (MvPolynomial.X c' : A) • x := by
  apply G.aevalFullDifferentialHomologyEquivUnblockedHomology.injective
  rw [map_smul, map_smul]
  exact X_smul_unblockedHomology_eq_of_sameCycle h _

end GridDiagram

end TauCeti
