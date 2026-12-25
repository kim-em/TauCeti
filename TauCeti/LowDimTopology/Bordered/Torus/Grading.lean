/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.OneStrand
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of the solid-torus modules over the torus algebra

The torus algebra is the summand with one strand of the algebra of the genus-one pointed matched
circle, whose points $`0, 1, 2, 3` are matched as $`\{0, 2\}` and $`\{1, 3\}`; its chords are
$`\rho_1 = (0 \mapsto 1)`, $`\rho_2 = (1 \mapsto 2)`, $`\rho_3 = (2 \mapsto 3)`,
$`\rho_{12} = (0 \mapsto 2)`, $`\rho_{23} = (1 \mapsto 3)` and $`\rho_{123} = (0 \mapsto 3)`. It is
graded by the grading group
{forward_lean (ns := TauCeti.StrandsAlgebra)}`G = StrandGradingGroup (Fin 4)`
({name}`TauCeti.StrandsAlgebra.matchedSummandGradedPart`), with the central element $`\lambda` and
the differential of degree $`\lambda^{-1}`. This is the ambient extension in which all chord
gradings lie; it contains the group $`G'(4)` of Lipshitz, Ozsváth and Thurston as its subgroup
{name}`TauCeti.StrandGradingGroup.gPrime`. This file grades the type $`D` structures of
{module}`TauCeti.LowDimTopology.Bordered.Torus.TypeD` and the type $`A` modules of
{module}`TauCeti.LowDimTopology.Bordered.Torus.TypeA`, and reads off the gradings of their pairings.

A type $`D` structure is graded by a $`G`-set $`T` through a map $`\operatorname{gr}` on its
generators when each arrow $`x \to y` labelled $`a` has
$`\operatorname{gr}(a) \cdot \operatorname{gr}(y) = \lambda^{-1} \cdot \operatorname{gr}(x)`. Around
a loop of arrows these conditions say that an element of $`G` fixes a grading, which is why the
grading sets are $`G`-sets of cosets of cyclic subgroups of $`G` rather than $`G` itself:

* $`\delta^1 x = \rho_{12} \otimes x` is graded with $`x` in any degree $`t` fixed by
  $`\lambda \operatorname{gr}(\rho_{12})`
  ({forward}`TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`), and likewise
  $`\delta^1 y = \rho_{23} \otimes y` with $`\lambda \operatorname{gr}(\rho_{23})`;
* its bounded model, with generators $`y_1, x, y_2`, is graded by the same condition, with $`x` in
  degree $`t`, $`y_1` in degree $`gr(\rho_1)^{-1} t` and $`y_2` in degree
  $`\lambda^{-1} \operatorname{gr}(\rho_1)^{-1} t`
  ({forward}`TauCeti.StrandsAlgebra.torusBoundedRho₁₂Grading`);
* the chain $`\operatorname{torusChainTypeD}(n)`, whose arrows form one loop through $`x, \gamma_0`
  and $`x, \gamma_n, \ldots, \gamma_0`, is graded with $`x` in a degree $`t` fixed by
  $`\operatorname{gr}(\rho_3) (\lambda \operatorname{gr}(\rho_{23}))^n \operatorname{gr}(\rho_1)^{-1}`,
  and $`\gamma_l` in degree
  $`(\lambda \operatorname{gr}(\rho_{23}))^l \lambda^{-1} \operatorname{gr}(\rho_1)^{-1} t`
  ({forward}`TauCeti.StrandsAlgebra.torusChainGrading`).

The type $`A` modules of solid tori are modules of three points
({name}`TauCeti.StrandsAlgebra.isGraded_threePointTypeA`):
{forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₂Rho₁TypeA` is graded with its generator in
any degree $`s_0` fixed by $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`, and
{forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₃Rho₂TypeA` with
$`\lambda \operatorname{gr}(\rho_3) \operatorname{gr}(\rho_2)`. By
{name}`TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart` the box tensor products are
then graded by the balanced product $`S \times_G T` of the grading sets, with differential of degree
$`\lambda^{-1}`, and the generator $`x` of the type $`D` structure, standing for $`1 \otimes x`, has
degree $`[\![s_0, \operatorname{gr}(x)]\!]`
({name}`TauCeti.single_mem_boxGradedPart_concentratedGradedPart`). The powers of $`\lambda` act on
$`S \times_G T`; the orbits play the role of the $`\operatorname{Spin}^c` structures of the closed
manifold, and within an orbit the exponent of $`\lambda` is the relative Maslov grading. With the
canonical grading sets, the cosets of the cyclic subgroups above with the coset of $`1` as base
point:

* *$`S^1 \times S^2`.* In the pairing of
  {forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₂Rho₁TypeA` with the bounded model of
  $`\delta^1 x = \rho_{12} \otimes x`, whose homology is free on $`y_1` and $`y_2`, the degree of
  $`y_2` is $`\lambda^{-1}` times that of $`y_1`, and $`\lambda^k` fixes the degree of $`y_1` only
  for $`k = 0` ({forward}`TauCeti.StrandsAlgebra.zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff`). So
  the two generators lie in the same orbit, at relative Maslov grading exactly $`1`, as for
  $`\widehat{HF}(S^1 \times S^2)`.
* *$`L(n + 1, 1)`.* In the pairing of
  {forward_lean (ns := TauCeti.StrandsAlgebra)}`torusRho₂Rho₁TypeA` with
  $`\operatorname{torusChainTypeD}(n)`, whose homology is free on $`\gamma_0, \ldots, \gamma_n`, no
  power of $`\lambda` carries the degree of $`\gamma_l` to that of $`\gamma_l'` for $`l \ne l'`
  ({forward}`TauCeti.StrandsAlgebra.eq_of_zpow_smul_mk_torusChainGrading_eq`): the $`n + 1`
  generators lie in $`n + 1` distinct orbits, as the generators of $`\widehat{HF}(L(n + 1, 1))` lie
  in its $`n + 1` $`\operatorname{Spin}^c` structures.

Both computations take boundaries in $`G`: the boundary of an element of a coset of the cyclic
subgroup is a multiple of the boundary of its generator, and for $`S^1 \times S^2` the Maslov
components of
$`\operatorname{gr}(\rho_1) \operatorname{gr}(\rho_{12}) \operatorname{gr}(\rho_1)^{-1} = \lambda \operatorname{gr}(\rho_{12})`
and $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1) = \operatorname{gr}(\rho_{12})`
finish the argument. These are computations with the algebraic modules and structures: identifying
their gradings with the $`\operatorname{Spin}^c` structures and Maslov gradings of the Floer
homology of the glued manifolds is not part of this file.

## Main definitions

* {forward}`TauCeti.StrandsAlgebra.torusBoundedRho₁₂Grading`: the grading of the bounded model of
  $`\delta^1 x = \rho_{12} \otimes x`.
* {forward}`TauCeti.StrandsAlgebra.torusChainGrading`: the grading of the chain
  $`\operatorname{torusChainTypeD}(n)`.

## Main results

* {forward}`TauCeti.StrandsAlgebra.oneStrandChord_mem_iSup`,
  {forward}`TauCeti.StrandsAlgebra.smul_oneStrandChord_mem_iSup`: a chord, or a multiple of it, is a
  coefficient of degree $`\lambda^{-1}` between generators whose degrees it relates.
* {forward}`TauCeti.StrandsAlgebra.coeff_torusRho₁₂TypeD_mem_homogeneousMatrices`,
  {forward}`TauCeti.StrandsAlgebra.coeff_torusRho₂₃TypeD_mem_homogeneousMatrices`,
  {forward}`TauCeti.StrandsAlgebra.coeff_torusBoundedRho₁₂TypeD_mem_homogeneousMatrices`,
  {forward}`TauCeti.StrandsAlgebra.coeff_torusChainTypeD_mem_homogeneousMatrices`: the gradings of
  the type $`D` structures.
* {forward}`TauCeti.StrandsAlgebra.isGraded_torusRho₂Rho₁TypeA`,
  {forward}`TauCeti.StrandsAlgebra.isGraded_torusRho₃Rho₂TypeA`: the gradings of the solid-torus
  type $`A` modules.
* {forward}`TauCeti.StrandsAlgebra.zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff`: the generators of
  the pairing for $`S^1 \times S^2` have relative Maslov grading $`1`.
* {forward}`TauCeti.StrandsAlgebra.eq_of_zpow_smul_mk_torusChainGrading_eq`: the generators of the
  pairing for $`L(n + 1, 1)` lie in $`n + 1` distinct orbits of $`\lambda`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by $`G`-sets and of the box tensor product), §3.3 (the grading of the algebra) and
  §11.2 (the gradings of the solid-torus modules, by cosets of cyclic subgroups).
-/

public section

noncomputable section

namespace TauCeti

/-- The form $`L` on the boundaries of the points $`0, 1, 2, 3`, written out. -/
theorem StrandGradingGroup.linking_fin_four (δ δ' : Fin 4 → ℤ) :
    linking δ δ' = -((δ 0 : ℚ) * δ' 0 / 2) - δ 1 * (δ' 0 + δ' 1 / 2) -
      δ 2 * (δ' 0 + δ' 1 + δ' 2 / 2) - δ 3 * (δ' 0 + δ' 1 + δ' 2 + δ' 3 / 2) := by
  simp [linking_apply, pointMultiplicity_apply, Fin.sum_univ_four, Finset.sum_filter]
  ring

namespace StrandsAlgebra

open StrandDiagram StrandGradingGroup PointedMatchedCircle

variable {T : Type*} [MulAction (StrandGradingGroup (Fin 4)) T]

/-! ### Gradings of the type $`D` structures -/

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- A chord of grading $`g` with $`g \cdot t' = \lambda^{-1} \cdot t` is a coefficient of degree
$`\lambda^{-1}` from a generator of degree {lean}`t` to one of degree {lean}`t'`. -/
theorem oneStrandChord_mem_iSup {u v : Fin 4} (h : u < v) {t t' : T}
    (ht : (single u v h.le).grading • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t) :
    oneStrandChord R genusOne.pair h ∈
      ⨆ g : {g : StrandGradingGroup (Fin 4) //
          g • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t},
        matchedSummandGradedPart R genusOne.pair 1 g.val :=
  Submodule.mem_iSup_of_mem ⟨_, ht⟩ (oneStrandChord_mem_matchedSummandGradedPart _ h)

/-- A multiple $`c \cdot \rho_{uv}` of a chord is a coefficient of degree $`\lambda^{-1}` from a
generator of degree {lean}`t` to one of degree {lean}`t'` when
$`\operatorname{gr}(\rho_{uv}) \cdot t' = \lambda^{-1} \cdot t` holds as soon as $`c \ne 0`. -/
theorem smul_oneStrandChord_mem_iSup {u v : Fin 4} (h : u < v) {t t' : T} (c : R)
    (ht : c ≠ 0 →
      (single u v h.le).grading • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t) :
    c • oneStrandChord R genusOne.pair h ∈
      ⨆ g : {g : StrandGradingGroup (Fin 4) //
          g • t' = (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t},
        matchedSummandGradedPart R genusOne.pair 1 g.val := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ c (oneStrandChord_mem_iSup R h (ht hc))

end CommSemiring

variable (R : Type*) [CommRing R]

/-- A one-generator type {lean}`D` structure whose arrow is labelled by the chord $`\rho_{uv}` is
graded with its generator in any degree {lean}`t` fixed by $`\lambda \operatorname{gr}(\rho_{uv})`.
-/
private theorem coeff_mem_homogeneousMatrices_of_eq_oneStrandChord
    {D : Matrix Unit Unit (matchedSummand R genusOne.pair 1)} {u v : Fin 4} (h : u < v)
    (hD : ∀ x y, D x y = oneStrandChord R genusOne.pair h) {t : T}
    (ht : (lambda * (single u v h.le).grading) • t = t) :
    D ∈ homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
      lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rw [hD]
  refine oneStrandChord_mem_iSup R _ ?_
  conv_rhs => rw [← ht]
  rw [smul_smul, inv_mul_cancel_left]

/-- *The grading of $`\delta^1 x = \rho_{12} \otimes x`*: it is graded with its generator in any
degree {lean}`t` fixed by $`\lambda \operatorname{gr}(\rho_{12})`. -/
theorem coeff_torusRho₁₂TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (0 : Fin 4) 2 (by decide)).grading) • t = t) :
    (torusRho₁₂TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
        lambda⁻¹ :=
  coeff_mem_homogeneousMatrices_of_eq_oneStrandChord R _ (torusRho₁₂TypeD_coeff R) ht

/-- *The grading of $`\delta^1 y = \rho_{23} \otimes y`*: it is graded with its generator in any
degree {lean}`t` fixed by $`\lambda \operatorname{gr}(\rho_{23})`. -/
theorem coeff_torusRho₂₃TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (1 : Fin 4) 3 (by decide)).grading) • t = t) :
    (torusRho₂₃TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1) (fun _ ↦ t) (fun _ ↦ t)
        lambda⁻¹ :=
  coeff_mem_homogeneousMatrices_of_eq_oneStrandChord R _ (torusRho₂₃TypeD_coeff R) ht

/-- The grading of the bounded model of $`\delta^1 x = \rho_{12} \otimes x`, with generators
$`y_1, x, y_2`: $`x` in degree {lean}`t`, $`y_1` in degree $`gr(\rho_1)^{-1} t` and $`y_2` in degree
$`\lambda^{-1} \operatorname{gr}(\rho_1)^{-1} t`. -/
def torusBoundedRho₁₂Grading (t : T) : Fin 3 → T :=
  ![(single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t, t,
    (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t]

@[simp]
theorem torusBoundedRho₁₂Grading_zero (t : T) :
    torusBoundedRho₁₂Grading t 0 = (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t :=
  (rfl)

@[simp]
theorem torusBoundedRho₁₂Grading_one (t : T) : torusBoundedRho₁₂Grading t 1 = t :=
  (rfl)

@[simp]
theorem torusBoundedRho₁₂Grading_two (t : T) :
    torusBoundedRho₁₂Grading t 2 =
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t :=
  (rfl)

/-- *The grading of the bounded model* of $`\delta^1 x = \rho_{12} \otimes x`: when
$`\lambda \operatorname{gr}(\rho_{12})` fixes {lean}`t`, it is graded by
{name}`TauCeti.StrandsAlgebra.torusBoundedRho₁₂Grading` applied to {lean}`t`, as
$`\delta^1 x = \rho_{12} \otimes x` is graded with {lean}`x` in degree {lean}`t`. -/
theorem coeff_torusBoundedRho₁₂TypeD_mem_homogeneousMatrices {t : T}
    (ht : (lambda * (single (0 : Fin 4) 2 (by decide)).grading) • t = t) :
    (torusBoundedRho₁₂TypeD R).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
        (torusBoundedRho₁₂Grading t) (torusBoundedRho₁₂Grading t) lambda⁻¹ := by
  -- The arrow `y₁ → x` labelled `ρ₂`: `λ gr(ρ₁) gr(ρ₂)` fixes `t`.
  have h₂ : (single (1 : Fin 4) 2 (by decide)).grading • t =
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t
      := by
    conv_rhs => rw [← ht]
    rw [grading_single_eq_mul (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2),
      mul_smul, mul_smul, ← smul_lambda_inv_smul_comm, inv_smul_smul, inv_smul_smul]
  -- The arrow `x → y₂` labelled `ρ₁`.
  have h₁ : (single (0 : Fin 4) 1 (by decide)).grading •
      (lambda⁻¹ : StrandGradingGroup (Fin 4)) • (single (0 : Fin 4) 1 (by decide)).grading⁻¹ • t =
        (lambda⁻¹ : StrandGradingGroup (Fin 4)) • t := by
    rw [smul_lambda_inv_smul_comm, smul_inv_smul]
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;>
    simp only [torusBoundedRho₁₂TypeD_coeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals try exact zero_mem _
  · exact oneStrandChord_mem_iSup R _ h₂
  · -- The arrow `y₁ → y₂` labelled `ι₁`, of grading `1`.
    exact Submodule.mem_iSup_of_mem ⟨1, one_smul _ _⟩
      (oneStrandIdem_mem_matchedSummandGradedPart _ _)
  · exact oneStrandChord_mem_iSup R _ h₁

/-- The grading of the chain $`\operatorname{torusChainTypeD}(n)`: $`x` in degree {lean}`t`, and
$`\gamma_l` in degree
$`(\lambda \operatorname{gr}(\rho_{23}))^l \lambda^{-1} \operatorname{gr}(\rho_1)^{-1} t`. -/
def torusChainGrading (n : ℕ) (t : T) : Option (Fin (n + 1)) → T
  | none => t
  | some l => ((lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ (l : ℕ) *
      (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹)) • t

@[simp]
theorem torusChainGrading_none (n : ℕ) (t : T) : torusChainGrading n t none = t :=
  (rfl)

@[simp]
theorem torusChainGrading_some (n : ℕ) (t : T) (l : Fin (n + 1)) :
    torusChainGrading n t (some l) =
      ((lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ (l : ℕ) *
        (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹)) • t :=
  (rfl)

/-- *The grading of the chain* $`\operatorname{torusChainTypeD}(n)`: when
$`\operatorname{gr}(\rho_3) (\lambda \operatorname{gr}(\rho_{23}))^n \operatorname{gr}(\rho_1)^{-1}`
fixes {lean}`t`, it is graded by {name}`TauCeti.StrandsAlgebra.torusChainGrading` applied to
{lean}`n` and {lean}`t`. The condition closes the loop of arrows
$`x \to \gamma_n \to \cdots \to \gamma_0` and $`x \to \gamma_0`.
-/
theorem coeff_torusChainTypeD_mem_homogeneousMatrices (n : ℕ) {t : T}
    (ht : ((single (2 : Fin 4) 3 (by decide)).grading *
      (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
        (single (0 : Fin 4) 1 (by decide)).grading⁻¹) • t = t) :
    (torusChainTypeD R n).coeff ∈
      homogeneousMatrices (matchedSummandGradedPart R genusOne.pair 1)
        (torusChainGrading n t) (torusChainGrading n t) lambda⁻¹ := by
  refine mem_homogeneousMatrices_iff.2 fun x y ↦ ?_
  rcases x with _ | l <;> rcases y with _ | l'
  · rw [torusChainTypeD_coeff_none_right]
    exact zero_mem _
  · rw [torusChainTypeD_coeff_none_some]
    refine add_mem ?_ ?_ <;> split_ifs with hl
    · -- The arrow `x → γ₀` labelled `ρ₁`.
      refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_none, hl, Fin.val_zero, pow_zero, one_mul,
        mul_smul, smul_lambda_inv_smul_comm, smul_inv_smul]
    · exact zero_mem _
    · -- The arrow `x → γₙ` labelled `ρ₃`, which closes the loop.
      refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_none, hl, Fin.val_last]
      conv_rhs => rw [← ht]
      rw [mul_smul, mul_smul, smul_lambda_inv_smul_comm, smul_lambda_inv_smul_comm, mul_smul,
        mul_smul]
    · exact zero_mem _
  · rw [torusChainTypeD_coeff_none_right]
    exact zero_mem _
  · -- The arrow `γₗ'₊₁ → γₗ'` labelled `ρ₂₃`.
    rw [torusChainTypeD_coeff_some_some]
    split_ifs with hl
    · refine oneStrandChord_mem_iSup R _ ?_
      rw [torusChainGrading_some, torusChainGrading_some, hl, pow_succ', smul_smul, smul_smul,
        mul_assoc, mul_assoc, inv_mul_cancel_left]
    · exact zero_mem _

/-! ### Gradings of the solid-torus type $`A` modules -/

variable {R} [CharP R 2] {S : Type*} [MulAction (StrandGradingGroup (Fin 4)) S]

/-- *The grading of the solid-torus module* with
$`m_{n+3}(x, \rho_2, \rho_{12}, \ldots, \rho_{12}, \rho_1) = x`: it is graded with its generator in
any degree {lean}`s₀` fixed by $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`. -/
theorem isGraded_torusRho₂Rho₁TypeA {s₀ : S}
    (hs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀) :
    (torusRho₂Rho₁TypeA R).IsGraded (matchedSummandGradedPart R genusOne.pair 1)
      (concentratedGradedPart R s₀) lambda⁻¹ := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  exact isGraded_threePointTypeA hs₀

/-- *The grading of the solid-torus module* with
$`m_{n+3}(x, \rho_3, \rho_{23}, \ldots, \rho_{23}, \rho_2) = x`: it is graded with its generator in
any degree {lean}`s₀` fixed by $`\lambda \operatorname{gr}(\rho_3) \operatorname{gr}(\rho_2)`. -/
theorem isGraded_torusRho₃Rho₂TypeA {s₀ : S}
    (hs₀ : (lambda * (single (2 : Fin 4) 3 (by decide)).grading *
      (single (1 : Fin 4) 2 (by decide)).grading) • s₀ = s₀) :
    (torusRho₃Rho₂TypeA R).IsGraded (matchedSummandGradedPart R genusOne.pair 1)
      (concentratedGradedPart R s₀) lambda⁻¹ := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA]
  exact isGraded_threePointTypeA hs₀

/-- The powers of $`c = \lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`, the element
whose fixed points grade the solid-torus module {name}`torusRho₂Rho₁TypeA`: $`c^j` has Maslov
component $`-j / 2` and boundary $`j([2] - [0])`. -/
theorem lambda_mul_grading_one_two_mul_grading_zero_one_zpow (j : ℤ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) ^ j =
        StrandGradingGroup.mk (-j / 2) (j • (Pi.single 2 1 - Pi.single 0 1)) := by
  rw [grading_single (by decide), grading_single (by decide)]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp

/-! ### The gradings of the pairings -/

/-- *The pairing for $`S^1 \times S^2` has relative Maslov grading $`1`.* Grade
{name}`torusRho₂Rho₁TypeA` by a set {lean}`S` and the bounded model of
$`\delta^1 x = \rho_{12} \otimes x` by a set {lean}`T` in which the stabilizers of the degrees
{lean}`s₀` and {lean}`t` lie in the subgroups generated by
$`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` and by
$`\lambda \operatorname{gr}(\rho_{12})`, as for the canonical grading sets of cosets of these
subgroups. The generators $`y_1` and $`y_2` of the homology of the pairing have degrees
$`[\![s_0, \operatorname{gr}(y_1)]\!]` and $`\lambda^{-1} [\![s_0, \operatorname{gr}(y_1)]\!]`; this
theorem says that $`\lambda^k` fixes the degree of $`y_1` only for $`k = 0`, so their relative
Maslov grading is exactly $`1`.
-/
theorem zpow_smul_mk_torusBoundedRho₁₂Grading_eq_iff {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (lambda * (single (0 : Fin 4) 2 (by decide)).grading)) (k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusBoundedRho₁₂Grading t 0) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusBoundedRho₁₂Grading t 0) ↔
        k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero, one_smul]⟩
  rw [torusBoundedRho₁₂Grading_zero] at h
  -- Some `ρ₁ λ⁻ᵏ (λ gr(ρ₂) ρ₁)ᵐ ρ₁⁻¹`, which fixes `t`, is a power `(λ ρ₁₂)ʲ`.
  obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
  rw [inv_inv, Subgroup.coe_zpow] at hj
  set ρ₁ := (single (0 : Fin 4) 1 (by decide)).grading
  set ρ₁₂ := (single (0 : Fin 4) 2 (by decide)).grading
  -- Since `λ gr(ρ₂) gr(ρ₁) = ρ₁₂` and `ρ₁ ρ₁₂ ρ₁⁻¹ = λ ρ₁₂`, this reads `(λ ρ₁₂)ʲ = λ⁻ᵏ (λ ρ₁₂)ᵐ`.
  have hconj : ρ₁ * ρ₁₂ * ρ₁⁻¹ = lambda * ρ₁₂ := by
    rw [grading_single_mul_grading_single_eq_lambda_mul (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2), mul_inv_cancel_right]
  rw [lambda_mul_grading_single_mul_grading_single (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2),
    (((commute_lambda ρ₁).zpow_left k).inv_left.symm).left_comm, ← mul_assoc ρ₁, ← conj_zpow,
    hconj] at hj
  have key : (lambda ^ k)⁻¹ = (lambda * ρ₁₂) ^ (j - m) := by
    rw [zpow_sub, hj, mul_inv_cancel_right]
  -- The boundaries at `2` give `j = m`, and then the Maslov components give `k = 0`.
  have hb : 0 = j - m := by
    simpa [ρ₁₂, grading_single] using congrArg (fun g ↦ g.boundary 2) key
  rw [← hb, zpow_zero, inv_eq_one, lambda_zpow] at key
  have hk : (k : ℚ) = 0 := by simpa using congrArg StrandGradingGroup.maslov key
  exact_mod_cast hk

/-- *The pairing for $`L(n + 1, 1)` separates its generators into $`n + 1` orbits.* Grade
{name}`torusRho₂Rho₁TypeA` by a set {lean}`S` and the chain $`\operatorname{torusChainTypeD}(n)` by
a set {lean}`T` in which the stabilizers of the degrees {lean}`s₀` and {lean}`t` lie in the
subgroups generated by $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` and by
$`\operatorname{gr}(\rho_3) (\lambda \operatorname{gr}(\rho_{23}))^n \operatorname{gr}(\rho_1)^{-1}`,
as for the canonical grading sets of cosets of these subgroups. If a power of $`\lambda` carries the
degree $`[\![s_0, \operatorname{gr}(\gamma_l)]\!]` of the generator $`\gamma_l` of the homology of
the pairing to the degree of $`\gamma_l'`, then $`l = l'`.
-/
theorem eq_of_zpow_smul_mk_torusChainGrading_eq {n : ℕ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers ((single (2 : Fin 4) 3 (by decide)).grading *
        (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ n *
          (single (0 : Fin 4) 1 (by decide)).grading⁻¹))
    {l l' : Fin (n + 1)} {k : ℤ}
    (h : (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusChainGrading n t (some l)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (torusChainGrading n t (some l'))) :
    l = l' := by
  rw [torusChainGrading_some, torusChainGrading_some] at h
  set c := lambda * (single (1 : Fin 4) 2 (by decide)).grading *
    (single (0 : Fin 4) 1 (by decide)).grading
  set X : ℕ → StrandGradingGroup (Fin 4) := fun l ↦
    (lambda * (single (1 : Fin 4) 3 (by decide)).grading) ^ l *
      (lambda⁻¹ * (single (0 : Fin 4) 1 (by decide)).grading⁻¹) with hX
  -- Some `X l⁻¹ λ⁻ᵏ cᵐ X l'`, which fixes `t`, is a power of the generator of the stabilizer.
  -- Comparing the coefficients of `3` in the boundaries gives `l' - l = j (n + 1)`.
  obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
  rw [Subgroup.coe_zpow] at hj
  have hb : j * (1 + n) = -((l : ℕ) : ℤ) + (l' : ℕ) := by
    simpa [hX, c, grading_single] using congrArg (fun g ↦ g.boundary 3) hj
  have hl := l.isLt
  have hl' := l'.isLt
  obtain rfl : j = 0 := by
    rcases lt_trichotomy j 0 with hj | hj | hj
    · nlinarith
    · exact hj
    · nlinarith
  exact Fin.ext (by omega)

end StrandsAlgebra

end TauCeti
