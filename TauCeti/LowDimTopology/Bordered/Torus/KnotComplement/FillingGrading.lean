/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Grading
public import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Maslov
import TauCeti.LowDimTopology.Bordered.Torus.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of the solid-torus fillings of knot complements

Filling the complement of a knot with a solid torus pairs the type $`D` structure
{name}`TauCeti.SimplifiedKnotComplex.typeD` of the complement with framing $`n` with one of the
solid-torus modules of {module}`TauCeti.LowDimTopology.Bordered.Torus.TypeA`
({module}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Pairing`). When the module is graded
by a set $`S` with its generator in degree $`s_0`, and the type $`D` structure by the degrees
{name}`TauCeti.SimplifiedKnotComplex.Grading.typeDGrading` $`n`, $`t` in a set $`T`, the box tensor
product is graded by the balanced product $`S \times_G T` of the grading group
{forward_lean (ns := TauCeti.SimplifiedKnotComplex.Grading)}`G = StrandGradingGroup (Fin 4)`, and
the generator $`x \otimes y` has degree $`[s_0, \operatorname{gr}(y)]`
({name}`TauCeti.single_mem_boxGradedPart_concentratedGradedPart`). The powers of the central element
$`\lambda` act on $`S \times_G T`: their orbits play the role of the $`\operatorname{Spin}^c`
structures of the filled manifold, and within an orbit the exponent of $`\lambda` is the relative
Maslov grading. This file reads both off for the two fillings, with grading sets in which the
stabilizers of $`s_0` and $`t` lie in the cyclic subgroups whose generators fix them, as for the
canonical sets of cosets of these subgroups.

*The meridional filling.* The module $`M_{\infty}` =
{name}`TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA` is graded by the fixed points of
$`\lambda \operatorname{gr}(\rho_3) \operatorname{gr}(\rho_2) = \operatorname{gr}(\rho_{23})`. By
{forward}`TauCeti.SimplifiedKnotComplex.lambda_mul_grading_two_three_mul_grading_one_two_eq_generatorGrading`
this is the grading element of the knot complex of gradings $`(-2, -1)`. The generators of
$`M_{\infty} \boxtimes N` are the elements $`\xi a` of the knot complex, and the degrees of $`\xi a`
and $`\xi b` differ by $`\lambda^k` exactly when $`k = (M - 2A)(\xi b) - (M - 2A)(\xi a)`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inl_eq_iff`). So
all generators lie in one orbit, as $`S^3` has one $`\operatorname{Spin}^c` structure, and the
relative Maslov grading is $`M - 2A`, which the horizontal arrows, the differential of
$`M_{\infty} \boxtimes N`, lower by one.

*The surgery filling.* The module {forward_lean}`M₀ = TauCeti.StrandsAlgebra.torusRho₂Rho₁TypeA` is
graded by the fixed points of $`c = \lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`,
and the generators of $`M_0 \boxtimes N` are the generators of the chains. Each has a *label* $`r`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.chainLabel`), an Alexander grading read along its
chain, and a *Maslov shift* $`\mu` ({forward}`TauCeti.SimplifiedKnotComplex.Grading.chainMaslov`),
such that its degree is $`\lambda^\mu` times the class of
$`(s_0, \operatorname{chainGrading}(r) \cdot t)`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.mk_typeDGrading_inr`), where
$`\operatorname{chainGrading}(r) = (\lambda \operatorname{gr}(\rho_{23}))^{-r} (\lambda \operatorname{gr}(\rho_{123}))^{-1}`
({forward}`TauCeti.SimplifiedKnotComplex.chainGrading`). The labels are periodic modulo the framing:

$`\operatorname{chainGrading}(r + j n) = \lambda^{2 j (r + 1) + n j (j - 1)} c^j \operatorname{chainGrading}(r) P_n^j`

({forward}`TauCeti.SimplifiedKnotComplex.chainGrading_add_mul`), where $`P_n` is the framing
element, and the classes of $`(s_0, \operatorname{chainGrading}(r) \cdot t)` are related by powers
of $`\lambda` only in this way
({forward}`TauCeti.SimplifiedKnotComplex.lambda_zpow_smul_mk_chainGrading_eq_iff`): the boundaries
at the points $`1` and $`0` of an element relating them recover $`j` and the exponent of $`c`, and
its Maslov component then fixes the exponent of $`\lambda`. Consequently:

* the degrees of two chain generators lie in the same orbit exactly when their labels are congruent
  modulo $`n`
  ({forward}`TauCeti.SimplifiedKnotComplex.Grading.exists_lambda_zpow_smul_mk_typeDGrading_inr_eq_iff`),
  as the $`\operatorname{Spin}^c` structures of the surgery $`S^3_n(K)` are indexed by
  $`\mathbb{Z} / n`;
* the exponent of $`\lambda` between two degrees in one orbit is given by
  {forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff`. For
  $`n \ne 0` and two generators with the same label it is the difference of their Maslov shifts
  ({forward (full := TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff_of_chainLabel_eq)}`Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff_of_chainLabel_eq`,
  in the same namespace). At the framing $`0` the labels are not reduced, and $`\lambda^k` fixes the
  degree of a generator of label $`r` exactly when $`2 (r + 1)` divides $`k`: for $`r \ne -1` the
  relative Maslov grading is only defined modulo $`2 (r + 1)`, as for a nontorsion
  $`\operatorname{Spin}^c` structure.

For the unknot with framing $`-(p + 1)` the generators are those of the unstable chain, with the
$`p + 1` labels $`-1, \ldots, -(p + 1)`, which recovers the $`p + 1` orbits of the solid-torus
pairing for $`L(p + 1, 1)` ({name}`TauCeti.StrandsAlgebra.eq_of_zpow_smul_mk_torusChainGrading_eq`).
These are computations with the algebraic modules and structures: identifying the orbits of
$`\lambda` with the $`\operatorname{Spin}^c` structures and the exponents with the Maslov gradings
of the Floer homology of the filled manifolds is not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex.chainGrading`: the grading element of a chain label.
* {forward}`TauCeti.SimplifiedKnotComplex.Grading.chainLabel`: the label of a chain generator.
* {forward}`TauCeti.SimplifiedKnotComplex.Grading.chainMaslov`: the Maslov shift of a chain
  generator.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inl_eq_iff`: the
  meridional filling has one orbit, with relative Maslov grading $`M - 2A`.
* {forward}`TauCeti.SimplifiedKnotComplex.chainGrading_add_mul`: periodicity of the chain labels.
* {forward}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff`,
  {forward}`TauCeti.SimplifiedKnotComplex.Grading.exists_lambda_zpow_smul_mk_typeDGrading_inr_eq_iff`,
  and its corollary for equal labels,
  {forward (full := TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff_of_chainLabel_eq)}`Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff_of_chainLabel_eq`
  in the same namespace: the orbits and relative Maslov gradings of the surgery filling.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by $`G`-sets and of the box tensor product), §11.2 (the gradings of the solid-torus
  modules), Chapter 11 and Appendix A, Theorem A.11 (the type $`D` structures of knot
  complements).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra StrandDiagram StrandGradingGroup

namespace SimplifiedKnotComplex

/-! ### Grading elements -/

/-- $`\lambda \operatorname{gr}(\rho_3) \operatorname{gr}(\rho_2) = \operatorname{gr}(\rho_{23})` is
the grading element of gradings $`(-2, -1)`. -/
theorem lambda_mul_grading_two_three_mul_grading_one_two_eq_generatorGrading :
    (lambda : StrandGradingGroup (Fin 4)) * (single (2 : Fin 4) 3 (by decide)).grading *
      (single (1 : Fin 4) 2 (by decide)).grading = generatorGrading (-2) (-1) := by
  rw [lambda_mul_grading_single_mul_grading_single (by decide) (by decide),
    grading_single (by decide)]
  ext i
  · simp
    norm_num
  · fin_cases i <;> simp

/-! ### The surgery grading elements -/

/-- *The grading element of the chain label* {lean}`r`: the element of Maslov component $`-1/2 - r`
and boundary $`r([1] - [3]) + [0] - [3]`, which is
$`(\lambda \operatorname{gr}(\rho_{23}))^{-r} (\lambda \operatorname{gr}(\rho_{123}))^{-1}`
({forward}`chainGrading_eq_generatorGrading_mul`). Up to powers of $`\lambda` and of
$`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`, every generator of a chain of the
type $`D` structure of a knot complement has degree $`\operatorname{chainGrading}(r) \cdot t` for an
integer {lean}`r`, its label. -/
def chainGrading (r : ℤ) : StrandGradingGroup (Fin 4) :=
  StrandGradingGroup.mk (-1 / 2 - r) (r • (Pi.single 1 1 - Pi.single 3 1) + Pi.single 0 1 -
    Pi.single 3 1)

@[simp]
theorem chainGrading_maslov (r : ℤ) : (chainGrading r).maslov = -1 / 2 - r := by
  simp [chainGrading]

@[simp]
theorem chainGrading_boundary (r : ℤ) :
    (chainGrading r).boundary =
      r • (Pi.single 1 1 - Pi.single 3 1) + Pi.single 0 1 - Pi.single 3 1 := by
  simp [chainGrading]

/-- The grading element of the label {lean}`r` is
$`(\lambda \operatorname{gr}(\rho_{23}))^{-r} (\lambda \operatorname{gr}(\rho_{123}))^{-1}`, written
with the grading element $`\operatorname{gr}(r, r) = (\lambda \operatorname{gr}(\rho_{23}))^{-r}` of
the knot complex. -/
theorem chainGrading_eq_generatorGrading_mul (r : ℤ) :
    chainGrading r = generatorGrading r r *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹ := by
  rw [grading_single (by decide)]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp
    ring

/-- *Periodicity of the chain labels.* Shifting the label by $`j n` multiplies the grading element
by $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` to the power {lean}`j` on the left
and by the framing element $`P_n` to the power {lean}`j` on the right, up to $`\lambda` to the power
$`2 j (r + 1) + n j (j - 1)`. -/
theorem chainGrading_add_mul (r n j : ℤ) :
    chainGrading (r + j * n) = lambda ^ (2 * j * (r + 1) + n * j * (j - 1)) *
      ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 2 (by decide)).grading *
        (single (0 : Fin 4) 1 (by decide)).grading) ^ j * chainGrading r *
          framingGrading n ^ j := by
  rw [lambda_mul_grading_one_two_mul_grading_zero_one_zpow, framingGrading_zpow, lambda_zpow_mul]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp
    ring

variable {S T : Type*} [MulAction (StrandGradingGroup (Fin 4)) S]
  [MulAction (StrandGradingGroup (Fin 4)) T]

/-- *The chain labels classify the orbits.* Let the stabilizers of {lean}`s₀` and {lean}`t` lie in
the subgroups generated by $`c = \lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` and by
the framing element $`P_n`, and let $`c` fix {lean}`s₀` and $`P_n` fix {lean}`t`. Then $`\lambda^k`
carries the class of {lean}`(s₀, chainGrading r • t)` to that of {lean}`(s₀, chainGrading r' • t)`
exactly when $`r' = r + j n` and $`k = 2 j (r + 1) + n j (j - 1)` for some integer $`j`. -/
theorem lambda_zpow_smul_mk_chainGrading_eq_iff {n : ℤ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (hcs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀)
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n))
    (hPt : framingGrading n • t = t) (r r' k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (chainGrading r • t) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (chainGrading r' • t) ↔
        ∃ j : ℤ, r' = r + j * n ∧ k = 2 * j * (r + 1) + n * j * (j - 1) := by
  set c := (lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 2 (by decide)).grading *
    (single (0 : Fin 4) 1 (by decide)).grading
  constructor
  · intro h
    -- Some `chainGrading r⁻¹ λ⁻ᵏ cᵐ chainGrading r'` is a power `P_nʲ`; its boundaries at `1` and
    -- `0` give `r' = r + j n` and `m = -j`, and its Maslov component then gives `k`.
    obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
    rw [Subgroup.coe_zpow, framingGrading_zpow,
      lambda_mul_grading_one_two_mul_grading_zero_one_zpow, ← zpow_neg, lambda_zpow_mul] at hj
    have h1 : j * n = -r + r' := by
      simpa using congrFun (congrArg StrandGradingGroup.boundary hj) 1
    have h0 : j = -m := by
      simpa using congrFun (congrArg StrandGradingGroup.boundary hj) 0
    obtain rfl : m = -j := by omega
    obtain rfl : r' = r + j * n := by linarith
    refine ⟨j, rfl, ?_⟩
    have : (k : ℚ) = 2 * j * (r + 1) + n * j * (j - 1) := by
      have hM := congrArg StrandGradingGroup.maslov hj
      simp [linking_fin_four] at hM
      linear_combination hM
    exact_mod_cast this
  · rintro ⟨j, rfl, rfl⟩
    have hPjt : framingGrading n ^ j • t = t :=
      smul_eq_self_of_mem_zpowers (Subgroup.zpow_mem_zpowers _ j) hPt
    symm
    calc BalancedProduct.mk _ s₀ (chainGrading (r + j * n) • t)
        _ = BalancedProduct.mk _ s₀
            ((c ^ j * lambda ^ (2 * j * (r + 1) + n * j * (j - 1))) • chainGrading r • t) := by
          -- `P_nʲ` is absorbed by `t`, and `λ` is central.
          rw [chainGrading_add_mul, mul_smul, hPjt, ((commute_lambda (c ^ j)).zpow_left _).eq,
            smul_smul]
        _ = BalancedProduct.mk _ s₀
            (lambda ^ (2 * j * (r + 1) + n * j * (j - 1)) • chainGrading r • t) := by
          -- `cʲ` moves across to `s₀`, which absorbs it.
          rw [mul_smul, BalancedProduct.mk_zpow_smul_right_of_smul_eq hcs₀]
        _ = _ := by rw [BalancedProduct.center_smul_mk, Subgroup.coe_zpow]

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G]
  {C : SimplifiedKnotComplex R G V H} (𝔤 : C.Grading)

namespace Grading

/-! ### The filling with $`M_{\infty}` -/

/-- *The meridional filling has one orbit, graded by $`M - 2A`.* Grade {name}`torusRho₃Rho₂TypeA` by
a set {lean}`S` in which $`\lambda \operatorname{gr}(\rho_3) \operatorname{gr}(\rho_2)` fixes
{lean}`s₀` and the stabilizer of {lean}`s₀` lies in the subgroup it generates, and the type $`D`
structure of the knot complement by $`\operatorname{typeDGrading}(n, t)`, with the stabilizer of
{lean}`t` in the subgroup generated by the framing element. Then $`\lambda^k` carries the degree
$`[s_0, \operatorname{gr}(\xi a) \cdot t]` of the generator $`\xi a` of the box tensor product to
that of $`\xi b` exactly when {lean}`k` is the difference of the gradings $`M - 2A` of $`\xi b` and
$`\xi a`. -/
theorem lambda_zpow_smul_mk_typeDGrading_inl_eq_iff {n : ℤ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (2 : Fin 4) 3 (by decide)).grading * (single (1 : Fin 4) 2 (by decide)).grading))
    (hcs₀ : (lambda * (single (2 : Fin 4) 3 (by decide)).grading *
      (single (1 : Fin 4) 2 (by decide)).grading) • s₀ = s₀)
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n))
    (a b : G) (k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inl a)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inl b)) ↔
        k = (𝔤.maslov b - 2 * 𝔤.alexander b) - (𝔤.maslov a - 2 * 𝔤.alexander a) := by
  rw [typeDGrading_inl, typeDGrading_inl]
  rw [lambda_mul_grading_two_three_mul_grading_one_two_eq_generatorGrading] at hs₀ hcs₀
  constructor
  · intro h
    -- `gr(ξ a)⁻¹ λ⁻ᵏ gr(-2, -1)ᵐ gr(ξ b)` is a power of the framing element; it has no boundary at
    -- the point `0`, so it is trivial.
    obtain ⟨m, j, hj⟩ := BalancedProduct.exists_zpow_eq_of_center_smul_mk_eq hs₀ ht h
    simp only [Subgroup.coe_zpow, ← zpow_neg, generatorGrading_zpow, generatorGrading_mul,
      generatorGrading_inv, lambda_zpow_mul_generatorGrading] at hj
    have hj0 : j = 0 := by simpa using congrFun (congrArg StrandGradingGroup.boundary hj) 0
    rw [hj0, zpow_zero, ← generatorGrading_zero_zero, generatorGrading_inj] at hj
    omega
  · rintro rfl
    rw [BalancedProduct.center_smul_mk, Subgroup.coe_zpow, smul_smul,
      lambda_zpow_mul_generatorGrading]
    have : generatorGrading (𝔤.maslov a + ((𝔤.maslov b - 2 * 𝔤.alexander b) -
        (𝔤.maslov a - 2 * 𝔤.alexander a))) (𝔤.alexander a) =
        generatorGrading (-2) (-1) ^ (𝔤.alexander b - 𝔤.alexander a) *
          generatorGrading (𝔤.maslov b) (𝔤.alexander b) := by
      rw [generatorGrading_zpow, generatorGrading_mul]
      congr 1 <;> ring
    rw [this, mul_smul, BalancedProduct.mk_zpow_smul_right_of_smul_eq hcs₀]

/-! ### The filling with $`M_0` -/

/-- *The label* of a generator of a chain of the type $`D` structure with framing {lean}`n`:
$`A(\xi s) - k - 1` for the generator $`\kappa_k` of the chain of a vertical arrow out of $`\xi s`,
$`A(\eta s) + k` for the generator $`\lambda_k` of the chain of a horizontal arrow out of $`\eta s`,
and $`\tau - j - 1` below the framing $`2\tau`, $`\tau + j` from it on, for the generator $`\mu_j`
of the unstable chain. The degree of the generator is {name}`chainGrading` of its label, up to
powers of $`\lambda` and of $`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)`
({forward}`TauCeti.SimplifiedKnotComplex.Grading.mk_typeDGrading_inr`). -/
def chainLabel (n : ℤ) : C.ChainGen n → ℤ
  | .inl ⟨v, k⟩ => 𝔤.alexander (C.vertSource v) - k - 1
  | .inr (.inl ⟨h, k⟩) => 𝔤.horizAlexander (C.horizSource h) + k
  | .inr (.inr j) => if n < 2 * C.tau then C.tau - j - 1 else C.tau + j

@[simp]
theorem chainLabel_vertChain (n : ℤ) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.chainLabel n (.inl ⟨v, k⟩) = 𝔤.alexander (C.vertSource v) - k - 1 :=
  (rfl)

@[simp]
theorem chainLabel_horizChain (n : ℤ) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.chainLabel n (.inr (.inl ⟨h, k⟩)) = 𝔤.horizAlexander (C.horizSource h) + k :=
  (rfl)

theorem chainLabel_unstableChain_of_lt {n : ℤ} (hn : n < 2 * C.tau)
    (j : Fin (n - 2 * C.tau).natAbs) : 𝔤.chainLabel n (.inr (.inr j)) = C.tau - j - 1 := by
  simp [chainLabel, hn]

theorem chainLabel_unstableChain_of_le {n : ℤ} (hn : 2 * C.tau ≤ n)
    (j : Fin (n - 2 * C.tau).natAbs) : 𝔤.chainLabel n (.inr (.inr j)) = C.tau + j := by
  simp [chainLabel, not_lt.2 hn]

/-- *The Maslov shift* of a generator of a chain of the type $`D` structure with framing {lean}`n`:
the exponent of $`\lambda` relating its degree to {name}`chainGrading` of its label
({forward}`TauCeti.SimplifiedKnotComplex.Grading.mk_typeDGrading_inr`). It is $`M(\xi s) - 1` for
the chain of a vertical arrow out of $`\xi s`, $`M(\eta s) + 2k + 1` for the generator $`\lambda_k`
of the chain of a horizontal arrow out of $`\eta s`, and $`-1` below the framing $`2\tau`, $`0` from
it on, for the unstable chain. -/
def chainMaslov (n : ℤ) : C.ChainGen n → ℤ
  | .inl ⟨v, _⟩ => 𝔤.maslov (C.vertSource v) - 1
  | .inr (.inl ⟨h, k⟩) => 𝔤.horizMaslov (C.horizSource h) + 2 * k + 1
  | .inr (.inr _) => if n < 2 * C.tau then -1 else 0

@[simp]
theorem chainMaslov_vertChain (n : ℤ) (v : V) (k : Fin (C.vertLength v)) :
    𝔤.chainMaslov n (.inl ⟨v, k⟩) = 𝔤.maslov (C.vertSource v) - 1 :=
  (rfl)

@[simp]
theorem chainMaslov_horizChain (n : ℤ) (h : H) (k : Fin (C.horizLength h)) :
    𝔤.chainMaslov n (.inr (.inl ⟨h, k⟩)) = 𝔤.horizMaslov (C.horizSource h) + 2 * k + 1 :=
  (rfl)

theorem chainMaslov_unstableChain_of_lt {n : ℤ} (hn : n < 2 * C.tau)
    (j : Fin (n - 2 * C.tau).natAbs) : 𝔤.chainMaslov n (.inr (.inr j)) = -1 := by
  simp [chainMaslov, hn]

theorem chainMaslov_unstableChain_of_le {n : ℤ} (hn : 2 * C.tau ≤ n)
    (j : Fin (n - 2 * C.tau).natAbs) : 𝔤.chainMaslov n (.inr (.inr j)) = 0 := by
  simp [chainMaslov, not_lt.2 hn]

/-- The degree of the generator $`\lambda_k` of a horizontal chain out of an element of gradings
$`(M, A)`, in terms of the grading element of its label $`A + k`. -/
private theorem horizChain_grading_eq (M A : ℤ) (k : ℕ) :
    (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k)⁻¹ *
        (lambda * (single (2 : Fin 4) 3 (by decide)).grading)⁻¹ * generatorGrading M A =
      (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
        (single (0 : Fin 4) 1 (by decide)).grading) *
          (lambda ^ (M + 2 * k + 1) * chainGrading (A + k)) := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), grading_single (by decide), grading_single (by decide),
    lambda_zpow_mul]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp <;> ring

/-- The degree of the generator $`\kappa_k` of a vertical chain out of an element of gradings
$`(M, A)`, and of the generator $`\mu_k` of the unstable chain below the framing $`2\tau`, in terms
of the grading element of its label $`A - k - 1`. -/
private theorem vertChain_grading_eq (M A : ℤ) (k : ℕ) :
    ((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k *
        (lambda * (single (0 : Fin 4) 1 (by decide)).grading)⁻¹ * generatorGrading M A =
      lambda ^ (M - 1) * chainGrading (A - k - 1) := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide), lambda_zpow_mul]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp <;> ring

/-- The degree of the generator $`\mu_k` of the unstable chain from the framing $`2\tau` on, out of
an element of gradings $`(0, A)`, in terms of the grading element of its label $`A + k`. -/
private theorem unstableChain_grading_eq (A : ℤ) (k : ℕ) :
    (((lambda : StrandGradingGroup (Fin 4)) * (single (1 : Fin 4) 3 (by decide)).grading) ^ k)⁻¹ *
        (lambda * (single (0 : Fin 4) 3 (by decide)).grading)⁻¹ * generatorGrading 0 A =
      chainGrading (A + k) := by
  rw [← zpow_natCast, lambda_mul_grading_one_three_zpow_eq_generatorGrading,
    grading_single (by decide)]
  ext i
  · simp [linking_fin_four]
    ring
  · fin_cases i <;> simp <;> ring

/-- *The degrees of the chain generators.* When
$`\lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` fixes {lean}`s₀`, the class of
$`(s_0, gr x)` for a generator {lean}`x` of a chain is $`\lambda` to its Maslov shift times the
class of $`(s_0, \operatorname{chainGrading}(\operatorname{label}(x)) \cdot t)`. -/
theorem mk_typeDGrading_inr {s₀ : S}
    (hcs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀) (n : ℤ) (t : T)
    (x : C.ChainGen n) :
    BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr x)) =
      (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^
          𝔤.chainMaslov n x •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀
          (chainGrading (𝔤.chainLabel n x) • t) := by
  rw [BalancedProduct.center_smul_mk, Subgroup.coe_zpow]
  rcases x with ⟨v, k⟩ | ⟨h, k⟩ | j
  · rw [typeDGrading_vertChain, smul_smul, smul_smul, vertChain_grading_eq,
      chainMaslov_vertChain, chainLabel_vertChain]
  · -- The generators of horizontal chains carry an extra factor `λ gr(ρ₂) gr(ρ₁)`, which `s₀`
    -- absorbs.
    rw [typeDGrading_horizChain, smul_smul, smul_smul]
    rw [horizChain_grading_eq, chainMaslov_horizChain, chainLabel_horizChain, mul_smul,
      BalancedProduct.mk_smul_right_of_smul_eq hcs₀]
  · by_cases hn : n < 2 * C.tau
    · rw [𝔤.typeDGrading_unstableChain_of_lt hn, smul_smul, smul_smul, vertChain_grading_eq,
        𝔤.chainMaslov_unstableChain_of_lt hn, 𝔤.chainLabel_unstableChain_of_lt hn, zero_sub]
    · rw [𝔤.typeDGrading_unstableChain_of_le (not_lt.1 hn), smul_smul, smul_smul,
        unstableChain_grading_eq, 𝔤.chainMaslov_unstableChain_of_le (not_lt.1 hn),
        𝔤.chainLabel_unstableChain_of_le (not_lt.1 hn), zpow_zero, one_mul]

/-- *The orbits and relative Maslov gradings of the filling with $`M_0`.* Grade
{name}`torusRho₂Rho₁TypeA` by a set {lean}`S` in which
$`c = \lambda \operatorname{gr}(\rho_2) \operatorname{gr}(\rho_1)` fixes {lean}`s₀` and the
stabilizer of {lean}`s₀` lies in the subgroup it generates, and the type $`D` structure of the knot
complement by $`\operatorname{typeDGrading}(n, t)`, where the framing element fixes {lean}`t` and
the stabilizer of {lean}`t` lies in the subgroup it generates. Then $`\lambda^k` carries the degree
$`[s_0, \operatorname{gr}(x)]` of a chain generator {lean}`x` of the box tensor product to that of
{lean}`y` exactly when, for some integer $`j`, the label of {lean}`y` is the label $`r` of {lean}`x`
plus $`j n` and {lean}`k` is the difference of their Maslov shifts plus
$`2 j (r + 1) + n j (j - 1)`. -/
theorem lambda_zpow_smul_mk_typeDGrading_inr_eq_iff {n : ℤ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (hcs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀)
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n))
    (hPt : framingGrading n • t = t)
    (x y : C.ChainGen n) (k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr x)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr y)) ↔
        ∃ j : ℤ, 𝔤.chainLabel n y = 𝔤.chainLabel n x + j * n ∧
          k = 𝔤.chainMaslov n y - 𝔤.chainMaslov n x + 2 * j * (𝔤.chainLabel n x + 1) +
            n * j * (j - 1) := by
  rw [𝔤.mk_typeDGrading_inr hcs₀, 𝔤.mk_typeDGrading_inr hcs₀, smul_smul, ← zpow_add,
    ← inv_smul_eq_iff, smul_smul, ← zpow_neg, ← zpow_add,
    lambda_zpow_smul_mk_chainGrading_eq_iff hs₀ hcs₀ ht hPt]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- *The orbits of the filling with $`M_0` are the labels modulo the framing.* Under the hypotheses
of {name}`TauCeti.SimplifiedKnotComplex.Grading.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff`, the
degrees of two chain generators of the box tensor product lie in the same orbit of the powers of
$`\lambda` exactly when their labels are congruent modulo {lean}`n`. -/
theorem exists_lambda_zpow_smul_mk_typeDGrading_inr_eq_iff {n : ℤ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (hcs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀)
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n))
    (hPt : framingGrading n • t = t)
    (x y : C.ChainGen n) :
    (∃ k : ℤ, (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr x)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr y))) ↔
        𝔤.chainLabel n x ≡ 𝔤.chainLabel n y [ZMOD n] := by
  simp_rw [𝔤.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff hs₀ hcs₀ ht hPt, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨-, j, h, -⟩
    exact ⟨j, by linarith⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, j, by linarith, rfl⟩

/-- *The relative Maslov grading of the filling with $`M_0`.* Away from the framing $`0`, two chain
generators of the box tensor product with the same label have degrees differing by $`\lambda^k`
exactly when {lean}`k` is the difference of their Maslov shifts. -/
theorem lambda_zpow_smul_mk_typeDGrading_inr_eq_iff_of_chainLabel_eq {n : ℤ} {s₀ : S} {t : T}
    (hs₀ : MulAction.stabilizer (StrandGradingGroup (Fin 4)) s₀ ≤ Subgroup.zpowers (lambda *
      (single (1 : Fin 4) 2 (by decide)).grading * (single (0 : Fin 4) 1 (by decide)).grading))
    (hcs₀ : (lambda * (single (1 : Fin 4) 2 (by decide)).grading *
      (single (0 : Fin 4) 1 (by decide)).grading) • s₀ = s₀)
    (ht : MulAction.stabilizer (StrandGradingGroup (Fin 4)) t ≤
      Subgroup.zpowers (framingGrading n))
    (hPt : framingGrading n • t = t)
    (x y : C.ChainGen n) (hn : n ≠ 0)
    (hxy : 𝔤.chainLabel n x = 𝔤.chainLabel n y) (k : ℤ) :
    (⟨lambda, lambda_mem_center⟩ : Subgroup.center (StrandGradingGroup (Fin 4))) ^ k •
        BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr x)) =
      BalancedProduct.mk (StrandGradingGroup (Fin 4)) s₀ (𝔤.typeDGrading n t (.inr y)) ↔
        k = 𝔤.chainMaslov n y - 𝔤.chainMaslov n x := by
  rw [𝔤.lambda_zpow_smul_mk_typeDGrading_inr_eq_iff hs₀ hcs₀ ht hPt]
  constructor
  · rintro ⟨j, h, rfl⟩
    obtain rfl : j = 0 := (mul_eq_zero.1 (by linarith : j * n = 0)).resolve_right hn
    ring
  · rintro rfl
    exact ⟨0, by simp [hxy], by ring⟩

end Grading

end SimplifiedKnotComplex

end TauCeti
