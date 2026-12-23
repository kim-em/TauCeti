/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Analysis.PDE.YangMills.SelfDuality
public import TauCeti.LinearAlgebra.ExteriorPower.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature term of the Weitzenböck formula and the cubic bound

Let $`E` be a finite-dimensional real inner product space and $`V` a real Lie algebra, for
Yang–Mills theory the Lie algebra $`\mathfrak{g}` of the structure group. As in
{module}`TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued`, a $`V`-valued two-form is a
linear map $`F` from $`\bigwedge^2 E` to $`V`, with coefficients $`F_{ij} = F (e_i \land e_j)` in an
orthonormal frame $`(e_i)`. The curvature term of the Weitzenböck formula for $`V`-valued two-forms
is the bilinear operation

$`\mathfrak{F}_F(\omega)_{ij} = \sum_l ([F_{il}, \omega_{lj}] - [F_{jl}, \omega_{li}])`

({forward}`TauCeti.weitzenbockCurvatureTerm`), defined without a frame through the metric trace.
Reading two-forms as skew-symmetric matrices with entries in $`V`, it is
$`F \cdot \omega + \omega \cdot F`, where the products of entries in the matrix products are Lie
brackets. Equivalently, for $`F = \sum_a A_a \otimes X_a` and $`\omega = \sum_b B_b \otimes Y_b`
with scalar skew-symmetric matrices $`A_a`, $`B_b` and $`X_a`, $`Y_b` in $`V`, it is
$`\sum_a \sum_b [A_a, B_b] \otimes [X_a, Y_b]`, built from the commutators of the scalar matrices.
For the curvature $`F` of a harmonic Yang–Mills connection on $`\mathbb{R}^4` it is the zeroth-order
term of the Weitzenböck formula
$`\tfrac{1}{2} \Delta |F^+|^2 = |\nabla F^+|^2 - \langle F^+, \mathfrak{F}_{F^+}(F^+) \rangle`, and
the cubic bound below, which controls it by the norm $`\gamma_0` of the Lie bracket
({name}`QuadraticMap.lieBracketNorm`), is the pointwise input of the energy gap for harmonic
Yang–Mills connections.

In dimension four, self-dual and anti-self-dual two-forms commute as skew-symmetric matrices, so
$`\mathfrak{F}_F(\omega) = 0` for anti-self-dual $`F` and self-dual $`\omega`, and hence
$`\mathfrak{F}_F(\omega) = \mathfrak{F}_{F^+}(\omega)` for every $`F` when $`\omega` is self-dual.
For a self-dual $`\omega`, a positively oriented orthonormal frame and a symmetric
{name}`LieAlgebra.ad`-invariant form $`B` on $`V`,

$`\langle \omega, \mathfrak{F}_\omega(\omega) \rangle = -24 B(\omega_{01}, [\omega_{02}, \omega_{03}])`.

In the orthonormal basis $`(e^0 \land e^1 + e^2 \land e^3) / \sqrt{2}`,
$`(e^0 \land e^2 - e^1 \land e^3) / \sqrt{2}`, $`(e^0 \land e^3 + e^1 \land e^2) / \sqrt{2}` of the
self-dual two-forms, whose coefficients are $`\omega^a = \sqrt{2} \omega_{0a}`, this reads
$`\langle \omega, \mathfrak{F}_\omega(\omega) \rangle = -6\sqrt{2} \langle \omega^1, [\omega^2, \omega^3] \rangle`.
Together with $`|[X, Y]| \le \gamma_0 |X| |Y|`, Cauchy–Schwarz and the arithmetic–geometric mean
inequality this gives the *cubic bound*
$`|\langle \omega, \mathfrak{F}_\omega(\omega) \rangle| \le (2\sqrt{6}/3) \gamma_0 |\omega|^3`,
where $`|\omega|^2 = \langle \omega, \omega \rangle = \sum_{i < j} |\omega_{ij}|^2`.

## Main definitions

* {forward}`TauCeti.weitzenbockCurvatureTerm`: the bilinear map
  $`(F, \omega) \mapsto \mathfrak{F}_F(\omega)`.

## Main results

* {forward}`TauCeti.weitzenbockCurvatureTerm_apply_ιMulti`: $`\mathfrak{F}_F(\omega)` in an
  orthonormal basis.
* {forward}`TauCeti.weitzenbockCurvatureTerm_comm`: the curvature term is symmetric,
  $`\mathfrak{F}_F(\omega) = \mathfrak{F}_{\omega}(F)`.
* {forward}`TauCeti.weitzenbockCurvatureTerm_eq_zero_of_vectorFormHodgeStar_eq_neg`:
  $`\mathfrak{F}_F(\omega) = 0` for anti-self-dual $`F` and self-dual $`\omega`, and
  {forward}`TauCeti.weitzenbockCurvatureTerm_vectorFormSelfDualPart`:
  $`\mathfrak{F}_{F^+}(\omega) = \mathfrak{F}_F(\omega)` for self-dual $`\omega`.
* {forward}`TauCeti.vectorFormInner_weitzenbockCurvatureTerm_of_vectorFormHodgeStar_eq_self`:
  $`\langle \omega, \mathfrak{F}_\omega(\omega) \rangle = -24 B(\omega_{01}, [\omega_{02}, \omega_{03}])`
  for self-dual $`\omega`.
* {forward}`TauCeti.abs_vectorFormInner_weitzenbockCurvatureTerm_le`: the cubic bound
  $`|\langle \omega, \mathfrak{F}_\omega(\omega) \rangle| \le (2\sqrt{6}/3) \gamma_0 |\omega|^3` for
  self-dual $`\omega`, and
  {forward}`TauCeti.CompactMatrixStructureGroup.abs_vectorFormInner_weitzenbockCurvatureTerm_le` for
  the Lie algebra of a compact matrix structure group.

## References

* S. Gursky, C. Kelleher and J. Streets, *A conformally invariant gap theorem in Yang–Mills
  theory*, Comm. Math. Phys. 361 (2018), arXiv:1708.01157, Definition 2.3 and Lemma 2.6.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 6.4.
-/

public section

noncomputable section

open Module exteriorPower
open LinearMap (BilinMap)
open scoped RealInnerProductSpace

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [LieRing V] [LieAlgebra ℝ V] [LieRing W] [LieAlgebra ℝ W]

namespace TauCeti

/-- The wedge $`u \land v` of two vectors as a bilinear map. -/
private abbrev wedgeTwo : E →ₗ[ℝ] E →ₗ[ℝ] ⋀[ℝ]^2 E :=
  (ιMulti ℝ 2 : E [⋀^Fin 2]→ₗ[ℝ] ⋀[ℝ]^2 E).toMultilinearMap.toBilinMap

/-- The bilinear map $`(u, v) \mapsto \sum_l [F(u \land b_l), \omega(b_l \land v)]` for the standard
orthonormal basis $`b`; it is the metric trace of
$`(a, c) \mapsto [F(u \land a), \omega(c \land v)]`, so it does not depend on $`b`
({forward}`TauCeti.bracketTrace_apply`). -/
private def bracketTrace (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) : E →ₗ[ℝ] E →ₗ[ℝ] V :=
  ∑ l, (LieAlgebra.ad ℝ V : V →ₗ[ℝ] Module.End ℝ V).compl₁₂
    (F ∘ₗ wedgeTwo.flip (stdOrthonormalBasis ℝ E l)) (ω ∘ₗ wedgeTwo (stdOrthonormalBasis ℝ E l))

/-- $`\operatorname{bracketTrace}(F, \omega, u, v) = \sum_l [F(u \land e_l), \omega(e_l \land v)]`
for every orthonormal basis {lean}`e`. -/
private theorem bracketTrace_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) (u v : E) :
    bracketTrace F ω u v = ∑ l, ⁅F (ιMulti ℝ 2 ![u, e l]), ω (ιMulti ℝ 2 ![e l, v])⁆ := by
  let X := (LieAlgebra.ad ℝ V : V →ₗ[ℝ] Module.End ℝ V).compl₁₂ (F ∘ₗ wedgeTwo u)
    (ω ∘ₗ wedgeTwo.flip v)
  have h₁ := BilinMap.metricTrace_eq_sum X (stdOrthonormalBasis ℝ E)
  have h₂ := BilinMap.metricTrace_eq_sum X e
  simp only [X, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap, LieHom.coe_toLinearMap,
    LieAlgebra.ad_apply] at h₁ h₂
  rw [← h₂, h₁, bracketTrace]
  simp

private theorem isAlt_bracketTrace_sub_flip (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    (bracketTrace F ω - (bracketTrace F ω).flip).IsAlt := fun u ↦ by simp

/-- *The curvature term of the Weitzenböck formula* for {lean}`V`-valued two-forms, {lean}`V` a real
Lie algebra: for two-forms $`F` and $`\omega`,
$`\mathfrak{F}_F(\omega)(u \land v) = \sum_l ([F(u \land e_l), \omega(e_l \land v)] - [F(v \land e_l), \omega(e_l \land u)])`
for any orthonormal basis $`(e_l)` ({forward}`TauCeti.weitzenbockCurvatureTerm_apply_ιMulti`). In
coefficients,
$`\mathfrak{F}_F(\omega)_{ij} = \sum_l ([F_{il}, \omega_{lj}] - [F_{jl}, \omega_{li}])`. It is
bilinear in $`F` and $`\omega`. -/
def weitzenbockCurvatureTerm :
    (⋀[ℝ]^2 E →ₗ[ℝ] V) →ₗ[ℝ] (⋀[ℝ]^2 E →ₗ[ℝ] V) →ₗ[ℝ] ⋀[ℝ]^2 E →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ
    (fun F ω ↦ alternatingMapLinearEquiv (isAlt_bracketTrace_sub_flip F ω).toAlternatingMap)
    (fun F F' ω ↦ linearMap_ext_ιMulti_two fun u v ↦ by
      simp [alternatingMapLinearEquiv_apply_ιMulti, bracketTrace_apply (stdOrthonormalBasis ℝ E),
        Finset.sum_add_distrib]
      abel)
    (fun c F ω ↦ linearMap_ext_ιMulti_two fun u v ↦ by
      simp [alternatingMapLinearEquiv_apply_ιMulti, bracketTrace_apply (stdOrthonormalBasis ℝ E),
        Finset.smul_sum, smul_sub])
    (fun F ω ω' ↦ linearMap_ext_ιMulti_two fun u v ↦ by
      simp [alternatingMapLinearEquiv_apply_ιMulti, bracketTrace_apply (stdOrthonormalBasis ℝ E),
        Finset.sum_add_distrib]
      abel)
    (fun c F ω ↦ linearMap_ext_ιMulti_two fun u v ↦ by
      simp [alternatingMapLinearEquiv_apply_ιMulti, bracketTrace_apply (stdOrthonormalBasis ℝ E),
        Finset.smul_sum, smul_sub])

/-- *The curvature term in an orthonormal basis*:
$`\mathfrak{F}_F(\omega)(u \land v) = \sum_l ([F(u \land e_l), \omega(e_l \land v)] - [F(v \land e_l), \omega(e_l \land u)])`.
-/
theorem weitzenbockCurvatureTerm_apply_ιMulti {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) (u v : E) :
    weitzenbockCurvatureTerm F ω (ιMulti ℝ 2 ![u, v]) =
      ∑ l, (⁅F (ιMulti ℝ 2 ![u, e l]), ω (ιMulti ℝ 2 ![e l, v])⁆ -
        ⁅F (ιMulti ℝ 2 ![v, e l]), ω (ιMulti ℝ 2 ![e l, u])⁆) := by
  simp [weitzenbockCurvatureTerm, alternatingMapLinearEquiv_apply_ιMulti, bracketTrace_apply e]

/-- *The curvature term is symmetric*: $`\mathfrak{F}_F(\omega) = \mathfrak{F}_{\omega}(F)`. -/
theorem weitzenbockCurvatureTerm_comm (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    weitzenbockCurvatureTerm F ω = weitzenbockCurvatureTerm ω F :=
  linearMap_ext_ιMulti_two fun u v ↦ by
    simp only [weitzenbockCurvatureTerm_apply_ιMulti (stdOrthonormalBasis ℝ E)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ιMulti_two_swap v, ιMulti_two_swap u]
    simp only [map_neg, lie_neg]
    rw [← lie_skew (ω _), ← lie_skew (ω _)]
    abel

/-- For an abelian Lie algebra of values the curvature term vanishes. -/
@[simp]
theorem weitzenbockCurvatureTerm_eq_zero_of_isLieAbelian [IsLieAbelian V]
    (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    weitzenbockCurvatureTerm F ω = 0 :=
  linearMap_ext_ιMulti_two fun u v ↦ by
    simp [weitzenbockCurvatureTerm_apply_ιMulti (stdOrthonormalBasis ℝ E), trivial_lie_zero]

/-- The curvature term commutes with a Lie algebra homomorphism {lean}`f` of the values, such as
$`\operatorname{Ad}(g)`:
$`\mathfrak{F}_{f \circ F}(f \circ \omega) = f \circ \mathfrak{F}_F(\omega)`. -/
theorem weitzenbockCurvatureTerm_comp (f : V →ₗ⁅ℝ⁆ W) (F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    weitzenbockCurvatureTerm ((f : V →ₗ[ℝ] W) ∘ₗ F) ((f : V →ₗ[ℝ] W) ∘ₗ ω) =
      (f : V →ₗ[ℝ] W) ∘ₗ weitzenbockCurvatureTerm F ω :=
  linearMap_ext_ιMulti_two fun u v ↦ by
    simp [weitzenbockCurvatureTerm_apply_ιMulti (stdOrthonormalBasis ℝ E)]

/-! ### Self-dual forms in dimension four -/

open LinearMap.BilinForm

section FourDimensional

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)

/-- *Self-dual and anti-self-dual forms commute*: in dimension four, $`\mathfrak{F}_F(\omega) = 0`
for an anti-self-dual {lean}`F`, $`\star F = -F`, and a self-dual {lean}`ω`,
$`\star \omega = \omega`. -/
theorem weitzenbockCurvatureTerm_eq_zero_of_vectorFormHodgeStar_eq_neg
    {F ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hF : o.vectorFormHodgeStar hkl F = -F)
    (hω : o.vectorFormHodgeStar hkl ω = ω) : weitzenbockCurvatureTerm F ω = 0 := by
  let e := o.finOrthonormalBasis (by norm_num) (Fact.out : finrank ℝ E = 4)
  have he : e.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  obtain ⟨hF23, hF13, hF12⟩ := o.apply_ιMulti_two_of_vectorFormHodgeStar_eq_neg hkl he hF
  obtain ⟨hω23, hω13, hω12⟩ := o.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self hkl he hω
  suffices h : wedgeTwo.compr₂ (weitzenbockCurvatureTerm F ω) = 0 from
    linearMap_ext_ιMulti_two fun u v ↦ by simpa using congr($h u v)
  refine LinearMap.ext_basis e.toBasis e.toBasis fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [weitzenbockCurvatureTerm_apply_ιMulti e, Fin.sum_univ_four,
      ιMulti_two_swap_of_lt e, hF23, hF13, hF12, hω23, hω13, hω12] <;> abel

/-- *The cubic term of a self-dual form in a positive frame*: for a positively oriented orthonormal
basis {lean}`e` in dimension four, a symmetric {name}`LieAlgebra.ad`-invariant bilinear form
{lean}`B` on {lean}`V` and a self-dual {lean}`ω`,
$`\langle \omega, \mathfrak{F}_\omega(\omega) \rangle = -24 B(\omega_{01}, [\omega_{02}, \omega_{03}])`,
where $`\omega_{ij} = \omega (e_i \land e_j)`. -/
theorem vectorFormInner_weitzenbockCurvatureTerm_of_vectorFormHodgeStar_eq_self
    {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hinv : B.lieInvariant V)
    {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    vectorFormInner B 2 ω (weitzenbockCurvatureTerm ω ω) =
      -24 * B (ω (ιMulti ℝ 2 ![e 0, e 1]))
        ⁅ω (ιMulti ℝ 2 ![e 0, e 2]), ω (ιMulti ℝ 2 ![e 0, e 3])⁆ := by
  obtain ⟨h23, h13, h12⟩ := o.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self hkl he hω
  -- The trilinear form `B x ⁅y, z⁆` is invariant under cyclic permutations.
  have hc (x y z : V) : B y ⁅z, x⁆ = B x ⁅y, z⁆ := by
    rw [hB.eq, hinv.apply_lie_cyclic hB, hB.eq]
  rw [B.vectorFormInner_two_eq_sum_fin_four e]
  simp only [weitzenbockCurvatureTerm_apply_ιMulti e, Fin.sum_univ_four, ιMulti_two_swap_of_lt e,
    Fin.reduceLT, h23, h13, h12, ιMulti_two_self, map_neg, map_zero, lie_zero, zero_lie, lie_neg,
    neg_lie, map_add, map_sub, neg_neg]
  generalize ω (ιMulti ℝ 2 ![e 0, e 1]) = a
  generalize ω (ιMulti ℝ 2 ![e 0, e 2]) = b
  generalize ω (ιMulti ℝ 2 ![e 0, e 3]) = c
  have h₁ : B b ⁅c, a⁆ = B a ⁅b, c⁆ := hc a b c
  have h₂ : B c ⁅a, b⁆ = B a ⁅b, c⁆ := (hc b c a).trans (hc a b c)
  have h₃ : B a ⁅c, b⁆ = -B a ⁅b, c⁆ := by rw [← lie_skew, map_neg]
  have h₄ : B b ⁅a, c⁆ = -B a ⁅b, c⁆ := by rw [← lie_skew, map_neg, h₁]
  have h₅ : B c ⁅b, a⁆ = -B a ⁅b, c⁆ := by rw [← lie_skew, map_neg, h₂]
  simp only [h₁, h₂, h₃, h₄, h₅, LinearMap.neg_apply]
  ring

/-- *Only the self-dual part acts on self-dual forms*: in dimension four,
$`\mathfrak{F}_{F^+}(\omega) = \mathfrak{F}_F(\omega)` for every {lean}`F` and every self-dual
{lean}`ω`. -/
theorem weitzenbockCurvatureTerm_vectorFormSelfDualPart (F : ⋀[ℝ]^2 E →ₗ[ℝ] V)
    {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    weitzenbockCurvatureTerm (o.vectorFormSelfDualPart hkl F) ω = weitzenbockCurvatureTerm F ω := by
  conv_rhs => rw [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkl F]
  rw [map_add, LinearMap.add_apply,
    weitzenbockCurvatureTerm_eq_zero_of_vectorFormHodgeStar_eq_neg hkl
      (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart even_two hkl F) hω, add_zero]

/-- The arithmetic–geometric mean inequality in the form used for the cubic bound:
$`24 \sqrt{p} \sqrt{q} \sqrt{r} \le (2 \sqrt{6} / 3) (2 (p + q + r))^{3/2}` for $`p, q, r \ge 0`. -/
private theorem mul_sqrt_mul_sqrt_mul_sqrt_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    24 * (√p * √q * √r) ≤ 2 * √6 / 3 * √(2 * (p + q + r)) ^ 3 := by
  have hs : 0 ≤ p + q + r := by positivity
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  calc (24 * (√p * √q * √r)) ^ 2 = 576 * (√p ^ 2 * √q ^ 2 * √r ^ 2) := by ring
    _ = 576 * (p * q * r) := by rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hr]
    _ ≤ 64 / 3 * (p + q + r) ^ 3 := by
      nlinarith [mul_nonneg hs (sq_nonneg (p - q)), mul_nonneg hs (sq_nonneg (q - r)),
        mul_nonneg hs (sq_nonneg (r - p)), mul_nonneg hp (sq_nonneg (q - r)),
        mul_nonneg hq (sq_nonneg (r - p)), mul_nonneg hr (sq_nonneg (p - q))]
    _ = (2 * √6 / 3 * √(2 * (p + q + r)) ^ 3) ^ 2 := by
      rw [show (2 * √6 / 3 * √(2 * (p + q + r)) ^ 3) ^ 2 =
          4 * √6 ^ 2 / 9 * (√(2 * (p + q + r)) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      ring

/-- *The cubic bound*: in dimension four, for a positive definite {name}`LieAlgebra.ad`-invariant
inner product {lean}`B` on a finite-dimensional real Lie algebra {lean}`V`, with norm $`\gamma_0` of
the Lie bracket, every self-dual {lean}`V`-valued two-form satisfies
$`|\langle \omega, \mathfrak{F}_\omega(\omega) \rangle| \le (2\sqrt{6}/3) \gamma_0 |\omega|^3`. -/
theorem abs_vectorFormInner_weitzenbockCurvatureTerm_le [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hB' : B.toQuadraticMap.PosDef)
    (hinv : B.lieInvariant V) {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    |vectorFormInner B 2 ω (weitzenbockCurvatureTerm ω ω)| ≤
      2 * √6 / 3 * B.toQuadraticMap.lieBracketNorm * √(vectorFormInner B 2 ω ω) ^ 3 := by
  let e := o.finOrthonormalBasis (by norm_num) (Fact.out : finrank ℝ E = 4)
  have he : e.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  rw [vectorFormInner_weitzenbockCurvatureTerm_of_vectorFormHodgeStar_eq_self hkl he hB hinv hω,
    o.vectorFormInner_self_of_vectorFormHodgeStar_eq_self hkl he B hω]
  generalize ω (ιMulti ℝ 2 ![e 0, e 1]) = a
  generalize ω (ιMulti ℝ 2 ![e 0, e 2]) = b
  generalize ω (ιMulti ℝ 2 ![e 0, e 3]) = c
  have hnn (x : V) : 0 ≤ B x x := hB'.nonneg x
  -- Cauchy–Schwarz and the bracket bound: `|⟨a, ⁅b, c⁆⟩| ≤ γ₀ |a| |b| |c|`.
  have hCS : |B a ⁅b, c⁆| ≤ √(B a a) * √(B ⁅b, c⁆ ⁅b, c⁆) := by
    rw [← Real.sqrt_mul (hnn a), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt <|
      B.apply_sq_le_of_symm hnn (LinearMap.BilinForm.isSymm_iff.mp hB) _ _
  have hbr : √(B ⁅b, c⁆ ⁅b, c⁆) ≤ B.toQuadraticMap.lieBracketNorm * √(B b b) * √(B c c) :=
    QuadraticMap.sqrt_apply_lie_le hB' b c
  have hγ := QuadraticMap.lieBracketNorm_nonneg B.toQuadraticMap
  calc |-24 * B a ⁅b, c⁆| = 24 * |B a ⁅b, c⁆| := by rw [abs_mul]; norm_num
    _ ≤ 24 * (√(B a a) * (B.toQuadraticMap.lieBracketNorm * √(B b b) * √(B c c))) := by
      gcongr
      exact hCS.trans (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _))
    _ = B.toQuadraticMap.lieBracketNorm * (24 * (√(B a a) * √(B b b) * √(B c c))) := by ring
    _ ≤ B.toQuadraticMap.lieBracketNorm *
          (2 * √6 / 3 * √(2 * (B a a + B b b + B c c)) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_sqrt_mul_sqrt_mul_sqrt_le (hnn a) (hnn b) (hnn c)) hγ
    _ = _ := by ring

end FourDimensional

namespace CompactMatrixStructureGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)

/-- *The cubic bound for a structure group*: in dimension four, every self-dual two-form {lean}`ω`
with values in the Lie algebra $`\mathfrak{g}` of a compact matrix structure group satisfies
$`|\langle \omega, \mathfrak{F}_\omega(\omega) \rangle| \le (2\sqrt{6}/3) \gamma_0 |\omega|^3`,
where $`\gamma_0` is the structure constant of $`\mathfrak{g}`.
-/
theorem abs_vectorFormInner_weitzenbockCurvatureTerm_le
    {ω : ⋀[ℝ]^2 E →ₗ[ℝ] S.group.matrixLieAlgebra} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    |vectorFormInner S.innerForm 2 ω (weitzenbockCurvatureTerm ω ω)| ≤
      2 * √6 / 3 * S.innerForm.toQuadraticMap.lieBracketNorm *
        √(vectorFormInner S.innerForm 2 ω ω) ^ 3 :=
  TauCeti.abs_vectorFormInner_weitzenbockCurvatureTerm_le hkl S.isSymm_innerForm
    S.posDef_innerForm S.lieInvariant_innerForm hω

end CompactMatrixStructureGroup

end TauCeti
