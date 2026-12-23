/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.GlobalEstimate
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The global $`W^{1,p}` estimate on Reifenberg-flat domains, $`1 < p \le 2`

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, of finite measure and $`(\delta, R_0)`-Reifenberg
flat ({name}`Set.IsReifenbergFlat`), and let $`a` be measurable and uniformly elliptic on $`\Omega`
with constants $`0 < \lambda \le \Lambda`, neither symmetric nor continuous in general, with mean
oscillation at most $`\delta \lambda` relative to $`\Omega` on every ball of radius at most $`R_0`.
Let $`1 < p \le 2`, and let $`q \ge 2` be the conjugate exponent. This file proves Byun and Wang's
global gradient estimate for the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,

with $`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, together with
existence and uniqueness of its solutions in $`W^{1,p}_0(\Omega)`. In each statement $`\delta > 0`
depends only on $`n`, $`p`, $`\lambda` and $`\Lambda`, and so does the constant $`C` where one
appears; the domain enters only through the dimensionless factor
$`(1 + (|\Omega| / |B(0, R_0)|)^{1/2})`.

* *The estimate.* Every $`u \in W^{1,p}_0(\Omega)` with
  $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
  every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

  $`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)}`

  ({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`).
* *Existence.* For every $`F \in L^p(\Omega; \mathbb{R}^{n+1})` there is $`u \in W^{1,p}_0(\Omega)`
  with $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`,
  obeying the same estimate
  ({forward (full := TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat`,
  in the TauCeti.PDE namespace).
* *Well-posedness on bounded domains.* If $`\Omega` is bounded, every solution tested against
  $`W^{1,q}_0(\Omega)` obeys the estimate
  ({forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat)}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat`,
  in the TauCeti.PDE namespace), two such solutions with the same datum are equal
  ({forward}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat`), and
  the problem has exactly one solution in $`W^{1,p}_0(\Omega)`
  ({forward}`TauCeti.PDE.existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat`).

Each of these statements also holds with $`C` and $`\delta` depending on $`\lambda` and $`\Lambda`
only through a bound $`\operatorname{ratio}` for $`\Lambda / \lambda`, once the datum enters as
$`\|F\|_{L^p(\Omega)} / \lambda`: dividing $`a` and $`F` by $`\lambda` does not change the
solutions, and turns the ellipticity constants into $`1, \Lambda / \lambda` and the mean oscillation
bound $`\delta \lambda` into $`\delta`. These are the theorems with the suffix
{lit}`_of_le_mul`, such as
{forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul`, giving

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)} / \lambda`.

Together with the estimate for $`2 < p < \infty`
({name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`), this gives the
global gradient estimate on Reifenberg-flat domains for coefficients of small mean oscillation at
every exponent $`1 < p < \infty`. A domain with $`C^1` graph boundary and compact frontier is
$`(\delta, R)`-Reifenberg flat for every $`\delta > 0` and some $`R > 0`
({name}`Set.HasC1GraphBoundary.exists_isReifenbergFlat`).

## The argument

The estimate is the dual of the estimate above $`2` for the adjoint problem
({name}`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`). For a bounded
field $`g` vanishing off a set of finite measure, the solution $`v \in H^1_0(\Omega)` of
$`-\partial_j(a^{ij} \partial_i v) = \partial_i g^i` has
$`\|\nabla v\|_{L^q} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|g\|_{L^q}`: for $`q = 2` this is
the energy estimate, and for $`q > 2` it is the estimate above $`2` for the coefficient $`a^T`, the
two cases being combined by {name}`TauCeti.PDE.memLp_gradient_and_eLpNorm_le_transpose_of_two_le`.
That coefficient is uniformly elliptic with the constants of $`a`, and its mean oscillation is that
of $`a`, since the bilinear form of a transposed matrix is the flip of the original one
({name}`TauCeti.PDE.norm_matrixBilinearForm_transpose`). Existence follows by density
({name}`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le`), and
uniqueness from the estimate with datum $`0`
({name}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`). On a
bounded domain the two classes of test functions agree
({name}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`), because the
complement of a Reifenberg-flat set has positive density at its points
({name}`Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem`).

## References

* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm. Pure
  Appl. Math. *57* (2004), 1283–1310, Theorem 1.5 (the range $`1 < p < 2` by duality).
* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa *17* (1963), 189–206, Theorem 1 (the
  duality argument below $`2`).
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The adjoint estimate on Reifenberg-flat domains, $`2 \le q < \infty`.* There are $`C` and
$`0 < \delta < 1`, depending only on {lean}`n`, {lean}`q`, $`\lambda` and $`\Lambda`, such that
under the hypotheses of
{name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat` the solution
$`v \in H^1_0(\Omega)` of the adjoint problem $`-\partial_j(a^{ij} \partial_i v) = \partial_i g^i`
with $`g \in L^2 \cap L^q` has $`\nabla v \in L^q(\Omega)` and
$`\|\nabla v\|_{L^q} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|g\|_{L^q}`. For $`q = 2` this is
the energy estimate; for $`q > 2` it is the estimate above $`2` for $`a^T`. -/
private theorem exists_memLp_gradient_and_eLpNorm_le_transpose {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hq_top : q ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ (v : W1p0 volume Omega 2) (g : E → E), MemLp g 2 (volume.restrict (Omega : Set E)) →
        MemLp g q (volume.restrict (Omega : Set E)) →
        (∀ w : W1p0 volume Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Omega 2)
          (w : W1p volume Omega 2) =
            -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ) →
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) ∧
          eLpNorm (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm g q (volume.restrict (Omega : Set E)) := by
  have hlam' : (ENNReal.ofReal lam)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne'
  rcases hq.eq_or_lt with rfl | hq2
  · -- For `q = 2` this is the energy estimate `‖∇v‖_{L²} ≤ ‖g‖_{L²} / λ`.
    refine ⟨(ENNReal.ofReal lam)⁻¹.toNNReal, 1 / 2, by norm_num, by norm_num,
      fun ha ham _ _ _ _ v g hg2 hgq hv => ?_⟩
    obtain ⟨hmem, hle⟩ := memLp_gradient_and_eLpNorm_le_transpose_of_two_le le_rfl ha ham (D := 0)
      (fun h => (lt_irrefl _ h).elim) v g hg2 hgq hv
    refine ⟨hmem, hle.trans ?_⟩
    rw [max_eq_left zero_le, ENNReal.coe_toNNReal hlam']
    gcongr
    exact le_mul_of_one_le_right' le_self_add
  · -- For `q > 2` this is the estimate above `2` for the transposed coefficient, whose mean
    -- oscillation is that of `a`.
    obtain ⟨C, δ, hδ, hreg⟩ :=
      exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hq2 hq_top
        (Lam := Lam) hlam
    have hT (B A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
        ‖matrixBilinearForm Bᵀ - matrixBilinearForm Aᵀ‖ =
          ‖matrixBilinearForm B - matrixBilinearForm A‖ := by
      rw [← matrixBilinearForm_sub, ← transpose_sub, norm_matrixBilinearForm_transpose,
        matrixBilinearForm_sub]
    refine ⟨max (ENNReal.ofReal lam)⁻¹.toNNReal C, min δ (1 / 2), lt_min hδ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num),
      fun {Omega a R₀} ha ham hfin hR₀ hflat hosc v g hg2 hgq hv => ?_⟩
    obtain ⟨hmem, hle⟩ := memLp_gradient_and_eLpNorm_le_transpose_of_two_le hq ha ham
      (fun _ _ _ hw hG => hreg ha.transpose
        (continuous_id.matrix_transpose.comp_aestronglyMeasurable ham) hfin hw hR₀
        (hflat.mono (min_le_left _ _) le_rfl) (fun z ρ hρ hρR => by
          obtain ⟨A, hA, hAosc⟩ :=
            forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le hlam.le (min_le_left _ _) hosc
              z ρ hρ hρR
          exact ⟨Aᵀ, hA.transpose, by simpa only [hT] using hAosc⟩) hG) v g hg2 hgq hv
    refine ⟨hmem, hle.trans ?_⟩
    -- `max (1 / λ) (C (1 + r)) ≤ max (1 / λ) C (1 + r)`, since `1 + r ≥ 1`.
    rw [ENNReal.coe_max, ENNReal.coe_toNNReal hlam']
    gcongr
    exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_right' le_self_add))
      (by gcongr; exact le_max_right _ _)

/-- *The global $`W^{1,p}` estimate on Reifenberg-flat domains, $`1 < p \le 2`.* Let $`1 < p \le 2`
with conjugate exponent {lean}`q`, and let $`0 < \lambda`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following
property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, of finite measure and
$`(\delta, R_0)`-Reifenberg flat for some $`R_0 > 0`. Let $`a` be measurable and uniformly elliptic
on $`\Omega` with constants $`\lambda, \Lambda`, with mean oscillation at most $`\delta \lambda`
relative to $`\Omega` on every ball $`B` of radius at most $`R_0`: some constant matrix $`A_B`,
uniformly elliptic on $`\Omega` with the same constants, has
$`\frac{1}{|B|}\int_B 1_\Omega \|a - A_B\| \le \delta \lambda`. Then every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle`
for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)}`.

The coefficients need not be symmetric or continuous, and the datum $`F` need not be square
integrable. -/
theorem exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega 2,
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (u : W1p volume Omega p) x) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q := ENNReal.HolderConjugate.two_le hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, -, hadj⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_transpose (n := n) hq hq_top (Lam := Lam) hlam
  exact ⟨C, δ, hδ, fun ha ham hfin hR₀ hflat hosc hu =>
    eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose ha ham hfin
      (hadj ha ham hfin hR₀ hflat hosc) hu⟩

/-- *Existence for the Dirichlet problem on Reifenberg-flat domains, $`1 < p \le 2`.* Let
$`1 < p \le 2` with conjugate exponent {lean}`q`, and let $`0 < \lambda`. There are constants $`C`
and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the
following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` and $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. For every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ F : E → E, MemLp F p (volume.restrict (Omega : Set E)) →
        ∃ u : W1p0 volume Omega p,
          (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
              (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) ∧
          eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F p (volume.restrict (Omega : Set E)) := by
  obtain ⟨C, δ, hδ, hest⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨C, δ, hδ, fun {Omega a R₀} ha ham hfin hR₀ hflat hosc F hF => ?_⟩
  have hB := (measure_ball_pos volume (0 : E) hR₀).ne'
  exact exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le hp2 hfin ha ham
    (by finiteness) (fun _ _ hu => hest ha ham hfin hR₀ hflat hosc hu) hF

/-- *The global $`W^{1,p}` estimate on bounded Reifenberg-flat domains, $`1 < p \le 2`, against
$`W^{1,q}_0` test functions.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let
$`0 < \lambda`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`,
$`\lambda` and $`\Lambda`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be
open, bounded and $`(\delta, R_0)`-Reifenberg flat for some $`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. Then every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`
satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)}`.

This is the solution class in which
{name}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat` (in the
TauCeti.PDE namespace) constructs its solutions. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q := ENNReal.HolderConjugate.two_le hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, hδ1, hadj⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_transpose (n := n) hq hq_top (Lam := Lam) hlam
  refine ⟨C, δ, hδ, fun {Omega a F u R₀} hb ha ham hR₀ hflat hosc hu => ?_⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  -- The complement of a Reifenberg-flat set has positive density at its points, so the two classes
  -- of test functions give the same equation.
  have hθ : 0 < ((1 - δ) / 4) ^ (n + 1) := pow_pos (div_pos (sub_pos.2 hδ1) four_pos) _
  have hu' := (forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff hb hθ
    (mul_pos two_pos hR₀) (fun z hz r hr hrR => by
      simpa only [finrank_euclideanSpace_fin] using
        hflat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume hδ.le hδ1 hz hr hrR)
    hq hq_top a F _).1 hu
  exact eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose ha ham hfin
    (hadj ha ham hfin hR₀ hflat hosc) hu'

/-- *Uniqueness for the Dirichlet problem on bounded Reifenberg-flat domains, $`1 < p \le 2`.* Let
$`1 < p \le 2` with conjugate exponent {lean}`q`, and let $`0 < \lambda`. There is $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be open, bounded and $`(\delta, R_0)`-Reifenberg flat for some
$`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. If
$`u_1, u_2 \in W^{1,p}_0(\Omega)` both solve $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in
the sense that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every
$`v \in W^{1,q}_0(\Omega)`, then $`u_1 = u_2`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u₁ u₂ : W1p0 volume Omega p} {R₀ : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₁ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₂ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      u₁ = u₂ := by
  obtain ⟨C, δ, hδ, hest⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  refine ⟨δ, hδ, fun {Omega a F u₁ u₂ R₀} hb ha ham hR₀ hflat hosc hu₁ hu₂ => ?_⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  have hB := (measure_ball_pos volume (0 : E) hR₀).ne'
  have hD : (C : ℝ≥0∞) * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) ≠
      ⊤ := by finiteness
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) ha ham (C := ENNReal.toNNReal _)
    (fun _ _ hu => by
      rw [ENNReal.coe_toNNReal hD]
      exact hest hb ha ham hR₀ hflat hosc hu) hu₁ hu₂

/-- *Well-posedness of the Dirichlet problem on bounded Reifenberg-flat domains, $`1 < p \le 2`.*
Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let $`0 < \lambda`. There is
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following
property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, bounded and $`(\delta, R_0)`-Reifenberg
flat for some $`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. For every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has exactly one solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`. It obeys
the estimate {name}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat`,
in the TauCeti.PDE namespace. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E} {R₀ : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃! u : W1p0 volume Omega p, ∀ v : W1p0 volume Omega q,
        energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ := by
  obtain ⟨_, δ₁, hδ₁, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  obtain ⟨δ₂, hδ₂, huniq⟩ :=
    eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {Omega a F R₀} hb ha ham hR₀ hflat hosc hF => ?_⟩
  obtain ⟨u, hu, -⟩ := hex ha ham hb.measure_lt_top.ne hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le hlam.le (min_le_left _ _) hosc)
    F hF
  exact ⟨u, hu, fun w hw => huniq hb ha ham hR₀ (hflat.mono (min_le_right _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le hlam.le (min_le_right _ _) hosc)
    hw hu⟩

/-! ### The estimates normalized by the ellipticity constant -/

/-- *The global $`W^{1,p}` estimate on Reifenberg-flat domains, $`1 < p \le 2`, normalized by the
ellipticity constant.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and fix {lean}`ratio`.
There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, of
finite measure and $`(\delta, R_0)`-Reifenberg flat for some $`R_0 > 0`. Let $`a` be measurable and
uniformly elliptic on $`\Omega` with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, with mean oscillation at most
$`\delta \lambda` relative to $`\Omega` on every ball $`B` of radius at most $`R_0`: some constant
matrix $`A_B`, uniformly elliptic on $`\Omega` with the same constants, has
$`\frac{1}{|B|}\int_B 1_\Omega \|a - A_B\| \le \delta \lambda`. Then every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle`
for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)} / \lambda`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`, whose
constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega 2,
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (u : W1p volume Omega p) x) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := ratio) one_pos
  refine ⟨C, δ, hδ, fun {Omega a F u R₀ lam Lam} ha hratio ham hfin hR₀ hflat hosc hu => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  rw [mul_div_assoc, ← eLpNorm_inv_smul_of_pos ha.pos]
  exact h ha' ham' hfin hR₀ hflat hosc' fun v hv =>
    (integral_matrixBilinearForm_smul_eq_neg_iff _ a (inv_ne_zero ha.pos.ne') F _ _ _).2 (hu v hv)

/-- *Existence for the Dirichlet problem on Reifenberg-flat domains, $`1 < p \le 2`, normalized by
the ellipticity constant.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and fix
{lean}`ratio`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`
and {lean}`ratio`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` and $`a` be
as in {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul`, with
ellipticity constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`. For every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})` the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)} / \lambda`.
-/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ F : E → E, MemLp F p (volume.restrict (Omega : Set E)) →
        ∃ u : W1p0 volume Omega p,
          (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
              (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) ∧
          eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F p (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := ratio) one_pos
  refine ⟨C, δ, hδ, fun {Omega a R₀ lam Lam} ha hratio ham hfin hR₀ hflat hosc F hF => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  obtain ⟨u, hu, hle⟩ := h ha' ham' hfin hR₀ hflat hosc' _ (hF.const_smul lam⁻¹)
  refine ⟨u, fun v => (energyFormIntegral_smul_zero_zero_eq_neg_iff _ a _ _
    (inv_ne_zero ha.pos.ne') F _).1 (hu v), ?_⟩
  rwa [mul_div_assoc, ← eLpNorm_inv_smul_of_pos ha.pos]

/-- *The global $`W^{1,p}` estimate on bounded Reifenberg-flat domains, $`1 < p \le 2`, against
$`W^{1,q}_0` test functions, normalized by the ellipticity constant.* Let $`1 < p \le 2` with
conjugate exponent {lean}`q`, and fix {lean}`ratio`. There are constants $`C` and $`\delta > 0`,
depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following property. Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be open, bounded and $`(\delta, R_0)`-Reifenberg flat for some
$`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul`, with
ellipticity constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`. Then every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`
satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, R_0)|)^{1/2}) \|F\|_{L^p(\Omega)} / \lambda`.
-/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := ratio) one_pos
  refine ⟨C, δ, hδ, fun {Omega a F u R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hu => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  rw [mul_div_assoc, ← eLpNorm_inv_smul_of_pos ha.pos]
  exact h hb ha' ham' hR₀ hflat hosc' fun v =>
    (energyFormIntegral_smul_zero_zero_eq_neg_iff _ a _ _ (inv_ne_zero ha.pos.ne') F _).2 (hu v)

/-- *Uniqueness for the Dirichlet problem on bounded Reifenberg-flat domains, $`1 < p \le 2`, with a
threshold depending on the ellipticity ratio.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`,
and fix {lean}`ratio`. There is $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open,
bounded and $`(\delta, R_0)`-Reifenberg flat for some $`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul`, with
ellipticity constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`. If
$`u_1, u_2 \in W^{1,p}_0(\Omega)` both solve $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in
the sense that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every
$`v \in W^{1,q}_0(\Omega)`, then $`u_1 = u_2`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u₁ u₂ : W1p0 volume Omega p} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₁ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₂ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      u₁ = u₂ := by
  obtain ⟨δ, hδ, h⟩ :=
    eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat (n := n) (q := q) hp hp2
      (Lam := ratio) one_pos
  refine ⟨δ, hδ, fun {Omega a F u₁ u₂ R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hu₁ hu₂ => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  exact h hb ha' ham' hR₀ hflat hosc'
    (fun v =>
      (energyFormIntegral_smul_zero_zero_eq_neg_iff _ a _ _ (inv_ne_zero ha.pos.ne') F _).2 (hu₁ v))
    (fun v =>
      (energyFormIntegral_smul_zero_zero_eq_neg_iff _ a _ _ (inv_ne_zero ha.pos.ne') F _).2 (hu₂ v))

/-- *Well-posedness of the Dirichlet problem on bounded Reifenberg-flat domains, $`1 < p \le 2`,
with a threshold depending on the ellipticity ratio.* Let $`1 < p \le 2` with conjugate exponent
{lean}`q`, and fix {lean}`ratio`. There is $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open,
bounded and $`(\delta, R_0)`-Reifenberg flat for some $`R_0 > 0`, and let $`a` be as in
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two_of_le_mul`, with
ellipticity constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`. For every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})` the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has exactly one solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`. It obeys
the estimate
{name}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat_of_le_mul`, in
the TauCeti.PDE namespace. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃! u : W1p0 volume Omega p, ∀ v : W1p0 volume Omega q,
        energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ := by
  obtain ⟨δ, hδ, h⟩ :=
    existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat (n := n) (q := q) hp
      hp2 (Lam := ratio) one_pos
  refine ⟨δ, hδ, fun {Omega a F R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hF => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  exact (existsUnique_congr fun u => forall_congr' fun v =>
    energyFormIntegral_smul_zero_zero_eq_neg_iff _ a _ _ (inv_ne_zero ha.pos.ne') F _).1
      (h hb ha' ham' hR₀ hflat hosc' (hF.const_smul lam⁻¹))

end PDE

end TauCeti
