/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.LowerRange
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{1,p}` Dirichlet problem below $`2` for coefficients of vanishing mean oscillation

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`), and let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`,
uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor continuous, whose
operators $`a(x)` have vanishing mean oscillation. Let $`1 < p \le 2`, and let $`q \ge 2` be the
conjugate exponent. This file proves the $`W^{1,p}` estimate, existence and uniqueness for the
Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,

with $`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable.

* *The estimate, uniformly in the VMO modulus.* There are constants $`C` and $`\delta > 0`,
  depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`, and a radius $`R > 0`, depending moreover
  on $`\Omega`, such that if the VMO modulus of $`a` at the scale $`r_0` is at most $`\delta`, then
  every $`u \in W^{1,p}_0(\Omega)` with
  $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
  every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

  $`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|F\|_{L^p(\Omega)}`

  ({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two`).
  The same holds for solutions tested against $`W^{1,q}_0(\Omega)`
  ({forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph)}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph`,
  in the TauCeti.PDE namespace), and for every $`F \in L^p(\Omega; \mathbb{R}^{n+1})` the theorem
  {forward (full := TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`
  in the TauCeti.PDE namespace gives such a solution obeying this estimate. These are the theorems
  of Byun and Wang on Reifenberg-flat domains
  ({name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two` and its companions),
  read on a $`C^1` domain, which is Reifenberg flat at a small scale
  ({name}`Set.HasC1GraphBoundary.exists_isReifenbergFlat`), for coefficients whose VMO modulus
  controls their mean oscillation
  ({name (scope := "TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic")}`TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le`).
* *The estimate for one coefficient field.* There is a constant $`C` such that every
  $`u \in W^{1,p}_0(\Omega)` with
  $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
  every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies
  $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`
  ({forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two`), and the
  same holds for solutions tested against $`W^{1,q}_0(\Omega)`
  ({forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph)}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph`,
  in the TauCeti.PDE namespace).
* *Existence.* For every $`F \in L^p(\Omega; \mathbb{R}^{n+1})` there is $`u \in W^{1,p}_0(\Omega)`
  with $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`
  and $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`
  ({forward (full := TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_memVMO_of_contDiff_graph)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_memVMO_of_contDiff_graph`,
  in the TauCeti.PDE namespace).
* *Well-posedness.* Two such solutions with the same datum are equal
  ({forward}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph`),
  so the problem has exactly one solution in $`W^{1,p}_0(\Omega)`
  ({forward (full := TauCeti.PDE.existsUnique_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph)}`existsUnique_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph`,
  in the TauCeti.PDE namespace).

Together with global $`W^{1,p}` regularity for $`2 < p < \infty`
({name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`), this
gives the global gradient estimate for the Dirichlet problem on a bounded $`C^1` domain with
coefficients of vanishing mean oscillation at every exponent $`1 < p < \infty`, as in Auscher and
Qafsaoui, with a constant that depends on the coefficients only through $`\lambda`, $`\Lambda` and
their VMO modulus. For coefficients continuous up to the boundary these are the theorems of
{module}`TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange`.

## The argument

All these statements are those on Reifenberg-flat domains, as above. For one coefficient field the
VMO modulus falls below $`\delta` at some scale $`r_0` ({name}`TauCeti.memVMO_iff`), and the factor
$`1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}` is folded into the constant. Uniqueness follows from
the estimate with datum $`0`
({name}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`).

## References

* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm. Pure
  Appl. Math. *57* (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on $`W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) *5* (2002), 487–509.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain, uniformly in the VMO modulus of the
coefficients, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`. There are
constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`,
with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with
$`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Then there is a radius $`R > 0` such that
for every scale $`r_0 > 0` and every measurable coefficient matrix $`a` on $`\mathbb{R}^{n+1}`,
uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor continuous, whose
operators $`a(x)` have VMO modulus at most $`\delta` at the scale $`r_0`, every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle`
for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|F\|_{L^p(\Omega)}`.

The datum $`F` need not be square integrable. -/
theorem exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω 2,
              MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
              ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
                (W1p.gradient (u : W1p volume Ω p) x) =
                  -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                eLpNorm F p (volume.restrict Ω) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩⟩
  obtain ⟨C, δ, hδ, hRF⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨C, δ * lam, mul_pos hδ hlam, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ :=
    hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀} hr₀ ham hell hη u F hu => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hδ hlam).le hη
  -- The estimate of Byun and Wang at the scale `min r₀ R`.
  exact hRF (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne (lt_min hr₀ hR)
    hflat hosc hu

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain, uniformly in the VMO modulus of the
coefficients, $`1 < p \le 2`, against $`W^{1,q}_0` test functions.* Let $`1 < p \le 2` with
conjugate exponent {lean}`q`. There are constants $`C` and $`\delta > 0`, depending only on
{lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Then there is a radius $`R > 0` such that for every scale
$`r_0 > 0` and every measurable coefficient matrix $`a` on $`\mathbb{R}^{n+1}`, uniformly elliptic
with constants $`\lambda, \Lambda`, whose operators $`a(x)` have VMO modulus at most $`\delta` at
the scale $`r_0`, every $`u \in W^{1,p}_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|F\|_{L^p(\Omega)}`.
-/
theorem
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
              -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                eLpNorm F p (volume.restrict Ω) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩⟩
  obtain ⟨C, δ, hδ, hRF⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  refine ⟨C, δ * lam, mul_pos hδ hlam, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ :=
    hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀} hr₀ ham hell hη u F hu => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hδ hlam).le hη
  exact hRF hΩ (hell.mono_set (subset_univ _)) ham.restrict (lt_min hr₀ hR)
    hflat hosc hu

/-- *The Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data, uniformly in the
VMO modulus of the coefficients, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent
{lean}`q`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`,
$`\lambda` and $`\Lambda`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be
a bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Then there is a
radius $`R > 0` such that for every scale $`r_0 > 0` and every measurable coefficient matrix $`a` on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)`
have VMO modulus at most $`\delta` at the scale $`r_0`, and every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|F\|_{L^p(\Omega)}`.

For a coefficient field of vanishing mean oscillation it is the only solution
({forward}`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph`).
-/
theorem
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
          ∀ F : E → E, MemLp F p (volume.restrict Ω) →
            ∃ u : W1p0 volume Ω p,
              (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                  (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
                -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
              eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  eLpNorm F p (volume.restrict Ω) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩⟩
  obtain ⟨C, δ, hδ, hRF⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  refine ⟨C, δ * lam, mul_pos hδ hlam, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ :=
    hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀} hr₀ ham hell hη F hF => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hδ hlam).le hη
  exact hRF (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne (lt_min hr₀ hR)
    hflat hosc F hF

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for coefficients of vanishing mean
oscillation, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`, and let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`,
uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor continuous, whose
operators $`a(x)` have vanishing mean oscillation. There is a constant $`C` such that every
$`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense
that $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle`
for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`.

The constant depends on {lean}`Ω`, {lean}`p`, $`\lambda`, $`\Lambda` and {lean}`a`, but not on $`u`
or $`F`. For coefficients continuous up to the boundary this is
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`. -/
theorem exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω 2,
        MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
          (W1p.gradient (u : W1p volume Ω p) x) =
            -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two (n := n) (q := q) hp
      hp2 lam Lam
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C', hC'⟩ := exists_coe_eq_mul_one_add_rpow C hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨C', fun u F hu => ?_⟩
  rw [hC']
  exact hest hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO) hell hη u F hu

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for coefficients of vanishing mean
oscillation, $`1 < p \le 2`, against $`W^{1,q}_0` test functions.* Let $`1 < p \le 2` with conjugate
exponent {lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1`
graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor
continuous, whose operators $`a(x)` have vanishing mean oscillation. There is a constant $`C` such
that every $`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i`
in the sense that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every
$`v \in W^{1,q}_0(\Omega)` satisfies $`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
          (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
        -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 lam Lam
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C', hC'⟩ := exists_coe_eq_mul_one_add_rpow C hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨C', fun u F hu => ?_⟩
  rw [hC']
  exact hest hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO) hell hη u F hu

/-- *The Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data and coefficients
of vanishing mean oscillation, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate exponent
{lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph
boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor
continuous, whose operators $`a(x)` have vanishing mean oscillation. There is a constant $`C` such
that for every $`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the
problem $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in {lean}`Ω`, $`u = 0` on
$`\partial\Omega`, has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C \|F\|_{L^p(\Omega)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ F : E → E, MemLp F p (volume.restrict Ω) →
      ∃ u : W1p0 volume Ω p,
        (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
            (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
        eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
          C * eLpNorm F p (volume.restrict Ω) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 lam Lam
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C', hC'⟩ := exists_coe_eq_mul_one_add_rpow C hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨C', fun F hF => ?_⟩
  rw [hC']
  exact hest hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO) hell hη F hF

/-- *Uniqueness for the Dirichlet problem on a bounded $`C^1` domain with divergence data and
coefficients of vanishing mean oscillation, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate
exponent {lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1`
graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic, whose operators $`a(x)` have vanishing mean oscillation. If
$`u_1, u_2 \in W^{1,p}_0(\Omega)` both solve $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in
the sense that $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every
$`v \in W^{1,q}_0(\Omega)`, then $`u_1 = u_2`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {F : E → E} {u₁ u₂ : W1p0 volume Ω p}
    (hu₁ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₁ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₂ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) :
    u₁ = u₂ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph (q := q)
      hp hp2 hΩ hbdry hvmo hell
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) (hell.mono_set (subset_univ _))
    (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO).restrict hC hu₁ hu₂

/-- *Well-posedness of the Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data
and coefficients of vanishing mean oscillation, $`1 < p \le 2`.* Let $`1 < p \le 2` with conjugate
exponent {lean}`q`, and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1`
graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic, neither symmetric nor continuous, whose operators $`a(x)`
have vanishing mean oscillation. For every $`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be
square integrable, the problem $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in {lean}`Ω`,
$`u = 0` on $`\partial\Omega`, has exactly one solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`. It obeys
the estimate
{name}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph`, in
the TauCeti.PDE namespace. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {F : E → E} (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := by
  obtain ⟨_, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_memVMO_of_contDiff_graph
      (q := q) hp hp2 hΩ hbdry hvmo hell
  obtain ⟨u, hu, -⟩ := hex F hF
  exact ⟨u, hu, fun w hw =>
    eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph hp hp2 hΩ hbdry hvmo
      hell hw hu⟩

end PDE

end TauCeti
