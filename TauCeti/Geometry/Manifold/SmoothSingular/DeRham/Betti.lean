/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import scripts.DocRoles

set_option doc.verso true

/-!
# De Rham Betti numbers of closed oriented manifolds

Let $`M` be a compact Hausdorff smooth manifold without boundary, of dimension $`n + 1`, with a
smooth orientation $`o`. The de Rham theorem ({name}`TauCeti.deRhamEquiv`) identifies the de Rham
cohomology $`H^p_{\mathrm{dR}}(M)` with the singular cohomology $`H^p(M; \mathbb{R})`, and Poincaré
duality over the field $`\mathbb{R}`
({name}`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`, for the
homological orientation {name}`TauCeti.Manifold.Orientation.toHomologicalOrientation` of $`o`)
identifies $`H^p(M; \mathbb{R})` with the singular homology $`H_q(M; \mathbb{R})` for
$`p + q = n + 1`. So the de Rham Betti numbers are the real singular Betti numbers of the dual
degree
({forward}`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`):

$`\dim H^p_{\mathrm{dR}}(M) = \dim H_q(M; \mathbb{R})`,  $`p + q = n + 1`.

*Closed oriented surfaces.* If $`M` is moreover a connected surface, then $`M` has finite CW type
({name}`TauCeti.FiniteCWType.of_isManifold`), its Euler characteristic is
$`\chi(M) = 1 - \dim H_1(M; \mathbb{R}) + \dim H_2(M; \mathbb{R})`
({name}`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank`), and $`\chi(M) = 2 - 2g` for its
topological genus $`g`, given by {name}`TauCeti.RiemannSurface.genus` applied to $`M`
({name}`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`). Duality gives
$`\dim H_2(M; \mathbb{R}) = \dim H^0_{\mathrm{dR}}(M) = 1`
({name}`TauCeti.finrank_deRhamCohomology_zero`) and
$`\dim H_1(M; \mathbb{R}) = \dim H^1_{\mathrm{dR}}(M)`. Hence the first de Rham Betti number of a
closed connected oriented surface is twice its genus
({forward}`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`):

$`\dim H^1_{\mathrm{dR}}(M) = 2g`.

Together with $`\dim H^0_{\mathrm{dR}}(M) = 1` and $`\dim H^2_{\mathrm{dR}}(M) = 1`
({name (scope := "TauCeti.Geometry.Manifold.DeRham.Integration.Bijective")}`TauCeti.finrank_deRhamCohomology_top`),
this is the de Rham cohomology of a closed oriented surface of genus $`g`. It is the dimension count
behind the moduli torus of flat $`U(1)`-connections over the surface,
$`H^1_{\mathrm{dR}}(M) / 2\pi H^1(M; \mathbb{Z}) \cong (\mathbb{R} / 2\pi\mathbb{Z})^{2g}`.

## Main results

* {forward}`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`: on a
  closed oriented manifold of dimension $`n + 1`,
  $`\dim H^p_{\mathrm{dR}}(M) = \dim H_q(M; \mathbb{R})` for $`p + q = n + 1`.
* {forward}`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`: on a closed
  connected oriented surface of genus $`g`, $`\dim H^1_{\mathrm{dR}}(M) = 2g`.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (the Mayer–Vietoris argument and Poincaré duality).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 2.44 and §3.3.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- *De Rham Betti numbers are real singular Betti numbers of the dual degree.* On a compact
Hausdorff smooth manifold {lean}`M` without boundary of dimension $`n + 1` with an orientation,
$`\dim H^p_{\mathrm{dR}}(M) = \dim H_q(M; \mathbb{R})` whenever $`p + q = n + 1`: the de Rham
theorem identifies $`H^p_{\mathrm{dR}}(M)` with $`H^p(M; \mathbb{R})`, and capping with the real
fundamental class identifies that with $`H_q(M; \mathbb{R})`. -/
theorem finrank_deRhamCohomology_eq_finrank_singularHomology {n : ℕ}
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) (hn : finrank ℝ E = n + 1)
    {p q : ℕ} (h : p + q = n + 1) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M p) =
      finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of M)) :=
  (deRhamEquiv 𝓘(ℝ, E) M p).finrank_eq.trans (LinearEquiv.ofBijective _
    ((o.toHomologicalOrientation hn).bijective_singularCapLinearMap_fundamentalClassOver hn ℝ
      h)).finrank_eq

/-- *The first Betti number of a closed oriented surface is twice its genus.* A compact connected
Hausdorff smooth surface {lean}`M` without boundary with an orientation has
$`\dim H^1_{\mathrm{dR}}(M) = 2g`, for its topological genus $`g`, given by
{name}`TauCeti.RiemannSurface.genus` applied to $`M`. The finite CW type of {lean}`M`, through which
the genus is defined, is that of {name}`TauCeti.FiniteCWType.of_isManifold`; since
{name}`TauCeti.FiniteCWType` is a proposition, any other instance gives the same statement. -/
theorem finrank_deRhamCohomology_one_eq_two_mul_genus [ConnectedSpace M]
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hn : finrank ℝ E = 2) :
    haveI := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M 1) = 2 * RiemannSurface.genus M := by
  have := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
  -- By duality, `b₁ = dim H¹_dR(M)` and `b₂ = dim H⁰_dR(M) = 1`, and the Euler characteristic
  -- `1 - b₁ + b₂` is `2 - 2g`.
  have h₁ := o.finrank_deRhamCohomology_eq_finrank_singularHomology (n := 1) hn
    (p := 1) (q := 1) rfl
  have h₂ := o.finrank_deRhamCohomology_eq_finrank_singularHomology (n := 1) hn
    (p := 0) (q := 2) rfl
  rw [finrank_deRhamCohomology_zero (I := 𝓘(ℝ, E)) M] at h₂
  have hχ := eulerChar_eq_one_sub_finrank_add_finrank M ℝ hn
  rw [(o.toHomologicalOrientation (n := 1) hn).eulerChar_eq_two_sub_two_mul_genus hn, ← h₁,
    ← h₂] at hχ
  omega

end TauCeti.Manifold.Orientation
