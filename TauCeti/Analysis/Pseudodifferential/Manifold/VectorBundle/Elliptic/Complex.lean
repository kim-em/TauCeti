/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Topology.VectorBundle.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplacians of elliptic complexes of pseudodifferential operators between bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F`, $`G` be smooth complex vector
bundles of finite rank over $`M` whose fibres carry smooth real inner products invariant under
multiplication by $`i`, the real parts of Hermitian metrics, and let $`\mu` be a measure on $`M`
with a smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`). Consider two classical
pseudodifferential operators of a common order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`)

$`\Gamma(E) --P-\to \Gamma(F) --Q-\to \Gamma(G)`

and properly supported formal adjoints $`P' : \Gamma(F) \to \Gamma(E)` and
$`Q' : \Gamma(G) \to \Gamma(F)` of $`P` and $`Q` for $`\mu` and the fibre inner products
({name}`LinearMap.IsFormalAdjoint`). The *Laplacian* of this piece of a complex at $`F` is

$`\Delta = P P' + Q' Q : \Gamma(F) \to \Gamma(F)`,

the operator $`d d^* + d^* d` of the Hodge theory of elliptic complexes (Atiyah–Singer I, §7). This
file relates its ellipticity to the exactness of the symbol sequence.

*Order and principal symbol.* $`\Delta` is a classical pseudodifferential operator of order $`2m`
({name}`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`), with principal
symbol $`\sigma(P) \sigma(P') + \sigma(Q') \sigma(Q)`
({forward}`TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`). Since the principal symbol of a
formal adjoint is the adjoint of the principal symbol
({name}`TauCeti.restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint`), at
every covector $`\xi \in T^*_x M` the principal symbol of $`\Delta` is the Laplacian
$`a a^\dagger + b^\dagger b` of the real-linear maps $`a = \sigma_m(P)(x, \xi) : E_x \to F_x` and
$`b = \sigma_m(Q)(x, \xi) : F_x \to G_x` between the fibres.

*Ellipticity.* The fibrewise linear algebra of
{module}`TauCeti.Analysis.InnerProductSpace.HodgeLaplacian` then gives:

* if the symbol sequence $`E_x \to F_x \to G_x` is exact at every nonzero covector
  $`\xi \in T^*_x M`, then $`\Delta` is elliptic at $`x`
  ({forward}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, and
  {forward}`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact` over all of $`M`), for any
  $`Q \circ P`;
* if $`Q \circ P` has order $`2m - 1`, for instance if $`Q \circ P = 0`, so that the principal
  symbols form a complex, then $`\Delta` is elliptic at $`x` exactly when the symbol sequence is
  exact at every nonzero covector at $`x`
  ({forward}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`), and $`\Delta` is elliptic
  exactly when the complex is elliptic
  ({forward}`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`).

*Harmonic sections.* On a compact manifold the smooth sections killed by $`\Delta` are those killed
by $`P'` and by $`Q` ({name}`LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`), since
$`\int \langle \Delta u, u \rangle \, d\mu = \int \|P' u\|^2 \, d\mu + \int \|Q u\|^2 \, d\mu`. For
an elliptic complex these *harmonic sections* form a finite-dimensional space
({forward}`TauCeti.finiteDimensional_ker_inf_ker_of_exact`), as the kernel of the elliptic operator
$`\Delta` on a compact manifold ({forward}`TauCeti.finiteDimensional_ker_comp_add_comp`).
Identifying them with the cohomology $`\ker Q / \operatorname{range} P` needs in addition the Hodge
decomposition, from a Green operator of $`\Delta` on the orthogonal complement of its kernel.

*Hermitian fibres.* When the fibres carry Hermitian inner products and $`P'`, $`Q'` are formal
adjoints of $`P`, $`Q` for them,
$`\int \langle P u, v \rangle_{\mathbb{C}} \, d\mu = \int \langle u, P' v \rangle_{\mathbb{C}} \, d\mu`,
the Laplacian is formally self-adjoint on a compact manifold
({forward}`TauCeti.forall_integral_inner_comp_add_comp_eq`).

On a compact manifold of positive dimension the formal adjoints $`P'` and $`Q'` exist, and are
classical pseudodifferential operators of order $`m`
({name}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). The
symbol-level statement, for homogeneous symbols, is
{name (scope := "TauCeti.Analysis.Pseudodifferential.HodgeLaplacian")}`TauCeti.HomogeneousSymbol.isElliptic_hodgeLaplacian_iff`.

## Main results

* {forward}`TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`: the principal symbol of
  $`P P' + Q' Q`.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem`: if $`Q \circ P` has order
  $`m' + m - 1`, the principal symbols form a complex.
* {forward}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`,
  {forward}`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`: an exact symbol sequence
  gives an elliptic Laplacian.
* {forward}`TauCeti.exact_of_isSectionClassicalEllipticAt_comp_add_comp`,
  {forward}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`,
  {forward}`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`: for a complex, the Laplacian is
  elliptic exactly when the symbol sequence is exact at every nonzero covector.
* {forward}`TauCeti.finiteDimensional_ker_comp_add_comp`,
  {forward}`TauCeti.finiteDimensional_ker_inf_ker_of_exact`: the harmonic sections of an elliptic
  complex on a compact manifold form a finite-dimensional space.
* {forward}`TauCeti.forall_integral_inner_comp_add_comp_eq`: for Hermitian fibres, the Laplacian is
  formally self-adjoint.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and harmonic sections).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ U G]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Order and principal symbol of the Laplacian -/

section PrincipalSymbol

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ U G]

/-- *The principal symbol of the Laplacian.* Under the hypotheses of
{name}`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`, at every covector
$`\xi \in T^*_x M` the principal symbol of order $`2m` of $`P P' + Q' Q` is
$`\sigma_m(P)(x, \xi) \sigma_m(P')(x, \xi) + \sigma_m(Q')(x, \xi) \sigma_m(Q)(x, \xi)`. -/
theorem sectionClassicalPrincipalSymbol_comp_add_comp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ sectionClassicalPrincipalSymbol m P' x ξ +
        sectionClassicalPrincipalSymbol m Q' x ξ ∘ₗ sectionClassicalPrincipalSymbol m Q x ξ := by
  rw [two_mul, sectionClassicalPrincipalSymbol_add
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hP')
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ' hQ),
    sectionClassicalPrincipalSymbol_comp hP hP', sectionClassicalPrincipalSymbol_comp hQ' hQ]

/-- *Complexes have complexes of principal symbols.* If $`P : \Gamma(E) \to \Gamma(F)` has order
{lean}`m`, $`Q : \Gamma(F) \to \Gamma(G)` has order {lean}`m'` and $`Q \circ P` has order
$`m' + m - 1`, for instance if $`Q \circ P = 0`, then
$`\sigma_{m'}(Q)(x, \xi) \circ \sigma_m(P)(x, \xi) = 0` at every covector. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m - 1)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m' Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ = 0 := by
  rw [← sectionClassicalPrincipalSymbol_comp hQ hP,
    sectionClassicalPrincipalSymbol_eq_zero_of_mem_sub_one hQP]

end PrincipalSymbol

/-! ### Ellipticity of the Laplacian -/

section Elliptic

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

/-- At a covector $`\xi \in T^*_x M`, the principal symbol of $`P P' + Q' Q` is the Laplacian
$`a a^\dagger + b^\dagger b` of the real-linear maps $`a = \sigma_m(P)(x, \xi)` and
$`b = \sigma_m(Q)(x, \xi)` for the fibre inner products, since the principal symbols of the formal
adjoints are the adjoints. -/
private theorem coe_sectionClassicalPrincipalSymbol_comp_add_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) {x : M}
    [FiniteDimensional ℝ (E x)] [FiniteDimensional ℝ (F x)] [FiniteDimensional ℝ (G x)]
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ⇑(sectionClassicalPrincipalSymbol (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ξ) =
      ⇑((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ ∘ₗ
          ((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ).adjoint +
        ((sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ).adjoint ∘ₗ
          (sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ) := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hP's
    hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hQ hQ's
    hQQ'
  rw [sectionClassicalPrincipalSymbol_comp_add_comp hP hP' hQ hQ',
    ← restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint hμ hE hF hP hP's
      hPP' x ξ,
    ← restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint hμ hF hG hQ hQ's
      hQQ' x ξ]
  ext v
  simp

/-- *Exact symbol sequences give elliptic Laplacians.* Let $`P : \Gamma(E) \to \Gamma(F)` and
$`Q : \Gamma(F) \to \Gamma(G)` be classical pseudodifferential operators of order {lean}`m` with
properly supported formal adjoints {lean}`P'` and {lean}`Q'`, for fibre inner products invariant
under multiplication by $`i` and a measure {lean}`μ` with a smooth positive density. If the symbol
sequence $`\sigma_m(P)(x, \xi) : E_x \to F_x`, $`\sigma_m(Q)(x, \xi) : F_x \to G_x` is exact at
every nonzero covector $`\xi \in T^*_x M`, then the Laplacian $`P P' + Q' Q` is elliptic of order
$`2m` at {lean}`x`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_of_exact
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) {x : M}
    (hexact : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x := by
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ V E ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ W F ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ U G ℝ x
  refine isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  rw [coe_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hP hQ hP's hQ's hPP' hQQ' ξ]
  exact LinearMap.bijective_comp_adjoint_add_adjoint_comp_of_exact (hexact ξ hξ)

/-- *Exact symbol sequences give elliptic Laplacians.* Under the hypotheses of
{name}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, if the symbol sequence
$`\sigma_m(P)(x, \xi)`, $`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector $`\xi \in T^*_x M`
of every point {lean}`x`, then the Laplacian $`P P' + Q' Q` is elliptic of order $`2m`. No
hypothesis on $`Q \circ P` is needed. -/
theorem isSectionClassicalElliptic_comp_add_comp_of_exact
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) :=
  isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_comp_add_comp_of_exact hμ
    hE hF hG hP hQ hP's hQ's hPP' hQQ' (hexact x)

/-- *Elliptic Laplacians of complexes give exact symbol sequences.* Under the hypotheses of
{name}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, suppose moreover that
$`Q \circ P` has order $`2m - 1`, for instance that $`Q \circ P = 0`. If the Laplacian
$`P P' + Q' Q` is elliptic of order $`2m` at {lean}`x`, then the symbol sequence
$`\sigma_m(P)(x, \xi)`, $`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector
$`\xi \in T^*_x M`. -/
theorem exact_of_isSectionClassicalEllipticAt_comp_add_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) {x : M}
    (hΔ : IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ) := by
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ V E ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ W F ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ U G ℝ x
  have hba : (sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ ∘ₗ
      (sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ = 0 := by
    rw [two_mul] at hQP
    ext u
    simpa using congr($(sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem hP hQ hQP x ξ) u)
  have h := isSectionClassicalEllipticAt_iff.1 hΔ ξ hξ
  rw [coe_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hP hQ hP's hQ's hPP' hQQ'
    ξ] at h
  exact (LinearMap.exact_iff_bijective_comp_adjoint_add_adjoint_comp hba).2 h

/-- *Laplacians of complexes are elliptic exactly when the symbol sequence is exact.* Under the
hypotheses of {name}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, suppose moreover
that $`Q \circ P` has order $`2m - 1`, for instance that $`Q \circ P = 0`. Then the Laplacian
$`P P' + Q' Q` is elliptic of order $`2m` at {lean}`x` exactly when the symbol sequence
$`\sigma_m(P)(x, \xi)`, $`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector
$`\xi \in T^*_x M`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) (x : M) :
    IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ↔
      ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
          (sectionClassicalPrincipalSymbol m Q x ξ) :=
  ⟨fun hΔ _ hξ ↦ exact_of_isSectionClassicalEllipticAt_comp_add_comp hμ hE hF hG hP hQ hP's hQ's
      hPP' hQQ' hQP hΔ hξ,
    isSectionClassicalEllipticAt_comp_add_comp_of_exact hμ hE hF hG hP hQ hP's hQ's hPP' hQQ'⟩

/-- *The Laplacian of a complex is elliptic exactly when the complex is.* Under the hypotheses of
{name}`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`, the Laplacian $`P P' + Q' Q` is
elliptic of order $`2m` exactly when the symbol sequence $`\sigma_m(P)(x, \xi)`,
$`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector $`\xi \in T^*_x M` of every point $`x`. -/
theorem isSectionClassicalElliptic_comp_add_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) :
    IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
          (sectionClassicalPrincipalSymbol m Q x ξ) :=
  isSectionClassicalElliptic_iff.trans <| forall_congr' fun x ↦
    isSectionClassicalEllipticAt_comp_add_comp_iff hμ hE hF hG hP hQ hP's hQ's hPP' hQQ' hQP x

end Elliptic

/-! ### Harmonic sections -/

section Harmonic

variable [CompactSpace M] [MeasurableSpace M] {μ : Measure M}

/-- *The harmonic sections of an elliptic complex are finite-dimensional.* Let {lean}`M` be a
compact manifold, {lean}`μ` a measure on {lean}`M` with a smooth positive density, and
$`P : \Gamma(E) \to \Gamma(F)`, $`Q : \Gamma(F) \to \Gamma(G)` classical pseudodifferential
operators of order {lean}`m` with formal adjoints {lean}`P'` and {lean}`Q'`, for fibre inner
products invariant under multiplication by $`i`. If the symbol sequence $`\sigma_m(P)(x, \xi)`,
$`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector, then the smooth solutions of
$`(P P' + Q' Q) u = 0` form a finite-dimensional complex vector space, since the Laplacian is
elliptic ({name}`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`) and so has a
parametrix. No hypothesis on $`Q \circ P` is needed. -/
theorem finiteDimensional_ker_comp_add_comp [OpensMeasurableSpace M] [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)) := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace P') hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hQ
    (.of_compactSpace Q') hQQ'
  -- The Laplacian is elliptic, so its kernel is finite-dimensional.
  have hΔe := isSectionClassicalElliptic_comp_add_comp_of_exact hμ hE hF hG hP hQ
    (.of_compactSpace P') (.of_compactSpace Q') hPP' hQQ' hexact
  exact hΔe.finiteDimensional_ker
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')

/-- *The harmonic sections of an elliptic complex are finite-dimensional.* Let {lean}`M` be a
compact manifold, {lean}`μ` a finite measure on {lean}`M` with a smooth positive density, and
$`P : \Gamma(E) \to \Gamma(F)`, $`Q : \Gamma(F) \to \Gamma(G)` classical pseudodifferential
operators of order {lean}`m` with formal adjoints {lean}`P'` and {lean}`Q'`, for fibre inner
products invariant under multiplication by $`i`. If the symbol sequence $`\sigma_m(P)(x, \xi)`,
$`\sigma_m(Q)(x, \xi)` is exact at every nonzero covector, then the smooth sections $`u` with
$`P' u = 0` and $`Q u = 0` form a finite-dimensional complex vector space: they are the kernel of
the elliptic Laplacian $`P P' + Q' Q`
({name}`LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`,
{name}`TauCeti.finiteDimensional_ker_comp_add_comp`). -/
theorem finiteDimensional_ker_inf_ker_of_exact [BorelSpace M] [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := U) (V := G)
  have := finiteDimensional_ker_comp_add_comp hμ hE hF hG hP hQ hPP' hQQ' hexact
  -- The kernels of the Laplacian and of `P'` and `Q` are those of their real restrictions.
  have hker : LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q :=
    SetLike.ext fun u ↦ by simpa using SetLike.ext_iff.1 (hPP'.ker_comp_add_comp_eq_inf_ker hQQ') u
  rwa [hker] at this

end Harmonic

end TauCeti

/-! ### Formal self-adjointness of the Laplacian for Hermitian fibres -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

open scoped InnerProductSpace in
/-- *The Laplacian is formally self-adjoint.* If {lean}`P'` and {lean}`Q'` are formal adjoints of
{lean}`P` and {lean}`Q` for {lean}`μ` and Hermitian fibre metrics, then the Laplacian $`P P' + Q' Q`
is its own formal adjoint. -/
theorem forall_integral_inner_comp_add_comp_eq
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(P ∘ₗ P' + Q' ∘ₗ Q) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (P ∘ₗ P' + Q' ∘ₗ Q) v x⟫_ℂ ∂μ := by
  intro u v
  -- Expand in `L²`, then move `P`, `Q'` across with `hPP'`, `hQQ'` and their symmetric forms.
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ← ContMDiffSection.inner_toLp, map_add,
    inner_add_left, inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [hPP', ← ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP',
    ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ', ← hQQ']

end TauCeti
