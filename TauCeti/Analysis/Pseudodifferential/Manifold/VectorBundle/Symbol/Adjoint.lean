/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints and moduli of symbols between Hermitian bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` smooth complex vector bundles over
$`M` with finite-dimensional model fibres. The principal symbol of a classical pseudodifferential
operator $`P : \Gamma(E) \to \Gamma(F)` of order $`m` is a smooth positively homogeneous
$`\operatorname{Hom}(E, F)`-valued symbol $`s` of degree $`m` on the cotangent bundle
({name}`TauCeti.sectionHomogeneousCotangentSymbols`). This file develops the adjoint of such a
symbol, which together with the fibrewise composites
({name}`TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`) builds the block symbols of external
products of elliptic symbols, and the modulus $`|s| = (s^\dagger s)^{1/2}` of the polar
decomposition $`s = U |s|`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PolarDecomposition")}`TauCeti.sectionSymbolPolarFactor_comp_operatorAbs`).

*Adjoints.* When the fibres of $`E` and $`F` carry Hermitian inner products depending smoothly on
the base point, the fibrewise adjoints $`s(x, \xi)^\dagger : F_x \to E_x`
({forward}`TauCeti.sectionSymbolAdjoint`) reverse fibrewise composites and conjugate scalar factors
({forward}`TauCeti.sectionSymbolAdjoint_comp`, {forward}`TauCeti.sectionSymbolAdjoint_smul`), are
carried along by the adjoints of fibre maps that carry $`s` along
({forward}`TauCeti.apply_sectionSymbolAdjoint_apply`), so that the adjoint of a symbol invariant
under fibrewise unitary maps is invariant, and form a smooth homogeneous
$`\operatorname{Hom}(F, E)`-valued symbol of degree $`m`
({forward}`TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`). Here the frames
are not orthonormal, so the matrix of $`s(x, \xi)^\dagger` is not the adjoint of the matrix $`B` of
$`s(x, \xi)`: it is $`K_E^{-1} B^\dagger K_F` for the Gram operators $`K_E`, $`K_F` of the frames,
which depend smoothly on $`x`.

*The modulus.* If $`s` is injective at every nonzero covector, the Gram symbol $`s^\dagger s` is
positive and injective there
({forward}`TauCeti.isPositive_and_injective_sectionSymbolAdjoint_comp_self`), so its real powers
({name}`TauCeti.sectionSymbolRpow`) are smooth homogeneous symbols, $`(s^\dagger s)^z` of degree
$`2 m z`
({forward}`TauCeti.sectionSymbolRpow_sectionSymbolAdjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`).
The square root is the fibrewise modulus $`|s(x, \xi)|` ({name}`LinearMap.operatorAbs`) at nonzero
covectors ({forward}`TauCeti.sectionSymbolRpow_sectionSymbolAdjoint_comp_self_half_eq_operatorAbs`).
So, when $`s` is injective at nonzero covectors and the Hermitian structures are smooth, the square
root $`(s^\dagger s)^{1/2}` is a smooth homogeneous symbol of degree $`m` that agrees with
$`|s(x, \xi)|` at nonzero covectors.

## Main definitions

* {forward}`TauCeti.sectionSymbolAdjoint` applied to $`V`, $`W` and $`s`: the fibrewise adjoint
  $`s(x, \xi)^\dagger`.

## Main results

* {forward}`TauCeti.apply_sectionSymbolAdjoint_apply`: transport of fibrewise adjoints along adjoint
  pairs of fibre maps.
* {forward}`TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`: adjoints of smooth
  homogeneous symbols.
* {forward}`TauCeti.sectionSymbolRpow_sectionSymbolAdjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`:
  the real powers of the Gram symbol $`s^\dagger s` are smooth homogeneous symbols.
* {forward}`TauCeti.sectionSymbolRpow_sectionSymbolAdjoint_comp_self_half_eq_operatorAbs`: the
  square root of the Gram symbol is the modulus.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §9 (the block symbol of an external product).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ComplexOrder ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}

/-! ### Adjoints of smooth homogeneous symbols -/

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}

variable (V W s) in
/-- The *fibrewise adjoint* of a $`\operatorname{Hom}(E, F)`-valued symbol {lean}`s` between bundles
with Hermitian fibres: at a covector $`\xi \in T^*_x M`, the adjoint
$`s(x, \xi)^\dagger : F_x \to E_x` of $`s(x, \xi)` for the inner products of the finite-dimensional
fibres. -/
def sectionSymbolAdjoint (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    F x →ₗ[ℂ] E x :=
  haveI := VectorBundle.finiteDimensional ℂ V E x
  haveI := VectorBundle.finiteDimensional ℂ W F x
  LinearMap.adjoint (s x ξ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint is the adjoint of the fibres. -/
theorem sectionSymbolAdjoint_eq (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolAdjoint V W s x ξ = LinearMap.adjoint (s x ξ) :=
  (rfl)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The defining property of the fibrewise adjoint, on the left of the inner product:
$`\langle s(x, \xi)^\dagger w, v \rangle = \langle w, s(x, \xi) v \rangle`. -/
@[simp]
theorem sectionSymbolAdjoint_inner_left (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) (w : F x) :
    inner ℂ (sectionSymbolAdjoint V W s x ξ w) v = inner ℂ w (s x ξ v) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, LinearMap.adjoint_inner_left]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The defining property of the fibrewise adjoint, on the right of the inner product:
$`\langle v, s(x, \xi)^\dagger w \rangle = \langle s(x, \xi) v, w \rangle`. -/
@[simp]
theorem sectionSymbolAdjoint_inner_right (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) (w : F x) :
    inner ℂ v (sectionSymbolAdjoint V W s x ξ w) = inner ℂ (s x ξ v) w := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, LinearMap.adjoint_inner_right]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Taking fibrewise adjoints is involutive. -/
@[simp]
theorem sectionSymbolAdjoint_sectionSymbolAdjoint :
    sectionSymbolAdjoint W V (sectionSymbolAdjoint V W s) = s := by
  ext1 x; ext1 ξ
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, LinearMap.adjoint_adjoint]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint of a fibrewise composite is the reversed composite of the adjoints:
$`(s' s)^\dagger = s^\dagger s'^\dagger`. It is not a {tactic}`simp` lemma, since the model fibre
{lean}`W` of the intermediate bundle does not appear on the left. -/
theorem sectionSymbolAdjoint_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, NormedAddCommGroup (G x)] [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle U G]
    [VectorBundle ℂ U G]
    (s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolAdjoint V U (fun x ξ ↦ s' x ξ ∘ₗ s x ξ) x ξ =
      sectionSymbolAdjoint V W s x ξ ∘ₗ sectionSymbolAdjoint W U s' x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have := VectorBundle.finiteDimensional ℂ U G x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq,
    LinearMap.adjoint_comp]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint of a scalar multiple $`a s` of a symbol by a scalar function {lean}`a` is
$`\overline{a} s^\dagger`. -/
@[simp]
theorem sectionSymbolAdjoint_smul
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolAdjoint V W (fun x ξ ↦ a x ξ • s x ξ) x ξ =
      starRingEnd ℂ (a x ξ) • sectionSymbolAdjoint V W s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, map_smulₛₗ]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *Transport of fibrewise adjoints.* Let {lean}`ξ'` be a covector at {lean}`x'` and {lean}`ξ` one
at {lean}`x`, and let linear maps $`A : F_{x'} \to F_x` and $`B : E_x \to E_{x'}` carry {lean}`s` at
{lean}`ξ'` to {lean}`s` at {lean}`ξ`, $`A \circ s(x', \xi') \circ B = s(x, \xi)`. Then their
adjoints $`A' = B^\dagger` and $`B' = A^\dagger`, given through
$`\langle A' u, v \rangle = \langle u, B v \rangle` and
$`\langle B' w, z \rangle = \langle w, A z \rangle`, carry the adjoint $`s^\dagger` at {lean}`ξ'` to
$`s^\dagger` at {lean}`ξ`: $`A' \circ s(x', \xi')^\dagger \circ B' = s(x, \xi)^\dagger`. For unitary
{lean}`A` and {lean}`B`, $`A' = B^{-1}` and $`B' = A^{-1}`, so the adjoint of a symbol invariant
under fibrewise unitary maps is invariant. -/
theorem apply_sectionSymbolAdjoint_apply {x x' : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    {ξ' : TangentSpace 𝓘(ℝ, CoordinateSpace n) x' →L[ℝ] ℝ} (A : F x' →ₗ[ℂ] F x)
    (B : E x →ₗ[ℂ] E x') (A' : E x' →ₗ[ℂ] E x) (B' : F x →ₗ[ℂ] F x')
    (hA' : ∀ u v, inner ℂ (A' u) v = inner ℂ u (B v))
    (hB' : ∀ w z, inner ℂ (B' w) z = inner ℂ w (A z))
    (hs : ∀ u, A (s x' ξ' (B u)) = s x ξ u) (w : F x) :
    A' (sectionSymbolAdjoint V W s x' ξ' (B' w)) = sectionSymbolAdjoint V W s x ξ w :=
  ext_inner_right ℂ fun v ↦ by
    rw [hA', sectionSymbolAdjoint_inner_left, hB', hs, sectionSymbolAdjoint_inner_left]

section Smooth

variable [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- *The matrix of the adjoint in a pair of frames.* At a point {lean}`x` of the base sets of
trivializations {lean}`t'` of {lean}`E` and {lean}`t` of {lean}`F`, let $`K_E`, $`K_F` be the Gram
operators of the frames $`L_E \circ t'_x` and $`L_F \circ t_x`, with $`K_E` invertible, and
{lean}`A` the matrix $`t_x \circ s(x, \xi) \circ t'^{-1}_x` of $`s(x, \xi)`. Then
$`s(x, \xi)^\dagger` reads $`L_E^{-1} K_E^{-1} (L_F A L_E^{-1})^\dagger K_F L_F` in these frames. -/
private theorem continuousLinearMapAt_sectionSymbolAdjoint_apply {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} [FiniteDimensional ℂ (E x)]
    [FiniteDimensional ℂ (F x)] {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t'] (hx' : x ∈ t'.baseSet)
    (hx : x ∈ t.baseSet) {r r' : ℕ} (LE : V ≃L[ℂ] EuclideanSpace ℂ (Fin r))
    (LF : W ≃L[ℂ] EuclideanSpace ℂ (Fin r'))
    {KE : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    {KF : EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r')}
    (hKE : ∀ a b, inner ℂ a (KE b) = inner ℂ (t'.symm x (LE.symm a)) (t'.symm x (LE.symm b)))
    (hKF : ∀ a b, inner ℂ a (KF b) = inner ℂ (t.symm x (LF.symm a)) (t.symm x (LF.symm b)))
    (hKEinv : KE.IsInvertible) {A : V →L[ℂ] W}
    (hA : ∀ v, A v = t.continuousLinearMapAt ℂ x (s x ξ (t'.symm x v))) (w : W) :
    t'.continuousLinearMapAt ℂ x (sectionSymbolAdjoint V W s x ξ (t.symm x w)) =
      LE.symm (KE.inverse (ContinuousLinearMap.adjoint ((LE.arrowCongr LF) A) (KF (LF w)))) := by
  have hstE : ∀ y : E x, t'.symm x (t'.continuousLinearMapAt ℂ x y) = y := fun y ↦ by
    simp [hx']
  have hstF : ∀ y : F x, t.symm x (t.continuousLinearMapAt ℂ x y) = y := fun y ↦ by
    simp [hx]
  -- `K_E (L_E (t'ₓ (s† (tₓ⁻¹ w)))) = B† (K_F (L_F w))`, tested against every `a`.
  rw [ContinuousLinearEquiv.eq_symm_apply, eq_comm, hKEinv.inverse_apply_eq]
  refine ext_inner_left ℂ fun a ↦ ?_
  -- Both sides are `⟪s (t'ₓ⁻¹ (L_E⁻¹ a)), tₓ⁻¹ w⟫` by the defining property of the adjoints.
  simp only [hKE, hKF, ContinuousLinearEquiv.symm_apply_apply, hstE, hstF, sectionSymbolAdjoint_eq,
    LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.arrowCongr_apply, hA]

/-- *The matrix of the adjoint near a point.* Near every point {lean}`x₀` and in every chart
{lean}`e` of the maximal atlas, the adjoint of a smooth homogeneous symbol {lean}`s` has a smooth
matrix in the preferred trivializations of {lean}`F` and {lean}`E` at {lean}`x₀`.

In the frames $`L_E \circ t'_x` and $`L_F \circ t_x` the matrix of $`s(x, \xi)^\dagger` is
$`K_E^{-1} B^\dagger K_F`, for the matrix $`B` of $`s(x, \xi)` and the Gram operators $`K_E`, $`K_F`
of the frames, all smooth: the frames are not orthonormal, so $`B^\dagger` alone is not the matrix
of the adjoint. -/
private theorem exists_contDiffOn_sectionSymbolAdjoint_frameMatrix
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (x₀ : M) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ∃ U ∈ 𝓝 x₀, ∃ C : CoordinateSpace n × CoordinateSpace n → W →L[ℂ] V,
      ContDiffOn ℝ ∞ C ((e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}) ∧
      ∀ q ∈ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}, ∀ w,
        C q w = (trivializationAt V E x₀).continuousLinearMapAt ℂ (e.symm q.1)
          (sectionSymbolAdjoint V W s (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
            ((trivializationAt W F x₀).symm (e.symm q.1) w)) := by
  set t' := trivializationAt V E x₀
  set t := trivializationAt W F x₀
  have hfin : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ VectorBundle.finiteDimensional ℂ V E x
  have hfin' : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦ VectorBundle.finiteDimensional ℂ W F x
  -- A cutoff `φ` equal to `1` near `x₀`, and the matrix `A` of `s` where `φ = 1`.
  obtain ⟨φ, hφ, hφ1⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x₀
  set U := {x | φ x = 1}
  set O := (e.target ∩ e.symm ⁻¹' U) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hUb : U ⊆ t'.baseSet ∩ t.baseSet := fun x (hx : φ x = 1) ↦
    hφ (subset_tsupport _ (by simp [hx]))
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he hφ
  set LE : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  set LF : W ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨KE, hKE, hKEs⟩ := t'.exists_contMDiffOn_gram hE LE
  obtain ⟨KF, hKF, hKFs⟩ := t.exists_contMDiffOn_gram hF LF
  -- The Gram operators are smooth on `O`, and `K_E` is the Gram operator `(T⁻¹)† T⁻¹` of the frame
  -- `T = L_E ∘ t'ₓ`, hence invertible.
  have hK : ∀ {r : ℕ} {B : Set M} {K : M → EuclideanSpace ℂ (Fin r) →L[ℂ]
      EuclideanSpace ℂ (Fin r)}, ContMDiffOn 𝓘(ℝ, CoordinateSpace n)
        𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) ∞ K B →
      U ⊆ B → ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        K (e.symm q.1)) O := fun hK hU ↦
    (contMDiffOn_iff_contDiffOn.1 (hK.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      inter_subset_left) fun y hy ↦ hU hy.2)).comp contDiffOn_fst fun q hq ↦ hq.1
  have hKEinv : ∀ q ∈ O, (KE (e.symm q.1)).IsInvertible := fun q hq ↦ by
    rw [← t'.gram_symm_continuousLinearEquivAt_trans (hUb hq.1.2).1 LE (hKEs _ (hUb hq.1.2).1),
      ContinuousLinearMap.isInvertible_iff_isUnit]
    exact ContinuousLinearEquiv.isStrictlyPositive_gram _ |>.isUnit
  have hB : ContDiffOn ℝ ∞ (fun q ↦ ContinuousLinearMap.adjoint ((LE.arrowCongr LF) (A q))) O :=
    (ContinuousLinearMap.adjointRealCLM.contDiff.comp_contDiffOn
      (((LE.arrowCongr LF).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
        (hA.mono (prod_mono inter_subset_left subset_rfl)))).congr fun q _ ↦ by simp
  -- Composition of complex-linear operators is real-bilinear, hence smooth.
  have hmid : ContDiffOn ℝ ∞ (fun q ↦ (KE (e.symm q.1)).inverse ∘L
      ContinuousLinearMap.adjoint ((LE.arrowCongr LF) (A q)) ∘L KF (e.symm q.1)) O := by
    simpa using (((ContinuousLinearMap.compL ℂ _ _ _).bilinearRestrictScalars ℝ ℝ).contDiff
      |>.comp_contDiffOn ((hK hKE fun x hx ↦ (hUb hx).1).clm_inverse hKEinv)).clm_apply
      ((((ContinuousLinearMap.compL ℂ _ _ _).bilinearRestrictScalars ℝ ℝ).contDiff
        |>.comp_contDiffOn hB).clm_apply (hK hKF fun x hx ↦ (hUb hx).2))
  refine ⟨U, hφ1, fun q ↦ (LF.arrowCongr LE).symm ((KE (e.symm q.1)).inverse ∘L
      ContinuousLinearMap.adjoint ((LE.arrowCongr LF) (A q)) ∘L KF (e.symm q.1)),
    ((LF.arrowCongr LE).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      hmid, fun q hq w ↦ ?_⟩
  simpa using (continuousLinearMapAt_sectionSymbolAdjoint_apply (hUb hq.1.2).1 (hUb hq.1.2).2 LE
    LF (hKEs _ (hUb hq.1.2).1) (hKFs _ (hUb hq.1.2).2) (hKEinv q hq) (hAs q hq.1.2) w).symm

/-- *The adjoint of a smooth homogeneous symbol is a smooth homogeneous symbol.* Let {lean}`E` and
{lean}`F` be smooth complex vector bundles whose fibres carry Hermitian inner products depending
smoothly on the base point, that is, whose underlying real inner products make them smooth
Riemannian bundles. If {lean}`s` is a smooth positively homogeneous
$`\operatorname{Hom}(E, F)`-valued symbol of degree {lean}`m`, its fibrewise adjoints
$`s(x, \xi)^\dagger` form a smooth positively homogeneous $`\operatorname{Hom}(F, E)`-valued symbol
of degree {lean}`m`.
-/
theorem sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) :
    sectionSymbolAdjoint V W s ∈ sectionHomogeneousCotangentSymbols n W F V E m :=
  mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix
    (fun x ↦ by
      have := VectorBundle.finiteDimensional ℂ V E x
      have := VectorBundle.finiteDimensional ℂ W F x
      simp [sectionSymbolAdjoint_eq, apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs x])
    (fun x ξ c hc ↦ by
      have := VectorBundle.finiteDimensional ℂ V E x
      have := VectorBundle.finiteDimensional ℂ W F x
      rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq,
        apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc,
        map_smulₛₗ, Complex.conj_ofReal])
    fun x₀ _ he ↦ exists_contDiffOn_sectionSymbolAdjoint_frameMatrix hs hE hF x₀ he

end Smooth

/-! ### The Gram symbol and the modulus -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Where $`s(x, \xi)` is injective, the Gram symbol $`s(x, \xi)^\dagger s(x, \xi)` is positive and
injective.
-/
theorem isPositive_and_injective_sectionSymbolAdjoint_comp_self {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hinj : Function.Injective (s x ξ)) :
    (sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ).IsPositive ∧
      Function.Injective (sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, LinearMap.coe_comp, LinearMap.adjoint_comp_self_injective_iff]
  exact ⟨LinearMap.isPositive_adjoint_comp_self _, hinj⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The modulus.* At a nonzero covector, the square root $`(s^\dagger s)^{1/2}` of the Gram symbol
is the modulus $`|s(x, \xi)| = \sqrt{s(x, \xi)^\dagger s(x, \xi)}` ({name}`LinearMap.operatorAbs`).
-/
theorem sectionSymbolRpow_sectionSymbolAdjoint_comp_self_half_eq_operatorAbs {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (1 / 2) x ξ =
      (s x ξ).operatorAbs := by
  have := FiniteDimensional.completeSpace ℂ (E x)
  -- The power `1/2` is the square root, and `|s| = √(s† s)`.
  rw [sectionSymbolRpow_of_ne_zero _ hξ, ← CFC.sqrt_eq_rpow]
  simp [sectionSymbolAdjoint_eq, ← LinearMap.toContinuousLinearMap_operatorAbs]

section Smooth

variable [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- *The powers of the Gram symbol are smooth homogeneous symbols.* Let {lean}`E` and {lean}`F` be
smooth complex vector bundles with Hermitian fibres depending smoothly on the base point. If a
smooth positively homogeneous $`\operatorname{Hom}(E, F)`-valued symbol {lean}`s` of degree
{lean}`m` is injective at every nonzero covector, the real powers $`(s^\dagger s)^z` of its Gram
symbol form a smooth positively homogeneous $`\operatorname{Hom}(E, E)`-valued symbol of degree
$`2 m z`. For $`z = 1/2` this is the modulus $`|s|`
({name}`TauCeti.sectionSymbolRpow_sectionSymbolAdjoint_comp_self_half_eq_operatorAbs`). -/
theorem sectionSymbolRpow_sectionSymbolAdjoint_comp_self_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) (z : ℝ) :
    sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) z ∈
      sectionHomogeneousCotangentSymbols n V E V E (2 * m * z) := by
  rw [show 2 * m * z = (m + m) * z by ring]
  exact sectionSymbolRpow_mem_sectionHomogeneousCotangentSymbols
    (comp_mem_sectionHomogeneousCotangentSymbols
      (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hs hE hF) hs)
    (fun x ξ hξ ↦ isPositive_and_injective_sectionSymbolAdjoint_comp_self (hinj x ξ hξ)) hE z

end Smooth

end Adjoint

end TauCeti
