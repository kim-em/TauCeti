/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Metric
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.LinearAlgebra.CliffordAlgebra.Classification
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Four
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew-adjoint negative Clifford modules on real inner product spaces

Let $`W` be a finite-dimensional real module over a Clifford algebra {name}`CliffordAlgebra` $`Q`
whose quadratic space admits a finite orthogonal basis squaring to $`-1`. Averaging any
positive-definite symmetric bilinear form on $`W` ({name}`TauCeti.exists_posDef_quadraticForm`) over
the finite signed monomial group produces an invariant metric on $`W` making every Clifford vector
act skew-adjointly ({name}`AlgHom.exists_posDef_isSymm_isSkewAdjoint_map_cliffordAlgebraι`). Any
real inner product space $`E` of the same finite dimension is isometric to $`(W, B)`
({name}`TauCeti.exists_linearEquiv_inner_eq_of_posDef`), so conjugating the representation
transports the Clifford module to $`E` with skew-adjoint vector actions
({forward}`AlgHom.exists_linearEquiv_inner_conjAlgEquiv_map_cliffordAlgebraι_left`).

Evaluating such a representation on an orthogonal family of vectors squaring to $`-1` yields an
$`\iota`-indexed family of linear operators $`A_i` from $`E` to $`E` (as $`\mathbb{R}`-linear maps)
satisfying $`A_i^2 = -I`, $`A_i A_j + A_j A_i = 0` for $`i \ne j`, and
$`\langle A_i x, y\rangle_{\mathbb{R}} = -\langle x, A_i y\rangle_{\mathbb{R}}`, bundled here as
{forward}`TauCeti.SkewAdjointCliffordSystem` ι E. Each $`A_i` is a linear isometry equivalence of
$`E`, sends every vector $`x` into $`(\mathbb{R} \cdot x)^{\perp}`, and maps any unit vector $`x` to
an orthonormal family $`i \mapsto A_i x` in $`(\mathbb{R} \cdot x)^{\perp}` — an orthonormal basis
when $`\dim E = |\iota| + 1`
({forward}`TauCeti.SkewAdjointCliffordSystem.orthonormalBasisOrthogonal`). Conversely, given any
basis $`b` of $`(M, Q)` consisting of pairwise $`Q`-orthogonal vectors squaring to $`-1`, any
{forward}`TauCeti.SkewAdjointCliffordSystem` on $`I` and $`E` lifts via the universal property to a
skew-adjoint {name}`CliffordAlgebra` $`Q`-module structure on $`E`
({forward}`TauCeti.SkewAdjointCliffordSystem.toCliffordAlgHom`).

Finally, combining this metric transport with the classification isomorphisms
$`\operatorname{Cliff}(0, 1) \cong M_1(\mathbb{C})`,
$`\operatorname{Cliff}(0, 3) \cong M_1(\mathbb{H}) \times M_1(\mathbb{H})` and
$`\operatorname{Cliff}(0, 7) \cong M_8(\mathbb{R}) \times M_8(\mathbb{R})` from
{name}`TauCeti.realClifford_classification` produces a
{forward}`TauCeti.SkewAdjointCliffordSystem` indexed by {name}`Fin` $`n` on every real inner
product space $`E` of dimension $`n + 1` for $`n \in \{0, 1, 3, 7\}`
({forward}`TauCeti.nonempty_skewAdjointCliffordSystem_of_finrank_eq_succ`).

The same averaging also yields the unbundled form used for the sphere frames of
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.Sphere.Parallelizable`: a continuous-linear
{name}`CliffordAlgebra` representation on $`E` by skew-symmetric operators
({forward}`AlgHom.exists_skew_map_cliffordAlgebraι_of_finrank_eq`), hence $`q` pairwise
anticommuting skew-symmetric continuous linear operators squaring to $`-1`
({forward}`AlgHom.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq`), and for
$`n \in \{0, 1, 3, 7\}` such a family of $`n` operators on any $`(n + 1)`-dimensional real inner
product space ({forward}`TauCeti.exists_skew_sq_neg_id_anticommute_clm`).

## Main definitions

* {forward}`TauCeti.SkewAdjointCliffordSystem`: an $`\iota`-indexed family of pairwise anticommuting
  skew-adjoint complex structures on a real inner product space $`E`.
* {forward}`TauCeti.SkewAdjointCliffordSystem.isometryEquiv`: each generator as a
  {name}`LinearIsometryEquiv`.
* {forward}`TauCeti.SkewAdjointCliffordSystem.ofSkewAdjointAlgHom`: restriction of a skew-adjoint
  negative Clifford module to an orthogonal family of $`-1`-vectors.
* {forward}`TauCeti.SkewAdjointCliffordSystem.toCliffordAlgHom`: extension of an $`I`-indexed system
  along a $`-1`-orthogonal basis $`b`, a {name}`Module.Basis` of $`M` over $`\mathbb{R}` indexed by
  $`I` to a skew-adjoint representation of {name}`CliffordAlgebra` $`Q`.
* {forward}`TauCeti.SkewAdjointCliffordSystem.orthonormalBasisOrthogonal`: the orthonormal basis
  $`i \mapsto A_i x` of $`(\mathbb{R} \cdot x)^{\perp}` at a unit vector $`x \in E` when
  $`\dim E = |\iota| + 1`.

## Main results

* {forward}`AlgHom.exists_linearEquiv_inner_conjAlgEquiv_map_cliffordAlgebraι_left`: every
  finite-dimensional real module over a negative-definite Clifford algebra conjugates to a
  skew-adjoint module on any real inner product space of the same dimension.
* {forward}`TauCeti.SkewAdjointCliffordSystem.orthonormal_op`: at a unit vector $`x`,
  $`i \mapsto \operatorname{op}(i, x)` for $`S` is orthonormal.
* {forward}`TauCeti.nonempty_skewAdjointCliffordSystem_of_finrank_eq_succ`: a real inner product
  space of dimension $`n + 1` admits a {forward}`TauCeti.SkewAdjointCliffordSystem` indexed by
  {name}`Fin` $`n` on $`E` when $`n \in \{0, 1, 3, 7\}`.
* {forward}`AlgHom.exists_skew_map_cliffordAlgebraι_of_finrank_eq`: if {name}`CliffordAlgebra` $`Q`
  (for $`Q` with a finite orthogonal $`-1`-basis) has a finite-dimensional real module $`W`, then
  any finite-dimensional real inner product space $`E` of equal {name}`Module.finrank` admits an
  algebra homomorphism from {name}`CliffordAlgebra` $`Q` to the continuous $`\mathbb{R}`-linear
  endomorphisms of $`E` under which every vector acts skew-symmetrically.
* {forward}`AlgHom.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq`: if
  $`\operatorname{Cliff}(0, q)` has a finite-dimensional real module $`W`, then any
  finite-dimensional real inner product space $`E` of equal {name}`Module.finrank` admits $`q`
  pairwise anticommuting skew-symmetric continuous linear endomorphisms squaring to $`-1`.
* {forward}`TauCeti.exists_skew_sq_neg_id_anticommute_clm`: for $`n \in \{0, 1, 3, 7\}`, every
  $`(n + 1)`-dimensional real inner product space admits $`n` pairwise anticommuting skew-symmetric
  continuous linear endomorphisms squaring to $`-1`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §§4–5.
* A. Hatcher, _Vector Bundles and K-Theory_, §1.1 (orthogonal multiplications and tangent frames on
  $`S^1`, $`S^3`, and $`S^7`).
-/

public section

noncomputable section

open CliffordAlgebra Module TauCeti
open scoped InnerProductSpace Quaternion

namespace AlgHom

/-- Any finite-dimensional real module over a Clifford algebra whose quadratic space has a finite
orthogonal basis squaring to $`-1` is conjugate, along a linear equivalence into any real inner
product space {lean}`E` of the same finite dimension, to a representation in which every Clifford
vector acts skew-adjointly. -/
theorem exists_linearEquiv_inner_conjAlgEquiv_map_cliffordAlgebraι_left
    {M W E : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ W)
    {I : Type*} [_root_.Finite I] (b : Module.Basis I ℝ M)
    (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hQ : ∀ i, Q (b i) = -1)
    (hdim : finrank ℝ W = finrank ℝ E) :
    ∃ φ : W ≃ₗ[ℝ] E, ∀ (v : M) (x y : E),
      ⟪((φ.conjAlgEquiv ℝ).toAlgHom.comp ρ) (ι Q v) x, y⟫_ℝ =
        -⟪x, ((φ.conjAlgEquiv ℝ).toAlgHom.comp ρ) (ι Q v) y⟫_ℝ := by
  obtain ⟨Q₀, hQ₀⟩ := TauCeti.exists_posDef_quadraticForm ℝ W
  obtain ⟨B, hBpos, hBsymm, hskew⟩ :=
    ρ.exists_posDef_isSymm_isSkewAdjoint_map_cliffordAlgebraι b hb hQ hQ₀
  obtain ⟨φ, hφ⟩ := TauCeti.exists_linearEquiv_inner_eq_of_posDef hdim hBpos hBsymm
  refine ⟨φ, fun v x y ↦ ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply_apply]
  conv_lhs => rw [← φ.apply_symm_apply y, hφ]
  conv_rhs => rw [← φ.apply_symm_apply x, hφ]
  simpa only [Pi.neg_apply, map_neg] using hskew v (φ.symm x) (φ.symm y)

/-- If {lean}`CliffordAlgebra Q`, where {lean}`Q` has a finite orthogonal basis squaring to $`-1`,
admits a finite-dimensional real module {lean}`W`, then any finite-dimensional real inner product
space {lean}`E` of equal {name}`finrank` admits an algebra homomorphism
{lean}`CliffordAlgebra Q →ₐ[ℝ] (E →L[ℝ] E)` under which every vector acts skew-symmetrically. -/
theorem exists_skew_map_cliffordAlgebraι_of_finrank_eq
    {M W E : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ W)
    {I : Type*} [_root_.Finite I] (b : Module.Basis I ℝ M)
    (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hQ : ∀ i, Q (b i) = -1)
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E) :
    ∃ σ : CliffordAlgebra Q →ₐ[ℝ] (E →L[ℝ] E),
      ∀ (v : M) (x y : E), ⟪σ (ι Q v) x, y⟫_ℝ = -⟪x, σ (ι Q v) y⟫_ℝ := by
  let w := Module.finBasis ℝ W
  let Q₀ : QuadraticForm ℝ W :=
    (QuadraticMap.weightedSumSquares ℝ (1 : Fin (Module.finrank ℝ W) → ℝ)).comp
      w.equivFun.toLinearMap
  have hQ₀ : Q₀.PosDef :=
    ((QuadraticMap.posDef_weightedSumSquares_iff _).mpr fun _ ↦ zero_lt_one).comp
      w.equivFun.toLinearMap w.equivFun.injective
  obtain ⟨B, hBpos, hBsymm, hBskew⟩ :=
    ρ.exists_posDef_isSymm_isSkewAdjoint_map_cliffordAlgebraι b hb hQ hQ₀
  -- Equip `W` with the averaged positive-definite symmetric form, then transport to `E`.
  let core : InnerProductSpace.Core ℝ W :=
    { inner x y := B x y
      conj_inner_symm x y := by simpa using hBsymm.eq y x
      re_inner_nonneg x := by simpa using hBpos.nonneg x
      add_left x y z := by simp
      smul_left x y r := by simp
      definite x hx := hBpos.anisotropic x (by simpa using hx) }
  let := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  have hinner (x y : W) : inner ℝ x y = B x y := (rfl)
  let U : W ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ E) (finCongr hdim)
  let conjU : Module.End ℝ W ≃ₐ[ℝ] Module.End ℝ E := U.toLinearEquiv.conjAlgEquiv ℝ
  refine ⟨(Module.End.toContinuousLinearMap E).toAlgHom.comp (conjU.toAlgHom.comp ρ),
    fun v x y ↦ ?_⟩
  have hskewv : B (ρ (ι Q v) (U.symm x)) (U.symm y) = -B (U.symm x) (ρ (ι Q v) (U.symm y)) := by
    simpa only [Pi.neg_apply, map_neg] using hBskew v (U.symm x) (U.symm y)
  have happly (z : E) :
      ((Module.End.toContinuousLinearMap E).toAlgHom.comp (conjU.toAlgHom.comp ρ)) (ι Q v) z =
        U (ρ (ι Q v) (U.symm z)) := by
    simp [conjU]
  rw [happly, happly]
  calc
    ⟪U (ρ (ι Q v) (U.symm x)), y⟫_ℝ = ⟪U (ρ (ι Q v) (U.symm x)), U (U.symm y)⟫_ℝ := by
      rw [U.apply_symm_apply]
    _ = B (ρ (ι Q v) (U.symm x)) (U.symm y) := by rw [U.inner_map_map, hinner]
    _ = -B (U.symm x) (ρ (ι Q v) (U.symm y)) := hskewv
    _ = -⟪U (U.symm x), U (ρ (ι Q v) (U.symm y))⟫_ℝ := by rw [U.inner_map_map, hinner]
    _ = -⟪x, U (ρ (ι Q v) (U.symm y))⟫_ℝ := by rw [U.apply_symm_apply]

/-- If $`\operatorname{Cliff}(0, q)` admits a finite-dimensional real module {lean}`W`, then any
finite-dimensional real inner product space {lean}`E` of equal {name}`finrank` admits {lean}`q`
pairwise anticommuting skew-symmetric continuous linear endomorphisms squaring to $`-1`. -/
theorem exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq {q : ℕ}
    {W E : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : CliffordAlgebra (realCliffordForm 0 q) →ₐ[ℝ] Module.End ℝ W)
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E) :
    ∃ A : Fin q → (E →L[ℝ] E),
      (∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ) ∧
      (∀ i x, A i (A i x) = -x) ∧
      (∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0) := by
  let b : Module.Basis (Fin (0 + q)) ℝ (Fin (0 + q) → ℝ) := Pi.basisFun ℝ (Fin (0 + q))
  have hb : ∀ i j, i ≠ j → (realCliffordForm 0 q).IsOrtho (b i) (b j) := fun i j hij ↦ by
    simpa [b] using isOrtho_realCliffordForm_single hij 1 1
  have hQ : ∀ i, realCliffordForm 0 q (b i) = -1 := fun i ↦ by
    simp [b]
  obtain ⟨σ, hσ⟩ := ρ.exists_skew_map_cliffordAlgebraι_of_finrank_eq b hb hQ hdim
  let e : Fin q → Fin (0 + q) := Fin.cast (Nat.zero_add q).symm
  refine ⟨fun i ↦ σ (ι (realCliffordForm 0 q) (b (e i))), fun i ↦ hσ _, fun i x ↦ ?_,
    fun i j hij x ↦ ?_⟩
  · have hsq := congrArg (fun T : E →L[ℝ] E ↦ T x)
      (σ.map_cliffordAlgebraι_mul_self_of_eq_neg_one (hQ (e i)))
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using hsq
  · have heij : e i ≠ e j := fun h ↦ hij ((Fin.cast_injective _) h)
    have hanti := congrArg (fun T : E →L[ℝ] E ↦ T x)
      (σ.map_cliffordAlgebraι_anticommute_of_isOrtho (hb (e i) (e j) heij))
    simpa only [add_apply, mul_apply_eq_comp, zero_apply] using hanti


end AlgHom

namespace TauCeti

/-! ### Skew-adjoint Clifford generator systems on real inner product spaces -/

/-- An {name}`ι`-indexed system of pairwise anticommuting skew-adjoint complex structures on a real
inner product space {lean}`E`: linear endomorphisms $`\operatorname{op} i` satisfying
$`\operatorname{op}(i, \operatorname{op}(i, x)) = -x`,
$`\operatorname{op}(i, \operatorname{op}(j, x)) + \operatorname{op}(j, \operatorname{op}(i, x)) = 0`
for $`i \ne j`, and
$`\langle \operatorname{op}(i, x), y\rangle_{\mathbb{R}} = -\langle x, \operatorname{op}(i, y)\rangle_{\mathbb{R}}`.

These are the generator families of modules over negative-definite real Clifford algebras equipped
with an invariant inner product
({forward (full := TauCeti.SkewAdjointCliffordSystem.ofSkewAdjointAlgHom)}`ofSkewAdjointAlgHom`,
{forward (full := TauCeti.SkewAdjointCliffordSystem.toCliffordAlgHom)}`toCliffordAlgHom`). -/
@[ext]
structure SkewAdjointCliffordSystem (ι E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  /-- The $`i`-th skew-adjoint Clifford generator on {lean}`E`. -/
  op : ι → E →ₗ[ℝ] E
  /-- Each generator squares to $`-1`. -/
  op_op_self (i : ι) (x : E) : op i (op i x) = -x
  /-- Distinct generators anticommute. -/
  op_op_add_swap {i j : ι} (hij : i ≠ j) (x : E) : op i (op j x) + op j (op i x) = 0
  /-- Each generator is skew-adjoint with respect to the inner product on {lean}`E`. -/
  inner_op_left (i : ι) (x y : E) : ⟪op i x, y⟫_ℝ = -⟪x, op i y⟫_ℝ

namespace SkewAdjointCliffordSystem

section General

variable {ι ι' E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (S : SkewAdjointCliffordSystem ι E)

attribute [simp] op_op_self

/-- As a linear map composition, each generator squares to {lean}`-(LinearMap.id : E →ₗ[ℝ] E)`. -/
@[simp]
theorem op_comp_op (i : ι) : (S.op i).comp (S.op i) = -LinearMap.id :=
  LinearMap.ext (S.op_op_self i)

/-- In the endomorphism ring {lean}`Module.End ℝ E`, each generator squares to $`-1`. -/
@[simp]
theorem op_mul_op (i : ι) : S.op i * S.op i = -1 :=
  LinearMap.ext (S.op_op_self i)

/-- Distinct generators anticommute on vectors. -/
theorem op_anticomm {i j : ι} (hij : i ≠ j) (x : E) :
    S.op i (S.op j x) = -S.op j (S.op i x) :=
  eq_neg_of_add_eq_zero_left (S.op_op_add_swap hij x)

/-- Distinct generators anticommute in {lean}`Module.End ℝ E`. -/
theorem op_mul_op_add_swap {i j : ι} (hij : i ≠ j) :
    S.op i * S.op j + S.op j * S.op i = 0 :=
  LinearMap.ext (S.op_op_add_swap hij)

/-- Moving a generator to the left slot of the inner product negates it. -/
theorem inner_op_right (i : ι) (x y : E) : ⟪x, S.op i y⟫_ℝ = -⟪S.op i x, y⟫_ℝ := by
  rw [S.inner_op_left, neg_neg]

/-- Each generator preserves the inner product of {lean}`E`. -/
@[simp]
theorem inner_op_op (i : ι) (x y : E) : ⟪S.op i x, S.op i y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [S.inner_op_left, S.op_op_self, inner_neg_right, neg_neg]

/-- Each generator preserves norms on {lean}`E`. -/
@[simp]
theorem norm_op (i : ι) (x : E) : ‖S.op i x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, S.inner_op_op]

/-- Every vector is orthogonal to its image under a generator. -/
@[simp]
theorem inner_self_op (i : ι) (x : E) : ⟪x, S.op i x⟫_ℝ = 0 := by
  have h := S.inner_op_left i x x
  rw [real_inner_comm] at h
  linarith

/-- Symmetric form of {name}`inner_self_op`: {lean}`⟪S.op i x, x⟫_ℝ = 0`. -/
@[simp]
theorem inner_op_self (i : ι) (x : E) : ⟪S.op i x, x⟫_ℝ = 0 := by
  rw [real_inner_comm, S.inner_self_op]

/-- For every $`x : E`, {lean}`S.op i x` lies in the orthogonal complement {lean}`(ℝ ∙ x)ᗮ`. -/
@[simp]
theorem mem_orthogonal_span_singleton (i : ι) (x : E) : S.op i x ∈ (ℝ ∙ x)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (S.inner_self_op i x)

/-- Distinct generators send any vector {lean}`x` to pairwise orthogonal vectors. -/
theorem inner_op_eq_zero_of_ne {i j : ι} (hij : i ≠ j) (x : E) : ⟪S.op i x, S.op j x⟫_ℝ = 0 := by
  have h₁ : ⟪S.op i x, S.op j x⟫_ℝ = -⟪x, S.op i (S.op j x)⟫_ℝ := S.inner_op_left i x (S.op j x)
  have h₂ : ⟪S.op i x, S.op j x⟫_ℝ = -⟪x, S.op j (S.op i x)⟫_ℝ := by
    rw [real_inner_comm, S.inner_op_left j x (S.op i x)]
  have hsum : ⟪x, S.op i (S.op j x)⟫_ℝ + ⟪x, S.op j (S.op i x)⟫_ℝ = 0 := by
    rw [← inner_add_right, S.op_op_add_swap hij x, inner_zero_right]
  linarith

/-- Each generator upgraded to a linear isometry equivalence of {lean}`E`, with inverse
{lean}`-S.op i`. -/
def isometryEquiv (i : ι) : E ≃ₗᵢ[ℝ] E where
  toLinearMap := S.op i
  invFun := -S.op i
  left_inv x := by simp
  right_inv x := by simp
  norm_map' := S.norm_op i

/-- Applying {lean}`S.isometryEquiv i` agrees with {lean}`S.op i`. -/
@[simp]
theorem isometryEquiv_apply (i : ι) (x : E) : S.isometryEquiv i x = S.op i x := by
  rfl

/-- The inverse of {lean}`S.isometryEquiv i` acts as {lean}`-S.op i`. -/
@[simp]
theorem isometryEquiv_symm_apply (i : ι) (x : E) : (S.isometryEquiv i).symm x = -S.op i x := by
  rfl

/-- Reindexing a {name}`SkewAdjointCliffordSystem` along an equivalence of index types. -/
def reindex (e : ι' ≃ ι) : SkewAdjointCliffordSystem ι' E where
  op i := S.op (e i)
  op_op_self i := S.op_op_self (e i)
  op_op_add_swap hij := S.op_op_add_swap (e.injective.ne hij)
  inner_op_left i := S.inner_op_left (e i)

/-- Generators of {lean}`S.reindex e` are obtained by precomposing the index with {lean}`e`. -/
@[simp]
theorem reindex_op (e : ι' ≃ ι) (i : ι') : (S.reindex e).op i = S.op (e i) := by
  rfl

/-- Transporting a {name}`SkewAdjointCliffordSystem` along a linear isometry equivalence of ambient
inner product spaces. -/
def map (f : E ≃ₗᵢ[ℝ] E') : SkewAdjointCliffordSystem ι E' where
  op i := f.toLinearEquiv.conj (S.op i)
  op_op_self i x := by simp [LinearEquiv.conj_apply_apply]
  op_op_add_swap hij x := by
    simp [LinearEquiv.conj_apply_apply, ← map_add, S.op_op_add_swap hij]
  inner_op_left i x y := by
    simp only [LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    conv_lhs => rw [← f.apply_symm_apply y, f.inner_map_map]
    conv_rhs => rw [← f.apply_symm_apply x, f.inner_map_map]
    exact S.inner_op_left i (f.symm x) (f.symm y)

/-- Generators of {lean}`S.map f` act by conjugating {lean}`S.op i` with {lean}`f`. -/
@[simp]
theorem map_op_apply (f : E ≃ₗᵢ[ℝ] E') (i : ι) (x : E') :
    (S.map f).op i x = f (S.op i (f.symm x)) := by
  simp [map]

/-- The empty {name}`SkewAdjointCliffordSystem` on any real inner product space. -/
def empty [IsEmpty ι] : SkewAdjointCliffordSystem ι E where
  op := isEmptyElim
  op_op_self := isEmptyElim
  op_op_add_swap {i} := isEmptyElim i
  inner_op_left := isEmptyElim

instance [IsEmpty ι] : Unique (SkewAdjointCliffordSystem ι E) where
  default := empty
  uniq _ := by ext i; exact isEmptyElim i

/-! ### Orthonormal families and bases on $`(\mathbb{R} \cdot x)^{\perp}` -/

/-- At any unit vector $`x \in E`, the vectors {lean}`S.op` applied to $`i` and {lean}`x` form an
orthonormal family in {lean}`E`.
-/
theorem orthonormal_op {x : E} (hx : ‖x‖ = 1) : Orthonormal ℝ fun i ↦ S.op i x :=
  ⟨fun i ↦ by rw [S.norm_op, hx], fun {_ _} hij ↦ S.inner_op_eq_zero_of_ne hij x⟩

/-- The vector {lean}`S.op i x` bundled as an element of {lean}`(ℝ ∙ x)ᗮ`. -/
def orthogonalVec (i : ι) (x : E) : (ℝ ∙ x)ᗮ :=
  ⟨S.op i x, S.mem_orthogonal_span_singleton i x⟩

/-- Coercing {lean}`S.orthogonalVec i x` back to {lean}`E` recovers {lean}`S.op i x`. -/
@[simp]
theorem coe_orthogonalVec (i : ι) (x : E) : (S.orthogonalVec i x : E) = S.op i x := by
  rfl

/-- Reindexing {lean}`S` reindexes {name}`orthogonalVec`. -/
@[simp]
theorem reindex_orthogonalVec (e : ι' ≃ ι) (i : ι') (x : E) :
    (S.reindex e).orthogonalVec i x = S.orthogonalVec (e i) x := by
  ext
  simp

/-- At any unit vector $`x \in E`, the vectors {lean}`S.orthogonalVec` applied to $`i` and {lean}`x`
form an orthonormal family in {lean}`(ℝ ∙ x)ᗮ`. -/
theorem orthonormal_orthogonalVec {x : E} (hx : ‖x‖ = 1) :
    Orthonormal ℝ fun i ↦ S.orthogonalVec i x := by
  refine ⟨fun i ↦ ?_, fun {_ _} hij ↦ ?_⟩
  · simp only [← Submodule.norm_coe, coe_orthogonalVec, S.norm_op, hx]
  · simp only [Submodule.coe_inner, coe_orthogonalVec]
    exact S.inner_op_eq_zero_of_ne hij x

/-- When $`\dim E = |\iota| + 1`, the vectors {lean}`S.op` applied to $`i` and {lean}`x` at any unit
vector $`x \in E` form an orthonormal basis of the hyperplane {lean}`(ℝ ∙ x)ᗮ`. -/
def orthonormalBasisOrthogonal [Fintype ι] (hdim : finrank ℝ E = Fintype.card ι + 1)
    {x : E} (hx : ‖x‖ = 1) : OrthonormalBasis ι ℝ (ℝ ∙ x)ᗮ :=
  have : Fact (finrank ℝ E = Fintype.card ι + 1) := ⟨hdim⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (Fintype.card ι)
  have hon := S.orthonormal_orthogonalVec hx
  have hfin : finrank ℝ (ℝ ∙ x)ᗮ = Fintype.card ι :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  have hspan : finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ S.orthogonalVec i x)) =
      finrank ℝ (ℝ ∙ x)ᗮ :=
    (finrank_span_eq_card hon.linearIndependent).trans hfin.symm
  OrthonormalBasis.mk hon (Submodule.eq_top_of_finrank_eq hspan).ge

/-- The {lean}`i`-th basis vector of {lean}`S.orthonormalBasisOrthogonal` is
{lean}`S.orthogonalVec i x`. -/
@[simp]
theorem orthonormalBasisOrthogonal_apply [Fintype ι] (hdim : finrank ℝ E = Fintype.card ι + 1)
    {x : E} (hx : ‖x‖ = 1) (i : ι) :
    S.orthonormalBasisOrthogonal hdim hx i = S.orthogonalVec i x := by
  rw [orthonormalBasisOrthogonal, OrthonormalBasis.coe_mk]

/-- Coerced to {lean}`E`, the {lean}`i`-th basis vector of {lean}`S.orthonormalBasisOrthogonal` is
{lean}`S.op i x`. -/
theorem coe_orthonormalBasisOrthogonal_apply [Fintype ι] (hdim : finrank ℝ E = Fintype.card ι + 1)
    {x : E} (hx : ‖x‖ = 1) (i : ι) :
    ((S.orthonormalBasisOrthogonal hdim hx i : (ℝ ∙ x)ᗮ) : E) = S.op i x := by
  rw [orthonormalBasisOrthogonal_apply, coe_orthogonalVec]

/-- The {lean}`i`-th coordinate of $`w \in (\mathbb{R} \cdot x)^{\perp}` in
{lean}`S.orthonormalBasisOrthogonal` is the ambient inner product {lean}`⟪S.op i x, w⟫_ℝ`. -/
@[simp]
theorem orthonormalBasisOrthogonal_repr_apply [Fintype ι] (hdim : finrank ℝ E = Fintype.card ι + 1)
    {x : E} (hx : ‖x‖ = 1) (w : (ℝ ∙ x)ᗮ) (i : ι) :
    (S.orthonormalBasisOrthogonal hdim hx).repr w i = ⟪S.op i x, (w : E)⟫_ℝ := by
  rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, coe_orthonormalBasisOrthogonal_apply]

/-- Reconstructing a vector in {lean}`(ℝ ∙ x)ᗮ` from its coordinates {lean}`c : EuclideanSpace ℝ ι`
gives {lean}`∑ i, c.ofLp i • S.op i x` in {lean}`E`. -/
@[simp]
theorem coe_orthonormalBasisOrthogonal_repr_symm_apply [Fintype ι]
    (hdim : finrank ℝ E = Fintype.card ι + 1) {x : E} (hx : ‖x‖ = 1)
    (c : EuclideanSpace ℝ ι) :
    (((S.orthonormalBasisOrthogonal hdim hx).repr.symm c : (ℝ ∙ x)ᗮ) : E) =
      ∑ i, c.ofLp i • S.op i x := by
  rw [← OrthonormalBasis.sum_repr_symm, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, coe_orthonormalBasisOrthogonal_apply]

end General

/-! ### Comparison with negative-definite Clifford modules -/

section CliffordModule

variable {I M E : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating a skew-adjoint Clifford-algebra representation on a pairwise {lean}`Q`-orthogonal
family of vectors squaring to $`-1` produces a {name}`SkewAdjointCliffordSystem`. -/
def ofSkewAdjointAlgHom (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ E) (v : I → M)
    (hortho : ∀ {i j}, i ≠ j → Q.IsOrtho (v i) (v j)) (hQ : ∀ i, Q (v i) = -1)
    (hskew : ∀ i (x y : E), ⟪ρ (ι Q (v i)) x, y⟫_ℝ = -⟪x, ρ (ι Q (v i)) y⟫_ℝ) :
    SkewAdjointCliffordSystem I E where
  op i := ρ (ι Q (v i))
  op_op_self i x := by
    rw [← mul_apply_eq_comp, comp_ι_sq_scalar ρ, hQ i, map_neg, map_one,
      LinearMap.neg_apply, one_apply_eq_self]
  op_op_add_swap hij x := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearMap.add_apply, ← map_mul ρ, ← map_mul ρ,
      ← map_add ρ, ι_mul_ι_add_swap_of_isOrtho (hortho hij), map_zero, LinearMap.zero_apply]
  inner_op_left := hskew

/-- The {lean}`i`-th generator of {name}`ofSkewAdjointAlgHom` is {lean}`ρ (ι Q (v i))`. -/
@[simp]
theorem ofSkewAdjointAlgHom_op (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ E) (v : I → M)
    (hortho : ∀ {i j}, i ≠ j → Q.IsOrtho (v i) (v j)) (hQ : ∀ i, Q (v i) = -1)
    (hskew : ∀ i (x y : E), ⟪ρ (ι Q (v i)) x, y⟫_ℝ = -⟪x, ρ (ι Q (v i)) y⟫_ℝ) (i : I) :
    (ofSkewAdjointAlgHom ρ v hortho hQ hskew).op i = ρ (ι Q (v i)) := by
  rfl

/-- Extending an {lean}`I`-indexed {name}`SkewAdjointCliffordSystem` along a pairwise
{lean}`Q`-orthogonal basis {lean}`b : Module.Basis I ℝ M` of vectors squaring to $`-1` gives a
representation of {lean}`CliffordAlgebra Q` on {lean}`E`. -/
def toCliffordAlgHom (S : SkewAdjointCliffordSystem I E) (b : Module.Basis I ℝ M)
    (hb : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j)) (hQ : ∀ i, Q (b i) = -1) :
    CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ E :=
  CliffordAlgebra.lift Q ⟨b.constr ℝ S.op,
    (CliffordAlgebra.forall_mul_self_eq_iff (isUnit_of_invertible (2 : Module.End ℝ E)) _).mpr <|
      b.ext fun i ↦ b.ext fun j ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
          LinearMap.mul_apply', LinearMap.flip_apply, Module.Basis.constr_basis,
          LinearMap.compr₂_apply, QuadraticMap.polarBilin_apply_apply,
          Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
        by_cases hij : i = j
        · subst hij
          rw [S.op_mul_op, QuadraticMap.polar_self, hQ, two_nsmul, add_smul, neg_smul, one_smul]
        · rw [S.op_mul_op_add_swap hij, (hb hij).polar_eq_zero, zero_smul]⟩

/-- {lean}`S.toCliffordAlgHom b hb hQ` acts on {lean}`ι Q v` as {lean}`b.constr ℝ S.op v`. -/
@[simp]
theorem toCliffordAlgHom_ι (S : SkewAdjointCliffordSystem I E) (b : Module.Basis I ℝ M)
    (hb : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j)) (hQ : ∀ i, Q (b i) = -1) (v : M) :
    S.toCliffordAlgHom b hb hQ (ι Q v) = b.constr ℝ S.op v :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- On the {lean}`i`-th basis vector {lean}`b i`,
{name}`TauCeti.SkewAdjointCliffordSystem.toCliffordAlgHom` of $`S` recovers {lean}`S.op i`. -/
theorem toCliffordAlgHom_ι_basis (S : SkewAdjointCliffordSystem I E) (b : Module.Basis I ℝ M)
    (hb : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j)) (hQ : ∀ i, Q (b i) = -1) (i : I) :
    S.toCliffordAlgHom b hb hQ (ι Q (b i)) = S.op i := by
  simp

/-- Every Clifford vector acts skew-adjointly under {name}`toCliffordAlgHom`. -/
theorem inner_toCliffordAlgHom_ι_left (S : SkewAdjointCliffordSystem I E)
    (b : Module.Basis I ℝ M) (hb : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j))
    (hQ : ∀ i, Q (b i) = -1) (v : M) (x y : E) :
    ⟪S.toCliffordAlgHom b hb hQ (ι Q v) x, y⟫_ℝ =
      -⟪x, S.toCliffordAlgHom b hb hQ (ι Q v) y⟫_ℝ := by
  rw [toCliffordAlgHom_ι, b.constr_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply,
    sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, S.inner_op_left,
    mul_neg]

end CliffordModule

end SkewAdjointCliffordSystem

/-! ### Concrete skew-adjoint Clifford systems in dimensions $`1`, $`2`, $`4`, and $`8` -/

/-- Any finite-dimensional real module {lean}`W` over {lean}`CliffordAlgebra (realCliffordForm 0 q)`
yields a {lean}`SkewAdjointCliffordSystem (Fin q) E` on every real inner product space {lean}`E` of
the same finite dimension. -/
theorem nonempty_skewAdjointCliffordSystem_of_algHom_realClifford {q : ℕ} {W E : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : CliffordAlgebra (realCliffordForm 0 q) →ₐ[ℝ] Module.End ℝ W)
    (hdim : finrank ℝ W = finrank ℝ E) :
    Nonempty (SkewAdjointCliffordSystem (Fin q) E) := by
  let b := Pi.basisFun ℝ (Fin (0 + q))
  have hb : ∀ i j, i ≠ j → (realCliffordForm 0 q).IsOrtho (b i) (b j) := fun i j hij ↦ by
    simpa only [b, Pi.basisFun_apply] using isOrtho_realCliffordForm_single hij 1 1
  have hQ : ∀ i, realCliffordForm 0 q (b i) = -1 := fun i ↦ by
    simp [b]
  obtain ⟨φ, hφ⟩ :=
    ρ.exists_linearEquiv_inner_conjAlgEquiv_map_cliffordAlgebraι_left b hb hQ hdim
  exact ⟨(SkewAdjointCliffordSystem.ofSkewAdjointAlgHom ((φ.conjAlgEquiv ℝ).toAlgHom.comp ρ) b
    (fun hij ↦ hb _ _ hij) hQ fun i ↦ hφ (b i)).reindex (finCongr (Nat.zero_add q).symm)⟩

/-- Every $`2`-dimensional real inner product space admits a $`1`-generator skew-adjoint Clifford
system. -/
theorem nonempty_skewAdjointCliffordSystem_of_finrank_eq_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : finrank ℝ E = 2) :
    Nonempty (SkewAdjointCliffordSystem (Fin 1) E) := by
  have : Fact (finrank ℝ E = 1 + 1) := ⟨hE⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 1
  obtain ⟨e⟩ := realClifford_classification_of_residue_eq_one 0 1
    (by rw [realCliffordResidue_def])
  let ρ : CliffordAlgebra (realCliffordForm 0 1) →ₐ[ℝ] Module.End ℝ ℂ :=
    (Algebra.lmul ℝ ℂ).comp ((Matrix.finOneAlgEquiv ℝ ℂ).symm.toAlgHom.comp e.toAlgHom)
  exact nonempty_skewAdjointCliffordSystem_of_algHom_realClifford ρ
    (Complex.finrank_real_complex.trans hE.symm)

/-- Every $`4`-dimensional real inner product space admits a $`3`-generator skew-adjoint Clifford
system. -/
theorem nonempty_skewAdjointCliffordSystem_of_finrank_eq_four {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : finrank ℝ E = 4) :
    Nonempty (SkewAdjointCliffordSystem (Fin 3) E) := by
  have : Fact (finrank ℝ E = 3 + 1) := ⟨hE⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 3
  obtain ⟨e⟩ := realClifford_classification_of_residue_eq_three 0 3
    (by rw [realCliffordResidue_def])
  let ρ : CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] Module.End ℝ ℍ[ℝ] :=
    (Algebra.lmul ℝ ℍ[ℝ]).comp
      ((Matrix.finOneAlgEquiv ℝ ℍ[ℝ]).symm.toAlgHom.comp
        ((AlgHom.fst ℝ _ _).comp e.toAlgHom))
  exact nonempty_skewAdjointCliffordSystem_of_algHom_realClifford ρ
    (Quaternion.finrank_eq_four.trans hE.symm)

private theorem nonempty_cliffordModule_zero_seven :
    Nonempty (CliffordAlgebra (realCliffordForm 0 7) →ₐ[ℝ] Module.End ℝ (Fin 8 → ℝ)) := by
  obtain ⟨e⟩ := realClifford_classification_of_residue_eq_seven 0 7
    (by rw [realCliffordResidue_def])
  exact ⟨(Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 8)).toAlgHom.comp
    ((AlgHom.fst ℝ (Matrix (Fin 8) (Fin 8) ℝ) (Matrix (Fin 8) (Fin 8) ℝ)).comp e.toAlgHom)⟩

/-- Every $`8`-dimensional real inner product space admits a $`7`-generator skew-adjoint Clifford
system. -/
theorem nonempty_skewAdjointCliffordSystem_of_finrank_eq_eight {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : finrank ℝ E = 8) :
    Nonempty (SkewAdjointCliffordSystem (Fin 7) E) := by
  have : Fact (finrank ℝ E = 7 + 1) := ⟨hE⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 7
  obtain ⟨ρ⟩ := nonempty_cliffordModule_zero_seven
  have hW : finrank ℝ (Fin 8 → ℝ) = 8 := by simp
  exact nonempty_skewAdjointCliffordSystem_of_algHom_realClifford ρ (hW.trans hE.symm)

/-- Every real inner product space of dimension $`n + 1` with $`n \in \{0, 1, 3, 7\}` admits an
{lean}`n`-generator skew-adjoint Clifford system. -/
theorem nonempty_skewAdjointCliffordSystem_of_finrank_eq_succ {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hE : finrank ℝ E = n + 1)
    (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    Nonempty (SkewAdjointCliffordSystem (Fin n) E) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨SkewAdjointCliffordSystem.empty⟩
  · exact nonempty_skewAdjointCliffordSystem_of_finrank_eq_two hE
  · exact nonempty_skewAdjointCliffordSystem_of_finrank_eq_four hE
  · exact nonempty_skewAdjointCliffordSystem_of_finrank_eq_eight hE

/-! ### Anticommuting skew-symmetric continuous linear operators -/

private noncomputable def cliffordModuleZeroOne :
    CliffordAlgebra (realCliffordForm 0 1) →ₐ[ℝ] Module.End ℝ ℂ :=
  (Algebra.lmul ℝ ℂ).comp realCliffordZeroOneEquivComplex.toAlgHom

private noncomputable def cliffordModuleZeroThree :
    CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] Module.End ℝ ℍ[ℝ] :=
  (Algebra.lmul ℝ ℍ[ℝ]).comp
    ((AlgHom.fst ℝ ℍ[ℝ] ℍ[ℝ]).comp realCliffordZeroThreeEquivQuaternionProd.toAlgHom)

/-- For $`n \in \{0, 1, 3, 7\}`, every $`(n + 1)`-dimensional real inner product space {lean}`E`
admits {lean}`n` pairwise anticommuting skew-symmetric continuous linear endomorphisms squaring to
$`-1`. For $`n \in \{1, 3, 7\}`, these arise from the real Clifford algebras
$`\operatorname{Cliff}(0, 1)`, isomorphic as an $`\mathbb{R}`-algebra to $`\mathbb{C}`,
$`\operatorname{Cliff}(0, 3)`, isomorphic as an $`\mathbb{R}`-algebra to
$`\mathbb{H} \times \mathbb{H}`, and $`\operatorname{Cliff}(0, 7)`, isomorphic as an
$`\mathbb{R}`-algebra to $`M_8(\mathbb{R}) \times M_8(\mathbb{R})`. -/
theorem exists_skew_sq_neg_id_anticommute_clm {n : ℕ}
    (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : Module.finrank ℝ E = n + 1) :
    ∃ A : Fin n → (E →L[ℝ] E),
      (∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ) ∧
      (∀ i x, A i (A i x) = -x) ∧
      (∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0) := by
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_finrank_pos (by rw [hE]; exact Nat.succ_pos n)
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · exact cliffordModuleZeroOne.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq
      (Complex.finrank_real_complex.trans hE.symm)
  · exact cliffordModuleZeroThree.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq
      (Quaternion.finrank_eq_four.trans hE.symm)
  · obtain ⟨ρ⟩ := nonempty_cliffordModule_zero_seven
    exact ρ.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq
      ((by rw [Module.finrank_fin_fun] : Module.finrank ℝ (Fin 8 → ℝ) = 8).trans hE.symm)

end TauCeti
