/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.Normed.Module.Alternating.Dual
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Comass of forms and mass of $`k`-vectors

Let $`E` be a finite-dimensional real inner product space. Mathlib equips the $`k`-vectors
$`\bigwedge^k E` with the Gram inner product,
$`\langle v_1 \land \cdots \land v_k, w_1 \land \cdots \land w_k\rangle = \det \langle v_j, w_i\rangle`,
so that $`\|v_1 \land \cdots \land v_k\|` is the $`k`-dimensional volume of the parallelepiped
spanned by the $`v_i`. This file relates that norm to the two norms of geometric measure theory.

* The _comass_ of a form $`\omega`, a continuous alternating $`k`-linear map from $`E` to $`F` over
  $`\mathbb{R}`, is the supremum of $`\|\omega v\|` over the families $`v` whose wedge
  $`v_1 \land \cdots \land v_k` has norm at most one. It is the native operator norm of $`\omega`:
  {forward}`ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti`. One direction is Hadamard's
  inequality {name}`exteriorPower.norm_ιMulti_le_prod_norm`; the other writes $`v` in an orthonormal
  basis of its span, where $`\omega` is a multiple of the determinant. Thus the operator norm used
  for the mass of currents is Federer's comass, and no second norm on forms is needed.
* The _mass_ of a $`k`-vector $`\xi` is the dual norm of the comass: the norm of $`\xi` as a
  functional on forms, through {name}`exteriorPower.formDualEquiv`. It agrees with the inner product
  norm on wedges of vectors ({forward}`exteriorPower.norm_formDualEquiv_ιMulti`) and is compared
  with it in general by $`\|\xi\| \le \|\xi\|_{\mathrm{mass}} \le \sqrt{\binom{n}{k}}\,\|\xi\|` with
  $`n = \operatorname{finrank}(\mathbb{R}, E)` ({forward}`exteriorPower.norm_le_norm_formDualEquiv`,
  {forward}`exteriorPower.norm_formDualEquiv_le`). Dually the comass of the form
  $`v \mapsto \langle \eta, v_1 \land \cdots \land v_k\rangle` is at most $`\|\eta\|`
  ({forward}`TauCeti.norm_alternatingFormEquiv_le`), with equality for simple $`\eta` and in degree
  one.
* The _Hilbert norm_ of a real form $`\varphi` is $`\sqrt{\langle}\varphi, \varphi\rangle` for the
  pointwise inner product of forms {name}`TauCeti.alternatingFormInner`, the norm of the $`k`-vector
  representing $`\varphi`. It is comparable with the comass by
  $`\|\varphi\| \le \sqrt{\langle \varphi, \varphi\rangle} \le \sqrt{\binom{n}{k}}\,\|\varphi\|`:
  the lower bound is the previous item, and the upper bound bounds
  $`\|\eta\|^2 = \langle \eta, \eta\rangle` by the mass of $`\eta` times the comass of its form.

## Main results

* {forward}`ContinuousAlternatingMap.le_opNorm_mul_norm_ιMulti`:
  $`\|\omega(v)\| \le \|\omega\| \cdot \|v_1 \land \cdots \land v_k\|`.
* {forward}`ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti`: the operator norm is the
  comass.
* {forward}`ContinuousAlternatingMap.norm_eq_norm_apply_orthonormalBasis`: the comass of a
  top-degree form is the norm of its value on an orthonormal basis, over $`\mathbb{R}` or
  $`\mathbb{C}`.
* {forward}`ContinuousAlternatingMap.norm_apply_eq_norm_apply_orthonormalBasis_span`: a form has
  values of the same norm on an orthonormal family and on any orthonormal basis of its span.
* {forward}`exteriorPower.norm_formDualEquiv_ιMulti`: the mass of a wedge of vectors is its volume.
* {forward}`exteriorPower.formVectorPairing`: the pairing of forms with $`k`-vectors as a continuous
  bilinear map.
* {forward}`exteriorPower.norm_le_norm_formDualEquiv`,
  {forward}`exteriorPower.norm_formDualEquiv_le`: the mass of $`k`-vectors is comparable with the
  inner product norm.
* {forward}`TauCeti.norm_alternatingFormEquiv_ιMulti`,
  {forward}`TauCeti.norm_alternatingFormEquiv_one`: the comass of the form of a simple $`k`-vector,
  or of any $`1`-vector, is its norm.
* {forward}`ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one`: in degree one, the Hilbert
  norm of a real form is its comass.
* {forward}`ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self`,
  {forward}`ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le`: comass and Hilbert norm of
  real forms are comparable,
  $`\|\varphi\| \le \sqrt{\langle \varphi, \varphi\rangle} \le \sqrt{\binom{n}{k}}\,\|\varphi\|`.

## References

* H. Federer, _Geometric Measure Theory_, §1.8.1.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousAlternatingMap

/-- *The comass of a top-degree form* is the norm of its value on any orthonormal basis {lean}`b`.
In particular a real top-degree form has comass $`|\omega b|`. -/
theorem norm_eq_norm_apply_orthonormalBasis {ι : Type*} [Fintype ι] (ω : E [⋀^ι]→L[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) : ‖ω‖ = ‖ω b‖ := by
  classical
  refine le_antisymm (ω.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_) ?_
  · obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 (ω v)
    have hgb : ‖g (ω b)‖ ≤ ‖ω b‖ :=
      (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
    calc ‖ω v‖ = ‖g (ω v)‖ := by simp [hgv]
      _ = ‖b.toBasis.det v‖ * ‖g (ω b)‖ := by
        rw [← norm_mul]
        simpa using congrArg norm
          ((g.compContinuousAlternatingMap ω).apply_eq_det_mul b.toBasis v)
      _ ≤ ‖ω b‖ * ∏ i, ‖v i‖ := by
        rw [mul_comm]
        gcongr
        exact b.norm_det_le_prod_norm v
  · simpa [b.norm_eq_one] using ω.le_opNorm b

end ContinuousAlternatingMap

end RCLike

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace ContinuousAlternatingMap

/-- The comass bound for real-valued forms:
$`|\omega(v)| \le \|\omega\| \cdot \|v_1 \land \cdots \land v_k\|`. -/
private theorem abs_apply_le_opNorm_mul_norm_ιMulti (ω : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    |ω v| ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by
  -- On the span `W` of an independent family `v`, with an orthonormal basis `b`, the form is
  -- `ω b` times the determinant in `b`, and the determinant of `v` has absolute value
  -- `‖v₁ ∧ ⋯ ∧ vₖ‖`.
  by_cases hv : LinearIndependent ℝ v
  swap
  · have hω : ω v = 0 := by
      simpa [coe_toAlternatingMap] using ω.toAlternatingMap.map_linearDependent v hv
    rw [hω, abs_zero]
    positivity
  set W := Submodule.span ℝ (Set.range v)
  let w : Fin k → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex
    (finCongr (by simpa using finrank_span_eq_card hv))
  let f : W [⋀^Fin k]→ₗ[ℝ] ℝ := ω.toAlternatingMap.compLinearMap W.subtype
  have hf : ω v = f b * b.toBasis.det w := by
    simpa [f, w, mul_comm] using DFunLike.congr_fun (f.eq_smul_basis_det b.toBasis) w
  have hb : |f b| ≤ ‖ω‖ := by
    have hbi (i : Fin k) : ‖(b i : E)‖ = 1 := by rw [Submodule.norm_coe, b.norm_eq_one]
    simpa [f, hbi] using ω.le_opNorm (fun i ↦ (b i : E))
  have hdet : |b.toBasis.det w| = ‖ιMulti ℝ k v‖ := by
    have hgram : Matrix.gram ℝ w = Matrix.gram ℝ v := by
      ext i j
      simp [Matrix.gram, w]
    rw [← Real.norm_eq_abs]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_ιMulti_sq, ← hgram, b.det_gram_eq_norm_det_sq w]
    simp
  rw [hf, abs_mul, ← hdet]
  gcongr

/-- The value of a form on $`(v_1, \ldots, v_k)` is bounded by its operator norm times the volume
$`\|v_1 \land \cdots \land v_k\|`, which may be much smaller than $`\|v_1\| \cdots \|v_k\|`. -/
theorem le_opNorm_mul_norm_ιMulti (ω : E [⋀^Fin k]→L[ℝ] F) (v : Fin k → E) :
    ‖ω v‖ ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (ω v)
  have hgω : ‖g.compContinuousAlternatingMap ω‖ ≤ ‖ω‖ :=
    (g.norm_compContinuousAlternatingMap_le ω).trans (mul_le_of_le_one_left (norm_nonneg ω) hg)
  calc ‖ω v‖ = g (ω v) := by simpa using hgv.symm
    _ ≤ |g.compContinuousAlternatingMap ω v| := le_abs_self _
    _ ≤ ‖g.compContinuousAlternatingMap ω‖ * ‖ιMulti ℝ k v‖ :=
      abs_apply_le_opNorm_mul_norm_ιMulti _ v
    _ ≤ ‖ω‖ * ‖ιMulti ℝ k v‖ := by gcongr

/-- *The operator norm of a form is its comass*: $`\|\omega\| \le C` exactly when
$`\|\omega v\| \le C \|v_1 \land \cdots \land v_k\|` for every family $`v`, so $`\|\omega\|` is the
supremum of $`\|\omega v\|` over the families whose wedge has norm at most one. -/
theorem opNorm_le_iff_le_mul_norm_ιMulti {ω : E [⋀^Fin k]→L[ℝ] F} {C : ℝ} (hC : 0 ≤ C) :
    ‖ω‖ ≤ C ↔ ∀ v : Fin k → E, ‖ω v‖ ≤ C * ‖ιMulti ℝ k v‖ := by
  refine ⟨fun h v ↦ (ω.le_opNorm_mul_norm_ιMulti v).trans (by gcongr), fun h ↦ ?_⟩
  exact ω.opNorm_le_bound hC fun v ↦ (h v).trans (by gcongr; exact norm_ιMulti_le_prod_norm v)

omit [FiniteDimensional ℝ E] in
/-- A form takes values of the same norm on an orthonormal family {lean}`u` and on any orthonormal
basis {lean}`c` of the span of {lean}`u`: both are orthonormal bases of that span. -/
theorem norm_apply_eq_norm_apply_orthonormalBasis_span {ι : Type*} [Fintype ι]
    (ω : E [⋀^ι]→L[ℝ] F) {u : ι → E} (hu : Orthonormal ℝ u)
    (c : OrthonormalBasis ι ℝ (Submodule.span ℝ (Set.range u))) :
    ‖ω u‖ = ‖ω fun i ↦ (c i : E)‖ := by
  let W := Submodule.span ℝ (Set.range u)
  let x : ι → W := fun i ↦ ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hx : Set.range x = Subtype.val ⁻¹' Set.range u := by
    ext ⟨y, hy⟩
    simp [x, Subtype.ext_iff]
  let b := OrthonormalBasis.mk (orthonormal_span hu)
    (by rw [hx, Submodule.span_span_coe_preimage])
  let ωW := ω.compContinuousLinearMap W.subtypeL
  have h := (ωW.norm_eq_norm_apply_orthonormalBasis b).symm.trans
    (ωW.norm_eq_norm_apply_orthonormalBasis c)
  simpa [ωW, b, Function.comp_def] using h

end ContinuousAlternatingMap

namespace TauCeti

/-- The comass of the form $`v \mapsto \langle \eta, v_1 \land \cdots \land v_k\rangle` is at most
the norm of {lean}`η`. -/
theorem norm_alternatingFormEquiv_le (η : ⋀[ℝ]^k E) : ‖alternatingFormEquiv E k η‖ ≤ ‖η‖ :=
  (alternatingFormEquiv E k η).opNorm_le_bound (norm_nonneg η) fun v ↦ by
    rw [alternatingFormEquiv_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_ιMulti_le_prod_norm v)

/-- *The comass of the form of a simple {lean}`k`-vector is its volume*: the form
$`v \mapsto \langle u_1 \land \cdots \land u_k, v_1 \land \cdots \land v_k\rangle` has comass
$`\|u_1 \land \cdots \land u_k\|`, so the bound {name}`TauCeti.norm_alternatingFormEquiv_le` is
attained. -/
@[simp]
theorem norm_alternatingFormEquiv_ιMulti (u : Fin k → E) :
    ‖alternatingFormEquiv E k (ιMulti ℝ k u)‖ = ‖ιMulti ℝ k u‖ := by
  refine le_antisymm (norm_alternatingFormEquiv_le _) ?_
  rcases (norm_nonneg (ιMulti ℝ k u)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h
  calc ‖ιMulti ℝ k u‖ * ‖ιMulti ℝ k u‖ = alternatingFormEquiv E k (ιMulti ℝ k u) u := by
        rw [alternatingFormEquiv_apply, real_inner_self_eq_norm_mul_norm]
    _ ≤ ‖alternatingFormEquiv E k (ιMulti ℝ k u) u‖ := Real.le_norm_self _
    _ ≤ _ := (alternatingFormEquiv E k (ιMulti ℝ k u)).le_opNorm_mul_norm_ιMulti u

/-- *In degree one, comass and Hilbert norm coincide*: for {lean}`η : ⋀[ℝ]^1 E`, the form
$`v \mapsto \langle \eta, v_1\rangle` has comass $`\|\eta\|`. -/
@[simp]
theorem norm_alternatingFormEquiv_one (η : ⋀[ℝ]^1 E) : ‖alternatingFormEquiv E 1 η‖ = ‖η‖ := by
  rw [← (oneEquiv ℝ E).symm_apply_apply η, oneEquiv_symm_apply, norm_alternatingFormEquiv_ιMulti]

/-- The linear map on $`\bigwedge^k E` induced by the form of a {lean}`k`-vector {lean}`a` is the
inner product with {lean}`a`. -/
theorem continuousAlternatingMapLinearEquiv_alternatingFormEquiv (a : ⋀[ℝ]^k E) :
    continuousAlternatingMapLinearEquiv ℝ E k ℝ (alternatingFormEquiv E k a) =
      innerₗ (⋀[ℝ]^k E) a := by
  ext v
  simp

end TauCeti

namespace exteriorPower

/-- A {lean}`k`-vector {lean}`ξ` pairs with the form
$`v \mapsto \langle \eta, v_1 \land \cdots \land v_k\rangle` to {lean}`⟪η, ξ⟫`. -/
@[simp]
theorem formDualEquiv_alternatingFormEquiv (ξ η : ⋀[ℝ]^k E) :
    formDualEquiv ℝ E k ξ (TauCeti.alternatingFormEquiv E k η) = ⟪η, ξ⟫ := by
  rw [formDualEquiv_apply, TauCeti.continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    innerₗ_apply_apply]

/-- The inner product pairing is bounded by the mass of {lean}`ξ` times the comass of the form
associated to {lean}`η`. -/
theorem inner_le_norm_formDualEquiv_mul (ξ η : ⋀[ℝ]^k E) :
    ⟪η, ξ⟫ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖TauCeti.alternatingFormEquiv E k η‖ := by
  rw [← formDualEquiv_alternatingFormEquiv]
  exact (Real.le_norm_self _).trans ((formDualEquiv ℝ E k ξ).le_opNorm _)

/-- The inner product norm of a {lean}`k`-vector is at most its mass, the norm of {lean}`ξ` as a
functional on forms. -/
theorem norm_le_norm_formDualEquiv (ξ : ⋀[ℝ]^k E) : ‖ξ‖ ≤ ‖formDualEquiv ℝ E k ξ‖ := by
  rcases (norm_nonneg ξ).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg (formDualEquiv ℝ E k ξ)
  refine le_of_mul_le_mul_right ?_ h
  calc ‖ξ‖ * ‖ξ‖ = ⟪ξ, ξ⟫ := real_inner_self_eq_norm_mul_norm ξ |>.symm
    _ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖TauCeti.alternatingFormEquiv E k ξ‖ :=
      inner_le_norm_formDualEquiv_mul ξ ξ
    _ ≤ ‖formDualEquiv ℝ E k ξ‖ * ‖ξ‖ := by gcongr; exact TauCeti.norm_alternatingFormEquiv_le ξ

/-- *The mass of a simple {lean}`k`-vector is its volume*: as a functional on forms,
$`v_1 \land \cdots \land v_k` has norm $`\|v_1 \land \cdots \land v_k\|`. -/
@[simp]
theorem norm_formDualEquiv_ιMulti (v : Fin k → E) :
    ‖formDualEquiv ℝ E k (ιMulti ℝ k v)‖ = ‖ιMulti ℝ k v‖ := by
  refine le_antisymm ?_ (norm_le_norm_formDualEquiv _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ω ↦ ?_
  rw [formDualEquiv_ιMulti_apply, mul_comm]
  exact ω.le_opNorm_mul_norm_ιMulti v

/-- The mass of a {lean}`k`-vector is at most $`\sqrt{\binom{n}{k}}` times its inner product norm,
where $`n = \operatorname{finrank}(\mathbb{R}, E)`. -/
theorem norm_formDualEquiv_le (ξ : ⋀[ℝ]^k E) :
    ‖formDualEquiv ℝ E k ξ‖ ≤ √((finrank ℝ E).choose k) * ‖ξ‖ := by
  set B := (stdOrthonormalBasis ℝ E).exteriorPower k
  -- Each vector of the orthonormal basis `B` of `⋀ᵏ E` is a wedge of vectors, so has mass one.
  have hB (s) : ‖formDualEquiv ℝ E k (B s)‖ = 1 := by
    have : B s = ιMulti_family ℝ k (stdOrthonormalBasis ℝ E) s := by
      rw [← B.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, coe_basis,
        OrthonormalBasis.coe_toBasis]
    rw [← B.norm_eq_one s, this, ιMulti_family, norm_formDualEquiv_ιMulti]
  have hcard : Fintype.card (Set.powersetCard (Fin (finrank ℝ E)) k) = (finrank ℝ E).choose k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  -- Cauchy–Schwarz and Parseval bound the `ℓ¹` norm of the coefficients of `ξ` in `B`.
  have hsum : ∑ s, |⟪B s, ξ⟫| ≤ √((finrank ℝ E).choose k) * ‖ξ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ξ), ← B.sum_sq_norm_inner_right ξ,
      ← Real.sqrt_mul (by positivity), ← hcard]
    refine Real.le_sqrt_of_sq_le ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s ↦ |⟪B s, ξ⟫|)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω ↦ ?_
  have hω (s) : |formDualEquiv ℝ E k (B s) ω| ≤ ‖ω‖ := by
    simpa [hB, Real.norm_eq_abs] using (formDualEquiv ℝ E k (B s)).le_opNorm ω
  calc ‖formDualEquiv ℝ E k ξ ω‖ = |∑ s, ⟪B s, ξ⟫ * formDualEquiv ℝ E k (B s) ω| := by
        conv_lhs => rw [← B.sum_repr' ξ]
        simp [Real.norm_eq_abs]
    _ ≤ ∑ s, |⟪B s, ξ⟫| * ‖ω‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [abs_mul]
      gcongr
      exact hω s
    _ = (∑ s, |⟪B s, ξ⟫|) * ‖ω‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

/-- The pairing $`\langle\omega, \xi\rangle` of a real {lean}`k`-form with a {lean}`k`-vector, with
$`\langle\omega, v_1 \land \cdots \land v_k\rangle = \omega(v_1, \ldots, v_k)`
({forward}`exteriorPower.formVectorPairing_ιMulti`), as a continuous bilinear map. For fixed $`\xi`
it is the functional $`\operatorname{formDualEquiv}(\mathbb{R}, E, k, \xi)` whose norm is the mass
of $`\xi`. -/
noncomputable def formVectorPairing : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (formDualEquiv ℝ E k).toLinearMap).flip

/-- The pairing of a form with {lean}`ξ` is the evaluation of {lean}`formDualEquiv ℝ E k ξ`. -/
theorem formVectorPairing_apply (ω : E [⋀^Fin k]→L[ℝ] ℝ) (ξ : ⋀[ℝ]^k E) :
    formVectorPairing ω ξ = formDualEquiv ℝ E k ξ ω := by
  simp [formVectorPairing]

/-- A form pairs with the wedge $`v_1 \land \cdots \land v_k` to its value at $`(v_1, \ldots, v_k)`.
-/
@[simp]
theorem formVectorPairing_ιMulti (ω : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    formVectorPairing ω (ιMulti ℝ k v) = ω v := by
  simp [formVectorPairing_apply]

end exteriorPower

namespace TauCeti

/-- The norm of a {lean}`k`-vector {lean}`η` is at most $`\sqrt{\binom{n}{k}}` times the comass of
its form $`v \mapsto \langle \eta, v_1 \land \cdots \land v_k\rangle`, where
$`n = \operatorname{finrank}(\mathbb{R}, E)`. -/
theorem norm_le_sqrt_choose_mul_norm_alternatingFormEquiv (η : ⋀[ℝ]^k E) :
    ‖η‖ ≤ √((finrank ℝ E).choose k) * ‖alternatingFormEquiv E k η‖ := by
  rcases (norm_nonneg η).eq_or_lt with h | h
  · rw [← h]
    positivity
  refine le_of_mul_le_mul_right ?_ h
  calc ‖η‖ * ‖η‖ = ⟪η, η⟫ := (real_inner_self_eq_norm_mul_norm η).symm
    _ ≤ ‖formDualEquiv ℝ E k η‖ * ‖alternatingFormEquiv E k η‖ :=
      inner_le_norm_formDualEquiv_mul η η
    _ ≤ √((finrank ℝ E).choose k) * ‖η‖ * ‖alternatingFormEquiv E k η‖ := by
      gcongr
      exact norm_formDualEquiv_le η
    _ = √((finrank ℝ E).choose k) * ‖alternatingFormEquiv E k η‖ * ‖η‖ := by ring

end TauCeti

namespace ContinuousAlternatingMap

open TauCeti

/-- *Comass is at most the Hilbert norm*: a real form has comass at most
$`\sqrt{\langle}\varphi, \varphi\rangle`, its norm for the pointwise inner product of forms. -/
theorem norm_le_sqrt_alternatingFormInner_self (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    ‖φ‖ ≤ √(alternatingFormInner E k φ φ) := by
  rw [sqrt_alternatingFormInner_self]
  simpa using norm_alternatingFormEquiv_le ((alternatingFormEquiv E k).symm φ)

/-- *The Hilbert norm is at most $`\sqrt{\binom{n}{k}}` times the comass*: a real {lean}`k`-form on
a space of dimension $`n` satisfies
$`\sqrt{\langle \varphi, \varphi\rangle} \le \sqrt{\binom{n}{k}}\,\|\varphi\|`. -/
theorem sqrt_alternatingFormInner_self_le (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    √(alternatingFormInner E k φ φ) ≤ √((finrank ℝ E).choose k) * ‖φ‖ := by
  rw [sqrt_alternatingFormInner_self]
  simpa using norm_le_sqrt_choose_mul_norm_alternatingFormEquiv ((alternatingFormEquiv E k).symm φ)

/-- In degree one, the $`1`-vector representing a real $`1`-form has norm equal to the comass of
the form. -/
@[simp]
theorem norm_alternatingFormEquiv_symm_one (φ : E [⋀^Fin 1]→L[ℝ] ℝ) :
    ‖(alternatingFormEquiv E 1).symm φ‖ = ‖φ‖ := by
  rw [← norm_alternatingFormEquiv_one, LinearEquiv.apply_symm_apply]

/-- *In degree one, the Hilbert norm of a real form is its comass*:
$`\sqrt{\langle}\varphi, \varphi\rangle = \|\varphi\|` for every real $`1`-form {lean}`φ`. -/
@[simp]
theorem sqrt_alternatingFormInner_self_one (φ : E [⋀^Fin 1]→L[ℝ] ℝ) :
    √(alternatingFormInner E 1 φ φ) = ‖φ‖ := by
  rw [sqrt_alternatingFormInner_self, norm_alternatingFormEquiv_symm_one]

end ContinuousAlternatingMap
