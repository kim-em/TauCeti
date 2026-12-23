/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tight interlacing for compressions

Let $`T` be a symmetric operator on a finite-dimensional inner product space $`E` of dimension $`n`,
with decreasing eigenvalues $`\theta_0 \ge \cdots \ge \theta_{n-1}`, and let $`S` be its compression
along a linear isometry $`\iota : F \to E` from a space of dimension $`m`, so that
$`\langle S(x), x\rangle = \langle T(\iota(x)), \iota(x)\rangle`, with eigenvalues
$`\eta_0 \ge \cdots \ge \eta_{m-1}`. Cauchy interlacing
({name}`LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry` and its primed form) gives
$`\theta_i \ge \eta_i \ge \theta_{n-m+i}`. The interlacing is _tight_ when, for some $`k`,
$`\eta_i = \theta_i` for $`i < k` and $`\eta_i = \theta_{n-m+i}` for $`i \ge k`. In that case the
range of $`\iota` is invariant under $`T`, and $`T` acts on it as $`S`: $`T(\iota(x)) = \iota(S(x))`
({forward}`LinearMap.IsSymmetric.apply_isometry_eq_of_eigenvalues_eq`).

The argument runs through the eigenvectors $`v_i` of $`S`. For $`i < k`, the vectors $`\iota v_j`
with $`\eta_j > \eta_i` are, by induction, as many orthonormal eigenvectors of $`T` as $`T` has
eigenvalues above $`\eta_i`, so they span that part of the spectrum; $`\iota v_i` is orthogonal to
them and has Rayleigh quotient $`\eta_i`, which forces it to be an eigenvector for $`\eta_i`
({forward}`LinearMap.apply_eq_smul_of_inner_eq_zero_of_eigenbasis`). The indices $`i \ge k` are the
same argument for $`-T`, with the eigenvalues read in reverse.

## Main results

* {forward}`LinearMap.apply_eq_smul_of_inner_eq_zero_of_eigenbasis`: a vector orthogonal to as many
  orthonormal eigenvectors with eigenvalues above $`c` as there are eigenvalues above $`c`, with
  Rayleigh quotient $`c`, is an eigenvector for $`c`.
* {forward}`LinearMap.apply_eq_smul_of_re_inner_eq_of_antitone`: in an orthonormal family whose
  Rayleigh quotients agree with the leading sorted eigenvalues, the leading members are
  eigenvectors.
* {forward}`LinearMap.IsSymmetric.apply_isometry_eq_of_eigenvalues_eq`: tight interlacing makes the
  range of the isometry invariant.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012,
  Theorem 2.5.1 (iv) and its proof, pp. 26–27.
-/

public section

open Module (finrank)
open scoped InnerProductSpace Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n m : ℕ}

/-- Let {lean}`w` be an orthonormal eigenbasis of {lean}`S` with real eigenvalues {lean}`μ`, and let
{lean}`f` be an orthonormal family of eigenvectors of {lean}`S` with eigenvalues above {lean}`c`, at
least as many as the eigenvalues $`\mu_i > c`. If {lean}`x` is orthogonal to the family and
$`\operatorname{re} \langle S(x), x\rangle = c \|x\|^2`, then $`S x = c \cdot x`. -/
theorem LinearMap.apply_eq_smul_of_inner_eq_zero_of_eigenbasis
    (S : E →ₗ[𝕜] E) (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ}
    (hw : ∀ i, S (w i) = (μ i : 𝕜) • w i) {c : ℝ} {κ : Type*} [Fintype κ] {f : κ → E}
    (hf : Orthonormal 𝕜 f) (hfS : ∀ j, ∃ ν, c < ν ∧ S (f j) = (ν : 𝕜) • f j)
    (hcard : #{i | c < μ i} ≤ Fintype.card κ) {x : E} (hx : ∀ j, ⟪f j, x⟫_𝕜 = 0)
    (hSx : RCLike.re ⟪S x, x⟫_𝕜 = c * ‖x‖ ^ 2) : S x = (c : 𝕜) • x := by
  classical
  have := Module.Finite.of_basis w.toBasis
  -- The family spans the eigenvectors of `w` with eigenvalues above `c`.
  have hle : Submodule.span 𝕜 (Set.range f) ≤ w.spanIndices ↑({i | c < μ i} : Finset (Fin n)) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨j, rfl⟩
      obtain ⟨ν, hν, hSf⟩ := hfS j
      refine w.mem_spanIndices_iff.mpr fun i hi ↦ ?_
      have h := w.repr_apply_of_eigenbasis S (μ := fun i ↦ (μ i : 𝕜)) hw (f j) i
      rw [hSf, map_smul, PiLp.smul_apply, smul_eq_mul] at h
      have hne : (ν : 𝕜) - μ i ≠ 0 := by
        rw [← RCLike.ofReal_sub, RCLike.ofReal_ne_zero, sub_ne_zero]
        have hi : μ i ≤ c := by simpa using hi
        exact (hi.trans_lt hν).ne'
      exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self])).resolve_left hne
  have heq := Submodule.eq_of_le_of_finrank_le hle <| by
    rw [w.finrank_spanIndices, finrank_span_eq_card hf.linearIndependent]
    exact hcard
  -- Hence `x` has no component on the eigenvectors with eigenvalues above `c`.
  refine S.apply_eq_smul_of_re_inner_eq_of_eigenbasis w hw (s := {i | μ i ≤ c})
    (fun _ hi ↦ hi) (w.mem_spanIndices_iff.mpr fun i hi ↦ ?_) hSx
  have hortho : Submodule.span 𝕜 (Set.range f) ⟂ Submodule.span 𝕜 {x} :=
    Submodule.isOrtho_span.mpr <| by
      rintro _ ⟨j, rfl⟩ _ rfl
      exact hx j
  rw [w.repr_apply_apply]
  exact hortho.inner_eq (heq ▸ w.mem_spanIndices_of_mem (by simpa using hi))
    (Submodule.mem_span_singleton_self x)

/-- Let {lean}`b` be an orthonormal eigenbasis of {lean}`T` with antitone real eigenvalues
{lean}`θ`, and {lean}`u` an orthonormal family with Rayleigh quotients {lean}`η`. If
$`\eta_i = \theta_i` for every $`i < k`, then each {lean}`u i` with $`i < k` is an eigenvector of
{lean}`T` for $`\eta_i`. -/
theorem LinearMap.apply_eq_smul_of_re_inner_eq_of_antitone
    (T : E →ₗ[𝕜] E) (b : OrthonormalBasis (Fin n) 𝕜 E) {θ : Fin n → ℝ} (hθ : Antitone θ)
    (hb : ∀ l, T (b l) = (θ l : 𝕜) • b l) {u : Fin m → E} (hu : Orthonormal 𝕜 u)
    {η : Fin m → ℝ} (hη : ∀ i, RCLike.re ⟪T (u i), u i⟫_𝕜 = η i) {k : ℕ}
    (hk : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i → η i = θ j)
    (i : Fin m) (hi : (i : ℕ) < k) : T (u i) = (η i : 𝕜) • u i := by
  classical
  have := Module.Finite.of_basis b.toBasis
  have hmn : m ≤ n := by
    simpa [Module.finrank_eq_card_basis b.toBasis] using
      hu.linearIndependent.fintype_card_le_finrank
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  set j : Fin n := ⟨i, i.isLt.trans_le hmn⟩
  have hc : η i = θ j := hk i j hi rfl
  -- The members `u i'` with `η i' > η i` come before `u i`, and are eigenvectors by induction.
  refine T.apply_eq_smul_of_inner_eq_zero_of_eigenbasis b hb
    (f := fun i' : {i' : Fin m // i' < i ∧ η i < η i'} ↦ u i')
    (hu.comp _ Subtype.val_injective)
    (fun ⟨i', hi'i, hηi'⟩ ↦ ⟨η i', hηi', ih i' hi'i ((Fin.lt_def.mp hi'i).trans hi)⟩)
    ?_ (fun ⟨_, hi'i, _⟩ ↦ hu.inner_eq_zero hi'i.ne) (by rw [hη, hu.norm_eq_one, one_pow, mul_one])
  -- An eigenvalue `θ l > η i = θ j` has `l < j`, and `θ l` is the Rayleigh quotient of `u l`.
  have hlt {l : Fin n} (hl : η i < θ l) : (l : ℕ) < i := by
    by_contra h
    exact (hθ (Fin.mk_le_mk.mpr (not_lt.mp h))).not_gt (hc ▸ hl)
  rw [← Fintype.card_subtype]
  refine Fintype.card_le_of_injective
    (fun l ↦ ⟨⟨l, (hlt l.property).trans i.isLt⟩, hlt l.property, ?_⟩) fun l l' h ↦ ?_
  · rw [hk ⟨l, (hlt l.property).trans i.isLt⟩ l ((hlt l.property).trans hi) rfl]
    exact l.property
  · simp only [Subtype.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Fin.ext h)

namespace LinearMap.IsSymmetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 F] {T : E →ₗ[𝕜] E} {S : F →ₗ[𝕜] F}

/-- *Tight interlacing for a compression.* Let {lean}`S` be the compression of the symmetric
operator {lean}`T` along a linear isometry {lean}`ι`. If for some {lean}`k` the sorted eigenvalues
satisfy $`\eta_i = \theta_i` for $`i < k` and $`\eta_i = \theta_{n-m+i}` for $`i \ge k`, then
{lean}`T (ι x) = ι (S x)`: the range of {lean}`ι` is invariant under {lean}`T`, which acts on it as
{lean}`S`. -/
theorem apply_isometry_eq_of_eigenvalues_eq (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = m) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) (k : ℕ)
    (hup : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i →
      hS.eigenvalues hF i = hT.eigenvalues hE j)
    (hlow : ∀ (i : Fin m) (j : Fin n), k ≤ (i : ℕ) → (j : ℕ) = i + (n - m) →
      hS.eigenvalues hF i = hT.eigenvalues hE j) (x : F) :
    T (ι x) = ι (S x) := by
  set v := hS.eigenvectorBasis hF
  set η := hS.eigenvalues hF
  set b := hT.eigenvectorBasis hE
  set θ := hT.eigenvalues hE
  have hmn : m ≤ n := hF ▸ hE ▸ ι.toLinearMap.finrank_le_finrank_of_injective ι.injective
  have hu : Orthonormal 𝕜 (ι ∘ v) := v.orthonormal.comp_linearIsometry ι
  have hη (i : Fin m) : RCLike.re ⟪T (ι (v i)), ι (v i)⟫_𝕜 = η i := by
    rw [← hST, hS.apply_eigenvectorBasis, inner_smul_left, inner_self_eq_norm_sq_to_K,
      v.orthonormal.norm_eq_one i]
    simp [η]
  have heig (i : Fin m) : T (ι (v i)) = (η i : 𝕜) • ι (v i) := by
    by_cases hi : (i : ℕ) < k
    · exact T.apply_eq_smul_of_re_inner_eq_of_antitone b (hT.eigenvalues_antitone hE)
        (hT.apply_eigenvectorBasis hE) hu hη hup i hi
    -- The indices `i ≥ k` are the leading indices of `-T`, with both lists reversed.
    have h := (-T).apply_eq_smul_of_re_inner_eq_of_antitone (b.reindex Fin.revPerm)
      (θ := fun l ↦ -θ l.rev)
      (fun l l' h ↦ neg_le_neg (hT.eigenvalues_antitone hE (Fin.rev_le_rev.mpr h)))
      (fun l ↦ by simp [b, θ]) (hu.comp _ Fin.rev_injective) (η := fun i ↦ -η i.rev)
      (fun i ↦ by simp [hη]) (k := m - k)
      (fun i j hi hj ↦ by
        rw [hlow i.rev j.rev (by rw [Fin.val_rev]; omega)
          (by rw [Fin.val_rev, Fin.val_rev]; omega)])
      i.rev (by rw [Fin.val_rev]; omega)
    simpa using h
  have hext : T ∘ₗ ι.toLinearMap = ι.toLinearMap ∘ₗ S :=
    v.toBasis.ext fun i ↦ by simp [heig, v, η]
  exact LinearMap.congr_fun hext x

end LinearMap.IsSymmetric
