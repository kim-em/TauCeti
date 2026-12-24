/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.Calculus.Conformal.Liouville
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitions between conformal charts

Let $`\varphi` and $`\psi` be partial diffeomorphisms from a manifold $`M` into a real inner product
space $`F`. Say that they are _conformally related_ at a point $`x` of both sources if the
pulled-back inner products agree up to a factor $`\rho`:

$`\langle D\psi(x) u, D\psi(x) v\rangle = \rho \langle D\varphi(x) u, D\varphi(x) v\rangle` for all
tangent vectors $`u`, $`v` at $`x`.

When $`F` is nontrivial, such a factor is automatically positive
({forward}`PartialDiffeomorph.pos_of_inner_mfderiv`).

This is the case for any two _conformal Euclidean charts_ of a Riemannian metric $`g`, that is,
charts in which $`g` is a positive multiple of the pulled-back inner product of $`F`, as produced
for a locally conformally flat metric by
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Chart")}`Bundle.ContMDiffRiemannianMetric.IsLocallyConformallyFlat.exists_partialDiffeomorph_ball`.

At such a point the transition $`z \mapsto \psi(\varphi^{-1}(z))` scales inner products by $`\rho`
at $`\varphi x` ({forward}`PartialDiffeomorph.inner_fderiv_comp_symm`), so it is conformal there
({forward}`PartialDiffeomorph.conformalAt_comp_symm`). This holds in every dimension. In dimension
at least $`3`, Liouville's theorem
({name}`TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt`) then makes the
transition the restriction of a Möbius transformation: on a connected open subset $`W` of both
sources on which $`\varphi` and $`\psi` are conformally related and $`C^3`, there are $`r > 0`, a
linear isometry $`A` of $`F` and a vector $`a` such that either $`\psi = r \cdot A \varphi + a` on
$`W`, or $`\psi = r \cdot A(\operatorname{inversion}(b, 1, \varphi)) + a` on $`W` for a point
$`b \notin \varphi '' W`
({forward}`PartialDiffeomorph.exists_eq_smul_linearIsometry_add_or_inversion_of_inner_mfderiv`). For
the conformal charts of a Riemannian metric, the conformal factors of the charts are automatically
positive ({forward}`Bundle.ContMDiffRiemannianMetric.pos_of_inner_eq_mul_inner_mfderiv`) and the
hypothesis is satisfied
({forward}`Bundle.ContMDiffRiemannianMetric.exists_eq_smul_linearIsometry_add_or_inversion_of_inner_eq`).

This is the transition theorem for the conformal atlas of a locally conformally flat manifold of
dimension at least $`3`: its conformal charts differ by Möbius transformations, which is what makes
the analytic continuation of a conformal chart along paths, and hence the developing map,
possible. In dimension $`2` the transitions are only holomorphic or antiholomorphic.

## Main results

* {forward}`PartialDiffeomorph.inner_fderiv_comp_symm`: the transition between conformally related
  partial diffeomorphisms scales inner products by the relating factor.
* {forward}`PartialDiffeomorph.pos_of_inner_mfderiv`: the relating factor is positive when $`F` is
  nontrivial.
* {forward}`PartialDiffeomorph.conformalAt_comp_symm`: such a transition is conformal.
* {forward}`PartialDiffeomorph.exists_eq_smul_linearIsometry_add_or_inversion_of_inner_mfderiv`: in
  dimension at least $`3`, on a connected open set the transition is a similarity or a similarity
  composed with an inversion.
* {forward}`Bundle.ContMDiffRiemannianMetric.exists_eq_smul_linearIsometry_add_or_inversion_of_inner_eq`:
  the same for two conformal Euclidean charts of a Riemannian metric.
* {forward}`Bundle.ContMDiffRiemannianMetric.pos_of_inner_eq_mul_inner_mfderiv`: the conformal
  factor of a conformal Euclidean chart of a Riemannian metric is positive.

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Section 10 (Theorem 10.4 and the developing map of a locally conformally flat manifold).
* R. Schoen and S.-T. Yau, _Conformally flat manifolds, Kleinian groups and scalar curvature_,
  Invent. Math. 92 (1988), 47–71.
-/

public section

open Bundle Set
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : WithTop ℕ∞}

namespace PartialDiffeomorph

/-- *Transitions between conformally related charts scale inner products.* If two partial
diffeomorphisms {lean}`φ`, {lean}`ψ` into a real inner product space {lean}`F` satisfy
$`\langle D\psi(x) u, D\psi(x) v\rangle = \rho \langle D\varphi(x) u, D\varphi(x) v\rangle` at a
point {lean}`x` of both sources, then the derivative of the transition
$`z \mapsto \psi(\varphi^{-1}(z))` at {lean}`φ x` multiplies inner products by {lean}`ρ`.
-/
theorem inner_fderiv_comp_symm (φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : n ≠ 0) {x : M}
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) {ρ : ℝ}
    (hρ : ∀ u v : TangentSpace I x,
      ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x v⟫_ℝ =
        ρ * ⟪mfderiv I 𝓘(ℝ, F) φ x u, mfderiv I 𝓘(ℝ, F) φ x v⟫_ℝ) (u v : F) :
    ⟪fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) u, fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) v⟫_ℝ =
      ρ * ⟪u, v⟫_ℝ := by
  have hD (w : TangentSpace I x) :
      fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) (mfderiv I 𝓘(ℝ, F) φ x w) =
        mfderiv I 𝓘(ℝ, F) ψ x w := by
    rw [← φ.mfderiv_symm_trans_apply_mfderiv_apply ψ hn hφ hψ w, mfderiv_eq_fderiv, coe_trans]
    -- `mfderiv_eq_fderiv` states the identity through the identifications
    -- `NormedSpace.fromTangentSpace` of the tangent spaces of `F` with `F`, which are the identity.
    rfl
  obtain ⟨u', rfl⟩ := (φ.isInvertible_mfderiv hn hφ).surjective u
  obtain ⟨v', rfl⟩ := (φ.isInvertible_mfderiv hn hφ).surjective v
  rw [hD, hD]
  exact hρ u' v'

/-- *The factor relating two charts into a nontrivial space is positive.* If two partial
diffeomorphisms {lean}`φ`, {lean}`ψ` into a nontrivial real inner product space {lean}`F` satisfy
$`\langle D\psi(x) u, D\psi(x) v\rangle = \rho \langle D\varphi(x) u, D\varphi(x) v\rangle` at a
point {lean}`x` of the source of {lean}`ψ`, then $`\rho > 0`. -/
theorem pos_of_inner_mfderiv [Nontrivial F] (φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n)
    (hn : n ≠ 0) {x : M} (hψ : x ∈ ψ.source) {ρ : ℝ}
    (hρ : ∀ u v : TangentSpace I x,
      ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x v⟫_ℝ =
        ρ * ⟪mfderiv I 𝓘(ℝ, F) φ x u, mfderiv I 𝓘(ℝ, F) φ x v⟫_ℝ) :
    0 < ρ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  obtain ⟨u, rfl⟩ := (ψ.isInvertible_mfderiv hn hψ).surjective w
  have hg : 0 < ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x u⟫_ℝ := real_inner_self_pos.2 hw
  rw [hρ u u, real_inner_self_eq_norm_sq] at hg
  exact pos_of_mul_pos_left hg (sq_nonneg _)

/-- *Transitions between conformally related charts are conformal.* If two partial diffeomorphisms
{lean}`φ`, {lean}`ψ` into a real inner product space {lean}`F` satisfy
$`\langle D\psi(x) u, D\psi(x) v\rangle = \rho \langle D\varphi(x) u, D\varphi(x) v\rangle` at a
point {lean}`x` of both sources, then the transition $`z \mapsto \psi(\varphi^{-1}(z))` is conformal
at {lean}`φ x`. -/
theorem conformalAt_comp_symm (φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : n ≠ 0) {x : M}
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) {ρ : ℝ}
    (hρ : ∀ u v : TangentSpace I x,
      ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x v⟫_ℝ =
        ρ * ⟪mfderiv I 𝓘(ℝ, F) φ x u, mfderiv I 𝓘(ℝ, F) φ x v⟫_ℝ) :
    ConformalAt (fun z ↦ ψ (φ.symm z)) (φ x) := by
  cases subsingleton_or_nontrivial F
  · exact conformalAt_iff'.2 ⟨1, one_pos, fun u v ↦ by simp [Subsingleton.elim u 0]⟩
  · exact conformalAt_iff'.2
      ⟨ρ, φ.pos_of_inner_mfderiv ψ hn hψ hρ, φ.inner_fderiv_comp_symm ψ hn hφ hψ hρ⟩

/-- *Liouville's theorem for transitions between conformal charts.* Let {lean}`φ`, {lean}`ψ` be
$`C^3` partial diffeomorphisms from {lean}`M` into a real inner product space {lean}`F` of finite
dimension at least $`3`, and let {lean}`W` be a connected open subset of both sources at each point
$`x` of which
$`\langle D\psi(x) u, D\psi(x) v\rangle = \rho \langle D\varphi(x) u, D\varphi(x) v\rangle` for some
$`\rho`. Then {lean}`ψ` is a Möbius transformation of {lean}`φ` on {lean}`W`: there are $`r > 0`, a
linear isometry $`A` and a vector $`a` such that either $`\psi(x) = r \cdot A(\varphi(x)) + a` on
{lean}`W`, or $`\psi(x) = r \cdot A(\operatorname{inversion}(b, 1, \varphi(x))) + a` on {lean}`W`
for some point $`b \notin \varphi '' W`. -/
theorem exists_eq_smul_linearIsometry_add_or_inversion_of_inner_mfderiv [FiniteDimensional ℝ F]
    (φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hF : 3 ≤ Module.finrank ℝ F) (hn : 3 ≤ n)
    {W : Set M} (hWo : IsOpen W) (hWc : IsConnected W) (hWφ : W ⊆ φ.source)
    (hWψ : W ⊆ ψ.source)
    (hρ : ∀ x ∈ W, ∃ ρ : ℝ, ∀ u v : TangentSpace I x,
      ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x v⟫_ℝ =
        ρ * ⟪mfderiv I 𝓘(ℝ, F) φ x u, mfderiv I 𝓘(ℝ, F) φ x v⟫_ℝ) :
    ∃ (r : ℝ) (A : F →ₗᵢ[ℝ] F) (a : F), 0 < r ∧
      ((∀ x ∈ W, ψ x = r • A (φ x) + a) ∨
        ∃ b ∉ φ '' W, ∀ x ∈ W, ψ x = r • A (EuclideanGeometry.inversion b 1 (φ x)) + a) := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hUo : IsOpen (φ '' W) := φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo hWφ
  have hUc : IsConnected (φ '' W) := hWc.image _ (φ.contMDiffOn.continuousOn.mono hWφ)
  -- On `φ '' W` the transition lands in `ψ.source` and is `C³`.
  have hUt : φ '' W ⊆ φ.target := image_subset_iff.2 fun x hx ↦ φ.map_source (hWφ hx)
  have hl : ∀ x ∈ W, φ.symm (φ x) = x := fun x hx ↦ φ.left_inv (hWφ hx)
  have hmaps : MapsTo φ.symm (φ '' W) ψ.source := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hl x hx] using hWψ hx
  have hsmooth : ContDiffOn ℝ 3 (fun z ↦ ψ (φ.symm z)) (φ '' W) :=
    (contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (φ.symm.contMDiffOn.mono hUt) hmaps)).of_le
      hn
  have hconf : ∀ z ∈ φ '' W, ConformalAt (fun z ↦ ψ (φ.symm z)) z := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ρ, hρx⟩ := hρ x hx
    exact φ.conformalAt_comp_symm ψ hn0 (hWφ hx) (hWψ hx) hρx
  obtain ⟨r, A, a, hr, h | ⟨b, hb, h⟩⟩ :=
    TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt hF rfl hsmooth hUo hUc
      hconf
  · refine ⟨r, A, a, hr, Or.inl fun x hx ↦ ?_⟩
    simpa only [hl x hx] using h (φ x) (mem_image_of_mem φ hx)
  · refine ⟨r, A, a, hr, Or.inr ⟨b, hb, fun x hx ↦ ?_⟩⟩
    simpa only [hl x hx] using h (φ x) (mem_image_of_mem φ hx)

end PartialDiffeomorph

namespace Bundle.ContMDiffRiemannianMetric

variable [IsManifold I 1 M] {k : ℕ∞ω}

/-- *The factor of a conformal chart is positive.* If a Riemannian metric {lean}`g` is a multiple
$`g = c \langle D\chi \cdot, D\chi \cdot\rangle` of the pulled-back inner product along a partial
diffeomorphism {lean}`χ` into a nontrivial real inner product space at a point {lean}`x` of its
source, then $`c > 0`. -/
theorem pos_of_inner_eq_mul_inner_mfderiv [Nontrivial F]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (χ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : n ≠ 0) {x : M} (hx : x ∈ χ.source) {c : ℝ}
    (hχ : ∀ u v : TangentSpace I x,
      g.inner x u v = c * ⟪mfderiv I 𝓘(ℝ, F) χ x u, mfderiv I 𝓘(ℝ, F) χ x v⟫_ℝ) :
    0 < c := by
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  obtain ⟨u, rfl⟩ := (χ.isInvertible_mfderiv hn hx).surjective w
  have hu : u ≠ 0 := by
    rintro rfl
    exact hw (map_zero _)
  have hg := g.pos x u hu
  rw [hχ u u, real_inner_self_eq_norm_sq] at hg
  exact pos_of_mul_pos_left hg (sq_nonneg _)

/-- *Liouville's theorem for the conformal charts of a Riemannian metric.* Let {lean}`g` be a
Riemannian metric on {lean}`M`, let {lean}`φ`, {lean}`ψ` be $`C^3` partial diffeomorphisms from
{lean}`M` into a real inner product space {lean}`F` of finite dimension at least $`3`, and let
{lean}`W` be a connected open subset of both sources on which {lean}`g` is a multiple of the
pulled-back inner product of {lean}`F` along each of them:
$`g = c_{\varphi} \langle D\varphi \cdot, D\varphi \cdot\rangle` and
$`g = c_{\psi} \langle D\psi \cdot, D\psi \cdot\rangle` on {lean}`W`. Then there are $`r > 0`, a
linear isometry $`A` and a vector $`a` such that either $`\psi(x) = r \cdot A(\varphi(x)) + a` on
{lean}`W`, or $`\psi(x) = r \cdot A(\operatorname{inversion}(b, 1, \varphi(x))) + a` on {lean}`W`
for some point $`b \notin \varphi '' W`. The factors $`c_{\varphi}` and $`c_{\psi}` are
automatically positive on {lean}`W` ({name}`pos_of_inner_eq_mul_inner_mfderiv`). -/
theorem exists_eq_smul_linearIsometry_add_or_inversion_of_inner_eq [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hF : 3 ≤ Module.finrank ℝ F) (hn : 3 ≤ n) {φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n}
    {W : Set M} (hWo : IsOpen W) (hWc : IsConnected W) (hWφ : W ⊆ φ.source)
    (hWψ : W ⊆ ψ.source) {cφ cψ : M → ℝ}
    (hφ : ∀ x ∈ W, ∀ u v : TangentSpace I x,
      g.inner x u v = cφ x * ⟪mfderiv I 𝓘(ℝ, F) φ x u, mfderiv I 𝓘(ℝ, F) φ x v⟫_ℝ)
    (hψ : ∀ x ∈ W, ∀ u v : TangentSpace I x,
      g.inner x u v = cψ x * ⟪mfderiv I 𝓘(ℝ, F) ψ x u, mfderiv I 𝓘(ℝ, F) ψ x v⟫_ℝ) :
    ∃ (r : ℝ) (A : F →ₗᵢ[ℝ] F) (a : F), 0 < r ∧
      ((∀ x ∈ W, ψ x = r • A (φ x) + a) ∨
        ∃ b ∉ φ '' W, ∀ x ∈ W, ψ x = r • A (EuclideanGeometry.inversion b 1 (φ x)) + a) := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine PartialDiffeomorph.exists_eq_smul_linearIsometry_add_or_inversion_of_inner_mfderiv φ ψ hF
    hn hWo hWc hWφ hWψ fun x hx ↦ ⟨cφ x / cψ x, fun u v ↦ ?_⟩
  rw [div_mul_eq_mul_div, ← hφ x hx, hψ x hx,
    mul_div_cancel_left₀ _ (g.pos_of_inner_eq_mul_inner_mfderiv ψ hn0 (hWψ hx) (hψ x hx)).ne']

end Bundle.ContMDiffRiemannianMetric
