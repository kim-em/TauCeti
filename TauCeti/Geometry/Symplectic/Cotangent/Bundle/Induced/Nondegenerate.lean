/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct
public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.Tangent
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegeneracy of the induced form on $`G \times_K N` along the orbit of $`[1, n]`

Let $`K` be a closed subgroup of a finite-dimensional real Lie group $`G`, acting smoothly on a
manifold $`N` with a $`K`-invariant two-form $`\sigma`, and let $`f : N \to \mathfrak{g}^*` be
$`K`-equivariant with $`\mathfrak{k}`-components a moment map. The form
$`\Omega = -d\langle f, \theta \rangle + \operatorname{pr}_2^* \sigma` descends to the balanced
product $`G \times_K N` ({name}`TauCeti.CotangentBundle.balancedProductInducedForm`). This file
decides when the descended form is nondegenerate at the base point $`[1, n]`, and, since it is
$`G`-invariant, along the whole $`G`-orbit of $`[1, n]`.

At $`(1, n)` the induced form pairs $`(\xi, u)` and $`(\zeta, w)` in $`\mathfrak{g} \times T_n N` to

$`B_n((\xi, u), (\zeta, w)) = df_n(w)(\xi) - df_n(u)(\zeta) + f(n) [\xi, \zeta] + \sigma_n(u, w)`

({name}`TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_mfderiv_one`). Its null space
always contains the orbit directions $`(-\iota \kappa, \kappa_N(n))` of $`\kappa \in \mathfrak{k}`,
which span the kernel of the differential of $`G \times N \to G \times_K N`, and the descended form
is nondegenerate at $`[1, n]` exactly when the null space of $`B_n` consists of these orbit
directions
({forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff`).
When $`n` is fixed by $`K`, the orbit directions are the vectors $`(\xi, 0)` with $`\xi` in the
image of $`\mathfrak{k}`
({forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff_of_forall_smul_eq)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff_of_forall_smul_eq`,
in the namespace {name}`TauCeti.CotangentBundle`). The descended form is $`G`-invariant, so it is
nondegenerate at $`g \cdot y` exactly when it is at $`y`
({forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff`,
an instance of {name}`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_smul_iff`); as
$`[g, n] = g \cdot [1, n]`, nondegeneracy at $`[1, n]` gives nondegeneracy at every $`[g, n]`
({forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk`), and,
since the nondegenerate points form an open set, on an open $`G`-invariant neighbourhood of the
orbit
({forward}`TauCeti.CotangentBundle.exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm`).

The main application is the *Marle–Guillemin–Sternberg local model*
$`G \times_H (\mathfrak{m}^* \times V)` of a Hamiltonian action near the orbit of a point $`p` with
stabilizer $`H` and moment value $`\nu`. There
$`\mathfrak{k}_{\nu} = \{\xi \mid \nu [\xi, \cdot] = 0\}` is the coadjoint stabilizer,
$`\mathfrak{m}` a complement of $`\mathfrak{h}` in $`\mathfrak{k}_{\nu}`, $`V` the symplectic slice
with its form $`\omega_V`, and $`f(a, v) = \nu + a \circ P + \mu_V(v)`, where
$`P : \mathfrak{g} \to \mathfrak{m}` is a projection along $`\mathfrak{h}` and a complement of
$`\mathfrak{k}_{\nu}`, and the slice moment map $`\mu_V(v) \in \mathfrak{h}^*` is extended to
$`\mathfrak{g}` along the same splitting. At the $`H`-fixed base point $`n = (0, 0)`, the quadratic
slice moment map has zero differential, so $`df_n(a, v)(\xi) = a(P \xi)` and $`\sigma_n = \omega_V`,
and $`B_n` becomes the model tensor

$`B_n((\xi, a, v), (\zeta, b, w)) = b(P \xi) - a(P \zeta) + \nu [\xi, \zeta] + \omega_V(v, w)`.

Its null space is $`\mathfrak{h} \times 0 \times 0`
({name}`Module.Dual.forall_kirillovForm_add_eq_zero_iff`): pairing with $`(0, b, 0)` and
$`(0, 0, w)` forces $`P \xi = 0` and $`v = 0`, pairing with $`(\zeta, 0, 0)` for
$`\zeta \in \mathfrak{k}_{\nu}` forces $`a = 0` because $`P` maps $`\mathfrak{k}_{\nu}` onto
$`\mathfrak{m}`, and then $`\nu [\xi, \cdot] = 0`, so that
$`\xi \in \mathfrak{k}_{\nu} \cap \ker P = \mathfrak{h}`. Hence the induced form of the local model
is nondegenerate at every $`[g, 0, 0]`
({forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_of_dual_prod`,
which only asks the fundamental vector fields of $`K` to vanish at $`n`; its special case at the
base point of a $`K`-fixed $`n` is
{forward}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one`).
These statements take the pointwise shape of $`f` and $`\sigma` at $`n` as hypotheses, through a
linear identification $`e : T_n N \simeq \mathfrak{m}^* \times V`, so they apply to any realization
of the model in which $`f` and $`\sigma` have this shape at the base point.

## Main results

All declarations are in the namespace {name}`TauCeti.CotangentBundle`.

* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff`:
  the induced form is nondegenerate at $`[1, n]` exactly when the null space of $`B_n` consists of
  orbit directions.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff_of_forall_smul_eq)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff_of_forall_smul_eq`:
  the same at a point fixed by $`K`.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff)}`nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff`:
  nondegeneracy of the induced form at a point is $`G`-invariant.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff`:
  the induced form is nondegenerate at $`[g, n]` exactly when it is at $`[1, n]`.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk`:
  under the null-space criterion at $`[1, n]` the induced form is nondegenerate at every $`[g, n]`.
* {forward (full := TauCeti.CotangentBundle.exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm)}`exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm`:
  if the induced form is nondegenerate at $`[1, n]`, it is nondegenerate on an open $`G`-invariant
  neighbourhood of the orbit of $`[1, n]`.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_of_dual_prod)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_of_dual_prod`:
  a criterion for nondegeneracy along the orbit of $`[1, n]` in Marle–Guillemin–Sternberg
  coordinates.
* {forward (full := TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one)}`nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one`:
  the induced form of the Marle–Guillemin–Sternberg model is nondegenerate at its base point.
* {forward (full := TauCeti.CotangentBundle.eventually_nondegenerate_bilinFormAt_balancedProductInducedForm)}`eventually_nondegenerate_bilinFormAt_balancedProductInducedForm`:
  it is nondegenerate on a neighbourhood of its base point.

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math. 181
  (1997), 201–229, §2 (the local model $`G \times_H (\mathfrak{m}^* \times V)` and its symplectic
  form).
-/

public section

noncomputable section

open Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G}
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [LieGroup I ∞ G] [IsManifold IN ∞ N] {σ : SmoothTwoForm IN N} {f : N → E →L[ℝ] ℝ}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ EN]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [MulAction K N] [ContMDiffSMul 𝓘(ℝ, F) IN ∞ K N]

variable [I.Boundaryless] [IsClosed (K : Set G)] [IN.Boundaryless] [T2Space N]
  {hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f}
  {hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun n : N ↦ k • n)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ = σ}
  {hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
    fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-- *Nondegeneracy of the induced form at $`[1, n]`.* The induced form on $`G \times_K N` is
nondegenerate at $`[1, n]` exactly when every $`(\xi, u) \in \mathfrak{g} \times T_n N` that is null
for

$`B_n((\xi, u), (\zeta, w)) = df_n(w)(\xi) - df_n(u)(\zeta) + f(n) [\xi, \zeta] + \sigma_n(u, w)`

is an orbit direction $`(-\iota \kappa, \kappa_N(n))` of some $`\kappa \in \mathfrak{k}`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff (n : N) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))
          (K.toRightTranslation 1, n))).Nondegenerate ↔
      ∀ (ξ : GroupLieAlgebra I G) (u : TangentSpace IN n),
        (∀ (ζ : GroupLieAlgebra I G) (w : TangentSpace IN n),
          mvfderiv IN f n w ξ - mvfderiv IN f n u ζ +
            Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (f n : E →ₗ[ℝ] ℝ) ξ ζ +
            σ.eval₂ n u w = 0) →
        ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K,
          K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = -ξ ∧ fundamentalVectorField IN κ n = u := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have hπ := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)
  have hdπ := hπ.surjective_mfderiv (by simp) (K.toRightTranslation 1, n)
  rw [SmoothTwoForm.nondegenerate_bilinFormAt_iff_ker_bilinFormAt_mpullback hπ.contMDiff hdπ,
    BalancedProduct.ker_mfderiv_quotientMk_rightTranslation]
  -- The orbit directions span the kernel of the differential of the projection, so they are
  -- null for the pulled-back form.
  have hle : (InfinitesimalAction.fundamental 𝓘(ℝ, F) K (I.prod IN)
      (K.RightTranslation × N)).orbitTangent (K.toRightTranslation 1, n) ≤
        LinearMap.ker ((SmoothForm.mpullback _ hπ.contMDiff
          (balancedProductInducedForm I G σ hf hfK hσK hμ)).bilinFormAt
            (K.toRightTranslation 1, n)) := by
    rw [← BalancedProduct.ker_mfderiv_quotientMk_rightTranslation,
      SmoothTwoForm.ker_bilinFormAt_mpullback hπ.contMDiff _ hdπ, ← Submodule.comap_bot]
    exact Submodule.comap_mono bot_le
  -- A vector is null for the pulled-back form exactly when it is null for `B_n`.
  have hker (v : TangentSpace (I.prod IN) (K.toRightTranslation 1, n)) :
      v ∈ LinearMap.ker ((SmoothForm.mpullback _ hπ.contMDiff
        (balancedProductInducedForm I G σ hf hfK hσK hμ)).bilinFormAt
          (K.toRightTranslation 1, n)) ↔
        ∀ (ζ : GroupLieAlgebra I G) (w : TangentSpace IN n),
          mvfderiv IN f n w v.1 - mvfderiv IN f n v.2 ζ +
            Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (f n : E →ₗ[ℝ] ℝ) v.1 ζ +
            σ.eval₂ n v.2 w = 0 := by
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, SmoothForm.bilinFormAt_apply,
      SmoothForm.eval₂_mpullback, LinearMap.zero_apply]
    have key (w : TangentSpace (I.prod IN) (K.toRightTranslation 1, n)) :=
      eval₂_balancedProductInducedForm_mfderiv_one (F := F) (hf := hf) (hfK := hfK) (hσK := hσK)
        (hμ := hμ) n v w
    exact ⟨fun h ζ w ↦ (key (ζ, w)).symm.trans (h _), fun h w ↦ (key w).trans (h w.1 w.2)⟩
  refine (le_antisymm_iff.trans (and_iff_left hle)).trans ⟨fun h ξ u hξu ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨κ, hκ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1
      (h ((hker ((ξ, u) : TangentSpace (I.prod IN) (K.toRightTranslation 1, n))).2 hξu))
    rw [BalancedProduct.fundamental_rightTranslation_one] at hκ
    exact ⟨κ, neg_eq_iff_eq_neg.1 (congrArg Prod.fst hκ), congrArg Prod.snd hκ⟩
  · obtain ⟨κ, hκξ, hκu⟩ := h v.1 v.2 ((hker v).1 hv)
    refine (InfinitesimalAction.mem_orbitTangent_iff _ _).2 ⟨κ, ?_⟩
    rw [BalancedProduct.fundamental_rightTranslation_one, hκξ, hκu]
    exact Prod.ext (neg_neg _) rfl

/-- *Nondegeneracy of the induced form at a {lean}`K`-fixed point.* If {lean}`n` is fixed by
{lean}`K`, the induced form on $`G \times_K N` is nondegenerate at $`[1, n]` exactly when every
$`(\xi, u)` null for $`B_n` has $`u = 0` and $`\xi` in the image of $`\mathfrak{k}`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff_of_forall_smul_eq
    {n : N} (hn : ∀ k : K, k • n = n) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))
          (K.toRightTranslation 1, n))).Nondegenerate ↔
      ∀ (ξ : GroupLieAlgebra I G) (u : TangentSpace IN n),
        (∀ (ζ : GroupLieAlgebra I G) (w : TangentSpace IN n),
          mvfderiv IN f n w ξ - mvfderiv IN f n u ζ +
            Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (f n : E →ₗ[ℝ] ℝ) ξ ζ +
            σ.eval₂ n u w = 0) →
        u = 0 ∧ ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ := by
  rw [nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff]
  simp only [fundamentalVectorField_eq_zero_of_forall_smul_eq hn]
  refine forall₂_congr fun ξ u ↦ imp_congr_right fun _ ↦ ⟨fun ⟨κ, hκ, hu⟩ ↦ ⟨hu.symm, -κ, ?_⟩,
    fun ⟨hu, κ, hκ⟩ ↦ ⟨-κ, ?_, hu.symm⟩⟩
  · rw [map_neg, hκ, neg_neg]
  · rw [map_neg, hκ]

/-- *Nondegeneracy of the induced form on $`G \times_K N` is {lean}`G`-invariant.* The induced form
is nondegenerate at $`g \cdot y` exactly when it is nondegenerate at {lean}`y`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff (g : G)
    (y : BalancedProduct K K.RightTranslation N) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt (g • y)).Nondegenerate ↔
      ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt y).Nondegenerate := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN)))
    (n := ∞) (G := G) (M := BalancedProduct K K.RightTranslation N)
  exact SmoothTwoForm.nondegenerate_bilinFormAt_smul_iff
    (mpullback_smul_balancedProductInducedForm (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) g)
    y

/-- *Nondegeneracy of the induced form along an orbit.* The induced form on $`G \times_K N` is
nondegenerate at $`[g, n]` exactly when it is nondegenerate at $`[1, n]`, since
$`[g, n] = g \cdot [1, n]` and the form is {lean}`G`-invariant. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff (g : G) (n : N) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation g) n)).Nondegenerate ↔
      ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation 1) n)).Nondegenerate := by
  have h := nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff (hf := hf) (hfK := hfK)
    (hσK := hσK) (hμ := hμ) g (BalancedProduct.mk K (K.toRightTranslation 1) n)
  rwa [BalancedProduct.smul_mk_toRightTranslation, mul_one] at h

/-- *The induced form is nondegenerate along the orbit of $`[1, n]`.* If every $`(\xi, u)` null for
$`B_n` is an orbit direction $`(-\iota \kappa, \kappa_N(n))` of some $`\kappa \in \mathfrak{k}`, the
induced form on $`G \times_K N` is nondegenerate at every point $`[g, n]`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk {n : N}
    (hn : ∀ (ξ : GroupLieAlgebra I G) (u : TangentSpace IN n),
      (∀ (ζ : GroupLieAlgebra I G) (w : TangentSpace IN n),
        mvfderiv IN f n w ξ - mvfderiv IN f n u ζ +
          Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (f n : E →ₗ[ℝ] ℝ) ξ ζ +
          σ.eval₂ n u w = 0) →
      ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K,
        K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = -ξ ∧ fundamentalVectorField IN κ n = u)
    (g : G) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation g) n)).Nondegenerate :=
  (nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff g n).2
    ((nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one_iff n).2 hn)

/-- *The induced form is nondegenerate on a {lean}`G`-invariant neighbourhood of an orbit.* If the
induced form on $`G \times_K N` is nondegenerate at $`[1, n]`, then it is nondegenerate on an open
{lean}`G`-invariant set containing every point $`[g, n]`: the set of all its nondegenerate points,
which is open in finite dimensions and {lean}`G`-invariant because the form is. -/
theorem exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm {n : N}
    (hn : letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
      haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
        (F := F)
      ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation 1) n)).Nondegenerate) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ∃ U : Set (BalancedProduct K K.RightTranslation N), IsOpen U ∧
      (∀ (g : G) (y : BalancedProduct K K.RightTranslation N), y ∈ U → g • y ∈ U) ∧
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) n ∈ U) ∧
      ∀ y ∈ U, ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt y).Nondegenerate := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  refine ⟨{y | ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt y).Nondegenerate},
    SmoothTwoForm.isOpen_setOf_nondegenerate_bilinFormAt _, fun g y hy ↦
      (nondegenerate_bilinFormAt_balancedProductInducedForm_smul_iff g y).2 hy, fun g ↦ ?_,
    fun _ hy ↦ hy⟩
  exact (nondegenerate_bilinFormAt_balancedProductInducedForm_mk_iff g n).2 hn

/-- *Nondegeneracy along the orbit of $`[1, n]` in Marle–Guillemin–Sternberg coordinates.* Let
$`n \in N` be a zero of every fundamental vector field of {lean}`K`, with $`f n = \nu`. Suppose the
tangent space at {lean}`n` is identified with $`P^* \times V` by {lean}`e` so that

$`df_n(u)(\zeta) = (e(u))_1(\pi(\zeta))` and $`\sigma(u, u') = \beta((e(u))_2, (e(u'))_2)`,

where {lean}`β` has trivial left radical, and suppose $`\pi : \mathfrak{g} \to P` maps the coadjoint
stabilizer $`\mathfrak{g}_{\nu}` onto {lean}`P` with $`\mathfrak{g}_{\nu} \cap \ker \pi` contained
in the image of $`\mathfrak{k}`. Then the induced form on $`G \times_K N` is nondegenerate at every
$`[g, n]`: the null space of $`B_n` is $`(\mathfrak{g}_{\nu} \cap \ker \pi) \times 0 \times 0`
({name}`Module.Dual.forall_kirillovForm_add_eq_zero_iff`). For the model
$`G \times_H (\mathfrak{m}^* \times V)`, with $`n = (0, 0)`, $`f (\eta, v) = \nu + \eta + \mu_V v`
and {lean}`π` the projection onto $`\mathfrak{m}` along $`\mathfrak{h} \oplus \mathfrak{q}`, these
hypotheses become the conditions $`\mathfrak{g}_{\nu} = \mathfrak{h} \oplus \mathfrak{m}` and
$`\mathfrak{h} \subseteq \mathfrak{g}_{\nu}`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk_of_dual_prod
    {P V : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup V] [Module ℝ V] {n : N}
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hfn : (f n : E →ₗ[ℝ] ℝ) = ν)
    {π : GroupLieAlgebra I G →ₗ[ℝ] P} {β : LinearMap.BilinForm ℝ V}
    (e : TangentSpace IN n ≃ₗ[ℝ] Module.Dual ℝ P × V)
    (hD : ∀ (u : TangentSpace IN n) (ζ : GroupLieAlgebra I G),
      mvfderiv IN f n u ζ = (e u).1 (π ζ))
    (hσ : ∀ u u' : TangentSpace IN n, σ.eval₂ n u u' = β (e u).2 (e u').2)
    (hβ : β.SeparatingLeft)
    (hπ : (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).toSubmodule.map π = ⊤)
    (hker : ∀ ζ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) ν, π ζ = 0 →
      ζ ∈ LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
    (hfix : ∀ ξ : GroupLieAlgebra 𝓘(ℝ, F) K, fundamentalVectorField IN ξ n = 0) (g : G) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (BalancedProduct.mk K (K.toRightTranslation g) n)).Nondegenerate := by
  refine nondegenerate_bilinFormAt_balancedProductInducedForm_mk (fun ξ u hξu ↦ ?_) g
  -- Read the radical condition in the coordinates `𝔤 × P* × V`.
  obtain ⟨hstab, hπξ, ha, hu⟩ := (Module.Dual.forall_kirillovForm_add_eq_zero_iff ν hβ hπ ξ
    (e u).1 (e u).2).1 fun ζ b w ↦ by
      have h := hξu ζ (e.symm (b, w))
      rw [hD (e.symm (b, w)) ξ, hD u ζ, hσ u (e.symm (b, w)), LinearEquiv.apply_symm_apply] at h
      subst hfn
      exact h
  have hu₀ : u = 0 := e.map_eq_zero_iff.1 (Prod.ext ha hu)
  obtain ⟨κ, hκ⟩ := hker ξ hstab hπξ
  -- `(ξ, 0)` is the orbit direction of `-κ`.
  exact ⟨-κ, by rw [map_neg, ← hκ]; rfl, (hfix _).trans hu₀.symm⟩

/-- *The Marle–Guillemin–Sternberg model is nondegenerate at its base point.* Let {lean}`n` be fixed
by {lean}`K`, put $`\nu = f(n)`, and identify $`T_n N` with $`\mathfrak{m}^* \times V` by a linear
equivalence {lean}`e`, where $`df_n(u)(\xi) = (e(u))_1(P \xi)` for a linear map
$`P : \mathfrak{g} \to \mathfrak{m}` and $`\sigma_n(u, w) = \beta((e(u))_2, (e(w))_2)` for a
two-form {lean}`β` on {lean}`V` with trivial left radical. Suppose that {lean}`P` maps the coadjoint
stabilizer $`\mathfrak{k}_{\nu} = \{\xi \mid \nu [\xi, \cdot] = 0\}` onto {lean}`𝔪`, and that every
$`\xi \in \mathfrak{k}_{\nu}` with $`P \xi = 0` lies in the image of $`\mathfrak{k}`. Then the
induced form on $`G \times_K N` is nondegenerate at $`[1, n]`: on
$`\mathfrak{g} \times \mathfrak{m}^* \times V` the form $`B_n` is the model tensor
$`((\xi, a, v), (\zeta, b, w)) \mapsto b(P \xi) - a(P \zeta) + \nu [\xi, \zeta] + \beta(v, w)`,
whose null space is $`(\mathfrak{k}_{\nu} \cap \ker P) \times 0 \times 0`. -/
theorem nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one {n : N}
    (hn : ∀ k : K, k • n = n) {𝔪 V : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪] [AddCommGroup V]
    [Module ℝ V] (e : TangentSpace IN n ≃ₗ[ℝ] Module.Dual ℝ 𝔪 × V)
    (P : GroupLieAlgebra I G →ₗ[ℝ] 𝔪) {β : LinearMap.BilinForm ℝ V} (hβ : β.SeparatingLeft)
    (hdf : ∀ (u : TangentSpace IN n) (ξ : GroupLieAlgebra I G),
      mvfderiv IN f n u ξ = (e u).1 (P ξ))
    (hσ : ∀ u w : TangentSpace IN n, σ.eval₂ n u w = β (e u).2 (e w).2)
    (hP : ∀ m : 𝔪, ∃ κ : GroupLieAlgebra I G,
      (∀ ζ : GroupLieAlgebra I G, f n (⁅κ, ζ⁆ : GroupLieAlgebra I G) = 0) ∧ P κ = m)
    (hK : ∀ ξ : GroupLieAlgebra I G,
      (∀ ζ : GroupLieAlgebra I G, f n (⁅ξ, ζ⁆ : GroupLieAlgebra I G) = 0) → P ξ = 0 →
      ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))
          (K.toRightTranslation 1, n))).Nondegenerate := by
  obtain ⟨ν, hfn⟩ : ∃ ν : Module.Dual ℝ (GroupLieAlgebra I G), (f n : E →ₗ[ℝ] ℝ) = ν := ⟨_, rfl⟩
  -- An element is in the coadjoint stabilizer of `ν = f(n)` exactly when `ν ⁅ξ, ·⁆ = 0`.
  have hmem (ξ : GroupLieAlgebra I G) : ξ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) ν ↔
      ∀ ζ : GroupLieAlgebra I G, f n (⁅ξ, ζ⁆ : GroupLieAlgebra I G) = 0 := by
    rw [← LieSubalgebra.mem_toSubmodule, ← Module.Dual.ker_kirillovForm, LinearMap.mem_ker,
      LinearMap.ext_iff]
    refine forall_congr' fun ζ ↦ ?_
    rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, ← hfn]
    rfl
  refine nondegenerate_bilinFormAt_balancedProductInducedForm_mk_of_dual_prod hfn e hdf hσ hβ
    (Submodule.eq_top_iff'.2 fun m ↦ ?_) (fun ξ hξ hPξ ↦ hK ξ ((hmem ξ).1 hξ) hPξ)
    (fundamentalVectorField_eq_zero_of_forall_smul_eq hn) 1
  obtain ⟨κ, hκ, hPκ⟩ := hP m
  exact ⟨κ, (hmem κ).2 hκ, hPκ⟩

/-- *The Marle–Guillemin–Sternberg model is nondegenerate near its base point.* Under the hypotheses
of {name}`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one`, the
induced form on $`G \times_K N` is nondegenerate at every point of a neighbourhood of $`[1, n]`. -/
theorem eventually_nondegenerate_bilinFormAt_balancedProductInducedForm {n : N}
    (hn : ∀ k : K, k • n = n) {𝔪 V : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪] [AddCommGroup V]
    [Module ℝ V] (e : TangentSpace IN n ≃ₗ[ℝ] Module.Dual ℝ 𝔪 × V)
    (P : GroupLieAlgebra I G →ₗ[ℝ] 𝔪) {β : LinearMap.BilinForm ℝ V} (hβ : β.SeparatingLeft)
    (hdf : ∀ (u : TangentSpace IN n) (ξ : GroupLieAlgebra I G),
      mvfderiv IN f n u ξ = (e u).1 (P ξ))
    (hσ : ∀ u w : TangentSpace IN n, σ.eval₂ n u w = β (e u).2 (e w).2)
    (hP : ∀ m : 𝔪, ∃ κ : GroupLieAlgebra I G,
      (∀ ζ : GroupLieAlgebra I G, f n (⁅κ, ζ⁆ : GroupLieAlgebra I G) = 0) ∧ P κ = m)
    (hK : ∀ ξ : GroupLieAlgebra I G,
      (∀ ζ : GroupLieAlgebra I G, f n (⁅ξ, ζ⁆ : GroupLieAlgebra I G) = 0) → P ξ = 0 →
      ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ∀ᶠ y in nhds (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))
        (K.toRightTranslation 1, n)),
      ((balancedProductInducedForm I G σ hf hfK hσK hμ).bilinFormAt y).Nondegenerate := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  exact (SmoothTwoForm.isOpen_setOf_nondegenerate_bilinFormAt _).mem_nhds
    (nondegenerate_bilinFormAt_balancedProductInducedForm_mk_one hn e P hβ hdf hσ hP hK)

end TauCeti.CotangentBundle
