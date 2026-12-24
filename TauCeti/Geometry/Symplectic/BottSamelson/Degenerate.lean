/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Restriction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.Topology.Algebra.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# The word $`121` Bott–Samelson form at the boundary weight $`a = 0`

Let $`X = \{(L_1, P, L) \mid L_1 \subseteq P_0, L_1 \subseteq P, L \subseteq P\}` be the
Bott–Samelson variety of the word $`121` ({name}`TauCeti.BottSamelson.variety`), with $`L_1, L`
lines and $`P = \ker m` a plane of $`\mathbb{C}^3`, the point $`[m]` of the dual plane, and
$`P_0 = \ker e_2`, the point $`[e_2]`. For weights $`a, b, c` it carries the restriction of
$`a \sigma_1 + b \sigma_2 + c \sigma_1` ({name}`TauCeti.BottSamelson.varietyForm`), which is
symplectic when $`a, b, c > 0` ({name}`TauCeti.BottSamelson.isSymplectic_varietyForm`). This file
treats the boundary weight $`a = 0`, where the moment map forgets the first line
({name}`TauCeti.BottSamelson.moment_zero_left`).

Let $`\pi : X \to \mathbb{C}P^2 \times \mathbb{C}P^2`, $`\pi (L_1, P, L) = (P, L)`, be the
projection to the flag manifold ({forward}`TauCeti.BottSamelson.flagProjection`). At $`a = 0` the
form forgets the first line too: it is minus the pullback along $`\pi` of the form
$`2\pi (b \omega_{FS} \oplus c \omega_{FS})`
({forward}`TauCeti.BottSamelson.varietyForm_zero_left_eq_neg_mpullback_flagProjection`). So every
tangent vector of $`X` killed by $`d\pi` lies in the kernel of the form, for all weights
({forward}`TauCeti.BottSamelson.ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left`).
For positive $`b` and $`c` the form $`2\pi (b \omega_{FS} \oplus c \omega_{FS})` is Kähler and
$`\pi` is holomorphic, so the form at $`a = 0` is negative on $`v` and $`J(v)` unless
$`d\pi(v) = 0`. Hence its kernel is exactly the kernel of $`d\pi`
({forward}`TauCeti.BottSamelson.ker_bilinFormAt_varietyForm_zero_left`).

The kernel of $`d\pi` is nonzero exactly on the exceptional locus $`E = \{P = P_0\}`
({forward}`TauCeti.BottSamelson.injective_mfderiv_flagProjection_iff`):

* Over $`P_0` the fibre of $`\pi` is the projective line of the lines $`L_1 \subseteq P_0`. Moving
  $`L_1` along a straight line of an affine chart, with $`P = P_0` and $`L` fixed, gives a curve in
  $`X` along which $`\pi` is constant, with nonzero velocity.
* Off $`P_0` the first line is determined by the plane: $`L_1 = P \cap P_0`, the cross product of
  the points $`[m]` and $`[e_2]` of the dual plane
  ({name}`Projectivization.eq_cross_of_orthogonal`). So near such a point the inclusion of $`X`
  factors as $`(P, L) \mapsto (P \cap P_0, P, L)` after $`\pi`, and since the inclusion is an
  immersion, so is $`\pi`.

Therefore, for positive $`b` and $`c`, the form at $`a = 0` is nondegenerate exactly off the
exceptional locus
({forward}`TauCeti.BottSamelson.nondegenerate_bilinFormAt_varietyForm_zero_left_iff`): it
degenerates exactly along the exceptional projective lines, which $`\pi` and the moment map both
collapse to points. For all weights $`b` and $`c` the form at $`a = 0` is degenerate somewhere, for
example at the torus-fixed point $`([e_0], [e_2], [e_0])` of the exceptional locus
({name (scope := "TauCeti.Geometry.Symplectic.BottSamelson.ZeroWeight")}`TauCeti.BottSamelson.not_isNondegenerate_varietyForm_zero_left`),
and hence it is not symplectic
({name (scope := "TauCeti.Geometry.Symplectic.BottSamelson.ZeroWeight")}`TauCeti.BottSamelson.not_isSymplectic_varietyForm_zero_left`);
both are proved in {module -checked}`TauCeti.Geometry.Symplectic.BottSamelson.ZeroWeight`.

## Main definitions

* {forward}`TauCeti.BottSamelson.flagProjection`: the projection $`(L_1, P, L) \mapsto (P, L)` to
  the flag manifold.

## Main results

* {forward}`TauCeti.BottSamelson.varietyForm_zero_left_eq_neg_mpullback_flagProjection`: at $`a = 0`
  the form is minus the pullback along $`\pi` of $`2\pi (b \omega_{FS} \oplus c \omega_{FS})`.
* {forward}`TauCeti.BottSamelson.ker_bilinFormAt_varietyForm_zero_left`: for $`b, c > 0` the kernel
  of the form at $`a = 0` is the kernel of $`d\pi`.
* {forward}`TauCeti.BottSamelson.injective_mfderiv_flagProjection_iff`: $`d\pi` is injective exactly
  off the exceptional locus.
* {forward}`TauCeti.BottSamelson.nondegenerate_bilinFormAt_varietyForm_zero_left_iff`: for
  $`b, c > 0` the form at $`a = 0` is nondegenerate exactly off the exceptional locus.

## References

* L. Escobar, _Brick manifolds and toric varieties of brick polytopes_, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
* R. Bott and H. Samelson, _Applications of the theory of Morse to symmetric spaces_, Amer. J.
  Math. 80 (1958), 964–1029 (the manifolds of a word and their maps to the flag manifold).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace TauCeti.BottSamelson

open SmoothAlmostComplexStructure

variable {b c : ℝ}

/-! ### The projection to the flag manifold -/

/-- The projection $`\pi (L_1, P, L) = (P, L)` of the word $`121` Bott–Samelson variety $`X` to the
flag manifold of $`\mathbb{C}^3`, read in {lean}`ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)`: it forgets the
first line $`L_1`. -/
def flagProjection (x : variety) : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
  x.val.2

@[simp]
theorem flagProjection_apply (x : variety) : flagProjection x = x.val.2 :=
  (rfl)

/-- The projection to the flag manifold is smooth for the underlying real manifolds. -/
theorem contMDiff_flagProjection :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) ∞ flagProjection :=
  contMDiff_snd.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff

/-- The projection to the flag manifold is pseudoholomorphic for the complex structure of $`X` and
the product complex structure. -/
theorem isPseudoholomorphic_flagProjection :
    IsPseudoholomorphic (ofComplexManifold (Fin 3 → ℂ) variety)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))) flagProjection :=
  isPseudoholomorphic_snd_prod.comp isPseudoholomorphic_subtypeVal_variety

/-! ### The form at $`a = 0` -/

variable (b c) in
/-- *At $`a = 0` the form forgets the first line.* The restriction of
$`0 \sigma_1 + b \sigma_2 + c \sigma_1` to $`X` is minus the pullback along
$`\pi (L_1, P, L) = (P, L)` of the form $`2\pi (b \omega_{FS} \oplus c \omega_{FS})` on
$`\mathbb{C}P^2 \times \mathbb{C}P^2`. -/
theorem varietyForm_zero_left_eq_neg_mpullback_flagProjection :
    varietyForm 0 b c =
      -SmoothForm.mpullback flagProjection contMDiff_flagProjection
        ((2 * Real.pi) • ((b • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2).prod
          (c • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2))) := by
  rw [varietyForm_eq_neg_mpullback_kahlerAmbientForm, kahlerAmbientForm_def, zero_smul,
    SmoothTwoForm.prod_def 0, map_zero, zero_add, ← map_smul, SmoothForm.mpullback_mpullback]
  -- `flagProjection` is `Prod.snd ∘ Subtype.val` by definition.
  rfl

/-- The form $`2\pi (b \omega_{FS} \oplus c \omega_{FS})` on $`\mathbb{C}P^2 \times \mathbb{C}P^2`
is compatible with the product complex structure for positive weights. -/
private theorem compatible_flagForm (hb : 0 < b) (hc : 0 < c) :
    ((2 * Real.pi) • ((b • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2).prod
      (c • ComplexProjectiveSpace.projectivizationFubiniStudyForm 2))).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)))) :=
  (compatible_prod
    ((ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm 2).compatible.smul hb)
    ((ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm 2).compatible.smul hc)).smul
      (mul_pos two_pos Real.pi_pos)

variable (b c) in
/-- *Tangent vectors of the fibres of $`\pi` lie in the kernel of the form at $`a = 0`.* For all
weights {lean}`b` and {lean}`c`, a tangent vector $`v` of $`X` with $`d\pi(v) = 0` pairs to zero
with every tangent vector under the restriction of $`0 \sigma_1 + b \sigma_2 + c \sigma_1`. -/
theorem ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left (x : variety) :
    LinearMap.ker (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
        flagProjection x).toLinearMap ≤ LinearMap.ker ((varietyForm 0 b c).bilinFormAt x) := by
  intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [LinearMap.mem_ker]
  ext w
  rw [SmoothForm.bilinFormAt_apply, varietyForm_zero_left_eq_neg_mpullback_flagProjection,
    SmoothBundleForm.eval₂_neg, SmoothForm.eval₂_mpullback, hv, SmoothBundleForm.eval₂_zero_left,
    neg_zero, LinearMap.zero_apply]

/-- *The kernel of the form at $`a = 0` is the kernel of $`d\pi`.* For positive weights {lean}`b`
and {lean}`c`, a tangent vector of $`X` pairs to zero with every tangent vector under the
restriction of $`0 \sigma_1 + b \sigma_2 + c \sigma_1` exactly when it is killed by the derivative
of the projection $`\pi (L_1, P, L) = (P, L)` to the flag manifold. -/
theorem ker_bilinFormAt_varietyForm_zero_left (hb : 0 < b) (hc : 0 < c) (x : variety) :
    LinearMap.ker ((varietyForm 0 b c).bilinFormAt x) =
      LinearMap.ker (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
        flagProjection x).toLinearMap := by
  refine le_antisymm (fun v hv ↦ ?_)
    (ker_mfderiv_flagProjection_le_ker_bilinFormAt_varietyForm_zero_left b c x)
  rw [LinearMap.mem_ker] at hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  by_contra hne
  -- The form is negative on `v` and its complex rotation unless `dπ v = 0`.
  have hpos := SmoothTwoForm.tames_iff.1 (compatible_flagForm hb hc).tames _ _ hne
  have h0 := LinearMap.congr_fun hv (ofComplexManifold (Fin 3 → ℂ) variety x v)
  rw [SmoothForm.bilinFormAt_apply, varietyForm_zero_left_eq_neg_mpullback_flagProjection,
    SmoothBundleForm.eval₂_neg, SmoothForm.eval₂_mpullback,
    (isPseudoholomorphic_flagProjection.isPseudoholomorphicAt x).mfderiv_apply_commute,
    LinearMap.zero_apply, neg_eq_zero] at h0
  exact hpos.ne' h0

/-! ### The exceptional fibres -/

/-- A curve {lean}`γ` through {lean}`x` along which $`\pi` is constant, and along which a function
{lean}`s` has nonzero velocity, gives a nonzero tangent vector at {lean}`x` killed by $`d\pi`. -/
private theorem exists_ne_zero_mfderiv_flagProjection_eq_zero_of_curve {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : variety} {γ : ℝ → variety}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) γ 0) (hγ0 : γ 0 = x)
    (hπ : ∀ t, flagProjection (γ t) = flagProjection x) {s : variety → F}
    (hs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, F) s x) {w : F} (hw : w ≠ 0)
    (hsγ : HasDerivAt (s ∘ γ) w 0) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x, v ≠ 0 ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x v = 0 := by
  subst hγ0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) γ 0 1, fun hv ↦ hw ?_, ?_⟩
  · -- The velocity `w` of `s ∘ γ` is `ds (γ' 0)`.
    have h := DFunLike.congr_fun hsγ.hasFDerivAt.hasMFDerivAt.mfderiv 1
    rw [mfderiv_comp 0 hs hγ, ContinuousLinearMap.comp_apply, hv, map_zero] at h
    -- The tangent spaces of `ℝ` and `F` are `ℝ` and `F` by definition.
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ) = w := by simp
    exact (h.trans h1).symm
  · have hc : flagProjection ∘ γ = fun _ ↦ flagProjection (γ 0) := funext hπ
    have h := mfderiv_comp 0 (contMDiff_flagProjection.mdifferentiableAt (by simp)) hγ
    rw [hc, mfderiv_const] at h
    exact (DFunLike.congr_fun h 1).symm

/-- Moving $`i \ne 2` normalized coordinates along the first affine coordinate does not change the
coordinate $`2`. -/
private theorem insertNth_add_smul_single_apply_two {i : Fin 3} (hi : i ≠ 2) (z : Fin 2 → ℂ)
    (t : ℝ) :
    Fin.insertNth (α := fun _ ↦ ℂ) i 1 (z + t • (Pi.single 0 1 : Fin 2 → ℂ)) 2 =
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 z 2 := by
  obtain h2 : (2 : Fin 3) = i.succAbove 1 := by
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
  rw [h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  simp

/-- Over $`P_0`, moving the first line $`L_1 \subseteq P_0` along the first affine coordinate of a
standard chart containing it stays in $`X`: the coordinate $`2` of its normalized coordinates
remains zero. -/
private theorem affineChart_symm_add_smul_mem_variety {p L : ℙ ℂ (Fin 3 → ℂ)} {i : Fin 3}
    (hmem : (p, mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp), L) ∈ variety) (hi : p ∈ affineOpen i)
    (t : ℝ) :
    ((affineChart i).symm (affineChart i p + t • (Pi.single 0 1 : Fin 2 → ℂ)),
      mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp), L) ∈ variety := by
  -- `L₁ ⊆ P₀`: the normalized coordinates of `L₁` vanish at `2`, so `i ≠ 2`.
  have hp2 : Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i p) 2 = 0 := by
    have h := ((mem_variety_iff _).1 hmem).1
    rwa [← mk_insertNth_affineChart hi, orthogonal_mk, dotProduct_single, mul_one] at h
  have hi2 : i ≠ 2 := by
    rintro rfl
    simp at hp2
  have h2 := (insertNth_add_smul_single_apply_two hi2 (affineChart i p) t).trans hp2
  refine (mem_variety_iff _).2 ⟨?_, ?_, ((mem_variety_iff _).1 hmem).2.2⟩
  · rwa [affineChart_symm_apply, orthogonal_mk, dotProduct_single, mul_one]
  · rwa [affineChart_symm_apply, orthogonal_mk, single_dotProduct, one_mul]

/-- *The exceptional fibres are tangent to the kernel of $`d\pi`.* Over the plane $`P_0 = \ker e_2`,
the first line $`L_1` may move inside $`P_0` with $`P` and $`L` fixed. In a standard chart of the
first factor this is a straight line, so $`d\pi` kills a nonzero tangent vector at every point of
the exceptional locus. -/
private theorem exists_ne_zero_mfderiv_flagProjection_eq_zero {x : variety}
    (hx : x.val.2.1 = mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x, v ≠ 0 ∧
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x v = 0 := by
  obtain ⟨⟨p, P, L⟩, hmem⟩ := x
  dsimp only at hx
  subst hx
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p
  -- The curve moving `L₁` along the straight line `ℓ` of the chart of `i`.
  set ℓ : ℝ → Fin 2 → ℂ := fun t ↦ affineChart i p + t • (Pi.single 0 1 : Fin 2 → ℂ) with hℓ
  let γ : ℝ → variety := fun t ↦ ⟨_, affineChart_symm_add_smul_mem_variety hmem hi t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞ γ := by
    rw [(isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff_iff_comp]
    have hsymm := (contMDiff_affineChart_symm (𝕜 := ℂ) (n := 2) i ∞).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at hsymm
    exact (hsymm.comp (by fun_prop : ContDiff ℝ ∞ ℓ).contMDiff).prodMk contMDiff_const
  have hγ0 : (affineChart i).symm (ℓ 0) = p := by
    simpa [hℓ] using (affineChart i).left_inv (by rwa [affineChart_source])
  -- The affine coordinates of `L₁` in the chart of `i`, a smooth function near `x`.
  have hs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
      (fun y : variety ↦ affineChart i y.val.1) ⟨(p, _, L), hmem⟩ := by
    have hchart := (contMDiffOn_affineChart (𝕜 := ℂ) (n := 2) i ∞).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars] at hchart
    exact ((hchart.contMDiffAt ((isOpen_affineOpen i).mem_nhds hi)).comp _
      (contMDiff_fst.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff).contMDiffAt
      ).mdifferentiableAt (by simp)
  refine exists_ne_zero_mfderiv_flagProjection_eq_zero_of_curve (hγ.mdifferentiableAt (by simp))
    (Subtype.ext (Prod.ext hγ0 rfl)) (fun _ ↦ rfl) hs (w := Pi.single 0 1) (by simp) ?_
  -- Read in the chart of `i`, the curve is the straight line `ℓ`.
  have hsγ : (fun y : variety ↦ affineChart i y.val.1) ∘ γ = ℓ :=
    funext fun t ↦ (affineChart i).right_inv (by simp)
  rw [hsγ]
  have h : HasDerivAt ℓ ((1 : ℝ) • (Pi.single 0 1 : Fin 2 → ℂ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
  rwa [one_smul] at h

/-! ### Off the exceptional locus -/

/-- *Off $`P_0` the first line is $`P \cap P_0`.* For a point $`(L_1, P, L)` of $`X` with
$`P \ne P_0`, the line $`L_1`, orthogonal to the points $`[m]` and $`[e_2]` of $`P = \ker m` and
$`P_0 = \ker e_2`, is their cross product. -/
private theorem fst_eq_cross_of_mem_variety
    {y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)} (hy : y ∈ variety)
    (hP : y.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    y.1 = cross y.2.1 (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :=
  eq_cross_of_orthogonal hP (orthogonal_comm.1 ((mem_variety_iff y).1 hy).2.1)
    ((mem_variety_iff y).1 hy).1

/-- *Off the exceptional locus $`d\pi` is injective.* Near a point $`(L_1, P, L)` of $`X` with
$`P \ne P_0`, the inclusion of $`X` factors through $`\pi` as $`(P, L) \mapsto (P \cap P_0, P, L)`,
and the inclusion is an immersion. -/
private theorem injective_mfderiv_flagProjection_of_ne {x : variety}
    (hx : x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x) := by
  let Φ : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) →
      ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
    fun q ↦ (cross q.1 (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)), q)
  -- The map `P ↦ P ∩ P₀`, the cross product with `[e₂]`, is smooth at `P ≠ P₀`.
  have hc : ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun Q ↦ cross Q (mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp))) x.val.2.1 := by
    have h := ((contMDiffAt_cross hx (r := ∞)).comp (f := fun Q ↦ (Q, _)) _
      (contMDiffAt_id.prodMk contMDiffAt_const)).restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars] at h
  have hΦ : MDifferentiableAt (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) Φ (flagProjection x) :=
    ((hc.comp _ contMDiffAt_fst).prodMk contMDiffAt_id).mdifferentiableAt (by simp)
  have hopen : IsOpen {y : variety | y.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp)} :=
    isOpen_compl_singleton.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
  have heq : (Subtype.val : variety → _) =ᶠ[𝓝 x] Φ ∘ flagProjection := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact Prod.ext (fst_eq_cross_of_mem_variety y.property hy) rfl
  refine injective_mfderiv_of_injective_mfderiv_comp hΦ
    (contMDiff_flagProjection.mdifferentiableAt (by simp)) ?_
  have h := (isSmoothEmbedding_subtypeVal_variety_real ∞).isImmersion.mfderiv_injective (by simp) x
  rw [heq.mfderiv_eq, ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

/-- *$`\pi` is an immersion exactly off the exceptional locus.* The derivative of the projection
$`\pi (L_1, P, L) = (P, L)` to the flag manifold is injective at a point of $`X` exactly when $`P`
is not the plane $`P_0 = \ker e_2`, the point $`[e_2]` of the dual plane. Over $`P_0` the fibre of
$`\pi` is the projective line of the lines $`L_1 \subseteq P_0`, and $`d\pi` kills its tangent
vectors.
-/
theorem injective_mfderiv_flagProjection_iff (x : variety) :
    Function.Injective
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ)) flagProjection x) ↔
      x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp) := by
  refine ⟨fun h hx ↦ ?_, injective_mfderiv_flagProjection_of_ne⟩
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mfderiv_flagProjection_eq_zero hx
  exact hv (h (hv0.trans (map_zero _).symm))

/-! ### Degeneracy of the form -/

/-- *The form at $`a = 0` is degenerate exactly along the exceptional locus.* For positive weights
{lean}`b` and {lean}`c`, the restriction of $`0 \sigma_1 + b \sigma_2 + c \sigma_1` to $`X` is
nondegenerate at a point $`(L_1, P, L)` exactly when $`P` is not the plane $`P_0 = \ker e_2`. -/
theorem nondegenerate_bilinFormAt_varietyForm_zero_left_iff (hb : 0 < b) (hc : 0 < c)
    (x : variety) :
    ((varietyForm 0 b c).bilinFormAt x).Nondegenerate ↔
      x.val.2.1 ≠ mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp) := by
  rw [← injective_mfderiv_flagProjection_iff, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.ker_eq_bot, ← ker_bilinFormAt_varietyForm_zero_left hb hc,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]

end TauCeti.BottSamelson
