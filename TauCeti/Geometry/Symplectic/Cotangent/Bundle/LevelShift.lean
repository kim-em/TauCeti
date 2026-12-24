/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Magnetic shifts between levels of the cotangent moment map

Let a Lie group $`G`, with Lie algebra $`\mathfrak{g}`, act smoothly on a manifold $`Q`, and let
$`\langle\mu(q, p), \xi\rangle = p(\xi_Q(q))` be the moment map of the cotangent-lifted action on
$`T\cdot Q` ({name}`TauCeti.CotangentBundle.momentMap`). Translating the fibres of $`T\cdot Q` by a
one-form $`\alpha`, $`\tau_{\alpha} (q, p) = (q, p + \alpha_q)`, changes the canonical form
$`\omega = -d\lambda` to $`\omega - \pi^* d\alpha`
({name}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm`). This
file records how it moves the moment map:

$`\mu(\tau_{\alpha} (q, p)) (\xi) = \mu(q, p) (\xi) + \alpha(\xi_Q(q))`

({forward}`TauCeti.CotangentBundle.momentMap_vectorBundleTranslateDiffeomorph_apply`).

In cotangent bundle reduction at a nonzero value $`\nu_0 \in \mathfrak{g}^*`, the one-form is
$`\alpha = \langle\nu_0, A\rangle` for a principal connection $`A` of the free action, which pairs
every fundamental vector field with a constant:
$`\alpha(\xi_Q) = \langle\nu_0, A(\xi_Q)\rangle = -\nu_0(\xi)` for the convention $`A(\xi_Q) = -\xi`
of a left action. This file works with the real one-form $`\alpha` alone, under the hypothesis that
$`\alpha(\xi_Q(q)) = c(\xi)` for every point $`q` and every $`\xi`, for some
$`c \in \mathfrak{g}^*`. Then:

* $`\tau_{\alpha}` adds $`c` to the moment map, $`\mu \circ \tau_{\alpha} = \mu + c`
  ({forward}`TauCeti.CotangentBundle.momentMap_vectorBundleTranslateDiffeomorph`), so it carries
  each level $`\mu^{-1}(\nu)` onto the level $`\mu^{-1}(\nu + c)`
  ({forward}`TauCeti.CotangentBundle.image_vectorBundleTranslateDiffeomorph_preimage_momentMap`).
  For the connection form, $`c = -\nu_0`, and with $`\nu = \nu_0` this is the shift of
  $`\mu^{-1}(\nu_0)` onto the horizontal covectors $`\mu^{-1}(0)`
  ({forward}`TauCeti.CotangentBundle.momentMap_vectorBundleTranslateDiffeomorph_eq_zero_iff`).
* If $`\alpha` is moreover $`G`-invariant, $`\tau_{\alpha}` commutes with the cotangent-lifted
  action ({forward}`TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_smul`). Comparing the
  equivariance of $`\mu` on both sides then shows that the value $`c` is necessarily fixed by the
  coadjoint action, $`\operatorname{Ad}^*_g c = c`, as soon as $`Q` is nonempty
  ({forward}`TauCeti.CotangentBundle.coadjointRepresentation_apply_eq_self_of_forall_eval_eq`).
* The *magnetic term* $`d\alpha` of the shifted symplectic form is $`G`-invariant, by naturality of
  the exterior derivative ({name}`TauCeti.SmoothForm.mextDerivₗ_mpullback`), and horizontal:
  $`d\alpha(\xi_Q, v) = 0` for every fundamental vector field $`\xi_Q` and every tangent vector $`v`
  ({name}`TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`). This is Cartan's formula
  $`0 = L_{\xi_Q} \alpha = \iota_{\xi_Q} d\alpha + d(\alpha(\xi_Q))`, in which
  $`\alpha(\xi_Q) = c(\xi)` is constant. An invariant horizontal form is basic: it is the form that
  descends to the quotient $`Q / G` as the magnetic term of the reduced form. For
  $`\alpha = \langle\nu_0, A\rangle` with $`\nu_0` coadjoint-invariant it is
  $`\langle\nu_0, F_A\rangle`, the $`\nu_0`-component of the curvature, since $`\nu_0` vanishes on
  brackets.
* *Change of connection.* If two one-forms $`\alpha` and $`\alpha'` pair the fundamental vector
  fields with the same $`c`, their difference $`\beta = \alpha' - \alpha` annihilates them, and
  $`\tau_{\alpha}'` is $`\tau_{\alpha}` followed by $`\tau_{\beta}`
  ({forward}`TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_trans_sub`), a fibre
  translation by a horizontal one-form which preserves every level of $`\mu`
  ({forward}`TauCeti.CotangentBundle.momentMap_vectorBundleTranslateDiffeomorph_sub`).

The construction of principal connections, the descent of $`d\alpha` to $`Q / G` and the
identification of the reduced space at $`\nu_0` with $`T\cdot(Q / G)` carrying
$`\omega_{\mathrm{can}} + \operatorname{pr}^* \beta_{\nu_0}` belong to the quotient theory and are
not part of this file.

## References

* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §12.1 (momentum maps of cotangent lifts and their shifts by one-forms).
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.2
  (cotangent bundle reduction: the magnetic term).
-/

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]

/-! ### The moment map of a translated covector -/

section Translate

variable [IsManifold I 1 M] (α : SmoothForm I M ℝ 1)

/-- *Fibre translation shifts the cotangent moment map.* Translating a covector $`p` at $`x` by the
value of a one-form {lean}`α` adds $`\alpha(\xi_M(x))` to its moment map:
$`\mu(x, p + \alpha_x)(\xi) = \mu(x, p)(\xi) + \alpha(\xi_M(x))`. -/
theorem momentMap_vectorBundleTranslateDiffeomorph_apply (z : CotangentBundle I M)
    (ξ : GroupLieAlgebra IG G) :
    momentMap IG G (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff z) ξ =
      momentMap IG G z ξ + α.val z.proj ![fundamentalVectorField I ξ z.proj] := by
  simp [momentMap_apply]

variable {α} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-- If a one-form {lean}`α` pairs every fundamental vector field with the constant $`c(\xi)`,
translating the fibres by {lean}`α` adds {lean}`c` to the cotangent moment map:
$`\mu \circ \tau_{\alpha} = \mu + c`. -/
theorem momentMap_vectorBundleTranslateDiffeomorph
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = c ξ) (z : CotangentBundle I M) :
    momentMap IG G (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff z) = momentMap IG G z + c := by
  ext ξ
  rw [momentMap_vectorBundleTranslateDiffeomorph_apply, hα, LinearMap.add_apply]

/-- If a one-form {lean}`α` pairs every fundamental vector field with the constant $`c(\xi)`, the
covectors translated by {lean}`α` into the level $`\mu^{-1}(\nu + c)` are exactly those of the level
$`\mu^{-1}(\nu)`. -/
theorem preimage_vectorBundleTranslateDiffeomorph_preimage_momentMap
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = c ξ)
    (ν : Module.Dual ℝ (GroupLieAlgebra IG G)) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff ⁻¹' (momentMap IG G ⁻¹' {ν + c}) =
      momentMap IG G ⁻¹' {ν} := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, momentMap_vectorBundleTranslateDiffeomorph hα,
    add_left_inj]

/-- If a one-form {lean}`α` pairs every fundamental vector field with $`-\nu(\xi)`, translation by
{lean}`α` carries the level $`\mu^{-1}(\nu)` of the cotangent moment map exactly onto the zero
level. -/
theorem momentMap_vectorBundleTranslateDiffeomorph_eq_zero_iff
    {ν : Module.Dual ℝ (GroupLieAlgebra IG G)}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -ν ξ) (z : CotangentBundle I M) :
    momentMap IG G (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff z) = 0 ↔ momentMap IG G z = ν := by
  rw [momentMap_vectorBundleTranslateDiffeomorph (c := -ν)
    fun x ξ ↦ (hα x ξ).trans (LinearMap.neg_apply ν ξ).symm, add_neg_eq_zero]

/-- *The magnetic shift between moment levels.* If a one-form {lean}`α` pairs every fundamental
vector field with the constant $`c(\xi)`, translating the fibres by {lean}`α` carries the level
$`\mu^{-1}(\nu)` of the cotangent moment map onto the level $`\mu^{-1}(\nu + c)`. -/
theorem image_vectorBundleTranslateDiffeomorph_preimage_momentMap
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = c ξ)
    (ν : Module.Dual ℝ (GroupLieAlgebra IG G)) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff '' (momentMap IG G ⁻¹' {ν}) =
      momentMap IG G ⁻¹' {ν + c} := by
  rw [← preimage_vectorBundleTranslateDiffeomorph_preimage_momentMap hα ν,
    image_preimage_eq _ fun y ↦ ⟨_, Diffeomorph.apply_symm_apply _ y⟩]

/-- A one-form annihilating every fundamental vector field translates the fibres without moving
the cotangent moment map: $`\mu \circ \tau_{\beta} = \mu`. -/
theorem momentMap_vectorBundleTranslateDiffeomorph_of_forall_eq_zero {β : SmoothForm I M ℝ 1}
    (hβ : ∀ x (ξ : GroupLieAlgebra IG G), β.val x ![fundamentalVectorField I ξ x] = 0)
    (z : CotangentBundle I M) :
    momentMap IG G (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv β)
        (SmoothForm.degreeOneEquiv β).contMDiff z) = momentMap IG G z := by
  rw [momentMap_vectorBundleTranslateDiffeomorph (c := 0)
    (fun x ξ ↦ by rw [hβ, LinearMap.zero_apply]), add_zero]

/-- *Change of connection.* If two one-forms {lean}`α` and {lean}`α'` pair every fundamental vector
field with the same constant $`c(\xi)`, their difference annihilates the fundamental vector fields,
so translation by $`\alpha' - \alpha` preserves the cotangent moment map. -/
theorem momentMap_vectorBundleTranslateDiffeomorph_sub {α' : SmoothForm I M ℝ 1}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I ξ x] = c ξ) (z : CotangentBundle I M) :
    momentMap IG G (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (α' - α))
        (SmoothForm.degreeOneEquiv (α' - α)).contMDiff z) = momentMap IG G z :=
  momentMap_vectorBundleTranslateDiffeomorph_of_forall_eq_zero
    (fun x ξ ↦ by simp [hα, hα']) z

/-- *Change of connection.* Translation by {lean}`α'` is translation by {lean}`α` followed by
translation by the difference $`\alpha' - \alpha`. When {lean}`α` and {lean}`α'` pair the
fundamental vector fields with the same constant, this difference annihilates them
({name}`TauCeti.CotangentBundle.momentMap_vectorBundleTranslateDiffeomorph_sub`). -/
theorem vectorBundleTranslateDiffeomorph_trans_sub (α' : SmoothForm I M ℝ 1) :
    (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff).trans
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (α' - α))
          (SmoothForm.degreeOneEquiv (α' - α)).contMDiff) =
      vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α')
        (SmoothForm.degreeOneEquiv α').contMDiff := by
  rw [vectorBundleTranslateDiffeomorph_trans]
  exact Diffeomorph.ext fun z ↦ by
    simp only [vectorBundleTranslateDiffeomorph_apply, map_sub, ContMDiffSection.coe_sub,
      add_sub_cancel]

end Translate

/-! ### Invariant one-forms -/

section Invariant

variable [IsManifold I 2 M] [ContMDiffConstSMul I ∞ G M] {α : SmoothForm I M ℝ 1}

omit [TopologicalSpace G] in
/-- *Translation by a one-form invariant under one element.* If a one-form {lean}`α` is invariant
under $`g^{-1}`, translating the fibres by {lean}`α` commutes with the cotangent lift of {lean}`g`.
-/
theorem vectorBundleTranslateDiffeomorph_smul_of_mpullback_inv_smul_eq {g : G}
    (hg : SmoothForm.mpullback (fun x : M ↦ g⁻¹ • x) (contMDiff_const_smul g⁻¹) α = α)
    (z : CotangentBundle I M) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff (g • z) =
      g • vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff z := by
  rw [smul_eq_mk g z, smul_eq_mk g, vectorBundleTranslateDiffeomorph_apply,
    vectorBundleTranslateDiffeomorph_apply]
  refine CotangentBundle.ext rfl fun w ↦
    congrArg (z.snd (mfderiv I I (fun x : M ↦ g⁻¹ • x) (g • z.proj) w) + ·) ?_
  exact (SmoothForm.degreeOneEquiv_apply_apply_vec α _ w).trans
    ((SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq hg z.proj w).trans
      (SmoothForm.degreeOneEquiv_apply_apply_vec α _ _).symm)

omit [TopologicalSpace G] in
/-- *Translation by an invariant one-form is equivariant.* If a one-form {lean}`α` is invariant
under the action of {lean}`G`, translating the fibres by {lean}`α` commutes with the
cotangent-lifted action. -/
theorem vectorBundleTranslateDiffeomorph_smul
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g) α = α)
    (g : G) (z : CotangentBundle I M) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff (g • z) =
      g • vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff z :=
  vectorBundleTranslateDiffeomorph_smul_of_mpullback_inv_smul_eq (hinv g⁻¹) z

end Invariant

section Coadjoint

variable [LieGroup IG ∞ G] [IsManifold I ∞ M] [ContMDiffSMul IG I ∞ G M]
  [ContMDiffConstSMul I ∞ G M] {α : SmoothForm I M ℝ 1}

/-- *The shift value is coadjoint-invariant.* If an invariant one-form {lean}`α` on a nonempty
manifold pairs every fundamental vector field with the constant $`c(\xi)`, then {lean}`c` is fixed
by the coadjoint action, $`\operatorname{Ad}^*_g c = c`. Equivalently, magnetic shifts by invariant
one-forms only connect levels whose difference is a coadjoint-invariant value. -/
theorem coadjointRepresentation_apply_eq_self_of_forall_eval_eq [Nonempty M]
    {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = c ξ) (g : G) :
    Lie.coadjointRepresentation ℝ IG G g c = c := by
  let z : CotangentBundle I M := zeroSection (E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Classical.arbitrary M)
  -- Compute `μ(τ_α (g • z))` along both sides of the equivariance of `τ_α`.
  have h := congrArg (momentMap IG G) (vectorBundleTranslateDiffeomorph_smul hinv g z)
  rw [momentMap_vectorBundleTranslateDiffeomorph hα, momentMap_smul, momentMap_smul,
    momentMap_vectorBundleTranslateDiffeomorph hα, map_add, add_right_inj] at h
  exact h.symm

end Coadjoint

end TauCeti.CotangentBundle
