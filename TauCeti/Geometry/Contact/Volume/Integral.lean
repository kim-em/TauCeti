/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The contact volume

Let $`\alpha` be a contact form on a manifold $`M` of dimension $`2 n + 1`. Its volume form
$`\alpha \wedge (d\alpha)^n` vanishes nowhere, and the orientation
$`\operatorname{volumeOrientation}(h\alpha, hn)` is the orientation on which it is positive
({name}`TauCeti.SmoothForm.IsContactForm.volumeOrientation`). The *contact volume* of $`\alpha` is

$`\operatorname{vol}(\alpha) = \int_M \alpha \wedge (d\alpha)^n`

against that orientation ({forward}`TauCeti.SmoothForm.IsContactForm.contactVolume`). On a compact
nonempty manifold it is positive ({forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_pos`). On
a noncompact manifold the volume form is not compactly supported, and the contact volume is the junk
value $`0`.

Pullback commutes with the wedge product, wedge powers and the exterior derivative, so a smooth map
$`f` pulls $`\beta \wedge (d\beta)^n` back to $`(f^* \beta) \wedge (d(f^* \beta))^n`
({forward}`TauCeti.SmoothForm.mpullback_wedge_wedgePow_mextDerivₗ`). By the change of variables
formula ({name}`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt`,
{name}`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationReversingAt`), the
integral of a top form is unchanged by an orientation-preserving diffeomorphism and changes sign
under an orientation-reversing one.

For contact forms this gives the transformation law of the contact volume. Let $`e : M \simeq N` be
a diffeomorphism with $`e^* \beta = f \alpha` for a function $`f`. By the scaling law
$`(f \alpha) \wedge (d(f \alpha))^n = f^{n+1} \alpha \wedge (d\alpha)^n`
({name}`TauCeti.SmoothForm.wedge_wedgePow_apply_of_eq_smul`), the map $`e` pulls the volume form of
$`\beta` back to $`f^{n+1}` times that of $`\alpha`. If $`f^{n+1} > 0` everywhere, as for a
coorientation-preserving contactomorphism, then $`e` preserves the two orientations and

$`\operatorname{vol}(\beta) = \int_M f^{n+1} \alpha \wedge (d\alpha)^n`

({forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_eq_integralTopForm_of_mpullback_eq_smul`);
if $`f^{n+1} < 0` everywhere, $`e` reverses them and the sign changes. In particular strict
contactomorphisms preserve the contact volume
({forward}`Diffeomorph.IsStrictContactomorphism.contactVolume_eq`), and a constant multiple scales
it by the absolute value of the constant:
$`\operatorname{vol}(c \alpha) = |c|^{n+1} \operatorname{vol}(\alpha)`
({forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_smul`).

*The positive multiplier in Gray stability cannot be removed.* Gray's theorem
({name (scope := "TauCeti.Geometry.Contact.Gray.Diffeotopy")}`TauCeti.SmoothForm.exists_diffeotopy_mpullback_eq_pos_smul`)
carries a family of contact forms on a closed manifold to the initial form only up to a positive
multiplier, and on a compact nonempty manifold this multiplier cannot be dropped. For
$`\alpha_t = (1 + t) \alpha` the kernel does not move, but no diffeomorphism $`\Phi` satisfies
$`\Phi^* \alpha_1 = \alpha_0`: it would make $`\Phi` a strict contactomorphism from $`\alpha` to
$`2 \alpha`, and a diffeomorphism pulling $`c \alpha` back to $`\alpha` forces $`|c| = 1`, since
$`\operatorname{vol}(\alpha) = \operatorname{vol}(c \alpha) = |c|^{n+1} \operatorname{vol}(\alpha)`
and $`\operatorname{vol}(\alpha) > 0`
({forward}`TauCeti.SmoothForm.IsContactForm.abs_eq_one_of_isStrictContactomorphism_smul`).

## Main definitions

* {forward}`TauCeti.SmoothForm.IsContactForm.contactVolume`: the integral of
  $`\alpha \wedge (d\alpha)^n` against the orientation of $`\alpha`.

## Main results

* {forward}`TauCeti.SmoothForm.mpullback_wedge_wedgePow_mextDerivₗ`:
  $`f^* (\beta \wedge (d\beta)^n) = (f^* \beta) \wedge (d(f^* \beta))^n`.
* {forward}`TauCeti.SmoothForm.mpullback_wedge_wedgePow_of_mpullback_eq_smul`: a map with
  $`f^* \beta = g \alpha` pulls $`\beta \wedge (d\beta)^n` back to
  $`g^{n+1} \alpha \wedge (d\alpha)^n`.
* {forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_pos`: the contact volume of a compact
  nonempty contact manifold is positive.
* {forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_eq_integralTopForm_of_mpullback_eq_smul`,
  {forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_eq_neg_integralTopForm_of_mpullback_eq_smul`:
  the contact volume under a diffeomorphism with $`e^* \beta = f \alpha`.
* {forward}`Diffeomorph.IsStrictContactomorphism.contactVolume_eq`: strict contactomorphisms
  preserve the contact volume.
* {forward}`TauCeti.SmoothForm.IsContactForm.contactVolume_smul`:
  $`\operatorname{vol}(c \alpha) = |c|^{n+1} \operatorname{vol}(\alpha)`.
* {forward}`TauCeti.SmoothForm.IsContactForm.abs_eq_one_of_isStrictContactomorphism_smul`: on a
  compact nonempty manifold, a diffeomorphism pulling $`c \alpha` back to $`\alpha` forces
  $`|c| = 1`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 (the volume form $`\alpha \wedge (d\alpha)^n`) and Theorem 2.2.2 (Gray stability).
* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Theorem 3.10 (Gray stability on closed manifolds).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {n : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A smooth map pulls the volume form $`\beta \wedge (d\beta)^n` of a one-form {lean}`β` back to
the volume form $`(f^* \beta) \wedge (d(f^* \beta))^n` of the pulled-back one-form. -/
theorem mpullback_wedge_wedgePow_mextDerivₗ (f : M → N) (hf : ContMDiff I J ∞ f)
    (β : SmoothForm J N ℝ 1) :
    mpullback f hf (wedge β ((mextDerivₗ J 1 β).wedgePow n)) =
      wedge (mpullback f hf β) ((mextDerivₗ I 1 (mpullback f hf β)).wedgePow n) := by
  rw [mpullback_wedge, mpullback_wedgePow, mextDerivₗ_mpullback]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- *Volume forms under a map with a multiplier.* If a smooth map {lean}`f` pulls {lean}`β` back to
$`g \alpha` for a differentiable function {lean}`g`, it pulls the volume form
$`\beta \wedge (d\beta)^n` back to $`g^{n+1} \alpha \wedge (d\alpha)^n`. -/
theorem mpullback_wedge_wedgePow_of_mpullback_eq_smul {f : M → N} (hf : ContMDiff I J ∞ f)
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} {g : M → ℝ}
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g) (hfβ : ∀ x, (mpullback f hf β).val x = g x • α.val x) :
    TauCeti.mpullback I J f (wedge β ((mextDerivₗ J 1 β).wedgePow n)).val =
      fun x ↦ g x ^ (n + 1) • (wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x := by
  rw [← coe_mpullback f hf, mpullback_wedge_wedgePow_mextDerivₗ]
  exact funext fun x ↦ wedge_wedgePow_apply_of_eq_smul (hg x) hfβ

end SmoothForm

end TauCeti

namespace TauCeti

namespace SmoothForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {n : ℕ} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}

namespace IsContactForm

/-- The *contact volume* of a contact form {lean}`α` on a manifold of dimension $`2 n + 1`: the
integral of its volume form $`\alpha \wedge (d\alpha)^n` against the orientation
{lean}`hα.volumeOrientation hn` on which that form is positive. It is positive on a compact nonempty
manifold ({forward}`IsContactForm.contactVolume_pos`) and is the junk value $`0` on a noncompact
one, where the volume form is not compactly supported. -/
def contactVolume (hα : α.IsContactForm) (hn : finrank ℝ E = 2 * n + 1) : ℝ :=
  integralTopForm (hα.volumeOrientation hn) (wedge α ((mextDerivₗ I 1 α).wedgePow n)).val

/-- The contact volume is the integral of $`\alpha \wedge (d\alpha)^n` against the orientation of
{lean}`α`. -/
theorem contactVolume_def (hα : α.IsContactForm) (hn : finrank ℝ E = 2 * n + 1) :
    hα.contactVolume hn =
      integralTopForm (hα.volumeOrientation hn) (wedge α ((mextDerivₗ I 1 α).wedgePow n)).val :=
  (rfl)

/-- *The contact volume is positive* on a compact nonempty manifold. -/
theorem contactVolume_pos [CompactSpace M] [Nonempty M] (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) : 0 < hα.contactVolume hn := by
  have : NeZero (1 + 2 * n) := ⟨by omega⟩
  rw [contactVolume_def, volumeOrientation_def]
  exact integralTopForm_ofTopForm_pos _ _ _

/-- *The contact volume under a diffeomorphism with a positive multiplier.* Let {lean}`α` and
{lean}`β` be contact forms on manifolds of dimension $`2 n + 1`, and let $`e : M \simeq N` be a
diffeomorphism with $`e^* \beta = f \alpha` and $`f^{n+1} > 0` everywhere, for instance a
coorientation-preserving contactomorphism with multiplier $`f > 0`. Then
$`\operatorname{vol}(\beta) = \int_M f^{n+1} \alpha \wedge (d\alpha)^n`, the integral taken against
the orientation of {lean}`α`. -/
theorem contactVolume_eq_integralTopForm_of_mpullback_eq_smul (hβ : β.IsContactForm)
    (hα : α.IsContactForm) (hn : finrank ℝ E = 2 * n + 1) (hn' : finrank ℝ F = 2 * n + 1)
    (e : M ≃ₘ⟮I, J⟯ N) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (he : ∀ x, (SmoothForm.mpullback e e.contMDiff β).val x = f x • α.val x)
    (hpos : ∀ x, 0 < f x ^ (n + 1)) :
    hβ.contactVolume hn' = integralTopForm (hα.volumeOrientation hn)
      (fun x ↦ f x ^ (n + 1) • (wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x) := by
  -- The diffeomorphism pulls the volume form of `β` back to `fⁿ⁺¹` times that of `α`.
  have hvol := mpullback_wedge_wedgePow_of_mpullback_eq_smul (n := n) e.contMDiff hf he
  have ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (hα.volumeOrientation hn)
      (hβ.volumeOrientation hn') e x := fun x ↦ by
    rw [volumeOrientation_def, volumeOrientation_def]
    exact Manifold.Orientation.isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul _ _ _ _ _ _
      (hpos x) (congrFun hvol x)
  rw [contactVolume_def, ← hvol]
  exact (e.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt ho
    (by simp)).symm

/-- *The contact volume under a diffeomorphism with a negative multiplier.* Let {lean}`α` and
{lean}`β` be contact forms on manifolds of dimension $`2 n + 1`, and let $`e : M \simeq N` be a
diffeomorphism with $`e^* \beta = f \alpha` and $`f^{n+1} < 0` everywhere, for instance a
contactomorphism with multiplier $`f < 0` when {lean}`n` is even. Then
$`\operatorname{vol}(\beta) = -\int_M f^{n+1} \alpha \wedge (d\alpha)^n`, the integral taken against
the orientation of {lean}`α`. -/
theorem contactVolume_eq_neg_integralTopForm_of_mpullback_eq_smul (hβ : β.IsContactForm)
    (hα : α.IsContactForm) (hn : finrank ℝ E = 2 * n + 1) (hn' : finrank ℝ F = 2 * n + 1)
    (e : M ≃ₘ⟮I, J⟯ N) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (he : ∀ x, (SmoothForm.mpullback e e.contMDiff β).val x = f x • α.val x)
    (hneg : ∀ x, f x ^ (n + 1) < 0) :
    hβ.contactVolume hn' = -integralTopForm (hα.volumeOrientation hn)
      (fun x ↦ f x ^ (n + 1) • (wedge α ((mextDerivₗ I 1 α).wedgePow n)).val x) := by
  have hvol := mpullback_wedge_wedgePow_of_mpullback_eq_smul (n := n) e.contMDiff hf he
  have ho : ∀ x, Manifold.Orientation.IsOrientationReversingAt (hα.volumeOrientation hn)
      (hβ.volumeOrientation hn') e x := fun x ↦ by
    rw [volumeOrientation_def, volumeOrientation_def]
    exact Manifold.Orientation.isOrientationReversingAt_ofTopForm_of_mpullback_eq_smul _ _ _ _ _ _
      (hneg x) (congrFun hvol x)
  rw [contactVolume_def, ← hvol]
  exact neg_eq_iff_eq_neg.1
    (e.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationReversingAt ho
      (by simp)).symm

/-- *Scaling of the contact volume.* Multiplying a contact form on a manifold of dimension
$`2 n + 1` by a nonzero constant {lean}`c` multiplies its contact volume by $`|c|^{n+1}`. For
{lean}`n` even and $`c < 0` the orientation of $`c \alpha` is opposite to that of {lean}`α`, which
turns the factor $`c^{n+1}` of the volume forms into $`|c|^{n+1}`. -/
theorem contactVolume_smul (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0)
    (hn : finrank ℝ E = 2 * n + 1) :
    ((isContactForm_smul_iff hc).2 hα).contactVolume hn = |c| ^ (n + 1) * hα.contactVolume hn := by
  have hcα : ∀ x, (c • α).val x = c • α.val x := fun _ ↦ rfl
  rw [contactVolume_def, contactVolume_def, wedge_smul_wedgePow_mextDerivₗ_smul, Submodule.coe_smul,
    integralTopForm_smul]
  rcases (pow_ne_zero (n + 1) hc).lt_or_gt with hneg | hpos
  · rw [hα.volumeOrientation_eq_neg_of_eq_smul _ hn (fun _ ↦ mdifferentiableAt_const) hcα
      fun _ ↦ hneg, integralTopForm_neg, ← abs_pow, abs_of_neg hneg]
    ring
  · rw [hα.volumeOrientation_eq_of_eq_smul _ hn (fun _ ↦ mdifferentiableAt_const) hcα
      fun _ ↦ hpos, ← abs_pow, abs_of_pos hpos]

/-- *Strict contactomorphisms preserve the contact volume.* A diffeomorphism {lean}`e` with
$`e^* \beta = \alpha` between manifolds of dimension $`2 n + 1` satisfies
$`\operatorname{vol}(\alpha) = \operatorname{vol}(\beta)`. -/
theorem _root_.Diffeomorph.IsStrictContactomorphism.contactVolume_eq {e : M ≃ₘ⟮I, J⟯ N}
    (h : e.IsStrictContactomorphism α β) (hα : α.IsContactForm) (hβ : β.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) (hn' : finrank ℝ F = 2 * n + 1) :
    hα.contactVolume hn = hβ.contactVolume hn' := by
  rw [hβ.contactVolume_eq_integralTopForm_of_mpullback_eq_smul hα hn hn' e (f := fun _ ↦ 1)
    mdifferentiable_const (fun x ↦ by rw [Diffeomorph.isStrictContactomorphism_def.1 h, one_smul])
    fun _ ↦ by simp, contactVolume_def]
  simp

/-- *Sharpness of Gray stability for contact forms.* On a compact nonempty manifold of dimension
$`2 n + 1`, a diffeomorphism {lean}`e` pulling $`c \alpha` back to the contact form {lean}`α` forces
$`|c| = 1`: the contact volumes satisfy
$`\operatorname{vol}(\alpha) = \operatorname{vol}(c \alpha) = |c|^{n+1} \operatorname{vol}(\alpha)`
with $`\operatorname{vol}(\alpha) > 0`. So for the family $`\alpha_t = (1 + t) \alpha`, whose kernel
does not move, no diffeomorphism pulls $`\alpha_1 = 2 \alpha` back to $`\alpha_0`, and Gray
stability carries contact forms to the initial form only up to a positive multiplier. -/
theorem abs_eq_one_of_isStrictContactomorphism_smul [CompactSpace M] [Nonempty M]
    (hα : α.IsContactForm) (hn : finrank ℝ E = 2 * n + 1) {e : M ≃ₘ⟮I, I⟯ M} {c : ℝ}
    (h : e.IsStrictContactomorphism α (c • α)) : |c| = 1 := by
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨x⟩ := ‹Nonempty M›
    refine hα.apply_ne_zero x ?_
    rw [← Diffeomorph.isStrictContactomorphism_def.1 h, zero_smul, map_zero]
    rfl
  have hcα := (isContactForm_smul_iff hc).2 hα
  have hvol := h.contactVolume_eq hα hcα hn hn
  rw [contactVolume_smul hα hc hn] at hvol
  have hpow : (|c| ^ (n + 1) - 1) * hα.contactVolume hn = 0 := by
    rw [sub_mul, one_mul, ← hvol, sub_self]
  replace hpow := sub_eq_zero.1 ((mul_eq_zero.1 hpow).resolve_right (hα.contactVolume_pos hn).ne')
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) (Nat.succ_ne_zero n)).1 hpow

end IsContactForm

end SmoothForm

end TauCeti
