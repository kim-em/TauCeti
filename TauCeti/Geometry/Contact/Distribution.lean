/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Levi
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Distribution.Annihilator
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact distributions

A *contact structure* on a manifold $`M` is a field of hyperplanes $`\xi \subset TM` which is as far
from integrable as possible: its Levi form

$`L_{\xi} : \xi \times \xi \to TM / \xi`, $`L_{\xi}(U, V) = -[U, V] \bmod \xi`

({name}`TauCeti.distributionLeviForm`) is nondegenerate, in the sense that
$`u \mapsto L_{\xi} (u, \cdot)` is an isomorphism
$`\xi_x \simeq \operatorname{Hom}(\xi_x, T_x M / \xi_x)` at every point. This is
{forward_lean}`TauCeti.IsContactDistribution I n ξ`, for a $`C^n` distribution of rank
$`\dim M - 1`. The definition involves only the hyperplane field: no contact form, coorientation
or orientation of the line $`TM / \xi` is chosen, so it also covers contact structures which are
not the kernel of any global one-form.

Locally, a contact structure is the kernel of a contact form. Near every point, any $`C^n`
hyperplane field is the kernel of a nowhere vanishing $`C^n` one-form
({name}`TauCeti.IsContMDiffDistribution.exists_roughForm_ker_eq`), and for a contact structure every
such local defining form is a contact form at every point where it defines $`\xi`
({forward}`TauCeti.IsContactDistribution.exists_isContactFormAt`). Conversely, a hyperplane field
which near each point is the kernel of a one-form that is contact at that point is a contact
structure ({forward}`TauCeti.isContactDistribution_iff_forall_exists_isContactFormAt`). Both
directions rest on the comparison $`\alpha_x(L_{\xi}(u, v)) = d\alpha_x(u, v)` for a local defining
form $`\alpha` ({name}`TauCeti.RoughForm.isContactFormAt_iff_bijective_distributionLeviForm`). For a
global smooth one-form $`\alpha`, the kernel $`\ker \alpha` is a contact structure exactly when
$`\alpha` is a contact form
({forward}`TauCeti.SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution`), and
$`d\alpha` restricts to a linear symplectic form on each contact hyperplane $`\ker \alpha_x`
({name (scope := "TauCeti.Geometry.Contact.StableHamiltonian.Distribution")}`TauCeti.SmoothForm.kerSymplecticForm`
for $`\omega = d\alpha`, in
{module -checked}`TauCeti.Geometry.Contact.StableHamiltonian.Distribution`); for instance the
standard distribution $`\ker(dz - x\, dy)` on $`\mathbb{R}^3` is a contact structure
({name (scope := "TauCeti.Geometry.Contact.Standard")}`TauCeti.isContactDistribution_standardContactDistribution`,
in {module -checked}`TauCeti.Geometry.Contact.Standard`).

Being a contact structure is local and invariant under local diffeomorphisms: the pullback of a
contact structure along a local diffeomorphism is a contact structure
({forward}`TauCeti.IsContactDistribution.comap_mfderiv_of_isLocalDiffeomorph`), and a hyperplane
field whose pullback along a surjective local diffeomorphism is a contact structure is one itself
({forward}`TauCeti.IsContactDistribution.of_comap_mfderiv_of_isLocalDiffeomorph`). The second
statement builds contact structures on quotients, such as those which are the kernel of no global
one-form. Applied to the inclusion of an open subset, the first statement shows that the restriction
of a contact structure to an open subset, its pullback along the inclusion, is a contact structure
({forward}`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`), and so is its pointwise
restriction $`x \mapsto D x` ({forward}`TauCeti.IsContactDistribution.comp_subtypeVal`).

The Levi form of a contact structure is a nondegenerate alternating form with values in a line, so
the contact hyperplanes have even dimension and $`M` has odd dimension $`2 m + 1`
({forward}`TauCeti.IsContactDistribution.odd_finrank`). In dimension at least three a contact
structure is not involutive ({forward}`TauCeti.IsContactDistribution.not_isInvolutiveDistribution`),
so by Frobenius it has no integral hypersurfaces.

## Main definitions

* {forward_lean}`TauCeti.IsContactDistribution I n ξ`: $`\xi` is a $`C^n` hyperplane field with
  nondegenerate Levi form.

## Main results

* {forward}`TauCeti.IsContactDistribution.exists_isContactFormAt`: a contact structure is locally
  the kernel of a nowhere vanishing $`C^n` one-form, which is a contact form at each point of its
  domain.
* {forward}`TauCeti.IsContactDistribution.exists_smoothForm_ker_eq_isContactFormAt`: on a Hausdorff
  manifold, a smooth contact structure is defined near each point by a smooth one-form on the whole
  manifold.
* {forward}`TauCeti.IsContactDistribution.exists_smoothForm_eventually_kerDistribution_eq`: on a
  Hausdorff manifold, a smooth contact structure is near each point the kernel of a smooth one-form.
* {forward}`TauCeti.IsContactDistribution.exists_opens_isContactForm`: on a Hausdorff manifold, a
  smooth contact structure is near each point the kernel of a contact form on an open neighbourhood,
  restricted from a one-form on the whole manifold;
  {forward}`TauCeti.SmoothForm.mem_iff_apply_eq_zero_of_kerDistribution_eq_comap` tests membership
  in it.
* {forward}`TauCeti.isContactDistribution_iff_forall_exists_isContactFormAt`: a $`C^n` hyperplane
  field is a contact structure exactly when it is locally the kernel of one-forms that are contact.
* {forward}`TauCeti.IsContactDistribution.isContactFormAt_of_eventually_kerDistribution_eq`: a
  smooth one-form whose kernel is a contact structure near a point is a contact form at that point.
* {forward}`TauCeti.IsContactDistribution.comap_mfderiv_of_isLocalDiffeomorph`,
  {forward}`TauCeti.IsContactDistribution.of_comap_mfderiv_of_isLocalDiffeomorph`,
  {forward}`TauCeti.isContactDistribution_comap_mfderiv_iff_of_surjective`: contact structures pull
  back along local diffeomorphisms and descend along surjective ones;
  {forward}`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`,
  {forward}`TauCeti.IsContactDistribution.comp_subtypeVal`: the restriction of a contact structure
  to an open subset, its pullback along the inclusion, is a contact structure.
* {forward}`TauCeti.SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution`: a smooth
  one-form is a contact form exactly when its kernel is a contact structure.
* {forward}`TauCeti.IsContactDistribution.even_finrank` and
  {forward}`TauCeti.IsContactDistribution.odd_finrank`: contact hyperplanes have even dimension, and
  contact manifolds odd dimension.
* {forward}`TauCeti.IsContactDistribution.not_isInvolutiveDistribution`: contact structures in
  dimension at least three are not involutive.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.1 (contact structures as maximally non-integrable hyperplane fields, and their
  local defining forms).
-/

public section

noncomputable section

open Set Filter Function Module Bundle
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {n : ℕ∞ω} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

variable (I n) in
/-- A distribution {lean}`D` on a finite-dimensional manifold is a *contact distribution*, or
contact structure, of class $`C^n` when it is a $`C^n` field of hyperplanes, of rank $`\dim E - 1`,
whose Levi form is nondegenerate: at every point $`x`, the map $`u \mapsto L_D (u, \cdot)` is an
isomorphism from $`D x` onto $`\operatorname{Hom}(D x, T_x M / D x)`. No defining one-form or
coorientation is part of the data.

The model space {lean}`E` is required to be finite-dimensional: otherwise
{lean}`finrank ℝ E - 1 = 0`, and the zero distribution would satisfy every field without being a
hyperplane field. -/
structure IsContactDistribution [FiniteDimensional ℝ E]
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop where
  /-- A contact distribution is a $`C^n` distribution of rank $`\dim E - 1`. -/
  isContMDiffDistribution : IsContMDiffDistribution I n (finrank ℝ E - 1) D
  /-- A contact distribution is a proper subspace at each point, hence a hyperplane. -/
  ne_top (x : M) : D x ≠ ⊤
  /-- The Levi form of a contact distribution is nondegenerate. -/
  bijective_distributionLeviForm (x : M) : Bijective (distributionLeviForm D x)

namespace IsContactDistribution

variable [FiniteDimensional ℝ E]

/-- A contact structure of class $`C^n` is a contact structure of every lower class $`C^m`. -/
theorem of_le {m : ℕ∞ω} (hD : IsContactDistribution I n D) (hmn : m ≤ n) :
    IsContactDistribution I m D :=
  ⟨hD.isContMDiffDistribution.of_le hmn, hD.ne_top, hD.bijective_distributionLeviForm⟩

/-- A contact distribution is a hyperplane field: its rank is one less than the dimension of
{lean}`M`. -/
theorem finrank_add_one (hD : IsContactDistribution I n D) (x : M) :
    finrank ℝ (D x) + 1 = finrank ℝ E := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hk := hD.isContMDiffDistribution.finrank_eq x
  -- The tangent space at `x` is the model space `E`.
  have hT : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  -- On a zero-dimensional model space the only subspace would be `⊤`.
  have hE : finrank ℝ E ≠ 0 := fun h ↦ hD.ne_top x (Submodule.eq_top_of_finrank_eq (by omega))
  omega

/-- The contact line $`T_x M / D x` of a contact distribution is one-dimensional. -/
theorem finrank_quotient (hD : IsContactDistribution I n D) (x : M) :
    finrank ℝ (TangentSpace I x ⧸ D x) = 1 :=
  hD.isContMDiffDistribution.finrank_quotient (by have := hD.finrank_add_one x; omega) x

/-- On a nonempty manifold, the rank $`\dim M - 1` of a contact structure and the rank $`1` of its
contact line add up to the dimension of {lean}`M`. -/
theorem finrank_sub_one_add_one [Nonempty M] (hD : IsContactDistribution I n D) :
    finrank ℝ E - 1 + 1 = finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have := hD.finrank_add_one x
  omega

/-- *Contact hyperplanes have even dimension*, since the Levi form is a nondegenerate alternating
form with values in a line. -/
theorem even_finrank (hD : IsContactDistribution I n D) (x : M) : Even (finrank ℝ (D x)) :=
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.IsAlt.even_finrank_of_injective (fun u ↦ distributionLeviForm_self u)
    (hD.bijective_distributionLeviForm x).injective (hD.finrank_quotient x)

/-- *A contact manifold has odd dimension.* -/
theorem odd_finrank [Nonempty M] (hD : IsContactDistribution I n D) : Odd (finrank ℝ E) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [← hD.finrank_add_one x]
  exact (hD.even_finrank x).add_one

/-- *A contact structure is not involutive* in dimension at least three: its Levi form, which
measures the failure of involutivity, is nondegenerate on nonzero hyperplanes. -/
theorem not_isInvolutiveDistribution [Nonempty M] (hD : IsContactDistribution I n D)
    (hE : 1 < finrank ℝ E) : ¬IsInvolutiveDistribution I D := by
  obtain ⟨x⟩ := ‹Nonempty M›
  intro hinv
  -- A bijective zero map has trivial domain, so the hyperplane `D x` would be zero.
  have hinj := (hD.bijective_distributionLeviForm x).injective
  rw [hinv.distributionLeviForm_eq_zero x] at hinj
  have : Subsingleton (D x) := ⟨fun u v ↦ hinj (by simp)⟩
  have := hD.finrank_add_one x
  rw [finrank_zero_of_subsingleton] at this
  omega

end IsContactDistribution

/-! ### Local defining forms -/

variable [FiniteDimensional ℝ E]

/-- *A contact structure is locally defined by contact forms.* Every point of a $`C^n` contact
structure {lean}`D`, with $`1 \le n`, has an open neighbourhood $`U` on which {lean}`D` is the
kernel of a one-form $`\alpha` of class $`C^n` on $`U`; any such local defining form is a contact
form at every point of $`U`. -/
theorem IsContactDistribution.exists_isContactFormAt [IsManifold I (n + 1) M]
    (hD : IsContactDistribution I n D) (hn : 1 ≤ n) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ α : RoughForm I M ℝ 1,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U ∧
      ∀ y ∈ U, α.ker y = D y ∧ IsContactFormAt α y := by
  obtain ⟨U, hU, hxU, α, hα, hαD⟩ := hD.isContMDiffDistribution.exists_roughForm_ker_eq
    (hD.isContMDiffDistribution.finrank_eq x ▸ hD.finrank_add_one x) x
  refine ⟨U, hU, hxU, α, hα, fun y hy ↦ ⟨(hαD y hy).2, ?_⟩⟩
  obtain ⟨V, hV, hyV, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution y
  refine (RoughForm.isContactFormAt_iff_bijective_distributionLeviForm (hX.of_le hn)
    (hV.mem_nhds hyV) (((hα y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt
      (zero_lt_one.trans_le hn).ne') ?_).2 ⟨(hαD y hy).1, hD.bijective_distributionLeviForm y⟩
  exact eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ (hαD z hz).2

/-- *A smooth one-form defining a contact structure near a point is a contact form there.* If the
kernel of a smooth one-form {lean}`α` is the $`C^n` contact structure {lean}`D` near {lean}`x`, with
$`1 \le n`, then {lean}`α` is a contact form at {lean}`x`. -/
theorem IsContactDistribution.isContactFormAt_of_eventually_kerDistribution_eq
    (hD : IsContactDistribution I n D) (hn : 1 ≤ n) {α : SmoothForm I M ℝ 1} {x : M}
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) : IsContactFormAt α.val x := by
  obtain ⟨V, hV, hxV, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution x
  refine (RoughForm.isContactFormAt_iff_bijective_distributionLeviForm (hX.of_le hn)
    (hV.mem_nhds hxV) (α.mdifferentiableAt x)
    (hαD.mono fun y hy ↦ (SmoothForm.kerDistribution_eq_ker α y).symm.trans hy)).2
    ⟨?_, hD.bijective_distributionLeviForm x⟩
  rw [Ne, ← SmoothForm.kerDistribution_eq_top_iff, hαD.self_of_nhds]
  exact hD.ne_top x

/-- *A contact structure is defined near each point by a global contact form there.* Every point
{lean}`x` has an open neighbourhood $`W` and a smooth one-form $`\alpha` on all of {lean}`M` such
that, at every point of $`W`, the kernel of $`\alpha` is the contact hyperplane and $`\alpha` is a
contact form. -/
theorem IsContactDistribution.exists_smoothForm_ker_eq_isContactFormAt [IsManifold I ∞ M]
    [T2Space M] (hD : IsContactDistribution I ∞ D) (x : M) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∃ α : SmoothForm I M ℝ 1,
      ∀ y ∈ W, RoughForm.ker α.val y = D y ∧ IsContactFormAt α.val y := by
  obtain ⟨W, hW, hxW, α, hα, hαD⟩ := hD.isContMDiffDistribution.exists_isSmoothForm_ker_eq
    (hD.isContMDiffDistribution.finrank_eq x ▸ hD.finrank_add_one x) x
  refine ⟨W, hW, hxW, ⟨α, hα.mem_smoothBundleForms⟩, fun y hy ↦ ⟨(hαD y hy).2, ?_⟩⟩
  exact hD.isContactFormAt_of_eventually_kerDistribution_eq (by simp)
    (eventually_of_mem (hW.mem_nhds hy) fun z hz ↦
      (SmoothForm.kerDistribution_eq_ker _ z).trans (hαD z hz).2)

/-- *A contact structure is the kernel near each point of a smooth one-form on the whole
manifold.* -/
theorem IsContactDistribution.exists_smoothForm_eventually_kerDistribution_eq [IsManifold I ∞ M]
    [T2Space M] (hD : IsContactDistribution I ∞ D) (x : M) :
    ∃ α : SmoothForm I M ℝ 1, ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y := by
  obtain ⟨W, hW, hxW, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt x
  exact ⟨α, eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦
    (SmoothForm.kerDistribution_eq_ker α y).trans (hα y hy).1⟩

/-- *Contact structures are the hyperplane fields locally defined by contact forms.* A $`C^n`
distribution {lean}`D` of rank $`\dim E - 1`, with $`1 \le n`, is a contact structure exactly when
near every point $`x` it is the kernel of some one-form, differentiable at $`x`, which is a contact
form at $`x`. -/
theorem isContactDistribution_iff_forall_exists_isContactFormAt [IsManifold I (n + 1) M]
    (hD : IsContMDiffDistribution I n (finrank ℝ E - 1) D) (hn : 1 ≤ n) :
    IsContactDistribution I n D ↔ ∀ x, ∃ α : RoughForm I M ℝ 1,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x ∧
      (∀ᶠ y in 𝓝 x, α.ker y = D y) ∧ IsContactFormAt α x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨hD, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨U, hU, hxU, α, hα, hαD⟩ := h.exists_isContactFormAt hn x
    exact ⟨α, ((hα x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt
      (zero_lt_one.trans_le hn).ne', eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ (hαD y hy).1,
      (hαD x hxU).2⟩
  · obtain ⟨α, -, hαD, hα⟩ := h x
    rw [← hαD.self_of_nhds, Ne, RoughForm.ker_eq_top_iff]
    exact hα.ne_zero
  · obtain ⟨α, hαd, hαD, hα⟩ := h x
    obtain ⟨V, hV, hxV, X, hX⟩ := isContMDiffDistribution_iff.1 hD x
    exact ((RoughForm.isContactFormAt_iff_bijective_distributionLeviForm (hX.of_le hn)
      (hV.mem_nhds hxV) hαd hαD).1 hα).2

/-! ### Pullback and descent along local diffeomorphisms -/

section LocalDiffeomorph

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N] {D' : Π y : N, Submodule ℝ (TangentSpace J y)} {f : M → N} {m : ℕ∞ω}

/-- *Contact structures pull back along local diffeomorphisms.* The pullback
$`x \mapsto (df_x)^{-1}(D'(f(x)))` of a $`C^n` contact structure {lean}`D'` along a $`C^m` local
diffeomorphism {lean}`f`, with $`1 \le n` and $`n + 1 \le m`, is a $`C^n` contact structure. -/
theorem IsContactDistribution.comap_mfderiv_of_isLocalDiffeomorph
    (hD' : IsContactDistribution J n D') (hn : 1 ≤ n) (hf : IsLocalDiffeomorph I J m f)
    (hnm : n + 1 ≤ m) :
    IsContactDistribution I n (fun x ↦ (D' (f x)).comap (mfderiv I J f x).toLinearMap) := by
  have hm : 2 ≤ m := le_trans (by rw [← one_add_one_eq_two]; exact add_le_add hn le_rfl) hnm
  have hm0 : m ≠ 0 := (zero_lt_two.trans_le hm).ne'
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · exact isContMDiffDistribution_iff.2 fun x ↦ isEmptyElim x
    rw [(hf x).finrank_eq hm0]
    exact hD'.isContMDiffDistribution.comap_mfderiv_of_isLocalDiffeomorph hf hnm
  · intro htop
    refine hD'.ne_top (f x) (top_le_iff.1 ?_)
    rw [← LinearMap.range_eq_top.2 ((hf x).isInvertible_mfderiv hm0).surjective]
    exact LinearMap.range_le_iff_comap.2 htop
  · exact (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt hD'.isContMDiffDistribution
      hn (hf x) hm (.of_forall fun _ ↦ rfl)).1 (hD'.bijective_distributionLeviForm (f x))

/-- *Contact structures descend along surjective local diffeomorphisms.* Let {lean}`f` be a
surjective $`C^m` local diffeomorphism and {lean}`D'` a distribution on its target whose pullback
$`x \mapsto (df_x)^{-1}(D'(f(x)))` is a $`C^n` contact structure, with $`1 \le n` and
$`n + 1 \le m`. Then {lean}`D'` is a $`C^n` contact structure. -/
theorem IsContactDistribution.of_comap_mfderiv_of_isLocalDiffeomorph
    (hD : IsContactDistribution I n (fun x ↦ (D' (f x)).comap (mfderiv I J f x).toLinearMap))
    (hn : 1 ≤ n) (hf : IsLocalDiffeomorph I J m f) (hnm : n + 1 ≤ m) (hsurj : Surjective f) :
    IsContactDistribution J n D' := by
  have hm : 2 ≤ m := le_trans (by rw [← one_add_one_eq_two]; exact add_le_add hn le_rfl) hnm
  have hm0 : m ≠ 0 := (zero_lt_two.trans_le hm).ne'
  have hsmooth : IsContMDiffDistribution J n (finrank ℝ F - 1) D' := by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · exact isContMDiffDistribution_iff.2 fun y ↦ isEmptyElim (hsurj y).choose
    rw [← (hf x).finrank_eq hm0]
    exact hD.isContMDiffDistribution.of_comap_mfderiv_of_isLocalDiffeomorph hf hsurj hnm
  refine ⟨hsmooth, fun y htop ↦ ?_, fun y ↦ ?_⟩ <;> obtain ⟨x, rfl⟩ := hsurj y
  · exact hD.ne_top x (by simp only [htop, Submodule.comap_top])
  · exact (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt hsmooth hn (hf x) hm
      (.of_forall fun _ ↦ rfl)).2 (hD.bijective_distributionLeviForm x)

/-- *A distribution is a contact structure exactly when its pullback along a surjective local
diffeomorphism is.* For a surjective $`C^m` local diffeomorphism {lean}`f`, with $`1 \le n` and
$`n + 1 \le m`, a distribution {lean}`D'` on the target is a $`C^n` contact structure exactly when
its pullback $`x \mapsto (df_x)^{-1}(D'(f(x)))` is. -/
theorem isContactDistribution_comap_mfderiv_iff_of_surjective (hn : 1 ≤ n)
    (hf : IsLocalDiffeomorph I J m f) (hnm : n + 1 ≤ m) (hsurj : Surjective f) :
    IsContactDistribution I n (fun x ↦ (D' (f x)).comap (mfderiv I J f x).toLinearMap) ↔
      IsContactDistribution J n D' :=
  ⟨fun h ↦ h.of_comap_mfderiv_of_isLocalDiffeomorph hn hf hnm hsurj,
    fun h ↦ h.comap_mfderiv_of_isLocalDiffeomorph hn hf hnm⟩

/-- *Restriction of a contact structure to an open subset.* For an open subset {lean}`U` of
{lean}`M`, the pullback $`x \mapsto (d\iota_x)^{-1}(D x)` of a $`C^n` contact structure {lean}`D`,
with $`1 \le n`, along the inclusion $`\iota : U \to M` is a $`C^n` contact structure on {lean}`U`.
As $`d\iota_x` is the identity of the common tangent space
({name}`Submodule.comap_mfderiv_subtype_val`), it is the restriction $`x \mapsto D x` of {lean}`D`
to {lean}`U` ({forward}`TauCeti.IsContactDistribution.comp_subtypeVal`). -/
theorem IsContactDistribution.comap_mfderiv_subtypeVal (hD : IsContactDistribution I n D)
    (hn : 1 ≤ n) (U : TopologicalSpace.Opens M) :
    IsContactDistribution I n
      (fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :=
  hD.comap_mfderiv_of_isLocalDiffeomorph hn isLocalDiffeomorph_subtype_val le_rfl

/-- *Restriction of a contact structure to an open subset, pointwise form.* For an open subset
{lean}`U` of {lean}`M`, the restriction $`x \mapsto D x` of a $`C^n` contact structure {lean}`D`,
with $`1 \le n`, is a $`C^n` contact structure on {lean}`U`. It reads $`D x` in the tangent space of
{lean}`U`, which is that of {lean}`M` by definition of {name}`TangentSpace`; the pullback form
{name}`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal` is the one that carries the contact
line. -/
theorem IsContactDistribution.comp_subtypeVal (hD : IsContactDistribution I n D) (hn : 1 ≤ n)
    (U : TopologicalSpace.Opens M) : IsContactDistribution I n (fun x : U ↦ D x) := by
  simpa only [Submodule.comap_mfderiv_subtype_val] using hD.comap_mfderiv_subtypeVal hn U

end LocalDiffeomorph

/-! ### Kernels of contact forms -/

/-- *A smooth one-form is a contact form exactly when its kernel is a contact structure.* -/
theorem SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution [ENat.LEInfty n]
    [IsManifold I (n + 1) M] {α : SmoothForm I M ℝ 1} :
    α.IsContactForm ↔ IsContactDistribution I n α.kerDistribution := by
  -- The kernel of `α` at `x` is all of `T_x M` exactly when `α_x = 0`.
  have htop (x : M) : α.kerDistribution x ≠ ⊤ ↔ α.val x ≠ 0 := by
    rw [SmoothForm.kerDistribution_eq_ker, Ne, RoughForm.ker_eq_top_iff]
  rw [isContactForm_iff_forall_bijective_distributionLeviForm]
  exact ⟨fun h ↦ ⟨isContMDiffDistribution_kerDistribution fun x ↦ (h x).1,
    fun x ↦ (htop x).2 (h x).1, fun x ↦ (h x).2⟩,
    fun h x ↦ ⟨(htop x).1 (h.ne_top x), h.bijective_distributionLeviForm x⟩⟩

/-- The kernel of a contact form is a contact structure. -/
theorem SmoothForm.IsContactForm.isContactDistribution_kerDistribution [ENat.LEInfty n]
    [IsManifold I (n + 1) M] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    IsContactDistribution I n α.kerDistribution :=
  isContactForm_iff_isContactDistribution_kerDistribution.1 hα

/-- *Global contact forms of a contact structure are its nowhere-vanishing defining forms.* A smooth
one-form is a contact form with kernel the contact structure {lean}`D` exactly when it vanishes
nowhere and has kernel {lean}`D`. -/
theorem IsContactDistribution.isContactForm_and_kerDistribution_eq_iff [ENat.LEInfty n]
    [IsManifold I (n + 1) M] (hD : IsContactDistribution I n D) {α : SmoothForm I M ℝ 1} :
    α.IsContactForm ∧ α.kerDistribution = D ↔ ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x := by
  refine ⟨fun ⟨hα, hαD⟩ x ↦ ⟨hα.apply_ne_zero x, ?_⟩, fun h ↦ ?_⟩
  · rw [← SmoothForm.kerDistribution_eq_ker, hαD]
  · have hαD : α.kerDistribution = D :=
      funext fun x ↦ (SmoothForm.kerDistribution_eq_ker α x).trans (h x).2
    exact ⟨SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution.2 (hαD ▸ hD), hαD⟩

/-! ### Local contact forms on open subsets -/

/-- *A contact structure is near each point the kernel of a contact form on an open neighbourhood.*
Every point {lean}`x₀` of a smooth contact structure {lean}`D` on a Hausdorff manifold has an open
neighbourhood $`U` carrying a contact form $`\gamma` whose kernel is the restriction of {lean}`D` to
$`U`. Moreover $`\gamma` is the restriction to $`U` of a one-form $`\alpha` on the whole manifold
whose kernel is {lean}`D` at every point of $`U`. -/
theorem IsContactDistribution.exists_opens_isContactForm [IsManifold I ∞ M] [T2Space M]
    (hD : IsContactDistribution I ∞ D) (x₀ : M) :
    ∃ U : TopologicalSpace.Opens M, x₀ ∈ U ∧ ∃ γ : SmoothForm I U ℝ 1, γ.IsContactForm ∧
      (∀ y : U,
        γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) ∧
      ∃ α : SmoothForm I M ℝ 1, (∀ y ∈ U, RoughForm.ker α.val y = D y) ∧
        γ = SmoothForm.mpullback Subtype.val contMDiff_subtypeVal α := by
  obtain ⟨W, hW, hx₀, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt x₀
  refine ⟨⟨W, hW⟩, hx₀, SmoothForm.mpullback Subtype.val contMDiff_subtypeVal α,
    SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun y ↦
      (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α y).2 (hα y y.property).2,
    fun y ↦ ?_, α, fun y hy ↦ (hα y hy).1, rfl⟩
  rw [SmoothForm.kerDistribution_mpullback, SmoothForm.kerDistribution_eq_ker,
    (hα y y.property).1]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- On an open subset {lean}`U` carrying a one-form {lean}`γ` whose kernel is the restriction of
{lean}`D`, a tangent vector of {lean}`M` at a point of {lean}`U` lies in {lean}`D` exactly when
{lean}`γ` kills it. -/
theorem SmoothForm.mem_iff_apply_eq_zero_of_kerDistribution_eq_comap
    {U : TopologicalSpace.Opens M} {γ : SmoothForm I U ℝ 1}
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    (y : U) (w : TangentSpace I (y : M)) :
    w ∈ D y ↔ γ.val y ![(w : TangentSpace I y)] = 0 := by
  have h := SmoothForm.mem_kerDistribution (α := γ) (x := y) (v := (w : TangentSpace I y))
  rw [hγD y, Submodule.comap_mfderiv_subtype_val] at h
  exact h

end TauCeti
