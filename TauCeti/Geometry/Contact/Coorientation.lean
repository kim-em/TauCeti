/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Quotient
import TauCeti.Geometry.Manifold.Distribution.Coorientation.Neighborhood
import scripts.DocRoles

set_option doc.verso true

/-!
# Coorientable contact structures and global contact forms

A contact structure $`\xi` ({name}`TauCeti.IsContactDistribution`) is defined by its hyperplanes
alone. Locally it is the kernel of a contact form, and the local contact forms at a point are the
nonzero elements of the annihilator line $`\xi^0 \subseteq T\cdot M`
({name}`TauCeti.CotangentBundle.annihilatorSpace`). A global contact form with kernel $`\xi` is
extra data: it exists exactly when $`\xi` is _coorientable_, that is, when the line $`\xi^0` admits
a continuous section vanishing nowhere, and exactly when the smooth line bundle $`\xi^0` is trivial.
As $`\xi^0` is the dual of the contact line $`L = TM / \xi`, in which the Levi form of $`\xi` takes
its values, a global contact form also exists exactly when $`L` is trivial
({forward (full := TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient)}`exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient`,
in the namespace {name}`TauCeti.IsContactDistribution`). A continuous choice of nonzero covectors in
$`\xi^0`, up to positive multiples, is a coorientation ({name}`TauCeti.IsCoorientation`), and every
coorientation is the coorientation of a contact form
({forward}`TauCeti.IsContactDistribution.exists_isContactForm_pos_smul`,
{forward}`TauCeti.IsContactDistribution.exists_isContactForm_coorientation_eq`). On a nonempty
connected manifold a coorientable contact structure has exactly two coorientations, those of
$`\alpha` and $`-\alpha` for any contact form $`\alpha` defining it
({name}`TauCeti.IsCoorientation.ncard_setOf_isCoorientation`,
{name}`TauCeti.SmoothForm.coorientation_neg`). Equivalently, a coorientation is an orientation of
the contact line $`L`, a continuous choice of a positive side of the contact hyperplanes
({name}`TauCeti.IsContMDiffDistribution.isCoorientation_iff_exists_vectorBundleOrientation_quotient`),
so a global contact form exists exactly when $`L` is orientable
({forward (full := TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_nonempty_vectorBundleOrientation_quotient)}`exists_isContactForm_kerDistribution_eq_iff_nonempty_vectorBundleOrientation_quotient`,
in the namespace {name}`TauCeti.IsContactDistribution`).

These statements specialize the results for smooth hyperplane fields in
{module}`TauCeti.Geometry.Manifold.Distribution.Coorientation`: a one-form with kernel a contact
structure which vanishes nowhere is a contact form
({name}`TauCeti.IsContactDistribution.isContactForm_and_kerDistribution_eq_iff`).

Coorientability can also be asked for only along a subset. If the annihilator line has a continuous
section vanishing nowhere along an inducing map $`\iota : X \to M`, then some contact form with
kernel $`\xi` is defined on an open neighbourhood of the image of $`\iota`, and is a positive
multiple of that section along $`\iota`
({forward}`TauCeti.IsContactDistribution.exists_opens_isContactForm_pos_smul`), even when $`\xi` is
not coorientable on all of $`M`.

## Main results

* {forward}`TauCeti.IsContactDistribution.exists_isContactForm_pos_smul`: every coorientation of a
  contact structure is induced by a global contact form.
* {forward}`TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_continuous`:
  a contact structure is the kernel of a global contact form exactly when it is coorientable.
* {forward}`TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_trivialization`:
  a contact structure is the kernel of a global contact form exactly when its annihilator line
  bundle is smoothly trivial.
* {forward (full := TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient)}`exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient`,
  in the namespace {name}`TauCeti.IsContactDistribution`: equivalently, when its contact line
  $`TM / \xi` is smoothly trivial.
* {forward}`TauCeti.IsContactDistribution.exists_isContactForm_coorientation_eq`: every
  coorientation of a contact structure is the coorientation of a contact form.
* {forward (full := TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_nonempty_vectorBundleOrientation_quotient)}`exists_isContactForm_kerDistribution_eq_iff_nonempty_vectorBundleOrientation_quotient`,
  in the namespace {name}`TauCeti.IsContactDistribution`: a contact structure is the kernel of a
  global contact form exactly when its contact line $`TM / \xi` is orientable.
* {forward}`TauCeti.IsContactDistribution.exists_isContactForm_kerDistribution_eq_iff_exists_isCoorientation`
  states that a contact structure is the kernel of a global contact form exactly when it has a
  coorientation.
* {forward}`TauCeti.IsContactDistribution.exists_opens_isContactForm_pos_smul`: a contact structure
  whose annihilator line is trivial along a subset is the kernel of a contact form near it.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 and Lemma 1.1.1 (coorientable contact structures and global contact forms).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {σ : Π x : M, TangentSpace I x →L[ℝ] ℝ}

namespace IsContactDistribution

variable [T2Space M] [SigmaCompactSpace M]

/-- *Every coorientation of a contact structure comes from a contact form.* Let {lean}`σ` be a
continuous section of the annihilator line $`D^0` of a contact structure {lean}`D` on a Hausdorff
σ-compact manifold, vanishing nowhere. Then some contact form $`\alpha` with kernel {lean}`D` is, at
every point, a positive multiple of {lean}`σ`. -/
theorem exists_isContactForm_pos_smul (hD : IsContactDistribution I ∞ D)
    (hσ : Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x))
    (hσ₀ : ∀ x, σ x ≠ 0) (hσD : ∀ x, σ x ∈ CotangentBundle.annihilatorSpace I D x) :
    ∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D ∧
      ∀ x, ∃ c : ℝ, 0 < c ∧ SmoothForm.degreeOneEquiv α x = c • σ x := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨hc, hk⟩ := hD.isContactForm_and_kerDistribution_eq_iff (α := 0).2 isEmptyElim
    exact ⟨0, hc, hk, isEmptyElim⟩
  have hk := hD.finrank_sub_one_add_one
  obtain ⟨α, hα⟩ :=
    hD.isContMDiffDistribution.exists_smoothForm_pos_smul hk hσ hσ₀ hσD
  obtain ⟨hαc, hαD⟩ := hD.isContactForm_and_kerDistribution_eq_iff.2 fun x ↦ (hα x).1
  exact ⟨α, hαc, hαD, fun x ↦ (hα x).2⟩

/-- *A contact structure is the kernel of a global contact form exactly when it is
coorientable.* On a Hausdorff σ-compact manifold, a contact structure {lean}`D` is the kernel of a
global contact form exactly when its annihilator line $`D^0` has a continuous section vanishing
nowhere. -/
theorem exists_isContactForm_kerDistribution_eq_iff_exists_continuous
    (hD : IsContactDistribution I ∞ D) :
    (∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D) ↔
      ∃ σ : Π x : M, TangentSpace I x →L[ℝ] ℝ,
        (Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) ∧
        ∀ x, σ x ≠ 0 ∧ σ x ∈ CotangentBundle.annihilatorSpace I D x := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  simp only [hD.isContactForm_and_kerDistribution_eq_iff]
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ ↦ ⟨isEmptyElim, continuous_of_discreteTopology, isEmptyElim⟩,
      fun _ ↦ ⟨0, isEmptyElim⟩⟩
  exact hD.isContMDiffDistribution.exists_smoothForm_ker_eq_iff_exists_continuous
    hD.finrank_sub_one_add_one

/-- *A contact structure is the kernel of a global contact form exactly when its annihilator line is
trivial.* On a nonempty Hausdorff σ-compact manifold, a contact structure {lean}`D` is the kernel of
a contact form exactly when its annihilator line bundle $`D^0`
({name}`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`) has a smooth linear trivialization
over all of {lean}`M`. -/
theorem exists_isContactForm_kerDistribution_eq_iff_exists_trivialization [Nonempty M]
    (hD : IsContactDistribution I ∞ D) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := hD.isContMDiffDistribution.annihilatorFiberBundle hD.finrank_sub_one_add_one
    letI := hD.isContMDiffDistribution.annihilatorVectorBundle hD.finrank_sub_one_add_one
    (∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D) ↔
      ∃ (e : Trivialization (Fin 1 → ℝ)
          (π (Fin 1 → ℝ) fun x ↦ CotangentBundle.annihilatorSpace I D x)) (_ : e.IsLinear ℝ),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear M (Fin 1 → ℝ) I ∞).maximalAtlas
          (TotalSpace (Fin 1 → ℝ) fun x ↦ CotangentBundle.annihilatorSpace I D x) ∧
        e.baseSet = univ := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  simp only [hD.isContactForm_and_kerDistribution_eq_iff]
  exact hD.isContMDiffDistribution.exists_smoothForm_ker_eq_iff_exists_trivialization
    hD.finrank_sub_one_add_one

/-- *A contact structure is the kernel of a global contact form exactly when its contact line is
trivial.* On a nonempty Hausdorff σ-compact manifold, a contact structure {lean}`D` is the kernel of
a contact form exactly when its contact line $`L = TM / D`
({name}`TauCeti.IsContMDiffDistribution.quotientPrebundle`), the line in which the Levi form of
{lean}`D` takes its values, has a smooth linear trivialization over all of {lean}`M`. -/
theorem exists_isContactForm_kerDistribution_eq_iff_exists_trivialization_quotient [Nonempty M]
    (hD : IsContactDistribution I ∞ D) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).totalSpaceTopology
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).toFiberBundle
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).toVectorBundle
    (∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D) ↔
      ∃ (e : Trivialization (Fin 1 → ℝ) (π (Fin 1 → ℝ) fun x ↦ TangentSpace I x ⧸ D x))
        (_ : e.IsLinear ℝ),
        e.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear M (Fin 1 → ℝ) I ∞).maximalAtlas
          (TotalSpace (Fin 1 → ℝ) fun x ↦ TangentSpace I x ⧸ D x) ∧ e.baseSet = univ := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  simp only [hD.isContactForm_and_kerDistribution_eq_iff]
  exact hD.isContMDiffDistribution.exists_smoothForm_ker_eq_iff_exists_trivialization_quotient
    hD.finrank_sub_one_add_one

/-- *Every coorientation of a contact structure is the coorientation of a contact form.* On a
Hausdorff σ-compact manifold, every coorientation {lean}`o` of a contact structure {lean}`D`
({name}`TauCeti.IsCoorientation`) is the coorientation of a contact form with kernel {lean}`D`: one
positive for {lean}`o` at every point. -/
theorem exists_isContactForm_coorientation_eq (hD : IsContactDistribution I ∞ D)
    {o : Π x : M, Orientation ℝ (CotangentBundle.annihilatorSpace I D x) (Fin 1)}
    (ho : IsCoorientation I D o) :
    ∃ (α : SmoothForm I M ℝ 1) (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x),
      α.IsContactForm ∧ α.coorientation hα = o := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨hc, -⟩ := hD.isContactForm_and_kerDistribution_eq_iff (α := 0).2 isEmptyElim
    exact ⟨0, isEmptyElim, hc, funext isEmptyElim⟩
  obtain ⟨α, hα, rfl⟩ :=
    ho.exists_coorientation_eq hD.isContMDiffDistribution hD.finrank_sub_one_add_one
  exact ⟨α, hα, (hD.isContactForm_and_kerDistribution_eq_iff.2 hα).1, rfl⟩

/-- *A contact structure is the kernel of a global contact form exactly when it has a
coorientation.* On a Hausdorff σ-compact manifold, a contact structure {lean}`D` is the kernel of a
contact form exactly when it has a coorientation ({name}`TauCeti.IsCoorientation`). -/
theorem exists_isContactForm_kerDistribution_eq_iff_exists_isCoorientation
    (hD : IsContactDistribution I ∞ D) :
    (∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D) ↔
      ∃ o, IsCoorientation I D o := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  simp only [hD.isContactForm_and_kerDistribution_eq_iff]
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ ↦ ⟨isEmptyElim, isCoorientation_iff.2 isEmptyElim⟩, fun _ ↦ ⟨0, isEmptyElim⟩⟩
  exact (hD.isContMDiffDistribution.exists_isCoorientation_iff hD.finrank_sub_one_add_one).symm

/-- *A contact structure is the kernel of a global contact form exactly when its contact line is
orientable.* On a nonempty Hausdorff σ-compact manifold, a contact structure {lean}`D` is the kernel
of a contact form exactly when its contact line $`L = TM / D`
({name}`TauCeti.IsContMDiffDistribution.quotientPrebundle`) has an orientation. The orientations of
$`L` are the coorientations of {lean}`D`
({name}`TauCeti.IsContMDiffDistribution.isCoorientation_iff_exists_vectorBundleOrientation_quotient`).
-/
theorem exists_isContactForm_kerDistribution_eq_iff_nonempty_vectorBundleOrientation_quotient
    [Nonempty M] (hD : IsContactDistribution I ∞ D) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).totalSpaceTopology
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).toFiberBundle
    letI := (hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one
      ).toVectorBundle
    (∃ α : SmoothForm I M ℝ 1, α.IsContactForm ∧ α.kerDistribution = D) ↔
      Nonempty (VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1)) := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  simp only [hD.isContactForm_and_kerDistribution_eq_iff]
  exact hD.isContMDiffDistribution
    |>.exists_smoothForm_ker_eq_iff_nonempty_vectorBundleOrientation_quotient
      hD.finrank_sub_one_add_one

end IsContactDistribution

/-- *A contact structure with a trivial contact line along a subset is defined by a contact form
near it.* Let {lean}`D` be a contact structure on a Hausdorff second-countable manifold,
$`\iota : X \to M` an inducing map, and $`\sigma q` a nonzero covector annihilating $`D(\iota(q))`,
depending continuously on $`q`. Then on some open neighbourhood $`W` of the image of {lean}`ι` there
is a contact form with kernel {lean}`D`, which at every point $`\iota q` is a positive multiple of
$`\sigma q`. The contact structure need not be coorientable away from the image. -/
theorem IsContactDistribution.exists_opens_isContactForm_pos_smul [T2Space M]
    [SecondCountableTopology M] (hD : IsContactDistribution I ∞ D) {X : Type*} [TopologicalSpace X]
    {ι : X → M} (hι : Topology.IsInducing ι) {σ : Π q : X, TangentSpace I (ι q) →L[ℝ] ℝ}
    (hσ : Continuous fun q ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (ι q) (σ q))
    (hσ₀ : ∀ q, σ q ≠ 0) (hσD : ∀ q, σ q ∈ CotangentBundle.annihilatorSpace I D (ι q)) :
    ∃ W : TopologicalSpace.Opens M, range ι ⊆ W ∧ ∃ α : SmoothForm I W ℝ 1, α.IsContactForm ∧
      α.kerDistribution = (fun y : W ↦ D y) ∧
      ∀ q (hq : ι q ∈ W), ∃ c : ℝ, 0 < c ∧ SmoothForm.degreeOneEquiv α ⟨ι q, hq⟩ = c • σ q := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsManifold I (∞ + 1) (⊤ : TopologicalSpace.Opens M) :=
      IsManifold.of_le (n := ∞) (by simp)
    have hDtop : IsContactDistribution I ∞ (fun y : (⊤ : TopologicalSpace.Opens M) ↦ D y) :=
      hD.comp_subtypeVal (by simp) ⊤
    obtain ⟨hαc, hαD⟩ := hDtop.isContactForm_and_kerDistribution_eq_iff (α := 0).2
      fun y ↦ isEmptyElim (y : M)
    exact ⟨⊤, fun _ ⟨q, _⟩ ↦ isEmptyElim (ι q), 0, hαc, hαD, fun q ↦ isEmptyElim (ι q)⟩
  obtain ⟨W, hιW, α, hα, hpos⟩ := hD.isContMDiffDistribution.exists_opens_smoothForm_pos_smul
    hD.finrank_sub_one_add_one hι hσ hσ₀ hσD
  have : IsManifold I (∞ + 1) W := IsManifold.of_le (n := ∞) (by simp)
  have hDW : IsContactDistribution I ∞ (fun y : W ↦ D y) :=
    hD.comp_subtypeVal (by simp) W
  obtain ⟨hαc, hαD⟩ := hDW.isContactForm_and_kerDistribution_eq_iff.2 hα
  exact ⟨W, hιW, α, hαc, hαD, hpos⟩

end TauCeti
