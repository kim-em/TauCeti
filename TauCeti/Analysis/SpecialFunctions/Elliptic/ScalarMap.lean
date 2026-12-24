/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import Mathlib.GroupTheory.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar maps between period lattices

Let $`L` and $`L'` be period pairs with lattices $`\Lambda` and $`\Lambda'`, and let
$`\alpha \in \mathbb{C}` with $`\alpha \Lambda \subseteq \Lambda'`. Multiplication by $`\alpha`
induces a group homomorphism $`\mathbb{C} / \Lambda \to \mathbb{C} / \Lambda'`. Through the complex
uniformizations $`\mathbb{C} / \Lambda \simeq_{+} E_{\Lambda}(\mathbb{C})`
({name}`PeriodPair.weierstrassPointEquiv`), induced by the point maps with
$`P(z) = (\mathcal{P}(z), \mathcal{P}'(z) / 2)` for $`z \notin \Lambda` and $`P(z) = 0` for
$`z \in \Lambda`, this is a group homomorphism between the points of the two Weierstrass curves,

  $`\operatorname{scalarPointHom}(\alpha, h) : E_{\Lambda}(\mathbb{C}) \to_{+} E_{\Lambda'}(\mathbb{C})`,
  $`P_{\Lambda}(z) \mapsto P_{\Lambda}'(\alpha z)`.

For $`\alpha \ne 0` these are the analytic isogenies of the complex uniformization. This file proves
the basic dictionary between them and the lattices:

* the identity and composition laws: $`\alpha = 1` gives the identity and $`\beta \circ \alpha` is
  $`\beta \alpha`;
* additivity in the scalar, and the map of $`\alpha` vanishes exactly when $`\alpha = 0`;
* integer scalars give the multiplication-by-$`n` maps of the group law;
* the kernel of the map of $`\alpha \ne 0` is the image of $`\alpha^{-1} \Lambda'`, and its
  cardinality (the degree) is the index $`[\Lambda' : \alpha \Lambda]`, which is finite and nonzero;
* the *dual*: for $`\alpha \ne 0`, if $`n = [\Lambda' : \alpha \Lambda]` then
  $`(n / \alpha) \Lambda' \subseteq \Lambda`, and the two composites of the maps of $`\alpha` and of
  $`n / \alpha` are multiplication by $`n`.

## Main definitions

* {forward}`PeriodPair.scalarPointHom`: the homomorphism of additive groups from
  $`E_{\Lambda}(\mathbb{C})` to $`E_{\Lambda'}(\mathbb{C})` induced by $`z \mapsto \alpha z`.

## Main results

* {forward}`PeriodPair.scalarPointHom_weierstrassPoint`:
  $`P_{\Lambda}(z) \mapsto P_{\Lambda}'(\alpha z)`.
* {forward}`PeriodPair.scalarPointHom_one`, {forward}`PeriodPair.scalarPointHom_comp`,
  {forward}`PeriodPair.scalarPointHom_scalarPointHom`: functoriality.
* {forward}`PeriodPair.scalarPointHom_intCast`: the map of $`n : \mathbb{Z}` is multiplication by
  $`n`.
* {forward}`PeriodPair.scalarPointHom_add`, {forward}`PeriodPair.scalarPointHom_eq_zero_iff`: the
  scalar maps are additive in the scalar and vanish only for the scalar $`0`.
* {forward}`PeriodPair.weierstrassPoint_mem_ker_scalarPointHom_iff`: $`P_{\Lambda}(z)` lies in the
  kernel iff $`\alpha z \in \Lambda'`.
* {forward}`PeriodPair.scalarPointHom_surjective`: the map of $`\alpha \ne 0` is surjective.
* {forward}`PeriodPair.natCard_ker_scalarPointHom`: its kernel has $`[\Lambda' : \alpha \Lambda]`
  elements; this index is computed as a determinant, and shown finite, by
  {name}`PeriodPair.relIndex_lattice_smul_eq_natAbs` and
  {name}`PeriodPair.relIndex_lattice_smul_ne_zero`.
* {forward}`PeriodPair.scalarPointHom_dual_comp`, {forward}`PeriodPair.scalarPointHom_comp_dual`:
  the dual map.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.4.
-/

public noncomputable section

namespace PeriodPair

variable {L L' L'' : PeriodPair}

/-! ### The homomorphism induced by a scalar -/

/-- The homomorphism of additive groups from $`E_{\Lambda}(\mathbb{C})` to
$`E_{\Lambda'}(\mathbb{C})` induced by multiplication by {lean}`α` on $`\mathbb{C}`, for
$`\alpha \Lambda \subseteq \Lambda'`: it sends $`P_{\Lambda}(z)` to $`P_{\Lambda}'(\alpha z)`
({forward}`PeriodPair.scalarPointHom_weierstrassPoint`). -/
def scalarPointHom (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    L.weierstrassCurve.toAffine.Point →+ L'.weierstrassCurve.toAffine.Point :=
  (L'.weierstrassPointEquiv.toAddMonoidHom.comp
    (QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft α) fun z hz ↦ by simpa using h z hz)).comp
      L.weierstrassPointEquiv.symm.toAddMonoidHom

/-- The characteristic property of the scalar map: $`P_{\Lambda}(z) \mapsto P_{\Lambda}'(\alpha z)`.
-/
@[simp]
lemma scalarPointHom_weierstrassPoint (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) (z : ℂ) :
    scalarPointHom α h (L.weierstrassPoint z) = L'.weierstrassPoint (α * z) := by
  simp [scalarPointHom, weierstrassPointEquiv_symm_weierstrassPoint, weierstrassPointEquiv_mk]

/-- The scalar $`1` induces the identity. -/
@[simp]
lemma scalarPointHom_one :
    scalarPointHom (L := L) (L' := L) 1 (fun z hz ↦ by simpa using hz) = AddMonoidHom.id _ :=
  L.pointHom_ext fun z ↦ by simp

/-- *Functoriality.* The composite of the maps induced by {lean}`α` and by {lean}`β` is the map
induced by $`\beta \alpha`. -/
lemma scalarPointHom_comp {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L'.lattice, β * z ∈ L''.lattice) :
    (scalarPointHom β hβ).comp (scalarPointHom α hα) =
      scalarPointHom (β * α) (fun z hz ↦ by simpa [mul_assoc] using hβ _ (hα z hz)) :=
  L.pointHom_ext fun z ↦ by simp [mul_assoc]

/-- *Functoriality, pointwise.* Applying the maps induced by {lean}`α` and then by {lean}`β` is
applying the map induced by $`\beta \alpha`. -/
@[simp]
lemma scalarPointHom_scalarPointHom {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L'.lattice, β * z ∈ L''.lattice) (P : L.weierstrassCurve.toAffine.Point) :
    scalarPointHom β hβ (scalarPointHom α hα P) =
      scalarPointHom (β * α) (fun z hz ↦ by simpa [mul_assoc] using hβ _ (hα z hz)) P :=
  DFunLike.congr_fun (scalarPointHom_comp hα hβ) P

/-- The scalar $`n : \mathbb{Z}` induces multiplication by {lean}`n` in the group of points. -/
lemma scalarPointHom_intCast (n : ℤ) (P : L.weierstrassCurve.toAffine.Point) :
    scalarPointHom (n : ℂ) (fun _ hz ↦ L.intCast_mul_mem_lattice n hz) P = n • P := by
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [scalarPointHom_weierstrassPoint, zsmul_weierstrassPoint]

/-- The scalar maps are additive in the scalar. -/
lemma scalarPointHom_add {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L.lattice, β * z ∈ L'.lattice) :
    scalarPointHom (α + β) (fun z hz ↦ by rw [add_mul]; exact add_mem (hα z hz) (hβ z hz)) =
      scalarPointHom α hα + scalarPointHom β hβ :=
  L.pointHom_ext fun z ↦ by simp [add_mul]

/-- The scalar $`0` induces the zero map. -/
@[simp]
lemma scalarPointHom_zero : scalarPointHom (L := L) (L' := L') 0 (fun z _ ↦ by simp) = 0 :=
  L.pointHom_ext fun z ↦ by simp [weierstrassPoint_zero]

/-! ### Kernel and degree -/

/-- $`P_{\Lambda}(z)` is in the kernel of the map induced by {lean}`α` exactly when
$`\alpha z \in \Lambda'`. -/
lemma weierstrassPoint_mem_ker_scalarPointHom_iff {α : ℂ}
    (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) (z : ℂ) :
    L.weierstrassPoint z ∈ (scalarPointHom α h).ker ↔ α * z ∈ L'.lattice := by
  rw [AddMonoidHom.mem_ker, scalarPointHom_weierstrassPoint, weierstrassPoint_eq_zero_iff]

/-- The map induced by a nonzero scalar is surjective. -/
lemma scalarPointHom_surjective {α : ℂ} (hα : α ≠ 0) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    Function.Surjective (scalarPointHom α h) := by
  intro P
  obtain ⟨w, rfl⟩ := L'.weierstrassPoint_surjective P
  exact ⟨L.weierstrassPoint (α⁻¹ * w), by simp [mul_inv_cancel_left₀ hα]⟩

/-- A scalar map vanishes exactly when the scalar is $`0`. -/
@[simp]
lemma scalarPointHom_eq_zero_iff {α : ℂ} (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    scalarPointHom α h = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hα ↦ ?_, fun hα ↦ by subst hα; exact scalarPointHom_zero⟩
  obtain ⟨P, hP⟩ := scalarPointHom_surjective hα h (L'.weierstrassPoint (L'.ω₁ / 2))
  rw [h0, AddMonoidHom.zero_apply, eq_comm, weierstrassPoint_eq_zero_iff] at hP
  exact L'.ω₁_div_two_notMem_lattice hP

/-- The homomorphism of additive groups from $`\Lambda'` to $`E_{\Lambda}(\mathbb{C})`,
$`l' \mapsto P_{\Lambda}(\alpha^{-1} l')`. For $`\alpha \ne 0` its kernel is
$`\alpha \Lambda \cap \Lambda'`, and if moreover $`\alpha \Lambda \subseteq \Lambda'` then its range
is the kernel of the map induced by {lean}`α`. -/
private def kerParam (α : ℂ) : L'.lattice.toAddSubgroup →+ L.weierstrassCurve.toAffine.Point :=
  (L.weierstrassPointHom.comp (AddMonoidHom.mulLeft α⁻¹)).comp
    L'.lattice.toAddSubgroup.subtype

/-- The value of {name}`kerParam` on $`l'` is $`P_{\Lambda}(\alpha^{-1} l')`. -/
private lemma kerParam_apply (α : ℂ) (l : L'.lattice.toAddSubgroup) :
    kerParam (L := L) α l = L.weierstrassPoint (α⁻¹ * l) := by
  simp [kerParam]

/-- The range of {name}`kerParam` is the kernel of the map induced by $`\alpha \ne 0`. -/
private lemma range_kerParam {α : ℂ} (hα : α ≠ 0) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    (kerParam (L := L) (L' := L') α).range = (scalarPointHom α h).ker := by
  ext P
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [AddMonoidHom.mem_range, weierstrassPoint_mem_ker_scalarPointHom_iff]
  constructor
  · rintro ⟨l, hl⟩
    rw [kerParam_apply] at hl
    have hmem : α * (α⁻¹ * l) ∈ L'.lattice := by
      rw [mul_inv_cancel_left₀ hα]
      exact l.property
    have hsub : α * (α⁻¹ * l) - α * z ∈ L'.lattice := by
      rw [← mul_sub]
      exact h _ (L.weierstrassPoint_eq_weierstrassPoint_iff.mp hl)
    simpa using L'.lattice.sub_mem hmem hsub
  · intro hz
    exact ⟨⟨α * z, hz⟩, by simp [kerParam_apply, inv_mul_cancel_left₀ hα]⟩

/-- The kernel of {name}`kerParam` is $`c \Lambda \cap \Lambda'`, as a subgroup of $`\Lambda'`. -/
private lemma ker_kerParam (c : ℂˣ) :
    (kerParam (L := L) (L' := L') (c : ℂ)).ker =
      (c • L).lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
  ext l
  rw [AddMonoidHom.mem_ker, kerParam_apply, weierstrassPoint_eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
  conv_rhs => rw [← mul_inv_cancel_left₀ c.ne_zero (l : ℂ)]
  rw [mul_mem_lattice_smul_iff]

/-- *The degree is the index.* For $`c \ne 0` with $`c \Lambda \subseteq \Lambda'`, the kernel of
the map induced by {lean}`c` has $`[\Lambda' : c \Lambda]` elements. -/
theorem natCard_ker_scalarPointHom (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    Nat.card (scalarPointHom (c : ℂ) h).ker =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  rw [AddSubgroup.relIndex, ← ker_kerParam, AddSubgroup.index_ker, range_kerParam c.ne_zero h]

/-! ### The dual -/

/-- *The dual, on the source.* With $`n = [\Lambda' : c \Lambda]`, the map induced by $`n / c` after
the map induced by {lean}`c` is multiplication by $`n` on $`E_{\Lambda}(\mathbb{C})`. -/
theorem scalarPointHom_dual_comp (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    (scalarPointHom _ fun _ ↦ relIndex_div_mul_mem_lattice c).comp (scalarPointHom (c : ℂ) h) =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup •
        AddMonoidHom.id L.weierstrassCurve.toAffine.Point := by
  refine L.pointHom_ext fun z ↦ ?_
  simp [nsmul_weierstrassPoint, ← mul_assoc, div_mul_cancel₀ _ c.ne_zero]

/-- *The dual, on the target.* With $`n = [\Lambda' : c \Lambda]`, the map induced by {lean}`c`
after the map induced by $`n / c` is multiplication by $`n` on $`E_{\Lambda}'(\mathbb{C})`. -/
theorem scalarPointHom_comp_dual (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    (scalarPointHom (c : ℂ) h).comp (scalarPointHom _ fun _ ↦ relIndex_div_mul_mem_lattice c) =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup •
        AddMonoidHom.id L'.weierstrassCurve.toAffine.Point := by
  refine L'.pointHom_ext fun z ↦ ?_
  simp [nsmul_weierstrassPoint, ← mul_assoc, mul_div_cancel₀ _ c.ne_zero]

end PeriodPair
