/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.Group.CharacterExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting commutative topological groups along open divisible subgroups and free quotients

A subgroup $`D` of a commutative topological group $`G` is a _topological direct factor_ when
$`G \simeq_{\mathrm{t}*} D \times (G / D)` (an isomorphism of topological groups) compatibly with
the inclusion of $`D` and the quotient map. A continuous retraction $`r` of $`G` onto $`D`, a
continuous homomorphism produces such a splitting, $`x \mapsto (r x, x D)`
({forward}`Subgroup.continuousMulEquivProdQuotientOfRetraction`); its inverse uses the continuous
section $`x D \mapsto x \cdot (r x)^{-1}` of the quotient map.

Two situations supply the retraction or the section without any further topological input.

* *Open divisible subgroups split.* If $`D` is open and divisible, the identity of $`D` extends to a
  homomorphism $`G \to D` because a divisible abelian group is injective (Baer's criterion), and the
  extension is continuous because it is continuous on the open subgroup $`D`. Hence $`G` is
  isomorphic to $`D \times (G / D)` with $`G / D` discrete
  ({forward}`Subgroup.exists_continuousMulEquiv_prod_of_isOpen_of_divisible`).
* *Free discrete quotients split.* A surjective continuous homomorphism $`q` of $`G` onto a discrete
  group $`F` that is projective as a $`\mathbb{Z}`-module, for instance free abelian, has a
  homomorphic section, continuous because $`F` is discrete, and
  $`G \simeq_{\mathrm{t}*} \ker q \times F` (an isomorphism of topological groups)
  ({forward}`ContinuousMonoidHom.exists_continuousMulEquiv_ker_prod_of_surjective`). The kernel of
  $`q` is open, since $`F` is discrete.

In the structure theory of locally compact abelian groups the first splitting detaches an open
divisible subgroup $`\mathbb{R}^a \times \mathbb{T}^b` (the identity component) from a group locally
isomorphic to a vector group, and the second splits off the discrete free part of an open surjection
onto $`\mathbb{R}^n \times \mathbb{Z}^k`.

## Main definitions

* {forward}`Subgroup.continuousMulEquivProdQuotientOfRetraction`: the splitting
  $`G \simeq_{\mathrm{t}*} D \times (G / D)` (an isomorphism of topological groups) attached to a
  continuous retraction onto $`D`.

## Main results

* {forward}`Subgroup.exists_continuous_retraction_of_isOpen_of_divisible`: an open divisible
  subgroup is a continuous retract.
* {forward}`Subgroup.exists_continuousMulEquiv_prod_of_isOpen_of_divisible`: an open divisible
  subgroup is a topological direct factor.
* {forward}`ContinuousMonoidHom.exists_rightInverse_of_surjective`: a continuous surjection onto a
  discrete projective group has a continuous homomorphic section.
* {forward}`ContinuousMonoidHom.exists_continuousMulEquiv_ker_prod_of_surjective`: the corresponding
  splitting $`G \simeq_{\mathrm{t}*} \ker q \times F` (an isomorphism of topological groups).

## References

* L. Fuchs, _Infinite abelian groups_, Vol. I, Academic Press (1970), §§20–21 (divisible groups
  are injective and are direct summands).
* N. Bourbaki, _General Topology_, Chapters 1–4, Springer (1989), Chapter III, § 6 (products and
  direct sums of topological groups).
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- *Splitting along a continuous retraction.* A continuous homomorphism {lean}`r : G →ₜ* D` onto a
subgroup {lean}`D` of a commutative topological group that restricts to the identity of {lean}`D`
identifies {lean}`G` with $`D \times (G / D)` as topological groups, through
$`x \mapsto (r x, x D)`. -/
noncomputable def continuousMulEquivProdQuotientOfRetraction (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) : G ≃ₜ* D × (G ⧸ D) :=
  ContinuousMulEquiv.kerProdOfRightInverse (quotientMkContinuousMonoidHom D)
    (ContinuousMonoidHom.quotientLift
      { toMonoidHom := MonoidHom.id G / D.subtype.comp r.toMonoidHom
        continuous_toFun := continuous_id.div' (continuous_subtypeVal.comp r.continuous) } D
      fun d hd ↦ by
        simpa [MonoidHom.mem_ker, div_eq_one] using congrArg Subtype.val (hr ⟨d, hd⟩).symm)
    (fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp)
    fun x ↦ by rw [quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff]

/-- The splitting attached to a retraction {lean}`r` pairs {lean}`r` with the quotient map. -/
@[simp]
theorem continuousMulEquivProdQuotientOfRetraction_apply (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (x : G) :
    D.continuousMulEquivProdQuotientOfRetraction r hr x = (r x, (x : G ⧸ D)) := by
  ext <;> simp [continuousMulEquivProdQuotientOfRetraction]

/-- The inverse of the splitting attached to a retraction {lean}`r` sends {lean}`(d, (x : G ⧸ D))`
to $`d \cdot (x / r x)`. -/
@[simp]
theorem continuousMulEquivProdQuotientOfRetraction_symm_apply_mk (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (d : D) (x : G) :
    (D.continuousMulEquivProdQuotientOfRetraction r hr).symm (d, (x : G ⧸ D)) =
      d * (x / (r x : G)) := by
  simp [continuousMulEquivProdQuotientOfRetraction]

/-- The splitting attached to a retraction restricts to $`d \mapsto (d, 1)` on {lean}`D`. -/
theorem continuousMulEquivProdQuotientOfRetraction_apply_coe (D : Subgroup G) (r : G →ₜ* D)
    (hr : ∀ x : D, r x = x) (d : D) :
    D.continuousMulEquivProdQuotientOfRetraction r hr d = (d, 1) := by
  rw [continuousMulEquivProdQuotientOfRetraction_apply, hr,
    (QuotientGroup.eq_one_iff (d : G)).mpr d.property]

/-- *Open divisible subgroups are continuous retracts.* If {lean}`D` is an open subgroup of a
commutative topological group and every element of {lean}`D` has an $`n`-th root in {lean}`D` for
every $`n \ne 0`, there is a continuous homomorphism {lean}`G →ₜ* D` restricting to the identity of
{lean}`D`. -/
theorem exists_continuous_retraction_of_isOpen_of_divisible (D : Subgroup G)
    (hD : IsOpen (D : Set G)) (hdiv : ∀ (x : D) (n : ℕ), n ≠ 0 → ∃ y : D, y ^ n = x) :
    ∃ r : G →ₜ* D, ∀ x : D, r x = x := by
  have : IsRootableBy D ℕ := ⟨fun x _ hn ↦ hdiv x _ hn⟩
  obtain ⟨r, hrc, hr, -⟩ :=
    (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen (N := ⊥) (MonoidHom.id D) hD).mpr
      ⟨continuous_id, by simp⟩
  exact ⟨⟨r, hrc⟩, fun x ↦ by simpa [MonoidHom.domRestrict_apply] using DFunLike.congr_fun hr x⟩

/-- *Open divisible subgroups split.* If {lean}`D` is an open subgroup of a commutative topological
group {lean}`G` and every element of {lean}`D` has an $`n`-th root in {lean}`D` for every
$`n \ne 0`, then {lean}`G` is isomorphic as a topological group to $`D \times (G / D)`, by an
isomorphism restricting to $`d \mapsto (d, 1)` on {lean}`D` whose second component is the quotient
map. The quotient $`G / D` is discrete ({name}`QuotientGroup.discreteTopology`). -/
theorem exists_continuousMulEquiv_prod_of_isOpen_of_divisible (D : Subgroup G)
    (hD : IsOpen (D : Set G)) (hdiv : ∀ (x : D) (n : ℕ), n ≠ 0 → ∃ y : D, y ^ n = x) :
    ∃ e : G ≃ₜ* D × (G ⧸ D), (∀ d : D, e d = (d, 1)) ∧ ∀ x : G, (e x).2 = x := by
  obtain ⟨r, hr⟩ := D.exists_continuous_retraction_of_isOpen_of_divisible hD hdiv
  exact ⟨D.continuousMulEquivProdQuotientOfRetraction r hr,
    D.continuousMulEquivProdQuotientOfRetraction_apply_coe r hr, fun x ↦ by simp⟩

end Subgroup

namespace ContinuousMonoidHom

variable {G F : Type*} [CommGroup G] [TopologicalSpace G] [CommGroup F] [TopologicalSpace F]
  [DiscreteTopology F] [Module.Projective ℤ (Additive F)]

/-- *Sections onto discrete projective groups.* A surjective continuous homomorphism from a
commutative topological group onto a discrete group {lean}`F` that is projective as a
$`\mathbb{Z}`-module, for instance free abelian, has a continuous homomorphic section. -/
theorem exists_rightInverse_of_surjective (q : G →ₜ* F) (hq : Function.Surjective q) :
    ∃ s : F →ₜ* G, Function.RightInverse s q := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    (MonoidHom.toAdditive (q : G →* F)).toIntLinearMap LinearMap.id hq
  refine ⟨⟨MonoidHom.toAdditive.symm h.toAddMonoidHom, continuous_of_discreteTopology⟩,
    fun t ↦ ?_⟩
  simpa using congrArg Additive.toMul (LinearMap.congr_fun hh (Additive.ofMul t))

/-- *Free discrete quotients split.* A surjective continuous homomorphism {lean}`q` from a
commutative topological group {lean}`G` onto a discrete group {lean}`F` that is projective as a
$`\mathbb{Z}`-module, for instance free abelian, splits: {lean}`G` is isomorphic as a topological
group to $`\ker q \times F`, by an isomorphism whose second component is {lean}`q`. -/
theorem exists_continuousMulEquiv_ker_prod_of_surjective [IsTopologicalGroup G] (q : G →ₜ* F)
    (hq : Function.Surjective q) :
    ∃ e : G ≃ₜ* (q : G →* F).ker × F, ∀ x : G, (e x).2 = q x := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective hq
  exact ⟨ContinuousMulEquiv.kerProdOfRightInverse q s hs fun _ ↦ MonoidHom.mem_ker,
    ContinuousMulEquiv.kerProdOfRightInverse_apply_snd q s hs _⟩

end ContinuousMonoidHom
