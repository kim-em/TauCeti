/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic cross-sections at the walls of a Weyl chamber

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` of a
finite-dimensional real Lie algebra $`\mathfrak{g}` on a manifold $`M` with a nondegenerate two-form
$`\sigma`, and let $`\mathfrak{g} = t + \Sigma P_i` be a root-plane decomposition
({name}`TauCeti.IsRootPlaneDecomposition`) for an invariant form $`B`, with roots $`\alpha_i`, as
for a maximal torus of a compact Lie group. The principal cross-section, over the interior of a Weyl
chamber, is the cross-section of $`\mu` along the sum $`\mathfrak{m} = \sup_i P_i` of all root
planes
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition)}`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`). Kirwan's convexity theorem also needs
cross-sections at the points $`p \in t` on the walls of the chamber, where some roots vanish. This
file constructs them, following Guillemin–Sternberg.

*The Kirillov locus.* For a subspace $`S` of $`\mathfrak{g}`, the points $`x` at which the Kirillov
form $`(Z, Z') \mapsto \mu(x)[Z, Z']` ({name}`Module.Dual.kirillovForm`) is nondegenerate on $`S`
form an open set ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.kirillovOpens`), since the entries of
its Gram matrix in a basis of $`S` are components of $`\mu`
({name}`TauCeti.isOpen_setOf_nondegenerate`). The cross-section
$`\{x \mid x \in \operatorname{kirillovOpens}(S),\ \mu(x) \in S^\circ\}` is therefore an embedded
symplectic submanifold of dimension $`\dim M - \dim S` as soon as the cocycle of $`\mu` vanishes
along it
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens)}`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`), with no further hypothesis: it is the
largest open part of the level $`\mu^{-1}(S^\circ)` along which the symplectic cross-section theorem
applies.

*The cross-section at a point of $`t`.* Take $`p \in t` and let
$`\mathfrak{m}_p = \sup \{P_i \mid \alpha_i(p) \ne 0\}` be the sum of the planes moved by $`p`,
which is the image of $`\operatorname{ad}(p)`
({name}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`), the tangent space of the adjoint orbit
of $`p`. The *symplectic cross-section at $`p`* is

$`Y_p = \{x \in M \mid \mu(x) \in \mathfrak{m}_p^\circ, \text{ the Kirillov form of } \mu(x) \text{ is nondegenerate on } \mathfrak{m}_p\}`.

* *It contains the fibres over the open star of $`p`.* If $`\mu(x) = B q` for a point $`q \in t`
  with $`\alpha_i(q) \ne 0` whenever $`\alpha_i(p) \ne 0`, in particular for every $`q` in the open
  star of $`p` (the open faces of the chamber whose closure contains $`p`), then $`x \in Y_p`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`,
  and
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq)}`mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq`
  with $`\mathfrak{m}_p` written as the image of $`\operatorname{ad}(p)`): $`B q` vanishes on
  $`\mathfrak{m}_p` ({name}`TauCeti.IsRootPlaneDecomposition.apply_mem_dualAnnihilator_biSup`), and
  its Kirillov form is nondegenerate on the planes of the roots not vanishing at $`q`
  ({name}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup`). In
  particular $`Y_p` contains $`\mu^{-1}(B p)`.
* *It is a symplectic submanifold* of dimension $`\dim M - \dim \mathfrak{m}_p`, when the cocycle of
  $`\mu` vanishes along it, as it does for a coadjoint-equivariant moment map.
* *It is infinitesimally invariant under the centralizer of $`p`.* At every point of a cross-section
  of $`\mu` along $`\mathfrak{m}_p = [p, \mathfrak{g}]` where the cocycle of $`\mu` vanishes, the
  orbit directions of $`\mathfrak{g}_p = \ker(ad(p))` are tangent to the cross-section
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_eval_ker_ad_le_range_mfderiv_coe_crossSection`,
  stated for the image of $`\operatorname{ad}(p)` of any $`p \in \mathfrak{g}`): $`\mathfrak{g}_p`
  preserves the image of $`\operatorname{ad}(p)`
  ({name}`TauCeti.LieAlgebra.lie_mem_range_ad_of_lie_eq_zero`), so the Kirillov form of
  $`\mu(x) \in \mathfrak{m}_p^\circ` pairs $`\mathfrak{g}_p` with $`\mathfrak{m}_p` to zero. So the
  infinitesimal action of $`\mathfrak{g}_p` is tangent to $`Y_p`, on which $`\mu` takes values in
  the covectors vanishing on $`\mathfrak{m}_p`.

For a regular $`p`, $`\mathfrak{m}_p` is the sum of all root planes, and $`Y_p` contains the
principal cross-section $`\mu^{-1}(B(C^\circ))` over the open chamber $`C^\circ`. The group-level
comparison for the fibres of $`Y_p` over the open star of $`p` is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection")}`TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`,
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`: if
$`\mu(y) = B q` for a point $`q` of the closed chamber in the open star of $`p`, and an element $`g`
of $`G` carries $`y` to a point with $`\mu(g \cdot y) = B q'` for $`q'` in the closed chamber, then
$`g` fixes $`B p`.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.kirillovOpens`: the open set of points at which the
  Kirillov form of $`\mu` is nondegenerate on a subspace.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens)}`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`: the cross-section of $`\mu` along $`S`
  in its Kirillov locus is a symplectic submanifold.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`:
  the cross-section at $`p` contains the fibres of $`\mu` over the open star of $`p`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq)}`mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`: the same for the cross-section along
  the image of $`\operatorname{ad}(p)`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_eval_ker_ad_le_range_mfderiv_coe_crossSection`:
  the orbit directions of the centralizer of $`p` are tangent to the cross-sections along the image
  of $`\operatorname{ad}(p)`.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping, II_, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, _Nonabelian convexity by symplectic cuts_,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber).
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {S : Submodule ℝ 𝔤} {n : ℕ}

/-! ### The Kirillov locus of a subspace -/

/-- The *Kirillov locus* of a moment map {lean}`μ` along a subspace {lean}`S` of {lean}`𝔤`: the open
set of points $`x` at which the Kirillov form $`(Z, Z') \mapsto \mu(x)[Z, Z']` is nondegenerate on
{lean}`S`. -/
def kirillovOpens (h : σ.IsMomentMap a μ) (S : Submodule ℝ 𝔤) : TopologicalSpace.Opens M where
  carrier := {x | ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0}
  is_open' := by
    -- The condition is the nondegeneracy of the restriction to `S` of the alternating Kirillov
    -- form of `μ x`, whose Gram matrix has continuous entries.
    convert isOpen_setOf_nondegenerate (B := fun x ↦ (μ x).kirillovForm.restrict S)
      fun Z Z' ↦ by simpa using (h.contMDiff ⁅(Z : 𝔤), (Z' : 𝔤)⁆).continuous using 1
    ext x
    have hrefl : ((μ x).kirillovForm.restrict S).IsRefl :=
      LinearMap.IsAlt.isRefl fun Z ↦ by simp
    refine Iff.trans ?_ hrefl.nondegenerate_iff_separatingLeft.symm
    exact ⟨fun h Z hZ ↦ Subtype.ext (h Z Z.property fun Z' hZ' ↦ by simpa using hZ ⟨Z', hZ'⟩),
      fun h Z hZ hZ' ↦ congrArg Subtype.val (h ⟨Z, hZ⟩ fun Z' ↦ by simpa using hZ' Z' Z'.property)⟩

/-- A point lies in the Kirillov locus along {lean}`S` exactly when the Kirillov form of $`\mu(x)`
is nondegenerate on {lean}`S`. -/
@[simp]
theorem mem_kirillovOpens (h : σ.IsMomentMap a μ) {x : M} :
    x ∈ h.kirillovOpens S ↔ ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0 :=
  Iff.rfl

/-- *The symplectic cross-section along a subspace.* Suppose {lean}`σ` is nondegenerate, and the
cocycle of {lean}`μ` vanishes at every point $`x` of the Kirillov locus along {lean}`S` with
$`\mu(x) \in S^\circ`, as it does for a coadjoint-equivariant moment map. Then the cross-section
$`\{x \in \operatorname{kirillovOpens}(S) \mid \mu(x) \in S^\circ\}`, with the atlas
{name}`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, is an embedded symplectic
submanifold of {lean}`M` of dimension $`\dim M - \dim S`. -/
theorem isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens [FiniteDimensional ℝ E]
    [I.Boundaryless] (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (hc : ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator → σ.momentCocycle a μ x = 0)
    (hn : finrank ℝ E - finrank ℝ S = n) :
    letI := h.crossSectionChartedSpace (h.forall_surjective_dualRestrict_comp_differential hσ hc
      fun _ hx _ ↦ h.mem_kirillovOpens.1 hx) hn
    hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} → M) :=
  h.isSymplecticSubmanifoldEmbedding_coe_crossSection hσ hc
    (fun _ hx _ ↦ h.mem_kirillovOpens.1 hx) hn

/-! ### The centralizer directions -/

/-- *The centralizer directions are tangent to the cross-section along $`[p, \mathfrak{g}]`.*
Suppose {lean}`σ` is nondegenerate, and let $`p \in \mathfrak{g}`. At every point {lean}`z` of the
cross-section $`\{x \in U \mid \mu(x) \in [p, \mathfrak{g}]^\circ\}` at which the cocycle of
{lean}`μ` vanishes, the orbit directions of the centralizer $`\ker(\operatorname{ad}(p))` of
{lean}`p` are tangent to the cross-section: the centralizer preserves the image of
$`\operatorname{ad}(p)` ({name}`TauCeti.LieAlgebra.lie_mem_range_ad_of_lie_eq_zero`), so the
Kirillov form of $`\mu(z)` pairs it with $`[p, \mathfrak{g}]` to zero. For {lean}`p` in a root-plane
decomposition $`\mathfrak{g} = t + \Sigma P_i`, $`[p, \mathfrak{g}]` is the sum $`\mathfrak{m}_p` of
the planes moved by {lean}`p` ({name}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`). -/
theorem map_eval_ker_ad_le_range_mfderiv_coe_crossSection [FiniteDimensional ℝ E]
    [I.Boundaryless] (h : σ.IsMomentMap a μ) {p : 𝔤} {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator →
      Surjective ((LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)) = n)
    (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator})
    (hcz : σ.momentCocycle a μ z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    (LinearMap.ker (LieAlgebra.ad ℝ 𝔤 p)).map (a.eval z) ≤
      LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧
          μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator} → M) z).toLinearMap :=
  h.map_eval_le_range_mfderiv_coe_crossSection hreg hn hσ z hcz fun Y hY Z hZ ↦
    (Submodule.mem_dualAnnihilator _).1 z.property.2 _
      (LieAlgebra.lie_mem_range_ad_of_lie_eq_zero (by simpa using hY) hZ)

/-! ### The cross-section at a point of $`t` -/

section RootPlane

variable {ι : Type*} [Finite ι] {B : LinearMap.BilinForm ℝ 𝔤} {t : Submodule ℝ 𝔤}
  {α : ι → Dual ℝ t} {P : ι → Submodule ℝ 𝔤} {J : ∀ i, Module.End ℝ (P i)}

/-- *The cross-section at $`p` contains the fibres over the open star of $`p`.* Let
$`\mathfrak{g} = t + \Sigma P_i` be a root-plane decomposition for an invariant form {lean}`B`, and
{lean}`s` a set of indices. If $`\mu(x) = B q` for a point $`q \in t` at which no root of {lean}`s`
vanishes, then {lean}`x` lies in the cross-section
$`\{x \in \operatorname{kirillovOpens}(\mathfrak{m}_s) \mid \mu(x) \in \mathfrak{m}_s^\circ\}` along
$`\mathfrak{m}_s = \sup_{i \in s} P_i`. For $`s = \{i \mid \alpha_i(p) \ne 0\}` this is the
cross-section at $`p`, and {lean}`q` ranges over the points of {lean}`t` at which no root moved by
$`p` vanishes, which include the open star of $`p`. -/
theorem mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq (h : σ.IsMomentMap a μ)
    (hD : IsRootPlaneDecomposition B t α P J) (hB : B.lieInvariant 𝔤) {s : Set ι} {q : t}
    (hq : ∀ i ∈ s, α i q ≠ 0) {x : M} (hx : μ x = B q) :
    x ∈ h.kirillovOpens (⨆ i ∈ s, P i) ∧ μ x ∈ (⨆ i ∈ s, P i).dualAnnihilator := by
  rw [mem_kirillovOpens, hx]
  exact ⟨fun _ hZ hZ' ↦ hD.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup hB hq hZ hZ',
    hD.apply_mem_dualAnnihilator_biSup hB (fun i hi h0 ↦ hq i hi (by simp [h0])) q⟩

/-- *The cross-section along the image of $`\operatorname{ad}(p)` contains the fibres over the open
star of {lean}`p`.* Let $`\mathfrak{g} = t + \Sigma P_i` be a root-plane decomposition for an
invariant form {lean}`B`, and $`p \in t`. If $`\mu(x) = B q` for a point $`q \in t` with
$`\alpha_i(q) \ne 0` whenever $`\alpha_i(p) \ne 0`, then {lean}`x` lies in the cross-section
$`\{x \in \operatorname{kirillovOpens}(\mathfrak{m}_p) \mid \mu(x) \in \mathfrak{m}_p^\circ\}` along
the image $`\mathfrak{m}_p = [p, \mathfrak{g}]` of $`\operatorname{ad}(p)`, which is the sum of the
planes of the roots not vanishing at {lean}`p`
({name}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`). -/
theorem mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    (h : σ.IsMomentMap a μ) (hD : IsRootPlaneDecomposition B t α P J) (hB : B.lieInvariant 𝔤)
    {p q : t} (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) {x : M} (hx : μ x = B q) :
    x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)) ∧
      μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator := by
  rw [hD.range_ad_eq_biSup p]
  exact h.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq hD hB (fun i hi ↦ hpq i hi)
    hx

end RootPlane

end IsMomentMap

end SmoothTwoForm

end TauCeti
