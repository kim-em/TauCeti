/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Cocompact
public import TauCeti.Topology.Algebra.Group.Covering
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Real characters of central extensions of compact groups

Let $`G` be a locally compact group and $`\Gamma` a discrete central subgroup with compact quotient
$`G / \Gamma`, so that $`G` is a central extension of the compact group $`G / \Gamma` by $`\Gamma`.
This file shows that every homomorphism $`\chi : \Gamma \to \mathbb{R}` extends to a continuous
homomorphism $`G \to \mathbb{R}` ({forward}`Subgroup.exists_continuous_monoidHom_comp_subtype_eq`).
Consequently, if $`G` is connected and has no nonzero continuous homomorphism to $`\mathbb{R}`, then
$`\Gamma` is finite ({forward}`Subgroup.finite_of_forall_continuous_eq_one`), and so $`G` itself is
compact ({forward}`Subgroup.compactSpace_of_forall_continuous_eq_one`).

The extension is an average over the compact group $`G / \Gamma`. Write $`\chi` as the coboundary of
a continuous $`f : G \to \mathbb{R}`, so that $`f(g\gamma) = f(g) + \chi(\gamma)`
({name}`Subgroup.exists_continuousMap_mul_eq_add`). Then $`f(gh) - f(h)` depends only on the coset
$`h \Gamma`, and its average over $`h \Gamma \in G / \Gamma` against the Haar probability measure,

$`F(g) = \int (f(gh) - f(h)) \, d(h\Gamma)`,

is additive in $`g` by left invariance of Haar measure and continuous by compactness. Since
$`\Gamma` is central, $`f(\gamma h) - f(h) = f(h\gamma) - f(h) = \chi(\gamma)`, so $`F` extends
$`\chi`.

For the finiteness statement, $`\Gamma` is finitely generated
({name}`Subgroup.fg_of_compactSpace_quotient`) and commutative. An element $`\gamma` of infinite
order generates a copy of $`\mathbb{Z}`, and the homomorphism sending $`\gamma` to $`1` extends to
all of $`\Gamma` because $`\mathbb{R}` is divisible, hence injective as an abelian group; its
continuous extension to $`G` is then nonzero. So $`\Gamma` is a finitely generated torsion abelian
group, which is finite.

If $`f : G \to K` is a homomorphism to a compact group which is a local homeomorphism, such as a
covering homomorphism, and $`G` is connected, then the kernel of $`f` is such a subgroup. So if $`G`
has no nonzero continuous real character, then $`f` has finite kernel and $`G` is compact
({forward}`MonoidHom.compactSpace_of_isLocalHomeomorph_of_forall_continuous_eq_one`). This is the
group-theoretic half of Weyl's theorem that the universal cover of a compact Lie group with
semisimple Lie algebra is compact. The Lie-theoretic half, that a connected Lie group with perfect
Lie algebra has no nonzero continuous homomorphism to $`\mathbb{R}`, is
{name (scope := "TauCeti.Geometry.Lie.Perfect")}`MonoidHom.eq_one_of_continuous_of_derivedSeries_one_eq_top_real`;
the two halves combine in
{name (scope := "TauCeti.Geometry.Lie.UniversalCover.Compact")}`TauCeti.UniversalCover.compactSpace_of_center_eq_bot`.

## Main results

* {forward}`Subgroup.exists_continuous_monoidHom_comp_subtype_eq`: real characters extend from a
  discrete central subgroup with compact quotient.
* {forward}`Subgroup.finite_of_forall_continuous_eq_one`: a discrete central subgroup with compact
  quotient of a connected locally compact group without nonzero continuous real characters is
  finite.
* {forward}`Subgroup.compactSpace_of_forall_continuous_eq_one`: such a group is compact.
* {forward}`MonoidHom.finite_ker_of_isLocalHomeomorph_of_forall_continuous_eq_one`,
  {forward}`MonoidHom.compactSpace_of_isLocalHomeomorph_of_forall_continuous_eq_one`: a connected
  locally compact group without nonzero continuous real characters that is locally homeomorphic to a
  compact group by a homomorphism is compact, and the homomorphism has finite kernel.

## References

* J. Hilgert and K.-H. Neeb, _Structure and Geometry of Lie Groups_, Springer (2012), Chapter 12,
  for Weyl's theorem on compact semisimple Lie groups.
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer (1985), Chapter V.
-/

public section

open MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
  [CompactSpace (G ⧸ Γ)]

omit [LocallyCompactSpace G] [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] in
/-- If $`f(g\gamma) = f(g) + \chi(\gamma)`, the difference $`f(gh) - f(h)` only depends on $`g` and
the coset $`h \Gamma`, continuously. -/
private theorem exists_continuousMap_quotient_eq_sub (f : C(G, ℝ)) {χ : Γ →* Multiplicative ℝ}
    (hf : ∀ (g : G) (γ : Γ), f (g * γ) = f g + (χ γ).toAdd) :
    ∃ Φ : C(G × (G ⧸ Γ), ℝ), ∀ g h : G, Φ (g, (h : G ⧸ Γ)) = f (g * h) - f h := by
  set Φ : G × (G ⧸ Γ) → ℝ := fun p ↦ f (p.1 * p.2.out) - f p.2.out
  have hΦ : ∀ g h : G, Φ (g, (h : G ⧸ Γ)) = f (g * h) - f h := by
    intro g h
    obtain ⟨γ, hγ⟩ : ∃ γ : Γ, (h : G ⧸ Γ).out = h * γ :=
      ⟨⟨h⁻¹ * (h : G ⧸ Γ).out, QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm⟩, by simp⟩
    simp only [Φ]
    rw [hγ, ← mul_assoc, hf, hf]
    ring
  refine ⟨⟨Φ, ?_⟩, hΦ⟩
  rw [← (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  convert (f.continuous.comp continuous_mul).sub (f.continuous.comp continuous_snd) using 1
  ext ⟨g, h⟩
  exact hΦ g h

/-- *Real characters extend from a discrete central subgroup with compact quotient.* Let {lean}`Γ`
be a discrete central subgroup of a locally compact group {lean}`G` with $`G / \Gamma` compact.
Every homomorphism $`\chi : \Gamma \to \mathbb{R}` is the restriction of a continuous homomorphism
$`F : G \to \mathbb{R}`. -/
theorem exists_continuous_monoidHom_comp_subtype_eq (hΓ : Γ ≤ center G)
    (χ : Γ →* Multiplicative ℝ) :
    ∃ F : G →* Multiplicative ℝ, Continuous F ∧ F.comp Γ.subtype = χ := by
  have := normal_of_le_center hΓ
  obtain ⟨f, hf⟩ := Γ.exists_continuousMap_mul_eq_add χ
  obtain ⟨Φ, hΦ⟩ := Γ.exists_continuousMap_quotient_eq_sub f hf
  let _ : MeasurableSpace (G ⧸ Γ) := borel _
  have _ : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  set μ := TauCeti.haarProb (G ⧸ Γ)
  have hint : ∀ (g : G) {k : G ⧸ Γ → G ⧸ Γ}, Continuous k →
      Integrable (fun y ↦ Φ (g, k y)) μ := fun g k hk ↦
    (Φ.continuous.comp (continuous_const.prodMk hk)).integrable_of_compactSpace
  set F₀ : G → ℝ := fun g ↦ ∫ y, Φ (g, y) ∂μ
  -- Additivity, from the cocycle identity of `Φ` and left invariance of Haar measure.
  have hadd : ∀ g₁ g₂, F₀ (g₁ * g₂) = F₀ g₁ + F₀ g₂ := by
    intro g₁ g₂
    have hsplit : ∀ y, Φ (g₁ * g₂, y) = Φ (g₁, (g₂ : G ⧸ Γ) * y) + Φ (g₂, y) := by
      intro y
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_mul, hΦ, hΦ, hΦ, mul_assoc]
      ring
    simp only [F₀, hsplit]
    rw [integral_add (f := fun y ↦ Φ (g₁, (g₂ : G ⧸ Γ) * y)) (g := fun y ↦ Φ (g₂, y))
        (hint g₁ (continuous_const_mul _)) (hint g₂ continuous_id),
      integral_mul_left_eq_self (fun y ↦ Φ (g₁, y))]
  -- On the central subgroup `Γ`, the integrand is the constant `χ γ`.
  have hΓF : ∀ γ : Γ, F₀ γ = (χ γ).toAdd := by
    intro γ
    have hconst : ∀ y, Φ ((γ : G), y) = (χ γ).toAdd := by
      intro y
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      rw [hΦ, ← mem_center_iff.mp (hΓ γ.property) h, hf]
      ring
    simp [F₀, hconst]
  have hcont : Continuous F₀ :=
    TauCeti.continuous_integral_continuousMap.comp Φ.curry.continuous
  refine ⟨MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (F₀ g)) fun g₁ g₂ ↦ by
    rw [hadd, ofAdd_add], continuous_ofAdd.comp hcont, MonoidHom.ext fun γ ↦ ?_⟩
  simp [hΓF]

/-- *A central extension of a compact group without real characters has finite kernel.* Let
{lean}`Γ` be a discrete central subgroup of a connected locally compact group {lean}`G`, with
$`G / \Gamma` compact. If every continuous homomorphism $`G \to \mathbb{R}` is trivial, then
{lean}`Γ` is finite. -/
theorem finite_of_forall_continuous_eq_one [ConnectedSpace G] (hΓ : Γ ≤ center G)
    (h : ∀ F : G →* Multiplicative ℝ, Continuous F → F = 1) : Finite Γ := by
  have := Γ.fg_of_compactSpace_quotient
  let _ : CommGroup Γ :=
    { (inferInstance : Group Γ) with
      mul_comm := fun a b ↦ Subtype.ext (mem_center_iff.mp (hΓ b.property) a) }
  refine CommGroup.finite_of_fg_isMulTorsion _ fun γ ↦ ?_
  by_contra hγ
  -- The homomorphism `γ ↦ 1` on `⟨γ⟩ ≅ ℤ` extends to `Γ`, since `ℝ` is divisible.
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property_addMonoidHom
    (zmultiplesHom (Additive Γ) (Additive.ofMul γ))
    (fun m n hmn ↦ injective_zpow_iff_not_isOfFinOrder.mpr hγ <| Additive.ofMul.injective <| by
      rw [ofMul_zpow, ofMul_zpow]
      simpa using hmn)
    (Int.castAddHom ℝ)
  have hχγ : χ (Additive.ofMul γ) = 1 := by simpa using DFunLike.congr_fun hχ 1
  obtain ⟨F, hFc, hF⟩ :=
    Γ.exists_continuous_monoidHom_comp_subtype_eq hΓ (AddMonoidHom.toMultiplicativeRight χ)
  have hFγ := DFunLike.congr_fun hF γ
  rw [h F hFc] at hFγ
  simpa [hχγ] using congrArg Multiplicative.toAdd hFγ

/-- *A central extension of a compact group without real characters is compact.* Let {lean}`Γ` be a
discrete central subgroup of a connected locally compact group {lean}`G`, with $`G / \Gamma`
compact. If every continuous homomorphism $`G \to \mathbb{R}` is trivial, then {lean}`G` is compact,
since {lean}`Γ` is finite ({name}`Subgroup.compactSpace_of_compactSpace_subgroup`). -/
theorem compactSpace_of_forall_continuous_eq_one [ConnectedSpace G] (hΓ : Γ ≤ center G)
    (h : ∀ F : G →* Multiplicative ℝ, Continuous F → F = 1) : CompactSpace G := by
  have := Γ.finite_of_forall_continuous_eq_one hΓ h
  exact Γ.compactSpace_of_compactSpace_subgroup

end Subgroup

namespace MonoidHom

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [ConnectedSpace G] [Group K] [TopologicalSpace K]
  [SeparatelyContinuousMul K] [CompactSpace K]

/-- *A local isomorphism to a compact group from a connected locally compact group without real
characters has finite kernel.* If {lean}`f : G →* K` is a local homeomorphism, {lean}`K` is compact,
and every continuous homomorphism $`G \to \mathbb{R}` is trivial, then the kernel of {lean}`f` is
finite. -/
theorem finite_ker_of_isLocalHomeomorph_of_forall_continuous_eq_one (f : G →* K)
    (hf : IsLocalHomeomorph f) (h : ∀ F : G →* Multiplicative ℝ, Continuous F → F = 1) :
    Finite f.ker := by
  have := f.discreteTopology_ker_of_isLocalHomeomorph hf
  have := f.compactSpace_quotient_ker_of_isOpenMap hf.continuous hf.isOpenMap
  exact f.ker.finite_of_forall_continuous_eq_one (f.ker_le_center_of_isLocalHomeomorph hf) h

/-- *A connected locally compact group without real characters that is locally isomorphic to a
compact group is compact.* If {lean}`f : G →* K` is a local homeomorphism, {lean}`K` is compact, and
every continuous homomorphism $`G \to \mathbb{R}` is trivial, then {lean}`G` is compact. -/
theorem compactSpace_of_isLocalHomeomorph_of_forall_continuous_eq_one (f : G →* K)
    (hf : IsLocalHomeomorph f) (h : ∀ F : G →* Multiplicative ℝ, Continuous F → F = 1) :
    CompactSpace G := by
  have := f.discreteTopology_ker_of_isLocalHomeomorph hf
  have := f.compactSpace_quotient_ker_of_isOpenMap hf.continuous hf.isOpenMap
  exact f.ker.compactSpace_of_forall_continuous_eq_one (f.ker_le_center_of_isLocalHomeomorph hf) h

end MonoidHom
