/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation.Distribution
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact structures: neighbourhood germs with prescribed first-order data

Let $`\xi` and $`\xi'` be smooth hyperplane fields on manifolds $`M` and $`N`, given by their
hyperplanes alone. This file shows that a partial diffeomorphism between neighbourhoods of two
submanifolds whose differential carries $`\xi` onto $`\xi'` can be built from its first-order data
along them. No contact form, coorientation, isotropy or compactness is assumed: the contact lines
$`TM / \xi` and $`TN / \xi'` may be nontrivial line bundles. This is the version for contact
structures of the construction for contact forms in
{module -checked}`TauCeti.Geometry.Contact.PrescribedDerivative`, which needs global defining forms
and yields a positive conformal factor.

*Correcting a partial diffeomorphism.* Let $`\Psi` be a partial diffeomorphism from $`M` to $`N`,
and let $`S` be a set of points of its source at which the Levi form of $`\xi` is nondegenerate.
Suppose that at every $`x \in S` the differential of $`\Psi` carries the first-order data of $`\xi`
to those of $`\xi'`: $`\xi(x) = (d\Psi_x)^{-1}(\xi'(\Psi(x)))`, and

$`L_{\xi'}(d\Psi(u), d\Psi(v)) = d\Psi(L_{\xi}(u, v)) \bmod \xi'(\Psi(x))` for $`u, v \in \xi x`,

where $`L` is the Levi form ({name}`TauCeti.distributionLeviForm`), with values in the contact line.
Then $`\Psi` can be corrected to a partial diffeomorphism $`\varphi` which agrees with $`\Psi` on
$`S` and whose differential carries $`\xi` onto $`\xi'` at every point of its source
({forward}`PartialDiffeomorph.exists_eqOn_map_mfderiv_eq`). On the source of $`\Psi`, the
restriction of $`\xi` and the pullback of $`\xi'` along $`\Psi` agree to first order along $`S`, so
relative Gray stability for hyperplane fields agreeing to first order
({name (full := TauCeti.IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq)}`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`,
in the namespace TauCeti) gives a partial diffeomorphism $`\Theta` of that source fixing $`S` and
carrying the first onto the second, and $`\varphi = \Psi \circ \Theta`. The Levi forms are compared
through their naturality under local diffeomorphisms
({name}`TauCeti.distributionLeviForm_mfderivRestrictEquiv`). Along $`S` the differential of
$`\Theta` induces the identity on the contact lines, so $`\varphi` induces the same map of contact
lines as $`\Psi` there.

*Prescribed first-order data along an embedding.* Let $`i : Q \to M` be a smooth embedding and
$`g : Q \to N` a smooth map inducing the topology of $`Q`, and let $`A q : T_{i q} M \to T_{g q} N`
be linear isomorphisms, smooth in tangent coordinates, extending the differential of $`g` along
$`i`, $`A q \circ d i_q = d g_q`. If the Levi form of $`\xi` is nondegenerate along $`i(Q)`,
$`\xi (i q) = (A q)^{-1} (\xi' (g q))` and $`A q` carries the Levi form of $`\xi` to that of $`\xi'`
through the map of contact lines it induces, then there is a partial diffeomorphism $`\varphi` from
a neighbourhood of $`i(Q)` with $`\varphi \circ i = g` whose differential carries $`\xi` onto
$`\xi'` at every point of its source
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`). The data $`A`
are first realized as the differential of a partial diffeomorphism $`\Psi` with $`\Psi \circ i = g`
({name}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is then corrected as
above. These conditions are also necessary, with $`A q = d\varphi_{i q}`, since the differential of
a contactomorphism preserves Levi forms
({name}`PartialDiffeomorph.distributionLeviForm_restrict_mfderiv`, from the naturality
{name}`TauCeti.distributionLeviForm_restrict_mfderiv`); so they characterize the maps $`g` that
extend to such a $`\varphi`
({forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff`). The map
$`\varphi` is not claimed to have differential $`A` along $`i(Q)`, but it induces the same map of
contact lines $`T_{i q} M / \xi(i q) \to T_{g q} N / \xi'(g q)` as $`A q`.

## Main results

* {forward}`PartialDiffeomorph.exists_eqOn_map_mfderiv_eq`: a partial diffeomorphism whose
  differential carries the first-order data of $`\xi` to those of $`\xi'` along $`S` agrees on $`S`
  with a partial diffeomorphism from a neighbourhood of $`S` carrying $`\xi` onto $`\xi'` and
  inducing the same map of contact lines along $`S`.
* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`: an
  identification of the first-order data of two hyperplane fields along an embedded submanifold,
  over a map $`g`, extends $`g` to a partial diffeomorphism from a neighbourhood of the submanifold
  carrying one onto the other and inducing the prescribed map of contact lines.
* {forward}`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff`: the maps
  $`g` admitting such an extension are characterized by these first-order data.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (neighbourhood theorems, which compare two
  contact structures after identifying their first-order data along the submanifold).
-/

public section

noncomputable section

open Set Function TopologicalSpace Module
open scoped Manifold Topology ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [IsManifold K ∞ N]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {ξ' : Π y : N, Submodule ℝ (TangentSpace K y)}

namespace PartialDiffeomorph

open TauCeti

variable [CompleteSpace F]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] in
/-- *First-order agreement on the source of {lean}`Ψ`.* Let $`U` be the source of {lean}`Ψ`, with
inclusion $`\iota`, and let $`z \in U` be a point at which $`d\Psi` carries the first-order data of
{lean}`ξ` to those of {lean}`ξ'`. Then the Levi forms of the restriction $`\xi|_U` and of the
pullback of {lean}`ξ'` along $`\Psi \circ \iota`, which agree at {lean}`z`, agree there too, read in
the common contact line. -/
private theorem distributionLeviForm_comap_mfderiv_comp_subtypeVal
    (Ψ : PartialDiffeomorph I K M N ∞) (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    {z : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)}
    (hz : ξ z = (ξ' (Ψ z)).comap (mfderiv I K Ψ z).toLinearMap)
    (hΨL : ∀ u v : ξ z,
      distributionLeviForm ξ' (Ψ z) ((mfderiv I K Ψ z).toLinearMap.restrict hz.le u)
          ((mfderiv I K Ψ z).toLinearMap.restrict hz.le v) =
        (ξ z).mapQ (ξ' (Ψ z)) (mfderiv I K Ψ z).toLinearMap hz.le (distributionLeviForm ξ z u v))
    (hK : (ξ' ((Ψ ∘ Subtype.val) z)).comap (mfderiv I K (Ψ ∘ Subtype.val) z).toLinearMap =
      (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap)
    (u v : (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
    distributionLeviForm (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ↦
        (ξ' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I K (Ψ ∘ Subtype.val) y).toLinearMap) z
        (Submodule.inclusion hK.ge u) (Submodule.inclusion hK.ge v) =
      Submodule.factor hK.ge (distributionLeviForm (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ↦
        (ξ y).comap (mfderiv I I Subtype.val y).toLinearMap) z u v) := by
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let ξ₀ : Π y : U, Submodule ℝ (TangentSpace I y) :=
    fun y ↦ (ξ y).comap (mfderiv I I Subtype.val y).toLinearMap
  let ξ₁ : Π y : U, Submodule ℝ (TangentSpace I y) :=
    fun y ↦ (ξ' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I K (Ψ ∘ Subtype.val) y).toLinearMap
  have hι := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U) z
  have hf := hι.comp (hg := Ψ.isLocalDiffeomorphAt I K ∞ z.property)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  -- Naturality of the Levi form under `Ψ ∘ ι` and under `ι`.
  have h₁ := distributionLeviForm_mfderivRestrictEquiv hξ' (by simp) hf h2 (D := ξ₁)
    (.of_forall fun _ ↦ rfl) (Submodule.inclusion hK.ge u) (Submodule.inclusion hK.ge v)
  have h₀ := distributionLeviForm_mfderivRestrictEquiv hξ (by simp) hι h2 (D := ξ₀)
    (.of_forall fun _ ↦ rfl) u v
  set eι := hι.mfderivRestrictEquiv (D := ξ₀) (D' := ξ) (zero_lt_two.trans_le h2).ne' rfl
  -- Through `ι`, the vectors of the pullback at `z` are those of `ξ z`, and `d(Ψ ∘ ι)_z` is `dΨ_z`.
  have he (w : (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivRestrictEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne' rfl
          (Submodule.inclusion hK.ge w) =
        (mfderiv I K Ψ z).toLinearMap.restrict hz.le (eι w) := by
    refine Subtype.ext ?_
    rw [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, LinearMap.coe_restrict_apply,
      IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, ContinuousLinearMap.coe_coe,
      Manifold.mfderiv_subtype_val_apply, Submodule.coe_inclusion,
      Manifold.mfderiv_comp_subtype_val_apply]
  have hq (a : TangentSpace I z ⧸ (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivQuotientEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne' rfl
          (Submodule.factor hK.ge a) =
        (ξ z).mapQ (ξ' (Ψ z)) (mfderiv I K Ψ z).toLinearMap hz.le
          (hι.mfderivQuotientEquiv (D := ξ₀) (D' := ξ) (zero_lt_two.trans_le h2).ne' rfl a) := by
    induction a using Submodule.Quotient.induction_on with
    | H w =>
      have h := Submodule.factor_mk hK.ge w
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h
      rw [h, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk,
        IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, Submodule.mapQ_apply,
        ContinuousLinearMap.coe_coe, Manifold.mfderiv_subtype_val_apply,
        Manifold.mfderiv_comp_subtype_val_apply]
  refine (hf.mfderivQuotientEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne'
    rfl).injective (h₁.symm.trans ?_)
  rw [he, he]
  refine (hΨL (eι u) (eι v)).trans ?_
  rw [h₀, hq]

omit [FiniteDimensional ℝ E] [CompleteSpace F] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SecondCountableTopology M] [IsManifold K ∞ N] in
/-- *Correcting {lean}`Ψ` by a partial diffeomorphism of its source.* Let {lean}`Θ` be a partial
diffeomorphism of the source $`U` of {lean}`Ψ`, whose source contains the points of {lean}`S` and
which fixes them, and whose differential carries {lean}`ξ` onto the pullback of {lean}`ξ'` along
{lean}`Ψ`. Then {lean}`Θ`, read in {lean}`M` and followed by {lean}`Ψ`, agrees with {lean}`Ψ` on
{lean}`S` and its differential carries {lean}`ξ` onto {lean}`ξ'`. If moreover the differential of
{lean}`Θ` induces the identity on the contact lines along {lean}`S`, and that of {lean}`Ψ` carries
{lean}`ξ` into {lean}`ξ'` there, then the corrected map induces the same map of contact lines as
{lean}`Ψ` along {lean}`S`. -/
private theorem exists_eqOn_map_mfderiv_eq_of_opens (Ψ : PartialDiffeomorph I K M N ∞) {S : Set M}
    (hS : S ⊆ Ψ.source) (hΨξ : ∀ x ∈ S, ξ x ≤ (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (Θ : PartialDiffeomorph I I (⟨Ψ.source, Ψ.open_source⟩ : Opens M)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ∞)
    (hsrc : Subtype.val ⁻¹' S ⊆ Θ.source) (hfix : ∀ y ∈ Subtype.val ⁻¹' S, Θ y = y)
    (hΘ : ∀ y ∈ Θ.source, (ξ y).map (mfderiv I I Θ y).toLinearMap =
      (ξ' (Ψ (Θ y))).comap (mfderiv I K Ψ (Θ y)).toLinearMap)
    (hΘS : ∀ y ∈ Subtype.val ⁻¹' S, ∀ v, (ξ y).mkQ (mfderiv I I Θ y v) = (ξ y).mkQ v) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ x ∈ S, ∀ v, (ξ' (Ψ x)).mkQ (mfderiv I K φ x v) = (ξ' (Ψ x)).mkQ (mfderiv I K Ψ x v) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Ψ.restrOpen ∅ isOpen_empty, by simp, by simp, fun x hx ↦ by simp at hx,
      fun x hx ↦ by simp at hx⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hU : Nonempty (⟨Ψ.source, Ψ.open_source⟩ : Opens M) := ⟨⟨x₀, hS hx₀⟩⟩
  set Φ := Θ.liftOpens hU
  have hΦS (x : M) (hx : x ∈ S) : Φ x = x :=
    (Θ.liftOpens_apply_coe ⟨x, hS hx⟩).trans (congrArg Subtype.val (hfix ⟨x, hS hx⟩ hx))
  refine ⟨Φ.trans Ψ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx v ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨⟨x, hS hx⟩, hsrc hx, rfl⟩, by rw [mem_preimage, hΦS x hx]; exact hS hx⟩
  · rw [PartialDiffeomorph.coe_trans, comp_apply, hΦS x hx]
  rotate_left
  · -- At `x ∈ S` the differential of `Φ` moves `v` by a vector of `ξ x`, which `dΨ` carries into
    -- `ξ' (Ψ x)`.
    have hΦd : MDifferentiableAt I I Φ x := Φ.mdifferentiableAt hn (by
      rw [PartialDiffeomorph.liftOpens_source]; exact ⟨⟨x, hS hx⟩, hsrc hx, rfl⟩)
    have hΨd : MDifferentiableAt I K Ψ (Φ x) :=
      Ψ.mdifferentiableAt hn (by rw [hΦS x hx]; exact hS hx)
    rw [PartialDiffeomorph.coe_trans, mfderiv_comp_apply x hΨd hΦd,
      Θ.mfderiv_liftOpens_apply_coe ⟨x, hS hx⟩ v, hΦS x hx]
    have h := hΨξ x hx ((Submodule.Quotient.eq _).1 (hΘS ⟨x, hS hx⟩ hx v))
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at h
    refine (Submodule.Quotient.eq _).2 ?_
    -- `dΘ v` lies in the tangent space of `U`, which is that of `M`, so `map_sub` is stated
    -- across the two and closes the goal only up to this identification.
    convert h using 1
    exact (map_sub _ _ _).symm
  rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.liftOpens_source] at hx
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := hx
  have hΦy : Φ y = Θ y := Θ.liftOpens_apply_coe y
  -- On the source of `Ψ`, the differential of `Φ` is that of `Θ`.
  have hdΦ : (ξ y).map (mfderiv I I Φ y).toLinearMap =
      (ξ' (Ψ (Θ y))).comap (mfderiv I K Ψ (Θ y)).toLinearMap := by
    rw [← hΘ y hy]
    congr 1
    exact LinearMap.ext (Θ.mfderiv_liftOpens_apply_coe y)
  have hΦd : MDifferentiableAt I I Φ y := Φ.mdifferentiableAt hn (by
    rw [PartialDiffeomorph.liftOpens_source]; exact ⟨y, hy, rfl⟩)
  have hΨd : MDifferentiableAt I K Ψ (Φ y) := Ψ.mdifferentiableAt hn (hΦy ▸ (Θ y).property)
  rw [PartialDiffeomorph.coe_trans, mfderiv_comp (y : M) hΨd hΦd,
    ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hdΦ, comp_apply, hΦy]
  -- Since `dΨ` is surjective at `Θ y`, it carries the preimage of `ξ' (Ψ (Θ y))` onto it.
  exact Submodule.map_comap_eq_of_surjective
    (Ψ.isInvertible_mfderiv hn (Θ y).property).surjective _

/-- *Correcting a partial diffeomorphism to a contactomorphism of hyperplane fields.* Let {lean}`Ψ`
be a partial diffeomorphism from {lean}`M` to {lean}`N`, with {lean}`M` finite-dimensional,
boundaryless, Hausdorff and second countable, let {lean}`ξ` and {lean}`ξ'` be smooth hyperplane
fields on {lean}`M` and {lean}`N`, and let {lean}`S` be a set of points of the source of {lean}`Ψ`
at which the Levi form of {lean}`ξ` is nondegenerate. Suppose that at every $`x \in S` the
differential of {lean}`Ψ` carries the first-order data of {lean}`ξ` to those of {lean}`ξ'`: $`\xi x`
is the preimage of $`\xi'(\Psi(x))` under $`d\Psi_x`, and $`L_{\xi'}(d\Psi(u), d\Psi(v))` is the
image of $`L_{\xi} (u, v)` under the map of contact lines
$`T_x M / \xi(x) \to T_{\Psi(x)} N / \xi'(\Psi(x))` induced by $`d\Psi_x`, for $`u` and $`v` in
$`\xi x`. Then there is a partial diffeomorphism $`\varphi` from {lean}`M` to {lean}`N` whose source
contains {lean}`S`, which agrees with {lean}`Ψ` on {lean}`S` and whose differential carries
{lean}`ξ` onto {lean}`ξ'` at every point of its source. Along {lean}`S` it induces the same map of
contact lines as {lean}`Ψ`: $`d\varphi_x(v) = d\Psi_x(v)` modulo $`\xi'(\Psi(x))` for every
$`x \in S`. No contact form, coorientation or compactness is assumed. -/
theorem exists_eqOn_map_mfderiv_eq (Ψ : PartialDiffeomorph I K M N ∞)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') {S : Set M} (hS : S ⊆ Ψ.source)
    (hξS : ∀ x ∈ S, Bijective (distributionLeviForm ξ x))
    (hΨξ : ∀ x ∈ S, ξ x = (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (hΨL : ∀ x (hx : x ∈ S) (u v : ξ x),
      distributionLeviForm ξ' (Ψ x) ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le u)
          ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le v) =
        (ξ x).mapQ (ξ' (Ψ x)) (mfderiv I K Ψ x).toLinearMap (hΨξ x hx).le
          (distributionLeviForm ξ x u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ x ∈ S, ∀ v, (ξ' (Ψ x)).mkQ (mfderiv I K φ x v) = (ξ' (Ψ x)).mkQ (mfderiv I K Ψ x v) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Ψ.restrOpen ∅ isOpen_empty, by simp, by simp, fun x hx ↦ by simp at hx,
      fun x hx ↦ by simp at hx⟩
  -- The differential of `Ψ` at a point of `S` identifies `E` with `F`.
  obtain ⟨e, -⟩ := Ψ.isInvertible_mfderiv (by simp) (hS hx₀)
  have hEF : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  -- On the source `U` of `Ψ`, compare the restriction `ξ|_U` of `ξ` with the pullback of `ξ'`
  -- along `Ψ ∘ ι`, where `ι : U → M` is the inclusion.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hι : IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := isLocalDiffeomorph_subtype_val
  have hf : IsLocalDiffeomorph I K ∞ (Ψ ∘ (Subtype.val : U → M)) := fun z ↦
    (hι z).comp (hg := Ψ.isLocalDiffeomorphAt I K ∞ z.property)
  have hξ₁ := hξ'.comap_mfderiv_of_isLocalDiffeomorph hf (by simp)
  rw [hEF] at hξ₁
  -- The two agree to first order along `S`.
  have hK (z : U) (hz : z ∈ Subtype.val ⁻¹' S) :
      (ξ' ((Ψ ∘ Subtype.val) z)).comap (mfderiv I K (Ψ ∘ Subtype.val) z).toLinearMap =
        (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap := by
    ext w
    rw [Submodule.mem_comap, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, Manifold.mfderiv_comp_subtype_val_apply,
      Manifold.mfderiv_subtype_val_apply, hΨξ z hz]
    -- Both sides say that `dΨ_z w ∈ ξ' (Ψ z)`, the tangent spaces of `U` and `M` at `z` being `E`.
    exact Iff.rfl
  obtain ⟨Θ, hsrc, -, hfix, hΘ, hΘS⟩ :=
    IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq
      (hξ.comap_mfderiv_subtypeVal U) hξ₁ (K := Subtype.val ⁻¹' S)
      (fun z hz ↦ (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt hξ (by simp) (hι z)
        (by simp) (.of_forall fun _ ↦ rfl)).1 (hξS z hz)) hK
      fun z hz ↦ distributionLeviForm_comap_mfderiv_comp_subtypeVal Ψ hξ hξ' (hΨξ z hz)
        (hΨL z hz) (hK z hz)
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`. Along `S`, `Θ` induces the identity on the
  -- contact lines of `ξ`, the tangent spaces of `U` and `M` being the same.
  refine Ψ.exists_eqOn_map_mfderiv_eq_of_opens hS (fun x hx ↦ (hΨξ x hx).le) Θ hsrc hfix
    (fun y hy ↦ ?_) fun z hz v ↦ (Submodule.Quotient.eq _).2 ?_
  rotate_left
  · have h := (Submodule.Quotient.eq _).1 (hΘS z hz v)
    rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      Manifold.mfderiv_subtype_val_apply] at h
  rw [← Submodule.comap_mfderiv_subtype_val (ξ y), hΘ y hy]
  ext w
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Manifold.mfderiv_comp_subtype_val_apply]
  -- Both sides say that `dΨ w ∈ ξ' (Ψ (Θ y))`, the tangent spaces of `U` and `M` being `E`.
  exact Iff.rfl

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [Nonempty Q]
  [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N] [SecondCountableTopology N]

/-- *Contact neighbourhood germs of hyperplane fields with prescribed first-order data.* Let
$`i : Q \to M` be a smooth embedding of a nonempty manifold and $`g : Q \to N` a smooth map inducing
the topology of {lean}`Q`, where {lean}`Q`, {lean}`M` and {lean}`N` are finite-dimensional and
boundaryless, and {lean}`M` and {lean}`N` are Hausdorff and second countable. Let {lean}`ξ` and
{lean}`ξ'` be smooth hyperplane fields on {lean}`M` and {lean}`N`, with the Levi form of {lean}`ξ`
nondegenerate along $`i(Q)`. Let $`A q : T_{i q} M \to T_{g q} N` be linear isomorphisms, smooth in
tangent coordinates, with $`A q \circ d i_q = d g_q`, such that $`\xi(i(q))` is the preimage of
$`\xi'(g(q))` under $`A q` and $`L_{\xi'}(A q (u), A q (v))` is the image of $`L_{\xi} (u, v)` under
the map of contact lines induced by $`A q`, for $`u` and $`v` in $`\xi(i(q))`. Then there is a
partial diffeomorphism $`\varphi` from {lean}`M` to {lean}`N` whose source contains $`i(Q)`, with
$`\varphi \circ i = g`, whose differential carries {lean}`ξ` onto {lean}`ξ'` at every point of its
source, and which induces the map of contact lines given by {lean}`A` along $`i(Q)`:
$`d\varphi_{i q}(v) = A q (v)` modulo $`\xi'(g(q))`. No contact form, coorientation or compactness
is needed. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq (i : SmoothEmbedding J I ∞ Q M)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hξi : ∀ q, Bijective (distributionLeviForm ξ (i q)))
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q)
    (hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap)
    (hAL : ∀ q (u v : ξ (i q)),
      distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
          ((A q).toLinearMap.restrict (hAξ q).le v) =
        (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
          (distributionLeviForm ξ (i q) u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = (ξ' (g q)).mkQ (A q v) := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  obtain ⟨φ, hφS, hφΨ, hφ, hφL⟩ := Ψ.exists_eqOn_map_mfderiv_eq hξ hξ' hsrc
    (by rintro _ ⟨q, rfl⟩; exact hξi q) (by rintro _ ⟨q, rfl⟩; exact hAξ q)
    (by rintro _ ⟨q, rfl⟩ u v; exact hAL q u v)
  exact ⟨φ, hφS, funext fun q ↦ hφΨ (mem_range_self q), hφ,
    fun q v ↦ hφL (i q) (mem_range_self q) v⟩

/-- *Contact neighbourhood germs of hyperplane fields extending a map, characterized.* Along a
smooth embedding $`i : Q \to M` of a nonempty manifold, where the Levi form of the smooth hyperplane
field {lean}`ξ` is nondegenerate along $`i(Q)`, a map $`g : Q \to N` extends to a partial
diffeomorphism $`\varphi` from a neighbourhood of $`i(Q)`, $`\varphi \circ i = g`, whose
differential carries {lean}`ξ` onto the smooth hyperplane field {lean}`ξ'` at every point of its
source, exactly when {lean}`g` is smooth and induces the topology of {lean}`Q`, and the differential
of {lean}`g` extends along {lean}`i` to linear isomorphisms $`A q : T_{i q} M \to T_{g q} N`, smooth
in tangent coordinates, such that $`\xi(i(q))` is the preimage of $`\xi'(g(q))` under $`A q` and
$`A q` carries the Levi form of {lean}`ξ` to that of {lean}`ξ'` through the map of contact lines it
induces. For such a $`\varphi`, one may take $`A q = d \varphi_{i q}`. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff (i : SmoothEmbedding J I ∞ Q M)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hξi : ∀ q, Bijective (distributionLeviForm ξ (i q))) {g : Q → N} :
    (∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ↔
      ContMDiff J K ∞ g ∧ Topology.IsInducing g ∧
        ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
          (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
          (∀ q, (A q).IsInvertible) ∧ (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) ∧
          ∃ hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap,
            ∀ q (u v : ξ (i q)),
              distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
                  ((A q).toLinearMap.restrict (hAξ q).le v) =
                (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
                  (distributionLeviForm ξ (i q) u v) := by
  refine ⟨fun ⟨φ, hsrc, hφi, hφ⟩ ↦ ?_, fun ⟨hg, hgi, A, hA, hAinv, hAi, hAξ, hAL⟩ ↦
    (i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq hξ hξ' hξi hg hgi hA hAinv hAi hAξ
      hAL).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩
  subst hφi
  have hiS (q : Q) : i q ∈ φ.source := hsrc (mem_range_self q)
  obtain ⟨hg, hgi, hA, hAinv, hAi⟩ := (i.exists_partialDiffeomorph_mfderiv_eq_iff
    (g := φ ∘ i) (A := fun q ↦ mfderiv I K φ (i q))).1 ⟨φ, hsrc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  -- The differential of `φ` preserves Levi forms, as `φ` is a contactomorphism near `i q`.
  exact ⟨hg, hgi, fun q ↦ mfderiv I K φ (i q), hA, hAinv, hAi,
    fun q ↦ (φ.isLocalDiffeomorphAt I K ∞ (hiS q)).eq_comap_mfderiv_of_map_mfderiv_eq (by simp)
      (hφ _ (hiS q)),
    fun q u v ↦ φ.distributionLeviForm_restrict_mfderiv (hξ.of_le (by simp)) (hξ'.of_le (by simp))
      (by simp) hφ (hiS q) rfl _ u v⟩

end TauCeti.SmoothEmbedding
