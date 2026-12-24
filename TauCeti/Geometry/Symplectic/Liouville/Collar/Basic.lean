/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Symplectic.Liouville.ContactType
public import TauCeti.Geometry.Symplectic.Liouville.Scaling
public import TauCeti.Topology.MetricSpace.InjectiveNeighborhood
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The local Liouville flow out of a hypersurface

Let $`Z` be a smooth vector field on a manifold $`M` which is the Liouville field of a one-form
$`\alpha`, $`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M` be a smooth map, typically the
inclusion of a hypersurface. No completeness of $`Z` is assumed. The *local Liouville flow map* is
$`\Phi(t, s) = \varphi_t(\iota s)`, where $`\varphi` is the maximal flow of $`Z`
({name}`TauCeti.flowOf`). It is defined on the open set
$`D = \{(t, s) \mid \varphi_t(\iota s) \text{ is defined}\}` of $`\mathbb{R} \times S`, which
contains $`\{0\} \times S`; its slice over each $`s` is an open interval around $`0` whose length
varies with $`s`. On this domain:

* $`\Phi` pulls $`\alpha` back to the symplectization form $`e^t \iota^* \alpha`
  ({forward}`TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`), and $`d\alpha` back to
  $`d(e^t \iota^* \alpha)` ({forward}`TauCeti.mpullback_flowOf_comp_mextDeriv_apply`). In the
  convention $`\omega = -d\lambda` of an exact symplectic manifold, whose Liouville field satisfies
  $`\iota_Z \omega = -\lambda`, this says $`\Phi^*(-\lambda) = e^t (-\lambda)|_S` and
  $`\Phi^* \omega = d(e^t (-\lambda)|_S)`, taking $`\alpha = -\lambda`.
* If $`\iota^* \alpha` is a contact form, then $`\Phi` pulls $`d\alpha` back to the symplectic form
  $`d(e^t \iota^* \alpha)`, so its differential is injective at every point of $`D`
  ({forward}`TauCeti.injective_mfderiv_flowOf_comp`). When $`S` has one dimension less than $`M`,
  $`\Phi` is therefore a local diffeomorphism at every point of $`D`
  ({forward}`TauCeti.isLocalDiffeomorphAt_flowOf_comp`).
* If moreover $`\iota` is a topological embedding, then $`\Phi` is injective and a local
  diffeomorphism on a collar $`\{(t, s) \mid |t| < \varepsilon s\}` of $`\{0\} \times S` inside
  $`D`, whose width $`\varepsilon` is a positive continuous function on $`S`
  ({forward}`TauCeti.exists_continuous_pos_injOn_flowOf_comp`). So $`\Phi` is a diffeomorphism from
  this collar onto an open neighbourhood of the image of $`\iota`. No compactness of $`S` is needed,
  only that $`S` and $`M` are pseudometrizable, as second countable Hausdorff manifolds are.
* If $`S` is compact and $`\iota` is injective, the width can be taken constant: $`\Phi` is
  injective and a local diffeomorphism on $`(-\varepsilon, \varepsilon) \times S` for some
  $`\varepsilon > 0` ({forward}`TauCeti.exists_pos_injOn_flowOf_comp`).

A hypersurface transverse to the Liouville field of a nondegenerate $`d\alpha` carries the contact
form $`\iota^* \alpha` ({name}`TauCeti.IsContactType.isContactForm_mpullback`), so for such a
hypersurface the local Liouville flow map is a local diffeomorphism on its whole domain
({forward}`TauCeti.isLocalDiffeomorphAt_flowOf_comp_of_isTransverseAlong`). For a complete Liouville
field, the identity $`\Phi^* \alpha = e^t \iota^* \alpha` holds on all of $`\mathbb{R} \times S`
({name (scope := "TauCeti.Geometry.Symplectic.Liouville.Symplectization")}`TauCeti.mpullback_globalFlow_comp_eq_symplectization`).

Packaging the collar map with its smooth inverse gives the collar neighbourhood theorem. For an
embedded hypersurface $`\iota` with $`\iota^* \alpha` contact, $`\Phi` is a diffeomorphism
({name}`PartialDiffeomorph`) from a collar $`\{(t, s) \mid |t| < \varepsilon s\}` onto an open
neighbourhood of the image of $`\iota`, pulling $`\alpha` back to $`e^t \iota^* \alpha` and
$`d\alpha` back to $`d(e^t \iota^* \alpha)`
({forward}`TauCeti.exists_continuous_pos_partialDiffeomorph_flowOf_comp`; with constant width for
compact $`S`, {forward}`TauCeti.exists_pos_partialDiffeomorph_flowOf_comp`). For a hypersurface of
restricted contact type in a symplectic manifold $`(M, \sigma = d\alpha)` this identifies a
neighbourhood of the hypersurface with a collar of $`\{0\} \times S` in the symplectization
$`(\mathbb{R} \times S, d(e^t \iota^* \alpha))` of its contact form
({forward (full := TauCeti.IsRestrictedContactType.exists_continuous_pos_partialDiffeomorph_mpullback_eq_symplectization)}`IsRestrictedContactType.exists_continuous_pos_partialDiffeomorph_mpullback_eq_symplectization`
in the TauCeti namespace). The inverse needs a nonempty $`S`, since $`M` maps back into
$`\mathbb{R} \times S`.

Conversely, the boundary form $`\beta` of any partial diffeomorphism
$`\Phi : \mathbb{R} \times S \rightharpoonup X` pulling a one-form $`\alpha` with nondegenerate
$`d\alpha` back to $`e^t \beta` is a contact form, as soon as the source of $`\Phi` meets every line
$`\mathbb{R} \times \{s\}`
({forward}`PartialDiffeomorph.isContactForm_of_mpullback_eq_symplectization`).

## Main results

* {forward}`TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`:
  $`\Phi^* \alpha = e^t \iota^* \alpha` on $`D`.
* {forward}`TauCeti.mpullback_flowOf_comp_mextDeriv_apply`:
  $`\Phi^* d\alpha = d(e^t \iota^* \alpha)` on $`D`.
* {forward}`TauCeti.injective_mfderiv_flowOf_comp`: for a contact form $`\iota^* \alpha`, $`\Phi` is
  an immersion on $`D`.
* {forward}`TauCeti.isLocalDiffeomorphAt_flowOf_comp`,
  {forward}`TauCeti.isLocalDiffeomorphAt_flowOf_comp_of_isTransverseAlong`: for a hypersurface,
  $`\Phi` is a local diffeomorphism at every point of $`D`.
* {forward}`TauCeti.exists_continuous_pos_injOn_flowOf_comp`: the collar of variable width of an
  embedded hypersurface.
* {forward}`TauCeti.exists_pos_injOn_flowOf_comp`: the collar of uniform width of a compact
  hypersurface.
* {forward}`TauCeti.exists_partialDiffeomorph_flowOf_comp_of_injOn`: on an open set of its domain
  where it is injective and a local diffeomorphism, the collar map is a partial diffeomorphism.
* {forward}`TauCeti.exists_continuous_pos_partialDiffeomorph_flowOf_comp`,
  {forward}`TauCeti.exists_pos_partialDiffeomorph_flowOf_comp`: the collar map as a diffeomorphism
  onto an open neighbourhood of the hypersurface, pulling $`\alpha` back to $`e^t \iota^* \alpha`.
* {forward (full := TauCeti.IsRestrictedContactType.exists_continuous_pos_partialDiffeomorph_mpullback_eq_symplectization)}`IsRestrictedContactType.exists_continuous_pos_partialDiffeomorph_mpullback_eq_symplectization`,
  {forward (full := TauCeti.IsRestrictedContactType.exists_pos_partialDiffeomorph_mpullback_eq_symplectization)}`IsRestrictedContactType.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`
  (in the TauCeti namespace): a neighbourhood of a hypersurface of restricted contact type is
  symplectomorphic to a collar in the symplectization of its contact form.
* {forward}`PartialDiffeomorph.isContactForm_of_mpullback_eq_symplectization`: the boundary form of
  a Liouville collar is a contact form.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.4 (hypersurfaces of contact type).
-/

public section

open Set Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}

section FlowMap

variable (hZ : ContMDiff I I.tangent ∞ (T% Z)) (hι : ContMDiff J I ∞ ι)
include hZ hι

/-- The local flow map $`(t, s) \mapsto \varphi_t(\iota s)` is smooth near every point of its
domain. -/
private theorem contMDiffAt_flowOf_comp_uncurry {p : ℝ × S} (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    ContMDiffAt (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) p :=
  contMDiffAt_flowOf_comp le_top hZ contMDiffAt_fst (hι.contMDiffAt.comp p contMDiffAt_snd) hp

variable [IsManifold J ∞ S] {α : SmoothForm I M ℝ 1}

/-- *The local Liouville flow map pulls the primitive back to the symplectization form.* Let the
smooth vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M` be smooth. At every point of its domain, the
local flow map $`(t, s) \mapsto \varphi_t(\iota s)` pulls {lean}`α` back to the symplectization form
$`e^t \iota^* \alpha` of the restricted form. -/
theorem mpullback_flowOf_comp_apply_eq_symplectization (hZα : (mextDeriv α.val).interior Z = α.val)
    {p : ℝ × S} (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    mpullback (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) α.val p =
      (SmoothForm.mpullback ι hι α).symplectization.val p := by
  -- The local flow rescales the primitive: `(φₜ^* α)_x = eᵗ α_x`.
  have hscale := mpullback_flowOf_apply_eq_exp_smul_of_interior_eq (hZ.of_le (by simp))
    α.mdifferentiable rfl hZα hp
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
  have hs := congrArg (fun β ↦ β ![mfderiv J I ι p.2 w.2]) hscale
  simp only [mpullback_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one, ← Matrix.vec_single_eq_const] at hs
  -- Differentiate the flow map, then use that `α` is linear and vanishes on `Z`.
  rw [mpullback_apply, SmoothForm.symplectization_apply, SmoothForm.mpullback_apply]
  simp only [Matrix.cons_val_fin_one, ← Matrix.vec_single_eq_const,
    mfderiv_flowOf_comp_apply (hZ.of_le (by simp)) (hι.mdifferentiableAt (by simp)) hp,
    ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
    RoughForm.apply_eq_zero_of_interior_eq hZα, smul_zero, zero_add,
    Manifold.tangentSpaceProdEquiv_apply, hs]

/-- *The local Liouville flow map pulls $`d\alpha` back to $`d(e^t \iota^* \alpha)`.* Let the smooth
vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M` be smooth. At every point of its domain, the
local flow map $`(t, s) \mapsto \varphi_t(\iota s)` pulls $`d\alpha` back to the exterior derivative
of the symplectization form $`e^t \iota^* \alpha`. -/
theorem mpullback_flowOf_comp_mextDeriv_apply (hZα : (mextDeriv α.val).interior Z = α.val)
    {p : ℝ × S} (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    mpullback (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) (mextDeriv α.val) p =
      mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  rw [mpullback_mextDeriv_at ((contMDiffAt_flowOf_comp_uncurry hZ hι hp).of_le (by simp))
    ((α.contMDiff _).of_le (by simp))]
  -- The two one-forms agree on the open domain of the flow map, a neighbourhood of `p`.
  refine mextDeriv_congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_mem_flowDomain (hZ.of_le (by simp)) continuous_fst
      (hι.continuous.comp continuous_snd)).mem_nhds hp] with q hq
  exact mpullback_flowOf_comp_apply_eq_symplectization hZ hι hZα hq

/-- *The local Liouville flow map is an immersion.* Let the smooth vector field {lean}`Z` be the
Liouville field of the one-form {lean}`α`, $`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M`
be smooth with $`\iota^* \alpha` a contact form. Then the local flow map
$`(t, s) \mapsto \varphi_t(\iota s)` has injective differential at every point of its domain, since
it pulls $`d\alpha` back to the symplectic form $`d(e^t \iota^* \alpha)`. -/
theorem injective_mfderiv_flowOf_comp (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) {p : ℝ × S}
    (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    Function.Injective (mfderiv (𝓘(ℝ).prod J) I (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) p) := by
  have hnd := SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    (SmoothForm.isNondegenerate_mextDerivₗ_symplectization_iff.2 hα) p
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hnd v fun w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    ← mpullback_flowOf_comp_mextDeriv_apply hZ hι hZα hp, mpullback_apply_pair, hv]
  exact (mextDeriv α.val _).map_coord_zero 0 rfl

/-- *The local Liouville flow map is a local diffeomorphism.* Let the smooth vector field {lean}`Z`
be the Liouville field of the one-form {lean}`α`, $`\iota_Z d\alpha = \alpha`, and let
$`\iota : S \to M` be smooth from a boundaryless manifold of one dimension less, with
$`\iota^* \alpha` a contact form. Then the local flow map $`(t, s) \mapsto \varphi_t(\iota s)` is a
local diffeomorphism at every point of its domain. -/
theorem isLocalDiffeomorphAt_flowOf_comp [FiniteDimensional ℝ E'] [J.Boundaryless]
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) {p : ℝ × S}
    (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) p := by
  have hdim' : finrank ℝ (TangentSpace (𝓘(ℝ).prod J) p) = finrank ℝ (TangentSpace I
      (flowOf Z p.1 (ι p.2))) := by
    -- The tangent spaces are the model spaces `ℝ × E'` and `E`.
    change finrank ℝ (ℝ × E') = finrank ℝ E
    rw [← hdim, Module.finrank_prod, Module.finrank_self, add_comm]
  have hinj := injective_mfderiv_flowOf_comp hZ hι hZα hα hp
  exact isLocalDiffeomorphAt_of_mfderiv_eq
    (fun q hq ↦ (contMDiffAt_flowOf_comp_uncurry hZ hι hq).contMDiffWithinAt)
    (isOpen_setOf_mem_flowDomain (hZ.of_le (by simp)) continuous_fst
      (hι.continuous.comp continuous_snd)) hp BoundarylessManifold.isInteriorPoint (by simp)
    (e := (LinearMap.linearEquivOfInjective _ hinj hdim').toContinuousLinearEquiv)
    (ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hdim' w)

/-- *The Liouville collar of a compact hypersurface has uniform width.* Let the smooth vector field
{lean}`Z` be the Liouville field of the one-form {lean}`α`, $`\iota_Z d\alpha = \alpha`, and let
$`\iota : S \to M` be a smooth injective map from a compact boundaryless manifold of one dimension
less, with $`\iota^* \alpha` a contact form. Then for some $`\varepsilon > 0` the flow
$`\varphi_t(\iota s)` is defined for $`|t| < \varepsilon`, and on the collar
$`(-\varepsilon, \varepsilon) \times S` the local flow map $`(t, s) \mapsto \varphi_t(\iota s)` is
injective and a local diffeomorphism, that is, a diffeomorphism onto an open subset of {lean}`M`. -/
theorem exists_pos_injOn_flowOf_comp [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace S]
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) (hιi : Function.Injective ι) :
    ∃ ε > 0, Ioo (-ε) ε ×ˢ univ ⊆ {p : ℝ × S | (p.1, ι p.2) ∈ flowDomain Z} ∧
      InjOn (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) (Ioo (-ε) ε ×ˢ univ) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2))
        (Ioo (-ε) ε ×ˢ univ) := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  set D := {p : ℝ × S | (p.1, ι p.2) ∈ flowDomain Z}
  have hD : ({0} : Set ℝ) ×ˢ (univ : Set S) ⊆ D := by
    rintro ⟨t, y⟩ ⟨rfl, -⟩
    exact mem_flowDomain_zero (hZ1 (ι y))
  -- On `{0} × S` the flow map is `ι`, so it is injective there.
  obtain ⟨U, hUo, hsU, hinj, hloc⟩ := Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn
    (f := fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2))
    (by
      rintro ⟨_, a⟩ ⟨rfl, -⟩ ⟨_, b⟩ ⟨rfl, -⟩ hab
      simp only [flowOf_zero Z] at hab
      rw [hιi hab])
    (isCompact_singleton.prod isCompact_univ)
    fun p hp ↦ isLocalDiffeomorphAt_flowOf_comp hZ hι hdim hZα hα (hD hp)
  -- By the tube lemma, the open set `U ∩ D` contains a product `u × S` with `u` a neighbourhood
  -- of `0`, and hence a collar of uniform width.
  obtain ⟨u, v, hu, -, h0u, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hUo.inter (isOpen_setOf_mem_flowDomain (hZ.of_le (by simp)) continuous_fst
      (hι.continuous.comp continuous_snd))) (subset_inter hsU hD)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  have hsub : Ioo (-ε) ε ×ˢ (univ : Set S) ⊆ U ∩ D := fun p hp ↦
    huv ⟨hεu (by simpa [Real.ball_eq_Ioo] using hp.1), hSv (mem_univ _)⟩
  exact ⟨ε, hε, fun p hp ↦ (hsub hp).2, hinj.mono fun p hp ↦ (hsub hp).1,
    fun p ↦ hloc ⟨p, (hsub p.property).1⟩⟩

/-- *The Liouville collar of a noncompact hypersurface.* Let the smooth vector field {lean}`Z` be
the Liouville field of the one-form {lean}`α`, $`\iota_Z d\alpha = \alpha`, and let
$`\iota : S \to M` be a smooth topological embedding of a boundaryless manifold of one dimension
less, with $`\iota^* \alpha` a contact form. Then for some positive continuous width
$`\varepsilon : S \to \mathbb{R}` the flow $`\varphi_t(\iota s)` is defined for
$`|t| < \varepsilon s`, and on the collar $`\{(t, s) \mid |t| < \varepsilon s\}` of
$`\{0\} \times S` the local flow map $`(t, s) \mapsto \varphi_t(\iota s)` is injective and a local
diffeomorphism, that is, a diffeomorphism onto an open subset of {lean}`M`.

No compactness of {lean}`S` is needed. The embedding hypothesis is necessary: the collar map is a
homeomorphism onto its open image and restricts to {lean}`ι` on $`\{0\} \times S`. -/
theorem exists_continuous_pos_injOn_flowOf_comp [FiniteDimensional ℝ E'] [J.Boundaryless]
    [TopologicalSpace.PseudoMetrizableSpace M] [TopologicalSpace.PseudoMetrizableSpace S]
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) (hιe : Topology.IsInducing ι) :
    ∃ ε : C(S, ℝ), (∀ s, 0 < ε s) ∧
      {p : ℝ × S | |p.1| < ε p.2} ⊆ {p : ℝ × S | (p.1, ι p.2) ∈ flowDomain Z} ∧
      InjOn (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) {p : ℝ × S | |p.1| < ε p.2} ∧
      IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2))
        {p : ℝ × S | |p.1| < ε p.2} := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  set D := {p : ℝ × S | (p.1, ι p.2) ∈ flowDomain Z}
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) D :=
    fun p ↦ isLocalDiffeomorphAt_flowOf_comp hZ hι hdim hZα hα p.property
  -- The section `s ↦ (0, s)` is mapped to `ι`, which induces the topology of `S`; so the flow map
  -- is an open embedding on an open neighbourhood `U ⊆ D` of `{0} × S`.
  obtain ⟨U, hUo, hsU, hUD, hemb⟩ :=
    hloc.isLocalHomeomorphOn.exists_isOpenEmbedding_near_section
      (isOpen_setOf_mem_flowDomain (hZ.of_le (by simp)) continuous_fst
        (hι.continuous.comp continuous_snd)) (s := fun y : S ↦ ((0 : ℝ), y))
      (by
        rintro _ ⟨y, rfl⟩
        exact mem_flowDomain_zero (hZ1 (ι y)))
      (continuous_const.prodMk continuous_id) Prod.snd continuous_snd (fun _ ↦ rfl)
      (by simpa only [Function.comp_def, flowOf_zero] using hιe)
  -- A pseudometrizable space is normal and paracompact, so `U` contains a tube of positive
  -- continuous width.
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric S
  obtain ⟨ε, hε, hεU⟩ := hUo.exists_continuous_pos_forall_abs_lt fun y ↦ hsU ⟨y, rfl⟩
  have hsub : {p : ℝ × S | |p.1| < ε p.2} ⊆ U := fun p hp ↦ hεU p.2 p.1 hp
  refine ⟨ε, hε, hsub.trans hUD, fun p hp q hq hpq ↦ ?_, fun p ↦ hloc ⟨p, hUD (hsub p.property)⟩⟩
  exact congrArg Subtype.val
    (hemb.injective (a₁ := ⟨p, hsub hp⟩) (a₂ := ⟨q, hsub hq⟩) hpq)

/-- *The Liouville collar of a transverse hypersurface is locally diffeomorphic.* Let the smooth
vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, with $`d\alpha` nondegenerate, and let $`\iota : S \to M` be a smooth
immersion of a boundaryless manifold of one dimension less, to which {lean}`Z` is transverse. Then
$`\iota^* \alpha` is a contact form, and the local flow map $`(t, s) \mapsto \varphi_t(\iota s)` is
a local diffeomorphism at every point of its domain. -/
theorem isLocalDiffeomorphAt_flowOf_comp_of_isTransverseAlong [FiniteDimensional ℝ E']
    [J.Boundaryless] (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hσ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 α)) (hZα : (mextDeriv α.val).interior Z =
        α.val)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hZι : IsTransverseAlong J Z ι)
    {p : ℝ × S} (hp : (p.1, ι p.2) ∈ flowDomain Z) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) p := by
  have hct : IsContactType J (mextDerivₗ I 1 α).val α.val ι := isContactType_iff.2
    ⟨univ, isOpen_univ, subset_univ _, fun _ _ ↦ by rw [mextDerivₗ_apply], Z, hZ.contMDiffOn,
      fun x _ ↦ by rw [mextDerivₗ_apply, hZα], hZι⟩
  exact isLocalDiffeomorphAt_flowOf_comp hZ hι hdim hZα
    (hct.isContactForm_mpullback hσ hι hιs hdim) hp


/-! ### The Liouville collar as a diffeomorphism onto a neighbourhood -/

/-- *The local Liouville flow map as a partial diffeomorphism.* On an open set {lean}`U` of its
domain where it is injective and a local diffeomorphism, the local Liouville flow map
$`(t, s) \mapsto \varphi_t(\iota s)` is a partial diffeomorphism with source {lean}`U`, and it pulls
{lean}`α` and $`d\alpha` back to the symplectization form $`e^t \iota^* \alpha` and its exterior
derivative there. -/
theorem exists_partialDiffeomorph_flowOf_comp_of_injOn [Nonempty S]
    (hZα : (mextDeriv α.val).interior Z = α.val)
    {U : Set (ℝ × S)} (hU : IsOpen U) (hUD : U ⊆ {p : ℝ × S | (p.1, ι p.2) ∈ flowDomain Z})
    (hinj : InjOn (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) U)
    (hloc : IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) U) :
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = U ∧ (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ (mextDeriv α.val) p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  obtain ⟨Φ, hs, hΦ⟩ : ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = U ∧ ⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2) :=
    ⟨_, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source hloc hU hinj,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hloc hU hinj⟩
  refine ⟨Φ, hs, hΦ, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;> rw [hΦ]
  · exact mpullback_flowOf_comp_apply_eq_symplectization hZ hι hZα (hUD (hs ▸ hp))
  · exact mpullback_flowOf_comp_mextDeriv_apply hZ hι hZα (hUD (hs ▸ hp))

/-- *The Liouville collar of an embedded hypersurface is a diffeomorphism onto a neighbourhood.* Let
the smooth vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M` be a smooth topological embedding of a
boundaryless manifold of one dimension less, with $`\iota^* \alpha` a contact form. Then for some
positive continuous width $`\varepsilon : S \to \mathbb{R}` the local flow map
$`\Phi(t, s) = \varphi_t(\iota s)` is a diffeomorphism from the collar
$`\{(t, s) \mid |t| < \varepsilon s\}` onto an open subset of {lean}`M`, which contains the image of
{lean}`ι` since $`\Phi(0, s) = \iota s`. On the collar $`\Phi` pulls {lean}`α` back to the
symplectization form $`e^t \iota^* \alpha`, and $`d\alpha` back to $`d(e^t \iota^* \alpha)`.

No compactness of {lean}`S` is needed; {lean}`S` and {lean}`M` only need to be pseudometrizable, as
second countable Hausdorff manifolds are. -/
theorem exists_continuous_pos_partialDiffeomorph_flowOf_comp [Nonempty S] [FiniteDimensional ℝ E']
    [J.Boundaryless]
    [TopologicalSpace.PseudoMetrizableSpace M] [TopologicalSpace.PseudoMetrizableSpace S]
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) (hιe : Topology.IsInducing ι) :
    ∃ ε : C(S, ℝ), (∀ s, 0 < ε s) ∧ ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = {p : ℝ × S | |p.1| < ε p.2} ∧ (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ (mextDeriv α.val) p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  obtain ⟨ε, hε, hD, hinj, hloc⟩ := exists_continuous_pos_injOn_flowOf_comp hZ hι hdim hZα hα hιe
  exact ⟨ε, hε, exists_partialDiffeomorph_flowOf_comp_of_injOn hZ hι hZα
    (isOpen_lt (continuous_abs.comp continuous_fst) (ε.continuous.comp continuous_snd)) hD hinj
    hloc⟩

/-- *The Liouville collar of a compact hypersurface is a diffeomorphism onto a neighbourhood.* Let
the smooth vector field {lean}`Z` be the Liouville field of the one-form {lean}`α`,
$`\iota_Z d\alpha = \alpha`, and let $`\iota : S \to M` be a smooth injective map from a compact
boundaryless manifold of one dimension less, with $`\iota^* \alpha` a contact form. Then for some
$`\varepsilon > 0` the local flow map $`\Phi(t, s) = \varphi_t(\iota s)` is a diffeomorphism from
$`(-\varepsilon, \varepsilon) \times S` onto an open subset of {lean}`M`, which contains the image
of {lean}`ι` since $`\Phi(0, s) = \iota s`. On $`(-\varepsilon, \varepsilon) \times S` it pulls
{lean}`α` back to the symplectization form $`e^t \iota^* \alpha`, and $`d\alpha` back to
$`d(e^t \iota^* \alpha)`. -/
theorem exists_pos_partialDiffeomorph_flowOf_comp [Nonempty S] [FiniteDimensional ℝ E']
    [J.Boundaryless]
    [CompactSpace S] (hdim : finrank ℝ E' + 1 = finrank ℝ E)
    (hZα : (mextDeriv α.val).interior Z = α.val)
    (hα : (SmoothForm.mpullback ι hι α).IsContactForm) (hιi : Function.Injective ι) :
    ∃ ε > 0, ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = Ioo (-ε) ε ×ˢ univ ∧ (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ (mextDeriv α.val) p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  obtain ⟨ε, hε, hD, hinj, hloc⟩ := exists_pos_injOn_flowOf_comp hZ hι hdim hZα hα hιi
  exact ⟨ε, hε, exists_partialDiffeomorph_flowOf_comp_of_injOn hZ hι hZα
    (isOpen_Ioo.prod isOpen_univ) hD hinj hloc⟩

end FlowMap

/-! ### Collars of hypersurfaces of restricted contact type -/

/-- *Collar neighbourhood of a hypersurface of restricted contact type.* Let $`\sigma = d\alpha` be
a symplectic form with primitive {lean}`α` on {lean}`M`, and let $`\iota : S \to M` be a smooth
embedding of a boundaryless manifold of one dimension less, of restricted contact type: some smooth
Liouville field $`Z` of {lean}`σ`, $`\iota_Z \sigma = \alpha`, is transverse along {lean}`ι`. Then
$`\iota^* \alpha` is a contact form ({name}`TauCeti.IsContactType.isContactForm_mpullback`), and a
neighbourhood of the hypersurface is a collar in its symplectization: for some positive continuous
width $`\varepsilon : S \to \mathbb{R}` there is a diffeomorphism $`\Phi` from
$`\{(t, s) \mid |t| < \varepsilon s\}` onto an open subset of {lean}`M` with
$`\Phi(0, s) = \iota s`, which pulls {lean}`α` back to $`e^t \iota^* \alpha` and {lean}`σ` back to
the symplectic form $`d(e^t \iota^* \alpha)`. It is the local flow map
$`(t, s) \mapsto \varphi_t(\iota s)` of $`Z`
({name}`TauCeti.exists_continuous_pos_partialDiffeomorph_flowOf_comp`).

In the convention $`\omega = -d\lambda` of an exact symplectic manifold, with $`\alpha = -\lambda`,
this says that $`\Phi` pulls $`-\lambda` back to $`e^t (-\lambda)|_S` and $`\omega` back to
$`d(e^t (-\lambda)|_S)`. -/
theorem
    IsRestrictedContactType.exists_continuous_pos_partialDiffeomorph_mpullback_eq_symplectization
    [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ E'] [J.Boundaryless]
    [TopologicalSpace.PseudoMetrizableSpace M] [TopologicalSpace.PseudoMetrizableSpace S]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1}
    (h : IsRestrictedContactType J σ.val α.val ι) (hι : ContMDiff J I ∞ ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hιe : Topology.IsInducing ι)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε : C(S, ℝ), (∀ s, 0 < ε s) ∧ ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = {p : ℝ × S | |p.1| < ε p.2} ∧ (∀ s, Φ (0, s) = ι s) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ σ.val p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  obtain ⟨hdα, Z, hZ, hZα, -⟩ := isRestrictedContactType_iff.1 h
  obtain ⟨ε, hε, Φ, hs, hΦ, hΦα, hΦdα⟩ :=
    exists_continuous_pos_partialDiffeomorph_flowOf_comp hZ hι hdim (by rw [hdα, hZα])
      (h.isContactType.isContactForm_mpullback hσ hι hιs hdim) hιe
  refine ⟨ε, hε, Φ, hs, fun s ↦ by simp [hΦ], hΦα, ?_⟩
  rw [← hdα]
  exact hΦdα

/-- *Collar neighbourhood of a compact hypersurface of restricted contact type.* Let
$`\sigma = d\alpha` be a symplectic form with primitive {lean}`α` on {lean}`M`, and let
$`\iota : S \to M` be a smooth injective immersion of a compact boundaryless manifold of one
dimension less, of restricted contact type: some smooth Liouville field $`Z` of {lean}`σ`,
$`\iota_Z \sigma = \alpha`, is transverse along {lean}`ι`. Then for some $`\varepsilon > 0` there is
a diffeomorphism $`\Phi` from $`(-\varepsilon, \varepsilon) \times S` onto an open subset of
{lean}`M` with $`\Phi(0, s) = \iota s`, which pulls {lean}`α` back to $`e^t \iota^* \alpha` and
{lean}`σ` back to the symplectic form $`d(e^t \iota^* \alpha)`. It is the local flow map
$`(t, s) \mapsto \varphi_t(\iota s)` of $`Z`
({name}`TauCeti.exists_pos_partialDiffeomorph_flowOf_comp`). -/
theorem IsRestrictedContactType.exists_pos_partialDiffeomorph_mpullback_eq_symplectization
    [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace S]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {α : SmoothForm I M ℝ 1}
    (h : IsRestrictedContactType J σ.val α.val ι) (hι : ContMDiff J I ∞ ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hιi : Function.Injective ι)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = Ioo (-ε) ε ×ˢ univ ∧ (∀ s, Φ (0, s) = ι s) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ σ.val p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  obtain ⟨hdα, Z, hZ, hZα, -⟩ := isRestrictedContactType_iff.1 h
  obtain ⟨ε, hε, Φ, hs, hΦ, hΦα, hΦdα⟩ := exists_pos_partialDiffeomorph_flowOf_comp hZ hι hdim
    (by rw [hdα, hZα]) (h.isContactType.isContactForm_mpullback hσ hι hιs hdim) hιi
  refine ⟨ε, hε, Φ, hs, fun s ↦ by simp [hΦ], hΦα, ?_⟩
  rw [← hdα]
  exact hΦdα

end TauCeti

/-! ### The boundary form of a Liouville collar -/

namespace PartialDiffeomorph

open TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {S X : Type*} [TopologicalSpace S] [ChartedSpace G S]
  [IsManifold J ∞ S] [TopologicalSpace X] [ChartedSpace (ModelProd ℝ G) X]
  [IsManifold (𝓘(ℝ).prod J) ∞ X]
  {Φ : PartialDiffeomorph (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) (ℝ × S) X ∞}
  {α : SmoothForm (𝓘(ℝ).prod J) X ℝ 1} {β : SmoothForm J S ℝ 1}

/-- *The boundary form of a Liouville collar is a contact form.* If {lean}`Φ` pulls {lean}`α` back
to the symplectization form $`e^t \beta` on its source, $`d\alpha` is nondegenerate, and the source
meets every line $`\mathbb{R} \times \{s\}`, then {lean}`β` is a contact form: at a point of the
source, $`d(e^t \beta)` is the pullback of the nondegenerate form $`d\alpha` along a local
diffeomorphism. -/
theorem isContactForm_of_mpullback_eq_symplectization
    (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ (𝓘(ℝ).prod J) 1 α))
    (hαβ : ∀ y ∈ Φ.source,
      mpullback (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) Φ α.val y = β.symplectization.val y)
    (hs : ∀ s : S, ∃ t : ℝ, (t, s) ∈ Φ.source) : β.IsContactForm := by
  rw [SmoothForm.isContactForm_iff_forall_isContactFormAt]
  intro s
  obtain ⟨t, ht⟩ := hs s
  rw [← SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_symplectization_iff β (t, s),
    LinearMap.BilinForm.Nondegenerate,
    (SmoothForm.isAlt_bilinFormAt _ (t, s)).isRefl.nondegenerate_iff_separatingLeft]
  intro v hv
  have hinv := Φ.isInvertible_mfderiv (by simp) ht
  refine (injective_iff_map_eq_zero _).1 hinv.injective v
    (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hα (Φ (t, s)) _ fun w ↦ ?_)
  obtain ⟨u, rfl⟩ := hinv.surjective w
  -- `dα(dΦ v, dΦ u) = (Φ^* dα)(v, u) = d(eᵗ β)(v, u) = 0`.
  have hvu : (fun i ↦ mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) Φ (t, s) (![v, u] i)) =
      ![mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) Φ (t, s) v,
        mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) Φ (t, s) u] := by
    ext i
    fin_cases i <;> rfl
  have h := hv u
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
    ← Φ.mpullback_mextDerivₗ_apply hαβ ht, mpullback_apply, hvu] at h
  rwa [SmoothBundleForm.eval₂_apply]

end PartialDiffeomorph
