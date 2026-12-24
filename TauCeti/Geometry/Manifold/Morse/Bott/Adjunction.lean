/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Geometry.Manifold.Morse.Deformation.Attachment
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative disc bundle is attached along its sphere bundle

Let $`i : S \to M` be a critical submanifold of a function $`f` on the level $`f = c`, let $`g` be a
fibre metric on its normal bundle $`\nu`, and let $`\Theta` be a Morse–Bott normal form on the
negative disc bundle
$`D_{\varepsilon} = \{v \in \nu^- \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) \le \varepsilon\}`:
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`. For a compact Morse–Bott
submanifold, crossing the critical level, there are such a $`\Theta` and an $`\varepsilon_0 > 0`
such that for $`0 < \varepsilon < \varepsilon_0` with the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` compact and its critical points on $`i`, the sublevel
$`\{f \le c + \varepsilon\}` strong deformation retracts onto
$`\{f \le c - \varepsilon\} \cup \Theta(D_{\varepsilon})`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation)}`IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation`,
in the namespace {name}`TauCeti.SmoothEmbedding`). This file shows that this union is the space
obtained from the lower sublevel by attaching $`D_{\varepsilon}` along the negative sphere bundle
$`S_{\varepsilon} = \{v \in \nu^- \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon\}`,
through $`\Theta`.

The normal Hessian is negative semidefinite on $`\nu^-`, so on $`D_{\varepsilon}` the value
$`f(\Theta(v))` lies between $`c - \varepsilon` and $`c`, and it equals $`c - \varepsilon` exactly
on $`S_{\varepsilon}`. Hence $`\Theta(D_{\varepsilon})` lies in the critical sublevel $`\{f \le c\}`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle)}`IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle`)
and meets the lower sublevel exactly in $`\Theta(S_{\varepsilon})`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le)}`IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.image_negativeDiscBundle_inter_sublevel)}`IsCriticalSubmanifold.image_negativeDiscBundle_inter_sublevel`).
With a closed embedding of $`D_{\varepsilon}`, these conditions are analogous to the hypotheses of
{name (scope := "TauCeti.Topology.VectorBundle.Attachment")}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle`,
which computes the relative homology of a closed embedding of the disc bundle
{name (scope := "TauCeti.Topology.VectorBundle.SphereBundle.Basic")}`TauCeti.gaugeDiscBundle` of a
fibre gauge on a vector bundle attached along its sphere bundle. $`D_{\varepsilon}` is cut out of
the whole normal bundle by the normal Hessian, as the disc bundle of the gauge
$`v \mapsto \sqrt{-\operatorname{Hess}(v, v) / (2\varepsilon)}` on the negative normal spaces
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap")}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGauge`);
with the negative normal bundle as a vector bundle,
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`, applies that
theorem to $`D_{\varepsilon}` for any normal form.

When $`D_{\varepsilon}` is compact, as it is for a compact Morse–Bott submanifold and a smooth fibre
metric
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.isCompact_negativeDiscBundle)}`IsNondegenerateCriticalSubmanifold.isCompact_negativeDiscBundle`),
a normal form which is continuous and injective on $`D_{\varepsilon}` embeds it as a closed subset
of the Hausdorff manifold $`M`. Covered by the closed sets $`\{f \le c - \varepsilon\}` and
$`\Theta(D_{\varepsilon})`, which meet in $`\Theta(S_{\varepsilon})`, the union is therefore a
pushout in {name}`TopCat` of the attaching map
$`\Theta : S_{\varepsilon} \to \{f \le c - \varepsilon\}` along the inclusion
$`S_{\varepsilon} \to D_{\varepsilon}`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isPushout_negativeDiscBundle)}`IsCriticalSubmanifold.isPushout_negativeDiscBundle`).
Together with the deformation theorem, for $`0 < \varepsilon < \varepsilon_0` with
$`f^{-1}[c - \varepsilon, c + \varepsilon]` compact and its critical points on $`i`,
$`\{f \le c + \varepsilon\}` is homotopy equivalent, relative to $`\{f \le c - \varepsilon\}`, to
$`\{f \le c - \varepsilon\} \cup_{\Theta|_{S_{\varepsilon}}} D_{\varepsilon}`: crossing the level of
a compact Morse–Bott submanifold attaches its negative disc bundle along its sphere bundle. For an
isolated nondegenerate critical point the base is a point, $`D_{\varepsilon}` is a closed ellipsoid
of dimension the index and $`S_{\varepsilon}` its boundary sphere.

The file then moves this attachment between arbitrary regular levels around $`c`. Write
$`M_t = \{f \le t\}`, and let $`a < c < b` be such that the band $`f^{-1}[a, b]` is compact and its
critical points all lie on $`i`. Then $`M_b` is homotopy equivalent to $`M_a` with
$`D_{\varepsilon}` attached along its sphere bundle, by a homotopy equivalence which is the
inclusion $`M_a \to M_b` on $`M_a`
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopyEquiv_pushout_negativeDiscBundle)}`IsNondegenerateCriticalSubmanifold.exists_homotopyEquiv_pushout_negativeDiscBundle`).
The attaching map is $`\Theta` on $`S_{\varepsilon}` followed by a retraction $`r` of
$`M_{c-\varepsilon}` onto $`M_a` along the band $`f^{-1}[a, c - \varepsilon]`, which contains no
critical point. For an isolated nondegenerate critical point this is Milnor's attachment of a cell
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Adjunction")}`TauCeti.IsMorse.exists_homotopyEquiv_sigmaDiskAdjunctionSpace`).

The homotopy equivalence is the composite of three. First, the adjunction space
$`M_{c-\varepsilon} \cup_{\Theta|_{S_{\varepsilon}}} D_{\varepsilon}` above is a strong deformation
retract of $`M_{c+\varepsilon}`. Second, the inclusion $`M_{c+\varepsilon} \to M_b` is a homotopy
equivalence across the band $`f^{-1}[c + \varepsilon, b]`
({name}`TauCeti.exists_sublevelHomotopyEquiv`). Third, $`r` is a homotopy equivalence with homotopy
inverse the inclusion, and attaching along a cofibration is homotopy invariant under a change of
base ({name}`ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_pushout`). The inclusion
$`S_{\varepsilon} \to D_{\varepsilon}` is a cofibration because the cylinder over $`D_{\varepsilon}`
retracts radially onto its bottom and its part over $`S_{\varepsilon}`, fibre by fibre
({name}`TauCeti.hasHomotopyExtensionProperty_setOf_eq_one`). The last two steps move the attachment
across the regular collars $`f^{-1}[a, c - \varepsilon]` and $`f^{-1}[c + \varepsilon, b]`, as in
the Morse case ({name}`TauCeti.exists_homotopyEquiv_pushout_comp_sublevelRetraction`). This is the
step by which the sublevels of a Morse–Bott function are built, one critical submanifold at a time,
along a sequence of regular levels separating its critical values.

A level may carry several critical submanifolds $`i a`, of different dimensions and indices, whose
negative disc bundles $`D a` are then attached at once. If their images $`\Theta a (D a)` meet only
inside the lower sublevel, for instance if they are disjoint, the space
$`\{f \le c - \varepsilon\} \cup \bigcup_a \Theta a (D a)` is the pushout of the coproduct of the
disc bundles along the coproduct of their sphere bundles
({forward (full := TauCeti.SmoothEmbedding.isPushout_iUnion_negativeDiscBundle)}`isPushout_iUnion_negativeDiscBundle`).
For a Morse–Bott function on a compact manifold the images are disjoint for small $`\varepsilon`,
and the deformation theorem
({name (full := TauCeti.IsMorseBottFamily.exists_sublevel_union_iUnion_negativeDiscBundle_deformation)}`IsMorseBottFamily.exists_sublevel_union_iUnion_negativeDiscBundle_deformation`)
makes the inclusion of this adjunction space into $`\{f \le c + \varepsilon\}` a homotopy
equivalence relative to $`\{f \le c - \varepsilon\}`, whose homotopy inverse is a retraction
({forward}`TauCeti.IsMorseBottFamily.exists_isPushout_iUnion_negativeDiscBundle_homotopyEquiv`).

Several critical submanifolds on one level are also moved between arbitrary regular levels at once:
if $`a < c < b`, the band $`f^{-1}[a, b]` is compact and its critical points lie on finitely many
disjoint compact Morse–Bott submanifolds $`i j` on the level $`c`, then $`M_b` is homotopy
equivalent to $`M_a` with the coproduct of their negative disc bundles attached, by a homotopy
equivalence which is the inclusion on $`M_a`
({forward (full := TauCeti.SmoothEmbedding.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle)}`SmoothEmbedding.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle`).
The argument is the one for a single submanifold, with the coproduct of the sphere bundles in place
of one sphere bundle; it is a cofibration in the coproduct of the disc bundles, since a coproduct of
cofibrations is a cofibration ({name}`TauCeti.TopCat.hasHomotopyExtensionProperty_range_sigmaMap`).
For a Morse–Bott function, the pieces on the level of the only critical value $`c` of a compact band
$`f^{-1}[a, b]` form such a family
({forward (full := TauCeti.IsMorseBottFamily.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle)}`IsMorseBottFamily.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle`),
with no compactness assumption on the manifold. This is the Morse–Bott counterpart of the attachment
of one cell for each critical point of a Morse function between two regular levels
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Adjunction")}`TauCeti.IsMorse.exists_homotopyEquiv_sigmaDiskAdjunctionSpace`).

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding`:

* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le)}`IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le`:
  a point of the negative disc bundle is carried into the lower sublevel exactly when it lies in the
  negative sphere bundle.
* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isPushout_negativeDiscBundle)}`IsCriticalSubmanifold.isPushout_negativeDiscBundle`:
  the lower sublevel together with the image of the negative disc bundle is the adjunction space
  $`\{f \le c - \varepsilon\} \cup_{\Theta|_{S_{\varepsilon}}} D_{\varepsilon}`.
* {forward (full := TauCeti.SmoothEmbedding.isPushout_iUnion_negativeDiscBundle)}`isPushout_iUnion_negativeDiscBundle`:
  the same for finitely many critical submanifolds, with the coproduct of their negative disc
  bundles attached along the coproduct of their sphere bundles.
* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.hasHomotopyExtensionProperty_negativeSphereBundle)}`IsCriticalSubmanifold.hasHomotopyExtensionProperty_negativeSphereBundle`:
  the negative sphere bundle has the homotopy extension property in the negative disc bundle.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopyEquiv_pushout_negativeDiscBundle)}`IsNondegenerateCriticalSubmanifold.exists_homotopyEquiv_pushout_negativeDiscBundle`:
  if $`a < c < b`, the band $`f^{-1}[a, b]` is compact and its critical points lie on the critical
  submanifold, then $`M_b` is homotopy equivalent to $`M_a` with the negative disc bundle attached,
  by a homotopy equivalence which is the inclusion on $`M_a`.
* {forward (full := TauCeti.SmoothEmbedding.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle)}`exists_homotopyEquiv_pushout_sigma_negativeDiscBundle`:
  the same for finitely many disjoint compact Morse–Bott submanifolds on the level $`c`, with the
  coproduct of their negative disc bundles attached.

In the namespace {name}`TauCeti.IsMorseBottFamily`:

* {forward (full := TauCeti.IsMorseBottFamily.exists_isPushout_iUnion_negativeDiscBundle_homotopyEquiv)}`exists_isPushout_iUnion_negativeDiscBundle_homotopyEquiv`:
  crossing a critical level of a Morse–Bott function on a compact manifold attaches the negative
  disc bundles of its critical submanifolds on that level, up to a homotopy equivalence relative to
  the lower sublevel.
* {forward (full := TauCeti.SmoothEmbedding.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle)}`exists_homotopyEquiv_pushout_sigma_negativeDiscBundle`:
  if the band $`f^{-1}[a, b]` is compact and $`c` is its only critical value, then $`M_b` is
  homotopy equivalent to $`M_a` with the negative disc bundles of the critical submanifolds on the
  level $`c` attached.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorems 3.1 and 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Bundle Function Set Topology CategoryTheory Limits
open scoped ContDiff Manifold ContinuousMap

namespace TauCeti

namespace SmoothEmbedding

section Sublevel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' S : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S]
  [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  {P : Type*} (h : i.IsCriticalSubmanifold f)
      (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

namespace IsCriticalSubmanifold

variable {hn h g}

variable [FiniteDimensional ℝ E] in
/-- *The negative disc bundle lies below the critical level.* If {lean}`Θ` puts {lean}`f` in the
Morse–Bott normal form $`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on the
negative disc bundle $`D_{\varepsilon}`, then {lean}`f` is at most {lean}`c` on
$`\Theta(D_{\varepsilon})`, since the normal Hessian is negative semidefinite on the negative normal
spaces. -/
theorem apply_le_of_mem_negativeDiscBundle
    (hΘ : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
        (hx : x ∈ h.negativeDiscBundle hn P g ε) :
    f (Θ x) ≤ c := by
  rw [hΘ x hx]
  linarith [h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g
    (mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx)]

/-- *The negative disc bundle meets the lower sublevel along its sphere bundle.* If {lean}`Θ` puts
{lean}`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on the negative disc bundle
$`D_{\varepsilon}`, then a point $`v` of $`D_{\varepsilon}` is carried into the lower sublevel
$`\{f \le c - \varepsilon\}` exactly when it lies in the negative sphere bundle $`S_{\varepsilon}`.
-/
theorem mem_negativeSphereBundle_iff_apply_le
    (hΘ : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
        (hx : x ∈ h.negativeDiscBundle hn P g ε) :
    x ∈ h.negativeSphereBundle hn P g ε ↔ f (Θ x) ≤ c - ε := by
  rw [mem_negativeSphereBundle, hΘ x hx]
  obtain ⟨hxν, hxε⟩ := (mem_negativeDiscBundle hn).1 hx
  exact ⟨fun hS ↦ by linarith [hS.2], fun hle ↦ ⟨hxν, le_antisymm hxε (by linarith)⟩⟩

/-- The image of the negative disc bundle under a Morse–Bott normal form {lean}`Θ` meets the lower
sublevel $`\{f \le c - \varepsilon\}` exactly in the image of the negative sphere bundle. -/
theorem image_negativeDiscBundle_inter_sublevel
    (hΘ : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    Θ '' h.negativeDiscBundle hn P g ε ∩ {y | f y ≤ c - ε} =
      Θ '' h.negativeSphereBundle hn P g ε := by
  ext y
  refine ⟨fun ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ⟨x, (mem_negativeSphereBundle_iff_apply_le hΘ hx).2
    (hxy ▸ hy), hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  have hxD := h.negativeSphereBundle_subset_negativeDiscBundle hn P g ε hx
  exact ⟨⟨x, hxD, hxy⟩, hxy ▸ (mem_negativeSphereBundle_iff_apply_le hΘ hxD).1 hx⟩

end IsCriticalSubmanifold

end Sublevel

section Pushout

universe u

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [T2Space M] {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S]
  [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} {hn : n ≠ 0}
  {P : Type*} {h : i.IsCriticalSubmanifold f}
      {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

namespace IsCriticalSubmanifold

/-- *The lower sublevel with the image of the negative disc bundle is an adjunction space.* Let
$`i : S \to M` be a critical submanifold of a continuous function {lean}`f` on a Hausdorff manifold,
with a fibre metric {lean}`g` on its normal bundle, and suppose that the negative disc bundle
$`D_{\varepsilon}` is compact, as it is for a compact Morse–Bott submanifold and a smooth fibre
metric ({name}`IsNondegenerateCriticalSubmanifold.isCompact_negativeDiscBundle`). Let {lean}`Θ` be
continuous and injective on $`D_{\varepsilon}` and put {lean}`f` there in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, as the normal form of
{name}`IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation`
does.

Then {lean}`Θ` restricts to an attaching map
$`\alpha : S_{\varepsilon} \to \{f \le c - \varepsilon\}` on the negative sphere bundle and to a map
$`\chi : D_{\varepsilon} \to \{f \le c - \varepsilon\} \cup \Theta(D_{\varepsilon})`, and the square
formed by $`\alpha`, the inclusion $`S_{\varepsilon} \to D_{\varepsilon}`, the inclusion of the
lower sublevel and $`\chi` is a pushout in {name}`TopCat`: the space
$`\{f \le c - \varepsilon\} \cup \Theta(D_{\varepsilon})` is the adjunction space
$`\{f \le c - \varepsilon\} \cup_{\alpha} D_{\varepsilon}`.
-/
theorem isPushout_negativeDiscBundle (hf : Continuous f)
    (hD : IsCompact (h.negativeDiscBundle hn P g ε))
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘ : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    ∃ (α : C(h.negativeSphereBundle hn P g ε, {y | f y ≤ c - ε}))
      (χ : C(h.negativeDiscBundle hn P g ε,
        ({y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g ε : Set M))),
      (∀ x, (α x : M) = Θ x) ∧ (∀ x, (χ x : M) = Θ x) ∧
      IsPushout (TopCat.ofHom α)
        (TopCat.ofHom (ContinuousMap.inclusion
          (h.negativeSphereBundle_subset_negativeDiscBundle hn P g ε)))
        (TopCat.ofHom (ContinuousMap.inclusion subset_union_left)) (TopCat.ofHom χ) := by
  set D := h.negativeDiscBundle hn P g ε
  set L : Set M := {y | f y ≤ c - ε}
  have hSD := h.negativeSphereBundle_subset_negativeDiscBundle hn P g ε
  have hα : MapsTo Θ (h.negativeSphereBundle hn P g ε) L := fun x hx ↦
    (mem_negativeSphereBundle_iff_apply_le hΘ (hSD hx)).1 hx
  have hχ : MapsTo Θ D (L ∪ Θ '' D) := fun x hx ↦ Or.inr (mem_image_of_mem Θ hx)
  refine ⟨⟨hα.restrict, (hΘc.mono hSD).mapsToRestrict hα⟩, ⟨hχ.restrict, hΘc.mapsToRestrict hχ⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, IsPushout.of_isClosedEmbedding_of_range_union_range rfl ?_ ?_ ?_ ?_⟩
  · exact IsClosedEmbedding.inclusion subset_union_left
      ((isClosed_le hf continuous_const).preimage continuous_subtypeVal)
  · have := isCompact_iff_compactSpace.1 hD
    exact (hΘc.mapsToRestrict hχ).isClosedEmbedding fun x y hxy ↦
      hΘi.injective (congrArg Subtype.val hxy)
  · refine eq_univ_of_forall fun ⟨y, hy⟩ ↦ ?_
    rcases hy with hy | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ hxy
    have hxy : y = Θ x := congrArg Subtype.val hxy
    subst hxy
    exact ⟨⟨x, (mem_negativeSphereBundle_iff_apply_le hΘ hx).2 hy⟩, rfl, rfl⟩

end IsCriticalSubmanifold

end Pushout

section FamilyPushout

universe u

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [T2Space M] {ι : Type u} [Finite ι] {E' H' : ι → Type*}
  {S : ι → Type u} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)] {f : M → ℝ} {n : ℕ∞ω}
  {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {hn : n ≠ 0} {P : ι → Type*}
  {h : ∀ a, (i a).IsCriticalSubmanifold f}
  {g : ∀ a, RiemannianMetric fun s ↦ (i a).isImmersion.NormalSpace s hn}
  {Θ : ∀ a, TotalSpace (P a) (fun s ↦ (i a).isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

/-- *The lower sublevel with the images of several negative disc bundles is an adjunction space.*
Let $`i a : S a \to M`, for $`a` in a finite index type, be critical submanifolds of a continuous
function {lean}`f` on a Hausdorff manifold, each with its own model and a fibre metric $`g a` on its
normal bundle, and suppose that each negative disc bundle $`D a = D_{\varepsilon}(i a)` is compact.
Let $`\Theta a` be continuous and injective on $`D a` and put {lean}`f` there in the Morse–Bott
normal form $`f(\Theta a (v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and suppose that two
different images $`\Theta a (D a)` and $`\Theta b (D b)` meet only inside the lower sublevel
$`\{f \le c - \varepsilon\}`, as they do when they are disjoint.

Then the maps $`\Theta a` restrict to attaching maps
$`\alpha a : S_{\varepsilon}(i a) \to \{f \le c - \varepsilon\}` on the negative sphere bundles and
to maps $`\chi a : D a \to \{f \le c - \varepsilon\} \cup \bigcup_a \Theta a (D a)`, and these form
a pushout square in {name}`TopCat`: the space
$`\{f \le c - \varepsilon\} \cup \bigcup_a \Theta a (D a)` is the adjunction space
$`\{f \le c - \varepsilon\} \cup_{\alpha} \bigsqcup_a D a` of the coproduct of the disc bundles
along the coproduct of their sphere bundles. -/
theorem isPushout_iUnion_negativeDiscBundle (hf : Continuous f)
    (hD : ∀ a, IsCompact ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘc : ∀ a, ContinuousOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘi : ∀ a, InjOn (Θ a) ((h a).negativeDiscBundle hn (P a) (g a) ε))
    (hΘ : ∀ a, ∀ x ∈ (h a).negativeDiscBundle hn (P a) (g a) ε,
      f (Θ a x) = c + 2⁻¹ * (h a).normalHessian hn x.proj x.snd x.snd)
    (hd : Pairwise fun a b ↦ Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε ∩
      Θ b '' (h b).negativeDiscBundle hn (P b) (g b) ε ⊆ {y | f y ≤ c - ε}) :
    ∃ (α : ∀ a, C((h a).negativeSphereBundle hn (P a) (g a) ε, {y | f y ≤ c - ε}))
      (χ : ∀ a, C((h a).negativeDiscBundle hn (P a) (g a) ε,
        ({y | f y ≤ c - ε} ∪ ⋃ a, Θ a '' (h a).negativeDiscBundle hn (P a) (g a) ε : Set M))),
      (∀ a x, (α a x : M) = Θ a x) ∧ (∀ a x, (χ a x : M) = Θ a x) ∧
      IsPushout (Limits.Sigma.desc fun a ↦ TopCat.ofHom (α a))
        (Limits.Sigma.map fun a ↦ TopCat.ofHom (ContinuousMap.inclusion
          ((h a).negativeSphereBundle_subset_negativeDiscBundle hn (P a) (g a) ε)))
        (TopCat.ofHom (ContinuousMap.inclusion subset_union_left))
        (Limits.Sigma.desc fun a ↦ TopCat.ofHom (χ a)) := by
  set D := fun a ↦ (h a).negativeDiscBundle hn (P a) (g a) ε
  set L : Set M := {y | f y ≤ c - ε}
  have hSD (a : ι) := (h a).negativeSphereBundle_subset_negativeDiscBundle hn (P a) (g a) ε
  have hα (a : ι) : MapsTo (Θ a) ((h a).negativeSphereBundle hn (P a) (g a) ε) L := fun x hx ↦
    (IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le (hΘ a) (hSD a hx)).1 hx
  have hχ (a : ι) : MapsTo (Θ a) (D a) (L ∪ ⋃ a, Θ a '' D a) := fun x hx ↦
    Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem (Θ a) hx⟩)
  refine ⟨fun a ↦ ⟨(hα a).restrict, ((hΘc a).mono (hSD a)).mapsToRestrict (hα a)⟩,
    fun a ↦ ⟨(hχ a).restrict, (hΘc a).mapsToRestrict (hχ a)⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    IsPushout.of_isClosedEmbedding (fun _ ↦ rfl) ?_ (fun a ↦ ?_) ?_ ?_ ?_⟩
  · exact IsClosedEmbedding.inclusion subset_union_left
      ((isClosed_le hf continuous_const).preimage continuous_subtypeVal)
  · have := isCompact_iff_compactSpace.1 (hD a)
    exact ((hΘc a).mapsToRestrict (hχ a)).isClosedEmbedding fun x y hxy ↦
      (hΘi a).injective (congrArg Subtype.val hxy)
  · refine eq_univ_of_forall fun ⟨y, hy⟩ ↦ ?_
    rcases hy with hy | hy
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨a, ⟨x, hx⟩, rfl⟩)
  · -- Two different discs meet only inside the lower sublevel.
    rintro a b hab _ ⟨⟨x, rfl⟩, ⟨x', hxx'⟩⟩
    have hL : Θ a x ∈ L := hd hab ⟨mem_image_of_mem (Θ a) x.property,
      ⟨x', x'.property, congrArg Subtype.val hxx'⟩⟩
    exact ⟨⟨Θ a x, hL⟩, rfl⟩
  · -- A point of the lower sublevel on a disc lies on its sphere bundle.
    rintro a ⟨y, hy⟩ ⟨x, hx⟩ hxy
    have hxy : y = Θ a x := congrArg Subtype.val hxy
    subst hxy
    exact ⟨⟨x, (IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le (hΘ a) hx).2 hy⟩,
      rfl, rfl⟩

end FamilyPushout

section Adjunction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' S P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsCriticalSubmanifold

/-- *The negative sphere bundle is a cofibration in the negative disc bundle.* Let $`i : S \to M` be
a critical submanifold of a smooth function {lean}`f`, and let {lean}`g` be a smooth fibre metric on
its normal bundle. Then the negative sphere bundle $`S_{\varepsilon}`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeSphereBundle`) has the homotopy
extension property inside the negative disc bundle $`D_{\varepsilon}`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscBundle`). For $`\varepsilon \le 0`
the two are equal, the zero section or empty. -/
theorem hasHomotopyExtensionProperty_negativeSphereBundle
    (h : i.IsCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (ε : ℝ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    HasHomotopyExtensionProperty
      (range (ContinuousMap.inclusion (h.negativeSphereBundle_subset_negativeDiscBundle hn P
        g.toRiemannianMetric ε))) := by
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set gR := g.toRiemannianMetric
  -- The gauge `ρ = √(q / ε)`, `q v = -½ Hessₛ (v, v)`, of the negative disc bundle, which is
  -- homogeneous of degree one for the fibrewise scalar multiplication.
  set q : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → ℝ :=
    fun x ↦ -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) with hq
  have hqc : Continuous q :=
    (continuous_const.mul (h.contMDiff_normalHessian_apply_self hn
      (k := ∞) (by simp) (fun s ↦ (hfs (i s)).of_le (by simp)) hdim).continuous).neg
  have hqsmul (c : ℝ) (x : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn)) :
      q (TotalSpace.mk' P x.proj (c • x.snd)) = c ^ 2 * q x := by
    simp only [hq, TotalSpace.mk', map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  -- For `ε ≤ 0` every point of `D_ε` lies on `S_ε`, since `q ≥ 0` on the negative normal spaces.
  rcases le_or_gt ε 0 with hε | hε
  · convert isClopen_univ.hasHomotopyExtensionProperty
    refine eq_univ_of_forall fun x ↦ ⟨⟨x, ?_⟩, rfl⟩
    have hx := (IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 x.property
    refine (IsCriticalSubmanifold.mem_negativeSphereBundle hn).2 ⟨hx.1, le_antisymm hx.2 ?_⟩
    linarith [h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn gR hx.1]
  have hrange : range (ContinuousMap.inclusion
      (h.negativeSphereBundle_subset_negativeDiscBundle hn P gR ε)) =
      {x : h.negativeDiscBundle hn P gR ε | √(q x / ε) = 1} := by
    refine (range_inclusion (h.negativeSphereBundle_subset_negativeDiscBundle hn P gR ε)).trans ?_
    ext x
    refine (IsCriticalSubmanifold.mem_negativeSphereBundle hn).trans ?_
    rw [mem_ofPred_eq, Real.sqrt_eq_one, div_eq_one_iff_eq hε.ne']
    exact and_iff_right ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 x.property).1
  rw [hrange]
  refine hasHomotopyExtensionProperty_setOf_eq_one (ρ := fun x ↦ √(q x / ε))
    (Real.continuous_sqrt.comp (hqc.div_const ε)).continuousOn (fun x hx ↦ ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_one.2 ((div_le_one hε).2 ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).1
        hx).2)⟩) (φ := fun c x ↦ TotalSpace.mk' P x.proj (c • x.snd))
    (VectorBundle.continuous_smul ℝ P _).continuousOn (fun x hx c hc hcx ↦ ?_) fun x _ ↦ by
      simp [TotalSpace.mk']
  -- Rescaling by `c ≥ 0` multiplies the gauge by `c`.
  have hρ : √(q (TotalSpace.mk' P x.proj (c • x.snd)) / ε) = c * √(q x / ε) := by
    rw [hqsmul, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  refine ⟨(IsCriticalSubmanifold.mem_negativeDiscBundle hn).2
    ⟨Submodule.smul_mem _ c ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 hx).1, ?_⟩, hρ⟩
  rw [← hρ, Real.sqrt_le_one, div_le_one hε] at hcx
  exact hcx

end IsCriticalSubmanifold

end Adjunction

section Attachment

universe u

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {E' H' : Type*}
  {S : Type u} {P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- Across a narrow band $`f^{-1}[c - \varepsilon, c + \varepsilon]`, the output of the attachment
theorem
{name}`IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation` in
pushout form: $`M_{c+\varepsilon}` is homotopy equivalent to $`M_{c-\varepsilon}` with
$`D_{\varepsilon}` attached along {lean}`Θ`, by a homotopy equivalence which is the inclusion on
$`M_{c-\varepsilon}`. -/
private theorem exists_homotopyEquiv_pushout_of_deformation [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c ε : ℝ}
    (hε : 0 < ε) (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∀ Θ : PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞,
      (∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) →
      h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source →
      ∀ ρ : C({y | f y ≤ c + ε}, ↥({y | f y ≤ c + ε} ∩
          ({y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε))),
      (∀ y, ρ (ContinuousMap.inclusion inter_subset_left y) = y) →
      ((ContinuousMap.inclusion inter_subset_left).comp ρ).HomotopyRel (ContinuousMap.id _)
          {y | (y : M) ∈
            {y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε} →
      ∃ α : C(h.negativeSphereBundle hn P g.toRiemannianMetric ε, {y | f y ≤ c - ε}),
        (∀ x, (α x : M) = Θ x) ∧
        ∃ e : ↑(pushout (TopCat.ofHom (ContinuousMap.inclusion
              (h.negativeSphereBundle_subset_negativeDiscBundle hn P g.toRiemannianMetric ε)))
            (TopCat.ofHom α)) ≃ₕ {y | f y ≤ c + ε},
          ∀ z, (e (pushout.inr (TopCat.ofHom (ContinuousMap.inclusion
              (h.negativeSphereBundle_subset_negativeDiscBundle hn P g.toRiemannianMetric ε)))
            (TopCat.ofHom α) z) : M) = z := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set gR := g.toRiemannianMetric
  intro Θ hΘf hD ρ hρ R
  -- `M_{c-ε} ∪ Θ(D_ε)` is the adjunction space, and it lies in `M_{c+ε}` since `f ≤ c` on
  -- `Θ(D_ε)`.
  obtain ⟨α, χ, hα, -, sq⟩ := IsCriticalSubmanifold.isPushout_negativeDiscBundle
    (h := h.toIsCriticalSubmanifold) hfs.continuous (h.isCompact_negativeDiscBundle hn hfs hdim g ε)
    (Θ.contMDiffOn.continuousOn.mono hD) (Θ.toPartialEquiv.injOn.mono hD) fun x hx ↦ hΘf x (hD hx)
  have hU : {y | f y ≤ c - ε} ∪ Θ '' h.negativeDiscBundle hn P gR ε ⊆ {y | f y ≤ c + ε} := by
    rintro _ (hy | ⟨x, hx, rfl⟩)
    · exact (show f _ ≤ c - ε from hy).trans (by linarith)
    · exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle
        (h := h.toIsCriticalSubmanifold) (fun x hx ↦ hΘf x (hD hx)) hx).trans (by linarith)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_pushout_of_isPushout subset_union_left hU sq.flip ρ hρ R
  exact ⟨α, hα, e, he⟩

/-- *Crossing a Morse–Bott level between regular levels attaches the negative disc bundle.* Let
$`i : S \to M` be a nondegenerate critical submanifold of a smooth function {lean}`f` on a
Hausdorff, second-countable, finite-dimensional, boundaryless manifold, with {lean}`S` compact and
nonempty and $`f = c` along {lean}`i`, and let {lean}`g` be a smooth fibre metric on the normal
bundle of {lean}`i`. Let $`a < c < b` be such that the band $`f^{-1}[a, b]` is compact and all its
critical points lie on {lean}`i`. Write $`M_t = \{f \le t\}`.

Then there are a smooth partial diffeomorphism $`\Theta` from the total space of the normal bundle
to {lean}`M`, defined on a neighbourhood of the zero section and sending it to {lean}`i`, which puts
{lean}`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and a width $`\varepsilon > 0` with
$`a \le c - \varepsilon` and $`c + \varepsilon \le b`, such that the negative disc bundle
$`D_{\varepsilon}` relative to {lean}`g`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscBundle`) lies in the source of
$`\Theta`, and the following holds. Let $`\alpha : S_{\varepsilon} \to M_{c-\varepsilon}` be
$`\Theta` on the negative sphere bundle $`S_{\varepsilon}`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeSphereBundle`), which $`\Theta`
carries into the level $`f^{-1}(c - \varepsilon)`. There is a retraction $`r` of
$`M_{c-\varepsilon}` onto $`M_a` such that $`M_b` is homotopy equivalent to $`M_a` with
$`D_{\varepsilon}` attached along $`r \circ \alpha`, the pushout in {name}`TopCat` of the inclusion
$`S_{\varepsilon} \to D_{\varepsilon}` and of $`r \circ \alpha`, by a homotopy equivalence which is
the inclusion $`M_a \to M_b` on $`M_a`. -/
theorem exists_homotopyEquiv_pushout_negativeDiscBundle [SecondCountableTopology M]
    [J.Boundaryless] [CompactSpace S] [Nonempty S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
    (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ Θ : PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞,
      (∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ.source) ∧
      (∀ s, Θ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s) ∧
      (∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε > 0, a ≤ c - ε ∧ c + ε ≤ b ∧
        h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source ∧
        ∃ (α : C(h.negativeSphereBundle hn P g.toRiemannianMetric ε, {y | f y ≤ c - ε}))
          (r : C({y | f y ≤ c - ε}, {y | f y ≤ a})),
          (∀ x, (α x : M) = Θ x) ∧ (∀ y : {y | f y ≤ c - ε}, f y ≤ a → (r y : M) = y) ∧
          ∃ e : ↑(pushout (TopCat.ofHom (ContinuousMap.inclusion
                (h.negativeSphereBundle_subset_negativeDiscBundle hn P g.toRiemannianMetric ε)))
              (TopCat.ofHom (r.comp α))) ≃ₕ {y | f y ≤ b},
            ∀ z, (e (pushout.inr (TopCat.ofHom (ContinuousMap.inclusion
                (h.negativeSphereBundle_subset_negativeDiscBundle hn P g.toRiemannianMetric ε)))
              (TopCat.ofHom (r.comp α)) z) : M) = z := by
  have : T2Space S := i.isEmbedding.t2Space
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  set gR := g.toRiemannianMetric
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.exists_sublevel_union_negativeDiscBundle_deformation hn hfs hc hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ?_⟩
  -- A width `ε` below `ε₀` and within the band `[a, b]`.
  set ε := min (ε₀ / 2) (min (c - a) (b - c))
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min (sub_pos.2 hac) (sub_pos.2 hcb))
  have hεa : a ≤ c - ε := by
    linarith [(min_le_right (ε₀ / 2) _).trans (min_le_left (c - a) (b - c))]
  have hεb : c + ε ≤ b := by
    linarith [(min_le_right (ε₀ / 2) _).trans (min_le_right (c - a) (b - c))]
  -- Attach `D_ε` to `M_{c-ε}`, giving a space homotopy equivalent to `M_{c+ε}`.
  obtain ⟨hD, ρ, hρ, ⟨R⟩⟩ := hmain ε ⟨hε, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))
    fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (by linarith) (by linarith) hx.2⟩
  obtain ⟨α, hα, e₁, he₁⟩ :=
    h.exists_homotopyEquiv_pushout_of_deformation hn hfs hε hdim g Θ hΘf hD ρ hρ R
  -- Move the attachment across the collars `f⁻¹[a, c - ε]` and `f⁻¹[c + ε, b]`: the critical
  -- points of the band lie on `i`, on the level `c`.
  obtain ⟨r, hr, E, hE⟩ :=
    exists_homotopyEquiv_pushout_comp_sublevelRetraction_of_isCompact_preimage_Icc hfs hεa
      (by linarith) hεb hcompact fun x hx hxab ↦ by
        obtain ⟨y, rfl⟩ := hcrit ⟨hx, hxab⟩
        rw [hc y]
        exact ⟨by linarith, by linarith⟩
    (TopCat.ofHom (ContinuousMap.inclusion
      (h.negativeSphereBundle_subset_negativeDiscBundle hn P gR ε)))
    (IsEmbedding.inclusion (h.negativeSphereBundle_subset_negativeDiscBundle hn P gR ε))
    (h.hasHomotopyExtensionProperty_negativeSphereBundle hn hfs hdim g ε) (TopCat.ofHom α) e₁ he₁
  refine ⟨ε, hε, hεa, hεb, hD, α, r, hα, hr, ?_⟩
  rw [TopCat.ofHom_comp]
  exact ⟨E, hE⟩

end IsNondegenerateCriticalSubmanifold

end Attachment

section FamilyAttachment

universe u

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ι : Type u} [Finite ι]
  {E' H' P : ι → Type*} {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)]
  [∀ j, NormedSpace ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0)

/-- Across a narrow band $`f^{-1}[c - \varepsilon, c + \varepsilon]`, the output of the family
attachment theorem
{name}`TauCeti.SmoothEmbedding.exists_sublevel_union_iUnion_negativeDiscBundle_deformation` in
pushout form: $`M_{c+\varepsilon}` is homotopy equivalent to $`M_{c-\varepsilon}` with the coproduct
of the disc bundles $`D j` attached along the maps $`\Theta j`, by a homotopy equivalence which is
the inclusion on $`M_{c-\varepsilon}`. -/
private theorem exists_homotopyEquiv_pushout_sigma_of_deformation
    (h : ∀ j, (i j).IsCriticalSubmanifold f) (hf : Continuous f) {c ε : ℝ} (hε : 0 < ε)
    {g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn}
    {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M}
    (hD : ∀ j, IsCompact ((h j).negativeDiscBundle hn (P j) (g j) ε))
    (hΘc : ∀ j, ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j) ε))
    (hΘi : ∀ j, InjOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j) ε))
    (hΘ : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j) ε,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
    (hd : Pairwise (Disjoint on fun j ↦ Θ j '' (h j).negativeDiscBundle hn (P j) (g j) ε))
    (ρ : C({y | f y ≤ c + ε}, ↥({y | f y ≤ c + ε} ∩
        ({y | f y ≤ c - ε} ∪ ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j) ε))))
    (hρ : ∀ y, ρ (ContinuousMap.inclusion inter_subset_left y) = y)
    (R : ((ContinuousMap.inclusion inter_subset_left).comp ρ).HomotopyRel (ContinuousMap.id _)
      {y | (y : M) ∈ {y | f y ≤ c - ε} ∪ ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j) ε}) :
    ∃ α : ∀ j, C((h j).negativeSphereBundle hn (P j) (g j) ε, {y | f y ≤ c - ε}),
      (∀ j x, (α j x : M) = Θ j x) ∧
      ∃ e : ↑(pushout (Limits.Sigma.map fun j ↦ TopCat.ofHom (ContinuousMap.inclusion
            ((h j).negativeSphereBundle_subset_negativeDiscBundle hn (P j) (g j) ε)))
          (Limits.Sigma.desc fun j ↦ TopCat.ofHom (α j))) ≃ₕ {y | f y ≤ c + ε},
        ∀ z, (e (pushout.inr (Limits.Sigma.map fun j ↦ TopCat.ofHom (ContinuousMap.inclusion
            ((h j).negativeSphereBundle_subset_negativeDiscBundle hn (P j) (g j) ε)))
          (Limits.Sigma.desc fun j ↦ TopCat.ofHom (α j)) z) : M) = z := by
  -- `M_{c-ε} ∪ ⋃ j, Θ j (D j)` is the adjunction space, and it lies in `M_{c+ε}` since `f ≤ c` on
  -- each `Θ j (D j)`.
  obtain ⟨α, χ, hα, -, sq⟩ := isPushout_iUnion_negativeDiscBundle (h := h) hf hD hΘc hΘi hΘ
    fun j k hjk _ hx ↦ (Set.disjoint_iff.1 (hd hjk) hx).elim
  have hU : {y | f y ≤ c - ε} ∪ ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j) ε ⊆
      {y | f y ≤ c + ε} := by
    refine union_subset (fun y hy ↦ (show f y ≤ c - ε from hy).trans (by linarith))
      (iUnion_subset fun j ↦ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle (hΘ j) hx).trans
      (by linarith)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_pushout_of_isPushout subset_union_left hU sq.flip ρ hρ R
  exact ⟨α, hα, e, he⟩

variable [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]

/-- *Crossing a level of finitely many Morse–Bott submanifolds between regular levels attaches their
negative disc bundles.* Let $`i j : S j \to M`, for $`j` in a finite index type, be nondegenerate
critical submanifolds of a smooth function {lean}`f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, each modelled on its own space, with $`S j` compact and
nonempty, pairwise disjoint images and $`f = c` along each of them. Let $`g j` be a smooth fibre
metric on the normal bundle of $`i j`. Let $`a < c < b` be such that the band $`f^{-1}[a, b]` is
compact and all its critical points lie on the submanifolds. Write $`M_t = \{f \le t\}`.

Then there are smooth partial diffeomorphisms $`\Theta j` from the total spaces of the normal
bundles to {lean}`M`, each defined on a neighbourhood of the zero section and sending it to $`i j`,
which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta j (v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and a width $`\varepsilon > 0`
with $`a \le c - \varepsilon` and $`c + \varepsilon \le b`, such that each negative disc bundle
$`D j` of size $`\varepsilon` relative to $`g j` lies in the source of $`\Theta j`, the images
$`\Theta j (D j)` are pairwise disjoint, and the following holds. Let
$`\alpha j : S_{\varepsilon}(i j) \to M_{c-\varepsilon}` be $`\Theta j` on the negative sphere
bundle. There is a retraction $`r` of $`M_{c-\varepsilon}` onto $`M_a` such that $`M_b` is homotopy
equivalent to $`M_a` with the coproduct of the disc bundles $`D j` attached along
$`r \circ \alpha j`, the pushout in {name}`TopCat` of the coproduct of the inclusions
$`S_{\varepsilon}(i j) \to D j` and of $`r \circ \alpha`, by a homotopy equivalence which is the
inclusion $`M_a \to M_b` on $`M_a`.

For a single submanifold this is
{name}`IsNondegenerateCriticalSubmanifold.exists_homotopyEquiv_pushout_negativeDiscBundle`, and for
isolated nondegenerate critical points, whose disc bundles are cells of dimension the Morse index,
it is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Adjunction")}`TauCeti.IsMorse.exists_homotopyEquiv_sigmaDiskAdjunctionSpace`.
-/
theorem exists_homotopyEquiv_pushout_sigma_negativeDiscBundle [SecondCountableTopology M]
    [∀ j, (J j).Boundaryless] [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b c : ℝ} (hc : ∀ j s, f (i j s) = c) (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j, ∀ x ∈ (Θ j).source,
        f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε > 0, a ≤ c - ε ∧ c + ε ≤ b ∧
        (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        Pairwise (Disjoint on fun j ↦
          Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε) ∧
        ∃ (α : ∀ j, C((h j).negativeSphereBundle hn (P j) (g j).toRiemannianMetric ε,
            {y | f y ≤ c - ε}))
          (r : C({y | f y ≤ c - ε}, {y | f y ≤ a})),
          (∀ j x, (α j x : M) = Θ j x) ∧ (∀ y : {y | f y ≤ c - ε}, f y ≤ a → (r y : M) = y) ∧
          ∃ e : ↑(pushout (Limits.Sigma.map fun j ↦ TopCat.ofHom (ContinuousMap.inclusion
                ((h j).negativeSphereBundle_subset_negativeDiscBundle hn (P j)
                  (g j).toRiemannianMetric ε)))
              (Limits.Sigma.desc (fun j ↦ TopCat.ofHom (α j)) ≫ TopCat.ofHom r)) ≃ₕ
              {y | f y ≤ b},
            ∀ z, (e (pushout.inr (Limits.Sigma.map fun j ↦ TopCat.ofHom (ContinuousMap.inclusion
                ((h j).negativeSphereBundle_subset_negativeDiscBundle hn (P j)
                  (g j).toRiemannianMetric ε)))
              (Limits.Sigma.desc (fun j ↦ TopCat.ofHom (α j)) ≫ TopCat.ofHom r) z) : M) = z := by
  have (j : ι) : T2Space (S j) := (i j).isEmbedding.t2Space
  let : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    exists_sublevel_union_iUnion_negativeDiscBundle_deformation hn h hfs hc hd hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ?_⟩
  -- A width `ε` below `ε₀` and within the band `[a, b]`.
  set ε := min (ε₀ / 2) (min (c - a) (b - c))
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min (sub_pos.2 hac) (sub_pos.2 hcb))
  have hεa : a ≤ c - ε := by
    linarith [(min_le_right (ε₀ / 2) _).trans (min_le_left (c - a) (b - c))]
  have hεb : c + ε ≤ b := by
    linarith [(min_le_right (ε₀ / 2) _).trans (min_le_right (c - a) (b - c))]
  -- Attach the disc bundles to `M_{c-ε}`, giving a space homotopy equivalent to `M_{c+ε}`.
  obtain ⟨hsrc, hdisj, ρ, hρ, ⟨R⟩⟩ := hmain ε ⟨hε, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))
    fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (by linarith) (by linarith) hx.2⟩
  obtain ⟨α, hα, e₁, he₁⟩ := exists_homotopyEquiv_pushout_sigma_of_deformation hn
    (fun j ↦ (h j).toIsCriticalSubmanifold) hfs.continuous hε
    (fun j ↦ (h j).isCompact_negativeDiscBundle hn hfs (hdim j) (g j) ε)
    (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hsrc j))
    (fun j ↦ (Θ j).toPartialEquiv.injOn.mono (hsrc j)) (fun j x hx ↦ hΘf j x (hsrc j hx))
    hdisj ρ hρ R
  -- Move the attachment across the collars `f⁻¹[a, c - ε]` and `f⁻¹[c + ε, b]`: the critical
  -- points of the band lie on the submanifolds, on the level `c`. The coproduct of the sphere
  -- bundles is a cofibration in that of the disc bundles.
  obtain ⟨r, hr, E, hE⟩ :=
    exists_homotopyEquiv_pushout_comp_sublevelRetraction_of_isCompact_preimage_Icc hfs hεa
      (by linarith) hεb hcompact (fun x hx hxab ↦ by
        obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hcrit ⟨hx, hxab⟩)
        rw [hc j s]
        exact ⟨by linarith, by linarith⟩)
      _ (TauCeti.TopCat.isEmbedding_sigmaMap _ fun j ↦ IsEmbedding.inclusion
        ((h j).negativeSphereBundle_subset_negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
      (TauCeti.TopCat.hasHomotopyExtensionProperty_range_sigmaMap _ fun j ↦
        (h j).hasHomotopyExtensionProperty_negativeSphereBundle hn hfs (hdim j) (g j) ε)
      _ e₁ he₁
  exact ⟨ε, hε, hεa, hεb, hsrc, hdisj, α, r, hα, hr, E, hE⟩

end FamilyAttachment

end SmoothEmbedding

namespace IsMorseBottFamily

universe u

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type u} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  [∀ a, FiniteDimensional ℝ (E' a)] [∀ a, TopologicalSpace (H' a)]
  {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)} [∀ a, TopologicalSpace (S a)]
  [∀ a, ChartedSpace (H' a) (S a)] [∀ a, IsManifold (J a) ∞ (S a)]
  [∀ a, NormedAddCommGroup (P a)] [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
  {f : M → ℝ} {i : ∀ a, SmoothEmbedding (J a) I ∞ (S a) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- *Crossing a critical level of a Morse–Bott function attaches the negative disc bundles of its
critical submanifolds on that level, up to a homotopy equivalence relative to the lower sublevel.*
Let the family $`i a : S a \to M` exhibit {lean}`f` as a Morse–Bott function
({name}`TauCeti.IsMorseBottFamily`) on a compact Hausdorff second-countable boundaryless manifold,
with pieces modelled on boundaryless models, and let $`g a` be a smooth fibre metric on the normal
bundle of $`i a`. Fix $`c : \mathbb{R}`, and index the pieces on the level $`f = c` by
{lean}`{a // ∀ s, f (i a s) = c}`.

Then there are smooth partial diffeomorphisms $`\Theta a` from the total spaces of the normal
bundles of these pieces to {lean}`M`, each defined on a neighbourhood of the zero section and
sending it to $`i a`, which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta a (v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and an $`\varepsilon_0 > 0` with
the following property for $`0 < \varepsilon < \varepsilon_0`. Write $`D a` and
$`S_{\varepsilon}(a)` for the negative disc and sphere bundles of size $`\varepsilon` relative to
$`g a`, and $`X = \{f \le c - \varepsilon\} \cup \bigcup_a \Theta a (D a)`.

* $`X` is the adjunction space $`\{f \le c - \varepsilon\} \cup_{\alpha} \bigsqcup_a D a`: the
  restrictions $`\alpha a` of $`\Theta a` to the sphere bundles, with values in
  $`\{f \le c - \varepsilon\}`, and $`\chi a` to the disc bundles, with values in $`X`, form a
  pushout square in {name}`TopCat` with the inclusions $`S_{\varepsilon}(a) \subseteq D a` and
  $`\{f \le c - \varepsilon\} \subseteq X`.
* The inclusion $`e : X \to \{f \le c + \varepsilon\}` is a homotopy equivalence relative to
  $`\{f \le c - \varepsilon\}`: it has a homotopy inverse which is a retraction,
  $`e^{-1} \circ e = id`, and $`e \circ e^{-1}` is homotopic to the identity relative to
  $`\{f \le c - \varepsilon\}`.

For an isolated nondegenerate critical point the disc bundle is a cell of dimension the index, and
this is Milnor's cell attachment. -/
theorem exists_isPushout_iUnion_negativeDiscBundle_homotopyEquiv [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [∀ a, (J a).Boundaryless]
    (h : IsMorseBottFamily i f) (c : ℝ)
    (hdim : ∀ a, Module.finrank ℝ (P a) = Module.finrank ℝ E - Module.finrank ℝ (E' a))
    (g : letI : ∀ a, FiberBundle (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
        fun a ↦ (i a).normalSpaceFiberBundle hn (hdim a)
      letI : ∀ a, VectorBundle ℝ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
        fun a ↦ (i a).normalSpaceVectorBundle hn (hdim a)
      ∀ a, ContMDiffRiemannianMetric (J a) ∞ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn) :
    letI : ∀ a, FiberBundle (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
      fun a ↦ (i a).normalSpaceFiberBundle hn (hdim a)
    letI : ∀ a, VectorBundle ℝ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
      fun a ↦ (i a).normalSpaceVectorBundle hn (hdim a)
    ∃ Θ : ∀ a : {a // ∀ s, f (i a s) = c}, PartialDiffeomorph ((J a).prod 𝓘(ℝ, P a)) I
        (TotalSpace (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn) M ∞,
      (∀ (a : {a // ∀ s, f (i a s) = c}) s,
        zeroSection (P a) (fun s ↦ (i a).isImmersion.NormalSpace s hn) s ∈ (Θ a).source) ∧
      (∀ (a : {a // ∀ s, f (i a s) = c}) s,
        Θ a (zeroSection (P a) (fun s ↦ (i a).isImmersion.NormalSpace s hn) s) = i a s) ∧
      (∀ a : {a // ∀ s, f (i a s) = c}, ∀ x ∈ (Θ a).source, f (Θ a x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold a).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∃ (α : ∀ a : {a // ∀ s, f (i a s) = c},
            C((h.isNondegenerateCriticalSubmanifold a).negativeSphereBundle hn (P a)
              (g a).toRiemannianMetric ε, {y | f y ≤ c - ε}))
          (χ : ∀ a : {a // ∀ s, f (i a s) = c},
            C((h.isNondegenerateCriticalSubmanifold a).negativeDiscBundle hn (P a)
              (g a).toRiemannianMetric ε,
              ({y | f y ≤ c - ε} ∪ ⋃ a : {a // ∀ s, f (i a s) = c},
                Θ a '' (h.isNondegenerateCriticalSubmanifold a).negativeDiscBundle hn (P a)
                  (g a).toRiemannianMetric ε : Set M))),
          (∀ a x, (α a x : M) = Θ a x) ∧ (∀ a x, (χ a x : M) = Θ a x) ∧
          IsPushout (Limits.Sigma.desc fun a ↦ TopCat.ofHom (α a))
            (Limits.Sigma.map fun a ↦ TopCat.ofHom <| ContinuousMap.inclusion <|
            (h.isNondegenerateCriticalSubmanifold a).negativeSphereBundle_subset_negativeDiscBundle
              hn (P a) (g a).toRiemannianMetric ε)
            (TopCat.ofHom (ContinuousMap.inclusion subset_union_left))
            (Limits.Sigma.desc fun a ↦ TopCat.ofHom (χ a)) ∧
          ∃ e : ↥({y | f y ≤ c - ε} ∪ ⋃ a : {a // ∀ s, f (i a s) = c},
                Θ a '' (h.isNondegenerateCriticalSubmanifold a).negativeDiscBundle hn (P a)
                  (g a).toRiemannianMetric ε) ≃ₕ {y | f y ≤ c + ε},
            (∀ x, (e x : M) = x) ∧ (∀ x, e.invFun (e x) = x) ∧
            (e.toFun.comp e.invFun).HomotopicRel (ContinuousMap.id _)
              {y | f y ≤ c - ε} := by
  let : ∀ a, FiberBundle (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    fun a ↦ (i a).normalSpaceFiberBundle hn (hdim a)
  let : ∀ a, VectorBundle ℝ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    fun a ↦ (i a).normalSpaceVectorBundle hn (hdim a)
  have := h.finite
  have (a : ι) : T2Space (S a) := (i a).isEmbedding.t2Space
  have (a : ι) : CompactSpace (S a) :=
    (Topology.IsClosedEmbedding.mk (i a).isEmbedding (h.isClosed_range a)).compactSpace
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.exists_sublevel_union_iUnion_negativeDiscBundle_deformation hn c hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hsrc, hdisj, r, hr, ⟨G⟩⟩ := hmain ε hε
  set D := fun a : {a // ∀ s, f (i a s) = c} ↦
    (h.isNondegenerateCriticalSubmanifold a).negativeDiscBundle hn (P a) (g a).toRiemannianMetric ε
  obtain ⟨α, χ, hα, hχ, hP⟩ := SmoothEmbedding.isPushout_iUnion_negativeDiscBundle
    (ι := {a // ∀ s, f (i a s) = c}) (S := fun a ↦ S a) (P := fun a ↦ P a) (J := fun a ↦ J a)
    (i := fun a ↦ i a) (Θ := fun a ↦ Θ a) (c := c)
    (h := fun a ↦ (h.isNondegenerateCriticalSubmanifold a).toIsCriticalSubmanifold)
    h.contMDiff.continuous
    (fun a ↦ (h.isNondegenerateCriticalSubmanifold a).isCompact_negativeDiscBundle hn h.contMDiff
      (hdim a) (g a) ε)
    (fun a ↦ (Θ a).contMDiffOn.continuousOn.mono (hsrc a)) (fun a ↦ (Θ a).injOn.mono (hsrc a))
    (fun a x hx ↦ hΘf a x (hsrc a hx))
    (fun a b hab _ hx ↦ (Set.disjoint_iff.1 (hdisj hab) hx).elim)
  refine ⟨α, χ, hα, hχ, hP, ?_⟩
  -- The lower sublevel and the discs lie in `{f ≤ c + ε}`, since `f ≤ c` on the discs.
  have hX : {y | f y ≤ c - ε} ∪ ⋃ a, Θ a '' D a ⊆ {y | f y ≤ c + ε} := by
    refine union_subset (fun y hy ↦ ?_) (iUnion_subset fun a ↦ ?_)
    · simp only [mem_ofPred_eq] at hy ⊢
      linarith [hε.1]
    · rintro _ ⟨x, hx, rfl⟩
      exact (SmoothEmbedding.IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle
        (fun x hx ↦ hΘf a x (hsrc a hx)) hx).trans (by linarith [hε.1])
  -- The retraction `r`, read as a map onto `X`, is a left inverse of the inclusion of `X`. Both
  -- `ContinuousMap.inclusion hX x` and `ContinuousMap.inclusion inter_subset_left ⟨x, _⟩` are the
  -- point `x` of `M` with a membership proof, so `hr` applies to `x` as it stands.
  set ρ := (ContinuousMap.inclusion inter_subset_right).comp r
  have hρ (x) : ρ (ContinuousMap.inclusion hX x) = x :=
    Subtype.ext (congrArg Subtype.val (hr ⟨x.val, hX x.property, x.property⟩) :)
  have hρ' : (ContinuousMap.inclusion hX).comp ρ =
      (ContinuousMap.inclusion inter_subset_left).comp r :=
    ContinuousMap.ext fun _ ↦ rfl
  set e := ContinuousMap.HomotopyEquiv.ofDeformationRetraction (.inclusion hX) ρ hρ
    ⟨G.toHomotopy.cast hρ'.symm rfl⟩
  have he₁ (x) : (e x : M) = x :=
    congrArg Subtype.val (ContinuousMap.HomotopyEquiv.ofDeformationRetraction_apply _ _ _ _ x)
  have he : e.toFun = ContinuousMap.inclusion hX :=
    ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun ..
  have he' : e.invFun = ρ := ContinuousMap.HomotopyEquiv.ofDeformationRetraction_invFun ..
  refine ⟨e, he₁, fun x ↦ ?_, ?_⟩
  · simpa only [← he, ← he'] using hρ x
  · rw [he, he', hρ']; exact ContinuousMap.HomotopicRel.mono ⟨G⟩ fun y hy ↦ Or.inl hy

/-- *Crossing a critical level of a Morse–Bott function between regular levels attaches the negative
disc bundles of its critical submanifolds on that level.* Let the family $`i k : S k \to M` exhibit
{lean}`f` as a Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff
second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models, and let $`g k` be a smooth fibre metric on the normal bundle of $`i k`. Let
$`a < c < b` be such that the band $`f^{-1}[a, b]` is compact and {lean}`c` is its only critical
value, and index the pieces on the level $`f = c` by {lean}`{k // ∀ s, f (i k s) = c}`; they lie in
the band, so they are finitely many and compact. Write $`M_t = \{f \le t\}`.

Then there are smooth partial diffeomorphisms $`\Theta k` from the total spaces of the normal
bundles of these pieces to {lean}`M`, each defined on a neighbourhood of the zero section and
sending it to $`i k`, which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta k (v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and a width $`\varepsilon > 0`
with $`a \le c - \varepsilon` and $`c + \varepsilon \le b`, such that each negative disc bundle
$`D k` of size $`\varepsilon` relative to $`g k` lies in the source of $`\Theta k`, the images
$`\Theta k (D k)` are pairwise disjoint, and the following holds. Let
$`\alpha k : S_{\varepsilon}(i k) \to M_{c-\varepsilon}` be $`\Theta k` on the negative sphere
bundle. There is a retraction $`r` of $`M_{c-\varepsilon}` onto $`M_a` such that $`M_b` is homotopy
equivalent to $`M_a` with the coproduct of the disc bundles $`D k` attached along
$`r \circ \alpha k`, by a homotopy equivalence which is the inclusion $`M_a \to M_b` on $`M_a`. This
is the step by which the sublevels of a Morse–Bott function are built from one regular level to the
next. -/
theorem exists_homotopyEquiv_pushout_sigma_negativeDiscBundle [T2Space M]
    [SecondCountableTopology M] [∀ k, (J k).Boundaryless] (h : IsMorseBottFamily i f)
    {a b c : ℝ} (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hdim : ∀ k, Module.finrank ℝ (P k) = Module.finrank ℝ E - Module.finrank ℝ (E' k))
    (g : letI : ∀ k, FiberBundle (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn :=
        fun k ↦ (i k).normalSpaceFiberBundle hn (hdim k)
      letI : ∀ k, VectorBundle ℝ (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn :=
        fun k ↦ (i k).normalSpaceVectorBundle hn (hdim k)
      ∀ k, ContMDiffRiemannianMetric (J k) ∞ (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn) :
    letI : ∀ k, FiberBundle (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn :=
      fun k ↦ (i k).normalSpaceFiberBundle hn (hdim k)
    letI : ∀ k, VectorBundle ℝ (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn :=
      fun k ↦ (i k).normalSpaceVectorBundle hn (hdim k)
    ∃ Θ : ∀ k : {k // ∀ s, f (i k s) = c}, PartialDiffeomorph ((J k).prod 𝓘(ℝ, P k)) I
        (TotalSpace (P k) fun s ↦ (i k).isImmersion.NormalSpace s hn) M ∞,
      (∀ (k : {k // ∀ s, f (i k s) = c}) s,
        zeroSection (P k) (fun s ↦ (i k).isImmersion.NormalSpace s hn) s ∈ (Θ k).source) ∧
      (∀ (k : {k // ∀ s, f (i k s) = c}) s,
        Θ k (zeroSection (P k) (fun s ↦ (i k).isImmersion.NormalSpace s hn) s) = i k s) ∧
      (∀ k : {k // ∀ s, f (i k s) = c}, ∀ x ∈ (Θ k).source, f (Θ k x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold k).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε > 0, a ≤ c - ε ∧ c + ε ≤ b ∧
        (∀ k : {k // ∀ s, f (i k s) = c},
          (h.isNondegenerateCriticalSubmanifold k).negativeDiscBundle hn (P k)
            (g k).toRiemannianMetric ε ⊆ (Θ k).source) ∧
        Pairwise (Disjoint on fun k : {k // ∀ s, f (i k s) = c} ↦
          Θ k '' (h.isNondegenerateCriticalSubmanifold k).negativeDiscBundle hn (P k)
            (g k).toRiemannianMetric ε) ∧
        ∃ (α : ∀ k : {k // ∀ s, f (i k s) = c},
            C((h.isNondegenerateCriticalSubmanifold k).negativeSphereBundle hn (P k)
              (g k).toRiemannianMetric ε, {y | f y ≤ c - ε}))
          (r : C({y | f y ≤ c - ε}, {y | f y ≤ a})),
          (∀ k x, (α k x : M) = Θ k x) ∧ (∀ y : {y | f y ≤ c - ε}, f y ≤ a → (r y : M) = y) ∧
          ∃ e : ↑(pushout (Limits.Sigma.map fun k : {k // ∀ s, f (i k s) = c} ↦ TopCat.ofHom
                (ContinuousMap.inclusion ((h.isNondegenerateCriticalSubmanifold k)
                  |>.negativeSphereBundle_subset_negativeDiscBundle hn (P k)
                    (g k).toRiemannianMetric ε)))
              (Limits.Sigma.desc (fun k : {k // ∀ s, f (i k s) = c} ↦ TopCat.ofHom (α k)) ≫
                TopCat.ofHom r)) ≃ₕ
              {y | f y ≤ b},
            ∀ z, (e (pushout.inr (Limits.Sigma.map fun k : {k // ∀ s, f (i k s) = c} ↦ TopCat.ofHom
                (ContinuousMap.inclusion ((h.isNondegenerateCriticalSubmanifold k)
                  |>.negativeSphereBundle_subset_negativeDiscBundle hn (P k)
                    (g k).toRiemannianMetric ε)))
              (Limits.Sigma.desc (fun k : {k // ∀ s, f (i k s) = c} ↦ TopCat.ofHom (α k)) ≫
                TopCat.ofHom r) z) : M) = z := by
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact.
  have (k : ι) : Nonempty (S k) := h.nonempty k
  have := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
  have (k : {k // ∀ s, f (i k s) = c}) : CompactSpace (S k) :=
    h.compactSpace_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ k.property
  exact SmoothEmbedding.exists_homotopyEquiv_pushout_sigma_negativeDiscBundle
    (ι := {k // ∀ s, f (i k s) = c}) (S := fun k ↦ S k) (P := fun k ↦ P k) (J := fun k ↦ J k)
    (i := fun k ↦ i k) hn (fun k ↦ h.isNondegenerateCriticalSubmanifold k) h.contMDiff
    (fun k ↦ k.property) (fun k l hkl ↦ h.pairwise_disjoint_range fun he ↦ hkl (Subtype.ext he))
    hac hcb hcompact (fun x hx ↦ h.mem_iUnion_range_of_apply_eq hn hx.1 (hcrit x hx.1 hx.2))
    (fun k ↦ hdim k) (fun k ↦ g k)

end IsMorseBottFamily

end TauCeti
