/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Groupoid.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit, pair, and one-object smooth and Lie groupoids

The native topological groupoids {forward_lean (ns := CategoryTheory)}`Discrete N`,
{forward_lean (ns := CategoryTheory)}`Codiscrete M`, and
{forward_lean (ns := CategoryTheory)}`SingleObj G` from
{module}`TauCeti.Topology.CategoryTheory.Groupoid.Examples` inherit canonical $`C^n` manifold
structures on objects and total arrows by pulling charts back along their object and arrow
homeomorphisms via {name}`Homeomorph.pullbackChartedSpace`, and over $`\mathbb{R}` each becomes a
{name}`TauCeti.IsLieGroupoid`:

* the *unit groupoid* {forward_lean (ns := CategoryTheory)}`Discrete N` of a $`C^n` manifold $`N`
  has object and arrow manifolds $`C^n` diffeomorphic to $`N`
  ({forward}`TauCeti.UnitGroupoid.objectDiffeomorph`,
  {forward}`TauCeti.UnitGroupoid.arrowDiffeomorph`), making source and target global (hence local)
  $`C^n` diffeomorphisms ({forward}`TauCeti.UnitGroupoid.sourceDiffeomorph`,
  {forward}`TauCeti.UnitGroupoid.isLocalDiffeomorph_source`,
  {forward}`TauCeti.UnitGroupoid.isLocalDiffeomorph_target`). When $`N` is a Hausdorff
  second-countable real smooth manifold, {forward_lean (ns := CategoryTheory)}`Discrete N` is a Lie
  groupoid ({forward}`TauCeti.UnitGroupoid.isLieGroupoid`);
* the *pair groupoid* {forward_lean (ns := CategoryTheory)}`Codiscrete M` of a $`C^n` manifold $`M`
  has object manifold $`C^n` diffeomorphic to $`M` and arrow manifold $`C^n` diffeomorphic to
  $`M \times M` in $`(\operatorname{target}, \operatorname{source})` coordinates, yielding a Lie
  groupoid ({forward}`TauCeti.PairGroupoid.isLieGroupoid`) on any Hausdorff second-countable real
  smooth manifold $`M`;
* the *one-object groupoid* {forward_lean (ns := CategoryTheory)}`SingleObj G` of a $`C^n` manifold
  $`G` has singleton object manifold modelled on the trivial model with corners
  $`\mathcal{I}(\Bbbk, \operatorname{Unit})` and arrow manifold $`C^n` diffeomorphic to $`G`,
  yielding a Lie groupoid ({forward}`TauCeti.OneObjectGroupoid.isLieGroupoid`) for every
  second-countable real Lie group $`G` (no separate Hausdorffness hypothesis on $`G` is needed, as
  every real Lie group is Hausdorff).

## Main declarations

* {forward}`TauCeti.UnitGroupoid.instChartedSpaceObjects`,
  {forward}`TauCeti.UnitGroupoid.instIsManifoldObjects`,
  {forward}`TauCeti.UnitGroupoid.objectDiffeomorph`: $`C^n` manifold structure on
  {forward_lean (ns := CategoryTheory)}`Discrete N` and a $`C^n` diffeomorphism (with respect to
  $`I`) from {name}`CategoryTheory.Discrete` $`N` to $`N`.
* {forward}`TauCeti.UnitGroupoid.instChartedSpaceArrows`,
  {forward}`TauCeti.UnitGroupoid.instIsManifoldArrows`,
  {forward}`TauCeti.UnitGroupoid.arrowDiffeomorph`: $`C^n` manifold structure on
  {forward_lean (ns := CategoryTheory)}`Quiver.Total (Discrete N)` and a $`C^n` diffeomorphism (with
  respect to $`I`) from {name}`Quiver.Total` of {name}`CategoryTheory.Discrete` $`N` to $`N`.
* {forward}`TauCeti.UnitGroupoid.sourceDiffeomorph`,
  {forward}`TauCeti.UnitGroupoid.isLocalDiffeomorph_source`,
  {forward}`TauCeti.UnitGroupoid.isLocalDiffeomorph_target`,
  {forward}`TauCeti.UnitGroupoid.isLieGroupoid`: source diffeomorphism, local diffeomorphisms, and
  Lie groupoid instance on {forward_lean (ns := CategoryTheory)}`Discrete N`.
* {forward}`TauCeti.PairGroupoid.instChartedSpaceObjects`,
  {forward}`TauCeti.PairGroupoid.instChartedSpaceArrows`,
  {forward}`TauCeti.PairGroupoid.objectDiffeomorph`,
  {forward}`TauCeti.PairGroupoid.arrowDiffeomorph`, {forward}`TauCeti.PairGroupoid.isLieGroupoid`:
  smooth structure and Lie groupoid instance on {forward_lean (ns := CategoryTheory)}`Codiscrete M`.
* {forward}`TauCeti.OneObjectGroupoid.instChartedSpaceObjects`,
  {forward}`TauCeti.OneObjectGroupoid.instChartedSpaceArrows`,
  {forward}`TauCeti.OneObjectGroupoid.arrowDiffeomorph`,
  {forward}`TauCeti.OneObjectGroupoid.isLieGroupoid`: smooth structure and Lie groupoid instance on
  {forward_lean (ns := CategoryTheory)}`SingleObj G`.

## References

* K. C. H. Mackenzie, _General Theory of Lie Groupoids and Lie Algebroids_, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Examples 1.1.9–1.1.11.
* I. Moerdijk and J. Mrčun, _Introduction to Foliations and Lie Groupoids_, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.1, Examples 5.1(1)–(3).
-/

public section

open CategoryTheory Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The unit smooth and Lie groupoid {forward_lean}`Discrete N` -/

namespace UnitGroupoid

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Objects of {lean}`Discrete N` carry the charted-space structure pulled back from {lean}`N`. -/
instance instChartedSpaceObjects : ChartedSpace H (Discrete N) :=
  (objectHomeomorph N).pullbackChartedSpace

/-- Objects of {lean}`Discrete N` form a $`C^n` manifold whenever {lean}`N` does. -/
instance instIsManifoldObjects (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n N] :
    IsManifold I n (Discrete N) :=
  (objectHomeomorph N).pullback_isManifold I n

/-- Forgetting the categorical wrapper on {lean}`Discrete N` as a $`C^n` diffeomorphism. -/
def objectDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] : Discrete N ≃ₘ^n⟮I, I⟯ N :=
  (objectHomeomorph N).pullbackDiffeomorph I n

@[simp]
theorem objectDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (x : Discrete N) :
    objectDiffeomorph I n N x = x.as := by simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (x : N) :
    (objectDiffeomorph I n N).symm x = Discrete.mk x := by simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    (objectDiffeomorph I n N).toHomeomorph = objectHomeomorph N := by simp [objectDiffeomorph]

/-- Total arrows of {lean}`Discrete N` carry the charted-space structure pulled back from {lean}`N`
along {name}`arrowHomeomorph`. -/
instance instChartedSpaceArrows : ChartedSpace H (Quiver.Total (Discrete N)) :=
  (arrowHomeomorph N).pullbackChartedSpace

/-- Total arrows of {lean}`Discrete N` form a $`C^n` manifold whenever {lean}`N` does. -/
instance instIsManifoldArrows (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n N] :
    IsManifold I n (Quiver.Total (Discrete N)) :=
  (arrowHomeomorph N).pullback_isManifold I n

/-- The total-arrow space of {lean}`Discrete N` is $`C^n` diffeomorphic to {lean}`N`. -/
def arrowDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] : Quiver.Total (Discrete N) ≃ₘ^n⟮I, I⟯ N :=
  (arrowHomeomorph N).pullbackDiffeomorph I n

@[simp]
theorem arrowDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (a : Quiver.Total (Discrete N)) : arrowDiffeomorph I n N a = a.left.as := by
  simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (x : N) :
    (arrowDiffeomorph I n N).symm x = ⟨⟨x⟩, ⟨x⟩, 𝟙 _⟩ := by simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    (arrowDiffeomorph I n N).toHomeomorph = arrowHomeomorph N := by simp [arrowDiffeomorph]

/-- The source map of {lean}`Discrete N` as a global $`C^n` diffeomorphism. -/
def sourceDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] :
    Quiver.Total (Discrete N) ≃ₘ^n⟮I, I⟯ Discrete N :=
  (arrowDiffeomorph I n N).trans (objectDiffeomorph I n N).symm

@[simp]
theorem coe_sourceDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    ⇑(sourceDiffeomorph I n N) = (Quiver.Total.left : Quiver.Total (Discrete N) → Discrete N) :=
  funext fun _ ↦ by simp [sourceDiffeomorph]

@[simp]
theorem coe_sourceDiffeomorph_symm (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    ⇑(sourceDiffeomorph I n N).symm =
      fun x : Discrete N ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Discrete N)) :=
  funext fun _ ↦ (sourceDiffeomorph I n N).injective (by simp)

/-- The source map of {lean}`Discrete N` is a $`C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_source {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} :
    IsLocalDiffeomorph I I n (Quiver.Total.left : Quiver.Total (Discrete N) → Discrete N) :=
  coe_sourceDiffeomorph I n (N := N) ▸ (sourceDiffeomorph I n N).isLocalDiffeomorph

/-- The target map of {lean}`Discrete N` is a $`C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_target {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} :
    IsLocalDiffeomorph I I n (Quiver.Total.right : Quiver.Total (Discrete N) → Discrete N) :=
  target_eq_source N ▸ isLocalDiffeomorph_source

end Smooth

section LieGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_inverse_aux :
    ContMDiff I I ∞ (fun a : Quiver.Total (Discrete M) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (Discrete M))) := by
  rw [← (arrowDiffeomorph I ∞ M).contMDiff_diffeomorph_comp_iff le_rfl]
  exact (arrowDiffeomorph I ∞ M).contMDiff.congr fun a ↦ by simp

variable [IsManifold I ∞ M]

private theorem isSubmersion_source_aux :
    Manifold.IsSubmersion I I ∞ (Quiver.Total.left : Quiver.Total (Discrete M) → Discrete M) := by
  simpa using (sourceDiffeomorph I ∞ M).isLocalDiffeomorph.comp_isSubmersion
    (Manifold.IsSubmersion.id (I := I) (n := ∞) (M := Quiver.Total (Discrete M)))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]

/-- The unit groupoid on a Hausdorff second-countable smooth manifold is a Lie groupoid. -/
instance isLieGroupoid : IsLieGroupoid I I (Discrete M) where
  isSubmersion_source := isSubmersion_source_aux I M
  contMDiff_unit :=
    ((arrowDiffeomorph I ∞ M).symm.contMDiff.comp
      (objectDiffeomorph I ∞ M).contMDiff).congr fun x ↦ by simp
  contMDiff_inverse := contMDiff_inverse_aux I M
  -- An arrow of the unit groupoid is determined by its source, so composition is the first
  -- projection.
  contMDiff_comp := contMDiff_composablePairs_comp_of_eq (isSubmersion_source_aux I M)
    (contMDiff_inverse_aux I M) contMDiff_fst fun p ↦ (arrowHomeomorph M).injective (by simp)

end LieGroupoid

end UnitGroupoid

/-! ### The pair smooth and Lie groupoid {forward_lean}`Codiscrete M` -/

namespace PairGroupoid

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The object manifold of the pair groupoid pulls back the charts of {lean}`M` along
{name}`PairGroupoid.objectHomeomorph`. -/
instance instChartedSpaceObjects : ChartedSpace H (Codiscrete M) :=
  (objectHomeomorph M).pullbackChartedSpace

/-- Objects of {lean}`Codiscrete M` form a $`C^n` manifold whenever {lean}`M` does. -/
instance instIsManifoldObjects (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n M] :
    IsManifold I n (Codiscrete M) :=
  (objectHomeomorph M).pullback_isManifold I n

/-- The objects of {lean}`Codiscrete M` are $`C^n` diffeomorphic to {lean}`M`. -/
def objectDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : Codiscrete M ≃ₘ^n⟮I, I⟯ M :=
  (objectHomeomorph M).pullbackDiffeomorph I n

@[simp]
theorem objectDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (x : Codiscrete M) :
    objectDiffeomorph I n M x = x.as := by
  simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (x : M) :
    (objectDiffeomorph I n M).symm x = Codiscrete.mk x := by
  simp [objectDiffeomorph]

@[simp]
theorem objectDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    (objectDiffeomorph I n M).toHomeomorph = objectHomeomorph M := by
  simp [objectDiffeomorph]

/-- The arrow manifold of the pair groupoid pulls back the product charts of $`M \times M` in
$`(\operatorname{target}, \operatorname{source})` coordinates along
{name}`PairGroupoid.arrowHomeomorph`. -/
instance instChartedSpaceArrows : ChartedSpace (ModelProd H H) (Quiver.Total (Codiscrete M)) :=
  (arrowHomeomorph M).pullbackChartedSpace

/-- Total arrows of {lean}`Codiscrete M` form a $`C^n` manifold whenever {lean}`M` does. -/
instance instIsManifoldArrows (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n M] :
    IsManifold (I.prod I) n (Quiver.Total (Codiscrete M)) :=
  (arrowHomeomorph M).pullback_isManifold (I.prod I) n

/-- The total arrows of {lean}`Codiscrete M` are $`C^n` diffeomorphic to $`M \times M` in
$`(\operatorname{target}, \operatorname{source})` coordinates. -/
def arrowDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Quiver.Total (Codiscrete M) ≃ₘ^n⟮I.prod I, I.prod I⟯ (M × M) :=
  (arrowHomeomorph M).pullbackDiffeomorph (I.prod I) n

@[simp]
theorem arrowDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (a : Quiver.Total (Codiscrete M)) :
    arrowDiffeomorph I n M a = (a.right.as, a.left.as) := by
  simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (p : M × M) :
    (arrowDiffeomorph I n M).symm p = ⟨⟨p.2⟩, ⟨p.1⟩, default⟩ := by
  simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    (arrowDiffeomorph I n M).toHomeomorph = arrowHomeomorph M := by
  simp [arrowDiffeomorph]

end Smooth

section LieGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_inverse_aux :
    ContMDiff (I.prod I) (I.prod I) ∞ (fun a : Quiver.Total (Codiscrete M) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (Codiscrete M))) := by
  rw [← (arrowDiffeomorph I ∞ M).contMDiff_diffeomorph_comp_iff le_rfl]
  exact ((contMDiff_snd.comp (arrowDiffeomorph I ∞ M).contMDiff).prodMk
    (contMDiff_fst.comp (arrowDiffeomorph I ∞ M).contMDiff)).congr fun a ↦ by simp

variable [IsManifold I ∞ M]

private theorem isSubmersion_source_aux :
    Manifold.IsSubmersion (I.prod I) I ∞
      (Quiver.Total.left : Quiver.Total (Codiscrete M) → Codiscrete M) := by
  have h : (Quiver.Total.left : Quiver.Total (Codiscrete M) → Codiscrete M) =
      (objectDiffeomorph I ∞ M).symm ∘ (Prod.fst ∘
        ((arrowDiffeomorph I ∞ M).trans (Diffeomorph.prodComm I I M M ∞))) := by
    funext a
    simp
  rw [h]
  exact (objectDiffeomorph I ∞ M).symm.isLocalDiffeomorph.comp_isSubmersion
    (((arrowDiffeomorph I ∞ M).trans (Diffeomorph.prodComm I I M M ∞)).isLocalDiffeomorph
      |>.isSubmersion_comp Manifold.isSubmersion_fst)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]

/-- The pair groupoid on a Hausdorff second-countable smooth manifold is a Lie groupoid. -/
instance isLieGroupoid : IsLieGroupoid I (I.prod I) (Codiscrete M) where
  isSubmersion_source := isSubmersion_source_aux I M
  contMDiff_unit := by
    rw [← (arrowDiffeomorph I ∞ M).contMDiff_diffeomorph_comp_iff le_rfl]
    exact ((objectDiffeomorph I ∞ M).contMDiff.prodMk
      (objectDiffeomorph I ∞ M).contMDiff).congr fun x ↦ by simp
  contMDiff_inverse := contMDiff_inverse_aux I M
  -- The composite of `x → y` and `y → z` is the arrow with coordinates `(z, x)`.
  contMDiff_comp := by
    have ha := (arrowDiffeomorph I ∞ M).contMDiff
    exact contMDiff_composablePairs_comp_of_eq (isSubmersion_source_aux I M)
      (contMDiff_inverse_aux I M)
      ((arrowDiffeomorph I ∞ M).symm.contMDiff.comp
        ((ha.comp contMDiff_snd).fst.prodMk (ha.comp contMDiff_fst).snd))
      fun p ↦ (arrowHomeomorph M).injective (by simp)

end LieGroupoid

end PairGroupoid

/-! ### The one-object smooth and Lie groupoid {forward_lean}`SingleObj G` -/

namespace OneObjectGroupoid

/-- The singleton object space {lean}`SingleObj G` carries the canonical zero-dimensional
charted-space structure of {name}`Unit`. -/
instance instChartedSpaceObjects {G : Type*} :
    ChartedSpace Unit (SingleObj G) :=
  inferInstanceAs (ChartedSpace Unit Unit)

/-- The singleton object space {lean}`SingleObj G` is a $`C^n` manifold modelled on
{lean}`𝓘(𝕜, Unit)`. -/
instance instIsManifoldObjects (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ∞ω)
    {G : Type*} : IsManifold 𝓘(𝕜, Unit) n (SingleObj G) :=
  inferInstanceAs (IsManifold 𝓘(𝕜, Unit) n Unit)

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

/-- The arrow manifold of {lean}`SingleObj G` pulls back the charts of {lean}`G` along
{name}`OneObjectGroupoid.arrowHomeomorph`. -/
instance instChartedSpaceArrows : ChartedSpace H (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).pullbackChartedSpace

/-- Total arrows of {lean}`SingleObj G` form a $`C^n` manifold whenever {lean}`G` does. -/
instance instIsManifoldArrows (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n G] :
    IsManifold I n (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).pullback_isManifold I n

/-- The total arrows of {lean}`SingleObj G` are $`C^n` diffeomorphic to {lean}`G`. -/
def arrowDiffeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] :
    Quiver.Total (SingleObj G) ≃ₘ^n⟮I, I⟯ G :=
  (arrowHomeomorph G).pullbackDiffeomorph I n

@[simp]
theorem arrowDiffeomorph_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (a : Quiver.Total (SingleObj G)) :
    arrowDiffeomorph I n G a = a.hom := by
  simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (g : G) :
    (arrowDiffeomorph I n G).symm g = ⟨SingleObj.star G, SingleObj.star G, g⟩ := by
  simp [arrowDiffeomorph]

@[simp]
theorem arrowDiffeomorph_toHomeomorph (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) :
    (arrowDiffeomorph I n G).toHomeomorph = arrowHomeomorph G := by
  simp [arrowDiffeomorph]

end Smooth

section LieGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G]

private theorem isSubmersion_source_aux [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ G] :
    Manifold.IsSubmersion I 𝓘(ℝ, Unit) ∞
      (Quiver.Total.left : Quiver.Total (SingleObj G) → SingleObj G) := by
  have hs : ContMDiff I 𝓘(ℝ, Unit) ∞
      (Quiver.Total.left : Quiver.Total (SingleObj G) → SingleObj G) :=
    contMDiff_const.congr fun _ ↦ Subsingleton.elim _ (SingleObj.star G)
  exact (hs.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun _ v ↦
    ⟨0, Subsingleton.elim (α := Unit) _ v⟩).isSubmersion

variable [Group G] [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem contMDiff_inverse_aux :
    ContMDiff I I ∞ (fun a : Quiver.Total (SingleObj G) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (SingleObj G))) := by
  rw [← (arrowDiffeomorph I ∞ G).contMDiff_diffeomorph_comp_iff le_rfl]
  exact (arrowDiffeomorph I ∞ G).contMDiff.inv.congr fun a ↦ by simp [SingleObj.inv_as_inv]

variable [SecondCountableTopology G]

/-- Every second-countable real Lie group {lean}`G` defines a one-object Lie groupoid
{lean}`SingleObj G`. -/
instance isLieGroupoid : IsLieGroupoid 𝓘(ℝ, Unit) I (SingleObj G) where
  t2Space_objects := inferInstanceAs (T2Space Unit)
  isSubmersion_source := isSubmersion_source_aux I G
  contMDiff_unit :=
    contMDiff_const.congr fun x ↦ by
      cases Subsingleton.elim x (SingleObj.star G)
      rfl
  contMDiff_inverse := contMDiff_inverse_aux I G
  contMDiff_comp := by
    let := transverseFiberProductChartedSpace
      (f := (Quiver.Total.right : Quiver.Total (SingleObj G) → SingleObj G))
      (g := (Quiver.Total.left : Quiver.Total (SingleObj G) → SingleObj G)) (n := ∞) (by simp)
      ((isSubmersion_source_aux I G).contMDiff.comp (contMDiff_inverse_aux I G))
      (isSubmersion_source_aux I G).contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right (by simp) (isSubmersion_source_aux I G) p)
    have hemb := isSmoothEmbedding_coe_transverseFiberProduct
      (f := (Quiver.Total.right : Quiver.Total (SingleObj G) → SingleObj G))
      (g := (Quiver.Total.left : Quiver.Total (SingleObj G) → SingleObj G)) (n := ∞) (by simp)
      ((isSubmersion_source_aux I G).contMDiff.comp (contMDiff_inverse_aux I G))
      (isSubmersion_source_aux I G).contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right (by simp) (isSubmersion_source_aux I G) p)
    rw [← (arrowDiffeomorph I ∞ G).contMDiff_diffeomorph_comp_iff le_rfl]
    refine (((arrowDiffeomorph I ∞ G).contMDiff.comp (contMDiff_snd.comp hemb.contMDiff)).mul
      ((arrowDiffeomorph I ∞ G).contMDiff.comp (contMDiff_fst.comp hemb.contMDiff))).congr
      fun p ↦ ?_
    simpa only [Function.comp_apply, Pi.mul_apply, arrowDiffeomorph_apply,
      arrowHomeomorph_apply] using arrowHomeomorph_comp G p.val.1 p.val.2 p.property
  t2Space_sourceFiber _ := by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have := I.t1Space G
    exact inferInstance

end LieGroupoid

end OneObjectGroupoid

end TauCeti
