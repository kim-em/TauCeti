/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Prescribed
import TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Jet
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Seam-compatible families with prescribed values on closed parameter faces

Let $`\varphi` be a symplectomorphism of a finite-dimensional manifold $`(M, \sigma)`, let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its mapping torus
and let $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the form
$`\Omega = ds \land dt + \sigma_v`. A block almost complex structure on $`X_{\varphi}` descends from
a _vertical family_ $`K_{(s,t),x}` of $`\sigma`-compatible structures on $`T_x M`, smooth in
$`((s, t), x)`, periodic in $`s` and satisfying the seam identity
$`d\varphi^{-1} \circ K_{((s, t), x)} = K_{((s, t + 1), \varphi^{-1} x)} \circ d\varphi^{-1}`
({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`).

This file specialises the relative construction of
{module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Prescribed` to families over a parameter
manifold $`\Lambda`, for instance a compact manifold with corners, with values prescribed on a
closed set $`F \subseteq \Lambda`, such as a union of closed faces. Let $`K_l` be a background
family of vertical families, jointly smooth in $`(l, ((s, t), x))`, each $`\sigma`-compatible,
periodic in $`s` and seam-compatible; the vertical families
{name}`TauCeti.SmoothMappingTorus.seamFamily` built from a smooth family of compatible structures
$`K_0 l` on $`M` are an example ({name}`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family`).
Let $`L_l` be a second family with the same properties, but given only for parameters $`l` in an
open neighbourhood $`W` of $`F`. Prescribing a single family on a neighbourhood of all of $`F`
encodes the agreement of the data on overlaps and face intersections. Then there is a family $`K'_l`
with all these properties for every $`l \in \Lambda`, equal to $`L_l` for $`l \in F` and to $`K_l`
for $`l \notin W` ({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn`). It also
equals $`K_l` at every point where $`L_l` already does. With the seam-family background
({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_seamFamily`) this is the
compatibility with the fixed time-end collars: where the prescribed data restrict to the seam family
on a collar $`|t - k| \le 1/3`, for instance to $`K_0 l` on $`|t| \le 1/3`, so does the result.

The family is the cutoff interpolation of
{name}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_invariant_cutoff`, for the open set
$`W \times ((\mathbb{R} \times \mathbb{R}) \times M)` and a cutoff that depends only on the
parameter: a smooth $`\rho : \Lambda \to [0, 1]` equal to one exactly on $`F` and with topological
support in $`W`. Both are invariant under the deck transformations, so the construction never passes
to the mapping torus. Hence the seam identity may be that of a diffeomorphism $`\Phi l` varying with
the parameter, and neither a separation nor a countability assumption on $`M` is needed, unlike for
the closed regions of {name}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn`.

The descended block structures $`J_l` on $`X_{\varphi}` are then jointly smooth in $`(l, y)`,
compatible with $`\Omega`, send $`\partial_s` to the suspension vector field $`T`, act through
$`L_l` for $`l \in F`, are the structures descended from $`K_l` for $`l \notin W`, and agree with
them wherever $`L_l` is $`K_l`
({forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_family_eqOn`). With
the seam-family background these are the structures
{name}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure` built from $`K_0 l`
({forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_family_eqOn_seamFamily`).
Neither closedness of $`\sigma` nor compactness of $`M` or of $`\Lambda` is used. For the descended
structures the symplectomorphism $`\varphi` is the same for every parameter, since the structures
$`J_l` live on the one manifold $`X_{\varphi}`.

When the symplectomorphism $`\Phi l` varies with the parameter, the seam families built from a
smooth family $`K_0 l` need not be jointly smooth at all times: at time $`t` they involve the
pullbacks $`(\Phi l^{\lfloor t \rfloor})^* K_0 l`, which depend on how the powers of $`\Phi l` vary
with $`l`. On the slab $`-1/3 < t < 4/3` they involve only $`K_0 l` and the endpoint structures
$`(\Phi l)^* K_0 l` ({name}`TauCeti.SmoothMappingTorus.contMDiffOn_seamFamily_family`). So, given a
jointly smooth family $`(\Phi l)^* K_0 l` of endpoint structures, and prescribed families $`L l`
jointly smooth only on that slab, the cutoff interpolation is jointly smooth on the slab
({name}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_invariant_cutoff_of_contMDiffOn`).
For each fixed $`l`, the seam identity of $`\Phi l` then carries the smoothness from the slab to all
times ({name}`TauCeti.SmoothMappingTorus.contMDiff_of_seam_of_contMDiffOn_Ioo`), so every member of
the family descends to a smooth block structure on its own mapping torus $`X_{\Phi l}`
({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_seamFamily_of_contMDiff_pullback`).
No smooth dependence of $`\Phi l` on $`l` is assumed, and the prescribed data need not extend beyond
the slab.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn`: relative extension of
  parametrized seam-compatible vertical families from a closed set of parameters.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_seamFamily`: the same with
  the seam families as background.
* {forward (full := TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_seamFamily_of_contMDiff_pullback)}`exists_verticalFamily_family_eqOn_seamFamily_of_contMDiff_pullback`,
  in the namespace {name}`TauCeti.SmoothMappingTorus`: the same for a symplectomorphism varying with
  the parameter, given a smooth family of endpoint structures, with joint smoothness on the slab
  $`-1/3 < t < 4/3` and smoothness at all times for each parameter.
* {forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_family_eqOn`: the
  descended smooth family of $`\Omega`-compatible block structures on $`X_{\varphi}`, with
  prescribed vertical part over the closed set of parameters, and the structures descended from the
  background away from its neighbourhood and wherever the prescription agrees with the background.
* {forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_family_eqOn_seamFamily`:
  the same with the seam structures as background, keeping the collar structures wherever the
  prescription has them.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  $`\mathbb{R} \times Y_{\varphi}`).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Sections 2.5 and 4.1 (compatible Cayley charts and relative extension).
-/

public noncomputable section

open Bundle Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσn : σ.IsNondegenerate)
  {Λ : Type*} {EΛ HΛ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ] [TopologicalSpace HΛ]
  {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ] [ChartedSpace HΛ Λ]
  [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ] [T2Space Λ] [SigmaCompactSpace Λ]
  {Φ : Λ → M ≃ₘ⟮I, I⟯ M}
  {K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hK : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p))
  {W : Set Λ} (L : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))
  (hL : ∀ l ∈ W, ∀ p, (hσn.symplecticFormAt p.2).Compatible (L l p))

/-! ### Relative parametrized vertical families -/

include hK hL in
/-- *Parametrized seam-compatible vertical families with values prescribed on a closed set of
parameters.* Let $`\Phi l` be diffeomorphisms of {lean}`M` and let $`K l` be a family, over a
Hausdorff σ-compact finite-dimensional manifold {lean}`Λ`, of {lean}`σ`-compatible vertical families
on $`(\mathbb{R} \times \mathbb{R}) \times M`, jointly smooth in $`(l, ((s, t), x))`, periodic in
$`s` and satisfying the seam identity of $`\Phi l`, and let $`L l` be a family with these properties
for the parameters $`l` in an open set {lean}`W`. For every closed set $`F \subseteq W`, for
instance a union of closed faces of {lean}`Λ`, there is a family $`K' l` with these properties for
every $`l`, which is $`L l` for $`l \in F`, is $`K l` for $`l \notin W`, and agrees with $`K l` at
every point where $`L l` does. -/
theorem exists_verticalFamily_family_eqOn
    (hKs : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap))
    (hKp : ∀ l p, K l (p.1 + (1, 0), p.2) = K l p)
    (hKt : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (K l p v) =
        K l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hW : IsOpen W) {F : Set Λ} (hF : IsClosed F) (hFW : F ⊆ W)
    (hLs : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hLp : ∀ l ∈ W, ∀ p, L l (p.1 + (1, 0), p.2) = L l p)
    (hLt : ∀ l ∈ W, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (L l p v) =
        L l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) :
    ∃ K' : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K' r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l p, K' l (p.1 + (1, 0), p.2) = K' l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I (Φ l).symm p.2 (K' l p v) =
          K' l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K' l p)) ∧
      (∀ l ∈ F, K' l = L l) ∧
      (∀ l ∉ W, K' l = K l) ∧
      (∀ l p, (l ∈ W → L l p = K l p) → K' l p = K l p) := by
  obtain ⟨ρ, hsρ, hrange, ht, hone⟩ :=
    hF.exists_contMDiff_tsupport_subset_eq_one_iff (I := IΛ) hW hFW
  -- Cut off over the open set `W × ((ℝ × ℝ) × M)`, with a weight depending only on the parameter;
  -- both are invariant under the deck transformations.
  obtain ⟨K', hK's, hK'p, hK't, hK'c, hlocal, -, hagree⟩ :=
    exists_verticalFamily_eq_of_invariant_cutoff hσn (V := Prod.fst ⁻¹' W) hK
      (fun l p hl ↦ hL l hl p) (fun r ↦ ρ r.1) (fun r ↦ hrange r.1) hKs hKp hKt
      (hW.preimage continuous_fst) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (hLs.mono fun _ hr ↦ ⟨hr, mem_univ _⟩) (fun l p hl ↦ hLp l hl p) (fun l p hl ↦ hLt l hl p)
      (hsρ.comp contMDiff_fst)
      ((tsupport_comp_subset_preimage ρ continuous_fst).trans (preimage_mono ht))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨K', hK's, hK'p, hK't, hK'c, fun l hl ↦ funext fun p ↦ hlocal l p ((hone l).mp hl),
    fun l hl ↦ funext fun p ↦ hagree l p fun h ↦ (hl h).elim, hagree⟩

include hL in
/-- *Parametrized seam-compatible vertical families with values prescribed on a closed set of
parameters, around the seam families.* Let {lean}`φ` preserve the nondegenerate form {lean}`σ`, and
let $`K_0 l` be a smooth family of {lean}`σ`-compatible almost complex structures on {lean}`M`, over
a Hausdorff σ-compact finite-dimensional manifold {lean}`Λ`. Let $`L l` be a family of vertical
families on $`(\mathbb{R} \times \mathbb{R}) \times M` given for the parameters $`l` in an open set
{lean}`W`, jointly smooth there, {lean}`σ`-compatible, periodic in $`s` and satisfying the seam
identity of {lean}`φ`. For every closed set $`F \subseteq W` there is a family $`K' l` with these
properties for every $`l`, which is $`L l` for $`l \in F`, is the seam family of $`K_0 l`
({name}`TauCeti.SmoothMappingTorus.seamFamily`) for $`l \notin W`, and agrees with it at every point
where $`L l` does. -/
theorem exists_verticalFamily_family_eqOn_seamFamily
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    {K₀ : Λ → SmoothAlmostComplexStructure I M} (hK₀ : ∀ l, σ.Compatible (K₀ l))
    (hK₀s : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2)))
    (hW : IsOpen W) {F : Set Λ} (hF : IsClosed F) (hFW : F ⊆ W)
    (hLs : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hLp : ∀ l ∈ W, ∀ p, L l (p.1 + (1, 0), p.2) = L l p)
    (hLt : ∀ l ∈ W, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (L l p v) =
        L l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) :
    ∃ K' : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K' r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l p, K' l (p.1 + (1, 0), p.2) = K' l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I φ.symm p.2 (K' l p v) =
          K' l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K' l p)) ∧
      (∀ l ∈ F, K' l = L l) ∧
      (∀ l ∉ W, K' l = seamFamily hσ (hK₀ l)) ∧
      (∀ l p, (l ∈ W → L l p = seamFamily hσ (hK₀ l) p) → K' l p = seamFamily hσ (hK₀ l) p) :=
  exists_verticalFamily_family_eqOn hσn (fun l ↦ compatible_seamFamily hσ (hK₀ l) hσn) L hL
    (Φ := fun _ ↦ φ) (contMDiff_seamFamily_family hσ hK₀ hK₀s)
    (fun l ↦ seamFamily_add_fst hσ (hK₀ l)) (fun l ↦ mfderiv_symm_seamFamily hσ (hK₀ l)) hW hF hFW
    hLs hLp hLt

/-! ### Varying symplectomorphisms with a supplied endpoint family -/

include hL in
/-- *Parametrized seam-compatible vertical families for a varying symplectomorphism.* Let $`\Phi l`
be symplectomorphisms of $`(M, \sigma)` and $`K_0 l` be {lean}`σ`-compatible almost complex
structures on {lean}`M`, over a Hausdorff σ-compact finite-dimensional manifold {lean}`Λ`, such that
$`K_0 l` and the endpoint structures $`(\Phi l)^* K_0 l` are jointly smooth in $`(l, x)`; no smooth
dependence of $`\Phi l` on $`l` is assumed. Let $`L l`, for $`l` in an open set {lean}`W`, be
{lean}`σ`-compatible vertical families on $`(\mathbb{R} \times \mathbb{R}) \times M`, periodic in
$`s`, satisfying the seam identity of $`\Phi l`, and jointly smooth in $`(l, ((s, t), x))` for
$`l \in W` and $`-1/3 < t < 4/3`. For every closed set $`F \subseteq W` there is a family $`K' l` of
{lean}`σ`-compatible vertical families, periodic in $`s` and satisfying the seam identity of
$`\Phi l`, which is $`L l` for $`l \in F`, is the seam family of $`K_0 l` for $`l \notin W`, and
agrees with it at every point where $`L l` does. It is jointly smooth in $`(l, ((s, t), x))` on the
slab $`-1/3 < t < 4/3`, and smooth in $`((s, t), x)` at all times for each fixed $`l`. -/
theorem exists_verticalFamily_family_eqOn_seamFamily_of_contMDiff_pullback
    (hΦ : ∀ l, SmoothForm.mpullback (Φ l) (Φ l).contMDiff σ = σ)
    {K₀ : Λ → SmoothAlmostComplexStructure I M} (hK₀ : ∀ l, σ.Compatible (K₀ l))
    (hK₀s : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2)))
    (hK₀Φs : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (((K₀ q.1).pullback (Φ q.1)).toEndomorphism q.2)))
    (hW : IsOpen W) {F : Set Λ} (hF : IsClosed F) (hFW : F ⊆ W)
    (hLs : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap)
      (W ×ˢ {p | p.1.2 ∈ Ioo (-(1 / 3)) (4 / 3)}))
    (hLp : ∀ l ∈ W, ∀ p, L l (p.1 + (1, 0), p.2) = L l p)
    (hLt : ∀ l ∈ W, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (L l p v) =
        L l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) :
    ∃ K' : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K' r.1 r.2).toLinearMap.toContinuousLinearMap)
        {r | r.2.1.2 ∈ Ioo (-(1 / 3)) (4 / 3)} ∧
      (∀ l, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.2 (K' l p).toLinearMap.toContinuousLinearMap)) ∧
      (∀ l p, K' l (p.1 + (1, 0), p.2) = K' l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I (Φ l).symm p.2 (K' l p v) =
          K' l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K' l p)) ∧
      (∀ l ∈ F, K' l = L l) ∧
      (∀ l ∉ W, K' l = seamFamily (hΦ l) (hK₀ l)) ∧
      (∀ l p, (l ∈ W → L l p = seamFamily (hΦ l) (hK₀ l) p) →
        K' l p = seamFamily (hΦ l) (hK₀ l) p) := by
  obtain ⟨ρ, hsρ, hrange, ht, hone⟩ :=
    hF.exists_contMDiff_tsupport_subset_eq_one_iff (I := IΛ) hW hFW
  -- On the slab the seam families involve only `K₀ l` and the endpoint structures `(Φ l)^* K₀ l`.
  have hbg := contMDiffOn_seamFamily_family hΦ hK₀ 0
    (by simpa only [seamStructure_zero] using hK₀s)
    (by simpa only [zero_add, seamStructure_one] using hK₀Φs)
  simp only [Int.cast_zero, zero_sub, zero_add] at hbg
  -- Cut off over `W × ((ℝ × ℝ) × M)` with a weight depending only on the parameter.
  obtain ⟨K', hK's, hK'p, hK't, hK'c, hlocal, -, hagree⟩ :=
    exists_verticalFamily_eq_of_invariant_cutoff_of_contMDiffOn hσn (V := Prod.fst ⁻¹' W)
      (fun l ↦ compatible_seamFamily (hΦ l) (hK₀ l) hσn) (fun l p hl ↦ hL l hl p)
      (fun r ↦ ρ r.1) (fun r ↦ hrange r.1) (isOpen_Ioo.preimage (by fun_prop)) hbg
      (fun l ↦ seamFamily_add_fst (hΦ l) (hK₀ l)) (fun l ↦ mfderiv_symm_seamFamily (hΦ l) (hK₀ l))
      (hW.preimage continuous_fst) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (hLs.mono fun _ hr ↦ ⟨hr.1, hr.2⟩) (fun l p hl ↦ hLp l hl p) (fun l p hl ↦ hLt l hl p)
      (hsρ.comp contMDiff_fst)
      ((tsupport_comp_subset_preimage ρ continuous_fst).trans (preimage_mono ht))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨K', hK's, fun l ↦ ?_, hK'p, hK't, hK'c,
    fun l hl ↦ funext fun p ↦ hlocal l p ((hone l).mp hl),
    fun l hl ↦ funext fun p ↦ hagree l p fun h ↦ (hl h).elim, hagree⟩
  -- For fixed `l`, the seam identity of `Φ l` spreads smoothness from the slab to all times.
  refine contMDiff_of_seam_of_contMDiffOn_Ioo (φ := Φ l)
    (A := fun q x ↦ (K' l (q, x)).toLinearMap.toContinuousLinearMap)
    (fun q x v ↦ hK't l (q, x) v)
    (a := -(1 / 3)) (b := 4 / 3) (by norm_num) ?_
  exact hK's.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hp ↦ hp

/-! ### Descended families of block structures -/

section Descended

variable [T2Space M] [LocallyCompactSpace M]

include hK hL in
/-- *Families of compatible block structures on a symplectic suspension with values prescribed on a
closed set of parameters.* Let {lean}`φ` preserve the nondegenerate form {lean}`σ`. With the
hypotheses of {name}`exists_verticalFamily_family_eqOn`, for every closed set $`F \subseteq W` there
is a family $`J l` of almost complex structures on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`,
jointly smooth in $`(l, y)`, such that:

* each $`J l` is compatible with $`\Omega = ds \land dt + \sigma_v` and sends $`\partial_s` to the
  suspension vector field $`T`;
* for $`l \in F`, in the coordinates $`(s, t, x)`, $`J l` sends $`a \partial_s + b \partial_t + v`
  to $`-b \partial_s + a \partial_t + L_l((s, t), x) v`;
* for $`l \notin W`, $`J l` is the structure descended from $`K l`
  ({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`);
* at every point $`([s], [t, x])` where $`L l` is $`K l`, $`J l` agrees with the structure descended
  from $`K l`. -/
theorem exists_suspensionAlmostComplexStructure_family_eqOn
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hKs : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap))
    (hKp : ∀ l p, K l (p.1 + (1, 0), p.2) = K l p)
    (hKt : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (K l p v) =
        K l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
    (hW : IsOpen W) {F : Set Λ} (hF : IsClosed F) (hFW : F ⊆ W)
    (hLs : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hLp : ∀ l ∈ W, ∀ p, L l (p.1 + (1, 0), p.2) = L l p)
    (hLt : ∀ l ∈ W, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (L l p v) =
        L l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) :
    ∃ J : Λ → SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ),
      ContMDiff (IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) ∞
        (fun r : Λ × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
            (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) r.2
            ((J r.1).toEndomorphism r.2)) ∧
      (∀ l, (suspensionForm φ σ hσ).Compatible (J l)) ∧
      (∀ l y, J l y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) ∧
      (∀ l ∈ F, ∀ (s t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x),
        J l ((s : UnitAddCircle), mk φ t x)
            ((Manifold.tangentSpaceProdEquiv _).symm
              (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
          (Manifold.tangentSpaceProdEquiv _).symm
            (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
              ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, L l ((s, t), x) v)))) ∧
      (∀ l ∉ W, J l = suspensionAlmostComplexStructure φ
        (hKs.comp ((contMDiff_const (c := l)).prodMk contMDiff_id)) (hKp l) (hKt l)) ∧
      (∀ l (s t : ℝ) (x : M), (l ∈ W → L l ((s, t), x) = K l ((s, t), x)) →
        J l ((s : UnitAddCircle), mk φ t x) =
          suspensionAlmostComplexStructure φ
            (hKs.comp ((contMDiff_const (c := l)).prodMk contMDiff_id)) (hKp l) (hKt l)
            ((s : UnitAddCircle), mk φ t x)) := by
  obtain ⟨K', hK's, hK'p, hK't, hK'c, hlocal, hbase, hagree⟩ :=
    exists_verticalFamily_family_eqOn hσn hK L hL (Φ := fun _ ↦ φ) hKs hKp hKt hW hF hFW hLs hLp
      hLt
  refine ⟨fun l ↦ suspensionAlmostComplexStructure φ
      (hK's.comp (contMDiff_const.prodMk contMDiff_id)) (hK'p l) (hK't l),
    contMDiff_suspensionAlmostComplexStructure_family φ hK's hK'p hK't,
    fun l ↦ compatible_suspensionAlmostComplexStructure φ _ _ _ hσn (hK'c l),
    fun l ↦ suspensionAlmostComplexStructure_apply_symm_one_zero φ _ _ _,
    fun l hl s t x a b v ↦ ?_, fun l hl ↦ ?_, fun l s t x h ↦ funext fun ξ ↦ ?_⟩
  · -- `dsimp` evaluates the slice `p ↦ (l, p)` of the parametrized vertical family at `l`.
    rw [suspensionAlmostComplexStructure_mk]
    dsimp only [id]
    rw [hlocal l hl]
  · -- Off `W` the two vertical families are equal.
    dsimp only
    congr 1
    exact hbase l hl
  · obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv (φ := φ) _ t x ξ
    rw [suspensionAlmostComplexStructure_mk, suspensionAlmostComplexStructure_mk]
    dsimp only [id]
    rw [hagree l _ h]

include hL in
/-- *Families of compatible block structures on a symplectic suspension with values prescribed on a
closed set of parameters, around the seam structures.* Let {lean}`φ` preserve the nondegenerate form
{lean}`σ`, and let $`K_0 l` be a smooth family of {lean}`σ`-compatible almost complex structures on
{lean}`M`, over a Hausdorff σ-compact finite-dimensional manifold {lean}`Λ`. Let $`L l` be a family
of vertical families on $`(\mathbb{R} \times \mathbb{R}) \times M` given for the parameters $`l` in
an open set {lean}`W`, jointly smooth there, {lean}`σ`-compatible, periodic in $`s` and satisfying
the seam identity. For every closed set $`F \subseteq W` there is a family $`J l` of almost complex
structures on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, jointly smooth in $`(l, y)`, such
that:

* each $`J l` is compatible with $`\Omega = ds \land dt + \sigma_v` and sends $`\partial_s` to the
  suspension vector field $`T`;
* for $`l \in F`, in the coordinates $`(s, t, x)`, $`J l` sends $`a \partial_s + b \partial_t + v`
  to $`-b \partial_s + a \partial_t + L_l((s, t), x) v`;
* for $`l \notin W`, $`J l` is the seam structure built from $`K_0 l`;
* at every point $`([s], [t, x])` where $`L l` is the seam family of $`K_0 l`, $`J l` agrees with
  the seam structure. In particular, on the collars $`|t - k| \le 1/3` where $`L l` is the
  corresponding pullback of $`K_0 l` ({name}`TauCeti.SmoothMappingTorus.seamFamily_of_mem_Icc`),
  $`J l` keeps the seam structure, which for $`|t| \le 1/3` sends $`a \partial_s + b \partial_t + v`
  to $`-b \partial_s + a \partial_t + K_0 l v`
  ({name}`TauCeti.SmoothMappingTorus.seamAlmostComplexStructure_mk`). -/
theorem exists_suspensionAlmostComplexStructure_family_eqOn_seamFamily
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    {K₀ : Λ → SmoothAlmostComplexStructure I M} (hK₀ : ∀ l, σ.Compatible (K₀ l))
    (hK₀s : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2)))
    (hW : IsOpen W) {F : Set Λ} (hF : IsClosed F) (hFW : F ⊆ W)
    (hLs : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (hLp : ∀ l ∈ W, ∀ p, L l (p.1 + (1, 0), p.2) = L l p)
    (hLt : ∀ l ∈ W, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (L l p v) =
        L l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) :
    ∃ J : Λ → SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ),
      ContMDiff (IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) ∞
        (fun r : Λ × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
            (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) r.2
            ((J r.1).toEndomorphism r.2)) ∧
      (∀ l, (suspensionForm φ σ hσ).Compatible (J l)) ∧
      (∀ l y, J l y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) ∧
      (∀ l ∈ F, ∀ (s t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x),
        J l ((s : UnitAddCircle), mk φ t x)
            ((Manifold.tangentSpaceProdEquiv _).symm
              (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
          (Manifold.tangentSpaceProdEquiv _).symm
            (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
              ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, L l ((s, t), x) v)))) ∧
      (∀ l ∉ W, J l = seamAlmostComplexStructure hσ (hK₀ l)) ∧
      (∀ l (s t : ℝ) (x : M), (l ∈ W → L l ((s, t), x) = seamFamily hσ (hK₀ l) ((s, t), x)) →
        J l ((s : UnitAddCircle), mk φ t x) =
          seamAlmostComplexStructure hσ (hK₀ l) ((s : UnitAddCircle), mk φ t x)) := by
  -- The background is the family of seam families built from `K₀ l`, whose descended structures
  -- are the seam structures.
  obtain ⟨J, hJs, hJc, hJT, hlocal, hbase, hagree⟩ :=
    exists_suspensionAlmostComplexStructure_family_eqOn hσn
      (fun l ↦ compatible_seamFamily hσ (hK₀ l) hσn) L hL hσ
      (contMDiff_seamFamily_family hσ hK₀ hK₀s) (fun l ↦ seamFamily_add_fst hσ (hK₀ l))
      (fun l ↦ mfderiv_symm_seamFamily hσ (hK₀ l)) hW hF hFW hLs hLp hLt
  refine ⟨J, hJs, hJc, hJT, hlocal, fun l hl ↦ ?_, fun l s t x h ↦ ?_⟩
  · rw [hbase l hl, seamAlmostComplexStructure_def]
  · rw [hagree l s t x h, seamAlmostComplexStructure_def]

end Descended

end TauCeti.SmoothMappingTorus
