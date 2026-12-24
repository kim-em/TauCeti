/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Family
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Seam-compatible families with prescribed values on closed regions

Let $`\varphi` be a diffeomorphism of a finite-dimensional manifold $`M` with nondegenerate two-form
$`\sigma`, let $`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its
mapping torus and $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`, with covering map
$`q : (\mathbb{R} \times \mathbb{R}) \times M \to X_{\varphi}`, $`((s, t), x) \mapsto ([s], [t, x])`
({name}`TauCeti.SmoothMappingTorus.suspensionCover`). A block almost complex structure on
$`X_{\varphi}` descends from a _vertical family_ $`K_{(s,t),x}` of complex structures on $`T_x M`
which is smooth, periodic in $`s` and satisfies the seam identity
$`d\varphi^{-1} \circ K_{((s, t), x)} = K_{((s, t + 1), \varphi^{-1}(x))} \circ d\varphi^{-1}`
({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`).

This file builds such families relative to prescribed data, for families depending on a parameter
$`\lambda` in a manifold $`\Lambda`. The data are:

* a _background_ family $`K_0(\lambda)`: jointly smooth in $`(\lambda, ((s, t), x))`, periodic,
  seam-compatible and $`\sigma`-compatible everywhere, for instance the families built from one
  compatible structure by {name}`TauCeti.SmoothMappingTorus.seamFamily`;
* an open set $`U \subseteq \Lambda \times X_{\varphi}` and a _prescribed_ family $`K_1(\lambda)`
  which is jointly smooth, $`\sigma`-compatible, periodic and seam-compatible only over the preimage
  of $`U` under $`(\lambda, p) \mapsto (\lambda, q(p))`. Over that preimage the seam identity holds
  on an open set, so the prescribed data match across the seam to every order.

A closed region $`A \subseteq U` of $`\Lambda \times X_{\varphi}` can be of the form
$`F \times X_{\varphi}` for a closed face $`F` of the parameter space, of the form
$`\Lambda \times C` for a closed region $`C` of $`X_{\varphi}`, or a union of such sets;
prescriptions on several regions which agree on the overlaps of their open neighbourhoods form one
prescribed family on the union of those neighbourhoods.

Given a smooth cutoff $`\rho : \Lambda \times X_{\varphi} \to [0, 1]` with topological support in
$`U`, the family

$`K(\lambda, p) = \operatorname{cayleyInterp}(K_0(\lambda, p), \rho(\lambda, q(p)), K_1(\lambda, p))`
over the preimage of $`U`, $`K_0(\lambda, p)` elsewhere,

interpolates in the compatible Cayley chart centred at the background structure
({name}`TauCeti.SymplecticForm.Compatible.cayleyInterp`), which keeps every value
$`\sigma`-compatible. It is the cutoff interpolation
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cutoffInterp` along
$`(\lambda, ((s, t), x)) \mapsto x`, shared with the extension of compatible structures on $`M`. It
is jointly smooth, because the Cayley interpolation is a rational expression in its endpoints
({name}`TauCeti.cayleyPathFormula`). It is periodic and seam-compatible, because the cutoff is
pulled back from the quotient and the Cayley interpolation commutes with conjugation by the linear
isomorphisms $`d\varphi^{-1}`. It equals $`K_1` where $`\rho = 1` and $`K_0` where $`\rho = 0`
({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_cutoff`). The construction only
uses that the preimage of $`U` and the pulled back cutoff are invariant under the deck
transformations, so it is carried out on $`\Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)`
for any invariant open set and cutoff, and for a diffeomorphism $`\Phi(\lambda)` varying with the
parameter ({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_invariant_cutoff`). On a
Hausdorff second-countable finite-dimensional parameter manifold, with $`M` second-countable, a
closed set $`A \subseteq U` of $`\Lambda \times X_{\varphi}` admits such a cutoff equal to one
exactly on $`A` ({name}`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`), so the family equals
$`K_1` over $`A` and $`K_0` outside $`U`
({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn`). Descending, the block structures
$`J(\lambda)` on $`X_{\varphi}` depend smoothly on $`\lambda`, are compatible with
$`\Omega = ds \land dt + \sigma_v` when $`\varphi` preserves $`\sigma`, and have vertical part
$`K_1` over $`A` and $`K_0` outside $`U` and wherever $`K_1` is $`K_0`
({forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn`).

No $`\varphi`-invariant structure is needed, and the prescribed family need not extend smoothly
beyond $`U`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_invariant_cutoff`: a periodic,
  seam-compatible, $`\sigma`-compatible smooth family equal to the prescribed one where a given
  deck-invariant cutoff on $`\Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)` is one and to
  the background where it vanishes.
  {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_invariant_cutoff_of_contMDiffOn`
  is its form for data that are jointly smooth only on an open set, such as a slab of times.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eq_of_cutoff`: a periodic,
  seam-compatible, $`\sigma`-compatible smooth family equal to the prescribed one where a given
  cutoff is one and to the background where it vanishes.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn`: the same for a closed region of
  $`\Lambda \times X_{\varphi}`, constructing the cutoff.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn_seamFamily`: the same with
  background the seam path construction from a smooth family of compatible structures on $`M`.
* {forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn`: the descended
  compatible block structures on $`X_{\varphi}` with prescribed vertical part over a closed region.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition,
  Sections 2.5 and 4.1 (compatible Cayley charts and relative extension of compatible
  structures).
* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  symplectic mapping tori).
-/

public noncomputable section

open Bundle Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσn : σ.IsNondegenerate)
  {Λ : Type*}

/-! ### The cutoff family -/

section Cutoff

variable {Φ : Λ → M ≃ₘ⟮I, I⟯ M}
  {K₀ K₁ : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {V : Set (Λ × ((ℝ × ℝ) × M))}
  (hK₀c : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K₀ l p))
  (hK₁c : ∀ l p, (l, p) ∈ V → (hσn.symplecticFormAt p.2).Compatible (K₁ l p))
  (ρ : Λ × ((ℝ × ℝ) × M) → ℝ) (hρ : ∀ r, ρ r ∈ Icc 0 1)

/-- The cutoff interpolation {name}`TauCeti.SmoothTwoForm.IsNondegenerate.cutoffInterp` along
$`(\lambda, ((s, t), x)) \mapsto x`, over {lean}`V` and with weight {lean}`ρ`, curried in the
parameter. -/
private def cutoffFamily (l : Λ) (p : (ℝ × ℝ) × M) :
    AlmostComplexStructure (TangentSpace I p.2) :=
  hσn.cutoffInterp (f := fun r : Λ × ((ℝ × ℝ) × M) ↦ r.2.2) (W := V) (fun r ↦ hK₀c r.1 r.2)
    (fun r hr ↦ (hK₁c r.1 r.2 hr).tames) ρ hρ (l, p)

private theorem cutoffFamily_of_mem {l : Λ} {p : (ℝ × ℝ) × M} (h : (l, p) ∈ V) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p =
      (hK₀c l p).cayleyInterp (V := E) (hK₁c l p h).tames (hρ (l, p)) :=
  hσn.cutoffInterp_of_mem _ _ _ _ (n := (l, p)) h

private theorem cutoffFamily_of_notMem {l : Λ} {p : (ℝ × ℝ) × M} (h : (l, p) ∉ V) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p = K₀ l p :=
  hσn.cutoffInterp_of_notMem _ _ _ _ (n := (l, p)) h

/-- The cutoff family is compatible everywhere. -/
private theorem compatible_cutoffFamily (l : Λ) (p : (ℝ × ℝ) × M) :
    (hσn.symplecticFormAt p.2).Compatible (cutoffFamily hσn hK₀c hK₁c ρ hρ l p) :=
  hσn.compatible_cutoffInterp (f := fun r : Λ × ((ℝ × ℝ) × M) ↦ r.2.2) _ _ _ _ (l, p)
    (hK₁c l p)

/-- Where the cutoff is one, the cutoff family is the prescribed family. -/
private theorem cutoffFamily_of_eq_one [TopologicalSpace Λ] (hsupp : tsupport ρ ⊆ V) {l : Λ}
    {p : (ℝ × ℝ) × M} (h : ρ (l, p) = 1) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p = K₁ l p :=
  hσn.cutoffInterp_of_eq_one _ _ _ _ (n := (l, p)) (hsupp (subset_tsupport ρ (by simp [h]))) h

/-- Where the cutoff vanishes, the cutoff family is the background family. -/
private theorem cutoffFamily_of_eq_zero {l : Λ} {p : (ℝ × ℝ) × M} (h : ρ (l, p) = 0) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p = K₀ l p :=
  hσn.cutoffInterp_of_eq_zero _ _ _ _ (n := (l, p)) h

/-- Where the prescribed family is the background family, so is the cutoff family. -/
private theorem cutoffFamily_of_eq {l : Λ} {p : (ℝ × ℝ) × M}
    (h : (l, p) ∈ V → K₁ l p = K₀ l p) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p = K₀ l p :=
  hσn.cutoffInterp_of_eq _ _ _ _ (n := (l, p)) h

/-- Over {lean}`V`, the cutoff family acts by the Cayley path expression in the operators of
{lean}`K₀` and {lean}`K₁`. -/
private theorem cutoffFamily_apply_of_mem {l : Λ} {p : (ℝ × ℝ) × M} (h : (l, p) ∈ V)
    (v : TangentSpace I p.2) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l p v =
      cayleyPathFormula (ρ (l, p))
        (LinearMap.toContinuousLinearMap (K₀ l p).toLinearMap)
        (LinearMap.toContinuousLinearMap (K₁ l p).toLinearMap) v := by
  unfold cutoffFamily
  exact DFunLike.congr_fun (hσn.toContinuousLinearMap_cutoffInterp _ _ _ _ (n := (l, p)) h) v

/-- The cutoff family is periodic in $`s`. -/
private theorem cutoffFamily_add_fst
    (hVs : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (1, 0), p.2)) ∈ V ↔ (l, p) ∈ V)
    (hρs : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (1, 0), p.2)) = ρ (l, p))
    (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
    (hs₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V → K₁ l (p.1 + (1, 0), p.2) = K₁ l p)
    (l : Λ) (p : (ℝ × ℝ) × M) :
    cutoffFamily hσn hK₀c hK₁c ρ hρ l (p.1 + (1, 0), p.2) =
      cutoffFamily hσn hK₀c hK₁c ρ hρ l p := by
  by_cases h : (l, p) ∈ V
  · rw [cutoffFamily_of_mem hσn hK₀c hK₁c ρ hρ ((hVs l p).2 h),
      cutoffFamily_of_mem hσn hK₀c hK₁c ρ hρ h]
    congr 1
    · exact hs₀ l p
    · exact hs₁ l p h
    · exact hρs l p
  · rw [cutoffFamily_of_notMem hσn hK₀c hK₁c ρ hρ (mt (hVs l p).1 h),
      cutoffFamily_of_notMem hσn hK₀c hK₁c ρ hρ h, hs₀ l p]

/-- The cutoff family satisfies the seam identity of $`\Phi(\lambda)`. -/
private theorem mfderiv_symm_cutoffFamily
    (hVt : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (0, 1), (Φ l).symm p.2)) ∈ V ↔ (l, p) ∈ V)
    (hρt : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (0, 1), (Φ l).symm p.2)) = ρ (l, p))
    (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (K₀ l p v) =
        K₀ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (ht₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V →
      ∀ v : TangentSpace I p.2, mfderiv I I (Φ l).symm p.2 (K₁ l p v) =
        K₁ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (l : Λ) (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    mfderiv I I (Φ l).symm p.2 (cutoffFamily hσn hK₀c hK₁c ρ hρ l p v) =
      cutoffFamily hσn hK₀c hK₁c ρ hρ l (p.1 + (0, 1), (Φ l).symm p.2)
        (mfderiv I I (Φ l).symm p.2 v) := by
  by_cases h : (l, p) ∈ V
  · -- Both sides are Cayley path expressions, and `dΦ⁻¹` intertwines their endpoints.
    let e := (Φ l).symm.mfderivToContinuousLinearEquiv (by simp) p.2
    have he (w : TangentSpace I p.2) : e w = mfderiv I I (Φ l).symm p.2 w :=
      congr($((Φ l).symm.mfderivToContinuousLinearEquiv_coe (x := p.2) (by simp)) w)
    rw [cutoffFamily_apply_of_mem hσn hK₀c hK₁c ρ hρ h,
      cutoffFamily_apply_of_mem hσn hK₀c hK₁c ρ hρ ((hVt l p).2 h), hρt, ← he, ← he]
    exact e.apply_cayleyPathFormula_apply (V := E) (W := E) _
      (fun w ↦ (he _).trans ((ht₀ l p w).trans (congrArg _ (he w).symm)))
      (fun w ↦ (he _).trans ((ht₁ l p h w).trans (congrArg _ (he w).symm))) v
  · rw [cutoffFamily_of_notMem hσn hK₀c hK₁c ρ hρ (mt (hVt l p).1 h),
      cutoffFamily_of_notMem hσn hK₀c hK₁c ρ hρ h]
    exact ht₀ l p v

variable {EΛ HΛ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ] [TopologicalSpace HΛ]
  {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ] [ChartedSpace HΛ Λ]

/-- The cutoff family is jointly smooth in the parameter and the point on every open set {lean}`S`
where the background is, and where the prescribed family is over {lean}`V`. -/
private theorem contMDiffOn_cutoffFamily (hV : IsOpen V) {S : Set (Λ × ((ℝ × ℝ) × M))}
    (hS : IsOpen S)
    (hK₀ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap) S)
    (hK₁ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₁ r.1 r.2).toLinearMap.toContinuousLinearMap) (V ∩ S))
    (hsρ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ V) :
    ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (cutoffFamily hσn hK₀c hK₁c ρ hρ r.1 r.2).toLinearMap.toContinuousLinearMap) S :=
  fun r hr ↦ (hσn.contMDiffAt_cutoffInterp _ _ _ _ ((contMDiff_snd.comp contMDiff_snd) r) hV
    ((hK₀ r hr).contMDiffAt (hS.mem_nhds hr))
    (fun hrV ↦ (hK₁ r ⟨hrV, hr⟩).contMDiffAt ((hV.inter hS).mem_nhds ⟨hrV, hr⟩))
    (hsρ r) hsupp).contMDiffWithinAt

include hK₀c hK₁c hρ in
/-- *Relative seam-compatible families from an invariant cutoff, smooth on an open set.* Let
$`\Phi(\lambda)` be diffeomorphisms of {lean}`M`. Let $`K_0(\lambda)` be a background family of
vertical structures, periodic in $`s`, satisfying the seam identity of $`\Phi(\lambda)` and
{lean}`σ`-compatible, and let $`K_1(\lambda)` be a prescribed family with these properties over an
open set $`V \subseteq \Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)` invariant under the
deck transformations $`((s, t), x) \mapsto ((s + 1, t), x)` and
$`((s, t), x) \mapsto ((s, t + 1), \Phi(\lambda)^{-1}(x))`. Let {lean}`S` be an open set on which
{lean}`K₀` is jointly smooth in $`(\lambda, ((s, t), x))`, and over whose intersection with
{lean}`V` the prescribed family is. For a smooth cutoff {lean}`ρ` with values in $`[0, 1]`,
invariant under the same deck transformations and with topological support in {lean}`V`, there is a
family $`K(\lambda)`, periodic, seam-compatible and {lean}`σ`-compatible everywhere and jointly
smooth on {lean}`S`, equal to {lean}`K₁` where {lean}`ρ` is one and to {lean}`K₀` where {lean}`ρ`
vanishes, and equal to {lean}`K₀` wherever {lean}`K₁` already is. The set {lean}`S` need not be
invariant: for a diffeomorphism $`\Phi(\lambda)` varying with the parameter, the background may be
jointly smooth only on a slab of times. -/
theorem exists_verticalFamily_eq_of_invariant_cutoff_of_contMDiffOn
    {S : Set (Λ × ((ℝ × ℝ) × M))} (hS : IsOpen S)
    (hK₀ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap) S)
    (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
    (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (K₀ l p v) =
        K₀ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hV : IsOpen V)
    (hVs : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (1, 0), p.2)) ∈ V ↔ (l, p) ∈ V)
    (hVt : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (0, 1), (Φ l).symm p.2)) ∈ V ↔ (l, p) ∈ V)
    (hK₁ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₁ r.1 r.2).toLinearMap.toContinuousLinearMap) (V ∩ S))
    (hs₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V → K₁ l (p.1 + (1, 0), p.2) = K₁ l p)
    (ht₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V →
      ∀ v : TangentSpace I p.2, mfderiv I I (Φ l).symm p.2 (K₁ l p v) =
        K₁ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hsρ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ V)
    (hρs : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (1, 0), p.2)) = ρ (l, p))
    (hρt : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (0, 1), (Φ l).symm p.2)) = ρ (l, p)) :
    ∃ K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap) S ∧
      (∀ l (p : (ℝ × ℝ) × M), K l (p.1 + (1, 0), p.2) = K l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I (Φ l).symm p.2 (K l p v) =
          K l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p)) ∧
      (∀ l p, ρ (l, p) = 1 → K l p = K₁ l p) ∧
      (∀ l p, ρ (l, p) = 0 → K l p = K₀ l p) ∧
      (∀ l p, ((l, p) ∈ V → K₁ l p = K₀ l p) → K l p = K₀ l p) :=
  ⟨cutoffFamily hσn hK₀c hK₁c ρ hρ,
    contMDiffOn_cutoffFamily hσn hK₀c hK₁c ρ hρ hV hS hK₀ hK₁ hsρ hsupp,
    cutoffFamily_add_fst hσn hK₀c hK₁c ρ hρ hVs hρs hs₀ hs₁,
    mfderiv_symm_cutoffFamily hσn hK₀c hK₁c ρ hρ hVt hρt ht₀ ht₁,
    compatible_cutoffFamily hσn hK₀c hK₁c ρ hρ,
    fun _ _ ↦ cutoffFamily_of_eq_one hσn hK₀c hK₁c ρ hρ hsupp,
    fun _ _ ↦ cutoffFamily_of_eq_zero hσn hK₀c hK₁c ρ hρ,
    fun _ _ ↦ cutoffFamily_of_eq hσn hK₀c hK₁c ρ hρ⟩

include hK₀c hK₁c hρ in
/-- *Relative seam-compatible families from an invariant cutoff.* Let $`\Phi(\lambda)` be
diffeomorphisms of {lean}`M`. Let $`K_0(\lambda)` be a background family of vertical structures,
jointly smooth in $`(\lambda, ((s, t), x))`, periodic in $`s`, satisfying the seam identity of
$`\Phi(\lambda)` and {lean}`σ`-compatible, and let $`K_1(\lambda)` be a prescribed family with these
properties over an open set $`V \subseteq \Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)`
invariant under the deck transformations $`((s, t), x) \mapsto ((s + 1, t), x)` and
$`((s, t), x) \mapsto ((s, t + 1), \Phi(\lambda)^{-1}(x))`. For a smooth cutoff {lean}`ρ` with
values in $`[0, 1]`, invariant under the same deck transformations and with topological support in
{lean}`V`, there is a family $`K(\lambda)` with all these properties everywhere, equal to {lean}`K₁`
where {lean}`ρ` is one and to {lean}`K₀` where {lean}`ρ` vanishes, and equal to {lean}`K₀` wherever
{lean}`K₁` already is. The construction stays on
$`\Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)`, so no separation or local compactness
of {lean}`M` is needed. -/
theorem exists_verticalFamily_eq_of_invariant_cutoff
    (hK₀ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap))
    (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
    (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (K₀ l p v) =
        K₀ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hV : IsOpen V)
    (hVs : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (1, 0), p.2)) ∈ V ↔ (l, p) ∈ V)
    (hVt : ∀ l (p : (ℝ × ℝ) × M), (l, (p.1 + (0, 1), (Φ l).symm p.2)) ∈ V ↔ (l, p) ∈ V)
    (hK₁ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K₁ r.1 r.2).toLinearMap.toContinuousLinearMap) V)
    (hs₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V → K₁ l (p.1 + (1, 0), p.2) = K₁ l p)
    (ht₁ : ∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ V →
      ∀ v : TangentSpace I p.2, mfderiv I I (Φ l).symm p.2 (K₁ l p v) =
        K₁ l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hsρ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ V)
    (hρs : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (1, 0), p.2)) = ρ (l, p))
    (hρt : ∀ l (p : (ℝ × ℝ) × M), ρ (l, (p.1 + (0, 1), (Φ l).symm p.2)) = ρ (l, p)) :
    ∃ K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l (p : (ℝ × ℝ) × M), K l (p.1 + (1, 0), p.2) = K l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I (Φ l).symm p.2 (K l p v) =
          K l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p)) ∧
      (∀ l p, ρ (l, p) = 1 → K l p = K₁ l p) ∧
      (∀ l p, ρ (l, p) = 0 → K l p = K₀ l p) ∧
      (∀ l p, ((l, p) ∈ V → K₁ l p = K₀ l p) → K l p = K₀ l p) := by
  obtain ⟨K, hKs, hrest⟩ := exists_verticalFamily_eq_of_invariant_cutoff_of_contMDiffOn hσn hK₀c
    hK₁c ρ hρ isOpen_univ hK₀.contMDiffOn hs₀ ht₀ hV hVs hVt (hK₁.mono inter_subset_left) hs₁ ht₁
    hsρ hsupp hρs hρt
  exact ⟨K, contMDiffOn_univ.1 hKs, hrest⟩

end Cutoff

/-! ### Relative seam-compatible families -/

variable [T2Space M] [LocallyCompactSpace M] {EΛ HΛ : Type*} [NormedAddCommGroup EΛ]
  [NormedSpace ℝ EΛ] [TopologicalSpace HΛ] {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ]
  [ChartedSpace HΛ Λ]
  {K₀ K₁ : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hK₀ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap))
  (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
  (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K₀ l p v) =
      K₀ l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  (hK₀c : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K₀ l p))
  {U : Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hU : IsOpen U)
  (hK₁ : ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      r.2.2 (K₁ r.1 r.2).toLinearMap.toContinuousLinearMap)
    {r | (r.1, suspensionCover φ r.2) ∈ U})
  (hs₁ : ∀ l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ U →
    K₁ l (p.1 + (1, 0), p.2) = K₁ l p)
  (ht₁ : ∀ l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ U →
    ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (K₁ l p v) =
      K₁ l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  (hK₁c : ∀ l p, (l, suspensionCover φ p) ∈ U →
    (hσn.symplecticFormAt p.2).Compatible (K₁ l p))

omit [FiniteDimensional ℝ E] in
/-- The parametrized covering map $`(\lambda, p) \mapsto (\lambda, q(p))` is smooth. -/
private theorem contMDiff_prodMap_suspensionCover :
    ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I))) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ (r.1, suspensionCover φ r.2)) :=
  contMDiff_fst.prodMk ((isLocalDiffeomorph_suspensionCover φ).contMDiff.comp contMDiff_snd)

include hK₀ hs₀ ht₀ hK₀c hU hK₁ hs₁ ht₁ hK₁c in
/-- *Relative seam-compatible families.* Let $`K_0(\lambda)` be a background family of vertical
structures, jointly smooth in $`(\lambda, ((s, t), x))`, periodic in $`s`, seam-compatible and
{lean}`σ`-compatible, and let $`K_1(\lambda)` be a prescribed family with these properties over the
preimage of an open set $`U \subseteq \Lambda \times X_{\varphi}`. For a smooth cutoff
$`\rho : \Lambda \times X_{\varphi} \to [0, 1]` with topological support in {lean}`U`, there is a
family $`K(\lambda)` with all these properties everywhere, equal to {lean}`K₁` where the pulled back
cutoff is one and to {lean}`K₀` where it vanishes, and equal to {lean}`K₀` wherever {lean}`K₁`
already is.
-/
theorem exists_verticalFamily_eq_of_cutoff (ρ : Λ × (UnitAddCircle × SmoothMappingTorus φ) → ℝ)
    (hρ : ∀ y, ρ y ∈ Icc 0 1) (hsρ : ContMDiff (IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I))) 𝓘(ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ U) :
    ∃ K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l (p : (ℝ × ℝ) × M), K l (p.1 + (1, 0), p.2) = K l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I φ.symm p.2 (K l p v) =
          K l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p)) ∧
      (∀ l p, ρ (l, suspensionCover φ p) = 1 → K l p = K₁ l p) ∧
      (∀ l p, ρ (l, suspensionCover φ p) = 0 → K l p = K₀ l p) ∧
      (∀ l p, ((l, suspensionCover φ p) ∈ U → K₁ l p = K₀ l p) → K l p = K₀ l p) := by
  -- Pull the open set and the cutoff back along the covering map, where they are invariant
  -- under the deck transformations.
  have hcov := contMDiff_prodMap_suspensionCover (Λ := Λ) (IΛ := IΛ) (φ := φ)
  exact exists_verticalFamily_eq_of_invariant_cutoff hσn (Φ := fun _ ↦ φ)
    (V := {r | (r.1, suspensionCover φ r.2) ∈ U}) hK₀c hK₁c
    (fun r ↦ ρ (r.1, suspensionCover φ r.2)) (fun _ ↦ hρ _) hK₀ hs₀ ht₀
    (hU.preimage hcov.continuous) (fun l p ↦ by simp only [mem_ofPred_eq, suspensionCover_add_fst])
    (fun l p ↦ by simp only [mem_ofPred_eq, suspensionCover_add_snd_symm]) hK₁ hs₁ ht₁
    (hsρ.comp hcov) ((tsupport_comp_subset_preimage ρ hcov.continuous).trans fun _ hr ↦ hsupp hr)
    (fun l p ↦ by simp only [suspensionCover_add_fst])
    (fun l p ↦ by simp only [suspensionCover_add_snd_symm])

include hK₀ hs₀ ht₀ hK₀c hU hK₁ hs₁ ht₁ hK₁c in
/-- *Relative seam-compatible families on closed regions.* With the hypotheses of
{name}`exists_verticalFamily_eq_of_cutoff`, on a Hausdorff second-countable finite-dimensional
parameter manifold and for a second-countable {lean}`M`, let $`A \subseteq U` be a closed set of
$`\Lambda \times X_{\varphi}`. There is a jointly smooth, periodic, seam-compatible and
{lean}`σ`-compatible family $`K(\lambda)` equal to the prescribed family {lean}`K₁` over {lean}`A`
and to the background {lean}`K₀` outside {lean}`U`, and equal to {lean}`K₀` wherever {lean}`K₁`
already is.
-/
theorem exists_verticalFamily_eqOn [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ] [T2Space Λ]
    [SecondCountableTopology Λ] [SecondCountableTopology M]
    {A : Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hA : IsClosed A) (hAU : A ⊆ U) :
    ∃ K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l (p : (ℝ × ℝ) × M), K l (p.1 + (1, 0), p.2) = K l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I φ.symm p.2 (K l p v) =
          K l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p)) ∧
      (∀ l p, (l, suspensionCover φ p) ∈ A → K l p = K₁ l p) ∧
      (∀ l p, (l, suspensionCover φ p) ∉ U → K l p = K₀ l p) ∧
      (∀ l p, ((l, suspensionCover φ p) ∈ U → K₁ l p = K₀ l p) → K l p = K₀ l p) := by
  have : LocallyCompactSpace HΛ := IΛ.locallyCompactSpace
  have : LocallyCompactSpace Λ := ChartedSpace.locallyCompactSpace HΛ Λ
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (ModelProd ℝ H) := inferInstanceAs (LocallyCompactSpace (ℝ × H))
  have : LocallyCompactSpace (SmoothMappingTorus φ) :=
    ChartedSpace.locallyCompactSpace (ModelProd ℝ H) _
  obtain ⟨ρ, hsρ, hρ, hsupp, hone⟩ :=
    hA.exists_contMDiff_tsupport_subset_eq_one_iff (I := IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I))) hU hAU
  obtain ⟨K, hK, hs, ht, hc, hloc, hbg, heq⟩ := exists_verticalFamily_eq_of_cutoff hσn hK₀ hs₀ ht₀
    hK₀c hU hK₁ hs₁ ht₁ hK₁c ρ hρ hsρ hsupp
  refine ⟨K, hK, hs, ht, hc, fun l p h ↦ hloc l p ((hone _).mp h), fun l p h ↦ hbg l p ?_, heq⟩
  exact Function.notMem_support.mp fun h' ↦ h (hsupp (subset_tsupport ρ h'))

include hU hK₁ hs₁ ht₁ hK₁c in
/-- *Relative seam-compatible families over the seam path construction.* With the hypotheses of
{name}`exists_verticalFamily_eqOn` on the prescribed family {lean}`K₁`, take as background the
seam-compatible families built from a smooth family $`J_0(\lambda)` of {lean}`σ`-compatible
structures on {lean}`M` ({name}`TauCeti.SmoothMappingTorus.seamFamily`), for a {lean}`σ` preserved
by {lean}`φ`. There is a jointly smooth, periodic, seam-compatible and {lean}`σ`-compatible family
equal to {lean}`K₁` over {lean}`A` and, outside {lean}`U`, to the Cayley path from
$`(\varphi^k)^* J_0(\lambda)` to $`(\varphi^{k + 1})^* J_0(\lambda)` on each time interval
$`[k, k + 1]`; in particular to $`J_0(\lambda)` there for $`|t| \le 1/3`. It also equals the seam
family wherever {lean}`K₁` does. -/
theorem exists_verticalFamily_eqOn_seamFamily [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ]
    [T2Space Λ] [SecondCountableTopology Λ] [SecondCountableTopology M]
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) {J₀ : Λ → SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ l, σ.Compatible (J₀ l))
    (hJ₀s : ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Λ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((J₀ q.1).toEndomorphism q.2)))
    {A : Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hA : IsClosed A) (hAU : A ⊆ U) :
    ∃ K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l (p : (ℝ × ℝ) × M), K l (p.1 + (1, 0), p.2) = K l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I φ.symm p.2 (K l p v) =
          K l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p)) ∧
      (∀ l p, (l, suspensionCover φ p) ∈ A → K l p = K₁ l p) ∧
      (∀ l p, (l, suspensionCover φ p) ∉ U → K l p = seamFamily hσ (hJ₀ l) p) ∧
      (∀ l p, ((l, suspensionCover φ p) ∈ U → K₁ l p = seamFamily hσ (hJ₀ l) p) →
        K l p = seamFamily hσ (hJ₀ l) p) :=
  exists_verticalFamily_eqOn hσn (contMDiff_seamFamily_family hσ hJ₀ hJ₀s)
    (fun l ↦ seamFamily_add_fst hσ (hJ₀ l)) (fun l ↦ mfderiv_symm_seamFamily hσ (hJ₀ l))
    (fun l ↦ compatible_seamFamily hσ (hJ₀ l) hσn) hU hK₁ hs₁ ht₁ hK₁c hA hAU

include hK₀ hs₀ ht₀ hK₀c hU hK₁ hs₁ ht₁ hK₁c in
/-- *Compatible block structures with prescribed vertical part.* Let {lean}`φ` preserve {lean}`σ`.
With the hypotheses of {name}`exists_verticalFamily_eqOn`, there is a family $`J(\lambda)` of almost
complex structures on $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, jointly smooth
in $`(\lambda, y)` and each compatible with $`\Omega = ds \land dt + \sigma_v`, which in the
coordinates $`(s, t, x)` sends $`a \partial_s + b \partial_t + v` to
$`-b \partial_s + a \partial_t + K_1(\lambda, ((s, t), x))(v)` over the closed set {lean}`A`, and to
$`-b \partial_s + a \partial_t + K_0(\lambda, ((s, t), x))(v)` outside {lean}`U` and wherever
$`K_1(\lambda)` is $`K_0(\lambda)`. Every $`J(\lambda)` sends $`\partial_s` to the suspension vector
field. -/
theorem exists_suspensionAlmostComplexStructure_eqOn [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ]
    [T2Space Λ] [SecondCountableTopology Λ] [SecondCountableTopology M]
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    {A : Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hA : IsClosed A) (hAU : A ⊆ U) :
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
      (∀ l (s t : ℝ) (x : M), (l, ((s : UnitAddCircle), mk φ t x)) ∈ A →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₁ l ((s, t), x) v)))) ∧
      (∀ l (s t : ℝ) (x : M), (l, ((s : UnitAddCircle), mk φ t x)) ∉ U →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₀ l ((s, t), x) v)))) ∧
      (∀ l (s t : ℝ) (x : M),
        ((l, ((s : UnitAddCircle), mk φ t x)) ∈ U → K₁ l ((s, t), x) = K₀ l ((s, t), x)) →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₀ l ((s, t), x) v)))) := by
  obtain ⟨K, hK, hs, ht, hc, hloc, hbg, heq⟩ := exists_verticalFamily_eqOn hσn hK₀ hs₀ ht₀ hK₀c hU
    hK₁ hs₁ ht₁ hK₁c hA hAU
  refine ⟨fun l ↦ suspensionAlmostComplexStructure φ
      (hK.comp (contMDiff_const.prodMk contMDiff_id)) (hs l) (ht l),
    contMDiff_suspensionAlmostComplexStructure_family φ hK hs ht,
    fun l ↦ compatible_suspensionAlmostComplexStructure φ _ _ _ hσn (hc l),
    fun l ↦ suspensionAlmostComplexStructure_apply_symm_one_zero φ _ _ _, ?_, ?_, ?_⟩
  · intro l s t x h a b v
    refine (suspensionAlmostComplexStructure_mk φ _ _ _ s t x a b v).trans ?_
    dsimp only [id]
    rw [hloc l ((s, t), x) (by rwa [suspensionCover_apply])]
  · intro l s t x h a b v
    refine (suspensionAlmostComplexStructure_mk φ _ _ _ s t x a b v).trans ?_
    dsimp only [id]
    rw [hbg l ((s, t), x) (by rwa [suspensionCover_apply])]
  · intro l s t x h a b v
    refine (suspensionAlmostComplexStructure_mk φ _ _ _ s t x a b v).trans ?_
    dsimp only [id]
    rw [heq l ((s, t), x) fun hU ↦ h (by rwa [suspensionCover_apply] at hU)]

end TauCeti.SmoothMappingTorus
