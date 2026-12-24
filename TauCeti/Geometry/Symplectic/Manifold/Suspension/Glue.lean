/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.ParameterFace
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing prescriptions that agree on overlaps for seam-compatible families

Let $`\varphi` be a diffeomorphism of a finite-dimensional manifold $`M` with nondegenerate two-form
$`\sigma`, let $`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its
mapping torus and $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`, with covering map
$`q : (\mathbb{R} \times \mathbb{R}) \times M \to X_{\varphi}`, $`((s, t), x) \mapsto ([s], [t, x])`
({name}`TauCeti.SmoothMappingTorus.suspensionCover`). Block almost complex structures on
$`X_{\varphi}` descend from _vertical families_ $`K_{(s,t),x}` of complex structures on $`T_x M`
which are smooth, periodic in $`s` and satisfy the seam identity
$`d\varphi^{-1} \circ K_{((s, t), x)} = K_{((s, t + 1), \varphi^{-1}(x))} \circ d\varphi^{-1}`
({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`).

The relative constructions of {module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Prescribed`
and {module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.ParameterFace` take _one_ prescribed
family over _one_ open set. In practice the data come in pieces: a family $`K(i)` for each closed
parameter face $`F(i)` or each closed spatial region, given over an open neighbourhood $`U(i)` of
it, with the pieces agreeing wherever two neighbourhoods overlap. This file glues such pieces into
one prescribed family over $`\bigcup i, U i` and then applies the relative constructions to it.

The glued family is $`K(i)` over $`U(i)`, which is well defined because of the agreement on
overlaps, and an arbitrary fallback family outside $`\bigcup i, U i`. It is smooth over
$`\bigcup i, U i` because smoothness is local and each $`U(i)` is open, and it is periodic,
seam-compatible and $`\sigma`-compatible there because each $`K(i)` is so over $`U(i)` and each
$`U(i)` is invariant under the deck transformations
({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_iUnion`). For a locally finite family of
closed sets $`A i \subseteq U i`, the union $`\bigcup i, A i` is closed, so the relative
constructions give a jointly smooth, periodic, seam-compatible and $`\sigma`-compatible family equal
to $`K(i)` over each $`A(i)` and to the background outside $`\bigcup i, U i`:

* for closed regions $`A(i)` of $`\Lambda \times X_{\varphi}`, which may be parameter faces
  $`F \times X_{\varphi}`, spatial regions $`\Lambda \times C` or any mixture
  ({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn_iUnion`), together with the
  descended $`\Omega`-compatible block structures on $`X_{\varphi}`
  ({forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn_iUnion`);
* for closed sets $`F(i)` of parameters, such as closed faces of a compact parameter manifold with
  corners, for a diffeomorphism $`\Phi(\lambda)` varying with the parameter and without separation
  or countability assumptions on $`M`
  ({forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_iUnion`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_iUnion`: prescribed families over
  deck-invariant open sets of $`\Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)` which
  agree on overlaps glue to one prescribed family over the union.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_eqOn_iUnion`: relative seam-compatible
  families with prescribed values on a locally finite family of closed regions of
  $`\Lambda \times X_{\varphi}`.
* {forward}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn_iUnion`: the
  descended compatible block structures on $`X_{\varphi}` with these prescribed vertical parts.
* {forward}`TauCeti.SmoothMappingTorus.exists_verticalFamily_family_eqOn_iUnion`: relative
  parametrized seam-compatible families with prescribed values on a locally finite family of closed
  sets of parameters.

## Implementation notes

Mathlib's {name}`Set.iUnionLift` glues functions on the pieces of a cover with a fixed codomain.
Here the value at $`p` is a complex structure on $`T_{p_2} M`, so the codomain depends on the point,
and the glued family is built directly by choosing a piece containing each point.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 4.1 (relative extension of compatible structures).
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
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} (hσn : σ.IsNondegenerate)
  {Λ : Type*} {EΛ HΛ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ] [TopologicalSpace HΛ]
  {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ] [ChartedSpace HΛ Λ] {ι : Type*}

/-! ### Gluing on the covering space -/

section Cover

variable {Φ : Λ → M ≃ₘ⟮I, I⟯ M}
  (K₀ : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))
  (V : ι → Set (Λ × ((ℝ × ℝ) × M)))
  (K : ι → Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))

open Classical in
/-- The family equal to $`K(i)` over $`V(i)`, and to {lean}`K₀` outside {lean}`⋃ i, V i`. It is well
defined when the families $`K(i)` agree on the overlaps of the sets $`V(i)`. -/
private def gluedFamily (l : Λ) (p : (ℝ × ℝ) × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  if h : ∃ i, (l, p) ∈ V i then K h.choose l p else K₀ l p

variable {K₀ V K}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace Λ] in
private theorem gluedFamily_of_mem
    (hagree : ∀ i j l p, (l, p) ∈ V i → (l, p) ∈ V j → K i l p = K j l p)
    {i : ι} {l : Λ} {p : (ℝ × ℝ) × M} (h : (l, p) ∈ V i) :
    gluedFamily K₀ V K l p = K i l p := by
  have h' : ∃ j, (l, p) ∈ V j := ⟨i, h⟩
  rw [gluedFamily, dite_eq_left h']
  exact hagree _ _ _ _ h'.choose_spec h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace Λ] in
private theorem gluedFamily_of_notMem {l : Λ} {p : (ℝ × ℝ) × M} (h : (l, p) ∉ ⋃ i, V i) :
    gluedFamily K₀ V K l p = K₀ l p := by
  rw [gluedFamily, dite_eq_right fun ⟨i, hi⟩ ↦ h (mem_iUnion.2 ⟨i, hi⟩)]

variable (K₀) in
include hσn in
/-- *Gluing prescribed vertical families.* Let $`\Phi(\lambda)` be diffeomorphisms of {lean}`M`, and
let $`K(i, \lambda)` be families of vertical structures, each jointly smooth in
$`(\lambda, ((s, t), x))`, periodic in $`s`, satisfying the seam identity of $`\Phi(\lambda)` and
{lean}`σ`-compatible over an open set
$`V i \subseteq \Lambda \times ((\mathbb{R} \times \mathbb{R}) \times M)` which is mapped into
itself by the deck transformations $`((s, t), x) \mapsto ((s + 1, t), x)` and
$`((s, t), x) \mapsto ((s, t + 1), \Phi(\lambda)^{-1}(x))`. If the families agree on the overlaps of
these sets, there is one family $`L(\lambda)` with all these properties over {lean}`⋃ i, V i`, equal
to $`K(i)` over each $`V(i)` and to a given family {lean}`K₀` outside {lean}`⋃ i, V i`. -/
theorem exists_verticalFamily_iUnion (hV : ∀ i, IsOpen (V i))
    (hVs : ∀ i l (p : (ℝ × ℝ) × M), (l, p) ∈ V i → (l, (p.1 + (1, 0), p.2)) ∈ V i)
    (hVt : ∀ i l (p : (ℝ × ℝ) × M), (l, p) ∈ V i → (l, (p.1 + (0, 1), (Φ l).symm p.2)) ∈ V i)
    (hK : ∀ i, ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K i r.1 r.2).toLinearMap.toContinuousLinearMap) (V i))
    (hs : ∀ i l (p : (ℝ × ℝ) × M), (l, p) ∈ V i → K i l (p.1 + (1, 0), p.2) = K i l p)
    (ht : ∀ i l (p : (ℝ × ℝ) × M), (l, p) ∈ V i →
      ∀ v : TangentSpace I p.2, mfderiv I I (Φ l).symm p.2 (K i l p v) =
        K i l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hc : ∀ i l p, (l, p) ∈ V i → (hσn.symplecticFormAt p.2).Compatible (K i l p))
    (hagree : ∀ i j l p, (l, p) ∈ V i → (l, p) ∈ V j → K i l p = K j l p) :
    ∃ L : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap) (⋃ i, V i) ∧
      (∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ ⋃ i, V i → L l (p.1 + (1, 0), p.2) = L l p) ∧
      (∀ l (p : (ℝ × ℝ) × M), (l, p) ∈ ⋃ i, V i →
        ∀ v : TangentSpace I p.2, mfderiv I I (Φ l).symm p.2 (L l p v) =
          L l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v)) ∧
      (∀ l p, (l, p) ∈ ⋃ i, V i → (hσn.symplecticFormAt p.2).Compatible (L l p)) ∧
      (∀ i l p, (l, p) ∈ V i → L l p = K i l p) ∧
      (∀ l p, (l, p) ∉ ⋃ i, V i → L l p = K₀ l p) := by
  refine ⟨gluedFamily K₀ V K, ?_, ?_, ?_, ?_, fun i l p h ↦ gluedFamily_of_mem hagree h,
    fun l p h ↦ gluedFamily_of_notMem h⟩
  · -- Near a point of `V i`, the glued family is `K i`, which is smooth on the open set `V i`.
    intro r hr
    obtain ⟨i, hi⟩ := mem_iUnion.1 hr
    refine (((hK i) r hi).contMDiffAt ((hV i).mem_nhds hi)).congr_of_eventuallyEq ?_
      |>.contMDiffWithinAt
    filter_upwards [(hV i).mem_nhds hi] with r' hr'
    rw [gluedFamily_of_mem hagree hr']
  · intro l p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [gluedFamily_of_mem hagree (hVs i l p hi), gluedFamily_of_mem hagree hi, hs i l p hi]
  · intro l p hp v
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [gluedFamily_of_mem hagree (hVt i l p hi), gluedFamily_of_mem hagree hi]
    exact ht i l p hi v
  · intro l p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [gluedFamily_of_mem hagree hi]
    exact hc i l p hi

end Cover

/-! ### Prescriptions on closed regions of $`\Lambda \times X_{\varphi}` -/

section Region

variable [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {K₀ : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {U : ι → Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))}
  {K : ι → Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hU : ∀ i, IsOpen (U i))
  (hK : ∀ i, ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      r.2.2 (K i r.1 r.2).toLinearMap.toContinuousLinearMap)
    {r | (r.1, suspensionCover φ r.2) ∈ U i})
  (hs : ∀ i l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ U i →
    K i l (p.1 + (1, 0), p.2) = K i l p)
  (ht : ∀ i l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ U i →
    ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (K i l p v) =
      K i l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  (hc : ∀ i l p, (l, suspensionCover φ p) ∈ U i →
    (hσn.symplecticFormAt p.2).Compatible (K i l p))
  (hagree : ∀ i j l p, (l, suspensionCover φ p) ∈ U i → (l, suspensionCover φ p) ∈ U j →
    K i l p = K j l p)

include hU hK hs ht hc hagree in
/-- Prescriptions over open sets $`U(i)` of $`\Lambda \times X_{\varphi}` which agree on overlaps
glue to one prescription over {lean}`⋃ i, U i`, equal to $`K(i)` over each $`U(i)` and to {lean}`K₀`
outside the union. -/
private theorem exists_prescribedFamily_iUnion :
    ∃ L : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (L r.1 r.2).toLinearMap.toContinuousLinearMap)
        {r | (r.1, suspensionCover φ r.2) ∈ ⋃ i, U i} ∧
      (∀ l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ ⋃ i, U i →
        L l (p.1 + (1, 0), p.2) = L l p) ∧
      (∀ l (p : (ℝ × ℝ) × M), (l, suspensionCover φ p) ∈ ⋃ i, U i →
        ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (L l p v) =
          L l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (l, suspensionCover φ p) ∈ ⋃ i, U i →
        (hσn.symplecticFormAt p.2).Compatible (L l p)) ∧
      (∀ i l p, (l, suspensionCover φ p) ∈ U i → L l p = K i l p) ∧
      (∀ l p, (l, suspensionCover φ p) ∉ ⋃ i, U i → L l p = K₀ l p) := by
  have hcov : Continuous fun r : Λ × ((ℝ × ℝ) × M) ↦ (r.1, suspensionCover φ r.2) :=
    continuous_fst.prodMk
      ((isLocalDiffeomorph_suspensionCover φ).contMDiff.continuous.comp continuous_snd)
  -- The preimages of the sets `U i` in `Λ × ((ℝ × ℝ) × M)` are open and deck-invariant.
  have hpre : (⋃ i, {r : Λ × ((ℝ × ℝ) × M) | (r.1, suspensionCover φ r.2) ∈ U i}) =
      {r | (r.1, suspensionCover φ r.2) ∈ ⋃ i, U i} := by
    ext r
    simp only [mem_iUnion, mem_ofPred_eq]
  obtain ⟨L, hL, hLs, hLt, hLc, hLK, hL₀⟩ :=
    exists_verticalFamily_iUnion hσn (Φ := fun _ ↦ φ) K₀
      (V := fun i ↦ {r | (r.1, suspensionCover φ r.2) ∈ U i}) (K := K)
      (fun i ↦ (hU i).preimage hcov)
      (fun i l p h ↦ by rwa [mem_ofPred_eq, suspensionCover_add_fst])
      (fun i l p h ↦ by rwa [mem_ofPred_eq, suspensionCover_add_snd_symm]) hK hs ht hc
      (fun i j l p ↦ hagree i j l p)
  refine ⟨L, hpre ▸ hL, fun l p h ↦ hLs l p (hpre ▸ h), fun l p h ↦ hLt l p (hpre ▸ h),
    fun l p h ↦ hLc l p (hpre ▸ h), hLK, fun l p h ↦ hL₀ l p (hpre ▸ h)⟩

variable (hK₀ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap))
  (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
  (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K₀ l p v) =
      K₀ l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  (hK₀c : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K₀ l p))

include hU hK hs ht hc hagree hK₀ hs₀ ht₀ hK₀c in
/-- *Relative seam-compatible families on several closed regions.* Let $`K_0(\lambda)` be a
background family of vertical structures, jointly smooth in $`(\lambda, ((s, t), x))`, periodic in
$`s`, seam-compatible and {lean}`σ`-compatible, on a Hausdorff second-countable finite-dimensional
parameter manifold {lean}`Λ`, for a second-countable {lean}`M`. Let $`K(i, \lambda)` be prescribed
families with these properties over the preimages of open sets
$`U i \subseteq \Lambda \times X_{\varphi}`, agreeing on the preimages of the overlaps, and let
$`A i \subseteq U i` be a locally finite family of closed sets, for instance closed parameter faces
$`F \times X_{\varphi}` and closed spatial regions $`\Lambda \times C`. There is a jointly smooth,
periodic, seam-compatible and {lean}`σ`-compatible family $`K'(\lambda)` equal to $`K(i)` over each
$`A(i)` and to {lean}`K₀` outside {lean}`⋃ i, U i`, and equal to {lean}`K₀` wherever every $`K(i)`
defined there already is. -/
theorem exists_verticalFamily_eqOn_iUnion [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ]
    [T2Space Λ] [SecondCountableTopology Λ] [SecondCountableTopology M]
    {A : ι → Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hA : ∀ i, IsClosed (A i))
    (hAf : LocallyFinite A) (hAU : ∀ i, A i ⊆ U i) :
    ∃ K' : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2),
      ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          r.2.2 (K' r.1 r.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ l (p : (ℝ × ℝ) × M), K' l (p.1 + (1, 0), p.2) = K' l p) ∧
      (∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
        mfderiv I I φ.symm p.2 (K' l p v) =
          K' l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ∧
      (∀ l p, (hσn.symplecticFormAt p.2).Compatible (K' l p)) ∧
      (∀ i l p, (l, suspensionCover φ p) ∈ A i → K' l p = K i l p) ∧
      (∀ l p, (l, suspensionCover φ p) ∉ ⋃ i, U i → K' l p = K₀ l p) ∧
      (∀ l p, (∀ i, (l, suspensionCover φ p) ∈ U i → K i l p = K₀ l p) → K' l p = K₀ l p) := by
  obtain ⟨L, hL, hLs, hLt, hLc, hLK, -⟩ := exists_prescribedFamily_iUnion hσn hU hK hs ht hc hagree
    (K₀ := K₀)
  obtain ⟨K', hK', hs', ht', hc', hloc, hbg, heq⟩ := exists_verticalFamily_eqOn hσn hK₀ hs₀ ht₀ hK₀c
    (isOpen_iUnion hU) hL hLs hLt hLc (hAf.isClosed_iUnion hA) (iUnion_mono hAU)
  refine ⟨K', hK', hs', ht', hc', fun i l p h ↦ ?_, hbg, fun l p h ↦ heq l p fun hp ↦ ?_⟩
  · rw [hloc l p (mem_iUnion.2 ⟨i, h⟩), hLK i l p (hAU i h)]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [hLK i l p hi, h i hi]

include hU hK hs ht hc hagree hK₀ hs₀ ht₀ hK₀c in
/-- *Compatible block structures with vertical parts prescribed on several closed regions.* Let
{lean}`φ` preserve {lean}`σ`. With the hypotheses of {name}`exists_verticalFamily_eqOn_iUnion`,
there is a family $`J(\lambda)` of almost complex structures on
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, jointly smooth in $`(\lambda, y)` and
each compatible with $`\Omega = ds \land dt + \sigma_v`, which in the coordinates $`(s, t, x)` sends
$`a \partial_s + b \partial_t + v` to
$`-b \partial_s + a \partial_t + K(i, \lambda, ((s, t), x))(v)` over each closed set $`A(i)`, and to
$`-b \partial_s + a \partial_t + K_0(\lambda, ((s, t), x))(v)` outside {lean}`⋃ i, U i` and wherever
every $`K(i, \lambda)` defined there is $`K_0(\lambda)`. Every $`J(\lambda)` sends $`\partial_s` to
the suspension vector field. -/
theorem exists_suspensionAlmostComplexStructure_eqOn_iUnion [IsManifold IΛ ∞ Λ]
    [FiniteDimensional ℝ EΛ] [T2Space Λ] [SecondCountableTopology Λ] [SecondCountableTopology M]
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    {A : ι → Set (Λ × (UnitAddCircle × SmoothMappingTorus φ))} (hA : ∀ i, IsClosed (A i))
    (hAf : LocallyFinite A) (hAU : ∀ i, A i ⊆ U i) :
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
      (∀ i l (s t : ℝ) (x : M), (l, ((s : UnitAddCircle), mk φ t x)) ∈ A i →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K i l ((s, t), x) v)))) ∧
      (∀ l (s t : ℝ) (x : M), (l, ((s : UnitAddCircle), mk φ t x)) ∉ ⋃ i, U i →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₀ l ((s, t), x) v)))) ∧
      (∀ l (s t : ℝ) (x : M),
        (∀ i, (l, ((s : UnitAddCircle), mk φ t x)) ∈ U i →
          K i l ((s, t), x) = K₀ l ((s, t), x)) →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₀ l ((s, t), x) v)))) := by
  obtain ⟨L, hL, hLs, hLt, hLc, hLK, -⟩ := exists_prescribedFamily_iUnion hσn hU hK hs ht hc hagree
    (K₀ := K₀)
  obtain ⟨J, hJ, hJc, hJs, hloc, hbg, heq⟩ := exists_suspensionAlmostComplexStructure_eqOn hσn hK₀
    hs₀ ht₀ hK₀c (isOpen_iUnion hU) hL hLs hLt hLc hσ (hAf.isClosed_iUnion hA) (iUnion_mono hAU)
  refine ⟨J, hJ, hJc, hJs, fun i l s t x h ↦ ?_, hbg, fun l s t x h ↦ heq l s t x fun hp ↦ ?_⟩
  · rw [← hLK i l ((s, t), x) (by rw [suspensionCover_apply]; exact hAU i h)]
    exact hloc l s t x (mem_iUnion.2 ⟨i, h⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [hLK i l ((s, t), x) (by rwa [suspensionCover_apply]), h i hi]

end Region

/-! ### Prescriptions on closed sets of parameters -/

section Parameter

variable [IsManifold IΛ ∞ Λ] [FiniteDimensional ℝ EΛ] [T2Space Λ] [SigmaCompactSpace Λ]
  {Φ : Λ → M ≃ₘ⟮I, I⟯ M}
  {K : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hK : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K l p))
  {W : ι → Set Λ} {L : ι → Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hL : ∀ i, ∀ l ∈ W i, ∀ p, (hσn.symplecticFormAt p.2).Compatible (L i l p))

include hK hL in
/-- *Parametrized seam-compatible vertical families with values prescribed on several closed sets of
parameters.* Let $`\Phi l` be diffeomorphisms of {lean}`M` and let $`K(l)` be a family, over a
Hausdorff σ-compact finite-dimensional manifold {lean}`Λ`, of {lean}`σ`-compatible vertical families
on $`(\mathbb{R} \times \mathbb{R}) \times M`, jointly smooth in $`(l, ((s, t), x))`, periodic in
$`s` and satisfying the seam identity of $`\Phi l`. Let $`L(i, l)` be families with these properties
for the parameters $`l` in open sets $`W(i)`, with $`L(i, l) = L(j, l)` for $`l \in W i \cap W j`,
and let $`F i \subseteq W i` be a locally finite family of closed sets, for instance the closed
faces of a compact manifold with corners. There is a family $`K'(l)` with these properties for every
$`l`, which is $`L(i, l)` for $`l \in F i`, is $`K(l)` for $`l` outside {lean}`⋃ i, W i`, and agrees
with $`K(l)` at every point where every $`L(i, l)` defined there does. -/
theorem exists_verticalFamily_family_eqOn_iUnion
    (hKs : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (K r.1 r.2).toLinearMap.toContinuousLinearMap))
    (hKp : ∀ l p, K l (p.1 + (1, 0), p.2) = K l p)
    (hKt : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (K l p v) =
        K l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hW : ∀ i, IsOpen (W i)) {F : ι → Set Λ} (hF : ∀ i, IsClosed (F i)) (hFf : LocallyFinite F)
    (hFW : ∀ i, F i ⊆ W i)
    (hLs : ∀ i, ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (L i r.1 r.2).toLinearMap.toContinuousLinearMap) (W i ×ˢ univ))
    (hLp : ∀ i, ∀ l ∈ W i, ∀ p, L i l (p.1 + (1, 0), p.2) = L i l p)
    (hLt : ∀ i, ∀ l ∈ W i, ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I (Φ l).symm p.2 (L i l p v) =
        L i l (p.1 + (0, 1), (Φ l).symm p.2) (mfderiv I I (Φ l).symm p.2 v))
    (hagree : ∀ i j, ∀ l ∈ W i, l ∈ W j → L i l = L j l) :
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
      (∀ i, ∀ l ∈ F i, K' l = L i l) ∧
      (∀ l ∉ ⋃ i, W i, K' l = K l) ∧
      (∀ l p, (∀ i, l ∈ W i → L i l p = K l p) → K' l p = K l p) := by
  -- Glue over the deck-invariant open sets `W i × ((ℝ × ℝ) × M)`.
  obtain ⟨L', hL's, hL'p, hL't, hL'c, hL'L, -⟩ := exists_verticalFamily_iUnion hσn (Φ := Φ) K
    (V := fun i ↦ W i ×ˢ univ) (K := L) (fun i ↦ (hW i).prod isOpen_univ)
    (fun _ _ _ h ↦ ⟨h.1, mem_univ _⟩) (fun _ _ _ h ↦ ⟨h.1, mem_univ _⟩) hLs
    (fun i l p h ↦ hLp i l h.1 p) (fun i l p h ↦ hLt i l h.1 p) (fun i l p h ↦ hL i l h.1 p)
    (fun i j l p hi hj ↦ congr_fun (hagree i j l hi.1 hj.1) p)
  have hmem {l : Λ} (hl : l ∈ ⋃ i, W i) (p : (ℝ × ℝ) × M) : (l, p) ∈ ⋃ i, W i ×ˢ univ := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hl
    exact mem_iUnion.2 ⟨i, hi, mem_univ _⟩
  obtain ⟨K', hK's, hK'p, hK't, hK'c, hloc, hbg, heq⟩ :=
    exists_verticalFamily_family_eqOn hσn hK L' (fun l hl p ↦ hL'c l p (hmem hl p)) hKs hKp hKt
      (isOpen_iUnion hW) (hFf.isClosed_iUnion hF) (iUnion_mono hFW)
      (hL's.mono fun r hr ↦ hmem (mem_prod.1 hr).1 r.2) (fun l hl p ↦ hL'p l p (hmem hl p))
      (fun l hl p ↦ hL't l p (hmem hl p))
  refine ⟨K', hK's, hK'p, hK't, hK'c, fun i l hl ↦ ?_, hbg, fun l p h ↦ heq l p fun hl ↦ ?_⟩
  · rw [hloc l (mem_iUnion.2 ⟨i, hl⟩)]
    exact funext fun p ↦ hL'L i l p ⟨hFW i hl, mem_univ _⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hl
    rw [hL'L i l p ⟨hi, mem_univ _⟩, h i hi]

end Parameter

end TauCeti.SmoothMappingTorus
