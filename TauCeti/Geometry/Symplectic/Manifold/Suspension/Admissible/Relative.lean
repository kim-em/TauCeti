/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Relative
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Admissible.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Block structures of a symplectic suspension relative to parameter faces and spatial regions

Let $`\varphi` be a diffeomorphism of a finite-dimensional manifold $`M` preserving a nondegenerate
two-form $`\sigma`, let $`Y_{\varphi}` be its smooth mapping torus, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \sigma_v`. Fix $`n \le \infty`. The block $`C^n` almost complex structures
on $`X_{\varphi}` with $`\omega_v`-compatible vertical part
({name}`TauCeti.SmoothMappingTorus.compatibleBlockStructures`) act as an $`\omega_v`-compatible
complex structure on the vertical bundle $`V`, send $`\partial_s` to the suspension field $`T` and
$`T` to $`-\partial_s`. With the $`C^n` topology on almost complex structures they form a
contractible space
({name}`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_frameTopology`). This
file proves the relative forms of this statement, for prescriptions on closed regions of
$`X_{\varphi}` and on closed faces of a parameter space.

Two block structures agree at a point of $`X_{\varphi}` exactly when their vertical parts do
({name}`TauCeti.SmoothMappingTorus.blockOfCompatible_apply_inj`), and taking block structures is a
homeomorphism onto the block structures for the $`C^n` topologies
({name}`TauCeti.SmoothMappingTorus.blockOfCompatibleHomeomorph`). So the Cayley
homotopies of complex structures on $`V` relative to parameters and to regions of the base
({name}`TauCeti.Bundle.compatibleCayleyHomotopy`) carry over to block structures:

* *Spatial regions.* For a block structure $`J_0` with $`\omega_v`-compatible vertical part and any
  set $`C \subseteq X_{\varphi}`, the block structures with $`\omega_v`-compatible vertical part
  that agree with $`J_0` on $`C` form a contractible space; this is
  {name}`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_eqOn_frameTopology`,
  in the file on contractibility.
* *Parameter faces.* Two continuous families $`f`, $`g` of such block structures over a parameter
  space $`X` are joined by a homotopy through such block structures which is stationary at every
  parameter $`p` with $`f(p) = g(p)`, for instance on a closed face of $`X` on which both families
  take the prescribed values, and which keeps at every time the common value of $`f(p)` and $`g(p)`
  at each point of $`X_{\varphi}` where they agree
  ({forward}`TauCeti.SmoothMappingTorus.exists_homotopyRel_compatibleBlockStructures`).

The homotopy statement concerns families that are continuous into the $`C^n` topology. Smooth
constructions with parameters, such as the cutoff construction
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Prescribed")}`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn`),
produce instead families $`J(p)` of smooth almost complex structures that are jointly smooth in the
parameter and the point of $`X_{\varphi}`. Such a family, if each $`J(p)` sends $`\partial_s` to
$`T` and is compatible with $`\Omega`, consists of block structures with $`\omega_v`-compatible
vertical part ({name}`TauCeti.SmoothMappingTorus.toContMDiff_mem_compatibleBlockStructures`), and
joint $`C^n` regularity makes it continuous into the $`C^n` topology
({forward}`TauCeti.SmoothMappingTorus.continuous_toContMDiff_compatibleBlockStructures`), by the
continuity of jointly $`C^n` families of sections
({name}`ContMDiffSection.continuous_frameTopology_of_contMDiff`). So two such families over a
parameter manifold are joined by a homotopy of block structures which is stationary where they agree
and keeps their common values on $`X_{\varphi}`
({forward}`TauCeti.SmoothMappingTorus.exists_homotopy_compatibleBlockStructures_of_contMDiff`). No
$`\varphi`-invariant structure, no σ-compactness and no compactness of $`M` is used.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.exists_homotopyRel_compatibleBlockStructures`: two continuous
  families of such block structures are homotopic through such block structures relative to the
  parameters where they agree, keeping their common values on $`X_{\varphi}`.
* {forward}`TauCeti.SmoothMappingTorus.continuous_toContMDiff_compatibleBlockStructures`: a jointly
  $`C^n` family of smooth block structures compatible with $`\Omega` is a continuous family of block
  $`C^n` structures with $`\omega_v`-compatible vertical part.
* {forward}`TauCeti.SmoothMappingTorus.exists_homotopy_compatibleBlockStructures_of_contMDiff`: two
  such jointly $`C^n` families are homotopic through such block structures relative to the
  parameters where they agree, keeping their common values on $`X_{\varphi}`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Sections 2.6 and 4.1 (contractibility of spaces of compatible complex
  structures, and compatible structures with prescribed values on a closed set).
* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  symplectic mapping tori).
-/

public noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {n : ℕ∞}

attribute [local instance] instFiberBundleSuspensionVerticalSubspace
  instVectorBundleSuspensionVerticalSubspace instIsManifoldTopAddOne
  instContMDiffVectorBundleSuspensionVerticalSubspace

variable {κ : Type*}
  (e' : κ → Trivialization ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
    (π ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU' : ∀ j, (U' j : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e' j).baseSet)

variable {X : Type*} [TopologicalSpace X]

/-- *Families of block structures are homotopic relative to faces and regions.* Let {lean}`σ` be a
nondegenerate two-form preserved by {lean}`φ` and let $`n \le \infty`. For the $`C^n` topology of
any covering frame system of the tangent endomorphism bundle of $`X_{\varphi}`, any two continuous
families {lean}`f`, {lean}`g` over {lean}`X` of block $`C^n` almost complex structures with
$`\omega_v`-compatible vertical part are joined by a homotopy through such block structures which is
stationary at every parameter $`p` with $`f(p) = g(p)`, and which at every time and parameter $`p`
agrees with $`f(p)` at each point of $`X_{\varphi}` where $`f(p)` and $`g(p)` agree. -/
theorem exists_homotopyRel_compatibleBlockStructures (hσn : σ.IsNondegenerate)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ∀ f g : C(X, compatibleBlockStructures (hσ := hσ) φ n hσn),
      ∃ H : f.HomotopyRel g {p | f p = g p}, ∀ t p q,
        (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q =
          (g p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q →
        (H (t, p) : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q =
          (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q := by
  intro _ f g
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  -- Taking block structures identifies the compatible structures on `V` with the block structures;
  -- run the Cayley homotopy between the vertical parts of the two families and carry it back.
  let Φ := blockOfCompatibleHomeomorph (hσ := hσ) (n := n) e₀ U₀ hU₀ e' U' hU' hσn hcover hcover'
  have hΦ (S) : (Φ S : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn S :=
    coe_blockOfCompatibleHomeomorph_apply e₀ U₀ hU₀ e' U' hU' hσn hcover hcover' S
  let H := Bundle.compatibleCayleyHomotopy e₀ U₀ hU₀ hcover
    (Φ.symm.toContinuousMap.comp f) (Φ.symm.toContinuousMap.comp g)
  have hset : {p | ((Φ.symm.toContinuousMap.comp f) p : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) =
      (Φ.symm.toContinuousMap.comp g) p} = {p | f p = g p} := by
    ext p
    exact Subtype.val_inj.trans Φ.symm.injective.eq_iff
  rw [← hset]
  let H' := (H.compContinuousMap Φ.toContinuousMap).cast
    (ContinuousMap.ext fun p ↦ Φ.apply_symm_apply (f p))
    (ContinuousMap.ext fun p ↦ Φ.apply_symm_apply (g p))
  have hH' (x) : H' x = Φ (H x) :=
    (ContinuousMap.HomotopyRel.cast_apply _ _ _ x).trans
      (ContinuousMap.HomotopyRel.compContinuousMap_apply _ _ x)
  refine ⟨H', fun t p q hpq ↦ ?_⟩
  -- At a point where `f p` and `g p` agree, so do their vertical parts, and the Cayley homotopy
  -- keeps that common value.
  have hf : (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn (Φ.symm (f p)) :=
    (blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn hcover
      hcover' (f p)).symm
  have hg : (g p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn (Φ.symm (g p)) :=
    (blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn hcover
      hcover' (g p)).symm
  rw [hf, hg, blockOfCompatible_apply_inj] at hpq
  rw [hH', hΦ, hf]
  exact blockOfCompatible_apply_inj.2 (Bundle.compatibleCayleyHomotopy_apply_of_eq e₀ U₀ hU₀
    hcover (Φ.symm.toContinuousMap.comp f) (Φ.symm.toContinuousMap.comp g) t p hpq)

/-! ### Jointly smooth families of block structures -/

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP n P]

/-- *Jointly $`C^n` families of block structures are continuous.* Let {lean}`σ` be nondegenerate and
$`n \le \infty`. Let $`J(p)` be smooth almost complex structures on $`X_{\varphi}`, indexed by a
$`C^n` manifold {lean}`P`, such that $`(p, y) \mapsto J p y` is $`C^n` from $`P \times X_{\varphi}`
to the total space of the tangent endomorphism bundle, and such that each $`J(p)` sends
$`\partial_s` to the suspension vector field $`T` and is compatible with
$`\Omega = ds \land dt + \sigma_v`. Then, viewed as block $`C^n` structures with
$`\omega_v`-compatible vertical part, they depend continuously on $`p` for the $`C^n` topology of
any frame system. -/
theorem continuous_toContMDiff_compatibleBlockStructures (hσn : σ.IsNondegenerate)
    {J : P → SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) n
      (fun z : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
          (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) z.2
          ((J z.1).toEndomorphism z.2)))
    (hs : ∀ p q, J p q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hc : ∀ p, (suspensionForm φ σ hσ).Compatible (J p)) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    Continuous fun p ↦ (⟨(J p).toContMDiff n,
      toContMDiff_mem_compatibleBlockStructures hσn (hs p) (hc p)⟩ :
        compatibleBlockStructures (hσ := hσ) φ n hσn) := by
  intro _
  refine Continuous.subtype_mk ?_ _
  exact ContMDiffAlmostComplexStructure.continuous_frameTopology_of_contMDiff e' U' hU'
    (J := fun p ↦ (J p).toContMDiff n)
    (by simpa only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using hJ)

/-- *Jointly $`C^n` families of block structures are homotopic relative to faces and regions.* Let
{lean}`σ` be nondegenerate and $`n \le \infty`, and let $`J_0 p` and $`J_1 p` be two families of
smooth almost complex structures on $`X_{\varphi}` over a $`C^n` manifold {lean}`P`, each jointly
$`C^n` on $`P \times X_{\varphi}`, sending $`\partial_s` to the suspension vector field $`T` and
compatible with $`\Omega = ds \land dt + \sigma_v`. For the $`C^n` topology of any covering frame
system, there is a homotopy $`H(t, p)` from {lean}`J₀` to {lean}`J₁` through block $`C^n` structures
with $`\omega_v`-compatible vertical part which, at every time and parameter $`p`, agrees with
$`J_0 p` at each point of $`X_{\varphi}` where $`J_0 p` and $`J_1 p` agree. In particular it is
stationary at every parameter where the two families agree, for instance on a closed face of
{lean}`P` on which both take prescribed values, and it keeps the common value on any region of
$`X_{\varphi}` where they agree. -/
theorem exists_homotopy_compatibleBlockStructures_of_contMDiff (hσn : σ.IsNondegenerate)
    (hcover' : ∀ q, ∃ j, q ∈ U' j)
    {J₀ J₁ : P → SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ₀ : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) n
      (fun z : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
          (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) z.2
          ((J₀ z.1).toEndomorphism z.2)))
    (hJ₁ : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) n
      (fun z : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
          (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) z.2
          ((J₁ z.1).toEndomorphism z.2)))
    (hs₀ : ∀ p q, J₀ p q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hs₁ : ∀ p q, J₁ p q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hc₀ : ∀ p, (suspensionForm φ σ hσ).Compatible (J₀ p))
    (hc₁ : ∀ p, (suspensionForm φ σ hσ).Compatible (J₁ p)) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ∃ H : C(unitInterval × P, compatibleBlockStructures (hσ := hσ) φ n hσn),
      (∀ p, (H (0, p) : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
        (UnitAddCircle × SmoothMappingTorus φ)) = (J₀ p).toContMDiff n) ∧
      (∀ p, (H (1, p) : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
        (UnitAddCircle × SmoothMappingTorus φ)) = (J₁ p).toContMDiff n) ∧
      ∀ t p q, J₀ p q = J₁ p q →
        (H (t, p) : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
          (UnitAddCircle × SmoothMappingTorus φ)) q = J₀ p q := by
  intro _
  obtain ⟨H, hH⟩ := exists_homotopyRel_compatibleBlockStructures e' U' hU' hσn hcover'
    ⟨_, continuous_toContMDiff_compatibleBlockStructures e' U' hU' hσn hJ₀ hs₀ hc₀⟩
    ⟨_, continuous_toContMDiff_compatibleBlockStructures e' U' hU' hσn hJ₁ hs₁ hc₁⟩
  refine ⟨H.toContinuousMap, fun p ↦ congrArg Subtype.val (H.apply_zero p),
    fun p ↦ congrArg Subtype.val (H.apply_one p), fun t p q h ↦ ?_⟩
  -- Viewing a smooth structure at regularity `n` leaves its values unchanged.
  simpa only [ContinuousMap.coe_mk, SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    ContinuousMap.HomotopyWith.coe_toContinuousMap] using hH t p q (by
      simpa only [ContinuousMap.coe_mk,
        SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using h)

end Family

end TauCeti.SmoothMappingTorus
