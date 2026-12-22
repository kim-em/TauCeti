/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.CommonStage
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.OfDirected
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation spectrum of a directed colimit of rings

Let $`(A_i, t_{ij})` be a directed system of commutative rings over a directed preorder $`\iota`,
and let $`\varphi_i : A_i \to L` be compatible ring homomorphisms
($`\varphi_j \circ t_{ij} = \varphi_i`) exhibiting $`L` as the colimit: every element of $`L` comes
from some stage, and two elements of a stage with the same image in $`L` become equal at a later
stage. This holds for Mathlib's {name (scope := "Mathlib.Algebra.Colimit.Ring")}`Ring.DirectLimit`
with its canonical maps.

Then pulling back along the $`\varphi_i` identifies $`\operatorname{Spv}(L)` with the inverse limit
of the spaces $`\operatorname{Spv}(A_i)` along the maps $`\operatorname{comap}(t_{ij})`, realised as
the subspace of compatible families in the product $`\prod_i \operatorname{Spv}(A_i)`:

```
Spv L ≃ₜ {w ∈ ∏ᵢ Spv Aᵢ | comap tᵢⱼ (wⱼ) = wᵢ for all i ≤ j}.
```

The comparison is a topological embedding as soon as every element of $`L` comes from some stage
({forward}`TauCeti.ValuationSpectrum.isEmbedding_pi_comap`): two elements of $`L` lift to a common
stage, so a point of $`\operatorname{Spv}(L)` is determined by its pullbacks, and every basic open
$`\operatorname{Spv}(L)(f/s)` is the preimage of a basic open of a single stage. Its image is the
set of compatible families ({forward}`TauCeti.ValuationSpectrum.range_pi_comap`): a compatible
family glues to a point of $`\operatorname{Spv}(L)` by {name}`TauCeti.ValuationSpectrum.ofDirected`,
the second colimit condition making the comparison of two lifts independent of the stage.

This is the valuation-spectrum layer of the description of the adic spectrum of a colimit of
Huber pairs as the inverse limit of the adic spectra of the stages.

## Main results

* {forward}`TauCeti.ValuationSpectrum.isEmbedding_pi_comap`:
  $`\operatorname{Spv}(L) \to \prod_i \operatorname{Spv}(A_i)` is an embedding.
* {forward}`TauCeti.ValuationSpectrum.range_pi_comap`: its image is the set of compatible families.
* {forward}`TauCeti.ValuationSpectrum.directLimitHomeomorph`: the resulting homeomorphism of
  $`\operatorname{Spv}(L)` onto the compatible families.

## References

* K. S. Kedlaya, R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  §2.6, Remark 2.6.3.
* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, §7.2, Remark 7.11(1).
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology

variable {ι : Type*} [Preorder ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} {L : Type*} [CommRing L] {φ : ∀ i, A i →+* L}

/-- Pulling back along $`\varphi_j` and then along $`t_{ij}` is pulling back along $`\varphi_i`. -/
theorem comap_comap_of_comp_eq (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    {i j : ι} (h : i ≤ j) (v : Spv L) : comap (t i j h) (comap (φ j) v) = comap (φ i) v := by
  rw [comap_comap]
  exact congrArg (comap · v) (RingHom.ext (hφt i j h))

variable [IsDirectedOrder ι] (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
  (hcover : ∀ x : L, ∃ i a, φ i a = x)

include hφt hcover in
/-- *The valuation spectrum of a colimit embeds into the product of the spectra of the stages.* If
every element of {lean}`L` comes from some stage of a directed system with compatible maps
$`\varphi_i : A_i \to L`, then $`v \mapsto (\operatorname{comap}(\varphi_i, v))_i` is a topological
embedding $`\operatorname{Spv}(L) \to \prod_i \operatorname{Spv}(A_i)`. -/
theorem isEmbedding_pi_comap : IsEmbedding fun (v : Spv L) i ↦ comap (φ i) v := by
  classical
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (continuous_pi fun i ↦ continuous_comap (φ i))) ?_⟩, fun v w h ↦ ?_⟩
  · rw [instTopologicalSpace_eq_generateFrom]
    refine le_generateFrom fun U ⟨x, y, hU⟩ ↦ ?_
    obtain ⟨i, g, hg⟩ := DirectLimit.exists_lift hφt hcover {x, y}
    obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : A i, φ i a = x ∧ φ i b = y :=
      ⟨g x, g y, hg x (by simp), hg y (by simp)⟩
    refine isOpen_induced_iff.mpr ⟨(fun w : ∀ i, Spv (A i) ↦ w i) ⁻¹' basicOpen a b,
      (isOpen_basicOpen a b).preimage (continuous_apply i), ?_⟩
    rw [hU, ← comap_preimage_basicOpen]
    rfl
  · refine ext' fun x y ↦ ?_
    obtain ⟨i, g, hg⟩ := DirectLimit.exists_lift hφt hcover {x, y}
    obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : A i, φ i a = x ∧ φ i b = y :=
      ⟨g x, g y, hg x (by simp), hg y (by simp)⟩
    rw [← comap_vle, ← comap_vle, congr_fun h i]

variable [DirectedSystem A fun i j h ↦ t i j h]
  (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)

include hφt hcover hker in
/-- *The compatible families are exactly the pullbacks of points of the colimit.* For a directed
system $`(A_i, t_{ij})` with colimit {lean}`L`, the image of
$`v \mapsto (\operatorname{comap}(\varphi_i, v))_i` is the set of families $`(w_i)` with
$`\operatorname{comap}(t_{ij}, w_j) = w_i` for all $`i \le j`. -/
theorem range_pi_comap :
    Set.range (fun (v : Spv L) i ↦ comap (φ i) v) =
      {w : ∀ i, Spv (A i) | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i} := by
  refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨v, rfl⟩ i j h
    exact comap_comap_of_comp_eq hφt h v
  have hdir : Directed (· ≤ ·) fun i ↦ (φ i).range := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, fun _ ⟨a, ha⟩ ↦ ⟨t i k hik a, (hφt i k hik a).trans ha⟩,
      fun _ ⟨a, ha⟩ ↦ ⟨t j k hjk a, (hφt j k hjk a).trans ha⟩⟩
  have hcompat : ∀ i j (a b : A i) (a' b' : A j), φ i a = φ j a' → φ i b = φ j b' →
      (w i).toValuativeRel.vle a b → (w j).toValuativeRel.vle a' b' := by
    intro i j a b a' b' ha hb hab
    obtain ⟨k, hik, hjk, hak, hbk⟩ := DirectLimit.exists_eq_eq_of_eq_eq hφt hker ha hb
    rw [← hw i k hik, comap_vle, hak, hbk] at hab
    rwa [← hw j k hjk, comap_vle]
  exact ⟨ofDirected φ hcompat hdir fun x ↦ (hcover x).imp fun i ⟨a, ha⟩ ↦ ⟨a, ha⟩,
    funext fun i ↦ comap_ofDirected φ hcompat hdir _ i⟩

/-- *The valuation spectrum of a directed colimit is the inverse limit of the valuation spectra.*
Pulling back along the maps $`\varphi_i : A_i \to L` of a colimit of a directed system of rings is a
homeomorphism of {lean}`Spv L` onto the space of compatible families of points of the
$`\operatorname{Spv}(A_i)`.
-/
noncomputable def directLimitHomeomorph :
    Spv L ≃ₜ {w : ∀ i, Spv (A i) | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i} :=
  (isEmbedding_pi_comap hφt hcover).toHomeomorph.trans
    (Homeomorph.setCongr (range_pi_comap hφt hcover hker))

/-- The {lean}`i`-th coordinate of {name}`directLimitHomeomorph` is the pullback along $`\varphi_i`.
-/
@[simp]
theorem directLimitHomeomorph_apply_coe (v : Spv L) (i : ι) :
    (directLimitHomeomorph hφt hcover hker v : ∀ i, Spv (A i)) i = comap (φ i) v :=
  (rfl)

/-- The point of {lean}`Spv L` glued from a compatible family pulls back to the {lean}`i`-th member
of the family along $`\varphi_i`. -/
@[simp]
theorem comap_directLimitHomeomorph_symm_apply
    (w : {w : ∀ i, Spv (A i) | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i}) (i : ι) :
    comap (φ i) ((directLimitHomeomorph hφt hcover hker).symm w) = (w : ∀ i, Spv (A i)) i := by
  rw [← directLimitHomeomorph_apply_coe hφt hcover hker, Homeomorph.apply_symm_apply]

end TauCeti.ValuationSpectrum
