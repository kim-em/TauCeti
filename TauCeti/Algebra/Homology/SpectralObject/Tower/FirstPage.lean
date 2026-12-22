/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import TauCeti.Algebra.Homology.SpectralObject.Image
public import TauCeti.Algebra.Homology.SpectralObject.Tower.Basic
public import TauCeti.CategoryTheory.Subobject.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# The towers of the spectral sequence of a spectral object through the first page

Let $`X` be a spectral object in an abelian category, indexed by a preorder $`\iota`, and let
$`\mathit{data}` be a recipe for spectral sequences starting on the page $`r_0`, such that $`X`
has a spectral sequence for $`\mathit{data}`
({name (full := CategoryTheory.Abelian.SpectralObject.HasSpectralSequence)}`HasSpectralSequence`)
and $`\mathit{data}` satisfies
{name (full := CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore.HasFirstPageComputation)}`HasFirstPageComputation`.
Mathlib's
{name (full := CategoryTheory.Abelian.SpectralObject.spectralSequenceFirstPageXIso)}`spectralSequenceFirstPageXIso`
identifies the object at $`pq` on the page $`r_0` with $`H^n(i_1 \le i_2)`, where
$`n = \operatorname{deg}(pq)`, $`i_1 = i_1(pq)` and $`i_2 = i_2(pq)`. Write $`i_0 = i_0(r, pq)` and
$`i_3 = i_3(r, pq)` for the outer indices on the page $`r`. Through this identification, the cycle
and boundary towers of {module}`TauCeti.Algebra.Homology.SpectralObject.Tower.Basic` are:

* $`Z_r(pq)` is the kernel of the connecting map
  $`\delta : H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i_0 \le i_1)`
  ({forward (full := CategoryTheory.Abelian.SpectralObject.cyclesSubobject_spectralSequence_eq_kernelSubobject_δ)}`SpectralObject.cyclesSubobject_spectralSequence_eq_kernelSubobject_δ`),
  equivalently the image of $`H^n(i_0 \le i_2) \longrightarrow H^n(i_1 \le i_2)`
  ({forward (full := CategoryTheory.Abelian.SpectralObject.cyclesSubobject_spectralSequence_eq_imageSubobject)}`SpectralObject.cyclesSubobject_spectralSequence_eq_imageSubobject`);
* $`B_r(pq)` is the image of the connecting map
  $`\delta : H^{n-1}(i_2 \le i_3) \longrightarrow H^n(i_1 \le i_2)`
  ({forward (full := CategoryTheory.Abelian.SpectralObject.boundariesSubobject_spectralSequence_eq_imageSubobject_δ)}`SpectralObject.boundariesSubobject_spectralSequence_eq_imageSubobject_δ`),
  equivalently the kernel of $`H^n(i_1 \le i_2) \longrightarrow H^n(i_1 \le i_3)`
  ({forward (full := CategoryTheory.Abelian.SpectralObject.boundariesSubobject_spectralSequence_eq_kernelSubobject)}`SpectralObject.boundariesSubobject_spectralSequence_eq_kernelSubobject`).

For $`i \le i_0`, the kernel of $`\delta : H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i \le i_1)` is
contained in $`Z_r(pq)`
({forward (full := CategoryTheory.Abelian.SpectralObject.kernelSubobject_δ_le_cyclesSubobject_spectralSequence)}`SpectralObject.kernelSubobject_δ_le_cyclesSubobject_spectralSequence`);
for {forward_lean}`ι = EInt` and $`i = \bot` it lies in every $`Z_r`.

The indices are given by equations, so that the statements specialize to each recipe with its
explicit indices: for
{forward_lean (ns := CategoryTheory.Abelian.SpectralObject)}`coreE₂Cohomological` at $`(p, q)`,
$`n = p + q`, $`i_0 = q - r + 2`, $`i_1 = q`, $`i_2 = q + 1` and $`i_3 = q + r - 1`; for
{forward_lean (ns := CategoryTheory.Abelian.SpectralObject)}`coreE₂CohomologicalFin l` the clamped
indices $`i_0 = \max(0, q - r + 2)` and $`i_3 = \min(l, q + r - 1)`.

The proof compares the embedding
$`\operatorname{fromE} : E^n(i_0 \le i_1 \le i_2 \le i_3) \longrightarrow H^n(i_1 \le i_3)` with the
first page identification
({forward (full := CategoryTheory.Abelian.SpectralObject.spectralSequenceFirstPageXIso_hom_eq)}`SpectralObject.spectralSequenceFirstPageXIso_hom_eq`,
through
{name (full := CategoryTheory.Abelian.SpectralObject.EIsoH_hom_eq_fromE)}`SpectralObject.EIsoH_hom_eq_fromE`),
and then uses the exact sequences
$`H^n(i_0 \le i_2) \longrightarrow H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i_0 \le i_1)` and
$`H^{n-1}(i_2 \le i_3) \longrightarrow H^n(i_1 \le i_2) \longrightarrow H^n(i_1 \le i_3)` of the
spectral object.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), 1855–1878, Definition 4.5 and Remark 4.6.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits Subobject

variable {C ι κ : Type*} [Category* C] [Abelian C] [Preorder ι] (X : SpectralObject C ι)
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} (data : SpectralSequenceDataCore ι c r₀)
  [data.HasFirstPageComputation] [X.HasSpectralSequence data] (pq : κ)

/-- *The first page identification through the embedding
{name (scope := "TauCeti.Algebra.Homology.SpectralObject.Image")}`CategoryTheory.Abelian.SpectralObject.fromE`
of $`X`.* For any presentation $`i_0 \le i_1 \le i_2 \le i_3` of the indices of {lean}`pq` on the
page {lean}`r₀` (so that $`i_0 = i_1` and $`i_2 = i_3`), the isomorphism
{name}`spectralSequenceFirstPageXIso` onto $`H^n(i_1 \le i_2)` is the identification with
$`E^n(i_0 \le i_1 \le i_2 \le i_3)`, followed by
{name (scope := "TauCeti.Algebra.Homology.SpectralObject.Image")}`CategoryTheory.Abelian.SpectralObject.fromE`
of $`X` into $`H^n(i_1 \le i_3)` and by any morphism of arrows
$`H^n(i_1 \le i_3) \longrightarrow H^n(i_1 \le i_2)`. -/
lemma spectralSequenceFirstPageXIso_hom_eq (i₀ i₁ i₂ i₃ : ι) (h₀ : i₀ = data.i₀ r₀ pq)
    (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r₀ pq) (n : ℤ)
    (hn : n = data.deg pq)
    (ε : mk₁ (homOfLE ((data.le₁₂' pq h₁ h₂).trans (data.le₂₃' r₀ le_rfl pq h₂ h₃))) ⟶
      mk₁ (homOfLE (data.le₁₂' pq h₁ h₂))) :
    (X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).hom =
      (X.spectralSequencePageXIso data r₀ le_rfl pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃
          (n - 1) n (n + 1) hn).hom ≫
        X.fromE (homOfLE (data.le₀₁' r₀ le_rfl pq h₀ h₁)) (homOfLE (data.le₁₂' pq h₁ h₂))
          (homOfLE (data.le₂₃' r₀ le_rfl pq h₂ h₃))
          (homOfLE ((data.le₁₂' pq h₁ h₂).trans (data.le₂₃' r₀ le_rfl pq h₂ h₃))) rfl
          (n - 1) n (n + 1) ≫
        (X.H n).map ε := by
  obtain rfl : i₀ = i₁ := by rw [h₀, h₁, data.hi₀₁]
  obtain rfl : i₃ = i₂ := by rw [h₃, h₂, data.hi₂₃]
  obtain rfl : ε = 𝟙 _ := hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [X.spectralSequenceFirstPageXIso_hom data pq _ _ h₁ h₂ (n - 1) n (n + 1) hn,
    X.EIsoH_hom_eq_fromE _ (n - 1) n (n + 1), Functor.map_id, Category.comp_id]
  -- The two sides differ only in identities against `homOfLE _` and in proofs: morphisms in a
  -- preorder are unique.
  congr 2

/-- *The cycle tower as an image, through the first page.* Through
{name}`spectralSequenceFirstPageXIso`, the cycles $`Z_r(pq)` are the image of the map
$`H^n(i_0 \le i_2) \longrightarrow H^n(i_1 \le i_2)`, where {lean}`i₀ = data.i₀ r pq`,
{lean}`i₁ = data.i₁ pq`, {lean}`i₂ = data.i₂ pq` and {lean}`n = data.deg pq`. -/
theorem cyclesSubobject_spectralSequence_eq_imageSubobject (r : ℤ) (hr : r₀ ≤ r)
    (i₀ i₁ i₂ : ι) (h₀ : i₀ = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequence data).cyclesSubobject pq r hr =
      imageSubobject ((X.H n).map (twoδ₁Toδ₀' i₀ i₁ i₂ (data.le₀₁' r hr pq h₀ h₁)
          (data.le₁₂' pq h₁ h₂)) ≫
        (X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).inv) := by
  subst h₀ h₁ h₂ hn
  let ε : mk₁ (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r₀ pq))) ⟶ mk₁ (homOfLE (data.le₁₂ pq)) :=
    homMk₁ (𝟙 _) (homOfLE (data.hi₂₃ pq).ge) (Subsingleton.elim _ _)
  have hα : X.towerα data pq r hr ≫
      (X.spectralSequenceFirstPageXIso data pq _ _ rfl rfl _ rfl).hom =
        X.fromE (homOfLE ((data.antitone_i₀ r₀ r pq le_rfl hr).trans (data.le₀₁ r₀ pq)))
          (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r₀ pq))
          (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r₀ pq))) rfl
          (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) ≫ (X.H _).map ε := by
    rw [X.spectralSequenceFirstPageXIso_hom_eq data pq _ _ _ _ rfl rfl rfl rfl _ rfl ε,
      towerα_def, Category.assoc, Iso.inv_hom_id_assoc]
    exact X.mapFourδ₁Toδ₀'_fromE_assoc ..
  rw [cyclesSubobject_spectralSequence, ← Category.comp_id (X.towerα data pq r hr),
    ← Iso.hom_inv_id (X.spectralSequenceFirstPageXIso data pq _ _ rfl rfl _ rfl),
    reassoc_of% hα, ← imageSubobject_comp_eq_of_epi
      (X.toE _ _ _ _ rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)),
    X.toE_fromE_assoc _ _ _ _ _ _ _ (data.deg pq - 1) (data.deg pq) (data.deg pq + 1),
    ← Functor.map_comp_assoc]
  -- Morphisms of arrows in a preorder are unique.
  congr 3

/-- *The cycle tower as a kernel of {name}`δ`, through the first page.* Through
{name}`spectralSequenceFirstPageXIso`, the cycles $`Z_r(pq)` are the kernel of the connecting map
$`\delta : H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i_0 \le i_1)`, where {lean}`i₀ = data.i₀ r pq`,
{lean}`i₁ = data.i₁ pq`, {lean}`i₂ = data.i₂ pq` and {lean}`n = data.deg pq`. -/
theorem cyclesSubobject_spectralSequence_eq_kernelSubobject_δ (r : ℤ) (hr : r₀ ≤ r)
    (i₀ i₁ i₂ : ι) (h₀ : i₀ = data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequence data).cyclesSubobject pq r hr =
      kernelSubobject ((X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).hom ≫
        X.δ (homOfLE (data.le₀₁' r hr pq h₀ h₁)) (homOfLE (data.le₁₂' pq h₁ h₂)) n (n + 1)) := by
  rw [X.cyclesSubobject_spectralSequence_eq_imageSubobject data pq r hr i₀ i₁ i₂ h₀ h₁ h₂ n hn]
  exact (X.exact₃ (homOfLE (data.le₀₁' r hr pq h₀ h₁)) (homOfLE (data.le₁₂' pq h₁ h₂)) _ rfl
    n (n + 1)).imageSubobject_comp_inv_eq_kernelSubobject_hom_comp _

/-- *The boundary tower as a kernel, through the first page.* Through
{name}`spectralSequenceFirstPageXIso`, the boundaries $`B_r(pq)` are the kernel of the map
$`H^n(i_1 \le i_2) \longrightarrow H^n(i_1 \le i_3)`, where {lean}`i₁ = data.i₁ pq`,
{lean}`i₂ = data.i₂ pq`, {lean}`i₃ = data.i₃ r pq` and {lean}`n = data.deg pq`. -/
theorem boundariesSubobject_spectralSequence_eq_kernelSubobject (r : ℤ) (hr : r₀ ≤ r)
    (i₁ i₂ i₃ : ι) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequence data).boundariesSubobject pq r hr =
      kernelSubobject ((X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).hom ≫
        (X.H n).map (twoδ₂Toδ₁' i₁ i₂ i₃ (data.le₁₂' pq h₁ h₂) (data.le₂₃' r hr pq h₂ h₃))) := by
  subst h₁ h₂ h₃ hn
  let ε : mk₁ (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r₀ pq))) ⟶ mk₁ (homOfLE (data.le₁₂ pq)) :=
    homMk₁ (𝟙 _) (homOfLE (data.hi₂₃ pq).ge) (Subsingleton.elim _ _)
  have h : (X.spectralSequenceFirstPageXIso data pq _ _ rfl rfl _ rfl).hom ≫
      (X.H (data.deg pq)).map (twoδ₂Toδ₁' (data.i₁ pq) (data.i₂ pq) (data.i₃ r pq)
        (data.le₁₂ pq) (data.le₂₃ r pq)) =
      X.towerβ data pq r hr ≫
        X.fromE (homOfLE (data.le₀₁ r₀ pq)) (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq))
          (homOfLE ((data.le₁₂ pq).trans (data.le₂₃ r pq))) rfl
          (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) := by
    rw [X.spectralSequenceFirstPageXIso_hom_eq data pq _ _ _ _ rfl rfl rfl rfl _ rfl ε,
      towerβ_def, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
      X.mapFourδ₄Toδ₃'_fromE _ _ _ _ _ _ _ _ _ (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)]
    -- Morphisms of arrows in a preorder are unique.
    congr 3
  simp only [boundariesSubobject_spectralSequence, h, kernelSubobject_comp_mono]

/-- *The boundary tower as an image of {name}`δ`, through the first page.* Through
{name}`spectralSequenceFirstPageXIso`, the boundaries $`B_r(pq)` are the image of the connecting map
$`\delta : H^{n-1}(i_2 \le i_3) \longrightarrow H^n(i_1 \le i_2)`, where {lean}`i₁ = data.i₁ pq`,
{lean}`i₂ = data.i₂ pq`, {lean}`i₃ = data.i₃ r pq` and {lean}`n = data.deg pq`. -/
theorem boundariesSubobject_spectralSequence_eq_imageSubobject_δ (r : ℤ) (hr : r₀ ≤ r)
    (i₁ i₂ i₃ : ι) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequence data).boundariesSubobject pq r hr =
      imageSubobject (X.δ (homOfLE (data.le₁₂' pq h₁ h₂)) (homOfLE (data.le₂₃' r hr pq h₂ h₃))
          (n - 1) n ≫ (X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).inv) := by
  rw [X.boundariesSubobject_spectralSequence_eq_kernelSubobject data pq r hr i₁ i₂ i₃ h₁ h₂ h₃ n
    hn]
  exact ((X.exact₁ (homOfLE (data.le₁₂' pq h₁ h₂)) (homOfLE (data.le₂₃' r hr pq h₂ h₃)) _ rfl
    (n - 1) n).imageSubobject_comp_inv_eq_kernelSubobject_hom_comp _).symm

/-- *Kernels of {name}`δ` with a smaller source index lie in every cycle subobject.* For
$`i \le i_0`, through {name}`spectralSequenceFirstPageXIso`, the kernel of the connecting map
$`\delta : H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i \le i_1)` is contained in $`Z_r(pq)`, the
kernel of $`\delta : H^n(i_1 \le i_2) \longrightarrow H^{n+1}(i_0 \le i_1)`, where
$`i_0 = i_0(r, pq)`: the second {name}`δ` is the first one followed by the map
$`H^{n+1}(i \le i_1) \longrightarrow H^{n+1}(i_0 \le i_1)`. For {forward_lean}`ι = EInt` and
$`i = \bot`, this kernel lies in every $`Z_r`, so in their intersection. -/
theorem kernelSubobject_δ_le_cyclesSubobject_spectralSequence (r : ℤ) (hr : r₀ ≤ r)
    (i i₁ i₂ : ι) (hi : i ≤ data.i₀ r pq) (h₁ : i₁ = data.i₁ pq) (h₂ : i₂ = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    kernelSubobject ((X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).hom ≫
        X.δ (homOfLE (hi.trans (data.le₀₁' r hr pq rfl h₁))) (homOfLE (data.le₁₂' pq h₁ h₂))
          n (n + 1)) ≤
      (X.spectralSequence data).cyclesSubobject pq r hr := by
  rw [X.cyclesSubobject_spectralSequence_eq_kernelSubobject_δ data pq r hr _ i₁ i₂ rfl h₁ h₂ n
    hn]
  -- The map `H^{n+1}(i ≤ i₁) ⟶ H^{n+1}(i₀ ≤ i₁)` induced by `i ≤ i₀`.
  let α : mk₁ (homOfLE (hi.trans (data.le₀₁' r hr pq rfl h₁))) ⟶
      mk₁ (homOfLE (data.le₀₁' r hr pq rfl h₁)) :=
    homMk₁ (homOfLE hi) (𝟙 _) (Subsingleton.elim _ _)
  have hnat := X.δ_naturality (homOfLE (hi.trans (data.le₀₁' r hr pq rfl h₁)))
    (homOfLE (data.le₁₂' pq h₁ h₂)) (homOfLE (data.le₀₁' r hr pq rfl h₁))
    (homOfLE (data.le₁₂' pq h₁ h₂)) α (𝟙 _) n (n + 1) rfl
  rw [Functor.map_id, Category.id_comp] at hnat
  simpa only [Category.assoc, ← hnat] using kernelSubobject_comp_le
    ((X.spectralSequenceFirstPageXIso data pq i₁ i₂ h₁ h₂ n hn).hom ≫
      X.δ (homOfLE (hi.trans (data.le₀₁' r hr pq rfl h₁))) (homOfLE (data.le₁₂' pq h₁ h₂))
        n (n + 1)) ((X.H (n + 1)).map α)

end CategoryTheory.Abelian.SpectralObject
