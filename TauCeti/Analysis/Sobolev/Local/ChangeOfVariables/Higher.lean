/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Reflection
public import TauCeti.Analysis.Sobolev.Local.Wkp
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Sobolev.Local.Coordinates
import TauCeti.Analysis.Sobolev.Local.Locality
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of variables of every order in local Sobolev classes

Let $`U` and $`V` be open subsets of $`\mathbb{C}`, let $`1 \le p \le \infty` and $`k \ge 1`, and
let $`\Phi` be $`C^k` on $`U` with invertible derivative there, mapping $`U` into $`V`. For maps
into a finite-dimensional real normed space, precomposition with $`\Phi` maps
$`W^{k,p}_{\mathrm{loc}}(V)` into $`W^{k,p}_{\mathrm{loc}}(U)`
({forward}`TauCeti.MemWkpLoc.comp_contDiffOn`). For an open partial homeomorphism that is $`C^k` in
both directions this is an equivalence between the classes on its target and on its source
({forward}`TauCeti.memWkpLoc_comp_openPartialHomeomorph_iff`).

The same holds for the half-disc classes
$`W^{k,p}_{\mathrm{loc}}(U \cap \{0 \le \operatorname{im}\})`, whose $`L^p` bounds reach the real
axis, when $`\Phi` is $`C^k` with invertible derivative on the open set $`U` and maps
$`U \cap \{0 \le \operatorname{im}\}` into $`V \cap \{0 \le \operatorname{im}\}`
({forward}`TauCeti.MemWkpLoc.comp_contDiffOn_halfPlane`). A diffeomorphism between half-discs
preserving the real axis has this form once it is extended to a $`C^k` map with invertible
derivative on an open neighbourhood of the closed half-disc.

## The argument

The class is checked locally ({name}`TauCeti.memWkpLoc_iff_locally`), and by the inverse function
theorem $`\Phi` is injective near each point of $`U`. Where $`\Phi` is injective, on a relatively
compact open $`W \Subset U` the derivatives of $`\Phi` of orders $`1` through $`k` are bounded and
its Jacobian is bounded below on $`\operatorname{closure}(W)`
({name}`TauCeti.Wkp.IsChangeOfVariables.exists_of_isCompact_closure`), so precomposition with
$`\Phi` is the bounded operator {name}`TauCeti.Wkp.compL` from $`W^{k,p}(V')` to $`W^{k,p}(W)`, for
an open $`V' \Subset V` containing $`\Phi(\operatorname{closure}(W))`. For real functions, the
comparison {name}`TauCeti.memWkpLoc_iff_forall_wkp` of the local class with the spaces $`W^{k,p}(W)`
then gives the invariance; vector-valued maps are handled in coordinates
({name}`Module.Basis.memWkpLoc_iff`).

For half-discs the property is checked locally ({name}`TauCeti.memWkpLoc_iff_locally`). Near a point
whose image lies on the real axis, the higher-order reflection
{name}`TauCeti.MemWkpLoc.planarReflection_higherReflectionCoeff_ball` extends $`u` to a disc centred
on the axis ({name}`TauCeti.MemWkpLoc.exists_ball_extension`); the open case applies to the
extension, which agrees with $`u` on the closed upper half-plane, where $`\Phi` takes its values.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.comp_contDiffOn`: invariance under $`C^k` changes of variables.
* {forward}`TauCeti.memWkpLoc_comp_openPartialHomeomorph_iff`: invariance under $`C^k`
  diffeomorphisms.
* {forward}`TauCeti.MemWkpLoc.comp_contDiffOn_halfPlane`,
  {forward}`TauCeti.memWkpLoc_comp_openPartialHomeomorph_halfPlane_iff`: the half-disc versions.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1.
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 3.41 (invariance under
  $`C^k` diffeomorphisms).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {k : ℕ} {Φ : ℂ → ℂ}

/-! ### Open planar domains -/

section Open

/-- The real case of {forward}`TauCeti.MemWkpLoc.comp_contDiffOn` for an injective {lean}`Φ`. -/
private theorem MemWkpLoc.comp_contDiffOn_injOn_real [Fact (1 ≤ p)] (hk : 1 ≤ k)
    {U V : Opens ℂ} {u : ℂ → ℝ} (hu : MemWkpLoc p V k u) (hΦ : ContDiffOn ℝ k Φ U)
    (hinj : InjOn Φ U) (hdet : ∀ z ∈ (U : Set ℂ), (fderiv ℝ Φ z).det ≠ 0)
    (hmaps : MapsTo Φ U V) : MemWkpLoc p U k (fun z => u (Φ z)) := by
  refine memWkpLoc_of_forall_wkp fun W hWc hWU => ?_
  have hK : IsCompact (Φ '' closure (W : Set ℂ)) :=
    hWc.image_of_continuousOn (hΦ.continuousOn.mono hWU)
  obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ := exists_open_between_and_isCompact_closure hK V.isOpen
    (by rintro _ ⟨z, hz, rfl⟩; exact hmaps (hWU hz))
  obtain ⟨v, hv⟩ := hu.exists_wkp (W := ⟨V', hV'o⟩) hV'c hV'V
  exact Wkp.exists_value_ae_eq_comp_of_isCompact_closure (V := ⟨V', hV'o⟩)
    U.isOpen hΦ le_rfl (by exact_mod_cast hk) (hinj.mono (subset_closure.trans hWU))
    (fun z hz => hdet z (hWU hz)) hWc hWU
    (fun z hz => hKV' ⟨z, subset_closure hz, rfl⟩) hv

variable [FiniteDimensional ℝ F]

/-- *Change of variables of every order.* Let $`1 \le p \le \infty` and $`k \ge 1`, and let
{lean}`Φ` be $`C^k` on an open set $`U \subseteq \mathbb{C}` with invertible derivative there,
mapping {lean}`U` into an open set {lean}`V`. For a map {lean}`u` into a finite-dimensional space,
$`u \in W^{k,p}_{\mathrm{loc}}(V)` implies $`u \circ \Phi \in W^{k,p}_{\mathrm{loc}}(U)`. -/
theorem MemWkpLoc.comp_contDiffOn [Fact (1 ≤ p)] (hk : 1 ≤ k)
    {U V : Opens ℂ} {u : ℂ → F} (hu : MemWkpLoc p V k u) (hΦ : ContDiffOn ℝ k Φ U)
    (hdet : ∀ z ∈ (U : Set ℂ), (fderiv ℝ Φ z).det ≠ 0)
    (hmaps : MapsTo Φ U V) : MemWkpLoc p U k (fun z => u (Φ z)) := by
  have b := Module.finBasis ℝ F
  rw [b.memWkpLoc_iff] at hu ⊢
  refine fun i => memWkpLoc_iff_locally.2 fun z hz => ?_
  -- By the inverse function theorem `Φ` is injective on an open neighbourhood of `z` in `U`.
  obtain ⟨Θ, hΘ, hzΘ, hΘU, -⟩ := ContDiffOn.exists_openPartialHomeomorph hΦ U.isOpen hz
    (by exact_mod_cast hk)
    (e := (LinearMap.equivOfDetNeZero _ (hdet z hz)).toContinuousLinearEquiv) rfl
  refine ⟨Θ.source, mem_nhdsWithin_of_mem_nhds (Θ.open_source.mem_nhds hzΘ), ?_⟩
  exact (hu i).comp_contDiffOn_injOn_real (U := ⟨_, Θ.open_source⟩) hk (hΦ.mono hΘU)
    (hΘ ▸ Θ.injOn) (fun y hy => hdet y (hΘU hy)) fun y hy => hmaps (hΘU hy)

/-- *Invariance under $`C^k` diffeomorphisms.* For an open partial homeomorphism {lean}`e` of
$`\mathbb{C}` that is $`C^k` in both directions, $`k \ge 1`, and $`1 \le p \le \infty`, a map
{lean}`u` into a finite-dimensional space satisfies $`u \circ e \in W^{k,p}_{\mathrm{loc}}` on
{lean}`e.source` exactly when $`u \in W^{k,p}_{\mathrm{loc}}` on {lean}`e.target`. -/
theorem memWkpLoc_comp_openPartialHomeomorph_iff [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ k e e.source)
    (he' : ContDiffOn ℝ k e.symm e.target) {u : ℂ → F} :
    MemWkpLoc p e.source k (fun z => u (e z)) ↔ MemWkpLoc p e.target k u := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hk
  refine ⟨fun h => ?_, fun h => MemWkpLoc.comp_contDiffOn (U := ⟨_, e.open_source⟩)
    (V := ⟨_, e.open_target⟩) hk h he
    (fun y hy => e.det_fderiv_ne_zero_of_contDiffOn he he' hk0 hy)
    e.mapsTo⟩
  have h' := MemWkpLoc.comp_contDiffOn (U := ⟨_, e.open_target⟩) (V := ⟨_, e.open_source⟩) hk h
    he' (fun y hy => e.symm.det_fderiv_ne_zero_of_contDiffOn he' he hk0 hy)
    e.symm.mapsTo
  exact h'.congr_ae (ae_restrict_of_forall_mem e.open_target.measurableSet
    fun y hy => by simp only [e.right_inv hy])

end Open

/-! ### Half-discs -/

section HalfPlane

variable [FiniteDimensional ℝ F]

/-- *Change of variables on half-discs.* Let $`1 \le p \le \infty` and $`k \ge 1`, and let {lean}`Φ`
be $`C^k` on an open set $`U \subseteq \mathbb{C}` with invertible derivative there, mapping
$`U \cap \{0 \le \operatorname{im}\}` into $`V \cap \{0 \le \operatorname{im}\}` for an open
{lean}`V`. For a map {lean}`u` into a finite-dimensional space, {lean}`u` in the half-disc class
$`W^{k,p}_{\mathrm{loc}}(V \cap \{0 \le \operatorname{im}\})` implies
$`u \circ \Phi \in W^{k,p}_{\mathrm{loc}}(U \cap \{0 \le \operatorname{im}\})`. A diffeomorphism
between half-discs that preserves the real axis satisfies the mapping hypothesis; the regularity and
Jacobian hypotheses ask for an extension of it to an open set {lean}`U` containing the half-disc. -/
theorem MemWkpLoc.comp_contDiffOn_halfPlane [Fact (1 ≤ p)] (hk : 1 ≤ k)
    {U V : Opens ℂ} {u : ℂ → F} (hu : MemWkpLoc p ((V : Set ℂ) ∩ {z | 0 ≤ z.im}) k u)
    (hΦ : ContDiffOn ℝ k Φ U) (hdet : ∀ z ∈ (U : Set ℂ), (fderiv ℝ Φ z).det ≠ 0)
    (hmaps : MapsTo Φ ((U : Set ℂ) ∩ {z | 0 ≤ z.im}) ((V : Set ℂ) ∩ {z | 0 ≤ z.im})) :
    MemWkpLoc p ((U : Set ℂ) ∩ {z | 0 ≤ z.im}) k (fun z => u (Φ z)) := by
  refine memWkpLoc_iff_locally.2 fun z hz => ?_
  obtain ⟨hzV, hz0⟩ := hmaps hz
  obtain ⟨r, hr, v, hv, hvu⟩ := hu.exists_ball_extension Fact.out V.isOpen hzV hz0
  set O : Opens ℂ := ⟨U ∩ Φ ⁻¹' ball (Φ z) r, hΦ.continuousOn.isOpen_inter_preimage U.isOpen
    isOpen_ball⟩
  have hvO := hv.comp_contDiffOn (U := O) (V := ⟨_, isOpen_ball⟩) hk
    (hΦ.mono inter_subset_left) (fun y hy => hdet y hy.1) fun y hy => hy.2
  refine ⟨((U : Set ℂ) ∩ {z | 0 ≤ z.im}) ∩ O, inter_mem_nhdsWithin _ (O.isOpen.mem_nhds ?_), ?_⟩
  · exact ⟨hz.1, by simpa using hr⟩
  · refine (hvO.mono inter_subset_right).congr_ae (ae_restrict_of_forall_mem
      ((U.isOpen.measurableSet.inter (measurableSet_le measurable_const
        Complex.measurable_im)).inter O.isOpen.measurableSet) fun y hy => ?_)
    exact hvu _ hy.2.2 (hmaps hy.1).2

/-- *Invariance of the half-disc classes under $`C^k` diffeomorphisms.* Let {lean}`e` be an open
partial homeomorphism of $`\mathbb{C}` that is $`C^k` in both directions, $`k \ge 1`, mapping
{lean}`e.source ∩ {z | 0 ≤ z.im}` into the closed upper half-plane, with inverse mapping
{lean}`e.target ∩ {z | 0 ≤ z.im}` into it. For $`1 \le p \le \infty` and a map {lean}`u` into a
finite-dimensional space, $`u \circ e \in W^{k,p}_{\mathrm{loc}}` on the part of {lean}`e.source` in
$`\{0 \le \operatorname{im}\}` exactly when $`u \in W^{k,p}_{\mathrm{loc}}` on the part of
{lean}`e.target` in $`\{0 \le \operatorname{im}\}`. -/
theorem memWkpLoc_comp_openPartialHomeomorph_halfPlane_iff [Fact (1 ≤ p)]
    (hk : 1 ≤ k) (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ k e e.source)
    (he' : ContDiffOn ℝ k e.symm e.target)
    (hmaps : ∀ z ∈ e.source, 0 ≤ z.im → 0 ≤ (e z).im)
    (hmaps' : ∀ z ∈ e.target, 0 ≤ z.im → 0 ≤ (e.symm z).im) {u : ℂ → F} :
    MemWkpLoc p (e.source ∩ {z | 0 ≤ z.im}) k (fun z => u (e z)) ↔
      MemWkpLoc p (e.target ∩ {z | 0 ≤ z.im}) k u := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hk
  refine ⟨fun h => ?_, fun h => MemWkpLoc.comp_contDiffOn_halfPlane
    (U := ⟨_, e.open_source⟩) (V := ⟨_, e.open_target⟩) hk h he
    (fun y hy => e.det_fderiv_ne_zero_of_contDiffOn he he' hk0 hy)
    fun z hz => ⟨e.map_source hz.1, hmaps z hz.1 hz.2⟩⟩
  have h' := MemWkpLoc.comp_contDiffOn_halfPlane (U := ⟨_, e.open_target⟩)
    (V := ⟨_, e.open_source⟩) hk h he'
    (fun y hy => e.symm.det_fderiv_ne_zero_of_contDiffOn he' he hk0 hy)
    fun z hz => ⟨e.map_target hz.1, hmaps' z hz.1 hz.2⟩
  exact h'.congr_ae (ae_restrict_of_forall_mem (e.open_target.measurableSet.inter
    (measurableSet_le measurable_const Complex.measurable_im)) fun y hy => by
      simp only [e.right_inv hy.1])

end HalfPlane

end TauCeti
