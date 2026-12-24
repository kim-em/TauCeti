/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.DuistermaatHeckman
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Toric.Delzant.Quotient.Darboux
public import TauCeti.Geometry.Toric.Delzant.Volume
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman measure and the volume of the Delzant quotient

Let $`i : N \to_{+} V` be an integral lattice, $`(u, c)` the facet presentation of a Delzant
polytope $`\Delta \subseteq V^*` of dimension $`n = \dim V`, and $`(M_{\Delta}, \omega_{\Delta})`
its Delzant quotient ({name}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u`, $`c`,
{name}`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm`), a compact symplectic manifold of
dimension $`2n` with moment map $`\mu_{\Delta} : M_{\Delta} \to V^*`
({name}`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). This file computes its Duistermaat–Heckman
measure, the pushforward by $`\mu_{\Delta}` of the Liouville measure $`|\omega_{\Delta}^n / n!|`
({name}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure`):

$`(\mu_{\Delta})_* |\omega_{\Delta}^n / n!| = (2\pi)^n \operatorname{vol}|_{\Delta}`

({forward}`TauCeti.Toric.IsDelzant.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm`), where
$`\operatorname{vol}` is the lattice-normalized Lebesgue measure on $`V^*`, for which the weight
lattice has covolume one ({name}`TauCeti.Toric.IsIntegralLattice.dualMeasure`). Taking total masses,
the symplectic volume of $`M_{\Delta}` is $`(2\pi)^n \operatorname{vol}(\Delta)`
({forward}`TauCeti.Toric.IsDelzant.liouvilleMeasure_univ_delzantQuotientSymplecticForm`).

The proof is local over $`\Delta`. At a vertex $`v` with set $`A` of active facets, the vertex chart
({name}`TauCeti.Toric.IsDelzant.vertexDarbouxChart`) identifies the points of $`M_{\Delta}` whose
moment values lie in the open set
$`O_v = \{y \mid c_j < \langle y, u_j \rangle \text{ for every } j \notin A\}` with an open subset
$`W` of $`\mathbb{C}^A`. It pulls $`\omega_{\Delta}` back to the standard form, so it carries the
Liouville measure there to Lebesgue measure on $`W`
({name}`OpenPartialHomeomorph.map_symm_volume_restrict_target`). In the chart the moment map is the
weight model translated to $`v`, $`w \mapsto v + \sum_k \frac{1}{2} |w_k|^2 \varepsilon_k` for the
edge basis $`\varepsilon` dual to the active normals, which pushes Lebesgue measure to $`(2\pi)^n`
times the Haar measure of $`\varepsilon` on the cone $`v + \Sigma_k \mathbb{R}_{\ge0} \varepsilon_k`
({name}`Module.Basis.map_volume_weightMomentMap_neg`). That Haar measure is the lattice-normalized
one, since the active normals form a lattice basis, and on $`O_v` the cone agrees with $`\Delta`.
The sets $`O_v` cover $`\Delta`, as the facets active at a point of $`\Delta` are active at some
vertex, and both measures vanish off $`\Delta`.

For the standard examples this gives the symplectic volumes $`(2\pi)^n a^n / n!` of
$`\mathbb{CP}^n`, from the simplex of size $`a`, $`2\pi a` of the two-sphere, from the interval
$`[0, a]`, and $`(2\pi)^2 (a b - k b^2 / 2)` of the Hirzebruch surfaces, in particular
$`(2\pi)^2 a b` of $`S^2 \times S^2`, and $`(2\pi)^n (a^n - \varepsilon^n) / n!` of $`\mathbb{CP}^n`
blown up at a point, from the simplex of size $`a` with a corner chopped at depth
$`0 < \varepsilon < a`.

## Main results

* {forward}`TauCeti.Toric.IsDelzant.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm`: the
  Duistermaat–Heckman measure of $`M_{\Delta}` is $`(2\pi)^n` times the lattice-normalized measure
  on $`\Delta`.
* {forward}`TauCeti.Toric.IsDelzant.liouvilleMeasure_univ_delzantQuotientSymplecticForm`: the
  symplectic volume of $`M_{\Delta}` is $`(2\pi)^n \operatorname{vol}(\Delta)`.
* {forward}`TauCeti.Toric.liouvilleMeasure_univ_delzantQuotientSymplecticForm_simplex`,
  {forward}`TauCeti.Toric.liouvilleMeasure_univ_delzantQuotientSymplecticForm_interval`,
  {forward}`TauCeti.Toric.liouvilleMeasure_univ_delzantQuotientSymplecticForm_hirzebruch`,
  {forward}`TauCeti.Toric.liouvilleMeasure_univ_delzantQuotientSymplecticForm_simplex_cornerChop`:
  the volumes of $`\mathbb{CP}^n`, of the two-sphere, of the Hirzebruch surfaces and of
  $`\mathbb{CP}^n` blown up at a point.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 29 and 30.
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Module MeasureTheory Set Real
open scoped Manifold ContDiff ENNReal

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ} {v : StrongDual ℝ V}

/-- The open star of a point {lean}`v`: the covectors satisfying strictly every facet inequality not
active at {lean}`v`. Around a vertex of $`\Delta` it is the set of moment values covered by the
vertex chart. -/
private def vertexStar (i : N →+ V) (u : ι → N) (c : ι → ℝ) (v : StrongDual ℝ V) :
    Set (StrongDual ℝ V) :=
  {y | ∀ j ∉ activeSet (facetPairing i u) c v, c j < y (i (u j))}

omit [Fintype ι] [FiniteDimensional ℝ V] in
private theorem isOpen_vertexStar [Finite ι] : IsOpen (vertexStar i u c v) := by
  simp only [vertexStar, ofPred_forall]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt continuous_const (continuous_eval_const _)

namespace IsDelzant

open DelzantQuotient

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) (hv : IsSmoothVertex i u c v)
  (hvP : v ∈ facetPolyhedron i u c) [Fintype (activeSet (facetPairing i u) c v)]

omit [Fintype ι] [FiniteDimensional ℝ V] [Fintype (activeSet (facetPairing i u) c v)] in
/-- *The cone of a smooth vertex agrees with $`\Delta` near the vertex.* Translated to the vertex
{lean}`v`, the lattice-normalized measure on the cone
$`\{y \mid 0 \le \langle y, u_k \rangle \text{ for every active facet } k\}` agrees with the
lattice-normalized measure on $`\Delta` over the open star of {lean}`v`. -/
private theorem map_add_dualMeasure_restrict_cone [Finite ι]
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)] :
    ((hi.dualMeasure.restrict {y | ∀ k, 0 ≤ (hv.edgeBasis hi).repr y k}).map (v + ·)).restrict
        (vertexStar i u c v) =
      (hi.dualMeasure.restrict (facetPolyhedron i u c)).restrict (vertexStar i u c v) := by
  set K := {y : StrongDual ℝ V | ∀ k, 0 ≤ (hv.edgeBasis hi).repr y k}
  have hO : MeasurableSet (vertexStar i u c v) := isOpen_vertexStar.measurableSet
  have hK : (v + ·) ⁻¹' ((fun y ↦ -v + y) ⁻¹' K) = K := by
    ext y
    simp
  rw [← hK, ← (measurableEmbedding_addLeft v).restrict_map, map_add_left_eq_self,
    Measure.restrict_restrict hO, Measure.restrict_restrict hO]
  congr 1
  have hvk (k : activeSet (facetPairing i u) c v) : v (i (u k)) = c k := by
    simpa using mem_activeSet.1 k.property
  ext y
  simp only [mem_inter_iff, mem_preimage, K, vertexStar, mem_ofPred_eq,
    IsSmoothVertex.edgeBasis_repr, add_apply, neg_apply, mem_facetPolyhedron]
  refine and_congr_right fun hy ↦ ⟨fun h j ↦ ?_, fun h k ↦ by linarith [h k, hvk k]⟩
  by_cases hj : j ∈ activeSet (facetPairing i u) c v
  · linarith [h ⟨j, hj⟩, hvk ⟨j, hj⟩]
  · exact (hy j hj).le

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- *The weight model at a smooth vertex.* The weight model with the negated edge basis as weights,
translated to the vertex {lean}`v`, pushes Lebesgue measure on $`\mathbb{C}^A` to $`(2\pi)^{|A|}`
times the translate to {lean}`v` of the lattice-normalized measure on the cone of the edge basis. -/
private theorem map_volume_add_weightMomentMap [Finite ι]
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)] :
    (volume : Measure (EuclideanSpace ℝ (activeSet (facetPairing i u) c v) ×
        EuclideanSpace ℝ (activeSet (facetPairing i u) c v))).map
        (fun w ↦ v + weightMomentMap (fun k ↦ -hv.edgeBasis hi k) w) =
      ENNReal.ofReal (2 * π) ^ Fintype.card (activeSet (facetPairing i u) c v) •
        (hi.dualMeasure.restrict {y | ∀ k, 0 ≤ (hv.edgeBasis hi).repr y k}).map (v + ·) := by
  have hcomp : (fun w ↦ v + weightMomentMap (fun k ↦ -hv.edgeBasis hi k) w) =
      (v + ·) ∘ weightMomentMap (-⇑(hv.edgeBasis hi)) := by
    funext w
    rw [Function.comp_apply, Pi.neg_def]
  rw [hcomp, ← Measure.map_map (measurable_const_add v) (continuous_weightMomentMap _).measurable,
    Module.Basis.map_volume_weightMomentMap_neg, hv.addHaar_edgeBasis,
    Measure.map_smul _ (measurable_const_add v).aemeasurable]

include hv hvP in
/-- *The Duistermaat–Heckman measure near a vertex.* On the open star of a smooth vertex {lean}`v`,
the pushforward of the Liouville measure of $`\omega_{\Delta}` by the moment map is $`(2\pi)^n`
times the lattice-normalized measure of $`\Delta`: in the vertex chart the moment map is the weight
model translated to {lean}`v`. -/
private theorem map_liouvilleMeasure_restrict_vertexStar
    [MeasurableSpace (DelzantQuotient i u c)] [BorelSpace (DelzantQuotient i u c)]
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
    {n : ℕ} [Fact (finrank ℝ (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) = 2 * n)]
    (hn : Fintype.card (activeSet (facetPairing i u) c v) = n)
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
    (((hΔ.delzantQuotientSymplecticForm hi).liouvilleMeasure n).map (reducedMomentMap hβ)).restrict
          (vertexStar i u c v) =
      (ENNReal.ofReal (2 * π) ^ n •
        hi.dualMeasure.restrict (facetPolyhedron i u c)).restrict (vertexStar i u c v) := by
  subst hn
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
  set e := vertexChart hv hi hvP
  set O := vertexStar i u c v
  set m : EuclideanSpace ℝ (activeSet (facetPairing i u) c v) ×
      EuclideanSpace ℝ (activeSet (facetPairing i u) c v) → StrongDual ℝ V :=
    weightMomentMap fun k ↦ -hv.edgeBasis hi k
  have hO : MeasurableSet O := isOpen_vertexStar.measurableSet
  have hμ : Measurable (reducedMomentMap (u := u) (c := c) hβ) :=
    (continuous_reducedMomentMap hβ).measurable
  have hm : Measurable fun w ↦ v + m w :=
    (continuous_const.add (continuous_weightMomentMap _)).measurable
  -- The source and the target of the chart are the preimages of `O` under the moment map and the
  -- translated weight model; both sides unfold to the same strict facet inequalities.
  have hsrc : reducedMomentMap hβ ⁻¹' O = e.source := by
    rw [vertexChart_source]
    rfl
  have htgt : e.target = (fun w ↦ v + m w) ⁻¹' O := by
    rw [vertexChart_target]
    rfl
  -- The inverse vertex chart carries Lebesgue measure on its target to the Liouville measure.
  have hchart : (volume.restrict e.target).map e.symm =
      ((hΔ.delzantQuotientSymplecticForm hi).liouvilleMeasure _).restrict e.source :=
    e.map_symm_volume_restrict_target (hΔ.contMDiffOn_vertexChart_symm hi hv hvP)
      fun _ hw ↦ hΔ.eval₂_delzantQuotientSymplecticForm_mfderiv_vertexChart_symm hi hv hvP hw
  -- In the vertex chart the moment map is the weight model translated to `v`.
  have hae : reducedMomentMap hβ ∘ e.symm =ᵐ[volume.restrict e.target] fun w ↦ v + m w :=
    (ae_restrict_mem e.open_target.measurableSet).mono fun w hw ↦
      reducedMomentMap_vertexChart_symm hv hi hvP (le_of_mem_vertexChart_target hv hi hvP hw)
  calc (((hΔ.delzantQuotientSymplecticForm hi).liouvilleMeasure _).map
          (reducedMomentMap hβ)).restrict O
      = (((hΔ.delzantQuotientSymplecticForm hi).liouvilleMeasure _).restrict e.source).map
          (reducedMomentMap hβ) := by
        rw [Measure.restrict_map hμ hO, hsrc]
    _ = (volume.restrict e.target).map (reducedMomentMap hβ ∘ e.symm) := by
        rw [← hchart, AEMeasurable.map_map_of_aemeasurable hμ.aemeasurable
          (e.continuousOn_symm.aemeasurable e.open_target.measurableSet)]
    _ = (volume.map fun w ↦ v + m w).restrict O := by
        rw [Measure.map_congr hae, htgt, Measure.restrict_map hm hO]
    _ = _ := by
        -- The weight model gives the translated cone, which agrees with `Δ` near `v`.
        rw [map_volume_add_weightMomentMap hi hv, Measure.restrict_smul, Measure.restrict_smul,
          map_add_dualMeasure_restrict_cone hi hv]

/-- *The Duistermaat–Heckman measure of a symplectic toric manifold.* Let $`\Delta` be a Delzant
polytope in $`V^*`, of dimension {lean}`n`, and $`(M_{\Delta}, \omega_{\Delta})` its Delzant
quotient, of dimension $`2n`. The pushforward by the moment map $`\mu_{\Delta}` of the Liouville
measure $`|\omega_{\Delta}^n / n!|` is $`(2\pi)^n` times the lattice-normalized Lebesgue measure on
$`\Delta`, for which the weight lattice has covolume one. -/
theorem duistermaatHeckmanMeasure_delzantQuotientSymplecticForm
    [MeasurableSpace (DelzantQuotient i u c)] [BorelSpace (DelzantQuotient i u c)]
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
    {n : ℕ} [Fact (finrank ℝ (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) = 2 * n)]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
    (hΔ.delzantQuotientSymplecticForm hi).duistermaatHeckmanMeasure n (reducedMomentMap hβ) =
      ENNReal.ofReal (2 * π) ^ n • hi.dualMeasure.restrict (facetPolyhedron i u c) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
  have hn : finrank ℝ V = n := by
    have h : finrank ℝ (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) = 2 * n := Fact.out
    rw [hΔ.finrank_delzantQuotientModelSpace hi] at h
    omega
  have hμ : Measurable (reducedMomentMap (u := u) (c := c) hβ) :=
    (continuous_reducedMomentMap hβ).measurable
  have hP : MeasurableSet (facetPolyhedron i u c) := measurableSet_facetPolyhedron
  -- The open stars of the vertices and the complement of `Δ` cover `V*`.
  set O : StrongDual ℝ V → Set (StrongDual ℝ V) := vertexStar i u c
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def]
  refine (Measure.ext_iff_of_sUnion_eq_univ
    (S := insert (facetPolyhedron i u c)ᶜ (O '' (facetPolyhedron i u c).extremePoints ℝ))
    ((finite_extremePoints_facetPolyhedron.image O).insert _).countable ?_).2 ?_
  · refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ facetPolyhedron i u c
    · obtain ⟨v, hv, hsub⟩ := exists_mem_extremePoints_activeSet_subset
        (isCompact_facetPolyhedron_of_isBounded hΔ.isBounded) hy
      refine mem_sUnion.2 ⟨O v, mem_insert_of_mem _ (mem_image_of_mem O hv), fun j hj ↦ ?_⟩
      refine lt_of_le_of_ne (mem_facetPolyhedron.1 hy j) fun h ↦ hj (hsub ?_)
      rw [mem_activeSet, facetPairing_apply, h]
    · exact mem_sUnion.2 ⟨_, mem_insert _ _, hy⟩
  rintro s (rfl | ⟨v, hv, rfl⟩)
  · -- Both measures vanish off `Δ`, which contains the image of the moment map.
    have hpre : reducedMomentMap hβ ⁻¹' (facetPolyhedron i u c)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun q hq ↦ hq (reducedMomentMap_mem_facetPolyhedron hβ q)
    simp [Measure.restrict_restrict hP.compl, Measure.map_apply hμ hP.compl, hpre]
  · have hsv := hΔ.isSmoothVertex v hv
    have := Fintype.ofFinite (activeSet (facetPairing i u) c v)
    refine hΔ.map_liouvilleMeasure_restrict_vertexStar hi hsv hv.1 ?_ hβ
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsv.ncard_activeSet, hi.finrank_eq, hn]

/-- *The symplectic volume of a symplectic toric manifold.* The Delzant quotient
$`(M_{\Delta}, \omega_{\Delta})` of a Delzant polytope $`\Delta \subseteq V^*` of dimension
{lean}`n` has Liouville volume $`(2\pi)^n \operatorname{vol}(\Delta)`, where $`\operatorname{vol}`
is the lattice-normalized Lebesgue measure, for which the weight lattice has covolume one. -/
theorem liouvilleMeasure_univ_delzantQuotientSymplecticForm
    [MeasurableSpace (DelzantQuotient i u c)] [BorelSpace (DelzantQuotient i u c)]
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
    {n : ℕ} [Fact (finrank ℝ (ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) = 2 * n)] :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    haveI := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
    (hΔ.delzantQuotientSymplecticForm hi).liouvilleMeasure n univ =
      ENNReal.ofReal (2 * π) ^ n * hi.dualMeasure (facetPolyhedron i u c) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  have := compactSpace_delzantQuotient (u := u) (c := c) hΔ.isBounded
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  rw [← SmoothTwoForm.duistermaatHeckmanMeasure_univ (continuous_reducedMomentMap hβ).measurable,
    hΔ.duistermaatHeckmanMeasure_delzantQuotientSymplecticForm hi hβ, smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul]

end IsDelzant

/-! ### Examples -/

/-- *The Delzant quotient of a standard simplex has dimension $`2n`.* The model space of the Delzant
quotient of the standard simplex in $`\mathbb{R}^n`, which is $`\mathbb{CP}^n`, has dimension $`2n`.
It depends only on the normals of the simplex, not on its size. -/
theorem finrank_delzantQuotientModelSpace_simplex (n : ℕ) [NeZero n] :
    finrank ℝ (ProperSMul.QuotientModelSpace
      (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
      (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n := by
  rw [(isDelzant_simplex (κ := Fin n) (a := 1) one_pos).finrank_delzantQuotientModelSpace
    (isIntegralLattice_intCast n), Module.finrank_fin_fun]

/-- *The symplectic volume of $`\mathbb{CP}^n`.* The Delzant quotient of the standard simplex of
size $`a > 0` in $`\mathbb{R}^n`, which is $`\mathbb{CP}^n`
({name (scope := "TauCeti.Geometry.Toric.Delzant.Quotient.Simplex.Basic")}`TauCeti.Toric.DelzantQuotient.simplexHomeomorph`),
has symplectic volume $`(2\pi)^n a^n / n!`. -/
theorem liouvilleMeasure_univ_delzantQuotientSymplecticForm_simplex (n : ℕ) [NeZero n] {a : ℝ}
    (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
      (simplexSupport a))] :
    letI := (isDelzant_simplex ha).delzantQuotientChartedSpace (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n)))
        (Fin (Fintype.card (Option (Fin n)) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨finrank_delzantQuotientModelSpace_simplex n⟩
    haveI := (isDelzant_simplex ha).isManifold_delzantQuotient (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex (κ := Fin n) ha).isBounded
    ((isDelzant_simplex ha).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).liouvilleMeasure n univ =
      ENNReal.ofReal (2 * π) ^ n * ENNReal.ofReal (a ^ n / n.factorial) := by
  rw [(isDelzant_simplex ha).liouvilleMeasure_univ_delzantQuotientSymplecticForm,
    dualMeasure_facetPolyhedron_simplex n ha.le]

/-- *The symplectic area of the two-sphere.* The Delzant quotient of the interval $`[0, a]`,
$`a > 0`, the moment polytope of the two-sphere, has symplectic area $`2\pi a`. -/
theorem liouvilleMeasure_univ_delzantQuotientSymplecticForm_interval {a : ℝ} (ha : 0 < a)
    [MeasurableSpace (DelzantQuotient (Int.castAddHom ℝ) ![1, -1] ![0, -a])]
    [BorelSpace (DelzantQuotient (Int.castAddHom ℝ) ![1, -1] ![0, -a])] :
    letI := (isDelzant_interval ha).delzantQuotientChartedSpace isIntegralLattice_castAddHom
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra (Int.castAddHom ℝ) ![(1 : ℤ), -1])
        (Fin (Fintype.card (Fin 2) + finrank ℝ ℝ) → ℝ)) = 2 * 1) :=
      ⟨by rw [(isDelzant_interval ha).finrank_delzantQuotientModelSpace
        isIntegralLattice_castAddHom, Module.finrank_self]⟩
    haveI := (isDelzant_interval ha).isManifold_delzantQuotient isIntegralLattice_castAddHom
    haveI := compactSpace_delzantQuotient (isDelzant_interval ha).isBounded
    ((isDelzant_interval ha).delzantQuotientSymplecticForm
        isIntegralLattice_castAddHom).liouvilleMeasure 1 univ =
      ENNReal.ofReal (2 * π * a) := by
  rw [(isDelzant_interval ha).liouvilleMeasure_univ_delzantQuotientSymplecticForm,
    dualMeasure_facetPolyhedron_interval, pow_one, ← ENNReal.ofReal_mul two_pi_pos.le]

/-- *The symplectic volume of a Hirzebruch surface.* The Delzant quotient of the Hirzebruch
trapezoid $`\{0 \le x(e_1),\ 0 \le x(e_2) \le b,\ x(e_1) + k\, x(e_2) \le a\}`, for $`0 < b` and
{lean}`k * b < a`, has symplectic volume $`(2\pi)^2 (a b - k b^2 / 2)`. For $`k = 0` the trapezoid
is the rectangle $`[0, a] \times [0, b]`, the moment polytope of $`S^2 \times S^2`, and the volume
is $`(2\pi)^2 a b`. -/
theorem liouvilleMeasure_univ_delzantQuotientSymplecticForm_hirzebruch {k : ℤ} {a b : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hab : k * b < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
      (hirzebruchSupport a b))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
      (hirzebruchSupport a b))] :
    letI := (isDelzant_hirzebruch hb ha hab).delzantQuotientChartedSpace
      (isIntegralLattice_intCast 2)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k))
        (Fin (Fintype.card (Fin 4) + finrank ℝ (Fin 2 → ℝ)) → ℝ)) = 2 * 2) :=
      ⟨by rw [(isDelzant_hirzebruch hb ha hab).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast 2), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_hirzebruch hb ha hab).isManifold_delzantQuotient
      (isIntegralLattice_intCast 2)
    haveI := compactSpace_delzantQuotient (isDelzant_hirzebruch hb ha hab).isBounded
    ((isDelzant_hirzebruch hb ha hab).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast 2)).liouvilleMeasure 2 univ =
      ENNReal.ofReal (2 * π) ^ 2 * ENNReal.ofReal (a * b - k * b ^ 2 / 2) := by
  rw [(isDelzant_hirzebruch hb ha hab).liouvilleMeasure_univ_delzantQuotientSymplecticForm,
    dualMeasure_facetPolyhedron_hirzebruch ha.le hab.le]

/-- *The symplectic volume of $`\mathbb{CP}^n` blown up at a point.* For $`n \ge 2` and
$`0 < \varepsilon < a`, the Delzant quotient of the standard simplex of size {lean}`a` in
$`\mathbb{R}^n` with the corner $`0` chopped at depth {lean}`ε` has symplectic volume
$`(2\pi)^n (a^n - \varepsilon^n) / n!`: the blowup removes the volume $`(2\pi)^n \varepsilon^n / n!`
of a ball from $`\mathbb{CP}^n`. -/
theorem liouvilleMeasure_univ_delzantQuotientSymplecticForm_simplex_cornerChop {n : ℕ}
    (hn : 2 ≤ n) {a ε : ℝ} (hε : 0 < ε) (hεa : ε < a)
    [MeasurableSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (cornerChopNormal (simplexNormal (Fin n)) (Finset.univ.map .some))
      (cornerChopSupport (simplexSupport a) (Finset.univ.map .some) ε))]
    [BorelSpace (DelzantQuotient ((Int.castAddHom ℝ).compLeft (Fin n))
      (cornerChopNormal (simplexNormal (Fin n)) (Finset.univ.map .some))
      (cornerChopSupport (simplexSupport a) (Finset.univ.map .some) ε))] :
    letI := (isDelzant_simplex_cornerChop hn hε hεa).delzantQuotientChartedSpace
      (isIntegralLattice_intCast n)
    haveI : Fact (finrank ℝ (ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra ((Int.castAddHom ℝ).compLeft (Fin n))
          (cornerChopNormal (simplexNormal (Fin n)) (Finset.univ.map .some)))
        (Fin (Fintype.card (Option (Option (Fin n))) + finrank ℝ (Fin n → ℝ)) → ℝ)) = 2 * n) :=
      ⟨by rw [(isDelzant_simplex_cornerChop hn hε hεa).finrank_delzantQuotientModelSpace
        (isIntegralLattice_intCast n), Module.finrank_fin_fun]⟩
    haveI := (isDelzant_simplex_cornerChop hn hε hεa).isManifold_delzantQuotient
      (isIntegralLattice_intCast n)
    haveI := compactSpace_delzantQuotient (isDelzant_simplex_cornerChop hn hε hεa).isBounded
    ((isDelzant_simplex_cornerChop hn hε hεa).delzantQuotientSymplecticForm
        (isIntegralLattice_intCast n)).liouvilleMeasure n univ =
      ENNReal.ofReal (2 * π) ^ n * ENNReal.ofReal ((a ^ n - ε ^ n) / n.factorial) := by
  rw [(isDelzant_simplex_cornerChop hn hε hεa).liouvilleMeasure_univ_delzantQuotientSymplecticForm,
    dualMeasure_facetPolyhedron_simplex_cornerChop n (hε.trans hεa).le hε]

end TauCeti.Toric
