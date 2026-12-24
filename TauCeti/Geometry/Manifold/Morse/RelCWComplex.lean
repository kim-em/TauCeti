/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The cells of a critical level form a relative CW complex

Milnor's cell attachment theorem ({name}`TauCeti.IsMorse.exists_sublevel_union_cells_deformation`)
says that, for small $`\varepsilon > 0`, the sublevel
$`M_{c+\varepsilon} = \{f \le c + \varepsilon\}` of a Morse function strong deformation retracts
onto the lower sublevel $`M_{c-\varepsilon} = \{f \le c - \varepsilon\}` together with one disc at
each critical point of the level $`c`: in a normalized Morse chart $`\varphi` of index $`\lambda`,
in which $`f = c - \Sigma_{j < \lambda} y_j^2 + \Sigma_{j \ge \lambda} y_j^2`, the disc is
$`\{\|y\|^2 \le \varepsilon,\ y_j = 0 \text{ for } j \ge \lambda\}`. This file shows that these
discs are the cells of a relative CW complex over $`M_{c-\varepsilon}`, so that $`M_{c+\varepsilon}`
has the homotopy type of $`M_{c-\varepsilon}` with one $`\lambda`-cell attached at each critical
point of index $`\lambda`.

The characteristic map of the cell of a chart $`\varphi` is
{name}`OpenPartialHomeomorph.morseCellMap`: on the Euclidean unit disc of $`\mathbb{R}^\lambda` it
sends $`w` to the point of chart coordinates $`(\sqrt{\varepsilon} \cdot w, 0)`, with $`w` in the
first $`\lambda` coordinates. On the boundary sphere $`f = c - \varepsilon`, so the attaching map
lands in $`M_{c-\varepsilon}`, while $`f > c - \varepsilon` on the open disc, which is therefore
disjoint from $`M_{c-\varepsilon}`. Mathlib's classical {name}`Topology.RelCWComplex` takes
characteristic maps on the closed unit ball of the sup norm, which is carried onto the Euclidean
disc by the radial homeomorphism {name}`ContinuousLinearEquiv.unitBallHomeomorph`; read back on the
Euclidean disc $`\mathbb{D}(\lambda)` through {name}`TauCeti.cellDiskHom`, the characteristic map is
again {name}`OpenPartialHomeomorph.morseCellMap`
({forward}`TauCeti.coe_cellDiskHom_morseRelCWComplex`).

The construction is purely topological: it uses only charts $`\varphi i` that are open partial
homeomorphisms to $`\mathbb{R}^n` with pairwise disjoint sources, the normal form of a continuous
$`f` in them, and the containment of the closed negative-coordinate disc
$`\{\|y\| \le \sqrt{\varepsilon},\ y_j = 0 \text{ for } j \ge k(i)\}` in their targets.

## Main definitions

* {forward}`TauCeti.morseRelCWComplex`: the finite relative CW complex
  $`M_{c-\varepsilon} \cup \bigcup \text{cells}` over $`M_{c-\varepsilon}`, with one $`k(i)`-cell
  for each chart $`\varphi i`.

## Main results

* {forward}`TauCeti.finite_morseRelCWComplex`: the relative CW complex
  {forward}`TauCeti.morseRelCWComplex` is finite.
* {forward}`TauCeti.cellFrontier_morseRelCWComplex_subset`: each of its cells is attached along the
  base $`M_{c-\varepsilon}`.
* {forward}`TauCeti.map_morseRelCWComplex_zero`: the centre of the cell of a chart $`\varphi i` is
  the centre $`(\varphi i)^{-1} 0` of the chart, the critical point for a normalized Morse chart.
* {forward}`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`: *Milnor's cell attachment
  theorem in CW form.* Across a value $`c` of a Morse function with a compact band around it, the
  sublevel $`M_{c+\varepsilon}` strong deformation retracts onto a finite CW complex relative to
  $`M_{c-\varepsilon}` whose $`m`-cells correspond to the critical points of index $`m` on the level
  $`c`, each centred at its critical point and attached along $`M_{c-\varepsilon}`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Filter Topology Metric Topology.RelCWComplex
open scoped Manifold ContDiff

namespace TauCeti

universe u

section MorseCell

variable {M : Type u} [TopologicalSpace M] {n m : ℕ}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {ε : ℝ}

/-- The radial homeomorphism from the sup norm to the Euclidean norm keeps the closed unit ball. -/
private theorem norm_unitBallHomeomorph_symm_le_one {x : Fin m → ℝ} (hx : x ∈ closedBall 0 1) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x‖ ≤ 1 :=
  (EuclideanSpace.equiv (Fin m) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
    (mem_closedBall_zero_iff.1 hx)

/-- The radial homeomorphism from the sup norm to the Euclidean norm keeps the open unit ball. -/
private theorem norm_unitBallHomeomorph_symm_lt_one {x : Fin m → ℝ} (hx : x ∈ ball 0 1) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x‖ < 1 :=
  (EuclideanSpace.equiv (Fin m) ℝ).norm_unitBallHomeomorph_symm_lt_one_iff.2
    (mem_ball_zero_iff.1 hx)

/-- The radial homeomorphism from the sup norm to the Euclidean norm keeps the unit sphere. -/
private theorem norm_unitBallHomeomorph_symm_eq_one {x : Fin m → ℝ} (hx : x ∈ sphere 0 1) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x‖ = 1 :=
  (EuclideanSpace.equiv (Fin m) ℝ).norm_unitBallHomeomorph_symm_eq_one_iff.2
    (mem_sphere_zero_iff_norm.1 hx)

variable (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, m ≤ j.val → y j = 0} ⊆ φ.target)
include hdisc

/-- Undoing the scaling and the zero extension recovers the disc coordinate of a cell point. -/
private theorem inv_smul_take_apply_morseCellMap (hε : 0 < ε) (hm : m ≤ n)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ ≤ 1) :
    (√ε)⁻¹ • EuclideanSpace.take hm (φ (φ.morseCellMap hm ε w)) = w := by
  rw [OpenPartialHomeomorph.apply_morseCellMap hdisc hm hw,
    ← map_smul (LinearIsometry.piLpExtendByZero 2 ℝ ℝ _),
    EuclideanSpace.take_piLpExtendByZero_castLEEmb, inv_smul_smul₀ (Real.sqrt_pos.2 hε).ne']

/-- The disc coordinate of a cell point, read back through the sup-norm ball. -/
private theorem unitBallHomeomorph_inv_smul_take_apply_morseCellMap (hε : 0 < ε) (hm : m ≤ n)
    {x : Fin m → ℝ} (hx : x ∈ closedBall 0 1) :
    (EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph ((√ε)⁻¹ • EuclideanSpace.take hm
      (φ (φ.morseCellMap hm ε ((EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x)))) =
      x := by
  rw [inv_smul_take_apply_morseCellMap hdisc hε hm (norm_unitBallHomeomorph_symm_le_one hx),
    Homeomorph.apply_symm_apply]

variable (φ) in
/-- The characteristic map of the cell of {lean}`φ` on the closed unit ball of the sup norm on
$`\mathbb{R}^m`, the domain of characteristic maps of a classical CW complex:
{name}`OpenPartialHomeomorph.morseCellMap` precomposed with the radial homeomorphism onto the
Euclidean disc. -/
private def morseCellPartialEquiv (hε : 0 < ε) (hm : m ≤ n) : PartialEquiv (Fin m → ℝ) M where
  toFun x := φ.morseCellMap hm ε ((EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x)
  invFun y :=
    (EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph ((√ε)⁻¹ • EuclideanSpace.take hm (φ y))
  source := ball 0 1
  target :=
    (fun x ↦ φ.morseCellMap hm ε ((EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm x)) ''
      ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [unitBallHomeomorph_inv_smul_take_apply_morseCellMap hdisc hε hm
      (ball_subset_closedBall hx)]
  left_inv' x hx :=
    unitBallHomeomorph_inv_smul_take_apply_morseCellMap hdisc hε hm (ball_subset_closedBall hx)
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [unitBallHomeomorph_inv_smul_take_apply_morseCellMap hdisc hε hm
      (ball_subset_closedBall hx)]

private theorem coe_morseCellPartialEquiv (hε : 0 < ε) (hm : m ≤ n) :
    ⇑(morseCellPartialEquiv φ hdisc hε hm) =
      φ.morseCellMap hm ε ∘ (EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm :=
  rfl

private theorem continuousOn_morseCellPartialEquiv (hε : 0 < ε) (hm : m ≤ n) :
    ContinuousOn (morseCellPartialEquiv φ hdisc hε hm) (closedBall 0 1) := by
  rw [coe_morseCellPartialEquiv]
  exact (OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hm).comp
    (Homeomorph.continuous _).continuousOn fun _ hx ↦
      mem_closedBall_zero_iff.2 (norm_unitBallHomeomorph_symm_le_one hx)

private theorem continuousOn_morseCellPartialEquiv_symm (hε : 0 < ε) (hm : m ≤ n) :
    ContinuousOn (morseCellPartialEquiv φ hdisc hε hm).symm
      (morseCellPartialEquiv φ hdisc hε hm).target := by
  refine ((Homeomorph.continuous _).comp_continuousOn
    (((EuclideanSpace.continuous_take hm).comp_continuousOn φ.continuousOn).const_smul
      (√ε)⁻¹)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact OpenPartialHomeomorph.morseCellMap_mem_source hdisc hm
    (norm_unitBallHomeomorph_symm_le_one (ball_subset_closedBall hx))

private theorem image_morseCellPartialEquiv_closedBall (hε : 0 < ε) (hm : m ≤ n) :
    morseCellPartialEquiv φ hdisc hε hm '' closedBall 0 1 =
      φ.source ∩ φ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, m ≤ j.val → y j = 0} := by
  rw [coe_morseCellPartialEquiv, image_comp, Homeomorph.image_symm,
    ← OpenPartialHomeomorph.morseCellMap_image_closedBall hdisc hm hε]
  congr 1
  ext x
  simp

private theorem image_morseCellPartialEquiv_ball_subset_source (hε : 0 < ε) (hm : m ≤ n) :
    morseCellPartialEquiv φ hdisc hε hm '' ball 0 1 ⊆ φ.source :=
  ((image_mono ball_subset_closedBall).trans
    (image_morseCellPartialEquiv_closedBall hdisc hε hm).subset).trans inter_subset_left

/-- Where {lean}`f` has the normal form $`c - \Sigma_{j < m} y_j^2 + \Sigma_{j \ge m} y_j^2` in the
chart, the characteristic map of the cell of {lean}`φ` sends the boundary sphere of the sup-norm
ball to the level $`f = c - \varepsilon`, in the lower sublevel. -/
private theorem mapsTo_morseCellPartialEquiv_sphere {f : M → ℝ} {c : ℝ}
    (hf : ∀ y ∈ φ.source, f y = c + ∑ j, (if j.val < m then -1 else 1) * φ y j ^ 2) (hε : 0 < ε)
    (hm : m ≤ n) : MapsTo (morseCellPartialEquiv φ hdisc hε hm) (sphere 0 1) {x | f x ≤ c - ε} := by
  intro x hx
  rw [mem_ofPred_eq, coe_morseCellPartialEquiv, comp_apply,
    OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq hdisc hf _ hε.le
      (norm_unitBallHomeomorph_symm_eq_one hx).le, norm_unitBallHomeomorph_symm_eq_one hx]
  linarith

end MorseCell

section RelCWComplex

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} [Finite ι] {f : M → ℝ} {c ε : ℝ}

/-- *The cells of a critical level form a relative CW complex.* Let $`\varphi i` be charts of
{lean}`M` into $`\mathbb{R}^n` with pairwise disjoint sources, each containing the closed
negative-coordinate disc $`\{\|y\| \le \sqrt{\varepsilon},\ y_j = 0 \text{ for } j \ge k(i)\}` in
its target, in which a continuous {lean}`f` has the normal form
$`c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`. Then the lower sublevel
$`\{f \le c - \varepsilon\}` with the discs
$`\{\|y\|^2 \le \varepsilon,\ y_j = 0 \text{ for } j \ge k(i)\}` of the charts attached is a finite
CW complex relative to $`\{f \le c - \varepsilon\}`, with one $`k(i)`-cell for each $`i`
({forward}`TauCeti.morseRelCWComplexCellEquiv`), whose characteristic map is
{name}`OpenPartialHomeomorph.morseCellMap` ({forward}`TauCeti.coe_map_morseRelCWComplex`). -/
@[instance_reducible]
def morseRelCWComplex (hfc : Continuous f)
    (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε) (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    RelCWComplex ({x | f x ≤ c - ε} ∪
      ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0})
      {x | f x ≤ c - ε} :=
  -- The `m`-cells are the charts `φ i` with `k i = m`; read their discs with index `m`.
  have hdisc' (m : ℕ) (i : {i // k i = m}) :
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, m ≤ j.val → y j = 0} ⊆ (φ i).target :=
    fun _ hy ↦ hdisc i ⟨hy.1, fun j hj ↦ hy.2 j (i.property ▸ hj)⟩
  RelCWComplex.mkFinite _ _ (fun m ↦ {i // k i = m})
    (fun m i ↦ morseCellPartialEquiv (φ i) (hdisc' m i) hε (i.property ▸ hk i))
    (eventually_atTop.2 ⟨n + 1, fun m hm ↦ ⟨fun i ↦ by have := hk i; have := i.property; omega⟩⟩)
    (fun _ ↦ inferInstance) (fun _ _ ↦ rfl)
    (fun m i ↦ continuousOn_morseCellPartialEquiv (hdisc' m i) hε _)
    (fun m i ↦ continuousOn_morseCellPartialEquiv_symm (hdisc' m i) hε _)
    (by
      rintro ⟨m, i, hi⟩ - ⟨m', i', hi'⟩ - hne
      obtain rfl | hii' := eq_or_ne i i'
      · subst hi hi'
        exact absurd rfl hne
      exact (hφ hii').mono (image_morseCellPartialEquiv_ball_subset_source _ _ _)
        (image_morseCellPartialEquiv_ball_subset_source _ _ _))
    (by
      rintro _ ⟨i, rfl⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hxD
      have hw := norm_unitBallHomeomorph_symm_lt_one hx
      rw [mem_ofPred_eq, coe_morseCellPartialEquiv, comp_apply,
        OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq (hdisc i) (hf i) _ hε.le
          hw.le] at hxD
      have := mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) hw two_ne_zero) hε
      linarith)
    (by
      rintro _ ⟨i, rfl⟩ x hx
      exact Or.inl (mapsTo_morseCellPartialEquiv_sphere (hdisc i) (hf i) hε _ hx))
    (isClosed_le hfc continuous_const)
    (by
      congr 1
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hx⟩
        exact ⟨i, image_morseCellPartialEquiv_closedBall (hdisc i) hε _ ▸ hx⟩
      · rintro ⟨i, hx⟩
        exact ⟨k i, ⟨i, rfl⟩, (image_morseCellPartialEquiv_closedBall (hdisc i) hε _).symm ▸ hx⟩)

variable (hfc : Continuous f) (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
  (hε : 0 < ε) (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- The {lean}`m`-cells of {name}`TauCeti.morseRelCWComplex` are the charts $`\varphi i` with
$`k(i) = m`. -/
def morseRelCWComplexCellEquiv (m : ℕ) :
    @cell M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m ≃ {i // k i = m} :=
  Equiv.refl _

/-- {name}`TauCeti.morseRelCWComplex` is a finite relative CW complex: its cells have dimension at
most {lean}`n` and there are finitely many charts. -/
instance finite_morseRelCWComplex :
    @RelCWComplex.Finite M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) :=
  let := morseRelCWComplex hfc φ hφ k hk hε hdisc hf
  { eventually_isEmpty_cell :=
      eventually_atTop.2 ⟨n + 1, fun m hm ↦
        ⟨fun i : {i // k i = m} ↦ by have := hk i.val; have := i.property; omega⟩⟩
    finite_cell := fun m ↦ inferInstanceAs (Finite {i // k i = m}) }

/-- The characteristic map of the {lean}`m`-cell of {name}`TauCeti.morseRelCWComplex` at the chart
$`\varphi i` is {name}`OpenPartialHomeomorph.morseCellMap` precomposed with the radial homeomorphism
from the closed unit ball of the sup norm onto the Euclidean disc. -/
@[simp]
theorem coe_map_morseRelCWComplex (m : ℕ)
    (j : @cell M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m) :
    ⇑(@map M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m j) =
      OpenPartialHomeomorph.morseCellMap
          (φ (morseRelCWComplexCellEquiv hfc φ hφ k hk hε hdisc hf m j).val)
          ((morseRelCWComplexCellEquiv hfc φ hφ k hk hε hdisc hf m j).property ▸ hk _) ε ∘
        (EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm :=
  (rfl)

/-- Read on the Euclidean disc $`\mathbb{D} m` through {name}`TauCeti.cellDiskHom`, the
characteristic map of the {lean}`m`-cell of {name}`TauCeti.morseRelCWComplex` at the chart
$`\varphi i` is {name}`OpenPartialHomeomorph.morseCellMap`: it sends $`w` to the point of chart
coordinates $`(\sqrt{\varepsilon} \cdot w, 0)`. -/
theorem coe_cellDiskHom_morseRelCWComplex [T2Space M] (m : ℕ)
    (j : @cell M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m) (z : TopCat.disk.{u} m) :
    (@cellDiskHom M _ _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m j z : M) =
      OpenPartialHomeomorph.morseCellMap
        (φ (morseRelCWComplexCellEquiv hfc φ hφ k hk hε hdisc hf m j).val)
        ((morseRelCWComplexCellEquiv hfc φ hφ k hk hε hdisc hf m j).property ▸ hk _) ε
        (z : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).down := by
  let := morseRelCWComplex hfc φ hφ k hk hε hdisc hf
  rw [coe_cellDiskHom_apply, coe_map_morseRelCWComplex, comp_apply,
    coe_diskHomeomorphClosedBall_apply, Homeomorph.symm_apply_apply]

/-- The centre of the cell of the chart $`\varphi i` in {name}`TauCeti.morseRelCWComplex` is the
centre $`(\varphi i)^{-1} 0` of the chart. -/
theorem map_morseRelCWComplex_zero (m : ℕ)
    (j : @cell M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m) :
    @map M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m j 0 =
      (φ (morseRelCWComplexCellEquiv hfc φ hφ k hk hε hdisc hf m j).val).symm 0 := by
  have h0 : (EuclideanSpace.equiv (Fin m) ℝ).unitBallHomeomorph.symm 0 = 0 :=
    (Homeomorph.symm_apply_eq _).2 (by
      rw [ContinuousLinearEquiv.unitBallHomeomorph_apply, map_zero, gaugeRescale_zero])
  rw [coe_map_morseRelCWComplex, comp_apply, h0, OpenPartialHomeomorph.morseCellMap_zero]

/-- Every cell of {name}`TauCeti.morseRelCWComplex` is attached along the base: the boundary sphere
of each cell lies on the level $`f = c - \varepsilon`, in the lower sublevel
$`\{f \le c - \varepsilon\}`. -/
theorem cellFrontier_morseRelCWComplex_subset (m : ℕ)
    (j : @cell M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m) :
    @cellFrontier M _ _ _ (morseRelCWComplex hfc φ hφ k hk hε hdisc hf) m j ⊆
      {x | f x ≤ c - ε} := by
  rcases j with ⟨i, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mapsTo_morseCellPartialEquiv_sphere (hdisc i) (hf i) hε _ hx

end RelCWComplex

section IsMorse

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {c δ : ℝ}

/-- *Milnor's cell attachment theorem in CW form.* Let {lean}`f` be a Morse function and {lean}`c` a
value with a compact band $`f^{-1}[c - \delta, c + \delta]`. Then for some
$`0 < \varepsilon \le \delta` the sublevel $`\{f \le c + \varepsilon\}` strong deformation retracts
onto a finite CW complex $`C \subseteq \{f \le c + \varepsilon\}` relative to the lower sublevel
$`\{f \le c - \varepsilon\}`, whose $`m`-cells correspond to the critical points of index $`m` on
the level {lean}`c`, the centre of each cell being its critical point. The complex is
{name}`TauCeti.morseRelCWComplex` built from normalized Morse charts at these critical points. -/
theorem IsMorse.exists_relCWComplex_sublevel_deformation (hf : IsMorse I f) (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | f x ≤ c - ε})
      (_ : RelCWComplex.Finite C) (hC : C ⊆ {x | f x ≤ c + ε}),
      (∀ m, ∃ e : cell C m ≃
        {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = m},
        ∀ j, map m j 0 = ((e j).val : M)) ∧
      (∀ m (j : cell C m), cellFrontier m j ⊆ {x | f x ≤ c - ε}) ∧
      ∃ r : C({x | f x ≤ c + ε}, C), (∀ x, r (ContinuousMap.inclusion hC x) = x) ∧
        Nonempty (((ContinuousMap.inclusion hC).comp r).HomotopyRel (ContinuousMap.id _)
          {x | (x : M) ∈ C}) := by
  obtain ⟨ε, hε, hεδ, ψ, hψ, hψp, h⟩ := hf.exists_sublevel_union_cells_deformation hδ hcompact
  obtain ⟨r, hr, ⟨G⟩⟩ := h ε hε le_rfl
  have hk : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
      manifoldMorseIndex I f p ≤ Module.finrank ℝ E := fun _ ↦ manifoldMorseIndex_le_finrank
  have hdisc : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}), closedBall 0 √ε ∩
      {y | ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ j.val → y j = 0} ⊆
        (ψ p).target := fun p ↦
    inter_subset_left.trans
      ((closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hψp p).2.2.1)
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    (hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype
  have hS := sublevel_union_cells_subset_sublevel (fun p ↦ (ψ p).toOpenPartialHomeomorph)
    hk hε hdisc fun p ↦ (hψp p).2.2.2
  refine ⟨ε, hε, hεδ, _, morseRelCWComplex hf.contMDiff.continuous
    (fun p ↦ (ψ p).toOpenPartialHomeomorph) hψ (manifoldMorseIndex I f ·) hk hε hdisc
    (fun p ↦ (hψp p).2.2.2), finite_morseRelCWComplex _ _ _ _ _ _ _ _, hS,
    fun m ↦ ⟨morseRelCWComplexCellEquiv _ _ _ _ _ _ _ _ m, fun j ↦ ?_⟩,
    cellFrontier_morseRelCWComplex_subset _ _ _ _ _ _ _ _,
    (ContinuousMap.inclusion inter_subset_right).comp r, fun x ↦ ?_,
    ⟨G.cast (by ext; rfl) rfl⟩⟩
  · -- The centre `(ψ p)⁻¹ 0` of the chart at `p` is `p`.
    refine (map_morseRelCWComplex_zero _ _ _ _ _ _ _ _ m j).trans ?_
    obtain ⟨hsrc, hzero, -⟩ := hψp (morseRelCWComplexCellEquiv _ _ _ _ _ _ _ _ m j).val
    exact (congrArg (ψ _).toOpenPartialHomeomorph.symm hzero.symm).trans
      ((ψ _).toOpenPartialHomeomorph.left_inv hsrc)
  · exact congrArg (ContinuousMap.inclusion inter_subset_right)
      (hr ⟨x, hS x.property, x.property⟩)

end IsMorse

end TauCeti
