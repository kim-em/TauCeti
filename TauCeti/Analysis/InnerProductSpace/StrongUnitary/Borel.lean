/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.MeasureTheory.Constructions.Polish.SeparatesPoints
import TauCeti.MeasureTheory.MeasurableSpace.Comap

set_option doc.verso true

/-!
# Borel structure and matrix-coefficient measurability on {name}`TauCeti.StrongUnitary`

This file equips the unitary group $`U(H)` = {name}`TauCeti.StrongUnitary` of $`H` over $`\Bbbk`
(with the strong operator topology) with its Borel σ-algebra ({name}`borel`) and
{name}`BorelSpace` instance, and proves the *matrix-coefficient comparison* (Williams, Lemma D.43).

When $`H` is separable, $`U(H)` is Polish, hence a {name}`StandardBorelSpace`, with automatic
{name}`MeasurableMul₂` and {name}`MeasurableInv` instances from Mathlib's Borel-group hierarchy
(as well as {name}`MeasurableSMul₂` for the action of {name}`unitary` $`\Bbbk` on $`U(H)` once
{name}`MeasurableSpace` and {name}`OpensMeasurableSpace` instances on $`\Bbbk` are in scope, and
{name}`MeasurableSMul₂` for the action of {name}`Circle` on $`U(H)` over $`\mathbb{C}` once
{module -checked}`Mathlib.MeasureTheory.Group.Circle` is imported). Applying
{name}`TauCeti.measurableSpace_eq_iSup_comap_of_separatesPoints` to the continuous matrix
coefficients $`u \mapsto \langle d_i, u(d_j)\rangle_{\Bbbk}` along a countable dense family
$`d : \iota \to H` shows that these countably many coefficients generate the Borel σ-algebra of
$`U(H)`, yielding the four-way equivalence for any map $`\varphi : X \to U(H)` from a measurable
space $`X`:
1. $`\varphi` is {name}`Measurable`;
2. $`x \mapsto \varphi(x)\eta` is measurable for every $`\eta \in H`;
3. $`x \mapsto \langle \xi, \varphi(x)\eta\rangle_{\Bbbk}` is measurable for all $`\xi, \eta \in H`;
4. $`x \mapsto \langle d_i, \varphi(x)(d_j)\rangle_{\Bbbk}` is measurable for all $`i, j \in \iota`,
   for a countable dense family $`d : \iota \to H`.

## Main declarations

* {forward}`TauCeti.StrongUnitary.instMeasurableSpace` and
  {forward}`TauCeti.StrongUnitary.instBorelSpace`: the Borel σ-algebra of the strong operator
  topology on $`U(H)`.
* {forward}`TauCeti.StrongUnitary.measurableSpace_eq_iSup_comap_inner_of_dense`: matrix
  coefficients along a countable dense family generate the Borel σ-algebra of $`U(H)`.
* {forward}`TauCeti.StrongUnitary.measurable_iff_forall_measurable_apply`,
  {forward}`TauCeti.StrongUnitary.measurable_iff_forall_measurable_apply_of_dense`,
  {forward}`TauCeti.StrongUnitary.measurable_iff_forall_measurable_inner`, and
  {forward}`TauCeti.StrongUnitary.measurable_iff_forall_measurable_inner_of_dense`: the four-way
  coefficient and orbit characterization of Borel measurability into $`U(H)`.

## References

* D. P. Williams, _Crossed Products of C\*-Algebras_, Mathematical Surveys and Monographs 134, AMS,
  2007, Lemmas D.20 and D.43.
* A. S. Kechris, _Classical Descriptive Set Theory_, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 12.2 and Corollary 15.2.
-/

public noncomputable section

open MeasurableSpace MeasureTheory Topology TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.StrongUnitary

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- {lean}`StrongUnitary 𝕜 H` is equipped with the Borel σ-algebra of its strong operator topology.
-/
instance instMeasurableSpace : MeasurableSpace (StrongUnitary 𝕜 H) :=
  borel (StrongUnitary 𝕜 H)

/-- The measurable structure on {lean}`StrongUnitary 𝕜 H` is its Borel σ-algebra. -/
instance instBorelSpace : BorelSpace (StrongUnitary 𝕜 H) :=
  ⟨rfl⟩

section Inner

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- *Countable dense matrix coefficients generate the Borel σ-algebra of {lean}`StrongUnitary 𝕜 H`*
(Williams, Lemmas D.20 and D.43). -/
theorem measurableSpace_eq_iSup_comap_inner_of_dense {ι : Type*} [Countable ι] {d : ι → H}
    (hd : DenseRange d) :
    (instMeasurableSpace : MeasurableSpace (StrongUnitary 𝕜 H)) =
      ⨆ (i : ι) (j : ι),
        MeasurableSpace.comap (fun u : StrongUnitary 𝕜 H => ⟪d i, u (d j)⟫_𝕜) inferInstance := by
  have : SeparableSpace H := .of_denseRange d hd
  have hgen := measurableSpace_eq_iSup_comap_of_separatesPoints
    (α := StrongUnitary 𝕜 H) (ι := ι × ι) (β := fun _ => 𝕜)
    (f := fun p u => ⟪d p.1, u (d p.2)⟫_𝕜)
    (fun p => (continuous_const.inner (continuous_eval_const (d p.2))).measurable)
    fun u v huv =>
      ext (congrFun <| hd.equalizer (map_continuous u) (map_continuous v) <|
        funext fun j => hd.eq_of_inner_right 𝕜 fun i => huv (i, j))
  exact hgen.trans iSup_prod

/-- *Coefficient comparison (countable dense subset)* (Williams, Lemma D.43): for a countable dense
family $`d : \iota \to H`, a map {lean}`φ : X → StrongUnitary 𝕜 H` is Borel-measurable if and only
if every matrix coefficient {lean}`fun (i j : ι) (x : X) ↦ ⟪d i, φ x (d j)⟫_𝕜` is measurable. -/
theorem measurable_iff_forall_measurable_inner_of_dense {X ι : Type*} [MeasurableSpace X]
    [Countable ι] {d : ι → H} (hd : DenseRange d) {φ : X → StrongUnitary 𝕜 H} :
    Measurable φ ↔ ∀ i j : ι, Measurable fun x => ⟪d i, φ x (d j)⟫_𝕜 := by
  rw [measurable_iff_forall_measurable_comp_of_eq_iSup_comap (ι := ι × ι)
    (f := fun p u => ⟪d p.1, u (d p.2)⟫_𝕜)
    ((measurableSpace_eq_iSup_comap_inner_of_dense hd).trans (by simp only [iSup_prod])),
    Prod.forall]

/-- *Coefficient comparison (all matrix coefficients)* (Williams, Lemma D.43): for separable
{lean}`H`, a map {lean}`φ : X → StrongUnitary 𝕜 H` is Borel-measurable if and only if every matrix
coefficient {lean}`fun (ξ η : H) (x : X) ↦ ⟪ξ, φ x η⟫_𝕜` is measurable. -/
theorem measurable_iff_forall_measurable_inner [SeparableSpace H] {X : Type*} [MeasurableSpace X]
    {φ : X → StrongUnitary 𝕜 H} :
    Measurable φ ↔ ∀ ξ η : H, Measurable fun x => ⟪ξ, φ x η⟫_𝕜 := by
  refine ⟨fun hφ ξ η => (continuous_const.inner (continuous_eval_const η)).measurable.comp hφ,
    fun h => ?_⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  exact (measurable_iff_forall_measurable_inner_of_dense hd).2 fun i j => h (d i) (d j)

end Inner

section Apply

variable [MeasurableSpace H] [BorelSpace H]

/-- *Coefficient comparison (dense orbits)* (Williams, Lemma D.43): for a countable dense family
$`d : \iota \to H`, a map {lean}`φ : X → StrongUnitary 𝕜 H` is Borel-measurable if and only if every
orbit {lean}`fun (i : ι) (x : X) ↦ φ x (d i)` is Borel-measurable into {lean}`H`. -/
theorem measurable_iff_forall_measurable_apply_of_dense {X ι : Type*} [MeasurableSpace X]
    [Countable ι] {d : ι → H} (hd : DenseRange d) {φ : X → StrongUnitary 𝕜 H} :
    Measurable φ ↔ ∀ i : ι, Measurable fun x => φ x (d i) := by
  let : MeasurableSpace 𝕜 := borel 𝕜
  have : BorelSpace 𝕜 := ⟨rfl⟩
  refine ⟨fun hφ i => (continuous_eval_const (d i)).measurable.comp hφ, fun h => ?_⟩
  exact (measurable_iff_forall_measurable_inner_of_dense hd).2 fun i j =>
    (continuous_const.inner continuous_id).measurable.comp (h j)

/-- *Coefficient comparison (all orbits)* (Williams, Lemma D.43): for separable {lean}`H`, a map
{lean}`φ : X → StrongUnitary 𝕜 H` is Borel-measurable if and only if every orbit
$`x \mapsto \varphi x \eta` is Borel-measurable into {lean}`H`. -/
theorem measurable_iff_forall_measurable_apply [SeparableSpace H] {X : Type*} [MeasurableSpace X]
    {φ : X → StrongUnitary 𝕜 H} :
    Measurable φ ↔ ∀ η : H, Measurable fun x => φ x η := by
  refine ⟨fun hφ η => (continuous_eval_const η).measurable.comp hφ, fun h => ?_⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  exact (measurable_iff_forall_measurable_apply_of_dense hd).2 fun i => h (d i)

end Apply

end TauCeti.StrongUnitary
