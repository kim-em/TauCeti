/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Geometry.Diffeology.Functional
public import TauCeti.Geometry.Diffeology.Manifold
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Functional diffeologies on bundled smooth manifold maps

For finite-dimensional boundaryless smooth manifolds $`M` and $`N` carrying compatible diffeologies,
diffeologically smooth maps $`M \to N` coincide with ordinary smooth manifold maps
({name}`TauCeti.dSmooth_iff_contMDiff`). This file lifts that comparison to the mapping spaces
$`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle` and
{name}`TauCeti.Diffeology.DSmoothMap` $`M` $`N`:

* {forward}`ContMDiffMap.toDSmoothMap` embeds
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle` into
  {name (full := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap` $`M` $`N` for any compatible charted
  spaces, and {forward}`TauCeti.Diffeology.DSmoothMap.equivContMDiffMap` upgrades this to a
  diffeological isomorphism when $`M` is a finite-dimensional smooth manifold. Likewise
  {forward}`Diffeomorph.toDSmoothEquiv` views $`C^{\infty}` diffeomorphisms as diffeological
  diffeomorphisms, and {forward}`TauCeti.Diffeology.DSmoothEquiv.equivDiffeomorph` identifies the
  two notions between finite-dimensional smooth manifolds.
* {forward}`TauCeti.Diffeology.instDiffeologicalSpaceContMDiffMap` equips
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle` with the
  functional diffeology induced along {forward}`ContMDiffMap.toDSmoothMap`. Smooth maps from any
  diffeological space $`Z` into
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle`
  correspond to smooth uncurried maps $`Z \times M \to N`
  ({forward}`TauCeti.Diffeology.dSmooth_contMDiffMap_iff`). When $`M` is a finite-dimensional smooth
  manifold, plots
  $`p : \mathbb{E}^n \to C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle`
  are precisely the parametrizations whose uncurried evaluation $`\mathbb{E}^n \times M \to N` is
  $`C^{\infty}` ({forward}`TauCeti.Diffeology.isPlot_contMDiffMap_iff`), and
  {forward}`TauCeti.Diffeology.contMDiffMapFunctionalDiffeology` constructs the same diffeology
  directly on manifolds without pre-installed diffeology instances.
* For any finite-dimensional smooth manifold $`M` with a compatible diffeology, evaluation
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle \times M \to N`
  is jointly continuous for the functional D-topology without any Hausdorff assumption on $`M`
  ({forward}`TauCeti.Diffeology.continuous_eval_contMDiffMap`).
* Moreover, every weak-Whitney open set of
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle` is open
  in the functional D-topology
  ({forward}`TauCeti.Diffeology.dTopology_le_manifoldWeakWhitneyTopology`), via
  {name}`ContMDiff.continuous_manifoldWeakWhitney`.
* Left and right translations ({name}`smoothLeftMul`, {name}`smoothRightMul`) on any manifold with
  smooth multiplication ({name}`ContMDiffMul`) vary diffeologically smoothly in
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), G; \mathcal{I}(\mathbb{R}, E), G \rangle`.

## Main declarations

* {forward}`ContMDiffMap.toDSmoothMap`, {forward}`TauCeti.Diffeology.DSmoothMap.toContMDiffMap`, and
  {forward}`TauCeti.Diffeology.DSmoothMap.equivContMDiffMap`: mapping-space bridge between
  {name}`ContMDiffMap` and {forward_lean (ns := TauCeti.Diffeology.DSmoothMap)}`DSmoothMap`.
* {forward}`Diffeomorph.toDSmoothEquiv`, {forward}`TauCeti.Diffeology.DSmoothEquiv.toDiffeomorph`,
  and {forward}`TauCeti.Diffeology.DSmoothEquiv.equivDiffeomorph`: bridge between
  {name}`Diffeomorph` and {forward_lean (ns := TauCeti.Diffeology.DSmoothMap)}`DSmoothEquiv`.
* {forward}`TauCeti.Diffeology.instDiffeologicalSpaceContMDiffMap` and
  {forward}`TauCeti.Diffeology.contMDiffMapFunctionalDiffeology`: functional diffeology on
  $`C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle`.
* {forward}`TauCeti.Diffeology.dSmooth_contMDiffMap_iff`, {forward}`ContMDiff.dSmooth_contMDiffMap`,
  {forward}`TauCeti.Diffeology.isPlot_contMDiffMap_iff`, and
  {forward}`TauCeti.Diffeology.dSmooth_contMDiffMap_iff_contMDiff`: exponential law and
  characterization of plots and smooth families via uncurried regularity.
* {forward}`TauCeti.Diffeology.continuous_eval_contMDiffMap` and
  {forward}`TauCeti.Diffeology.dTopology_le_manifoldWeakWhitneyTopology`: joint continuity of
  evaluation and comparison with the weak Whitney $`C^{\infty}` topology.
* {forward}`TauCeti.Diffeology.dSmooth_smoothLeftMul` and
  {forward}`TauCeti.Diffeology.dSmooth_smoothRightMul`: diffeological smoothness of left and right
  translation families.

## References

* P. Iglesias-Zemmour, _Diffeology_, Mathematical Surveys and Monographs *185*, American
  Mathematical Society (2013), §1.15, §1.57–1.60, and §4.3.
* J. D. Christensen, G. Sinnamon, and E. Wu, _The D-topology for diffeological spaces_, Pacific J.
  Math. *272* (2014), 87–110, §4.
-/

public noncomputable section

open Function Set TauCeti TauCeti.Diffeology
open scoped ContDiff Manifold Topology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-! ### Dot-notation coercion from {name}`ContMDiffMap` to {name}`DSmoothMap` -/

namespace ContMDiffMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [TopologicalSpace N] [ChartedSpace F N] [DiffeologicalSpace N] [IsContMDiffCompatible F N]
  [TopologicalSpace P] [ChartedSpace G P] [DiffeologicalSpace P] [IsContMDiffCompatible G P]

/-- Every bundled $`C^{\infty}` manifold map between compatible charted spaces is diffeologically
smooth. -/
@[fun_prop]
protected theorem dSmooth (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) : _root_.Diffeology.DSmooth f :=
  f.contMDiff.dSmooth

/-- Turn a bundled $`C^{\infty}` manifold map between compatible charted spaces into a bundled
diffeologically smooth map. Neither finite-dimensionality nor atlas smoothness is required. -/
def toDSmoothMap (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) : DSmoothMap M N :=
  ⟨f, f.dSmooth⟩

/-- Coercing {lean}`f.toDSmoothMap` recovers {lean}`f`. -/
@[simp]
theorem coe_toDSmoothMap (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) : ⇑f.toDSmoothMap = f :=
  (rfl)

/-- Evaluating {lean}`f.toDSmoothMap` at {lean}`x` returns {lean}`f x`. -/
@[simp]
theorem toDSmoothMap_apply (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) (x : M) :
    f.toDSmoothMap x = f x :=
  (rfl)

/-- {name}`ContMDiffMap.toDSmoothMap` commutes with composition. -/
@[simp]
theorem toDSmoothMap_comp (g : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), P⟯)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    (g.comp f).toDSmoothMap = g.toDSmoothMap.comp f.toDSmoothMap := by
  ext x
  simp

/-- Embedding {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` into {lean}`DSmoothMap M N` is injective. -/
theorem toDSmoothMap_injective :
    Injective (toDSmoothMap : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ → DSmoothMap M N) :=
  fun _ _ h ↦ ContMDiffMap.ext fun x ↦ congrArg (fun g : DSmoothMap M N ↦ g x) h

/-- {name}`ContMDiffMap.toDSmoothMap` sends {name}`ContMDiffMap.id` to {name}`DSmoothMap.id`. -/
@[simp]
theorem toDSmoothMap_id :
    (ContMDiffMap.id : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), M⟯).toDSmoothMap = DSmoothMap.id := by
  ext x
  rw [toDSmoothMap_apply, DSmoothMap.id_apply]
  simp only [ContMDiffMap.id, ContMDiffMap.coeFn_mk, id_eq]

/-- {name}`ContMDiffMap.toDSmoothMap` sends
{lean}`(ContMDiffMap.const y : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)` to
{lean}`(DSmoothMap.const y : DSmoothMap M N)`. -/
@[simp]
theorem toDSmoothMap_const (y : N) :
    (ContMDiffMap.const y : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯).toDSmoothMap = DSmoothMap.const y := by
  ext x
  simp

end ContMDiffMap

/-! ### Diffeomorphisms as diffeological diffeomorphisms -/

namespace Diffeomorph

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [TopologicalSpace N] [ChartedSpace F N] [DiffeologicalSpace N] [IsContMDiffCompatible F N]
  [TopologicalSpace P] [ChartedSpace G P] [DiffeologicalSpace P] [IsContMDiffCompatible G P]

/-- View a $`C^{\infty}` manifold diffeomorphism between compatible charted spaces as a
diffeological diffeomorphism. -/
def toDSmoothEquiv (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : DSmoothEquiv M N :=
  .mk e.toEquiv e.contMDiff.dSmooth e.symm.contMDiff.dSmooth

/-- Coercing {lean}`e.toDSmoothEquiv` gives {lean}`e`. -/
@[simp]
theorem coe_toDSmoothEquiv (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : ⇑e.toDSmoothEquiv = ⇑e :=
  (rfl)

/-- Evaluating {lean}`e.toDSmoothEquiv` at {lean}`x` returns {lean}`e x`. -/
@[simp]
theorem toDSmoothEquiv_apply (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (x : M) :
    e.toDSmoothEquiv x = e x :=
  (rfl)

/-- {name}`Diffeomorph.toDSmoothEquiv` is injective. -/
theorem toDSmoothEquiv_injective :
    Injective (toDSmoothEquiv : (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) → DSmoothEquiv M N) :=
  fun _ _ h ↦ ext fun x ↦ congr($(h) x)

/-- The bundled smooth map underlying {lean}`e.toDSmoothEquiv` is the one underlying {lean}`e`. -/
@[simp]
theorem toDSmoothMap_toDSmoothEquiv (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    e.toDSmoothEquiv.toDSmoothMap = (e : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯).toDSmoothMap :=
  DSmoothMap.ext fun _ ↦ by simp

/-- {name}`Diffeomorph.toDSmoothEquiv` sends the identity diffeomorphism to
{name}`DSmoothEquiv.refl`. -/
@[simp]
theorem toDSmoothEquiv_refl : (Diffeomorph.refl 𝓘(ℝ, E) M ∞).toDSmoothEquiv = .refl M :=
  DSmoothEquiv.ext fun _ ↦ by simp

/-- {name}`Diffeomorph.toDSmoothEquiv` commutes with inverses. -/
@[simp]
theorem toDSmoothEquiv_symm (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    e.symm.toDSmoothEquiv = e.toDSmoothEquiv.symm :=
  DSmoothEquiv.ext fun _ ↦ e.toDSmoothEquiv.eq_symm_apply.mpr (by simp)

/-- Coercing {lean}`e.toDSmoothEquiv.symm` gives {lean}`e.symm`. -/
@[simp]
theorem coe_toDSmoothEquiv_symm (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    ⇑e.toDSmoothEquiv.symm = ⇑e.symm := by
  rw [← toDSmoothEquiv_symm, coe_toDSmoothEquiv]

/-- Evaluating {lean}`e.toDSmoothEquiv.symm` at {lean}`y` returns {lean}`e.symm y`. -/
@[simp]
theorem toDSmoothEquiv_symm_apply (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (y : N) :
    e.toDSmoothEquiv.symm y = e.symm y :=
  congrFun e.coe_toDSmoothEquiv_symm y

/-- {name}`Diffeomorph.toDSmoothEquiv` commutes with composition. -/
@[simp]
theorem toDSmoothEquiv_trans (e₁ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (e₂ : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, G)⟯ P) :
    (e₁.trans e₂).toDSmoothEquiv = e₁.toDSmoothEquiv.trans e₂.toDSmoothEquiv :=
  DSmoothEquiv.ext fun _ ↦ by simp

end Diffeomorph

/-! ### Functional diffeology and mapping-space bridge on {name}`ContMDiffMap` -/

namespace TauCeti.Diffeology

section Compatible

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [TopologicalSpace N] [ChartedSpace F N] [DiffeologicalSpace N] [IsContMDiffCompatible F N]
  [TopologicalSpace P] [ChartedSpace G P] [DiffeologicalSpace P] [IsContMDiffCompatible G P]

/-- The functional diffeology on {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯`, induced from
{lean}`DSmoothMap M N` along {name}`ContMDiffMap.toDSmoothMap`. -/
instance instDiffeologicalSpaceContMDiffMap :
    DiffeologicalSpace C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ :=
  inducedDiffeology ContMDiffMap.toDSmoothMap

/-- {name}`ContMDiffMap.toDSmoothMap` is an induction for the functional diffeologies. -/
theorem isInduction_toDSmoothMap :
    IsInduction (ContMDiffMap.toDSmoothMap : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ → DSmoothMap M N) :=
  ⟨ContMDiffMap.toDSmoothMap_injective, isPlot_inducedDiffeology_iff ContMDiffMap.toDSmoothMap⟩

/-- {name}`ContMDiffMap.toDSmoothMap` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_toDSmoothMap :
    _root_.Diffeology.DSmooth
      (ContMDiffMap.toDSmoothMap : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ → DSmoothMap M N) :=
  isInduction_toDSmoothMap.dSmooth

/-- Evaluation {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ × M → N` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_eval_contMDiffMap :
    _root_.Diffeology.DSmooth (fun fx : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ × M ↦ fx.1 fx.2) :=
  (dSmooth_toDSmoothMap.comp dSmooth_fst).eval dSmooth_snd

/-- Pointwise evaluation of a smooth family in {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` along a smooth
argument is diffeologically smooth. -/
@[fun_prop]
protected theorem _root_.Diffeology.DSmooth.eval_contMDiffMap {Z : Type*} [DiffeologicalSpace Z]
    {f : Z → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯} {g : Z → M}
    (hf : _root_.Diffeology.DSmooth f) (hg : _root_.Diffeology.DSmooth g) :
    _root_.Diffeology.DSmooth (fun z ↦ f z (g z)) :=
  dSmooth_eval_contMDiffMap.comp (hf.prodMk hg)

/-- Evaluation at a fixed point $`x : M` is diffeologically smooth on
{lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯`. -/
@[fun_prop]
theorem dSmooth_evalAt_contMDiffMap (x : M) :
    _root_.Diffeology.DSmooth (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ ↦ f x) :=
  _root_.Diffeology.dSmooth_id.eval_contMDiffMap _root_.Diffeology.dSmooth_const

/-- Composition
{lean}`C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), P⟯ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, G), P⟯` is
diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_comp_contMDiffMap :
    _root_.Diffeology.DSmooth
      (fun gf : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), P⟯ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ ↦ gf.1.comp gf.2) := by
  refine isInduction_toDSmoothMap.dSmooth_iff.mpr ?_
  have h := DSmoothMap.dSmooth_comp.comp
    ((dSmooth_toDSmoothMap (M := N) (N := P)).prodMap (dSmooth_toDSmoothMap (M := M) (N := N)))
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, ContMDiffMap.toDSmoothMap_comp] using h

/-- Pointwise composition of two smooth families of bundled $`C^{\infty}` manifold maps is
diffeologically smooth. -/
@[fun_prop]
protected theorem _root_.Diffeology.DSmooth.comp_contMDiffMap {Z : Type*} [DiffeologicalSpace Z]
    {g : Z → C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), P⟯} {f : Z → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    (hg : _root_.Diffeology.DSmooth g) (hf : _root_.Diffeology.DSmooth f) :
    _root_.Diffeology.DSmooth (fun z ↦ (g z).comp (f z)) :=
  dSmooth_comp_contMDiffMap.comp (hg.prodMk hf)

/-- Sending $`y : N` to the constant map {name}`ContMDiffMap.const` $`y` is diffeologically smooth.
-/
@[fun_prop]
theorem dSmooth_const_contMDiffMap :
    _root_.Diffeology.DSmooth (ContMDiffMap.const : N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) := by
  refine isInduction_toDSmoothMap.dSmooth_iff.mpr ?_
  simpa only [Function.comp_def, ContMDiffMap.toDSmoothMap_const] using
    (DSmoothMap.dSmooth_const (X := M) (Y := N))

/-- *Exponential law on {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯`.* A map from any diffeological space
{lean}`Z` into {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is diffeologically smooth if and only if its
uncurried evaluation $`Z \times M \to N` is diffeologically smooth. -/
theorem dSmooth_contMDiffMap_iff {Z : Type*} [DiffeologicalSpace Z]
    {f : Z → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯} :
    _root_.Diffeology.DSmooth f ↔
      _root_.Diffeology.DSmooth (fun zm : Z × M ↦ f zm.1 zm.2) := by
  rw [isInduction_toDSmoothMap.dSmooth_iff, DSmoothMap.dSmooth_iff]
  simp only [Function.comp_apply, ContMDiffMap.toDSmoothMap_apply]

/-- A parametrization {lean}`p : 𝔼ⁿ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is a plot of the functional
diffeology if and only if its uncurried evaluation $`\mathbb{E}^n \times M \to N` is diffeologically
smooth. -/
theorem isPlot_contMDiffMap_iff_dSmooth {n : ℕ} {p : 𝔼ⁿ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯} :
    _root_.Diffeology.IsPlot p ↔
      _root_.Diffeology.DSmooth (fun ux : 𝔼ⁿ × M ↦ p ux.1 ux.2) := by
  rw [isPlot_inducedDiffeology_iff, DSmoothMap.isPlot_iff]
  simp only [Function.comp_apply, ContMDiffMap.toDSmoothMap_apply]

/-- Any family {lean}`f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` whose uncurried evaluation
$`P \times M \to N` is $`C^{\infty}` is diffeologically smooth, without requiring
finite-dimensionality or atlas smoothness on {lean}`P`, {lean}`M`, or {lean}`N`. -/
protected theorem _root_.ContMDiff.dSmooth_contMDiffMap
    {f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    (hf : ContMDiff (𝓘(ℝ, G).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun pm : P × M ↦ f pm.1 pm.2)) :
    _root_.Diffeology.DSmooth f :=
  dSmooth_contMDiffMap_iff.mpr hf.dSmooth_prod_dom

end Compatible

namespace DSmoothMap

section ManifoldDomain

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [DiffeologicalSpace N] [IsContMDiffCompatible F N]

/-- Turn a bundled diffeologically smooth map from a finite-dimensional smooth manifold {lean}`M` to
a compatible charted space {lean}`N` into a bundled $`C^{\infty}` manifold map. -/
def toContMDiffMap (f : DSmoothMap M N) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ :=
  ⟨f, f.dSmooth.contMDiff⟩

/-- Coercing {lean}`f.toContMDiffMap` recovers {lean}`f`. -/
@[simp]
theorem coe_toContMDiffMap (f : DSmoothMap M N) : ⇑f.toContMDiffMap = f :=
  (rfl)

/-- Evaluating {lean}`f.toContMDiffMap` at {lean}`x` returns {lean}`f x`. -/
@[simp]
theorem toContMDiffMap_apply (f : DSmoothMap M N) (x : M) : f.toContMDiffMap x = f x :=
  (rfl)

/-- Converting {lean}`f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` to {lean}`DSmoothMap M N` and back recovers
{lean}`f`. -/
@[simp]
theorem toContMDiffMap_toDSmoothMap (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    f.toDSmoothMap.toContMDiffMap = f := by
  ext x
  rfl

/-- Converting {lean}`f : DSmoothMap M N` to {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` and back recovers
{lean}`f`. -/
@[simp]
theorem toDSmoothMap_toContMDiffMap (f : DSmoothMap M N) :
    f.toContMDiffMap.toDSmoothMap = f := by
  ext x
  rfl

/-- Equivalence between {lean}`DSmoothMap M N` and {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` when
{lean}`M` is a finite-dimensional boundaryless smooth manifold. -/
def equivContMDiffMap : DSmoothMap M N ≃ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ where
  toFun := toContMDiffMap
  invFun := ContMDiffMap.toDSmoothMap
  left_inv := toDSmoothMap_toContMDiffMap
  right_inv := toContMDiffMap_toDSmoothMap

/-- Applying {name}`DSmoothMap.equivContMDiffMap` applies {name}`DSmoothMap.toContMDiffMap`. -/
@[simp]
theorem equivContMDiffMap_apply (f : DSmoothMap M N) :
    equivContMDiffMap f = f.toContMDiffMap :=
  (rfl)

/-- Applying {name}`Equiv.symm` of
{name (full := TauCeti.Diffeology.DSmoothMap.equivContMDiffMap)}`DSmoothMap.equivContMDiffMap`
applies {name}`ContMDiffMap.toDSmoothMap`. -/
@[simp]
theorem equivContMDiffMap_symm_apply (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    equivContMDiffMap.symm f = f.toDSmoothMap :=
  (rfl)

/-- Converting {lean}`DSmoothMap M N` into {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is injective. -/
theorem toContMDiffMap_injective :
    Injective (toContMDiffMap : DSmoothMap M N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :=
  equivContMDiffMap.injective

/-- {name}`DSmoothMap.toContMDiffMap` sends {name}`DSmoothMap.id` to {name}`ContMDiffMap.id`. -/
@[simp]
theorem toContMDiffMap_id :
    (DSmoothMap.id : DSmoothMap M M).toContMDiffMap = ContMDiffMap.id := by
  ext x
  simp only [toContMDiffMap_apply, DSmoothMap.id_apply, ContMDiffMap.id, ContMDiffMap.coeFn_mk,
    id_eq]

/-- {name}`DSmoothMap.toContMDiffMap` sends {lean}`(DSmoothMap.const y : DSmoothMap M N)` to
{lean}`(ContMDiffMap.const y : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)`. -/
@[simp]
theorem toContMDiffMap_const (y : N) :
    (DSmoothMap.const y : DSmoothMap M N).toContMDiffMap = ContMDiffMap.const y := by
  ext x
  simp

/-- {name}`DSmoothMap.toContMDiffMap` commutes with composition when the intermediate space is also
a finite-dimensional smooth manifold. -/
@[simp]
theorem toContMDiffMap_comp {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace G P] [DiffeologicalSpace P] [IsContMDiffCompatible G P]
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N]
    (g : DSmoothMap N P) (f : DSmoothMap M N) :
    (g.comp f).toContMDiffMap = g.toContMDiffMap.comp f.toContMDiffMap := by
  ext x
  simp

/-- {name}`DSmoothMap.toContMDiffMap` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_toContMDiffMap :
    _root_.Diffeology.DSmooth (toContMDiffMap : DSmoothMap M N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) := by
  refine isInduction_toDSmoothMap.dSmooth_iff.mpr ?_
  simpa only [Function.comp_def, toDSmoothMap_toContMDiffMap] using
    (_root_.Diffeology.dSmooth_id' (X := DSmoothMap M N))

/-- {name}`DSmoothMap.toContMDiffMap` is an induction, hence a diffeological isomorphism between
{lean}`DSmoothMap M N` and {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯`. -/
theorem isInduction_toContMDiffMap :
    IsInduction (toContMDiffMap : DSmoothMap M N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :=
  equivContMDiffMap.left_inv.isInduction dSmooth_toContMDiffMap dSmooth_toDSmoothMap

end ManifoldDomain

end DSmoothMap

namespace DSmoothEquiv

section ManifoldDomain

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [DiffeologicalSpace N] [IsContMDiffCompatible F N]
  [TopologicalSpace P] [ChartedSpace G P] [DiffeologicalSpace P] [IsContMDiffCompatible G P]

/-- Convert a diffeological diffeomorphism between finite-dimensional smooth manifolds with
compatible diffeologies into a $`C^{\infty}` manifold diffeomorphism. -/
def toDiffeomorph (e : DSmoothEquiv M N) : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N :=
  ⟨e.toEquiv, e.dSmooth_toFun.contMDiff, e.dSmooth_invFun.contMDiff⟩

/-- Coercing {lean}`e.toDiffeomorph` gives {lean}`e`. -/
@[simp]
theorem coe_toDiffeomorph (e : DSmoothEquiv M N) : ⇑e.toDiffeomorph = ⇑e :=
  (rfl)

/-- Evaluating {lean}`e.toDiffeomorph` at {lean}`x` returns {lean}`e x`. -/
@[simp]
theorem toDiffeomorph_apply (e : DSmoothEquiv M N) (x : M) : e.toDiffeomorph x = e x :=
  (rfl)

/-- {name}`DSmoothEquiv.toDiffeomorph` is injective. -/
theorem toDiffeomorph_injective :
    Injective (toDiffeomorph : DSmoothEquiv M N → (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)) :=
  fun _ _ h ↦ ext fun x ↦ congr($(h) x)

/-- The bundled $`C^{\infty}` map underlying {lean}`e.toDiffeomorph` is
{lean}`e.toDSmoothMap.toContMDiffMap`. -/
@[simp]
theorem toContMDiffMap_toDiffeomorph (e : DSmoothEquiv M N) :
    (e.toDiffeomorph : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) = e.toDSmoothMap.toContMDiffMap :=
  ContMDiffMap.ext fun _ ↦ by simp

/-- {name}`DSmoothEquiv.toDiffeomorph` sends {name}`DSmoothEquiv.refl` to the identity
diffeomorphism. -/
@[simp]
theorem toDiffeomorph_refl : (DSmoothEquiv.refl M).toDiffeomorph = Diffeomorph.refl 𝓘(ℝ, E) M ∞ :=
  Diffeomorph.ext fun _ ↦ by simp

/-- {name}`DSmoothEquiv.toDiffeomorph` commutes with inverses. -/
@[simp]
theorem toDiffeomorph_symm (e : DSmoothEquiv M N) :
    e.symm.toDiffeomorph = e.toDiffeomorph.symm :=
  Diffeomorph.ext fun _ ↦ EquivLike.injective e.toDiffeomorph (by simp)

/-- Coercing {lean}`e.toDiffeomorph.symm` gives {lean}`e.symm`. -/
@[simp]
theorem coe_toDiffeomorph_symm (e : DSmoothEquiv M N) : ⇑e.toDiffeomorph.symm = ⇑e.symm := by
  rw [← toDiffeomorph_symm, coe_toDiffeomorph]

/-- Evaluating {lean}`e.toDiffeomorph.symm` at {lean}`y` returns {lean}`e.symm y`. -/
@[simp]
theorem toDiffeomorph_symm_apply (e : DSmoothEquiv M N) (y : N) :
    e.toDiffeomorph.symm y = e.symm y :=
  congrFun e.coe_toDiffeomorph_symm y

/-- {name}`DSmoothEquiv.toDiffeomorph` commutes with composition. -/
theorem toDiffeomorph_trans [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ, G) ∞ P]
    (e₁ : DSmoothEquiv M N) (e₂ : DSmoothEquiv N P) :
    (e₁.trans e₂).toDiffeomorph = e₁.toDiffeomorph.trans e₂.toDiffeomorph :=
  Diffeomorph.ext fun _ ↦ by simp

/-- Converting {lean}`e` to a manifold diffeomorphism and back recovers {lean}`e`. -/
@[simp]
theorem toDSmoothEquiv_toDiffeomorph (e : DSmoothEquiv M N) : e.toDiffeomorph.toDSmoothEquiv = e :=
  ext fun _ ↦ rfl

/-- Converting a manifold diffeomorphism {lean}`e` to a diffeological diffeomorphism and back
recovers {lean}`e`. -/
@[simp]
theorem toDiffeomorph_toDSmoothEquiv (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    e.toDSmoothEquiv.toDiffeomorph = e :=
  Diffeomorph.ext fun _ ↦ rfl

/-- Equivalence identifying diffeological diffeomorphisms {lean}`DSmoothEquiv M N` with
$`C^{\infty}` manifold diffeomorphisms between finite-dimensional smooth manifolds with compatible
diffeologies. -/
def equivDiffeomorph : DSmoothEquiv M N ≃ (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :=
  ⟨toDiffeomorph, Diffeomorph.toDSmoothEquiv, toDSmoothEquiv_toDiffeomorph,
    toDiffeomorph_toDSmoothEquiv⟩

/-- Applying {name}`DSmoothEquiv.equivDiffeomorph` applies {name}`DSmoothEquiv.toDiffeomorph`. -/
@[simp]
theorem equivDiffeomorph_apply (e : DSmoothEquiv M N) : equivDiffeomorph e = e.toDiffeomorph :=
  (rfl)

/-- Applying {name}`Equiv.symm` of
{name (full := TauCeti.Diffeology.DSmoothEquiv.equivDiffeomorph)}`DSmoothEquiv.equivDiffeomorph`
applies {name}`Diffeomorph.toDSmoothEquiv`. -/
@[simp]
theorem equivDiffeomorph_symm_apply (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    equivDiffeomorph.symm e = e.toDSmoothEquiv :=
  (rfl)

end ManifoldDomain

end DSmoothEquiv

/-! ### Plot characterization and topology comparisons -/

section PlotsAndTopology

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]

/-- Direct construction of the functional diffeology on {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` for
manifolds {lean}`M` and {lean}`N` without requiring pre-installed {name}`DiffeologicalSpace`
instances on {lean}`M` or {lean}`N`. Its plots are the parametrizations whose uncurried map
$`\mathbb{E}^n \times M \to N` is $`C^{\infty}`. -/
@[instance_reducible]
def contMDiffMapFunctionalDiffeology (E M F N : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] :
    DiffeologicalSpace C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ :=
  let : DiffeologicalSpace M := manifoldDiffeology E M
  let : DiffeologicalSpace N := manifoldDiffeology F N
  instDiffeologicalSpaceContMDiffMap

variable [DiffeologicalSpace M] [IsContMDiffCompatible E M]
  [DiffeologicalSpace N] [IsContMDiffCompatible F N]

/-- A parametrization {lean}`p : 𝔼ⁿ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is a plot of the functional
diffeology if and only if its uncurried evaluation $`(u, x) \mapsto p u x` is $`C^{\infty}` on
$`\mathbb{E}^n \times M`. -/
theorem isPlot_contMDiffMap_iff {n : ℕ} {p : 𝔼ⁿ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯} :
    _root_.Diffeology.IsPlot p ↔
      ContMDiff (𝓘(ℝ, 𝔼ⁿ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun ux : 𝔼ⁿ × M ↦ p ux.1 ux.2) :=
  isPlot_contMDiffMap_iff_dSmooth.trans dSmooth_iff_contMDiff_prod_dom

/-- When {lean}`M` and {lean}`N` carry compatible diffeologies,
{lean}`contMDiffMapFunctionalDiffeology E M F N` equals the canonical instance
{name}`instDiffeologicalSpaceContMDiffMap`. -/
@[simp]
theorem contMDiffMapFunctionalDiffeology_eq [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N] :
    contMDiffMapFunctionalDiffeology E M F N = instDiffeologicalSpaceContMDiffMap := by
  obtain rfl : ‹DiffeologicalSpace M› = manifoldDiffeology E M :=
    isContMDiffCompatible_iff_eq_manifoldDiffeology.mp inferInstance
  obtain rfl : ‹DiffeologicalSpace N› = manifoldDiffeology F N :=
    isContMDiffCompatible_iff_eq_manifoldDiffeology.mp inferInstance
  rfl

/-- A map {lean}`f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` from a finite-dimensional smooth manifold
{lean}`P` is diffeologically smooth if and only if its uncurried evaluation $`P \times M \to N` is
$`C^{\infty}`. -/
theorem dSmooth_contMDiffMap_iff_contMDiff [DiffeologicalSpace P] [IsContMDiffCompatible G P]
    {f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯} :
    _root_.Diffeology.DSmooth f ↔
      ContMDiff (𝓘(ℝ, G).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun pm : P × M ↦ f pm.1 pm.2) :=
  dSmooth_contMDiffMap_iff.trans dSmooth_iff_contMDiff_prod_dom

/-- Evaluation
$`(C^{\infty}\langle \mathcal{I}(\mathbb{R}, E), M; \mathcal{I}(\mathbb{R}, F), N \rangle, \operatorname{dTopology}) \times M \to N`
is jointly continuous whenever {lean}`N` carries a topology compatible with its D-topology (for
instance any compatible manifold {lean}`N`), without requiring {lean}`M` or {lean}`N` to be
Hausdorff. -/
theorem continuous_eval_contMDiffMap [_root_.Diffeology.IsDTopologyCompatible N] :
    @Continuous (C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ × M) N
      (@instTopologicalSpaceProd C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ M
        _root_.Diffeology.dTopology ‹TopologicalSpace M›)
      ‹TopologicalSpace N› (fun fx ↦ fx.1 fx.2) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ := _root_.Diffeology.dTopology
  let : TopologicalSpace (DSmoothMap M N) := _root_.Diffeology.dTopology
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, ContMDiffMap.toDSmoothMap_apply,
    id_eq] using
    (DSmoothMap.continuous_eval (X := M) (Y := N)).comp
      (dSmooth_toDSmoothMap.continuous.prodMap continuous_id)

section WeakWhitney

open scoped TauCeti.ManifoldWeakWhitney

/-- The identity map on {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is continuous from the functional
D-topology to the weak Whitney $`C^{\infty}` topology. -/
theorem continuous_dTopology_manifoldWeakWhitney [IsManifold 𝓘(ℝ, F) ∞ N] :
    @Continuous C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯
      _root_.Diffeology.dTopology ContMDiffMap.manifoldWeakWhitneyTopology id :=
  continuous_dTopology_dom_iff.mpr fun n p hp ↦ by
    have h : ContMDiff (𝓘(ℝ, 𝔼ⁿ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun ux : 𝔼ⁿ × M ↦ p ux.1 ux.2) :=
      isPlot_contMDiffMap_iff.mp hp
    exact h.continuous_manifoldWeakWhitney

/-- The functional D-topology on {lean}`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯` is finer than (or equal to) the
weak Whitney $`C^{\infty}` topology: every weak-Whitney open set is open in the functional
D-topology. -/
theorem dTopology_le_manifoldWeakWhitneyTopology [IsManifold 𝓘(ℝ, F) ∞ N] :
    (_root_.Diffeology.dTopology : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) ≤
      ContMDiffMap.manifoldWeakWhitneyTopology :=
  @continuous_id_iff_le _ _root_.Diffeology.dTopology ContMDiffMap.manifoldWeakWhitneyTopology |>.mp
    continuous_dTopology_manifoldWeakWhitney

end WeakWhitney

end PlotsAndTopology

/-! ### Smoothness of translation families on Lie groups and smooth monoids -/

section ContMDiffMul

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Mul G] [TopologicalSpace G] [ChartedSpace E G] [ContMDiffMul 𝓘(ℝ, E) ∞ G]
  [DiffeologicalSpace G] [IsContMDiffCompatible E G]

/-- Left multiplication {lean}`fun g : G ↦ smoothLeftMul 𝓘(ℝ, E) g` into
{lean}`C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, E), G⟯` on a manifold with smooth multiplication is diffeologically
smooth. -/
@[fun_prop]
theorem dSmooth_smoothLeftMul :
    _root_.Diffeology.DSmooth (fun g : G ↦ smoothLeftMul 𝓘(ℝ, E) g) := by
  refine ContMDiff.dSmooth_contMDiffMap ?_
  simpa only [L_apply] using (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G))

/-- Right multiplication {lean}`fun g : G ↦ smoothRightMul 𝓘(ℝ, E) g` into
{lean}`C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, E), G⟯` on a manifold with smooth multiplication is diffeologically
smooth. -/
@[fun_prop]
theorem dSmooth_smoothRightMul :
    _root_.Diffeology.DSmooth (fun g : G ↦ smoothRightMul 𝓘(ℝ, E) g) := by
  refine ContMDiff.dSmooth_contMDiffMap ?_
  simpa only [R_apply, Function.comp_def] using
    ((contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).comp
      (contMDiff_snd.prodMk contMDiff_fst))

end ContMDiffMul

end TauCeti.Diffeology
