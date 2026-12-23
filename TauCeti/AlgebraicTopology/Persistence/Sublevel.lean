/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interleaving
public import TauCeti.AlgebraicTopology.Singular.CompactSupport
public import TauCeti.Topology.Order.Sublevel
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Persistent homology of filtered spaces and the stability of sublevel persistence

A monotone family $`F : \mathbb{R} \to \operatorname{Set}(X)` of subsets of a topological space is a
filtration of $`X`. Its persistent homology in degree $`p` with coefficients in a ring $`R` is the
persistence module $`t \mapsto H_p(F(t); R)` of singular homology, whose structure maps are induced
by the inclusions $`F s \subseteq F t`. The two main instances are the sublevel filtration
$`t \mapsto \{x \mid f(x) \le t\}` of a real function $`f`, and the offsets of a subset $`A` of a
metric space, the sublevel filtration of the distance function
$`x \mapsto \operatorname{infDist}(x, A)`.

Sublevel persistence is stable: functions within uniform distance $`\delta` have sublevel
filtrations that are nested up to a shift by $`\delta`,
$`\{f \le t\} \subseteq \{g \le t + \delta\} \subseteq \{f \le t + 2\delta\}`, and functoriality of
homology turns these inclusions into a $`\delta`-interleaving of their sublevel modules (Chazal–de
Silva–Glisse–Oudot, _The Structure and Stability of Persistence Modules_, Example 4.3, p. 69).
Distance functions of two sets differ uniformly by at most the Hausdorff distance of the sets, so
their offset modules are interleaved by the Hausdorff distance.

## Main definitions

* {forward}`TauCeti.setFiltrationModule` applied to $`R`, $`F`, $`hF` and $`p`: the degree-$`p`
  persistent homology $`t \mapsto H_p(F(t); R)` of a filtration $`F` of a topological space.
* {forward}`TauCeti.sublevelModule` applied to $`R`, $`f` and $`p`: the persistent homology of the
  sublevel sets $`\{x \mid f(x) \le t\}` of $`f`.
* {forward}`TauCeti.offsetModule` applied to $`R`, $`A` and $`p`: the persistent homology of the
  offsets of $`A`, the sublevel module of $`x \mapsto \operatorname{infDist}(x, A)`; it vanishes at
  negative radii ({forward}`TauCeti.isZero_offsetModule_obj`).

## Main results

* {forward}`TauCeti.isInterleaved_setFiltrationModule`: filtrations $`F` and $`G` with
  $`F t \subseteq G (t + \delta)` and $`G t \subseteq F (t + \delta)` have $`\delta`-interleaved
  persistent homology in every degree.
* {forward}`TauCeti.isInterleaved_sublevelModule`: functions with $`|f x - g x| \le \delta`
  everywhere have $`\delta`-interleaved sublevel modules in every degree.
* {forward}`TauCeti.interleavingDist_sublevelModule_le`: the interleaving distance between the
  sublevel modules of $`f` and $`g` is at most $`\sup_x \operatorname{edist}(f(x), g(x))`, the
  uniform distance of $`f` and $`g`.
* {forward}`TauCeti.isInterleaved_offsetModule`,
  {forward}`TauCeti.interleavingDist_offsetModule_le`: the offset modules of $`A` and $`B` are
  interleaved by their Hausdorff distance.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric
open scoped NNReal ENNReal

namespace TauCeti

variable (R : Type) [Ring R] {X : Type} [TopologicalSpace X]

/-- The persistent homology of a filtration: for a monotone family {lean}`F` of subsets of
{lean}`X`, the persistence module $`t \mapsto H_p(F(t); R)` of degree-{lean}`p` singular homology
with coefficients in {lean}`R`, whose structure maps are induced by the inclusions
$`F s \subseteq F t`. It is the diagram of subspaces {name}`TauCeti.subsetDiagram` followed by
singular homology. -/
@[expose]
def setFiltrationModule (F : ℝ → Set X) (hF : Monotone F) (p : ℕ) : PersistenceModule R :=
  subsetDiagram (X := TopCat.of X) hF ⋙
    (singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)

@[simp]
theorem setFiltrationModule_obj (F : ℝ → Set X) (hF : Monotone F) (p : ℕ) (t : ℝ) :
    (setFiltrationModule R F hF p).obj t =
      ((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (F t)) :=
  (rfl)

@[simp]
theorem setFiltrationModule_map (F : ℝ → Set X) (hF : Monotone F) (p : ℕ) {s t : ℝ}
    (f : s ⟶ t) :
    (setFiltrationModule R F hF p).map f =
      ((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (ContinuousMap.inclusion (hF f.le))) :=
  (rfl)

/-- At a level where the filtration is empty, its persistent homology vanishes in every degree. -/
theorem isZero_setFiltrationModule_obj {F : ℝ → Set X} (hF : Monotone F) (p : ℕ) {t : ℝ}
    (ht : F t = ∅) : IsZero ((setFiltrationModule R F hF p).obj t) :=
  have : IsEmpty (F t) := Set.isEmpty_coe_sort.2 ht
  isZero_singularHomology_of_isEmpty _ (TopCat.of (F t)) p

/-- The sublevel functor of {lean}`f` is the diagram of subspaces of its sublevel filtration: both
send a level $`b` to the sublevel $`\{x \mid f(x) \le b\}`, and $`a \le b` to the inclusion of
sublevels. -/
theorem sublevelFunctor_eq_subsetDiagram {Y : Type*} [TopologicalSpace Y] {β : Type*}
    [Preorder β] (f : Y → β) :
    sublevelFunctor f = subsetDiagram (X := TopCat.of Y) (sublevel_mono f) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ h ↦ by
    -- both maps are inclusions of sublevels, which are the identity on points
    ext
    rfl

/-- The persistent homology of the sublevel sets of {lean}`f`: the persistence module
$`t \mapsto H_p(\{x \mid f(x) \le t\}; R)`, the sublevel functor {lean}`TauCeti.sublevelFunctor f`
followed by singular homology, so its structure maps are induced by the inclusions of sublevel sets.
-/
@[expose]
def sublevelModule (f : X → ℝ) (p : ℕ) : PersistenceModule R :=
  sublevelFunctor f ⋙ (singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)

/-- The sublevel module is the persistent homology of the sublevel filtration. -/
theorem sublevelModule_eq_setFiltrationModule (f : X → ℝ) (p : ℕ) :
    sublevelModule R f p =
      setFiltrationModule R (fun t ↦ {x | f x ≤ t}) (sublevel_mono f) p := by
  rw [sublevelModule, sublevelFunctor_eq_subsetDiagram, setFiltrationModule]

@[simp]
theorem sublevelModule_obj (f : X → ℝ) (p : ℕ) (t : ℝ) :
    (sublevelModule R f p).obj t =
      ((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of {x | f x ≤ t}) :=
  (rfl)

@[simp]
theorem sublevelModule_map (f : X → ℝ) (p : ℕ) {s t : ℝ} (h : s ⟶ t) :
    (sublevelModule R f p).map h =
      ((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (sublevelInclusion f s t h.le)) := by
  rw [sublevelInclusion_eq_inclusion, ← setFiltrationModule_map R _ (sublevel_mono f)]
  -- the two modules have the same objects, so the `eqToHom`s are identities
  exact (Functor.congr_hom (sublevelModule_eq_setFiltrationModule R f p) h).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- Below the values of {lean}`f` the sublevel set is empty, so the sublevel module vanishes there
in every degree. -/
theorem isZero_sublevelModule_obj {f : X → ℝ} (p : ℕ) {t : ℝ} (ht : ∀ x, t < f x) :
    IsZero ((sublevelModule R f p).obj t) := by
  rw [sublevelModule_eq_setFiltrationModule]
  exact isZero_setFiltrationModule_obj R (sublevel_mono f) p
    (Set.eq_empty_of_forall_notMem fun x hx ↦ (ht x).not_ge hx)

/-- The persistent homology of the offsets of a set {lean}`A` in a pseudometric space: the sublevel
module of the distance function $`x \mapsto \operatorname{infDist}(x, A)`. For $`r \ge 0` the
sublevel set at $`r` is the closed $`r`-thickening of {lean}`A` when {lean}`A` is nonempty; for
$`A = \emptyset` the junk value $`\operatorname{infDist}(x) \emptyset = 0` makes it the whole space.
-/
def offsetModule {E : Type} [PseudoMetricSpace E] (A : Set E) (p : ℕ) : PersistenceModule R :=
  sublevelModule R (fun x ↦ infDist x A) p

theorem offsetModule_eq_sublevelModule {E : Type} [PseudoMetricSpace E] (A : Set E) (p : ℕ) :
    offsetModule R A p = sublevelModule R (fun x ↦ infDist x A) p :=
  (rfl)

/-- At a negative radius the offset of any set is empty, so the offset module vanishes there in
every degree. -/
theorem isZero_offsetModule_obj {E : Type} [PseudoMetricSpace E] (A : Set E) (p : ℕ) {r : ℝ}
    (hr : r < 0) : IsZero ((offsetModule R A p).obj r) :=
  offsetModule_eq_sublevelModule R A p ▸
    isZero_sublevelModule_obj R p fun _ ↦ hr.trans_le infDist_nonneg

/-- *Interleaved filtrations have interleaved persistent homology.* If
$`F t \subseteq G (t + \delta)` and $`G t \subseteq F (t + \delta)` for every $`t`, the persistent
homology modules of {lean}`F` and {lean}`G` are {lean}`δ`-interleaved in every degree, by the maps
induced by these inclusions. -/
theorem isInterleaved_setFiltrationModule {F G : ℝ → Set X} (hF : Monotone F) (hG : Monotone G)
    {δ : ℝ≥0} (hFG : ∀ t, F t ⊆ G (t + δ)) (hGF : ∀ t, G t ⊆ F (t + δ)) (p : ℕ) :
    IsInterleaved (setFiltrationModule R F hF p) (setFiltrationModule R G hG p) δ := by
  have I := Interleaving.ofMonotone (subsetDiagram (X := TopCat.of X) (U := id)
    monotone_id ⋙ (singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R))
    hF hG hFG hGF
  rw [← Functor.assoc, ← Functor.assoc, hF.functor_comp_subsetDiagram,
    hG.functor_comp_subsetDiagram] at I
  -- `I` interleaves the homology of `subsetDiagram` of `id ∘ F` and `id ∘ G`
  exact I.isInterleaved

/-- *Sublevel interleaving.* If $`|f x - g x| \le \delta` for every $`x`, the inclusions
$`\{f \le t\} \subseteq \{g \le t + \delta\}` and $`\{g \le t\} \subseteq \{f \le t + \delta\}` give
a {lean}`δ`-interleaving of the sublevel modules of {lean}`f` and {lean}`g` in every degree
(Chazal–de Silva–Glisse–Oudot, Example 4.3, p. 69). -/
theorem isInterleaved_sublevelModule {f g : X → ℝ} {δ : ℝ≥0} (h : ∀ x, |f x - g x| ≤ δ)
    (p : ℕ) : IsInterleaved (sublevelModule R f p) (sublevelModule R g p) δ := by
  rw [sublevelModule_eq_setFiltrationModule, sublevelModule_eq_setFiltrationModule]
  exact isInterleaved_setFiltrationModule R (sublevel_mono f) (sublevel_mono g)
    (fun _ x hx ↦ by have := (abs_le.1 (h x)).1; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith)
    (fun _ x hx ↦ by have := (abs_le.1 (h x)).2; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith)
    p

/-- *Stability of sublevel persistence.* The interleaving distance between the sublevel modules of
{lean}`f` and {lean}`g` is at most the uniform distance {lean}`⨆ x, edist (f x) (g x)` of {lean}`f`
and {lean}`g`. -/
theorem interleavingDist_sublevelModule_le (f g : X → ℝ) (p : ℕ) :
    interleavingDist (sublevelModule R f p) (sublevelModule R g p) ≤ ⨆ x, edist (f x) (g x) := by
  set D := ⨆ x, edist (f x) (g x)
  rcases eq_or_ne D ⊤ with hD | hD
  · exact hD ▸ le_top
  refine (isInterleaved_sublevelModule R (δ := D.toNNReal) (fun x ↦ ?_) p).interleavingDist_le
    |>.trans_eq (ENNReal.coe_toNNReal hD)
  rw [ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.ofReal_le_iff_le_toReal hD, ← Real.dist_eq,
    ← edist_dist]
  exact le_iSup (fun x ↦ edist (f x) (g x)) x

variable {E : Type} [PseudoMetricSpace E]

/-- *Interleaving of offsets.* When the Hausdorff extended distance of {lean}`A` and {lean}`B` is
finite, their distance functions differ uniformly by at most their Hausdorff distance, so their
offset modules are interleaved by it in every degree. -/
theorem isInterleaved_offsetModule {A B : Set E} (h : hausdorffEDist A B ≠ ⊤) (p : ℕ) :
    IsInterleaved (offsetModule R A p) (offsetModule R B p) (hausdorffDist A B).toNNReal :=
  isInterleaved_sublevelModule R (fun x ↦ (abs_infDist_sub_infDist_le_hausdorffDist h x).trans
    (Real.le_coe_toNNReal _)) p

/-- *Stability of offsets.* The interleaving distance between the offset modules of {lean}`A` and
{lean}`B` is at most their Hausdorff extended distance. -/
theorem interleavingDist_offsetModule_le (A B : Set E) (p : ℕ) :
    interleavingDist (offsetModule R A p) (offsetModule R B p) ≤ hausdorffEDist A B := by
  rcases eq_or_ne (hausdorffEDist A B) ⊤ with h | h
  · exact h ▸ le_top
  refine (isInterleaved_offsetModule R h p).interleavingDist_le.trans_eq ?_
  rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hausdorffDist_nonneg, hausdorffDist,
    ENNReal.ofReal_toReal h]

end TauCeti
