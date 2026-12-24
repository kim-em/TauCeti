/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphism densities of a graphon

The homomorphism density $`t(F, W)` of a finite graph $`F` in a graphon $`W`: integrate, over all
maps $`x : V(F) \to \Omega`, the product of $`W` along the edges of $`F`.

```
t(F, W) = ∫ ∏_{e ∈ E(F)} W (x eᵢ) (x eⱼ) dμ^{V(F)}
```

*Edges are {name}`Sym2`, and no orientation is chosen.* An edge of a {name}`SimpleGraph` is a
{name}`Sym2` element, with no distinguished endpoint. Rather than pick a representative,
{forward (full := TauCeti.DenseGraphLimits.edgeFactor)}`edgeFactor` is built with {name}`Sym2.lift`
from the symmetric function $`(a, b) \mapsto W(x(a), x(b))` — symmetric exactly because a graphon
is. Choosing an orientation would work numerically but would leave every later proof carrying a
well-definedness obligation that the {name}`Sym2.lift` formulation discharges once.

*The empty cases are not special-cased.* The empty product is $`1`, and the probability-measure
instance for {name (full := MeasureTheory.Measure.pi)}`Measure.pi` makes its integral $`1`,
including when the vertex type is empty. Nothing here needs a nonempty-carrier hypothesis.

## Main definitions

* {forward}`TauCeti.DenseGraphLimits.edgeFactor` — the value of $`W` on one edge, orientation-free;
* {forward}`TauCeti.DenseGraphLimits.homDensity` — the density $`t(F, W)`.

## Main results

* {forward (full := TauCeti.DenseGraphLimits.edgeFactor_congr)}`edgeFactor_congr` — an edge factor
  depends only on the assignment along that edge;
* {forward (full := TauCeti.DenseGraphLimits.edgeFactor_map)}`edgeFactor_map` — an edge factor is
  read along a map of vertex sets by pulling the assignment back;
* {forward (full := TauCeti.DenseGraphLimits.measurable_prod_edgeFactor)}`measurable_prod_edgeFactor`,
  {forward (full := TauCeti.DenseGraphLimits.prod_edgeFactor_nonneg)}`prod_edgeFactor_nonneg`,
  {forward (full := TauCeti.DenseGraphLimits.prod_edgeFactor_le_one)}`prod_edgeFactor_le_one` and
  {forward (full := TauCeti.DenseGraphLimits.integrable_prod_edgeFactor)}`integrable_prod_edgeFactor`
  — the basic analytic facts about a finite product of edge factors, each edge read in its own
  graphon. The integrand of {forward (full := TauCeti.DenseGraphLimits.homDensity)}`homDensity` is
  the special case of one graphon on the edges of $`F`, and the telescoping proof of the counting
  lemma needs the general form;
* {forward (full := TauCeti.DenseGraphLimits.prod_edgeFactor_eq_ite_of_apply_eq_ite)}`prod_edgeFactor_eq_ite_of_apply_eq_ite`
  — for a graphon that is the adjacency indicator of a graph on its carrier, the edge product of
  $`F` is the indicator that the vertex assignment carries every edge of $`F` to an edge of that
  graph;
* {forward (full := TauCeti.DenseGraphLimits.homDensity_nonneg)}`homDensity_nonneg`,
  {forward (full := TauCeti.DenseGraphLimits.homDensity_le_one)}`homDensity_le_one` —
  $`t(F, W) \in [0, 1]`, with no hypotheses;
* {forward (full := TauCeti.DenseGraphLimits.homDensity_const)}`homDensity_const` — the Erdős–Rényi
  value $`t(F, W_p) = p^e(F)`, the first real consumer of both the graphon carrier and this
  definition.

## References

* L. Lovász, _Large Networks and Graph Limits_, AMS Colloquium Publications 60 (2012), §7.2.
-/

public section

noncomputable section

open MeasureTheory

open scoped unitInterval

namespace TauCeti

namespace DenseGraphLimits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*}

/-- The value of a graphon on a single edge, as a function of the vertex assignment.

Built with {name}`Sym2.lift` from {lean}`fun a b => W (x a) (x b)`, which is symmetric because
{lean}`W` is, so no orientation of the edge is chosen. -/
def edgeFactor (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b => W (x a) (x b), fun a b => W.symm (x a) (x b)⟩ e

@[simp]
theorem edgeFactor_mk (W : Graphon Ω μ) (x : V → Ω) (a b : V) :
    edgeFactor W x s(a, b) = W (x a) (x b) := (rfl)

/-- Each edge factor is nonnegative, since a graphon is. -/
theorem edgeFactor_nonneg (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) : 0 ≤ edgeFactor W x e := by
  induction e using Sym2.ind with | _ a b => exact W.nonneg _ _

/-- Each edge factor is at most $`1`, since a graphon is. -/
theorem edgeFactor_le_one (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) : edgeFactor W x e ≤ 1 := by
  induction e using Sym2.ind with | _ a b => exact W.le_one _ _

/-- Each edge factor depends measurably on the vertex assignment. -/
theorem measurable_edgeFactor (W : Graphon Ω μ) (e : Sym2 V) :
    Measurable fun x : V → Ω => edgeFactor W x e := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : Measurable fun x : V → Ω => (x a, x b) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact W.measurable.comp h

/-- The value of a graphon on an edge depends only on the vertex assignment along that edge.  This
is what lets an edge factor be read off after the assignment has been altered away from the edge. -/
theorem edgeFactor_congr (W : Graphon Ω μ) {x y : V → Ω} {e : Sym2 V}
    (h : ∀ v ∈ e, x v = y v) : edgeFactor W x e = edgeFactor W y e := by
  induction e using Sym2.ind with
  | _ a b => rw [edgeFactor_mk, edgeFactor_mk, h a (by simp), h b (by simp)]

/-- Reading an edge after pushing it forward along a map of vertex sets is reading the original
edge in the pulled-back assignment. -/
@[simp]
theorem edgeFactor_map {V' : Type*} (W : Graphon Ω μ) (f : V → V') (x : V' → Ω) (e : Sym2 V) :
    edgeFactor W x (Sym2.map f e) = edgeFactor W (x ∘ f) e := by
  induction e using Sym2.ind with | _ a b => simp

/-- A finite product of edge factors, each edge read in its own graphon, depends measurably on the
vertex assignment. -/
theorem measurable_prod_edgeFactor (E : Finset (Sym2 V)) (G : Sym2 V → Graphon Ω μ) :
    Measurable fun x : V → Ω => ∏ e ∈ E, edgeFactor (G e) x e :=
  Finset.measurable_prod _ fun e _ => measurable_edgeFactor (G e) e

/-- A finite product of edge factors is nonnegative. -/
theorem prod_edgeFactor_nonneg (E : Finset (Sym2 V)) (G : Sym2 V → Graphon Ω μ) (x : V → Ω) :
    0 ≤ ∏ e ∈ E, edgeFactor (G e) x e :=
  Finset.prod_nonneg fun e _ => edgeFactor_nonneg (G e) x e

/-- A finite product of edge factors is at most $`1`: every factor lies in $`[0, 1]`. -/
theorem prod_edgeFactor_le_one (E : Finset (Sym2 V)) (G : Sym2 V → Graphon Ω μ) (x : V → Ω) :
    ∏ e ∈ E, edgeFactor (G e) x e ≤ 1 :=
  Finset.prod_le_one₀ (fun e _ => edgeFactor_nonneg (G e) x e)
    fun e _ => edgeFactor_le_one (G e) x e

open scoped Classical in
/-- *The edge product of an adjacency indicator.* If the graphon {lean}`W` is the adjacency
indicator of a graph {lean}`G` on its carrier, the product of {name}`edgeFactor` over the edges of
{lean}`F` at {lean}`x` is $`1` exactly when {lean}`x` carries every edge of {lean}`F` to an edge of
{lean}`G`, and $`0` otherwise. -/
theorem prod_edgeFactor_eq_ite_of_apply_eq_ite (F : SimpleGraph V) [Fintype F.edgeSet]
    {W : Graphon Ω μ} {G : SimpleGraph Ω} [DecidableRel G.Adj]
    (hW : ∀ a b, W a b = if G.Adj a b then 1 else 0) (x : V → Ω) :
    ∏ e ∈ F.edgeFinset, edgeFactor W x e
      = if ∀ a b, F.Adj a b → G.Adj (x a) (x b) then (1 : ℝ) else 0 := by
  -- each edge factor is the indicator of the edge set of the pulled-back graph `G.comap x`
  have hfac : ∀ e : Sym2 V, edgeFactor W x e = if e ∈ (G.comap x).edgeSet then 1 else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ a b => simp [hW]
  rw [Finset.prod_congr rfl fun e _ => hfac e, Finset.prod_boole]
  simp [Sym2.forall]

variable [Fintype V]

/-- A finite product of edge factors is integrable against the product measure: it is measurable
and $`[0, 1]`-valued on a probability space. -/
theorem integrable_prod_edgeFactor (E : Finset (Sym2 V)) (G : Sym2 V → Graphon Ω μ) :
    Integrable (fun x : V → Ω => ∏ e ∈ E, edgeFactor (G e) x e)
      (Measure.pi fun _ : V => μ) := by
  refine Integrable.mono' (integrable_const 1)
    (measurable_prod_edgeFactor E G).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (prod_edgeFactor_nonneg E G x)]
  exact prod_edgeFactor_le_one E G x

/-- The *homomorphism density* $`t(F, W)`: the integral, over vertex assignments, of the product of
{lean}`W` along the edges of {lean}`F`.

Outside this module, use {forward}`homDensity_def` to unfold {name}`homDensity`; its definition is
intentionally not exposed across module boundaries. -/
def homDensity (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) : ℝ :=
  ∫ x, ∏ e ∈ F.edgeFinset, edgeFactor W x e ∂(Measure.pi fun _ : V => μ)

variable (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ)

/-- The defining integral of {name}`homDensity`.

Outside this module, use this to unfold {name}`homDensity`; its definition is intentionally not
exposed across module boundaries, so {name}`rfl` will not do it. -/
theorem homDensity_def :
    homDensity F W =
      ∫ x, ∏ e ∈ F.edgeFinset, edgeFactor W x e ∂(Measure.pi fun _ : V => μ) := (rfl)

/-- The integrand of {name}`homDensity` is nonnegative. -/
theorem homDensity_integrand_nonneg (x : V → Ω) :
    0 ≤ ∏ e ∈ F.edgeFinset, edgeFactor W x e :=
  prod_edgeFactor_nonneg F.edgeFinset (fun _ => W) x

/-- The integrand of {name}`homDensity` is at most $`1`: it is a product of factors in $`[0, 1]`. -/
theorem homDensity_integrand_le_one (x : V → Ω) :
    ∏ e ∈ F.edgeFinset, edgeFactor W x e ≤ 1 :=
  prod_edgeFactor_le_one F.edgeFinset (fun _ => W) x

/-- The integrand of {name}`homDensity` is integrable: it is measurable and bounded on a probability
space. -/
theorem integrable_homDensity_integrand :
    Integrable (fun x : V → Ω => ∏ e ∈ F.edgeFinset, edgeFactor W x e)
      (Measure.pi fun _ : V => μ) :=
  integrable_prod_edgeFactor F.edgeFinset fun _ => W

/-- A homomorphism density is nonnegative. -/
theorem homDensity_nonneg : 0 ≤ homDensity F W :=
  integral_nonneg fun x => homDensity_integrand_nonneg F W x

/-- A homomorphism density is at most $`1`. -/
theorem homDensity_le_one : homDensity F W ≤ 1 := by
  have h : homDensity F W ≤ ∫ _ : V → Ω, (1 : ℝ) ∂(Measure.pi fun _ : V => μ) :=
    integral_mono (integrable_homDensity_integrand F W) (integrable_const 1)
      fun x => homDensity_integrand_le_one F W x
  simpa using h

/-- *The Erdős–Rényi value.* The constant graphon with parameter {lean}`p` has
$`t(F, W_p) = p^e(F)`. -/
@[simp]
theorem homDensity_const (p : I) :
    homDensity F (Graphon.const μ p) = (p : ℝ) ^ F.edgeFinset.card := by
  have hfac : ∀ (x : V → Ω) (e : Sym2 V), edgeFactor (Graphon.const μ p) x e = (p : ℝ) := by
    intro x e
    induction e using Sym2.ind with | _ a b => exact Graphon.const_apply μ p (x a) (x b)
  have : (fun x : V → Ω => ∏ e ∈ F.edgeFinset, edgeFactor (Graphon.const μ p) x e)
      = fun _ => (p : ℝ) ^ F.edgeFinset.card := by
    funext x
    rw [Finset.prod_congr rfl fun e _ => hfac x e, Finset.prod_const]
  rw [homDensity, this]
  simp

end DenseGraphLimits

end TauCeti
