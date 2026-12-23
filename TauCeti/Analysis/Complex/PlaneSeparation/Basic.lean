/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Circle
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Piecewise
import scripts.DocRoles

set_option doc.verso true

/-!
# Borsuk's separation criterion and Janiszewski's theorem

Two points $`a`, $`b` of the plane lie in the same connected component of the complement of a
compact set $`K` *exactly when* the _Borsuk map_ $`z \mapsto (z - a) / (z - b)` admits a continuous
logarithm on $`K`. {module}`TauCeti.Analysis.Complex.ContinuousLog.Basic` introduces the predicate
{name}`TauCeti.HasContinuousLogOn` and proves the implication that needs no duality — a logarithm
exists as soon as the two points are joined inside $`K^c`
({name}`TauCeti.hasContinuousLogOn_sub_div_sub`) — and records the converse as the missing input.
This file proves the converse, {forward}`TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn`,
and reads the resulting equivalence off as *Janiszewski's theorem*: two bounded closed sets whose
intersection is preconnected, neither of which separates $`a` from $`b`, have a union that does not
separate them either.

## The argument

Boundedness of $`K` is essential: the real axis separates $`i` from $`-i`, yet the Borsuk map of
that pair is a homeomorphism of $`\mathbb{R}` onto the circle minus a point and so has a logarithm.
What boundedness buys is that at most one component of $`K^c` is unbounded
({name}`TauCeti.connectedComponentIn_compl_eq_of_unbounded_component`), so of two points in
_different_ components at least one — say $`a`, after exchanging them and inverting the Borsuk map —
has a *bounded* component $`V`.

Suppose then that the Borsuk map has a logarithm $`h` on $`K`. Extend $`h` to a continuous
$`H : \mathbb{C} \to \mathbb{C}` by Tietze and put $`G = \exp \circ H`: a _nowhere-vanishing_
continuous function on the whole plane agreeing with $`(z - a) / (z - b)` on $`K`. The component
$`V` is open, its frontier lies in $`K`
({name}`TauCeti.frontier_connectedComponentIn_subset_compl`), and $`b` misses
$`\operatorname{closure}(V) = V \cup \operatorname{frontier}(V)`. The globally continuous functions
$`z \mapsto G(z) \cdot (z - b)` and $`z \mapsto z - a` agree on
$`\operatorname{frontier}(\operatorname{closure}(V)) \subseteq \operatorname{frontier}(V) \subseteq K`,
because there $`G(z) \cdot (z - b) = ((z - a) / (z - b)) \cdot (z - b) = z - a`. Therefore
{name}`Continuous.piecewise` shows that their piecewise combination

>
$`\Phi(z) = \begin{cases} G(z) \cdot (z - b) & z \in \operatorname{closure}(V) \\ z - a & \text{otherwise} \end{cases}`

is continuous, and it vanishes nowhere: on $`\operatorname{closure}(V)` because $`G` is zero-free
and $`b \notin \operatorname{closure}(V)`, off $`\operatorname{closure}(V)` because $`a \in V`.

A zero-free continuous function on the plane has a continuous logarithm by
{name}`Complex.exists_continuousOn_eqOn_exp_comp`, hence so does its restriction to any circle. But
$`V` is bounded, so a large enough circle about $`a` misses $`\operatorname{closure}(V)`, and there
$`\Phi z = z - a`, which has *no* continuous logarithm on a circle about $`a`
({name}`TauCeti.not_hasContinuousLogOn_sub_sphere`, the classical winding obstruction, proved in
{module}`TauCeti.Analysis.Complex.ContinuousLog.Circle`). That contradiction is the theorem.

Nothing in the argument looks at curves inside $`K`, or asks $`K` to be connected, locally
connected, or to contain an arc; $`K` enters only through the frontier of one component of its
complement.

## Relation to the Carathéodory correspondence

The crosscut argument for the Carathéodory boundary correspondence does not depend on plane
separation:
{name (scope := "TauCeti.Analysis.Complex.Conformal.Crosscut.Inside")}`TauCeti.image_inter_ball_subset_filledHull_of_diam_lt_of_isPreconnected_sdiff_singleton`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Inside` avoids a plane-separation
hypothesis by taking $`K \setminus \{f(z_0)\}` is preconnected instead, which
{name (scope := "TauCeti.Topology.JordanCurve.Separation")}`IsJordanCurve.isPathConnected_sdiff_singleton`
discharges. The classical route through Janiszewski's theorem, set up in
{module}`TauCeti.Analysis.Complex.ContinuousLog.Basic`, needs the converse direction of its
Borsuk-map criterion; this file supplies it, so {forward}`TauCeti.janiszewski` is available to that
route as well.

Mathlib has no separation theory for the plane and no Jordan curve theorem. The lifting of a
zero-free continuous function through {name}`Complex.exp` is supplied by Mathlib's
{name}`Complex.exists_continuousOn_eqOn_exp_comp`.

## Janiszewski's second theorem

The same logarithms give the companion statement: if $`S` and $`T` are closed and connected and
their intersection is bounded but *not* connected, then $`S \cup T` separates the plane. Split
$`S \cap T` into two disjoint closed pieces $`P \ni a` and $`Q \ni b`; the frontier $`Z` of a thin
neighbourhood of $`P` is a compact set missing $`S \cap T` that separates $`a` from $`b`, so by
Borsuk's theorem the Borsuk map of $`a` and $`b` has no continuous logarithm on $`Z`. If the
complement of $`S \cup T` were connected, one would exist: cut $`Z` into the closed part $`Z_S`
nearer to $`T` than to $`S`, which misses $`S`, and the closed part $`Z_T` nearer to $`S`, which
misses $`T`; their overlap misses $`S \cup T`, so it lies in a compact connected set $`L` off
$`S \cup T`. Then $`Z_S \cup L` misses the connected set $`S` through $`a` and $`b`, so the map has
a logarithm there, likewise on $`Z_T \cup L`, and the two logarithms glue along their connected
overlap $`L`. The argument is the Mayer–Vietoris sequence for $`S^c` and $`T^c`, read in degree zero
through continuous logarithms.

## Filled hulls through logarithms

Taking for $`b` a point far to the left of a bounded closed set $`K`, Borsuk's theorem says that
$`z \mapsto z - a` has a continuous logarithm on $`K` exactly when $`a` lies outside the filled hull
of $`K`.

## Main results

* {forward}`TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn` — *Borsuk's separation theorem*:
  a continuous logarithm of the Borsuk map on a bounded closed set puts the two points in one
  component of the complement.
* {forward}`TauCeti.hasContinuousLogOn_sub_div_sub_iff` — the resulting equivalence.
* {forward}`TauCeti.janiszewski` — *Janiszewski's theorem*.
* {forward}`TauCeti.hasContinuousLogOn_sub_div_sub_of_isPreconnected_compl_union` — if two closed
  connected sets do not together separate the plane, the Borsuk map of two of their common points
  has a continuous logarithm on every compact set missing their intersection.
* {forward}`TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter` — *Janiszewski's
  second theorem*: two closed connected sets with bounded disconnected intersection separate the
  plane.
* {forward}`TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull` — a point lies outside the filled
  hull of a bounded closed set exactly when the map to it has a continuous logarithm there.

## References

* K. Borsuk, _Über Schnitte der euklidischen Räume_, Math. Ann. *106* (1932), 239–248.
* S. Janiszewski, _Sur les coupures du plan faites par les continus_, Prace Mat.-Fiz. *26* (1913).
* R. B. Burckel, _An Introduction to Classical Complex Analysis I_, §4.
* J. R. Munkres, _Topology_, §61–63.
-/

public section

namespace TauCeti

open Bornology Complex Metric Set

open scoped Real

variable {K : Set ℂ} {a b : ℂ}

/-! ## Borsuk's separation theorem -/

/-- The heart of {forward}`TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn`, in the case
where the component of the _first_ point is bounded. The two points are then exchanged, and the
Borsuk map inverted, to cover the other case. -/
private theorem not_hasContinuousLogOn_of_isBounded_connectedComponentIn (hK : IsClosed K)
    (ha : a ∉ K) (hb : b ∉ K) (hab : b ∉ connectedComponentIn Kᶜ a)
    (hVb : IsBounded (connectedComponentIn Kᶜ a)) :
    ¬ HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by
  classical
  rw [hasContinuousLogOn_iff]
  rintro ⟨h, hcont, heq⟩
  set V := connectedComponentIn Kᶜ a with hVdef
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ K := by
    simpa [hVdef] using frontier_connectedComponentIn_subset_compl (X := ℂ) hK.isOpen_compl a
  have hbcl : b ∉ closure V := by
    rw [closure_eq_self_union_frontier]
    exact fun hmem => hmem.elim hab fun h => hb (hfr h)
  -- extend the logarithm to the whole plane and exponentiate it
  obtain ⟨H, hH⟩ :=
    ContinuousMap.exists_restrict_eq (Y := ℂ) hK ⟨K.domRestrict h, hcont.domRestrict⟩
  have hHK : ∀ z ∈ K, H z = h z := fun z hz => by
    simpa using DFunLike.congr_fun hH ⟨z, hz⟩
  set G : ℂ → ℂ := fun z => Complex.exp (H z)
  have hGK : ∀ z ∈ K, G z = (z - a) / (z - b) := fun z hz =>
    (congrArg Complex.exp (hHK z hz)).trans (heq z hz)
  -- the two sides of `closure V` glue into a zero-free continuous function
  set Φ : ℂ → ℂ := (closure V).piecewise (fun z => G z * (z - b)) (fun z => z - a) with hΦdef
  have hglue : ∀ z ∈ frontier (closure V), G z * (z - b) = z - a := fun z hz => by
    have hzK : z ∈ K := hfr (frontier_closure_subset hz)
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun hzeq => hb (hzeq ▸ hzK)
    rw [hGK z hzK, div_mul_cancel₀ _ hzb]
  have hΦc : Continuous Φ := by
    have h₁ : Continuous fun z : ℂ => G z * (z - b) := by
      have : Continuous G := Complex.continuous_exp.comp H.continuous
      fun_prop
    exact h₁.piecewise hglue (by fun_prop)
  have hΦ0 : ∀ z, Φ z ≠ 0 := by
    intro z
    by_cases hz : z ∈ closure V
    · rw [hΦdef, piecewise_eq_of_mem _ _ _ hz]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (sub_ne_zero.mpr fun hzeq => hbcl (hzeq ▸ hz))
    · rw [hΦdef, piecewise_eq_of_notMem _ _ _ hz]
      exact sub_ne_zero.mpr fun hzeq => hz (hzeq ▸ subset_closure haV)
  -- a large circle about `a` misses `closure V`, and there `Φ` is the map to the centre
  obtain ⟨R, hR, hRsub⟩ := hVb.closure.subset_ball_lt 0 a
  have hsphere : EqOn Φ (fun z => z - a) (sphere a R) := by
    intro z hz
    have hzcl : z ∉ closure V := fun hmem => (mem_ball.mp (hRsub hmem)).ne (mem_sphere.mp hz)
    rw [hΦdef, piecewise_eq_of_notMem _ _ _ hzcl]
  have hUc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hΦc.continuousOn (by rintro ⟨z, _, hz⟩; exact hΦ0 z hz)
  have hΦlog : HasContinuousLogOn Φ univ :=
    hasContinuousLogOn_iff.mpr
      ⟨L, hLc, fun z hz ↦ by simpa only [Function.comp_apply] using hLeq hz⟩
  exact not_hasContinuousLogOn_sub_sphere hR.le a
    ((hΦlog.mono (subset_univ _)).congr hsphere)

/-- *Borsuk's separation theorem.* If the Borsuk map $`z \mapsto (z - a) / (z - b)` of two points
outside a bounded closed set $`K \subseteq \mathbb{C}` has a continuous logarithm on {lean}`K`, then
{lean}`K` does not separate them: {lean}`b` lies in the connected component of {lean}`a` in $`K^c`.

That the two points lie outside {lean}`K` is not assumed: the Borsuk map vanishes at {lean}`a` and,
by the division convention, at {lean}`b` as well, so a logarithm on {lean}`K` already excludes both
from {lean}`K`.

This is the converse of {name}`TauCeti.hasContinuousLogOn_sub_div_sub`, and the direction that fails
without boundedness — the real axis separates $`i` from $`-i` while carrying a logarithm of their
Borsuk map. -/
theorem mem_connectedComponentIn_of_hasContinuousLogOn (hK : IsClosed K) (hKb : IsBounded K)
    (hlog : HasContinuousLogOn (fun z => (z - a) / (z - b)) K) :
    b ∈ connectedComponentIn Kᶜ a := by
  have ha : a ∉ K := fun hmem => hlog.ne_zero hmem (by simp)
  have hb : b ∉ K := fun hmem => hlog.ne_zero hmem (by simp)
  by_contra hab
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  rcases mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn hrank hKb hab with
    hA | hB
  · exact not_hasContinuousLogOn_of_isBounded_connectedComponentIn hK ha hb hab
      (mem_filledHull_iff.mp hA) hlog
  · have hba : a ∉ connectedComponentIn Kᶜ b := fun hmem =>
      hab (connectedComponentIn_eq hmem ▸ mem_connectedComponentIn hb)
    refine not_hasContinuousLogOn_of_isBounded_connectedComponentIn hK hb ha hba
      (mem_filledHull_iff.mp hB) ?_
    exact hlog.inv.congr fun z _ => inv_div _ _

/-- *The Borsuk criterion.* For two points outside a bounded closed set $`K \subseteq \mathbb{C}`,
the Borsuk map $`z \mapsto (z - a) / (z - b)` has a continuous logarithm on {lean}`K` exactly when
{lean}`K` fails to separate the two points; both sides already force {lean}`a` and {lean}`b` outside
{lean}`K`. The easy direction is {name}`TauCeti.hasContinuousLogOn_sub_div_sub`, the hard one
{name}`TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn`. -/
theorem hasContinuousLogOn_sub_div_sub_iff (hK : IsClosed K) (hKb : IsBounded K) :
    HasContinuousLogOn (fun z => (z - a) / (z - b)) K ↔ b ∈ connectedComponentIn Kᶜ a :=
  ⟨mem_connectedComponentIn_of_hasContinuousLogOn hK hKb, hasContinuousLogOn_sub_div_sub hK⟩

/-! ## Janiszewski's theorem -/

/-- *Janiszewski's theorem.* If two bounded closed subsets {lean}`S`, {lean}`T` of the plane have
preconnected intersection and neither separates {lean}`a` from {lean}`b`, then their union does not
separate them either. -/
theorem janiszewski {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T) (hSb : IsBounded S)
    (hTb : IsBounded T) (hST : IsPreconnected (S ∩ T))
    (hSsep : b ∈ connectedComponentIn Sᶜ a) (hTsep : b ∈ connectedComponentIn Tᶜ a) :
    b ∈ connectedComponentIn (S ∪ T)ᶜ a :=
  mem_connectedComponentIn_of_hasContinuousLogOn (hS.union hT) (hSb.union hTb)
    ((hasContinuousLogOn_sub_div_sub hS hSsep).union hS hT hST
      (hasContinuousLogOn_sub_div_sub hT hTsep))

/-! ## Janiszewski's second theorem -/

/-- *If two closed connected sets do not separate the plane, logarithms of the Borsuk map of two
common points exist off their intersection.* Let {lean}`S`, {lean}`T` be closed and preconnected,
both containing {lean}`a` and {lean}`b`, with $`(S \cup T)^c` preconnected. Then
$`z \mapsto (z - a) / (z - b)` has a continuous logarithm on every compact {lean}`Z` disjoint from
$`S \cap T`. -/
theorem hasContinuousLogOn_sub_div_sub_of_isPreconnected_compl_union {S T Z : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hSc : IsPreconnected S) (hTc : IsPreconnected T)
    (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) (hD : IsPreconnected (S ∪ T)ᶜ) (hZ : IsCompact Z)
    (hZST : Disjoint Z (S ∩ T)) : HasContinuousLogOn (fun z => (z - a) / (z - b)) Z := by
  -- cut `Z` into the closed part `ZS` nearer to `T`, which misses `S`, and the part `ZT` nearer
  -- to `S`, which misses `T`
  set ZS := Z ∩ {z | infDist z T ≤ infDist z S}
  set ZT := Z ∩ {z | infDist z S ≤ infDist z T}
  have hZS : IsClosed ZS :=
    hZ.isClosed.inter (isClosed_le (continuous_infDist_pt T) (continuous_infDist_pt S))
  have hZT : IsClosed ZT :=
    hZ.isClosed.inter (isClosed_le (continuous_infDist_pt S) (continuous_infDist_pt T))
  have hmiss : ∀ {U V : Set ℂ}, IsClosed U → IsClosed V → a ∈ U → a ∈ V → Disjoint Z (U ∩ V) →
      Disjoint (Z ∩ {z | infDist z V ≤ infDist z U}) U := by
    intro U V hU hV haU haV hZUV
    refine disjoint_left.mpr fun z ⟨hzZ, hz⟩ hzU => disjoint_left.mp hZUV hzZ ⟨hzU, ?_⟩
    have h0 : infDist z U = 0 := (hU.mem_iff_infDist_zero ⟨a, haU⟩).mp hzU
    exact (hV.mem_iff_infDist_zero ⟨a, haV⟩).mpr (le_antisymm (h0 ▸ hz) infDist_nonneg)
  have hZSS : Disjoint ZS S := hmiss hS hT ha.1 ha.2 hZST
  have hZTT : Disjoint ZT T := hmiss hT hS ha.2 ha.1 (inter_comm S T ▸ hZST)
  -- their overlap misses `S ∪ T`, so it lies in a compact connected set `L` off `S ∪ T`
  have hE : ZS ∩ ZT ⊆ (S ∪ T)ᶜ := fun z hz hzST =>
    hzST.elim (disjoint_left.mp hZSS hz.1) (disjoint_left.mp hZTT hz.2)
  obtain ⟨L, hLc, hLp, hEL, hLD⟩ := exists_isCompact_isPreconnected_between
    (hZ.of_isClosed_subset (hZS.inter hZT) (inter_subset_left.trans inter_subset_left))
    (hS.union hT).isOpen_compl hD hE
  -- on `ZS ∪ L`, which misses the connected set `S` through `a` and `b`, the Borsuk map has a
  -- logarithm, and likewise on `ZT ∪ L`
  have hlog : ∀ {U Y : Set ℂ}, IsPreconnected U → a ∈ U → b ∈ U → U ⊆ S ∪ T → IsClosed Y →
      Disjoint Y U → HasContinuousLogOn (fun z => (z - a) / (z - b)) (Y ∪ L) :=
    fun {U Y} hUc haU hbU hUST hY hYU => hasContinuousLogOn_sub_div_sub (hY.union hLc.isClosed)
      (hUc.subset_connectedComponentIn (F := (Y ∪ L)ᶜ) haU (fun z hzU (hz : z ∈ Y ∪ L) => hz.elim
        (fun h => disjoint_left.mp hYU h hzU) fun h => hLD h (hUST hzU)) hbU)
  have hinter : (ZS ∪ L) ∩ (ZT ∪ L) = L := by
    rw [← inter_union_distrib_right]
    exact union_eq_right.mpr (hEL.trans interior_subset)
  refine ((hlog hSc ha.1 hb.1 subset_union_left hZS hZSS).union (hZS.union hLc.isClosed)
    (hZT.union hLc.isClosed) (hinter.symm ▸ hLp)
    (hlog hTc ha.2 hb.2 subset_union_right hZT hZTT)).mono fun z hz => ?_
  rcases le_total (infDist z T) (infDist z S) with h | h
  · exact Or.inl (Or.inl ⟨hz, h⟩)
  · exact Or.inr (Or.inl ⟨hz, h⟩)

/-- *Janiszewski's second theorem.* If two closed preconnected subsets {lean}`S`, {lean}`T` of the
plane have a bounded intersection that is not preconnected, then their union separates the plane:
the complement of $`S \cup T` is not preconnected. -/
theorem not_isPreconnected_compl_union_of_not_isPreconnected_inter {S T : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hSc : IsPreconnected S) (hTc : IsPreconnected T)
    (hSTb : IsBounded (S ∩ T)) (hST : ¬ IsPreconnected (S ∩ T)) : ¬ IsPreconnected (S ∪ T)ᶜ := by
  intro hD
  -- split `S ∩ T` into disjoint closed pieces `P ∋ a`, compact, and `Q ∋ b`
  simp only [isPreconnected_iff_subset_of_disjoint_closed, not_forall, not_or] at hST
  obtain ⟨u, v, hu, hv, hsub, hdisj, hnu, hnv⟩ := hST
  obtain ⟨a, haST, hav⟩ := not_subset.mp hnv
  obtain ⟨b, hbST, hbu⟩ := not_subset.mp hnu
  set P := S ∩ T ∩ u
  set Q := S ∩ T ∩ v
  have hP : IsCompact P :=
    isCompact_of_isClosed_isBounded ((hS.inter hT).inter hu) (hSTb.subset inter_subset_left)
  have hPQ : Disjoint P Q := disjoint_left.mpr fun z hzP hzQ =>
    (hdisj ▸ ⟨hzP.1, hzP.2, hzQ.2⟩ : z ∈ (∅ : Set ℂ))
  obtain ⟨δ, hδ, hthick⟩ := hPQ.exists_thickenings hP ((hS.inter hT).inter hv)
  -- the frontier `Z` of the open neighbourhood `W` of `P` misses `S ∩ T`
  set W := thickening δ P
  have hW : IsOpen W := isOpen_thickening
  have hWQ : Disjoint (closure W) (thickening δ Q) := hthick.closure_left isOpen_thickening
  have haW : a ∈ W := self_subset_thickening hδ P ⟨haST, (hsub haST).resolve_right hav⟩
  have hbW : b ∉ closure W := fun hbW => disjoint_left.mp hWQ hbW
    (self_subset_thickening hδ Q ⟨hbST, (hsub hbST).resolve_left hbu⟩)
  set Z := frontier W
  have hZW : Z = closure W \ W := hW.frontier_eq
  have hZ : IsCompact Z := isCompact_of_isClosed_isBounded isClosed_frontier
    (hP.isBounded.thickening.closure.subset frontier_subset_closure)
  have hZST : Disjoint Z (S ∩ T) := by
    refine disjoint_left.mpr fun z hzZ hz => ?_
    rw [hZW] at hzZ
    rcases hsub hz with hzu | hzv
    · exact hzZ.2 (self_subset_thickening hδ P ⟨hz, hzu⟩)
    · exact disjoint_left.mp hWQ hzZ.1 (self_subset_thickening hδ Q ⟨hz, hzv⟩)
  -- `Z` separates `a ∈ W` from `b ∉ closure W`, so it carries no logarithm of their Borsuk map
  have haZ : a ∉ Z := fun haZ => (hZW ▸ haZ).2 haW
  refine hbW (subset_closure (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
    ⟨a, mem_connectedComponentIn haZ, haW⟩ (fun z ⟨hzW, hz⟩ => ?_)
    (mem_connectedComponentIn_of_hasContinuousLogOn hZ.isClosed hZ.isBounded
      (hasContinuousLogOn_sub_div_sub_of_isPreconnected_compl_union hS hT hSc hTc haST hbST hD hZ
        hZST))))
  by_contra hzW'
  exact connectedComponentIn_subset _ _ hz (hZW ▸ ⟨hzW, hzW'⟩)


/-! ## Filled hulls through logarithms -/

/-- Some point $`b` outside the filled hull of a bounded set $`K \subseteq \mathbb{C}` makes
$`z \mapsto z - b` have a continuous logarithm on {lean}`K`: far to the left of {lean}`K`, the
values $`z - b` lie in the right half-plane. -/
private theorem exists_notMem_filledHull_hasContinuousLogOn_sub (hKb : IsBounded K) :
    ∃ b ∉ filledHull K, HasContinuousLogOn (fun z => z - b) K := by
  obtain ⟨R, hR⟩ := (isBounded_filledHull.mpr hKb).subset_closedBall 0
  refine ⟨-((|R| + 1 : ℝ) : ℂ), fun hb => ?_,
    hasContinuousLogOn_of_mapsTo_slitPlane (by fun_prop) fun z hz => ?_⟩
  · have hnorm := mem_closedBall_zero_iff.mp (hR hb)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    linarith [le_abs_self R]
  · have hz' := mem_closedBall_zero_iff.mp (hR (subset_filledHull hz))
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    simp only [sub_re, neg_re, ofReal_re]
    linarith [neg_abs_le z.re, abs_re_le_norm z, le_abs_self R]

/-- *A point lies outside the filled hull of a bounded closed set exactly when the map to it has a
continuous logarithm there.* For $`K \subseteq \mathbb{C}` bounded and closed, $`z \mapsto z - a`
has a continuous logarithm on {lean}`K` if and only if {lean}`a` lies in the unbounded component of
$`K^c`. -/
theorem hasContinuousLogOn_sub_iff_notMem_filledHull (hK : IsClosed K) (hKb : IsBounded K) :
    HasContinuousLogOn (fun z => z - a) K ↔ a ∉ filledHull K := by
  obtain ⟨b, hb, hlogb⟩ := exists_notMem_filledHull_hasContinuousLogOn_sub hKb
  have hbK : b ∉ K := fun h => hb (subset_filledHull h)
  refine ⟨fun hlog ha => hb ?_, fun ha => ?_⟩
  · -- `K` does not separate `a` from `b`, so they share a component, bounded since `a` is enclosed
    have hab := mem_connectedComponentIn_of_hasContinuousLogOn hK hKb (hlog.div hlogb)
    exact (mem_filledHull_iff_of_mem_connectedComponentIn hab).mpr ha
  · -- `a` and `b` lie in the unbounded component of `Kᶜ`, so their Borsuk map has a logarithm
    have hlogab : HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by_contra fun h =>
      (mem_filledHull_or_mem_filledHull_of_not_hasContinuousLogOn hK hKb h).elim ha hb
    refine (hlogab.mul hlogb).congr fun z hz => ?_
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => hbK (h ▸ hz))

end TauCeti
