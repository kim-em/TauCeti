/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Piecewise
public import TauCeti.GroupTheory.Index.Two
public import TauCeti.GroupTheory.TransversalWord

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The two-point graph cochain of the Evens norm at index two

Let $`U` be a subgroup of index two of a topological group $`G`, let $`s` be an element outside
$`U`, and let $`\alpha`, a monoid homomorphism from $`U` to {lean}`Multiplicative (ZMod 2)`, be a
continuous homomorphism, that is a continuous $`1`-cocycle of $`U` with trivial $`\mathbb{F}_2`
coefficients. The multiplicative transfer (Evens norm) $`N^{Ev}(\alpha) \in H^2(G, \mathbb{F}_2)`
is, in this degree and at this index, the class of an explicit $`2`-cochain built from the two
components of the Shapiro description of $`\alpha`:

```
b₁ γ = α γ            (γ ∈ U),        b₁ γ = α (γ s)        (γ ∉ U),
b_s γ = b₁ (s⁻¹ γ),
ν (γ, η) = b₁ γ * b_s η                         (γ ∈ U),
ν (γ, η) = b₁ γ * b₁ η + b₁ η * b_s η           (γ ∉ U).
```

This file builds $`b_1`, $`b_s`, their sum and $`\nu`, and proves the cochain-level facts the class
$`N^{Ev}(\alpha)` and its characterizing identities rest on: $`b_1` and $`b_s` are the two
coordinates of a $`1`-cocycle of $`G` valued in the permutation module $`\mathbb{F}_2[G/U]`, so
their sum is a continuous homomorphism $`G \to \mathbb{F}_2`, and $`\nu` is a continuous
$`2`-cocycle whose class does not depend on the element $`s` chosen outside $`U`.

## Main definitions

* {forward}`TauCeti.ContCohomology.evensExtend`: a homomorphism on $`U`, extended by zero to $`G`.
* {forward}`TauCeti.ContCohomology.evensB1` and {forward}`TauCeti.ContCohomology.evensBs`: the two
  Shapiro components.
* {forward}`TauCeti.ContCohomology.evensCorCochain`: their sum, the shape the degree-one
  corestriction of $`\alpha` over the transversal $`\{1, s\}` takes.
* {forward}`TauCeti.ContCohomology.evensGraphCochain`: the two-point graph $`2`-cochain $`\nu`.

## Main statements

* {forward}`TauCeti.ContCohomology.evensExtend_lWord_mk_one` and
  {forward (full := TauCeti.ContCohomology.evensExtend_lWord_mk)}`evensExtend_lWord_mk`: reading
  $`\alpha` on the two transversal words gives the Shapiro components.
* {forward}`TauCeti.ContCohomology.evensExtend_mul_hom`,
  {forward (full := TauCeti.ContCohomology.evensB1_mul_hom)}`evensB1_mul_hom` and
  {forward (full := TauCeti.ContCohomology.evensBs_mul_hom)}`evensBs_mul_hom`: the extension by zero
  and the two Shapiro components are additive in the homomorphism.
* {forward}`TauCeti.ContCohomology.evensB1_mul_of_mem`,
  {forward (full := TauCeti.ContCohomology.evensB1_mul_of_notMem)}`evensB1_mul_of_notMem`,
  {forward (full := TauCeti.ContCohomology.evensBs_mul_of_mem)}`evensBs_mul_of_mem` and
  {forward (full := TauCeti.ContCohomology.evensBs_mul_of_notMem)}`evensBs_mul_of_notMem`: the
  cocycle law of the pair $`(b_1, b_s)` in the permutation module, from which everything else
  follows.
* {forward}`TauCeti.ContCohomology.evensCorCochain_mul`: the sum $`b_1 + b_s` is a homomorphism,
  which neither summand is.
* {forward}`TauCeti.ContCohomology.evensGraphCochain_cocycle_identity`: the $`2`-cocycle identity
  for $`\nu`, in its trivial-action form.
* {forward}`TauCeti.ContCohomology.continuous_evensGraphCochain`: continuity of $`\nu`, for $`U`
  open.
* {forward}`TauCeti.ContCohomology.evensGraphCochain_sub_evensGraphCochain`: two elements outside
  $`U` give graph cochains differing by the explicit coboundary of
  $`\gamma \mapsto \alpha(s^{-1} s') \cdot \operatorname{evensExtend}(U, \alpha, \gamma)`, so the
  class of $`\nu` depends on $`U` and $`\alpha` alone.
* {forward}`TauCeti.ContCohomology.evensGraphCochain_apply_of_mem_of_mem`: on $`U \times U` the
  graph cochain is the cup-product cochain of $`\alpha` with its conjugate
  $`\eta \mapsto \alpha(s^{-1} \eta s)`.
* {forward}`TauCeti.ContCohomology.evensB1_comp_subtype`,
  {forward (full := TauCeti.ContCohomology.evensBs_comp_subtype)}`evensBs_comp_subtype` and
  {forward (full := TauCeti.ContCohomology.evensGraphCochain_comp_subtype)}`evensGraphCochain_comp_subtype`:
  for the restriction $`y|_U` of a homomorphism $`y` on $`G`, both Shapiro components are the
  homomorphism $`b = y + y(s) \cdot \chi_U`, with $`\chi_U` the character of $`U`, and
  $`\nu (\gamma, \eta) = b \gamma \cdot b \eta + \chi_U \gamma \cdot b \eta`.
* {forward}`TauCeti.ContCohomology.evensExtend_comap`,
  {forward (full := TauCeti.ContCohomology.evensB1_comap)}`evensB1_comap`,
  {forward (full := TauCeti.ContCohomology.evensBs_comap)}`evensBs_comap` and
  {forward (full := TauCeti.ContCohomology.evensGraphCochain_comap)}`evensGraphCochain_comap`:
  naturality under pullback along a homomorphism $`\varphi` from $`G'` to $`G`.

## Implementation notes

$`b_1` and $`b_s` are cochains and *not* cocycles, so neither has a class of its own: for
$`G = C_4 = \langle\sigma\rangle`, $`U = \langle\sigma^2\rangle`, $`s = \sigma` and $`\alpha \ne 0`,
the values of $`b_1` at $`1, \sigma, \sigma^2, \sigma^3` are $`0, 1, 1, 0`, so
$`b_1(\sigma \cdot \sigma) \ne b_1(\sigma) + b_1(\sigma)`. Only the sum is a homomorphism; the
section AcceptanceCheck at the end of this file records that computation, which is why the
corestriction statement is about the sum and not about the two components separately.

The element $`s` is data of the cochain formulas and of nothing else. Two elements outside $`U` give
graph cochains differing by an explicit coboundary, so the class they define depends on $`U` and
$`\alpha` alone; that is {forward}`TauCeti.ContCohomology.evensGraphCochain_sub_evensGraphCochain`,
which is stated at *every* $`s'` outside $`U` rather than at a chosen one.

Everything below is stated for a plain subgroup $`U` together with the hypotheses $`[G : U] = 2` for
the cocycle identities and the comparison of two elements outside $`U`, and $`U` open in $`G` for
continuity. The evaluation of the graph cochain on $`U \times U` needs neither. The continuity
statements need only separately continuous multiplication, since the arguments use fixed
translations and the fact that an open subgroup is closed. No topology at all is needed for the
algebraic half: the cocycle laws and the comparison of two elements outside $`U` are identities of
plain functions $`G \to \mathbb{F}_2`.

The $`2`-cocycle identity is stated in the form it takes for a trivial action, an equation between
sums of four values, rather than through
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree")}`groupCohomology.IsCocycle₂`,
whose statement carries a scalar action of $`G` on $`\mathbb{F}_2` that nothing here has to fix.

Characteristic two is used only through {name}`CharTwo.two_eq_zero` and {name}`CharTwo.neg_eq`, and
only in three places: the $`2`-cocycle identity when $`\gamma` lies outside $`U`, the comparison of
two elements outside $`U`, and the fact that the extension by zero is invariant under inversion. The
corresponding identities over a general coefficient ring are false, which is why Evens' expansion is
restricted to even degrees away from characteristic two.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer.
  Math. Soc. *108* (1963), 54–65: the multiplicative transfer, of which the cochain built here
  is the index-two, degree-one case.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313: the transfer for double coverings, that is the index-two case,
  and the formula it gives for a representation induced from a subgroup of index two.
* A. Kozlowski, *Transfers in the group of multiplicative units of the classical cohomology ring
  and Stiefel–Whitney classes*, Publ. Res. Inst. Math. Sci. *25* (1989), 59–74: the same
  transfer on the multiplicative units of the cohomology ring, expressed for double coverings in
  terms of the Evens transfer; that expression in low degrees is the identity the cochain here is
  built to satisfy.
-/

public section

namespace TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G]

section Extend

/-! ### A homomorphism on $`U`, extended by zero -/

variable (U : Subgroup G) (α : U →* Multiplicative (ZMod 2))

open scoped Classical in
/-- A homomorphism {lean}`(α : U →* Multiplicative (ZMod 2))` — that is, a $`1`-cocycle of
{lean}`U` with trivial coefficients — extended by zero to the whole group: it is
{lean}`Multiplicative.toAdd ∘ α` on
{lean}`U` and $`0` outside. No hypothesis on {lean}`U` or on {lean}`α` is needed to define it; when
{lean}`U` is open and {lean}`α` is continuous the extension is continuous, by
{forward}`TauCeti.ContCohomology.continuous_evensExtend`. The Shapiro components of the Evens norm
are built from it. -/
noncomputable def evensExtend : G → ZMod 2 :=
  fun γ => if h : γ ∈ U then Multiplicative.toAdd (α ⟨γ, h⟩) else 0

variable {U α}

/-- On {lean}`U`, the extension by zero of {lean}`α` is {lean}`α`, read additively. -/
@[simp]
theorem evensExtend_of_mem {γ : G} (h : γ ∈ U) :
    evensExtend U α γ = Multiplicative.toAdd (α ⟨γ, h⟩) :=
  dite_eq_left h

/-- Off {lean}`U`, the extension by zero of {lean}`α` vanishes. -/
@[simp]
theorem evensExtend_of_notMem {γ : G} (h : γ ∉ U) : evensExtend U α γ = 0 :=
  dite_eq_right h

/-- The extension by zero is additive in the homomorphism. -/
@[simp]
theorem evensExtend_mul_hom {β : U →* Multiplicative (ZMod 2)} (γ : G) :
    evensExtend U (α * β) γ = evensExtend U α γ + evensExtend U β γ := by
  by_cases h : γ ∈ U
  · simp [evensExtend_of_mem h]
  · simp [evensExtend_of_notMem h]

/-- The extension by zero is additive on {lean}`U`, where it is {lean}`α`. It is not additive on
{lean}`G`: that failure is what the Evens norm measures. -/
@[simp]
theorem evensExtend_mul {x y : G} (hx : x ∈ U) (hy : y ∈ U) :
    evensExtend U α (x * y) = evensExtend U α x + evensExtend U α y := by
  -- the three values are `α` at three points of `U`, and the first point is the product of the
  -- other two in `U`, since membership is a proposition and the coercion is multiplicative
  have hmk : (⟨x * y, U.mul_mem hx hy⟩ : U) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext (by simp)
  rw [evensExtend_of_mem (U.mul_mem hx hy), evensExtend_of_mem hx, evensExtend_of_mem hy, hmk,
    map_mul, toAdd_mul]

/-- The extension by zero is $`\mathbb{F}_2`-valued, so it takes inverses to themselves. No
membership hypothesis is needed: on {lean}`U` this is {name}`CharTwo.neg_eq`, and outside {lean}`U`
both sides vanish. -/
@[simp]
theorem evensExtend_inv (x : G) : evensExtend U α x⁻¹ = evensExtend U α x := by
  by_cases hx : x ∈ U
  · -- as in `evensExtend_mul`, the point `⟨x⁻¹, _⟩` of `U` is the inverse of the point `⟨x, hx⟩`
    have hmk : (⟨x⁻¹, U.inv_mem hx⟩ : U) = (⟨x, hx⟩ : U)⁻¹ := Subtype.ext (by simp)
    rw [evensExtend_of_mem (U.inv_mem hx), evensExtend_of_mem hx, hmk, map_inv, toAdd_inv,
      CharTwo.neg_eq]
  · rw [evensExtend_of_notMem (mt U.inv_mem_iff.mp hx), evensExtend_of_notMem hx]

variable (U α)

/-- The extension by zero of a continuous homomorphism on an open subgroup is continuous: {lean}`U`
is clopen and $`\mathbb{F}_2` is discrete, so the two branches do not have to agree anywhere. -/
theorem continuous_evensExtend [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) : Continuous (evensExtend U α) := by
  -- on `U` the extension takes the first branch of its `dite`, so it restricts to `α` there
  have hres : (U : Set G).domRestrict (evensExtend U α) =
      fun v : ↥(U : Set G) => Multiplicative.toAdd (α ⟨(v : G), v.property⟩) :=
    funext fun v => dite_eq_left v.property
  -- off `U` it takes the second branch, so it restricts to the constant `0`
  have hresc : ((U : Set G)ᶜ).domRestrict (evensExtend U α) = fun _ => (0 : ZMod 2) :=
    funext fun v => dite_eq_right v.property
  have hon : ContinuousOn (evensExtend U α) (U : Set G) := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact continuous_toAdd.comp (hα.comp (continuous_subtypeVal.subtype_mk _))
  have hoff : ContinuousOn (evensExtend U α) ((U : Set G)ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict, hresc]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hon.continuousAt (hopen.mem_nhds hx)
  · exact hoff.continuousAt ((U.isClosed_of_isOpen hopen).isOpen_compl.mem_nhds hx)

end Extend

section ShapiroComponents

/-! ### The two Shapiro components and their sum -/

variable (U : Subgroup G) (s : G) (α : U →* Multiplicative (ZMod 2))

open scoped Classical in
/-- The first Shapiro component $`b_1 \gamma = \alpha \gamma` for $`\gamma \in U` and
$`b_1(\gamma) = \alpha(\gamma s)` otherwise.

It is a cochain and *not* a cocycle, so it has no class of its own; only the sum
{forward}`TauCeti.ContCohomology.evensCorCochain` of the two components is a homomorphism. -/
noncomputable def evensB1 : G → ZMod 2 :=
  fun γ => if γ ∈ U then evensExtend U α γ else evensExtend U α (γ * s)

/-- The second Shapiro component $`b_s(\gamma) = b_1(s^{-1} \gamma)`. A cochain, for the same reason
as {name}`TauCeti.ContCohomology.evensB1`. -/
noncomputable def evensBs : G → ZMod 2 :=
  fun γ => evensB1 U s α (s⁻¹ * γ)

/-- The sum $`b_1 + b_s` of the two Shapiro components, a cochain defined for any {lean}`U` and any
{lean}`s`. For {lean}`U` of index two and $`s \notin U` it is, unlike either summand, a
homomorphism, by {forward}`TauCeti.ContCohomology.evensCorCochain_mul`, and it is continuous
whenever {lean}`U` is open and {lean}`α` is continuous, by
{forward}`TauCeti.ContCohomology.continuous_evensCorCochain`; it is then the shape the degree-one
corestriction of {lean}`α` over the transversal $`\{1, s\}` takes. -/
noncomputable def evensCorCochain : G → ZMod 2 :=
  fun γ => evensB1 U s α γ + evensBs U s α γ

variable {U s α}

/-- On {lean}`U`, the first Shapiro component $`b_1` is the extension by zero of {lean}`α`. -/
@[simp]
theorem evensB1_of_mem {γ : G} (h : γ ∈ U) : evensB1 U s α γ = evensExtend U α γ :=
  ite_eq_left h

/-- Off {lean}`U`, the first Shapiro component is $`b_1(\gamma) = \alpha(\gamma s)`, with {lean}`α`
extended by zero.
-/
@[simp]
theorem evensB1_of_notMem {γ : G} (h : γ ∉ U) : evensB1 U s α γ = evensExtend U α (γ * s) :=
  ite_eq_right h

/-- The second Shapiro component is $`b_s(\gamma) = b_1(s^{-1} \gamma)`. -/
@[simp]
theorem evensBs_apply (γ : G) : evensBs U s α γ = evensB1 U s α (s⁻¹ * γ) := (rfl)

/-- At the trivial coset, {lean}`α` read on the transversal word is the first Shapiro component. -/
theorem evensExtend_lWord_mk_one (γ : G) :
    evensExtend U α (lWord U (U.indexTwoTransversal s) (QuotientGroup.mk 1) γ) =
      evensB1 U s α γ := by
  by_cases hγ : γ ∈ U
  · rw [lWord_indexTwoTransversal_mk_one_of_mem s hγ, evensB1_of_mem hγ]
  · rw [lWord_indexTwoTransversal_mk_one_of_notMem s hγ, evensB1_of_notMem hγ]

/-- At the coset of {lean}`s`, {lean}`α` read on the transversal word is the second Shapiro
component. -/
theorem evensExtend_lWord_mk (hU : U.index = 2) (hs : s ∉ U) (γ : G) :
    evensExtend U α (lWord U (U.indexTwoTransversal s) (QuotientGroup.mk s) γ) =
      evensBs U s α γ := by
  by_cases hγ : γ ∈ U
  · have hsγ : s⁻¹ * γ ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
    rw [lWord_indexTwoTransversal_mk_of_mem hs hγ, evensBs_apply, evensB1_of_notMem hsγ]
  · have hsγ : s⁻¹ * γ ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
    rw [lWord_indexTwoTransversal_mk_of_notMem hU hs hγ, evensBs_apply, evensB1_of_mem hsγ]

/-- The first Shapiro component is additive in the homomorphism. -/
@[simp]
theorem evensB1_mul_hom {β : U →* Multiplicative (ZMod 2)} (γ : G) :
    evensB1 U s (α * β) γ = evensB1 U s α γ + evensB1 U s β γ := by
  by_cases h : γ ∈ U
  · simp [evensB1_of_mem h]
  · simp [evensB1_of_notMem h]

/-- The second Shapiro component is additive in the homomorphism. -/
theorem evensBs_mul_hom {β : U →* Multiplicative (ZMod 2)} (γ : G) :
    evensBs U s (α * β) γ = evensBs U s α γ + evensBs U s β γ := by
  simp

/-- The corestriction cochain is the sum $`b_1 + b_s` of the two Shapiro components. -/
@[simp]
theorem evensCorCochain_apply (γ : G) :
    evensCorCochain U s α γ = evensB1 U s α γ + evensBs U s α γ := (rfl)

/-! The four identities below are the cocycle law of the pair $`(b_1, b_s)` read in the permutation
module $`\mathbb{F}_2[G/U]`: left translation by an element of $`U` fixes the two coordinates and
left translation by an element outside $`U` exchanges them.

They and {forward}`TauCeti.ContCohomology.evensCorCochain_mul` carry {attr}`@[grind =]` rather than
{attr}`@[simp]`: their side conditions $`[G : U] = 2` and $`s \notin U` are hypotheses of the
ambient context, which {tactic}`grind` uses and {tactic}`simp`'s discharger does not see, and three
of them loop as {tactic}`simp` lemmas against the unfolding lemma
{forward}`TauCeti.ContCohomology.evensBs_apply`, which turns a $`b_s` produced on the right back
into a $`b_1` the left-hand side matches again. -/

/-- Left translation of $`b_1` by an element of {lean}`U`. -/
@[grind =]
theorem evensB1_mul_of_mem (hU : U.index = 2) (hs : s ∉ U) {γ : G} (hγ : γ ∈ U) (η : G) :
    evensB1 U s α (γ * η) = evensB1 U s α γ + evensB1 U s α η := by
  by_cases hη : η ∈ U
  · rw [evensB1_of_mem (U.mul_mem hγ hη), evensB1_of_mem hγ, evensB1_of_mem hη,
      evensExtend_mul hγ hη]
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    have hηs : η * s ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hη]
    rw [evensB1_of_notMem hγη, evensB1_of_mem hγ, evensB1_of_notMem hη, mul_assoc,
      evensExtend_mul hγ hηs]

/-- Left translation of $`b_1` by an element outside {lean}`U` produces the _other_ component. -/
@[grind =]
theorem evensB1_mul_of_notMem (hU : U.index = 2) (hs : s ∉ U) {γ : G} (hγ : γ ∉ U) (η : G) :
    evensB1 U s α (γ * η) = evensB1 U s α γ + evensBs U s α η := by
  have hγs : γ * s ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  by_cases hη : η ∈ U
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    have hsη : s⁻¹ * η ∉ U := by
      simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hη]
    have hsηs : s⁻¹ * η * s ∈ U := by
      simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hη]
    rw [evensB1_of_notMem hγη, evensB1_of_notMem hγ, evensBs_apply, evensB1_of_notMem hsη,
      ← evensExtend_mul hγs hsηs]
    congr 1
    group
  · have hγη : γ * η ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    have hsη : s⁻¹ * η ∈ U := by
      simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hη]
    rw [evensB1_of_mem hγη, evensB1_of_notMem hγ, evensBs_apply, evensB1_of_mem hsη,
      ← evensExtend_mul hγs hsη]
    congr 1
    group

/-- Left translation of $`b_s` by an element of {lean}`U`. -/
@[grind =]
theorem evensBs_mul_of_mem (hU : U.index = 2) (hs : s ∉ U) {γ : G} (hγ : γ ∈ U) (η : G) :
    evensBs U s α (γ * η) = evensBs U s α γ + evensBs U s α η := by
  have hsγ : s⁻¹ * γ ∉ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  rw [evensBs_apply, ← mul_assoc, evensB1_mul_of_notMem hU hs hsγ η, ← evensBs_apply]

/-- Left translation of $`b_s` by an element outside {lean}`U` produces the _other_ component. -/
@[grind =]
theorem evensBs_mul_of_notMem (hU : U.index = 2) (hs : s ∉ U) {γ : G} (hγ : γ ∉ U) (η : G) :
    evensBs U s α (γ * η) = evensBs U s α γ + evensB1 U s α η := by
  have hsγ : s⁻¹ * γ ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  rw [evensBs_apply, ← mul_assoc, evensB1_mul_of_mem hU hs hsγ η, ← evensBs_apply]

/-- *The corestriction cochain is a $`1`-cocycle.* With trivial coefficients a $`1`-cocycle is a
homomorphism; the index-two hypothesis is what makes the two cross terms recombine. Neither
{name}`TauCeti.ContCohomology.evensB1` nor {name}`TauCeti.ContCohomology.evensBs` satisfies this on
its own, which is why the corestriction is the class of the sum and not of either summand. -/
@[grind =]
theorem evensCorCochain_mul (hU : U.index = 2) (hs : s ∉ U) (γ η : G) :
    evensCorCochain U s α (γ * η) = evensCorCochain U s α γ + evensCorCochain U s α η := by
  simp only [evensCorCochain_apply]
  by_cases hγ : γ ∈ U
  · rw [evensB1_mul_of_mem hU hs hγ, evensBs_mul_of_mem hU hs hγ]
    abel
  · rw [evensB1_mul_of_notMem hU hs hγ, evensBs_mul_of_notMem hU hs hγ]
    abel

variable (U s α)

/-- The first Shapiro component of a continuous homomorphism on an open subgroup is continuous:
{lean}`U` is clopen, so the case split is. -/
theorem continuous_evensB1 [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) : Continuous (evensB1 U s α) := by
  classical
  have hclopen : IsClopen (U : Set G) := ⟨U.isClosed_of_isOpen hopen, hopen⟩
  have hif : Continuous fun γ => if γ ∈ U then evensExtend U α γ else evensExtend U α (γ * s) :=
    Continuous.if (by simp [hclopen.frontier_eq])
      (continuous_evensExtend U α hopen hα)
      ((continuous_evensExtend U α hopen hα).comp (continuous_mul_const s))
  refine hif.congr fun γ => ?_
  split_ifs with hγ
  exacts [(evensB1_of_mem hγ).symm, (evensB1_of_notMem hγ).symm]

/-- The second Shapiro component is the first one translated, hence continuous. -/
theorem continuous_evensBs [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) : Continuous (evensBs U s α) :=
  (continuous_evensB1 U s α hopen hα).comp (continuous_const_mul s⁻¹)

/-- The corestriction cochain of a continuous homomorphism on an open subgroup is continuous. -/
theorem continuous_evensCorCochain [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) : Continuous (evensCorCochain U s α) :=
  (continuous_evensB1 U s α hopen hα).add (continuous_evensBs U s α hopen hα)

end ShapiroComponents

section GraphCochain

/-! ### The two-point graph cochain -/

variable (U : Subgroup G) (s : G) (α : U →* Multiplicative (ZMod 2))

open scoped Classical in
/-- *The two-point graph $`2`-cochain* of a homomorphism {lean}`α` on an index-two subgroup
{lean}`U` at an element {lean}`s` outside it:

```
ν (γ, η) = b₁ γ * b_s η                        if γ ∈ U,
ν (γ, η) = b₁ γ * b₁ η + b₁ η * b_s η          otherwise.
```

The formula defines a cochain for any {lean}`U` and any {lean}`s`. For {lean}`U` of index two and
$`s \notin U` it satisfies the $`2`-cocycle identity, by
{forward}`TauCeti.ContCohomology.evensGraphCochain_cocycle_identity`, and it is continuous whenever
{lean}`U` is open and {lean}`α` is continuous, by
{forward}`TauCeti.ContCohomology.continuous_evensGraphCochain`; under those hypotheses its class in
$`H^2(G, \mathbb{F}_2)` is the Evens norm $`N^{Ev}(\alpha)`. -/
noncomputable def evensGraphCochain : G × G → ZMod 2 :=
  fun q => if q.1 ∈ U then evensB1 U s α q.1 * evensBs U s α q.2
    else evensB1 U s α q.1 * evensB1 U s α q.2 + evensB1 U s α q.2 * evensBs U s α q.2

variable {U s α}

/-- For $`\gamma \in U`, the graph cochain takes $`(\gamma, \eta)` to $`b_1 \gamma \cdot b_s \eta`.
-/
@[simp]
theorem evensGraphCochain_of_mem {γ : G} (h : γ ∈ U) (η : G) :
    evensGraphCochain U s α (γ, η) = evensB1 U s α γ * evensBs U s α η :=
  ite_eq_left h

/-- For $`\gamma \notin U`, the graph cochain takes $`(\gamma, \eta)` to
$`b_1 \gamma \cdot b_1 \eta + b_1 \eta \cdot b_s \eta`. -/
@[simp]
theorem evensGraphCochain_of_notMem {γ : G} (h : γ ∉ U) (η : G) :
    evensGraphCochain U s α (γ, η) =
      evensB1 U s α γ * evensB1 U s α η + evensB1 U s α η * evensBs U s α η :=
  ite_eq_right h

/-- *The graph cochain is a $`2`-cocycle.* This is the trivial-action form of the inhomogeneous
$`2`-cocycle identity, the same equation as
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree")}`groupCohomology.IsCocycle₂`
with the scalar action dropped. The two cases in which {lean}`γ` lies outside {lean}`U` need
characteristic two; the other two hold over any commutative ring. -/
theorem evensGraphCochain_cocycle_identity (hU : U.index = 2) (hs : s ∉ U) (γ η j : G) :
    evensGraphCochain U s α (γ * η, j) + evensGraphCochain U s α (γ, η) =
      evensGraphCochain U s α (η, j) + evensGraphCochain U s α (γ, η * j) := by
  by_cases hγ : γ ∈ U <;> by_cases hη : η ∈ U
  · rw [evensGraphCochain_of_mem (U.mul_mem hγ hη), evensGraphCochain_of_mem hγ,
      evensGraphCochain_of_mem hη, evensGraphCochain_of_mem hγ,
      evensB1_mul_of_mem hU hs hγ, evensBs_mul_of_mem hU hs hη]
    ring
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    rw [evensGraphCochain_of_notMem hγη, evensGraphCochain_of_mem hγ,
      evensGraphCochain_of_notMem hη, evensGraphCochain_of_mem hγ,
      evensB1_mul_of_mem hU hs hγ, evensBs_mul_of_notMem hU hs hη]
    ring
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    rw [evensGraphCochain_of_notMem hγη, evensGraphCochain_of_notMem hγ,
      evensGraphCochain_of_mem hη, evensGraphCochain_of_notMem hγ,
      evensB1_mul_of_notMem hU hs hγ, evensB1_mul_of_mem hU hs hη,
      evensBs_mul_of_mem hU hs hη]
    linear_combination (-(evensB1 U s α η * evensBs U s α j)) * CharTwo.two_eq_zero (R := ZMod 2)
  · have hγη : γ * η ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    rw [evensGraphCochain_of_mem hγη, evensGraphCochain_of_notMem hγ,
      evensGraphCochain_of_notMem hη, evensGraphCochain_of_notMem hγ,
      evensB1_mul_of_notMem hU hs hγ, evensB1_mul_of_notMem hU hs hη,
      evensBs_mul_of_notMem hU hs hη]
    linear_combination
      (-(evensB1 U s α η * evensB1 U s α j + evensB1 U s α j * evensBs U s α j)) *
        CharTwo.two_eq_zero (R := ZMod 2)

variable (U s α)

/-- The graph cochain of a continuous homomorphism on an open subgroup is continuous: the case
split is on the clopen set $`U \times G` and both branches are products of continuous functions. -/
theorem continuous_evensGraphCochain [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hopen : IsOpen (U : Set G)) (hα : Continuous α) : Continuous (evensGraphCochain U s α) := by
  classical
  have hclopen : IsClopen {q : G × G | q.1 ∈ U} :=
    ⟨(U.isClosed_of_isOpen hopen).preimage continuous_fst, hopen.preimage continuous_fst⟩
  have hb1 : Continuous (evensB1 U s α) := continuous_evensB1 U s α hopen hα
  have hbs : Continuous (evensBs U s α) := continuous_evensBs U s α hopen hα
  have hif : Continuous fun q : G × G => if q.1 ∈ U then evensB1 U s α q.1 * evensBs U s α q.2
      else evensB1 U s α q.1 * evensB1 U s α q.2 + evensB1 U s α q.2 * evensBs U s α q.2 :=
    Continuous.if (by simp [hclopen.frontier_eq])
      ((hb1.comp continuous_fst).mul (hbs.comp continuous_snd))
      (((hb1.comp continuous_fst).mul (hb1.comp continuous_snd)).add
        ((hb1.comp continuous_snd).mul (hbs.comp continuous_snd)))
  refine hif.congr fun ⟨γ, η⟩ => ?_
  split_ifs with hγ
  exacts [(evensGraphCochain_of_mem hγ η).symm, (evensGraphCochain_of_notMem hγ η).symm]

end GraphCochain

section Restriction

/-! ### The graph cochain on the subgroup

On $`U \times U` the graph cochain is the cup-product cochain of $`\alpha` with its conjugate by
$`s`, which is again a homomorphism on $`U` since $`U` is normal at index two. This is the cochain
form of the identity $`\operatorname{res}_U N^{Ev}(\alpha) = \alpha \smile (s \cdot \alpha)`. -/

variable {U : Subgroup G} {s : G} {α : U →* Multiplicative (ZMod 2)}

/-- *The graph cochain restricted to {lean}`U`* is the product of the extension of {lean}`α` with
its {lean}`s`-conjugate. This evaluation formula holds for any subgroup and any $`s \notin U`. -/
theorem evensGraphCochain_apply_of_mem_of_mem (hs : s ∉ U) {γ η : G}
    (hγ : γ ∈ U) (hη : η ∈ U) :
    evensGraphCochain U s α (γ, η) =
      evensExtend U α γ * evensExtend U α (s⁻¹ * η * s) := by
  have hsη : s⁻¹ * η ∉ U := by
    simpa only [U.mul_mem_cancel_right hη, U.inv_mem_iff] using hs
  rw [evensGraphCochain_of_mem hγ, evensB1_of_mem hγ, evensBs_apply, evensB1_of_notMem hsη]

end Restriction

section ChangeOfElement

/-! ### Independence of the element outside $`U`

Two elements outside $`U` give graph cochains differing by an explicit coboundary, so the class of
the graph cochain in $`H^2(G, \mathbb{F}_2)` depends on $`U` and $`\alpha` alone. This is an
identity of plain functions and needs no topology; the $`1`-cochain whose coboundary it is becomes
continuous once $`G` is a topological group, $`U` is open and $`\alpha` is continuous, by
{forward}`TauCeti.ContCohomology.continuous_evensExtend`. -/

variable {U : Subgroup G} {s s' : G} {α : U →* Multiplicative (ZMod 2)}

/-- Outside {lean}`U` the first Shapiro component changes by the value of {lean}`α` at $`s^{-1} s'`.
-/
theorem evensB1_eq_add_of_notMem (hU : U.index = 2) (hs : s ∉ U) (hs' : s' ∉ U) {γ : G}
    (hγ : γ ∉ U) :
    evensB1 U s' α γ = evensB1 U s α γ + evensExtend U α (s⁻¹ * s') := by
  have hss' : s⁻¹ * s' ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hs']
  have hγs : γ * s ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  -- the two evaluation points differ by the factor `s⁻¹ * s'` of `U`, at which `α` is additive
  have hsplit : γ * s' = γ * s * (s⁻¹ * s') := by group
  rw [evensB1_of_notMem hγ, evensB1_of_notMem hγ, hsplit, evensExtend_mul hγs hss']

/-- Outside {lean}`U` the second Shapiro component changes by the same value, so the two components
move together and their sum, the corestriction cochain, does not change at all. -/
theorem evensBs_eq_add_of_notMem (hU : U.index = 2) (hs : s ∉ U) (hs' : s' ∉ U) {γ : G}
    (hγ : γ ∉ U) :
    evensBs U s' α γ = evensBs U s α γ + evensExtend U α (s⁻¹ * s') := by
  have hss' : s⁻¹ * s' ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hs']
  have hsγ : s⁻¹ * γ ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  have hs'γ : s'⁻¹ * γ ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs', hγ]
  -- the two evaluation points differ by the factor `(s⁻¹ * s')⁻¹` of `U`
  have hsplit : s'⁻¹ * γ = (s⁻¹ * s')⁻¹ * (s⁻¹ * γ) := by group
  rw [evensBs_apply, evensBs_apply, evensB1_of_mem hs'γ, evensB1_of_mem hsγ, hsplit,
    evensExtend_mul (U.inv_mem hss') hsγ, evensExtend_inv]
  abel

/-- On {lean}`U` the second Shapiro component does not depend on the element chosen outside either:
it is evaluated at $`s^{-1} \gamma`, which lies outside {lean}`U`, and the change in the first
component there is cancelled by the change in the evaluation point. -/
theorem evensBs_eq_of_mem (hU : U.index = 2) (hs : s ∉ U) (hs' : s' ∉ U) {γ : G} (hγ : γ ∈ U) :
    evensBs U s' α γ = evensBs U s α γ := by
  have hss' : s⁻¹ * s' ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hs']
  have hsγ : s⁻¹ * γ ∉ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  have hs'γ : s'⁻¹ * γ ∉ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs', hγ]
  have hsγs : s⁻¹ * γ * s ∈ U := by
    simp [Subgroup.mul_mem_iff_of_index_two hU, hs, hγ]
  -- the change of element conjugates the evaluation point by the factor `s⁻¹ * s'` of `U`
  have hsplit : s'⁻¹ * γ * s' = (s⁻¹ * s')⁻¹ * (s⁻¹ * γ * s) * (s⁻¹ * s') := by group
  rw [evensBs_apply, evensBs_apply, evensB1_of_notMem hs'γ, evensB1_of_notMem hsγ, hsplit,
    evensExtend_mul (U.mul_mem (U.inv_mem hss') hsγs) hss',
    evensExtend_mul (U.inv_mem hss') hsγs, evensExtend_inv]
  linear_combination (evensExtend U α (s⁻¹ * s')) * CharTwo.two_eq_zero (R := ZMod 2)

/-- *The graph cochain does not depend on the element chosen outside {lean}`U`, up to a coboundary.*
Two elements {lean}`s` and {lean}`s'` outside an index-two subgroup give graph cochains differing by
the coboundary of
$`\gamma \mapsto \alpha(s^{-1} s') \cdot \operatorname{evensExtend}(U, \alpha, \gamma)`, where
{name}`TauCeti.ContCohomology.evensExtend` is the extension of {lean}`α` by zero. That $`1`-cochain
is continuous whenever {lean}`α` is and {lean}`U` is open, by
{name}`TauCeti.ContCohomology.continuous_evensExtend`, so the class of the graph cochain in
$`H^2(G, \mathbb{F}_2)` depends on {lean}`U` and {lean}`α` alone. -/
theorem evensGraphCochain_sub_evensGraphCochain (hU : U.index = 2) (hs : s ∉ U) (hs' : s' ∉ U)
    (γ η : G) :
    evensGraphCochain U s' α (γ, η) - evensGraphCochain U s α (γ, η) =
      evensExtend U α (s⁻¹ * s') * evensExtend U α η -
          evensExtend U α (s⁻¹ * s') * evensExtend U α (γ * η) +
        evensExtend U α (s⁻¹ * s') * evensExtend U α γ := by
  by_cases hγ : γ ∈ U <;> by_cases hη : η ∈ U
  · simp only [evensGraphCochain_of_mem hγ, evensB1_of_mem hγ]
    rw [evensBs_eq_of_mem hU hs hs' hη, evensExtend_mul hγ hη]
    ring
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    simp only [evensGraphCochain_of_mem hγ, evensB1_of_mem hγ]
    rw [evensBs_eq_add_of_notMem hU hs hs' hη, evensExtend_of_notMem hη,
      evensExtend_of_notMem hγη]
    ring
  · have hγη : γ * η ∉ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    simp only [evensGraphCochain_of_notMem hγ, evensB1_of_mem hη]
    rw [evensB1_eq_add_of_notMem hU hs hs' hγ, evensBs_eq_of_mem hU hs hs' hη,
      evensExtend_of_notMem hγ, evensExtend_of_notMem hγη]
    ring
  · have hγη : γ * η ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hη]
    have hsplit : evensExtend U α (γ * η) = evensB1 U s α γ + evensBs U s α η := by
      rw [← evensB1_of_mem hγη]
      exact evensB1_mul_of_notMem hU hs hγ η
    rw [evensGraphCochain_of_notMem hγ, evensGraphCochain_of_notMem hγ,
      evensB1_eq_add_of_notMem hU hs hs' hγ, evensB1_eq_add_of_notMem hU hs hs' hη,
      evensBs_eq_add_of_notMem hU hs hs' hη, evensExtend_of_notMem hγ,
      evensExtend_of_notMem hη, hsplit]
    linear_combination
      (evensExtend U α (s⁻¹ * s') * evensB1 U s α γ +
          evensExtend U α (s⁻¹ * s') * evensB1 U s α η +
          evensExtend U α (s⁻¹ * s') * evensBs U s α η +
          evensExtend U α (s⁻¹ * s') * evensExtend U α (s⁻¹ * s')) *
        CharTwo.two_eq_zero (R := ZMod 2)

end ChangeOfElement

section RestrictedHom

/-! ### The graph cochain of a restricted homomorphism

For the restriction $`y|_U` of a homomorphism $`y : G \to \mathbb{F}_2`, both Shapiro components are
one and the same homomorphism $`b = y + y(s) \cdot \chi_U` of $`G`, where $`\chi_U` =
{name}`Subgroup.indexTwoCharacter` is the character with kernel $`U`. The graph cochain is then
$`b \smile b + \chi_U \smile b` on cochains, which is the cochain form of the identity
$`N^{Ev}(\operatorname{res}_U y) = y \smile y + \chi_U \smile y`. -/

variable {U : Subgroup G} {s : G}

/-- *The first Shapiro component of a restricted homomorphism* is the homomorphism
$`y + y(s) \cdot \chi_U` of {lean}`G`, with $`\chi_U` the character of {lean}`U`. -/
theorem evensB1_comp_subtype (hU : U.index = 2) (hs : s ∉ U) (y : G →* Multiplicative (ZMod 2))
    (γ : G) :
    evensB1 U s (y.comp U.subtype) γ =
      (y γ).toAdd + (y s).toAdd * (U.indexTwoCharacter hU γ).toAdd := by
  by_cases hγ : γ ∈ U
  · rw [evensB1_of_mem hγ, evensExtend_of_mem hγ, Subgroup.toAdd_indexTwoCharacter_of_mem hU hγ,
      mul_zero, add_zero, MonoidHom.comp_apply, Subgroup.subtype_apply]
  · have hγs : γ * s ∈ U := by simp [Subgroup.mul_mem_iff_of_index_two hU, hγ, hs]
    rw [evensB1_of_notMem hγ, evensExtend_of_mem hγs,
      Subgroup.toAdd_indexTwoCharacter_of_notMem hU hγ, mul_one, MonoidHom.comp_apply,
      Subgroup.subtype_apply, MonoidHom.map_mul, toAdd_mul]

/-- *The two Shapiro components of a restricted homomorphism agree.* -/
theorem evensBs_comp_subtype (hU : U.index = 2) (hs : s ∉ U) (y : G →* Multiplicative (ZMod 2)) :
    evensBs U s (y.comp U.subtype) = evensB1 U s (y.comp U.subtype) := by
  funext γ
  have hs' : (U.indexTwoCharacter hU s).toAdd = 1 :=
    Subgroup.toAdd_indexTwoCharacter_of_notMem hU hs
  rw [evensBs_apply, evensB1_comp_subtype hU hs, evensB1_comp_subtype hU hs]
  simp only [MonoidHom.map_mul, MonoidHom.map_inv, toAdd_mul, toAdd_inv, hs']
  generalize (y s).toAdd = a
  generalize (y γ).toAdd = c
  generalize (U.indexTwoCharacter hU γ).toAdd = x
  revert a c x
  decide

/-- *The graph cochain of a restricted homomorphism.* With $`b` the common Shapiro component of
$`y|_U` ({name}`TauCeti.ContCohomology.evensB1_comp_subtype`) and $`\chi_U` the character of
{lean}`U`, the graph cochain is
$`\nu (\gamma, \eta) = b \gamma \cdot b \eta + \chi_U \gamma \cdot b \eta`. -/
theorem evensGraphCochain_comp_subtype (hU : U.index = 2) (hs : s ∉ U)
    (y : G →* Multiplicative (ZMod 2)) (γ η : G) :
    evensGraphCochain U s (y.comp U.subtype) (γ, η) =
      evensB1 U s (y.comp U.subtype) γ * evensB1 U s (y.comp U.subtype) η +
        (U.indexTwoCharacter hU γ).toAdd * evensB1 U s (y.comp U.subtype) η := by
  by_cases hγ : γ ∈ U
  · rw [evensGraphCochain_of_mem hγ, evensBs_comp_subtype hU hs,
      Subgroup.toAdd_indexTwoCharacter_of_mem hU hγ, zero_mul, add_zero]
  · rw [evensGraphCochain_of_notMem hγ, evensBs_comp_subtype hU hs,
      Subgroup.toAdd_indexTwoCharacter_of_notMem hU hγ, one_mul]
    -- every element of `𝔽₂` is idempotent
    generalize evensB1 U s (y.comp U.subtype) η = b
    generalize evensB1 U s (y.comp U.subtype) γ = c
    revert b c
    decide

end RestrictedHom

section Comap

/-! ### Naturality under pullback along a homomorphism

Pulling $`U` and $`\alpha` back along a homomorphism $`\varphi` from $`G'` to $`G` and taking the
cochains at $`s \in G'` gives the cochains of $`U` and $`\alpha` at $`\varphi s`, composed with
$`\varphi`. No hypothesis on $`U`, $`\alpha` or $`\varphi` is needed: membership in $`U` pulled back
along $`\varphi` ({name}`Subgroup.comap`) is membership of the image in $`U`. -/

variable {G' : Type*} [Group G'] (φ : G' →* G) (U : Subgroup G) (s : G')
  (α : U →* Multiplicative (ZMod 2))

/-- The extension by zero commutes with pullback along a homomorphism. -/
theorem evensExtend_comap (γ : G') :
    evensExtend (U.comap φ) (α.comp (φ.subgroupComap U)) γ = evensExtend U α (φ γ) := by
  by_cases h : γ ∈ U.comap φ
  · rw [evensExtend_of_mem h, evensExtend_of_mem (Subgroup.mem_comap.1 h)]
    rfl
  · rw [evensExtend_of_notMem h, evensExtend_of_notMem (mt Subgroup.mem_comap.2 h)]

/-- The first Shapiro component commutes with pullback along a homomorphism. -/
theorem evensB1_comap (γ : G') :
    evensB1 (U.comap φ) s (α.comp (φ.subgroupComap U)) γ = evensB1 U (φ s) α (φ γ) := by
  by_cases h : γ ∈ U.comap φ
  · rw [evensB1_of_mem h, evensB1_of_mem (Subgroup.mem_comap.1 h), evensExtend_comap]
  · rw [evensB1_of_notMem h, evensB1_of_notMem (mt Subgroup.mem_comap.2 h), evensExtend_comap,
      map_mul]

/-- The second Shapiro component commutes with pullback along a homomorphism. -/
theorem evensBs_comap (γ : G') :
    evensBs (U.comap φ) s (α.comp (φ.subgroupComap U)) γ = evensBs U (φ s) α (φ γ) := by
  rw [evensBs_apply, evensBs_apply, evensB1_comap, map_mul, map_inv]

/-- *Naturality of the graph cochain:* the graph cochain of the pullback of {lean}`U` and {lean}`α`
along {lean}`φ : G' →* G`, at {lean}`s`, is the graph cochain of {lean}`U` and {lean}`α` at
{lean}`φ s`, composed with $`\varphi \times \varphi`. -/
theorem evensGraphCochain_comap (γ η : G') :
    evensGraphCochain (U.comap φ) s (α.comp (φ.subgroupComap U)) (γ, η) =
      evensGraphCochain U (φ s) α (φ γ, φ η) := by
  by_cases h : γ ∈ U.comap φ
  · rw [evensGraphCochain_of_mem h, evensGraphCochain_of_mem (Subgroup.mem_comap.1 h),
      evensB1_comap, evensBs_comap]
  · rw [evensGraphCochain_of_notMem h, evensGraphCochain_of_notMem (mt Subgroup.mem_comap.2 h),
      evensB1_comap, evensB1_comap, evensBs_comap]

end Comap

section AcceptanceCheck

/-! ### The two components are not cocycles

Evaluated at $`(s, s)` neither Shapiro component is additive as soon as $`\alpha (s^2) \ne 0`, while
their sum is. The smallest instance is $`G = C_4 = \langle\sigma\rangle` with
$`U = \langle\sigma^2\rangle`, $`s = \sigma` and $`\alpha \ne 0`, where the values of $`b_1` at
$`1, \sigma, \sigma^2, \sigma^3` are $`0, 1, 1, 0`. Giving $`b_1` and $`b_s` classes of their own
would be a type error dressed as a statement, and this is the computation that catches it. -/

variable {U : Subgroup G} {s : G} {α : U →* Multiplicative (ZMod 2)}

example (hU : U.index = 2) (hs : s ∉ U) (hs2 : s * s ∈ U)
    (hα : Multiplicative.toAdd (α ⟨s * s, hs2⟩) ≠ 0) :
    evensB1 U s α (s * s) ≠ evensB1 U s α s + evensB1 U s α s ∧
      evensBs U s α (s * s) ≠ evensBs U s α s + evensBs U s α s ∧
        evensCorCochain U s α (s * s) =
          evensCorCochain U s α s + evensCorCochain U s α s := by
  have hsinv : s⁻¹ * s ∈ U := by rw [inv_mul_cancel]; exact U.one_mem
  -- `b_s` is read at `s⁻¹ * (s * s) = s`, which lies outside `U`
  have hcancel : s⁻¹ * (s * s) = s := by group
  have hsinvs : s⁻¹ * (s * s) ∉ U := by rw [hcancel]; exact hs
  have hcancels : s⁻¹ * (s * s) * s = s * s := by rw [hcancel]
  refine ⟨?_, ?_, evensCorCochain_mul hU hs s s⟩
  · rw [evensB1_of_mem hs2, evensExtend_of_mem hs2, evensB1_of_notMem hs,
      CharTwo.add_self_eq_zero]
    exact hα
  · rw [evensBs_apply, evensBs_apply, evensB1_of_notMem hsinvs, evensB1_of_mem hsinv,
      CharTwo.add_self_eq_zero, hcancels, evensExtend_of_mem hs2]
    exact hα

end AcceptanceCheck

end TauCeti.ContCohomology
