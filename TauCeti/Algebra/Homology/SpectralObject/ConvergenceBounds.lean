/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import TauCeti.Algebra.Homology.SpectralObject.PageHomology
public import TauCeti.Algebra.Homology.SpectralObject.Zero
public import TauCeti.Algebra.Homology.SpectralSequence.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence bounds of a spectral object

Let $`X` be a spectral object in an abelian category, indexed by {name}`EInt`. It has *convergence
bounds* $`a, b` in degree $`n`
({forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds`) when $`H^n(\bot \le i)` and
$`H^{n+1}(\bot \le i)` vanish for every integer $`i \le a`, and the map
$`H^n(\bot \le j) \longrightarrow H^n(\bot \le \top)` induced by $`j \le \top` is an isomorphism for
every integer $`j \ge b`. No order between $`a` and $`b` is imposed. These are the hypotheses of the
convergence lemma for bounded filtrations, in degree $`n` and in spectral-object form.

The bounds follow from the vanishing of $`H^m(\bot \le i)` for $`m \in \{n, n + 1\}`, $`i \le a`,
and of $`H^m(j \le \top)` for $`m \in \{n - 1, n\}`, $`j \ge b`
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_isZero)}`HasConvergenceBounds.of_isZero`),
by exactness of
$`H^{n-1}(j \le \top) \longrightarrow H^n(\bot \le j) \longrightarrow H^n(\bot \le \top) \longrightarrow H^n(j \le \top)`.
Lowering $`a` or raising $`b` keeps convergence bounds
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.mono)}`HasConvergenceBounds.mono`),
and they transport along isomorphisms of spectral objects
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_iso)}`HasConvergenceBounds.of_iso`).
Under convergence bounds, the filtration of the abutment vanishes from $`a` down
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_abutmentFiltration)}`HasConvergenceBounds.isZero_abutmentFiltration`)
and is the whole abutment from $`b` up
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_abutmentFiltrationι)}`HasConvergenceBounds.isIso_abutmentFiltrationι`),
so the abutment vanishes when $`b \le a`
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_abutment)}`HasConvergenceBounds.isZero_abutment`).

Under convergence bounds, the spectral sequence
{name}`CategoryTheory.Abelian.SpectralObject.spectralSequence` of $`X` for
{name}`CategoryTheory.Abelian.SpectralObject.coreE₂Cohomological` computes the graded pieces of the
abutment in degree $`n` on its late pages. At the position $`(p, q)` with $`p + q = n`, the object
of the page $`r` is $`E^n(q - r + 2 \le q \le q + 1 \le q + r - 1)`. On every page $`r \ge 2` with
$`r \ge q - a + 2` and $`r \ge b - q + 1`:

* the canonical map
  $`E^n(\bot \le q \le q + 1 \le q + r - 1) \longrightarrow E^n(q - r + 2 \le q \le q + 1 \le q + r - 1)`
  is an isomorphism (Mathlib's
  {name (scope := "Mathlib.Algebra.Homology.SpectralObject.EpiMono")}`CategoryTheory.Abelian.SpectralObject.isIso_mapFourδ₁Toδ₀'`,
  since $`H^{n+1}(\bot \le q - r + 2)` vanishes), and so is the canonical map
  $`E^n(\bot \le q \le q + 1 \le q + r - 1) \longrightarrow E^n(\bot \le q \le q + 1 \le \top)`, the
  latter being {name}`CategoryTheory.Abelian.SpectralObject.EInfty` of $`X` at $`q, n`
  ({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_mapFourδ₄Toδ₃')}`HasConvergenceBounds.isIso_mapFourδ₄Toδ₃'`),
  because $`H^n(\bot \le q + r - 1) \longrightarrow H^n(\bot \le \top)` is a monomorphism
  ({name (full := CategoryTheory.Abelian.SpectralObject.isIso_mapFourδ₄Toδ₃'_of_mono)}`isIso_mapFourδ₄Toδ₃'_of_mono`);
* hence the page object maps isomorphically onto the limit object
  {name}`CategoryTheory.Abelian.SpectralObject.EInfty` of $`X` at $`q, n`, the graded piece of the
  abutment
  ({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_spectralSequencePageXToEInfty)}`HasConvergenceBounds.isIso_spectralSequencePageXToEInfty`,
  an instance of the general criterion
  {name (full := CategoryTheory.Abelian.SpectralObject.isIso_spectralSequencePageXToEInfty_of_mono)}`isIso_spectralSequencePageXToEInfty_of_mono`),
  and isomorphically onto the objects at $`(p, q)` of all later pages
  ({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_spectralSequencePageXToPageX)}`HasConvergenceBounds.isIso_spectralSequencePageXToPageX`);
* both differentials at $`(p, q)` vanish
  ({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.page_d_eq_zero)}`HasConvergenceBounds.page_d_eq_zero`),
  as they do at any position where the passage to the next page is an isomorphism
  ({name (full := CategoryTheory.Abelian.SpectralObject.page_d_eq_zero_of_isIso_spectralSequencePageXToPageX)}`page_d_eq_zero_of_isIso_spectralSequencePageXToPageX`).

The limit object {name}`CategoryTheory.Abelian.SpectralObject.EInfty` of $`X` at $`q, n` vanishes
for $`q < a` and for $`q \ge b`
({forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_EInfty_of_lt)}`HasConvergenceBounds.isZero_EInfty_of_lt`,
{forward (full := CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_EInfty_of_le)}`HasConvergenceBounds.isZero_EInfty_of_le`),
so the nonzero graded pieces sit at $`a \le q < b`, where every position stabilizes from the page
{forward_lean}`max 2 (b - a + 1)` on.

A first-quadrant spectral object has convergence bounds {forward_lean}`min 0 (n + 1)` and $`n + 1`
in every degree $`n`, and its abutment vanishes in negative degrees; a third-quadrant one has
convergence bounds {forward_lean}`min m 1` and $`1` in every cohomological degree $`m`.

## Main definitions

* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds`: convergence bounds in
  degree $`n`.

## Main results

* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_isZero`: endpoint
  vanishing implies convergence bounds.
* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.mono`,
  {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_iso`: monotonicity and
  transport.
* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_abutmentFiltration`,
  {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_abutmentFiltrationι`:
  the filtration of the abutment is bounded by $`a` and $`b`.
* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_abutment`: convergence
  bounds with $`b \le a` force the abutment to vanish.
* {forward}`CategoryTheory.Abelian.SpectralObject.hasConvergenceBounds_zero`: the zero spectral
  object has convergence bounds $`a, b` in every degree.
* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_spectralSequencePageXToEInfty`,
  {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isIso_spectralSequencePageXToPageX`,
  {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.page_d_eq_zero`: under
  convergence bounds, the positions of total degree $`n` stabilize on the late pages, at the graded
  pieces of the abutment.
* {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_EInfty_of_lt`,
  {forward}`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.isZero_EInfty_of_le`: the
  graded pieces vanish outside $`[a, b)`.
* {forward}`CategoryTheory.Abelian.SpectralObject.hasConvergenceBounds_of_isFirstQuadrant`,
  {forward}`CategoryTheory.Abelian.SpectralObject.hasConvergenceBounds_of_isThirdQuadrant`: quadrant
  spectral objects have convergence bounds in every degree.

## References

* [Stacks, Tag 0BK5](https://stacks.math.columbia.edu/tag/0BK5), Lemma 24.13, in its
  filtered-complex form.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- A spectral object {lean}`X` indexed by {name}`EInt` has *convergence bounds* $`a, b` in degree
{lean}`n` when $`H^n(\bot \le i)` and $`H^{n+1}(\bot \le i)` vanish for every integer $`i \le a`,
and the map $`H^n(\bot \le j) \longrightarrow H^n(\bot \le \top)` induced by $`j \le \top` is an
isomorphism for every integer $`j \ge b`. -/
structure HasConvergenceBounds (X : SpectralObject C EInt) (n a b : ℤ) : Prop where
  /-- $`H^n(\bot \le i)` vanishes for $`i \le a`. -/
  isZero_H (i : ℤ) (hi : i ≤ a) : IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))))
  /-- $`H^{n+1}(\bot \le i)` vanishes for $`i \le a`. -/
  isZero_H_add_one (i : ℤ) (hi : i ≤ a) :
    IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))))
  /-- $`H^n(\bot \le j) \longrightarrow H^n(\bot \le \top)` is an isomorphism for $`j \ge b`. -/
  isIso_H_map (j : ℤ) (hj : b ≤ j) :
    IsIso ((X.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ j))
      (homOfLE (le_top : (j : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)))

namespace HasConvergenceBounds

variable {X : SpectralObject C EInt} {n a b : ℤ}

/-- *Endpoint vanishing gives convergence bounds.* If $`H^m(\bot \le i)` vanishes for
$`m \in \{n, n + 1\}` and $`i \le a`, and $`H^m(j \le \top)` vanishes for $`m \in \{n - 1, n\}` and
$`j \ge b`, then {lean}`X` has convergence bounds $`a, b` in degree {lean}`n`. -/
theorem of_isZero
    (ha : ∀ i : ℤ, i ≤ a → IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (ha' : ∀ i : ℤ, i ≤ a →
      IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (hb : ∀ j : ℤ, b ≤ j →
      IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : (j : EInt) ≤ ⊤)))))
    (hb' : ∀ j : ℤ, b ≤ j → IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : (j : EInt) ≤ ⊤))))) :
    X.HasConvergenceBounds n a b where
  isZero_H := ha
  isZero_H_add_one := ha'
  isIso_H_map j hj :=
    X.isIso_H_map_twoδ₂Toδ₁ (n - 1) n (sub_add_cancel n 1) _ _ _ _ (hb j hj) (hb' j hj)

/-- *Convergence bounds are monotone*: lowering {lean}`a` or raising {lean}`b` keeps them. -/
theorem mono (h : X.HasConvergenceBounds n a b) {a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    X.HasConvergenceBounds n a' b' where
  isZero_H i hi := h.isZero_H i (hi.trans ha)
  isZero_H_add_one i hi := h.isZero_H_add_one i (hi.trans ha)
  isIso_H_map j hj := h.isIso_H_map j (hb.trans hj)

/-- Two sets of convergence bounds in degree {lean}`n` have common ones. -/
theorem exists_common {Y : SpectralObject C EInt} {a' b' : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a' b') :
    ∃ a'' b'' : ℤ, X.HasConvergenceBounds n a'' b'' ∧ Y.HasConvergenceBounds n a'' b'' :=
  ⟨min a a', max b b', hX.mono (min_le_left _ _) (le_max_left _ _),
    hY.mono (min_le_right _ _) (le_max_right _ _)⟩

/-- *Convergence bounds transport along isomorphisms* of spectral objects. -/
theorem of_iso {Y : SpectralObject C EInt} (e : X ≅ Y) (h : X.HasConvergenceBounds n a b) :
    Y.HasConvergenceBounds n a b where
  isZero_H i hi := (h.isZero_H i hi).of_iso ((asIso (e.hom.hom n)).app _).symm
  isZero_H_add_one i hi := (h.isZero_H_add_one i hi).of_iso ((asIso (e.hom.hom (n + 1))).app _).symm
  isIso_H_map j hj := (NatIso.isIso_map_iff (asIso (e.hom.hom n)) _).mp (h.isIso_H_map j hj)

/-- Under convergence bounds $`a, b` in degree {lean}`n`, the filtration of the abutment vanishes at
every $`i \le a`. -/
theorem isZero_abutmentFiltration (h : X.HasConvergenceBounds n a b) {i : ℤ} (hi : i ≤ a) :
    IsZero (X.abutmentFiltration i n) :=
  X.isZero_abutmentFiltration (h.isZero_H i hi)

/-- Under convergence bounds $`a, b` in degree {lean}`n`, the filtration of the abutment is the
whole abutment at every $`j \ge b`. -/
theorem isIso_abutmentFiltrationι (h : X.HasConvergenceBounds n a b) {j : ℤ} (hj : b ≤ j) :
    IsIso (X.abutmentFiltrationι j n) :=
  have := h.isIso_H_map j hj
  X.isIso_abutmentFiltrationι_of_epi

/-- Convergence bounds $`a, b` in degree {lean}`n` with $`b \le a` force the abutment in degree
{lean}`n` to vanish: its filtration is the whole abutment at {lean}`b` and vanishes there. -/
theorem isZero_abutment (h : X.HasConvergenceBounds n a b) (hba : b ≤ a) :
    IsZero (X.abutment n) :=
  X.isZero_abutment_of_isZero_abutmentFiltration hba (h.isZero_abutmentFiltration le_rfl)
    (h.isIso_abutmentFiltrationι le_rfl)

end HasConvergenceBounds

/-- The zero spectral object indexed by {name}`EInt` has convergence bounds $`a, b` in every degree.
-/
lemma hasConvergenceBounds_zero (n a b : ℤ) : (zero C EInt).HasConvergenceBounds n a b :=
  .of_isZero (fun _ _ ↦ isZero_zero_H _ _) (fun _ _ ↦ isZero_zero_H _ _)
    (fun _ _ ↦ isZero_zero_H _ _) (fun _ _ ↦ isZero_zero_H _ _)

section Convergence

namespace HasConvergenceBounds

variable {X : SpectralObject C EInt} {n a b : ℤ}

/-- *The limit object is reached at the top under convergence bounds.* If {lean}`X` has convergence
bounds $`a, b` in degree {lean}`n`, then for $`q + 1 \le j` and $`b \le j` the canonical map
$`E^n(\bot \le q \le q + 1 \le j) \longrightarrow E^n(\bot \le q \le q + 1 \le \top)`, the latter
being {lean}`X.EInfty q n` is an isomorphism. -/
lemma isIso_mapFourδ₄Toδ₃' (h : X.HasConvergenceBounds n a b) (q j : ℤ) (hqj : q + 1 ≤ j)
    (hj : b ≤ j) :
    IsIso (X.mapFourδ₄Toδ₃' ⊥ q ((q + 1 : ℤ) : EInt) j ⊤ bot_le (coe_le_coe_add_one q)
      (by simpa using hqj) le_top (n - 1) n (n + 1)) :=
  have := h.isIso_H_map j hj
  X.isIso_mapFourδ₄Toδ₃'_of_mono _ _ _ _ _ _ _ _ _ _ _ _ inferInstance

/-- *Stabilization under convergence bounds.* If {lean}`X` has convergence bounds $`a, b` in degree
$`n = p + q`, the epimorphism {lean}`X.spectralSequencePageXToEInfty` from the object at $`(p, q)`
on the page {lean}`r` onto the limit object {name}`CategoryTheory.Abelian.SpectralObject.EInfty` of
$`X` at $`q, n` is an isomorphism on every page $`r \ge 2` with $`r \ge q - a + 2` and
$`r \ge b - q + 1`. -/
theorem isIso_spectralSequencePageXToEInfty (h : X.HasConvergenceBounds n a b) (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) (hra : pq.2 - a + 2 ≤ r)
    (hrb : b - pq.2 + 1 ≤ r) :
    IsIso (X.spectralSequencePageXToEInfty r hr pq n hn (h.isZero_H_add_one _ (by lia))) :=
  have := h.isIso_H_map (pq.2 + r - 1) (by lia)
  X.isIso_spectralSequencePageXToEInfty_of_mono r hr pq n hn _ inferInstance

/-- Under convergence bounds $`a, b` in degree $`n = p + q`, the canonical maps between the objects
at $`(p, q)` on the pages $`r \le r'` are isomorphisms as soon as $`r \ge 2`, $`r \ge q - a + 2` and
$`r \ge b - q + 1`. -/
theorem isIso_spectralSequencePageXToPageX (h : X.HasConvergenceBounds n a b) (r r' : ℤ)
    (hr : 2 ≤ r) (hrr' : r ≤ r') (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) (hra : pq.2 - a + 2 ≤ r)
    (hrb : b - pq.2 + 1 ≤ r) :
    IsIso (X.spectralSequencePageXToPageX r r' hr hrr' pq n hn (h.isZero_H_add_one _ (by lia))
      (h.isZero_H_add_one _ (by lia))) := by
  have := h.isIso_spectralSequencePageXToEInfty r' (hr.trans hrr') pq hn (by lia) (by lia)
  have : IsIso (X.spectralSequencePageXToPageX r r' hr hrr' pq n hn
      (h.isZero_H_add_one _ (by lia)) (h.isZero_H_add_one _ (by lia)) ≫
        X.spectralSequencePageXToEInfty r' (hr.trans hrr') pq n hn
          (h.isZero_H_add_one _ (by lia))) := by
    rw [spectralSequencePageXToPageX_spectralSequencePageXToEInfty]
    exact h.isIso_spectralSequencePageXToEInfty r hr pq hn hra hrb
  exact IsIso.of_isIso_comp_right _ (X.spectralSequencePageXToEInfty r' (hr.trans hrr') pq n hn
    (h.isZero_H_add_one _ (by lia)))

/-- *Degeneration at a position under convergence bounds.* If {lean}`X` has convergence bounds
$`a, b` in degree $`n = p + q`, both differentials at the position $`(p, q)` vanish on every page
$`r \ge 2` with $`r \ge q - a + 2` and $`r \ge b - q + 1`. -/
theorem page_d_eq_zero (h : X.HasConvergenceBounds n a b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) (hra : pq.2 - a + 2 ≤ r) (hrb : b - pq.2 + 1 ≤ r) {i j : ℤ × ℤ}
    (hij : i = pq ∨ j = pq) :
    ((X.spectralSequence coreE₂Cohomological).page r hr).d i j = 0 := by
  have := h.isIso_spectralSequencePageXToPageX r (r + 1) hr (by lia) pq hn hra hrb
  exact X.page_d_eq_zero_of_isIso_spectralSequencePageXToPageX r hr pq n hn _ _ hij

/-- The page objects and both differentials at a position stabilize after the degreewise bound. -/
theorem stabilisesAt (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) {r : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) :
    (X.spectralSequence coreE₂Cohomological).StabilisesAt pq r hr := by
  rw [SpectralSequence.stabilisesAt_iff_forall_d_eq_zero _ pq r hr]
  intro s hs pq'
  exact ⟨h.page_d_eq_zero s (hr.trans hs) pq hn (ha.trans hs) (hb.trans hs) (.inl rfl),
    h.page_d_eq_zero s (hr.trans hs) pq hn (ha.trans hs) (hb.trans hs) (.inr rfl)⟩

/-- After stabilization, the canonical page isomorphism is the transition map of the
spectral object. -/
theorem pageXIsoOfStabilises_hom (h : X.HasConvergenceBounds n a b)
    (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) {r : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) (s : ℤ) (hrs : r ≤ s) :
    ((X.spectralSequence coreE₂Cohomological).pageXIsoOfStabilises pq r hr
      (h.stabilisesAt pq hn hr ha hb) s hrs).hom =
      X.spectralSequencePageXToPageX r s hr hrs pq n hn
        (h.isZero_H_add_one _ (by omega)) (h.isZero_H_add_one _ (by omega)) := by
  let E := X.spectralSequence coreE₂Cohomological
  let hstab := h.stabilisesAt pq hn hr ha hb
  have hzero (t : ℤ) (hrt : r ≤ t) :
      IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE
        (bot_le : (⊥ : EInt) ≤ ((pq.2 - t + 2 : ℤ) : EInt))))) :=
    h.isZero_H_add_one _ (by omega)
  induction s, hrs using Int.leInduction with
  | base =>
    rw [SpectralSequence.pageXIsoOfStabilises_self, Iso.refl_hom,
      X.spectralSequencePageXToPageX_self]
  | succ t hrt ih =>
    have hstep :
        ((E.page t (hr.trans hrt)).XIsoHomologyOfDEqZero pq
          (hstab.dTo_eq_zero hrt) (hstab.dFrom_eq_zero hrt)).hom ≫
          (E.iso t (t + 1) pq rfl (hr.trans hrt)).hom =
        X.spectralSequencePageXToPageX t (t + 1) (hr.trans hrt) (by omega) pq n hn
          (hzero t hrt) (hzero (t + 1) (by omega)) := by
      let K := E.page t (hr.trans hrt)
      let e := K.iCyclesIso pq _ rfl (hstab.dFrom_eq_zero hrt)
      apply (cancel_epi e.hom).1
      rw [HomologicalComplex.XIsoHomologyOfDEqZero_hom, ← Category.assoc,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact (X.iCycles_spectralSequencePageXToPageX t (t + 1) rfl (hr.trans hrt)
        pq n hn (hzero t hrt) (hzero (t + 1) (by omega))).symm
    rw [E.pageXIsoOfStabilises_add_one pq r hr hstab t hrt, Iso.trans_hom, Iso.trans_hom, ih]
    erw [hstep, X.spectralSequencePageXToPageX_comp]

/-- Under convergence bounds $`a, b` in degree {lean}`n`, the limit object {lean}`X.EInfty q n`
vanishes for $`q < a`: it is the graded piece $`F_{q+1} H^n / F_q H^n`, and $`F_{q+1} H^n` vanishes.
-/
lemma isZero_EInfty_of_lt (h : X.HasConvergenceBounds n a b) {q : ℤ} (hq : q < a) :
    IsZero (X.EInfty q n) :=
  (IsZero.of_epi (cokernel.π _) (h.isZero_abutmentFiltration (by lia))).of_iso
    (X.EInftyIsoCokernel q n)

/-- Under convergence bounds $`a, b` in degree {lean}`n`, the limit object {lean}`X.EInfty q n`
vanishes for $`b \le q`: it is the graded piece $`F_{q+1} H^n / F_q H^n`, and both pieces are the
whole abutment. -/
lemma isZero_EInfty_of_le (h : X.HasConvergenceBounds n a b) {q : ℤ} (hq : b ≤ q) :
    IsZero (X.EInfty q n) := by
  have := h.isIso_abutmentFiltrationι hq
  have := h.isIso_abutmentFiltrationι (j := q + 1) (by lia)
  have : IsIso (X.abutmentFiltrationMap q n) := by
    have := X.abutmentFiltrationMap_ι q n
    rw [← IsIso.eq_comp_inv] at this
    rw [this]
    infer_instance
  exact (isZero_cokernel_of_epi _).of_iso (X.EInftyIsoCokernel q n)

end HasConvergenceBounds

end Convergence

section Quadrant

variable (X : SpectralObject C EInt)

/-- A first-quadrant spectral object has convergence bounds {lean}`min 0 (n + 1)` and $`n + 1` in
every degree {lean}`n`. -/
theorem hasConvergenceBounds_of_isFirstQuadrant [X.IsFirstQuadrant] (n : ℤ) :
    X.HasConvergenceBounds n (min 0 (n + 1)) (n + 1) :=
  .of_isZero
    (fun i hi ↦ X.isZero₁_of_isFirstQuadrant _ _ _ (by simpa using (hi.trans (min_le_left _ _))) _)
    (fun i hi ↦ X.isZero₁_of_isFirstQuadrant _ _ _ (by simpa using (hi.trans (min_le_left _ _))) _)
    (fun j hj ↦ X.isZero₂_of_isFirstQuadrant _ _ _ _ (by simp; lia))
    (fun j hj ↦ X.isZero₂_of_isFirstQuadrant _ _ _ _ (by simp; lia))

/-- The abutment $`H^n(\bot \le \top)` of a first-quadrant spectral object vanishes in negative
degrees. -/
theorem isZero_abutment_of_isFirstQuadrant [X.IsFirstQuadrant] {n : ℤ} (hn : n < 0) :
    IsZero (X.abutment n) :=
  (X.hasConvergenceBounds_of_isFirstQuadrant n).isZero_abutment (by lia)

/-- A third-quadrant spectral object has convergence bounds {lean}`min m 1` and $`1` in every
cohomological degree {lean}`m`. -/
theorem hasConvergenceBounds_of_isThirdQuadrant [X.IsThirdQuadrant] (m : ℤ) :
    X.HasConvergenceBounds m (min m 1) 1 :=
  .of_isZero
    (fun i hi ↦ X.isZero₂_of_isThirdQuadrant _ _ _ _ (by simpa using (hi.trans (min_le_left _ _))))
    (fun i hi ↦ X.isZero₂_of_isThirdQuadrant _ _ _ _ (by simp; lia))
    (fun j hj ↦ X.isZero₁_of_isThirdQuadrant _ _ _ (by simp; lia) _)
    (fun j hj ↦ X.isZero₁_of_isThirdQuadrant _ _ _ (by simp; lia) _)

end Quadrant

end CategoryTheory.Abelian.SpectralObject
