/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Length
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Suspension.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.AlgebraicTopology.AlexanderSpanier.Excision
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.Arc
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle class of a map to the circle, and the cohomology of the circle

Let $`p > 0` and let $`f : X \to \mathbb{R} / p\mathbb{Z}` be a continuous map from a topological
space to the circle {name}`AddCircle` $`p`. For two points $`x_0, x_1` the difference
$`f(x_1) - f(x_0)` has a unique representative in $`[-p/2, p/2)`. These representatives form an
Alexander–Spanier $`1`-cochain with real coefficients,

$`(x_0, x_1) \mapsto` the representative of $`f(x_1) - f(x_0)` in $`[-p/2, p/2)`

({forward}`TauCeti.AlexanderSpanier.angleCochain` of $`f`). Near every point the values of $`f` stay
in a short arc, where the representatives add up exactly, so its coboundary is locally zero. Its
class is the *angle class* $`[f] \in H^1(X; \mathbb{R})`
({forward}`TauCeti.AlexanderSpanier.angleClass` of $`R` and $`f`), which plays the role of the
pullback along $`f` of the angle form $`d\theta` of the circle, with $`\theta` the coordinate on
$`\mathbb{R} / p\mathbb{Z}`. It is natural in $`X`
({forward}`TauCeti.AlexanderSpanier.cohomologyMap_angleClass`) and additive in $`f`
({forward}`TauCeti.AlexanderSpanier.angleClass_add`).

The angle class detects whether $`f` lifts to $`\mathbb{R}`: it vanishes exactly when
$`f = (\uparrow) \circ g` for a continuous $`g : X \to \mathbb{R}`
({forward}`TauCeti.AlexanderSpanier.angleClass_eq_zero_iff`). If the angle cocycle is the coboundary
of a $`0`-cochain $`\psi` modulo locally zero cochains, then near each point $`x` the function
$`\psi` differs from $`\psi(x)` by the small representatives of $`f - f(x)`; so $`\psi` is
continuous, and $`\uparrow\psi - f` is locally constant and lifts to a locally constant function to
$`\mathbb{R}`. Conversely the small differences of a continuous lift represent the angle cocycle
near every point.

The identity of the circle does not lift: a lift would give the loop that winds once around the
circle the winding number $`0` ({name}`AddCircle.windingNumber_eq_div`). So the angle class of the
circle itself is nonzero ({forward}`TauCeti.AlexanderSpanier.angleClass_id_ne_zero`), the group
$`H^1(\mathbb{R} / p\mathbb{Z}; \mathbb{R})` is nontrivial, and the circle, like every space with a
map to the circle that does not lift to $`\mathbb{R}`, has cup length at least one
({forward}`TauCeti.AlexanderSpanier.one_le_cupLength_addCircle`, from
{name}`TauCeti.AlexanderSpanier.one_le_cupLength_of_ne_zero`). This is the input of the cup-length
bound
{name (scope := "TauCeti.AlgebraicTopology.AlexanderSpanier.Flow")}`TauCeti.AlexanderSpanier.Flow.cupLength_add_one_le_encard`:
a flow on a nonempty compact space carrying a nonzero class of positive degree, such as the angle
class of a map to the circle that does not lift to $`\mathbb{R}`, with a continuous function
strictly decreasing along its nonconstant orbits, has at least two rest points.

Conversely, the circle is the union of the two compact contractible arcs $`[0, p/2]` and
$`[p/2, p]`, so every product of two classes of positive degree vanishes
({name}`TauCeti.AlexanderSpanier.cupLength_add_one_le_of_contractibleSpace`). Hence the circle has
cup length at most one with any coefficients
({forward}`TauCeti.AlexanderSpanier.cupLength_addCircle_le_one`), and exactly one with real
coefficients ({forward}`TauCeti.AlexanderSpanier.cupLength_addCircle`). So the bound for flows on
the circle is two rest points, which the gradient flow of a height function attains.

The same two arcs compute the whole cohomology of the circle, with coefficients in any algebra
$`\Lambda` over a commutative ring $`R`. The upper arc $`A = [p/2, p]` is compact and contractible,
so $`H^n(S^1, A; \Lambda) \to H^n(S^1; \Lambda)` is bijective for $`n \ge 1`
({name}`TauCeti.AlexanderSpanier.relativeCohomologyMap_bijective_of_contractibleSpace`). Excision
for the closed cover by the two arcs replaces $`(S^1, A)` by the lower arc relative to its two
endpoints, a copy of the cylinder $`pt \times [0, 1]` over a point relative to its ends, and the
suspension isomorphism of the cylinder ({name}`TauCeti.AlexanderSpanier.cylinderSuspensionEquiv`)
identifies $`H^{j+1}(S^1; \Lambda)` with $`H^j(pt; \Lambda)`. So $`H^n(S^1; \Lambda)` vanishes for
$`n \ge 2` ({forward}`TauCeti.AlexanderSpanier.subsingleton_cohomology_addCircle`) and
$`H^1(S^1; \Lambda) \cong \Lambda`
({forward}`TauCeti.AlexanderSpanier.nonempty_linearEquiv_cohomology_one_addCircle`), while
$`H^0(S^1; \Lambda) \cong \Lambda` because the circle is connected. With real coefficients the angle
class of the identity spans $`H^1(S^1; \mathbb{R})`
({forward}`TauCeti.AlexanderSpanier.span_angleClass_id_eq_top`).

Through the suspension isomorphism, the cylinder $`S^1 \times [0, 1]` relative to its ends
$`S^1 \times \{0, 1\}` has one-dimensional relative cohomology in degrees one and two and none
above. This is the pair $`(P, L)` of a closing block with one positive input in the cup-length
argument of Conley and Zehnder, where cup product with the suspension class is an isomorphism
$`H^j(S^1) \to H^{j+1}(P, L)` between one-dimensional spaces for $`j = 0, 1`.

## Main definitions

* {forward}`TauCeti.AlexanderSpanier.angleCochain` of $`f`: the angle cocycle of a map $`f` to
  {name}`AddCircle` $`p`, characterized by {forward}`TauCeti.AlexanderSpanier.angleCochain_eq_iff`.
* {forward}`TauCeti.AlexanderSpanier.angleClass` of $`R` and $`f`: its class in
  $`H^1(X; \mathbb{R})`, with $`R`-module structure.

## Main results

* {forward}`TauCeti.AlexanderSpanier.cohomologyMap_angleClass`: naturality, $`g^*[f] = [f \circ g]`.
* {forward}`TauCeti.AlexanderSpanier.angleClass_add`,
  {forward}`TauCeti.AlexanderSpanier.angleClass_neg`,
  {forward}`TauCeti.AlexanderSpanier.angleClass_sub`: $`[f + g] = [f] + [g]`, $`[-f] = -[f]` and
  $`[f - g] = [f] - [g]`.
* {forward}`TauCeti.AlexanderSpanier.angleClass_eq_zero_iff`: $`[f] = 0` exactly when $`f` has a
  continuous lift to $`\mathbb{R}`.
* {forward}`TauCeti.AlexanderSpanier.angleClass_id_ne_zero`: the angle class of the circle is
  nonzero.
* {forward}`TauCeti.AlexanderSpanier.angleClass_ne_zero_of_comp_eq_id`: so is the angle class of
  every map to the circle with a continuous section.
* {forward}`TauCeti.AlexanderSpanier.nontrivial_cohomology_one_addCircle`:
  $`H^1(\mathbb{R} / p\mathbb{Z}; \mathbb{R}) \ne 0`.
* {forward}`TauCeti.AlexanderSpanier.one_le_cupLength_addCircle`: the circle has cup length at least
  one.
* {forward}`TauCeti.AlexanderSpanier.cupLength_addCircle_le_one`,
  {forward}`TauCeti.AlexanderSpanier.cupLength_addCircle`: it has cup length at most one, and
  exactly one with real coefficients.
* {forward}`TauCeti.AlexanderSpanier.subsingleton_cohomology_addCircle`:
  $`H^n(\mathbb{R} / p\mathbb{Z}; \Lambda) = 0` for $`n \ge 2`.
* {forward}`TauCeti.AlexanderSpanier.nonempty_linearEquiv_cohomology_one_addCircle`:
  $`H^1(\mathbb{R} / p\mathbb{Z}; \Lambda) \cong \Lambda`.
* {forward}`TauCeti.AlexanderSpanier.finrank_cohomology_zero_addCircle`,
  {forward}`TauCeti.AlexanderSpanier.finrank_cohomology_one_addCircle`: with coefficients in $`R`,
  the cohomology of the circle has rank one in degrees zero and one.
* {forward}`TauCeti.AlexanderSpanier.span_angleClass_id_eq_top`: the angle class of the circle spans
  $`H^1(\mathbb{R} / p\mathbb{Z}; \mathbb{R})`.
* {forward}`TauCeti.AlexanderSpanier.finrank_relativeCohomology_one_addCircle_prod`,
  {forward}`TauCeti.AlexanderSpanier.finrank_relativeCohomology_two_addCircle_prod`,
  {forward}`TauCeti.AlexanderSpanier.subsingleton_relativeCohomology_addCircle_prod`: the relative
  cohomology of $`(S^1 \times [0, 1], S^1 \times \{0, 1\})` has rank one in degrees one and two, and
  vanishes above.

## References

* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6, Sections 6.4–6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory Filter HomologicalComplex Set Topology
open scoped Set.Notation unitInterval

universe w u v

namespace TauCeti.AlexanderSpanier

variable {p : ℝ} [hp : Fact (0 < p)] {X : Type u} [TopologicalSpace X]

/-! ### Representatives in $`[-p/2, p/2)` -/

omit hp in
/-- A real number of absolute value less than $`p / 2` lies in $`[-p/2, -p/2 + p)`. -/
private lemma mem_Ico_of_abs_lt {t : ℝ} (ht : |t| < p / 2) : t ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
  ⟨(abs_lt.1 ht).1.le, by linarith [(abs_lt.1 ht).2]⟩

/-- The number $`0` lies in $`[-p/2, -p/2 + p)`. -/
private lemma zero_mem_Ico_half : (0 : ℝ) ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
  mem_Ico_of_abs_lt (by simpa using hp.out)

/-- The representative in $`[-p/2, p/2)` of $`f(y) - f(x)` depends continuously on $`y` at
{lean}`x`. -/
private lemma continuousAt_equivIco_neg_half_sub (f : C(X, AddCircle p)) (x : X) :
    ContinuousAt (fun y ↦ (AddCircle.equivIco p (-(p / 2)) (f y - f x) : ℝ)) x :=
  AddCircle.continuousAt_equivIco_sub f.continuous.continuousAt <| by
    rw [AddCircle.coe_neg, neg_ne_zero]
    exact AddCircle.coe_half_period_ne_zero hp.out.ne'

/-! ### The angle cocycle -/

/-- The *angle cochain* of a map {lean}`f : X → AddCircle p`: the Alexander–Spanier $`1`-cochain
sending a pair $`(x_0, x_1)` to the representative in $`[-p/2, p/2)` of $`f(x_1) - f(x_0)`. -/
def angleCochain (f : C(X, AddCircle p)) (y : Fin 2 → X) : ℝ :=
  AddCircle.equivIco p (-(p / 2)) (f (y 1) - f (y 0))

/-- The angle cochain of {lean}`f` on $`(x_0, x_1)` represents $`f(x_1) - f(x_0)`. -/
@[simp]
theorem coe_angleCochain (f : C(X, AddCircle p)) (y : Fin 2 → X) :
    (angleCochain f y : AddCircle p) = f (y 1) - f (y 0) :=
  AddCircle.coe_equivIco

/-- The angle cochain takes values in $`[-p/2, p/2)`. -/
theorem angleCochain_mem_Ico (f : C(X, AddCircle p)) (y : Fin 2 → X) :
    angleCochain f y ∈ Ico (-(p / 2)) (p / 2) := by
  have h := (AddCircle.equivIco p (-(p / 2)) (f (y 1) - f (y 0))).property
  rw [angleCochain]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The angle cochain of {lean}`f` on $`(x_0, x_1)` is the unique number in $`[-p/2, p/2)`
representing $`f(x_1) - f(x_0)`. -/
theorem angleCochain_eq_iff (f : C(X, AddCircle p)) {y : Fin 2 → X} {a : ℝ} :
    angleCochain f y = a ↔ a ∈ Ico (-(p / 2)) (p / 2) ∧ (a : AddCircle p) = f (y 1) - f (y 0) := by
  refine ⟨fun h ↦ h ▸ ⟨angleCochain_mem_Ico f y, coe_angleCochain f y⟩, fun ⟨ha, h⟩ ↦ ?_⟩
  rw [angleCochain, ← h, AddCircle.equivIco_coe_of_mem ⟨ha.1, by linarith [ha.2]⟩]

/-- The angle cochain of {lean}`f` on $`(x_0, x_1)` equals each number of absolute value less than
$`p / 2` representing $`f(x_1) - f(x_0)`. -/
theorem angleCochain_eq_of_abs_lt (f : C(X, AddCircle p)) {y : Fin 2 → X} {a : ℝ}
    (ha : |a| < p / 2) (h : (a : AddCircle p) = f (y 1) - f (y 0)) : angleCochain f y = a :=
  (angleCochain_eq_iff f).2 ⟨⟨(abs_lt.1 ha).1.le, (abs_lt.1 ha).2⟩, h⟩

/-- The pullback along {lean}`g` of the angle cochain of {lean}`f` is the angle cochain of
$`f \circ g`. -/
theorem angleCochain_comp {Y : Type*} [TopologicalSpace Y] (f : C(X, AddCircle p)) (g : C(Y, X)) :
    (fun y ↦ angleCochain f (g ∘ y)) = angleCochain (f.comp g) :=
  (rfl)

/-- Near every point the angle cochain is small: for $`0 < \varepsilon \le p / 2`, every point has a
neighbourhood on whose pairs the angle cochain has absolute value less than {lean}`ε`. -/
theorem exists_mem_nhds_abs_angleCochain_lt (f : C(X, AddCircle p)) (x : X) {ε : ℝ}
    (hε : 0 < ε) (hεp : ε ≤ p / 2) :
    ∃ U ∈ 𝓝 x, ∀ y : Fin 2 → X, (∀ i, y i ∈ U) → |angleCochain f y| < ε := by
  set r : X → ℝ := fun z ↦ AddCircle.equivIco p (-(p / 2)) (f z - f x)
  have hr0 : r x = 0 := by
    simpa [r] using AddCircle.equivIco_coe_of_mem (zero_mem_Ico_half (p := p))
  have hU : r ⁻¹' Metric.ball 0 (ε / 2) ∈ 𝓝 x :=
    continuousAt_equivIco_neg_half_sub f x (hr0 ▸ Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨_, hU, fun y hy ↦ ?_⟩
  have h₀ : |r (y 0)| < ε / 2 := by simpa [Real.dist_eq] using hy 0
  have h₁ : |r (y 1)| < ε / 2 := by simpa [Real.dist_eq] using hy 1
  have hsub : |r (y 1) - r (y 0)| < ε := by
    calc |r (y 1) - r (y 0)| ≤ |r (y 1)| + |r (y 0)| := abs_sub _ _
      _ < ε := by linarith
  rwa [angleCochain_eq_of_abs_lt f (hsub.trans_le hεp) (by
    simp only [r, AddCircle.coe_sub, AddCircle.coe_equivIco]; abel)]

variable (R : Type w) [Ring R] [Module R ℝ]

/-- The angle cochain is a cocycle: its coboundary is locally zero. -/
theorem cochainComplex_d_cochainClass_angleCochain (f : C(X, AddCircle p)) :
    ((cochainComplex R X ℝ).d 1 2).hom (cochainClass R X ℝ 1 (angleCochain f)) = 0 := by
  rw [cochainComplex_d_cochainClass, cochainClass_eq_zero_iff, isLocallyZero_iff]
  intro x
  obtain ⟨U, hU, hφU⟩ := exists_mem_nhds_abs_angleCochain_lt f x
    (div_pos hp.out (by norm_num : (0 : ℝ) < 6)) (by linarith [hp.out])
  refine ⟨U, hU, fun y hy ↦ ?_⟩
  have h i : |angleCochain f (y ∘ Fin.succAbove i)| < p / 6 := hφU _ fun j ↦ hy _
  have habs : |∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ) • angleCochain f (y ∘ Fin.succAbove i)| <
      p / 2 := by
    calc _ ≤ ∑ i : Fin (1 + 2), |(-1 : ℤ) ^ (i : ℕ) • angleCochain f (y ∘ Fin.succAbove i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _i : Fin (1 + 2), p / 6 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
            simpa [abs_zsmul] using h i
      _ = p / 2 := by simp; ring
  refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem_Ico_of_abs_lt habs) zero_mem_Ico_half).1 ?_
  have h21 : Fin.succAbove (2 : Fin (2 + 1)) 1 = 1 := rfl
  simp [Fin.sum_univ_succ, h21]

/-! ### The angle class -/

/-- The *angle class* $`[f] \in H^1(X; \mathbb{R})` of a map {lean}`f : X → AddCircle p`: the
Alexander–Spanier class of the angle cocycle {lean}`TauCeti.AlexanderSpanier.angleCochain f`. -/
def angleClass (f : C(X, AddCircle p)) : cohomology R X ℝ 1 :=
  ((cochainComplex R X ℝ).homologyπ 1).hom ((cochainComplex R X ℝ).moduleCatCyclesMk
    (cochainClass R X ℝ 1 (angleCochain f)) 2 (by simp)
    (cochainComplex_d_cochainClass_angleCochain R f))

/-- The angle class is the class of the angle cocycle. -/
theorem angleClass_def (f : C(X, AddCircle p)) :
    angleClass R f = ((cochainComplex R X ℝ).homologyπ 1).hom
      ((cochainComplex R X ℝ).moduleCatCyclesMk (cochainClass R X ℝ 1 (angleCochain f)) 2
        (by simp) (cochainComplex_d_cochainClass_angleCochain R f)) :=
  (rfl)

/-- *Naturality* of the angle class: the pullback of $`[f]` along a continuous map {lean}`g` is the
angle class of $`f \circ g`. -/
@[simp]
theorem cohomologyMap_angleClass {Y : Type u} [TopologicalSpace Y] (g : C(Y, X))
    (f : C(X, AddCircle p)) :
    (cohomologyMap R ℝ g 1).hom (angleClass R f) = angleClass R (f.comp g) := by
  simp only [angleClass_def, cohomologyMap, homologyMap_homologyπ_moduleCatCyclesMk,
    cochainComplexMap_f_cochainClass, angleCochain_comp]

/-- The angle class is additive: $`[f + g] = [f] + [g]`. -/
@[simp]
theorem angleClass_add (f g : C(X, AddCircle p)) :
    angleClass R (f + g) = angleClass R f + angleClass R g := by
  simp only [angleClass_def, ← map_add]
  congr 1
  apply (cochainComplex R X ℝ).moduleCat_iCycles_injective
  rw [map_add, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
    ← map_add, cochainClass_eq_cochainClass_iff, isLocallyZero_iff]
  intro x
  have hε : (0 : ℝ) < p / 4 := by linarith [hp.out]
  obtain ⟨U, hU, hfU⟩ := exists_mem_nhds_abs_angleCochain_lt f x hε (by linarith [hp.out])
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_abs_angleCochain_lt g x hε (by linarith [hp.out])
  refine ⟨U ∩ V, inter_mem hU hV, fun y hy ↦ ?_⟩
  have hf := hfU y fun i ↦ (hy i).1
  have hg := hgV y fun i ↦ (hy i).2
  rw [Pi.sub_apply, Pi.add_apply, sub_eq_zero]
  refine angleCochain_eq_of_abs_lt _ ((abs_add_le _ _).trans_lt (by linarith)) ?_
  simp only [AddCircle.coe_add, coe_angleCochain, add_apply]
  abel

/-- If the angle cochain of {lean}`f` agrees, up to a locally zero cochain, with the coboundary
$`(x_0, x_1) \mapsto \psi(x_1) - \psi(x_0)` of a function $`\psi : X \to \mathbb{R}`, then {lean}`f`
has a continuous lift to $`\mathbb{R}`. -/
private lemma exists_lift_of_isLocallyZero (f : C(X, AddCircle p)) (ψ : X → ℝ)
    (h : IsLocallyZero ((fun y : Fin 2 → X ↦ ψ (y 1) - ψ (y 0)) - angleCochain f)) :
    ∃ g : C(X, ℝ), ∀ x, (g x : AddCircle p) = f x := by
  have key (x : X) : ∀ᶠ z in 𝓝 x,
      ψ z = ψ x + (AddCircle.equivIco p (-(p / 2)) (f z - f x) : ℝ) := by
    obtain ⟨V, hV, hψV⟩ := isLocallyZero_iff.1 h x
    filter_upwards [hV] with z hz
    have h := hψV ![x, z] fun i ↦ by fin_cases i <;> simp [mem_of_mem_nhds hV, hz]
    simp only [Pi.sub_apply, angleCochain, Matrix.cons_val_one, Matrix.cons_val_zero,
      sub_eq_zero] at h
    linarith
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_const.add (continuousAt_equivIco_neg_half_sub f x)).congr
      (by filter_upwards [key x] with z hz using hz.symm)
  have hlc : IsLocallyConstant fun z ↦ (ψ z : AddCircle p) - f z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [key x] with z hz
    rw [hz, AddCircle.coe_add, AddCircle.coe_equivIco]
    abel
  refine ⟨⟨fun z ↦ ψ z - AddCircle.equivIco p 0 ((ψ z : AddCircle p) - f z),
    hψc.sub (hlc.comp _).continuous⟩, fun z ↦ ?_⟩
  simp

/-- The angle cochain of a map with a continuous lift {lean}`g` to $`\mathbb{R}` agrees, up to a
locally zero cochain, with the coboundary $`(x_0, x_1) \mapsto g(x_1) - g(x_0)` of the lift. -/
private lemma isLocallyZero_sub_angleCochain (f : C(X, AddCircle p)) (g : C(X, ℝ))
    (hg : ∀ x, (g x : AddCircle p) = f x) :
    IsLocallyZero ((fun y : Fin 2 → X ↦ g (y 1) - g (y 0)) - angleCochain f) := by
  rw [isLocallyZero_iff]
  intro x
  have hε : (0 : ℝ) < p / 4 := by linarith [hp.out]
  refine ⟨g ⁻¹' Metric.ball (g x) (p / 4),
    g.continuous.continuousAt (Metric.ball_mem_nhds _ hε), fun y hy ↦ ?_⟩
  have h₀ : |g (y 0) - g x| < p / 4 := by simpa [Real.dist_eq] using hy 0
  have h₁ : |g (y 1) - g x| < p / 4 := by simpa [Real.dist_eq] using hy 1
  have habs : |g (y 1) - g (y 0)| < p / 2 := by
    calc |g (y 1) - g (y 0)| = |(g (y 1) - g x) - (g (y 0) - g x)| := by ring_nf
      _ ≤ |g (y 1) - g x| + |g (y 0) - g x| := abs_sub _ _
      _ < p / 2 := by linarith
  rw [Pi.sub_apply, angleCochain_eq_of_abs_lt f habs (by rw [AddCircle.coe_sub, hg, hg]),
    sub_self]

/-- The coboundary of the $`0`-cochain class of $`\psi : X \to \mathbb{R}` is the angle cocycle of
{lean}`f`, as a cycle, exactly when $`(x_0, x_1) \mapsto \psi(x_1) - \psi(x_0)` agrees with the
angle cochain of {lean}`f` up to a locally zero cochain. -/
private lemma toCycles_eq_angleCocycle_iff (f : C(X, AddCircle p)) (ψ : X → ℝ) :
    ((cochainComplex R X ℝ).toCycles 0 1).hom (cochainClass R X ℝ 0 fun y ↦ ψ (y 0)) =
        (cochainComplex R X ℝ).moduleCatCyclesMk (cochainClass R X ℝ 1 (angleCochain f)) 2
          (by simp) (cochainComplex_d_cochainClass_angleCochain R f) ↔
      IsLocallyZero ((fun y : Fin 2 → X ↦ ψ (y 1) - ψ (y 0)) - angleCochain f) := by
  rw [← ((cochainComplex R X ℝ).moduleCat_iCycles_injective 1).eq_iff,
    moduleCat_iCycles_toCycles_apply, iCycles_moduleCatCyclesMk,
    cochainComplex_d_zero_cochainClass, cochainClass_eq_cochainClass_iff]

/-- *The angle class detects lifts.* The angle class of {lean}`f : X → AddCircle p` vanishes exactly
when {lean}`f` lifts along {lean}`ℝ → AddCircle p` to a continuous map $`X \to \mathbb{R}`. -/
theorem angleClass_eq_zero_iff (f : C(X, AddCircle p)) :
    angleClass R f = 0 ↔ ∃ g : C(X, ℝ), ∀ x, (g x : AddCircle p) = f x := by
  rw [angleClass_def, moduleCat_homologyπ_eq_zero_iff _ (m := 0) (by simp)]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ψ', rfl⟩ := cochainClass_surjective (R := R) 0 c
    obtain ⟨ψ, rfl⟩ : ∃ ψ : X → ℝ, ψ' = fun y ↦ ψ (y 0) := ⟨fun x ↦ ψ' fun _ ↦ x,
      funext fun y ↦ congrArg ψ' (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])⟩
    exact exists_lift_of_isLocallyZero f ψ ((toCycles_eq_angleCocycle_iff R f ψ).1 hc)
  · rintro ⟨g, hg⟩
    exact ⟨_, (toCycles_eq_angleCocycle_iff R f g).2 (isLocallyZero_sub_angleCochain f g hg)⟩

/-- The constant map to $`0` has angle class zero. -/
@[simp]
theorem angleClass_zero : angleClass R (0 : C(X, AddCircle p)) = 0 :=
  (angleClass_eq_zero_iff R 0).2 ⟨0, fun _ ↦ by simp⟩

/-- The angle class of $`-f` is $`-[f]`. -/
@[simp]
theorem angleClass_neg (f : C(X, AddCircle p)) : angleClass R (-f) = -angleClass R f :=
  eq_neg_of_add_eq_zero_left (by rw [← angleClass_add, neg_add_cancel, angleClass_zero])

/-- The angle class is subtractive: $`[f - g] = [f] - [g]`. -/
@[simp]
theorem angleClass_sub (f g : C(X, AddCircle p)) :
    angleClass R (f - g) = angleClass R f - angleClass R g := by
  rw [sub_eq_add_neg, angleClass_add, angleClass_neg, sub_eq_add_neg]

/-! ### The circle -/

/-- *The angle class of the circle is nonzero*: the identity of {lean}`AddCircle p` has nonzero
angle class. -/
theorem angleClass_id_ne_zero : angleClass R (ContinuousMap.id (AddCircle p)) ≠ 0 := by
  rw [Ne, angleClass_eq_zero_iff]
  rintro ⟨g, hg⟩
  have h := AddCircle.windingNumber_eq_div (AddCircle.zsmulLoop p 0 1)
    (g.comp (AddCircle.zsmulLoop p 0 1).toContinuousMap) (funext fun t ↦ hg _)
  simp [AddCircle.windingNumber_zsmulLoop] at h

/-- *A map to the circle with a continuous section has nonzero angle class.* If
$`f : X \to \mathbb{R} / p\mathbb{Z}` has a continuous right inverse {lean}`s`, for instance when
{lean}`f` is a retraction of {name}`X` onto an embedded circle, then $`[f] \ne 0` in
$`H^1(X; \mathbb{R})`: pulling $`[f]` back along {lean}`s` gives the nonzero class of the identity
of the circle. -/
theorem angleClass_ne_zero_of_comp_eq_id {X : Type} [TopologicalSpace X] {f : C(X, AddCircle p)}
    {s : C(AddCircle p, X)} (h : f.comp s = ContinuousMap.id (AddCircle p)) :
    angleClass R f ≠ 0 := fun hf ↦ angleClass_id_ne_zero R <| by
  rw [← h, ← cohomologyMap_angleClass, hf, map_zero]

/-- *The first Alexander–Spanier cohomology of the circle is nonzero*:
$`H^1(\mathbb{R} / p\mathbb{Z}; \mathbb{R}) \ne 0`. -/
theorem nontrivial_cohomology_one_addCircle : Nontrivial (cohomology R (AddCircle p) ℝ 1) :=
  ⟨⟨_, 0, angleClass_id_ne_zero R⟩⟩

/-- *The circle has cup length at least one.* -/
theorem one_le_cupLength_addCircle (R : Type w) [CommRing R] [Algebra R ℝ] :
    1 ≤ cupLength R (AddCircle p) ℝ :=
  one_le_cupLength_of_ne_zero one_ne_zero (angleClass_id_ne_zero R)

/-- The closed arc $`[0, p/2]` of the circle. -/
private abbrev lowerArc (p : ℝ) : Set (AddCircle p) :=
  range fun x : Icc 0 (p / 2) ↦ ((x : ℝ) : AddCircle p)

/-- The closed arc $`[p/2, p]` of the circle. -/
private abbrev upperArc (p : ℝ) : Set (AddCircle p) :=
  range fun x : Icc (p / 2) p ↦ ((x : ℝ) : AddCircle p)

/-- The two arcs cover the circle: every point has a representative in $`[0, p)`. -/
private theorem upperArc_union_lowerArc : upperArc p ∪ lowerArc p = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 p, (t : AddCircle p) = y :=
    ⟨_, by simpa using (AddCircle.equivIco p 0 y).property, AddCircle.coe_equivIco⟩
  rcases le_total t (p / 2) with h | h
  · exact Or.inr ⟨⟨t, ht.1, h⟩, rfl⟩
  · exact Or.inl ⟨⟨t, h, ht.2.le⟩, rfl⟩

/-- *The circle has cup length at most one*, with coefficients in any algebra {lean}`Λ`: it is the
union of the two compact contractible arcs $`[0, p/2]` and $`[p/2, p]`, so every product of two
classes of positive degree vanishes. -/
theorem cupLength_addCircle_le_one (R : Type w) [CommRing R] (Λ : Type v) [Ring Λ] [Algebra R Λ] :
    cupLength R (AddCircle p) Λ ≤ 1 := by
  have hp0 := hp.out
  have hc₀ := TauCeti.AddCircle.contractibleSpace_range_coe_Icc (p := p) (a := 0) (b := p / 2)
    (by positivity) (by linarith)
  have hc₁ := TauCeti.AddCircle.contractibleSpace_range_coe_Icc (p := p) (a := p / 2) (b := p)
    (by linarith) (by linarith)
  let K : Fin 2 → Set (AddCircle p) := ![lowerArc p, upperArc p]
  have hKX : ⋃ i, K i = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    rcases upperArc_union_lowerArc.ge (mem_univ y) with h | h
    exacts [⟨1, h⟩, ⟨0, h⟩]
  have h := cupLength_add_one_le_of_contractibleSpace (R := R) (Λ := Λ) two_ne_zero
    (K := K) (Fin.forall_fin_two.2 ⟨isCompact_range (by fun_prop), isCompact_range (by fun_prop)⟩)
    (Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩) hKX
  rw [Nat.cast_ofNat, ← one_add_one_eq_two] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h

/-- *The circle has cup length one* in real Alexander–Spanier cohomology. -/
theorem cupLength_addCircle (R : Type w) [CommRing R] [Algebra R ℝ] :
    cupLength R (AddCircle p) ℝ = 1 :=
  le_antisymm (cupLength_addCircle_le_one R ℝ) (one_le_cupLength_addCircle R)

/-! ### The cohomology of the circle -/

section Cohomology

/-- A point of the lower arc lies on the upper arc exactly when it is one of the two common
endpoints $`0` and $`p/2`. -/
private theorem coe_mem_upperArc_iff {s : ℝ} (hs : s ∈ Icc 0 (p / 2)) :
    (s : AddCircle p) ∈ upperArc p ↔ s = 0 ∨ s = p / 2 := by
  have hp0 := hp.out
  have hsIco : s ∈ Ico 0 (0 + p) := ⟨hs.1, by linarith [hs.2]⟩
  constructor
  · rintro ⟨⟨r, hr₁, hr₂⟩, hrs⟩
    simp only at hrs
    rcases hr₂.lt_or_eq with hrp | hrp
    · -- Both representatives lie in `[0, p)`, so they are equal.
      have := AddCircle.injOn_coe_Ico p 0 ⟨by linarith, by linarith⟩ hsIco hrs
      exact Or.inr (by linarith [hs.2])
    · -- The endpoint `p` of the upper arc is the point `0`.
      rw [hrp, AddCircle.coe_period, ← AddCircle.coe_zero] at hrs
      exact Or.inl (AddCircle.injOn_coe_Ico p 0 ⟨le_rfl, by linarith⟩ hsIco hrs).symm
  · rintro (rfl | rfl)
    · exact ⟨⟨p, by linarith, le_rfl⟩, by simp [AddCircle.coe_period]⟩
    · exact ⟨⟨p / 2, le_rfl, by linarith⟩, rfl⟩

variable (p) in
/-- The lower arc is a copy of the unit interval, through $`t \mapsto p t / 2`. -/
private def lowerArcHomeomorph : I ≃ₜ lowerArc p :=
  (iccHomeoI 0 (p / 2) (half_pos hp.out)).symm.trans
    (TauCeti.AddCircle.isClosedEmbedding_coe_comp_subtypeVal_Icc
      (by linarith [hp.out])).isEmbedding.toHomeomorph

private theorem coe_lowerArcHomeomorph (t : I) :
    (lowerArcHomeomorph p t : AddCircle p) = ((p / 2 * t : ℝ) : AddCircle p) := by
  simp [lowerArcHomeomorph]

/-- A point of the lower arc lies on the upper arc exactly when it corresponds to an endpoint of the
unit interval. -/
private theorem coe_lowerArcHomeomorph_mem_upperArc_iff (t : I) :
    (lowerArcHomeomorph p t : AddCircle p) ∈ upperArc p ↔ t = 0 ∨ t = 1 := by
  have h2 : p / 2 ≠ 0 := (half_pos hp.out).ne'
  rw [coe_lowerArcHomeomorph, coe_mem_upperArc_iff
    ⟨mul_nonneg (half_pos hp.out).le t.property.1,
      mul_le_of_le_one_right (half_pos hp.out).le t.property.2⟩]
  simp [h2]

/-- The lower arc relative to its endpoints is the cylinder $`pt \times I` over a point relative to
its ends: the relative cohomology of the two pairs agrees, through the homeomorphism
{name}`lowerArcHomeomorph`. -/
private def lowerArcPairIso (R : Type w) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    relativeCohomology R M (lowerArc p ↓∩ upperArc p) n ≅
      relativeCohomology R M (univ ×ˢ {0, 1} : Set (Unit × I)) n :=
  have : CompactSpace (lowerArc p) := isCompact_iff_compactSpace.1 (isCompact_range (by fun_prop))
  let e : Unit × I ≃ₜ lowerArc p := (Homeomorph.punitProd I).trans (lowerArcHomeomorph p)
  relativeCohomologyIsoOfHomotopicWith R M (isClosed_univ.prod (by simp))
    ((isCompact_range (by fun_prop)).isClosed.preimage continuous_subtypeVal)
    (f := e.toContinuousMap) (g := e.symm.toContinuousMap)
    (fun x hx ↦ (coe_lowerArcHomeomorph_mem_upperArc_iff x.2).2 (by simpa using hx.2))
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [Homeomorph.coe_toContinuousMap, e.symm_apply_apply]
      simpa using (coe_lowerArcHomeomorph_mem_upperArc_iff y.2).1 hx)
    (by rw [e.symm_comp_toContinuousMap]; exact .refl _ (mapsTo_id _))
    (by rw [e.toContinuousMap_comp_symm]; exact .refl _ (mapsTo_id _)) n

/-- The cohomology of the circle in degree $`j + 1` is the cohomology of a point in degree
{lean}`j`. The map $`H^{j+1}(S^1, A) \to H^{j+1}(S^1)` from the pair of the circle and its
contractible upper arc $`A` is bijective; excision replaces this pair by the lower arc relative to
its endpoints, which is the cylinder over a point relative to its ends; and the suspension
isomorphism of the cylinder takes its cohomology down one degree. -/
private def cohomologySuccAddCircleEquiv (R : Type w) [CommRing R] (Λ : Type v) [Ring Λ]
    [Algebra R Λ] (j : ℕ) :
    cohomology R (AddCircle p) Λ (j + 1) ≃ₗ[R] cohomology R Unit Λ j :=
  have hp0 := hp.out
  have : CompactSpace (upperArc p) := isCompact_iff_compactSpace.1 (isCompact_range (by fun_prop))
  have := TauCeti.AddCircle.contractibleSpace_range_coe_Icc (p := p) (a := p / 2) (b := p)
    (by linarith) (by linarith)
  have hA : IsClosed (upperArc p) := (isCompact_range (by fun_prop)).isClosed
  have hB : IsClosed (lowerArc p) := (isCompact_range (by fun_prop)).isClosed
  (LinearEquiv.ofBijective _
      (relativeCohomologyMap_bijective_of_contractibleSpace R Λ (upperArc p)
        j.succ_ne_zero)).symm ≪≫ₗ
    (excisionIsoOfIsClosed R Λ ((isCompact_range (by fun_prop)).inter_right hB) hA hB
      upperArc_union_lowerArc (j + 1)).toLinearEquiv ≪≫ₗ
    (lowerArcPairIso R Λ (j + 1)).toLinearEquiv ≪≫ₗ
    (cylinderSuspensionEquiv R Λ Unit j).symm

/-- *The circle has no cohomology above degree one*: $`H^n(\mathbb{R} / p\mathbb{Z}; \Lambda) = 0`
for $`n \ge 2`. -/
theorem subsingleton_cohomology_addCircle (R : Type w) [CommRing R] (Λ : Type v) [Ring Λ]
    [Algebra R Λ] {n : ℕ} (hn : 2 ≤ n) : Subsingleton (cohomology R (AddCircle p) Λ n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have := subsingleton_cohomology (R := R) (M := Λ) (X := Unit) (n := j) (by omega)
  exact (cohomologySuccAddCircleEquiv R Λ j).toEquiv.subsingleton

/-- *The first cohomology of the circle* is isomorphic to the coefficients:
$`H^1(\mathbb{R} / p\mathbb{Z}; \Lambda) \cong \Lambda` as {lean}`R`-modules. -/
theorem nonempty_linearEquiv_cohomology_one_addCircle (R : Type w) [CommRing R] (Λ : Type v)
    [Ring Λ] [Algebra R Λ] : Nonempty (Λ ≃ₗ[R] cohomology R (AddCircle p) Λ 1) :=
  ⟨(cohomologyZeroEquivOfConnectedSpace R Unit Λ).trans
    (cohomologySuccAddCircleEquiv R Λ 0).symm⟩

omit hp in
/-- *The circle is connected*, so its cohomology in degree zero is one-dimensional. -/
theorem finrank_cohomology_zero_addCircle (R : Type w) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (cohomology R (AddCircle p) R 0) = 1 := by
  rw [← (cohomologyZeroEquivOfConnectedSpace R (AddCircle p) R).finrank_eq,
    Module.finrank_self]

/-- *The first cohomology of the circle is one-dimensional.* -/
theorem finrank_cohomology_one_addCircle (R : Type w) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (cohomology R (AddCircle p) R 1) = 1 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_one_addCircle (p := p) R R
  rw [← e.finrank_eq, Module.finrank_self]

/-- *The angle class spans the first real cohomology of the circle*: every class of
$`H^1(\mathbb{R} / p\mathbb{Z}; \mathbb{R})` is a real multiple of the angle class of the identity,
which is nonzero. -/
theorem span_angleClass_id_eq_top :
    Submodule.span ℝ {angleClass ℝ (ContinuousMap.id (AddCircle p))} = ⊤ :=
  (finrank_eq_one_iff_of_ne_zero _ (angleClass_id_ne_zero ℝ)).1
    (finrank_cohomology_one_addCircle ℝ)

/-! ### The cylinder over the circle relative to its ends -/

/-- The cylinder $`S^1 \times [0, 1]` over the circle relative to its ends $`S^1 \times \{0, 1\}`
has one-dimensional relative cohomology in degree one, the suspension of $`H^0(S^1)`. -/
theorem finrank_relativeCohomology_one_addCircle_prod (R : Type w) [CommRing R]
    [StrongRankCondition R] :
    Module.finrank R (relativeCohomology R R (univ ×ˢ {0, 1} : Set (AddCircle p × I)) 1) = 1 := by
  rw [← (cylinderSuspensionEquiv R R (AddCircle p) 0).finrank_eq,
    finrank_cohomology_zero_addCircle]

/-- The cylinder $`S^1 \times [0, 1]` over the circle relative to its ends $`S^1 \times \{0, 1\}`
has one-dimensional relative cohomology in degree two, the suspension of $`H^1(S^1)`. -/
theorem finrank_relativeCohomology_two_addCircle_prod (R : Type w) [CommRing R]
    [StrongRankCondition R] :
    Module.finrank R (relativeCohomology R R (univ ×ˢ {0, 1} : Set (AddCircle p × I)) 2) = 1 := by
  rw [← (cylinderSuspensionEquiv R R (AddCircle p) 1).finrank_eq,
    finrank_cohomology_one_addCircle]

/-- The cylinder $`S^1 \times [0, 1]` over the circle relative to its ends $`S^1 \times \{0, 1\}`
has no relative cohomology above degree two. -/
theorem subsingleton_relativeCohomology_addCircle_prod (R : Type w) [CommRing R] (Λ : Type v)
    [Ring Λ] [Algebra R Λ] {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (relativeCohomology R Λ (univ ×ˢ {0, 1} : Set (AddCircle p × I)) n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have := subsingleton_cohomology_addCircle (p := p) R Λ (n := j) (by omega)
  exact (cylinderSuspensionEquiv R Λ (AddCircle p) j).symm.toEquiv.subsingleton

end Cohomology

end TauCeti.AlexanderSpanier
