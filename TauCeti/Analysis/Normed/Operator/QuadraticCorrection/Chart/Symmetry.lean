/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts of a Lyapunov–Schmidt reduction: symmetry laws

A chart of a Lyapunov–Schmidt reduction sees the configurations $`\Psi p y` with $`p \in U`, $`y` in
the range of $`Q(p)` of norm at most $`r`, and $`y` solving the complementary equation
$`e(p) + D(p, y) + N(p, y) = 0` and the obstruction equation $`\Phi p y = 0`
({name}`TauCeti.chartSolutions`). In the uniqueness ball these are the configurations
$`\Psi(p, x(p))` at the zeros of the reduced section $`F(p) = \Phi(p, x(p))`, where $`x(p)` is the
correction constructed at $`p` ({name}`TauCeti.chartSolutions_eq_image`). This file records how the
solutions seen by a chart behave when its data have a symmetry, which is what is needed to assemble
the oriented count of a gluing construction from charts without omitting a solution or counting one
twice. The refinement laws, in the parameter set and the radius, are in
{module}`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Basic`.

A _symmetry_ of the chart moves the parameters by a map $`g : P \to P`, the corrections at $`p` by a
map $`A(p)` that does not increase norms and carries the range of $`Q(p)` into that of $`Q(g(p))`,
and the configurations by a map $`h : Z \to Z`, so that $`\Psi(g(p), A(p, y)) = h(\Psi(p, y))`, and
it carries solutions of the complementary and the obstruction equations at $`p` to solutions at
$`g(p)`. The intended examples are translations and rotations of the plane acting on the divisors of
plane vortices, and gauge transformations acting on a slice. The laws that do not mention
{name}`TauCeti.chartSolutions` are in the namespace TauCeti.ChartSymmetry.

* The symmetry carries the solutions seen over $`U` to solutions seen over any set containing
  $`g '' U` ({forward}`TauCeti.image_chartSolutions_subset`). No uniqueness is needed for this.
* In the uniqueness ball it commutes with the corrections: if $`x(p)` is the correction at every
  $`p \in U`, then $`x(g(p)) = A(p, x(p))` whenever $`p` and $`g(p)` lie in $`U`
  ({forward}`TauCeti.ChartSymmetry.apply_apply_eq_apply_apply_of_add_add_eq_zero`). If moreover
  $`\Phi(g(p), A(p, y)) = T(p, \Phi(p, y))`, the reduced section is equivariant,
  $`F(g(p)) = T(p, F(p))`
  ({forward}`TauCeti.ChartSymmetry.apply_apply_eq_apply_apply_of_forall_apply_apply_eq`). A zero
  $`p` of $`F` in $`U` with $`g p \in U` is mapped to a zero of $`F` in $`U`
  ({forward}`TauCeti.ChartSymmetry.apply_mem_preimage_zero_inter`), so if $`g` maps $`U` into itself
  it maps the zeros of $`F` in $`U` to zeros of $`F` in $`U`
  ({forward}`TauCeti.ChartSymmetry.mapsTo_preimage_zero_inter`).
* *The stabilizer law.* If $`g` fixes a parameter $`p \in U`, then $`A(p)` fixes the correction at
  $`p` ({forward}`TauCeti.ChartSymmetry.apply_eq_self_of_apply_eq_of_add_add_eq_zero`).
* *The gauge law.* If the symmetry acts trivially on configurations, $`h = \operatorname{id}`, as a
  gauge transformation does on gauge equivalence classes, carries zeros of the obstruction map to
  zeros, and the chart parametrizes its solutions injectively, then $`g` fixes every zero $`p` of
  the reduced section in $`U` with $`g p \in U`
  ({forward}`TauCeti.ChartSymmetry.apply_eq_self_of_injOn_of_add_add_eq_zero`).

For a group $`\Gamma` acting on the parameters and on the configurations, with symmetries
$`A \gamma` for every $`\gamma`, and a $`\Gamma`-invariant parameter set $`U`, the solutions seen by
the chart form a $`\Gamma`-invariant set ({forward}`TauCeti.smul_chartSolutions`), the correction at
$`p` is fixed by the maps $`A \gamma p` of the stabilizer of $`p`
({forward}`TauCeti.ChartSymmetry.apply_eq_self_of_mem_stabilizer`), and the reduced section is
equivariant ({forward}`TauCeti.ChartSymmetry.apply_apply_eq_apply_apply_of_forall_apply_apply_eq`
with $`g := (\gamma \bullet \cdot)`).

## Main results

* {forward}`TauCeti.image_chartSolutions_subset`: a symmetry of a chart carries its solutions to
  solutions.
* {forward}`TauCeti.ChartSymmetry.apply_apply_eq_apply_apply_of_add_add_eq_zero`: the corrections
  are equivariant.
* {forward}`TauCeti.ChartSymmetry.apply_eq_self_of_apply_eq_of_add_add_eq_zero`,
  {forward}`TauCeti.ChartSymmetry.apply_eq_self_of_mem_stabilizer`: the stabilizer of a parameter
  fixes its correction.
* {forward}`TauCeti.ChartSymmetry.apply_eq_self_of_injOn_of_add_add_eq_zero`: a symmetry acting
  trivially on the configurations of an injective chart fixes the zeros of its reduced section.
* {forward}`TauCeti.smul_chartSolutions`: the solutions seen by a chart with a group of symmetries
  form an invariant set.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Metric Set
open scoped NNReal Pointwise

namespace TauCeti

variable {P Z X V : Type*} {Y G : P → Type*} [∀ p, FunLike (G p) (Y p) X] [Zero V]

/-! ### Symmetries of a chart -/

section SymmetryImage

variable [Norm X] [∀ p, Add (Y p)] [∀ p, Zero (Y p)] {Q : ∀ p, G p} {D N : ∀ p, X → Y p}
  {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U U' : Set P} {r : ℝ} {g : P → P}
  {A : P → X → X} {h : Z → Z}
  (hAQ : ∀ p, MapsTo (A p) (range (Q p)) (range (Q (g p)))) (hA : ∀ p y, ‖A p y‖ ≤ ‖y‖)
  (hS : ∀ p y, e p + D p y + N p y = 0 → e (g p) + D (g p) (A p y) + N (g p) (A p y) = 0)

include hAQ hA hS in
/-- *A symmetry of a chart carries its solutions to solutions.* Let {lean}`g` move the parameters,
$`A(p)` the corrections at $`p` and {lean}`h` the configurations, with
$`\Psi(g(p), A(p, y)) = h(\Psi(p, y))`, such that $`A(p)` does not increase norms, carries the range
of $`Q(p)` into that of $`Q(g(p))`, and carries solutions of the complementary and the obstruction
equations at $`p` to solutions at $`g(p)`. If {lean}`g` maps {lean}`U` into {lean}`U'`, then
{lean}`h` maps the solutions seen over {lean}`U` to solutions seen over {lean}`U'`. -/
theorem image_chartSolutions_subset (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0)
    (hΨ : ∀ p y, Ψ (g p) (A p y) = h (Ψ p y)) (hg : MapsTo g U U') :
    h '' chartSolutions Q D N e Φ Ψ U r ⊆ chartSolutions Q D N e Φ Ψ U' r := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, y, hyQ, hyr, hye, hΦy, rfl⟩ := mem_chartSolutions.1 hz
  exact mem_chartSolutions.2
    ⟨g p, hg hp, A p y, hAQ p hyQ, (hA p y).trans hyr, hS p y hye, hΦ p y hΦy, hΨ p y⟩

end SymmetryImage

section GroupImage

variable {Γ : Type*} [Group Γ] [MulAction Γ P] [MulAction Γ Z] [Norm X] [∀ p, Add (Y p)]
  [∀ p, Zero (Y p)] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V}
  {Ψ : P → X → Z} {U : Set P} {r : ℝ} {A : Γ → P → X → X}
  (hAQ : ∀ γ p, MapsTo (A γ p) (range (Q p)) (range (Q (γ • p))))
  (hA : ∀ γ p y, ‖A γ p y‖ ≤ ‖y‖)
  (hS : ∀ γ p y, e p + D p y + N p y = 0 →
    e (γ • p) + D (γ • p) (A γ p y) + N (γ • p) (A γ p y) = 0)
  (hU : ∀ γ : Γ, MapsTo (γ • ·) U U)

include hAQ hA hS hU in
/-- *The solutions seen by a chart with a group of symmetries form an invariant set.* Let a group
{lean}`Γ` act on the parameters and on the configurations, and let every {lean}`γ` give a symmetry
of the chart, $`\Psi (\gamma \cdot p) (A \gamma p y) = \gamma \cdot \Psi p y`, with $`A \gamma p` as
in {name}`TauCeti.image_chartSolutions_subset`. If {lean}`U` is {lean}`Γ`-invariant, so is the set
of solutions seen over {lean}`U`. -/
theorem smul_chartSolutions (hΦ : ∀ γ p y, Φ p y = 0 → Φ (γ • p) (A γ p y) = 0)
    (hΨ : ∀ γ p y, Ψ (γ • p) (A γ p y) = γ • Ψ p y) (γ : Γ) :
    γ • chartSolutions Q D N e Φ Ψ U r = chartSolutions Q D N e Φ Ψ U r := by
  have hsub : ∀ γ : Γ, γ • chartSolutions Q D N e Φ Ψ U r ⊆ chartSolutions Q D N e Φ Ψ U r :=
    fun γ ↦ by
      rw [← image_smul]
      exact image_chartSolutions_subset (hAQ γ) (hA γ) (hS γ) (hΦ γ) (hΨ γ) (hU γ)
  exact (hsub γ).antisymm (subset_smul_set_iff.2 (hsub γ⁻¹))

end GroupImage

namespace ChartSymmetry

section Symmetry

variable [NormedAddCommGroup X] [∀ p, SeminormedAddCommGroup (Y p)]
  [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p}
  {Φ : P → X → V} {Ψ : P → X → Z} {U U' : Set P} {r : ℝ} {g : P → P} {A : P → X → X}
  {h : Z → Z}
  (hAQ : ∀ p, MapsTo (A p) (range (Q p)) (range (Q (g p)))) (hA : ∀ p y, ‖A p y‖ ≤ ‖y‖)
  (hS : ∀ p y, e p + D p y + N p y = 0 → e (g p) + D (g p) (A p y) + N (g p) (A p y) = 0)

variable {C L : ℝ≥0} {δ : ℝ}
  (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
  {x : P → X} (hrδ : r ≤ δ) (hr : C * L * r < 1)
  (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *The corrections are equivariant.* In the uniqueness ball, $`C L r < 1`, let {lean}`x p` be the
correction at every $`p \in U`. If a symmetry of the chart maps $`p \in U` to {lean}`g p ∈ U`, then
{lean}`x (g p) = A p (x p)`: the image of the correction at {lean}`p` is a solution at {lean}`g p`
in the uniqueness ball, so it is the correction there. -/
theorem apply_apply_eq_apply_apply_of_add_add_eq_zero {p : P} (hp : p ∈ U) (hgp : g p ∈ U) :
    x (g p) = A p (x p) := by
  obtain ⟨hxQ, hxr, hxe⟩ := hx p hp
  obtain ⟨hgQ, hgr, hge⟩ := hx (g p) hgp
  exact eq_of_add_add_eq_zero (hDQ (g p)) (hQ (g p)) (hN (g p)) hrδ hr hgr ((hA p _).trans hxr)
    hgQ hge (hAQ p hxQ) (hS p _ hxe)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *The stabilizer law.* In the uniqueness ball, if a symmetry of the chart fixes a parameter
$`p \in U`, then {lean}`A p` fixes the correction at {lean}`p`. -/
theorem apply_eq_self_of_apply_eq_of_add_add_eq_zero {p : P} (hp : p ∈ U) (hgp : g p = p) :
    A p (x p) = x p := by
  have h := apply_apply_eq_apply_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp
    (by rwa [hgp])
  rw [hgp] at h
  exact h.symm

omit [Zero V] in
include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *The reduced section is equivariant.* In the uniqueness ball, let {lean}`F` agree on {lean}`U`
with the reduced section {lean}`fun p ↦ Φ p (x p)`. If $`\Phi(g(p), A(p, y)) = T(p, \Phi(p, y))` and
a symmetry of the chart maps $`p \in U` to {lean}`g p ∈ U`, then {lean}`F (g p) = T p (F p)`. -/
theorem apply_apply_eq_apply_apply_of_forall_apply_apply_eq {T : P → V → V} {F : P → V}
    (hΦT : ∀ p y, Φ (g p) (A p y) = T p (Φ p y)) (hF : ∀ p ∈ U, F p = Φ p (x p)) {p : P}
    (hp : p ∈ U) (hgp : g p ∈ U) : F (g p) = T p (F p) := by
  rw [hF _ hgp, apply_apply_eq_apply_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp hgp,
    hΦT, hF p hp]

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *A symmetry maps a zero of the reduced section to a zero.* In the uniqueness ball, let {lean}`F`
agree on {lean}`U` with the reduced section. If a symmetry of the chart carries zeros of the
obstruction map at {lean}`p` to zeros at {lean}`g p`, then it maps a zero {lean}`p` of {lean}`F` in
{lean}`U` with {lean}`g p ∈ U` to a zero of {lean}`F` in {lean}`U`. -/
theorem apply_mem_preimage_zero_inter {F : P → V}
    (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0) (hF : ∀ p ∈ U, F p = Φ p (x p)) {p : P}
    (hp : p ∈ F ⁻¹' {0} ∩ U) (hgp : g p ∈ U) : g p ∈ F ⁻¹' {0} ∩ U := by
  refine ⟨?_, hgp⟩
  rw [mem_preimage, mem_singleton_iff, hF _ hgp,
    apply_apply_eq_apply_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp.2 hgp]
  exact hΦ p _ ((hF p hp.2).symm.trans hp.1)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *A symmetry maps zeros of the reduced section to zeros.* In the uniqueness ball, let {lean}`F`
agree on {lean}`U` with the reduced section. If a symmetry of the chart maps {lean}`U` into itself
and carries zeros of the obstruction map at $`p` to zeros at $`g(p)`, it maps the zeros of {lean}`F`
in {lean}`U` to zeros of {lean}`F` in {lean}`U`. -/
theorem mapsTo_preimage_zero_inter {F : P → V} (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0)
    (hF : ∀ p ∈ U, F p = Φ p (x p)) (hg : MapsTo g U U) :
    MapsTo g (F ⁻¹' {0} ∩ U) (F ⁻¹' {0} ∩ U) := fun _ hp ↦
  apply_mem_preimage_zero_inter hAQ hA hS hDQ hQ hN hrδ hr hx hΦ hF hp (hg hp.2)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *The gauge law.* In the uniqueness ball, let {lean}`F` agree on {lean}`U` with the reduced
section, and let a symmetry of the chart carry zeros of the obstruction map to zeros and act
trivially on configurations, {lean}`∀ p y, Ψ (g p) (A p y) = Ψ p y`, as a gauge transformation does
on gauge equivalence classes. If the chart parametrizes its solutions injectively,
{lean}`fun p ↦ Ψ p (x p)` being injective on the zeros of {lean}`F` in {lean}`U`, then {lean}`g`
fixes every zero {lean}`p` of {lean}`F` in {lean}`U` with {lean}`g p ∈ U`. -/
theorem apply_eq_self_of_injOn_of_add_add_eq_zero {F : P → V}
    (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0) (hΨ : ∀ p y, Ψ (g p) (A p y) = Ψ p y)
    (hF : ∀ p ∈ U, F p = Φ p (x p)) (hinj : InjOn (fun p ↦ Ψ p (x p)) (F ⁻¹' {0} ∩ U)) {p : P}
    (hp : p ∈ F ⁻¹' {0} ∩ U) (hgp : g p ∈ U) : g p = p := by
  refine hinj (apply_mem_preimage_zero_inter hAQ hA hS hDQ hQ hN hrδ hr hx hΦ hF hp hgp) hp ?_
  dsimp only
  rw [apply_apply_eq_apply_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp.2 hgp, hΨ]

end Symmetry

/-! ### A group of symmetries -/

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ P] [MulAction Γ Z] [NormedAddCommGroup X]
  [∀ p, SeminormedAddCommGroup (Y p)] [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p}
  {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U : Set P} {r : ℝ}
  {A : Γ → P → X → X}
  (hAQ : ∀ γ p, MapsTo (A γ p) (range (Q p)) (range (Q (γ • p))))
  (hA : ∀ γ p y, ‖A γ p y‖ ≤ ‖y‖)
  (hS : ∀ γ p y, e p + D p y + N p y = 0 →
    e (γ • p) + D (γ • p) (A γ p y) + N (γ • p) (A γ p y) = 0)

variable {C L : ℝ≥0} {δ : ℝ}
  (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
  {x : P → X} (hrδ : r ≤ δ) (hr : C * L * r < 1)
  (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- *The stabilizer of a parameter fixes its correction.* In the uniqueness ball, with a group
{lean}`Γ` of symmetries of the chart, every {lean}`γ` in the stabilizer of $`p \in U` fixes the
correction at {lean}`p`: {lean}`A γ p (x p) = x p`. -/
theorem apply_eq_self_of_mem_stabilizer {p : P} (hp : p ∈ U) {γ : Γ}
    (hγ : γ ∈ MulAction.stabilizer Γ p) : A γ p (x p) = x p :=
  apply_eq_self_of_apply_eq_of_add_add_eq_zero (hAQ γ) (hA γ) (hS γ) hDQ hQ hN hrδ hr hx hp
    (MulAction.mem_stabilizer_iff.1 hγ)

end Group

end ChartSymmetry

end TauCeti
