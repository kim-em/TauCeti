/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.Algebra.Homology.SquareZero.Graded
public import TauCeti.RingTheory.NovikovModule.Regrade
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit homotopies of supported kernel products

Let $`\star` be the product of completed combinations given by a supported product kernel
$`n(p_1, p_2, p_0)` ({name}`TauCeti.NovikovModule.kernelProduct`), and let $`e` be a completed
combination of generators of the first input. Multiplying by $`e` on the left is the kernel map of
the one-input kernel $`p_2 \mapsto \sum_t e(t)\, n(t, p_2, \cdot)`
({name (full := TauCeti.NovikovModule.kernelProduct_eq_kernelMap_right)}`NovikovModule.kernelProduct_eq_kernelMap_right`).

In Floer theory $`e` is the unit cycle, the count of PSS planes constrained by the fundamental
cycle, and gluing such a plane into the first input of a pair of pants gives a one-parameter
family whose other end is a Floer cylinder: a continuation cylinder $`\varphi` between the two end
Hamiltonians, or the stationary cylinder, with the identity kernel, when they coincide. The
remaining codimension-one boundary points of its one-dimensional moduli spaces are breakings of
Floer cylinders at the two other ends, together with breakings at the constraint, which cancel
because the fundamental cycle is closed. Counting all boundary points gives the kernel identity

$`\sum_t e(t)\, n(t, p_2, p_0) - \varphi(p_2, p_0) = (k \delta_0 + \delta_2 k)(p_2, p_0)`

for the kernel $`k` counting rigid elements of the family. This file turns that identity into the
chain homotopy $`e \star b - \varphi(b) = \delta_0(K(b)) + K(\delta_2(b))` for every completed
combination $`b`, where $`K` is the kernel map of $`k`
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_right)}`NovikovModule.kernelProduct_sub_kernelMap_right`),
and likewise for a unit in the second input
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_left)}`NovikovModule.kernelProduct_sub_kernelMap_left`).
Both sides are infinite sums. The proofs reduce to the chain homotopy of a kernel homotopy between
one-input kernels
({name (full := TauCeti.NovikovModule.kernelMap_sub_kernelMap)}`NovikovModule.kernelMap_sub_kernelMap`).

If $`K` lowers degree by one, then on a cocycle $`b` the difference $`e \star b - \varphi(b)` is the
coboundary $`\delta_0(K(b))`
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_right)}`NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_right`).
On a common complex, with $`\varphi` the identity kernel, the class of a cocycle $`e` is therefore a
two-sided unit for the product on degree-wise cohomology ({name}`LinearMap.cohomologyProduct`)
induced by $`\star`
({forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_unit_mk)}`NovikovModule.cohomologyProduct_kernelProduct_unit_mk`,
{forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_mk_unit)}`NovikovModule.cohomologyProduct_kernelProduct_mk_unit`).
The kernel identities and potential bounds remain hypotheses: they are the geometric input from the
compactified moduli spaces.

On finite unions of torsors with invariant kernels, the product is given by a matrix $`Q` of Novikov
series relative to reference generators
({name (full := TauCeti.NovikovModule.novikovProductOfMatrix)}`NovikovModule.novikovProductOfMatrix`)
and the maps by matrices $`\Phi`, $`K`, $`D_2`, $`D_0`
({name (full := TauCeti.NovikovModule.novikovMapOfMatrix)}`NovikovModule.novikovMapOfMatrix`). The
kernel identity becomes the identity
$`\sum_i e_i Q_{ijl} - \Phi_{jl} = \sum_m K_{jm} (D_0)_{ml} + \sum_m (D_2)_{jm} K_{ml}` between
finite sums of Novikov series, where $`e_i` are the coordinates of $`e`, and it gives the same
homotopy $`e \star b - \Phi(b) = D_0(K(b)) + K(D_2(b))`
({forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_right)}`NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_right`,
and
{forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_left)}`NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_left`
for the second input).

*From count functionals in the raw grading.* The boundary count of the unit family is a functional
whose Koszul signs use the raw degrees $`\mu` of the generators, while the product is applied in the
cochain grading $`n - \mu` of {module}`TauCeti.RingTheory.NovikovModule.Regrade`, with the cochain
kernel $`m(p_1, p_2, p_0) = (-1)^{n \mu_1 p_1} t((p_1, p_2), p_0)` of a raw kernel $`t` of degree
$`-n`. The unit cycle $`e` has raw degree $`n`, cochain degree $`0`, and is closed. Glued into the
first input, the family has input $`e \otimes C_2`, of raw degree $`n + \mu_2` with tensor
differential $`(-1)^n \delta_2`. If the boundary of the readout of a kernel $`h` raising the raw
degree by one is, for this input, the readout of the glued composite
$`\sum_s e(s)\, t((s, p_2), \cdot)` minus $`(-1)^n` times the readout of $`\varphi`, then $`h` is a
homotopy for the unit identity of $`m`
({forward (full := TauCeti.NovikovModule.finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right)}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right`).
Glued into the second input, the input is $`C_1 \otimes e`, of raw degree $`\mu_1 + n` with tensor
differential $`\delta_1`; the readout of $`\varphi` enters with the sign $`(-1)^{n \mu_1 p_1}`, and
$`(-1)^{n (\mu_1 p_1 - 1)} h` is the homotopy
({forward (full := TauCeti.NovikovModule.finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left)}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left`).
In both cases the sign on $`\varphi` is the twist $`(-1)^{n \mu_1}` of the cochain kernel at the
generator in the first input: $`(-1)^{n n} = (-1)^n` when that generator is $`e`, and
$`(-1)^{n \mu_1 p_1}` when it is $`p_1`. On a common complex, with $`\varphi` the identity, the
class of $`e` is then a left and a right identity on cohomology
({forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_unit_mk_of_functionalBoundary_kernelReadout)}`NovikovModule.cohomologyProduct_kernelProduct_unit_mk_of_functionalBoundary_kernelReadout`,
{forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_mk_unit_of_functionalBoundary_kernelReadout)}`NovikovModule.cohomologyProduct_kernelProduct_mk_unit_of_functionalBoundary_kernelReadout`).

## Main results

* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_right)}`NovikovModule.kernelProduct_sub_kernelMap_right`,
  {forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_left)}`NovikovModule.kernelProduct_sub_kernelMap_left`:
  a unit kernel homotopy gives a chain homotopy between multiplication by the unit and the kernel
  map of the cylinder kernel.
* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_right)}`NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_right`,
  {forward (full := TauCeti.NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_left)}`NovikovModule.kernelProduct_sub_kernelMap_mem_coboundaries_left`:
  on cocycles the two differ by a coboundary.
* {forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_unit_mk)}`NovikovModule.cohomologyProduct_kernelProduct_unit_mk`,
  {forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_mk_unit)}`NovikovModule.cohomologyProduct_kernelProduct_mk_unit`:
  on a common complex the class of the unit is a left and a right identity for the product on
  cohomology.
* {forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_right)}`NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_right`,
  {forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_left)}`NovikovModule.novikovProductOfMatrix_sub_novikovMapOfMatrix_left`:
  the unit homotopy for matrices of Novikov series.
* {forward (full := TauCeti.NovikovModule.finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right)}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right`,
  {forward (full := TauCeti.NovikovModule.finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left)}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left`:
  the unit kernel identities of the cochain grading from functionals in the raw grading.
* {forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_unit_mk_of_functionalBoundary_kernelReadout)}`NovikovModule.cohomologyProduct_kernelProduct_unit_mk_of_functionalBoundary_kernelReadout`,
  {forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_mk_unit_of_functionalBoundary_kernelReadout)}`NovikovModule.cohomologyProduct_kernelProduct_mk_unit_of_functionalBoundary_kernelReadout`:
  the class of the unit cycle is a two-sided identity on cohomology, from such functionals.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995).
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {C Cφ Ck Cδ C₀ : ℝ}

section Homotopy

variable {n : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  {δ₀ : S₀ → S₀ → R} (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀)
  (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)

section Right

variable {φ k : S₂ → S₀ → R} (hφ : ∀ p₂ p₀, φ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₂ p₂ + Cφ)
  (hφfin : ∀ p₂, φ p₂ ∈ NovikovModule R F₀)
  (hk : ∀ p₂ p₀, k p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₂ p₂ + Ck) (hkfin : ∀ p₂, k p₂ ∈ NovikovModule R F₀)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + Cδ)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)

/-- *A unit in the first input, up to homotopy.* Let {lean}`e` be a completed combination of
generators of the first input, {lean}`φ` a kernel between the second input and the output, and
{lean}`δ₂`, {lean}`δ₀` kernels on the generators of the second input and of the output. If a kernel
{lean}`k` is a kernel homotopy,

$`\sum_t e(t)\, n(t, p_2, p_0) - \varphi(p_2, p_0) = (k \delta_0 + \delta_2 k)(p_2, p_0)`,

then its kernel map $`K` is a homotopy between multiplication by {lean}`e` and the map of {lean}`φ`:
$`e \star b - \varphi(b) = \delta_0(K(b)) + K(\delta_2(b))` for every completed combination
{lean}`b`. -/
theorem kernelProduct_sub_kernelMap_right (e : NovikovModule R F₁)
    (hunit : ∀ p₂ p₀, ∑ᶠ t, e.val t * n t p₂ p₀ - φ p₂ p₀ =
      kernelComp k δ₀ p₂ p₀ + kernelComp δ₂ k p₂ p₀)
    (b : NovikovModule R F₂) :
    kernelProduct hn hfin e b - kernelMap hφ hφfin b =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin b) +
        kernelMap hk hkfin (kernelMap hδ₂ hδ₂fin b) := by
  obtain ⟨D, hm⟩ := kernelProduct_exists_potential_le_right hn e
  rw [kernelProduct_eq_kernelMap_right hn hfin e hm (kernelProduct_finsum_mul_mem_right hn hfin e)]
  exact kernelMap_sub_kernelMap hm _ hφ hφfin hk hkfin hδ₂ hδ₂fin hδ₀ hδ₀fin hunit b

include hk hkfin in
/-- *A unit in the first input, on cocycles.* Under the kernel homotopy of
{name}`NovikovModule.kernelProduct_sub_kernelMap_right`, if the homotopy kernel {lean}`k` lowers
degree by one, then for every cocycle {lean}`b` of degree {lean}`j` the difference
$`e \star b - \varphi(b)` is a coboundary of degree {lean}`j`. -/
theorem kernelProduct_sub_kernelMap_mem_coboundaries_right {d₂ : S₂ → ℤ} {d₀ : S₀ → ℤ}
    (hkd : ∀ p₂ p₀, k p₂ p₀ ≠ 0 → d₀ p₀ = d₂ p₂ - 1) (e : NovikovModule R F₁)
    (hunit : ∀ p₂ p₀, ∑ᶠ t, e.val t * n t p₂ p₀ - φ p₂ p₀ =
      kernelComp k δ₀ p₂ p₀ + kernelComp δ₂ k p₂ p₀)
    {j : ℤ} {b : NovikovModule R F₂}
    (hb : b ∈ (kernelMap hδ₂ hδ₂fin).cocycles (gradeBy R F₂ d₂) j) :
    kernelProduct hn hfin e b - kernelMap hφ hφfin b ∈
      (kernelMap hδ₀ hδ₀fin).coboundaries (gradeBy R F₀ d₀) j := by
  rw [LinearMap.mem_cocycles_iff] at hb
  rw [kernelProduct_sub_kernelMap_right hn hfin hδ₀ hδ₀fin hφ hφfin hk hkfin hδ₂ hδ₂fin e hunit,
    hb.1, map_zero, add_zero]
  refine LinearMap.mem_coboundaries_iff.2 ⟨_, ?_, rfl⟩
  simpa only [sub_eq_add_neg] using kernelMap_mem_gradeBy hk hkfin
    (fun p₂ p₀ h => by rw [hkd p₂ p₀ h, sub_eq_add_neg]) hb.2

end Right

section Left

variable {φ k : S₁ → S₀ → R} (hφ : ∀ p₁ p₀, φ p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + Cφ)
  (hφfin : ∀ p₁, φ p₁ ∈ NovikovModule R F₀)
  (hk : ∀ p₁ p₀, k p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + Ck) (hkfin : ∀ p₁, k p₁ ∈ NovikovModule R F₀)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + Cδ)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)

/-- *A unit in the second input, up to homotopy.* Let {lean}`e` be a completed combination of
generators of the second input, {lean}`φ` a kernel between the first input and the output, and
{lean}`δ₁`, {lean}`δ₀` kernels on the generators of the first input and of the output. If a kernel
{lean}`k` is a kernel homotopy,

$`\sum_t e(t)\, n(p_1, t, p_0) - \varphi(p_1, p_0) = (k \delta_0 + \delta_1 k)(p_1, p_0)`,

then its kernel map $`K` is a homotopy between multiplication by {lean}`e` and the map of {lean}`φ`:
$`a \star e - \varphi(a) = \delta_0(K(a)) + K(\delta_1(a))` for every completed combination
{lean}`a`. -/
theorem kernelProduct_sub_kernelMap_left (e : NovikovModule R F₂)
    (hunit : ∀ p₁ p₀, ∑ᶠ t, e.val t * n p₁ t p₀ - φ p₁ p₀ =
      kernelComp k δ₀ p₁ p₀ + kernelComp δ₁ k p₁ p₀)
    (a : NovikovModule R F₁) :
    kernelProduct hn hfin a e - kernelMap hφ hφfin a =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin a) +
        kernelMap hk hkfin (kernelMap hδ₁ hδ₁fin a) := by
  obtain ⟨D, hm⟩ := kernelProduct_exists_potential_le_left hn e
  rw [kernelProduct_eq_kernelMap_left hn hfin e hm (kernelProduct_finsum_mul_mem_left hn hfin e)]
  exact kernelMap_sub_kernelMap hm _ hφ hφfin hk hkfin hδ₁ hδ₁fin hδ₀ hδ₀fin hunit a

include hk hkfin in
/-- *A unit in the second input, on cocycles.* Under the kernel homotopy of
{name}`NovikovModule.kernelProduct_sub_kernelMap_left`, if the homotopy kernel {lean}`k` lowers
degree by one, then for every cocycle {lean}`a` of degree {lean}`i` the difference
$`a \star e - \varphi(a)` is a coboundary of degree {lean}`i`. -/
theorem kernelProduct_sub_kernelMap_mem_coboundaries_left {d₁ : S₁ → ℤ} {d₀ : S₀ → ℤ}
    (hkd : ∀ p₁ p₀, k p₁ p₀ ≠ 0 → d₀ p₀ = d₁ p₁ - 1) (e : NovikovModule R F₂)
    (hunit : ∀ p₁ p₀, ∑ᶠ t, e.val t * n p₁ t p₀ - φ p₁ p₀ =
      kernelComp k δ₀ p₁ p₀ + kernelComp δ₁ k p₁ p₀)
    {i : ℤ} {a : NovikovModule R F₁}
    (ha : a ∈ (kernelMap hδ₁ hδ₁fin).cocycles (gradeBy R F₁ d₁) i) :
    kernelProduct hn hfin a e - kernelMap hφ hφfin a ∈
      (kernelMap hδ₀ hδ₀fin).coboundaries (gradeBy R F₀ d₀) i := by
  rw [LinearMap.mem_cocycles_iff] at ha
  rw [kernelProduct_sub_kernelMap_left hn hfin hδ₀ hδ₀fin hφ hφfin hk hkfin hδ₁ hδ₁fin e hunit,
    ha.1, map_zero, add_zero]
  refine LinearMap.mem_coboundaries_iff.2 ⟨_, ?_, rfl⟩
  simpa only [sub_eq_add_neg] using kernelMap_mem_gradeBy hk hkfin
    (fun p₁ p₀ h => by rw [hkd p₁ p₀ h, sub_eq_add_neg]) ha.2

end Left

end Homotopy

section Cohomology

variable {S : Type*} [DecidableEq S] {F : S → ℝ} {d : S → ℤ} {ε : ℤ}
  {δ : S → S → R} (hδ : ∀ p q, δ p q ≠ 0 → F q ≤ F p + C₀)
  (hδfin : ∀ p, δ p ∈ NovikovModule R F)
  {k : S → S → R} (hk : ∀ p q, k p q ≠ 0 → F q ≤ F p + Ck) (hkfin : ∀ p, k p ∈ NovikovModule R F)
  (hkd : ∀ p q, k p q ≠ 0 → d q = d p - 1)

section UnitMk

variable {d₁ : S₁ → ℤ} {n : S₁ → S → S → R}
  (hn : ∀ p₁ p p₀, n p₁ p p₀ ≠ 0 → F p₀ ≤ F₁ p₁ + F p + C)
  (hfin : ∀ p₁ p, n p₁ p ∈ NovikovModule R F)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + Cδ)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hdeg : ∀ {i j : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F},
    a ∈ gradeBy R F₁ d₁ i → b ∈ gradeBy R F d j →
      kernelProduct hn hfin a b ∈ gradeBy R F d (i + j + ε))
  (hL : ∀ {i : ℤ} {a : NovikovModule R F₁}, a ∈ gradeBy R F₁ d₁ i → ∀ b,
    kernelMap hδ hδfin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ hδfin b))

include hk hkfin hkd in
/-- *The unit on cohomology, on the left.* Let $`\star` be a product with a common complex as its
second input and its output, obeying the Leibniz rule and shifting degree by {lean}`ε`, so that it
induces a product on degree-wise cohomology. Suppose that a cocycle {lean}`e` of degree {lean}`i` of
the first input is a unit up to a kernel homotopy {lean}`k` lowering degree by one,

$`\sum_t e(t)\, n(t, p, p_0) - [p = p_0] = (k \delta + \delta k)(p, p_0)`.

Then the class of {lean}`e` is a left identity for the product on cohomology: $`[e] \star [b] = [b]`
for every cocycle {lean}`b` of degree {lean}`j`, where $`i + j + \varepsilon = j`. -/
theorem cohomologyProduct_kernelProduct_unit_mk {i j : ℤ} (hij : i + j + ε = j)
    (e : (kernelMap hδ₁ hδ₁fin).cocycles (gradeBy R F₁ d₁) i)
    (hunit : ∀ p p₀, ∑ᶠ t, (e : NovikovModule R F₁).val t * n t p p₀ - (if p = p₀ then 1 else 0) =
      kernelComp k δ p p₀ + kernelComp δ k p p₀)
    (b : (kernelMap hδ hδfin).cocycles (gradeBy R F d) j) :
    LinearMap.cohomologyProduct (kernelProduct hn hfin) hdeg hL hij (Submodule.Quotient.mk e)
      (Submodule.Quotient.mk b) = Submodule.Quotient.mk b := by
  have h := kernelProduct_sub_kernelMap_mem_coboundaries_right hn hfin hδ hδfin
    (fun p q h => potential_le_of_diagonal_ne_zero (s := fun _ => (1 : R)) h)
    (diagonal_mem fun _ => 1) hk hkfin hδ hδfin
    hkd e hunit b.property
  rw [kernelMap_eq_id, LinearMap.id_apply] at h
  rw [LinearMap.cohomologyProduct_mk, LinearMap.cohomology_mk_eq_mk_iff]
  exact h

end UnitMk

section MkUnit

variable {d₂ : S₂ → ℤ} {n : S → S₂ → S → R}
  (hn : ∀ p p₂ p₀, n p p₂ p₀ ≠ 0 → F p₀ ≤ F p + F₂ p₂ + C)
  (hfin : ∀ p p₂, n p p₂ ∈ NovikovModule R F)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + Cδ)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  (hdeg : ∀ {i j : ℤ} {a : NovikovModule R F} {b : NovikovModule R F₂},
    a ∈ gradeBy R F d i → b ∈ gradeBy R F₂ d₂ j →
      kernelProduct hn hfin a b ∈ gradeBy R F d (i + j + ε))
  (hL : ∀ {i : ℤ} {a : NovikovModule R F}, a ∈ gradeBy R F d i → ∀ b,
    kernelMap hδ hδfin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ hδfin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b))

include hk hkfin hkd in
/-- *The unit on cohomology, on the right.* Let $`\star` be a product with a common complex as its
first input and its output, obeying the Leibniz rule and shifting degree by {lean}`ε`, so that it
induces a product on degree-wise cohomology. Suppose that a cocycle {lean}`e` of degree {lean}`j` of
the second input is a unit up to a kernel homotopy {lean}`k` lowering degree by one,

$`\sum_t e(t)\, n(p, t, p_0) - [p = p_0] = (k \delta + \delta k)(p, p_0)`.

Then the class of {lean}`e` is a right identity for the product on cohomology:
$`[a] \star [e] = [a]` for every cocycle {lean}`a` of degree {lean}`i`, where
$`i + j + \varepsilon = i`. -/
theorem cohomologyProduct_kernelProduct_mk_unit {i j : ℤ} (hij : i + j + ε = i)
    (a : (kernelMap hδ hδfin).cocycles (gradeBy R F d) i)
    (e : (kernelMap hδ₂ hδ₂fin).cocycles (gradeBy R F₂ d₂) j)
    (hunit : ∀ p p₀, ∑ᶠ t, (e : NovikovModule R F₂).val t * n p t p₀ - (if p = p₀ then 1 else 0) =
      kernelComp k δ p p₀ + kernelComp δ k p p₀) :
    LinearMap.cohomologyProduct (kernelProduct hn hfin) hdeg hL hij (Submodule.Quotient.mk a)
      (Submodule.Quotient.mk e) = Submodule.Quotient.mk a := by
  have h := kernelProduct_sub_kernelMap_mem_coboundaries_left hn hfin hδ hδfin
    (fun p q h => potential_le_of_diagonal_ne_zero (s := fun _ => (1 : R)) h)
    (diagonal_mem fun _ => 1) hk hkfin hδ hδfin
    hkd e hunit a.property
  rw [kernelMap_eq_id, LinearMap.id_apply] at h
  rw [LinearMap.cohomologyProduct_mk, LinearMap.cohomology_mk_eq_mk_iff]
  exact h

end MkUnit

end Cohomology

section Matrix

variable {H ι₁ ι₂ ι₀ : Type*} [AddCommGroup H] {N : H →+ ℝ}
  {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor H (P₁ i)] [∀ j, AddTorsor H (P₂ j)] [∀ k, AddTorsor H (P₀ k)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ j, P₂ j) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₂ : ∀ j h (p : P₂ j), F₂ ⟨j, h +ᵥ p⟩ = F₂ ⟨j, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)
  (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j) (r₀ : ∀ k, P₀ k)
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₀] (Q : ι₁ → ι₂ → ι₀ → NovikovSeries R H N)
  (D₀ : Matrix ι₀ ι₀ (NovikovSeries R H N))

/-- *A unit in the first input, for matrices of Novikov series.* Let {lean}`Q` be the matrix of a
product $`\star` relative to reference generators, {lean}`e` a completed combination of generators
of its first input, {lean}`Φ` and {lean}`K` the matrices of maps from its second input to its
output, and {lean}`D₂`, {lean}`D₀` those of maps on its second input and on its output. If the
matrices obey the unit identity

$`\sum_i e_i Q_{ijl} - \Phi_{jl} = \sum_m K_{jm} (D_0)_{ml} + \sum_m (D_2)_{jm} K_{ml}`,

where $`e_i` are the coordinates of {lean}`e`, then the map of {lean}`K` is a homotopy between
multiplication by {lean}`e` and the map of {lean}`Φ`: $`e \star b - \Phi(b) = D_0(K(b)) + K(D_2(b))`
for every completed combination {lean}`b`. This is the matrix form of
{name}`NovikovModule.kernelProduct_sub_kernelMap_right`. -/
theorem novikovProductOfMatrix_sub_novikovMapOfMatrix_right
    (Φ K : Matrix ι₂ ι₀ (NovikovSeries R H N)) (D₂ : Matrix ι₂ ι₂ (NovikovSeries R H N))
    (e : NovikovModule R F₁)
    (hunit : ∀ j l, ∑ i, coordinates hF₁ r₁ e i * Q i j l - Φ j l =
      ∑ m, K j m * D₀ m l + ∑ m, D₂ j m * K m l)
    (b : NovikovModule R F₂) :
    novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q e b - novikovMapOfMatrix hF₂ hF₀ r₂ r₀ Φ b =
      novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀ (novikovMapOfMatrix hF₂ hF₀ r₂ r₀ K b) +
        novikovMapOfMatrix hF₂ hF₀ r₂ r₀ K (novikovMapOfMatrix hF₂ hF₂ r₂ r₂ D₂ b) := by
  refine (coordinates hF₀ r₀).injective (funext fun l => ?_)
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, coordinates_novikovProductOfMatrix,
    coordinates_novikovMapOfMatrix]
  set x := coordinates hF₁ r₁ e
  set y := coordinates hF₂ r₂ b
  -- Both sides are `∑ⱼ yⱼ` times the two sides of the unit identity.
  calc ∑ i, ∑ j, x i * y j * Q i j l - ∑ j, y j * Φ j l
      = ∑ j, y j * (∑ i, x i * Q i j l - Φ j l) := by
        rw [Finset.sum_comm]
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, y j * (∑ m, K j m * D₀ m l + ∑ m, D₂ j m * K m l) :=
        Finset.sum_congr rfl fun j _ => by rw [hunit]
    _ = ∑ m, (∑ j, y j * K j m) * D₀ m l + ∑ m, (∑ j, y j * D₂ j m) * K m l := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

/-- *A unit in the second input, for matrices of Novikov series.* Let {lean}`Q` be the matrix of a
product $`\star` relative to reference generators, {lean}`e` a completed combination of generators
of its second input, {lean}`Φ` and {lean}`K` the matrices of maps from its first input to its
output, and {lean}`D₁`, {lean}`D₀` those of maps on its first input and on its output. If the
matrices obey the unit identity

$`\sum_j e_j Q_{ijl} - \Phi_{il} = \sum_m K_{im} (D_0)_{ml} + \sum_m (D_1)_{im} K_{ml}`,

where $`e_j` are the coordinates of {lean}`e`, then the map of {lean}`K` is a homotopy between
multiplication by {lean}`e` on the right and the map of {lean}`Φ`:
$`a \star e - \Phi(a) = D_0(K(a)) + K(D_1(a))` for every completed combination {lean}`a`. This is
the matrix form of {name}`NovikovModule.kernelProduct_sub_kernelMap_left`. -/
theorem novikovProductOfMatrix_sub_novikovMapOfMatrix_left
    (Φ K : Matrix ι₁ ι₀ (NovikovSeries R H N)) (D₁ : Matrix ι₁ ι₁ (NovikovSeries R H N))
    (e : NovikovModule R F₂)
    (hunit : ∀ i l, ∑ j, coordinates hF₂ r₂ e j * Q i j l - Φ i l =
      ∑ m, K i m * D₀ m l + ∑ m, D₁ i m * K m l)
    (a : NovikovModule R F₁) :
    novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q a e - novikovMapOfMatrix hF₁ hF₀ r₁ r₀ Φ a =
      novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀ (novikovMapOfMatrix hF₁ hF₀ r₁ r₀ K a) +
        novikovMapOfMatrix hF₁ hF₀ r₁ r₀ K (novikovMapOfMatrix hF₁ hF₁ r₁ r₁ D₁ a) := by
  refine (coordinates hF₀ r₀).injective (funext fun l => ?_)
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, coordinates_novikovProductOfMatrix,
    coordinates_novikovMapOfMatrix]
  set x := coordinates hF₁ r₁ a
  set y := coordinates hF₂ r₂ e
  -- Both sides are `∑ᵢ xᵢ` times the two sides of the unit identity.
  calc ∑ i, ∑ j, x i * y j * Q i j l - ∑ i, x i * Φ i l
      = ∑ i, x i * (∑ j, y j * Q i j l - Φ i l) := by
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, x i * (∑ m, K i m * D₀ m l + ∑ m, D₁ i m * K m l) :=
        Finset.sum_congr rfl fun i _ => by rw [hunit]
    _ = ∑ m, (∑ i, x i * K i m) * D₀ m l + ∑ m, (∑ i, x i * D₁ i m) * K m l := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

end Matrix

section Readout

variable {n : ℤ} {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ} {μ₀ : S₀ → ℤ}

section Identity

variable {t : S₁ × S₂ → S₀ → R} {m : S₁ → S₂ → S₀ → R} {δ₀ : S₀ → S₀ → R}

/-- *A unit in the first input from a functional in the raw grading.* Let {lean}`t` be the raw
operator kernel of a product and $`m(p_1, p_2, p_0) = (-1)^{n \mu_1 p_1} t((p_1, p_2), p_0)` its
cochain kernel, let {lean}`e` be a completed combination of cochain degree $`0`, that is of raw
degree {lean}`n`, and let {lean}`h` be a kernel from the second input to the output raising the raw
degree by one. Suppose that the boundary of the readout of {lean}`h`, taken for the input
$`e \otimes C_2` of raw degree $`n + \mu_2`, whose tensor differential is $`(-1)^n` times that of
$`C_2`, is the readout of the glued composite $`\sum_s e(s)\, t((s, p_2), \cdot)` minus $`(-1)^n`
times the readout of {lean}`φ`. Then {lean}`h` is a homotopy for the unit kernel identity of the
cochain grading,
$`\sum_s e(s)\, m(s, p_2, p_0) - \varphi(p_2, p_0) = (h \delta_0 + \delta_2 h)(p_2, p_0)`, as
consumed by {name}`NovikovModule.kernelProduct_sub_kernelMap_right`. The sign $`(-1)^n` on {lean}`φ`
is the twist $`(-1)^{n \mu_1}` of the cochain kernel evaluated at the raw degree {lean}`n` of
{lean}`e`. -/
theorem finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right
    {φ h : S₂ → S₀ → R} {δ₂ : S₂ → S₂ → R}
    (hmt : ∀ p₁ p₂ p₀, m p₁ p₂ p₀ = negOnePowCast R (n * μ₁ p₁) * t (p₁, p₂) p₀)
    {e : NovikovModule R F₁} (he : e ∈ gradeBy R F₁ (fun p => n - μ₁ p) 0)
    (hh : ∀ p₂ p₀, h p₂ p₀ ≠ 0 → μ₀ p₀ = μ₂ p₂ + 1) {p₂ : S₂} {p₀ : S₀}
    (hψ : functionalBoundary (fun p => n + μ₂ p) μ₀ (negOnePowCast R n • δ₂) δ₀
        (kernelReadout μ₀ h) p₂ p₀ =
      kernelReadout μ₀ (fun p₂ p₀ => ∑ᶠ s, e.val s * t (s, p₂) p₀) p₂ p₀ -
        negOnePowCast R n * kernelReadout μ₀ φ p₂ p₀) :
    ∑ᶠ s, e.val s * m s p₂ p₀ - φ p₂ p₀ = kernelComp h δ₀ p₂ p₀ + kernelComp δ₂ h p₂ p₀ := by
  -- On the support of `e` the cochain twist is `(-1)^(n n) = (-1)^n`.
  have hsum : ∑ᶠ s, e.val s * m s p₂ p₀ = negOnePowCast R n * ∑ᶠ s, e.val s * t (s, p₂) p₀ := by
    rw [negOnePowCast_mul_finsum]
    refine finsum_congr fun s => ?_
    by_cases hs : e.val s = 0
    · simp [hs]
    have hμ : μ₁ s = n := by linarith [mem_gradeBy_iff.1 he s hs]
    rw [hmt, hμ, negOnePowCast_eq_of_even_sub (a := n * n) (b := n)
      (by rw [show n * n - n = n * (n - 1) by ring]; exact Int.even_mul_pred_self n)]
    ring
  -- For the input `e ⊗ C₂` the boundary is `(-1)^n` times the boundary on `C₂ ⊗ C₀^∨`.
  have hb : functionalBoundary (fun p => n + μ₂ p) μ₀ (negOnePowCast R n • δ₂) δ₀
      (kernelReadout μ₀ h) p₂ p₀ =
        negOnePowCast R n * functionalBoundary μ₂ μ₀ δ₂ δ₀ (kernelReadout μ₀ h) p₂ p₀ := by
    have h₁ : kernelComp (negOnePowCast R n • δ₂) (kernelReadout μ₀ h) p₂ p₀ =
        negOnePowCast R n * kernelComp δ₂ (kernelReadout μ₀ h) p₂ p₀ :=
      kernelComp_mul_left (c := fun _ => _) δ₂ _ (isLeftRegular_negOnePowCast n) p₀
    rw [functionalBoundary_apply, functionalBoundary_apply, h₁, add_assoc, negOnePowCast_add]
    ring
  rw [hb, functionalBoundary_kernelReadout (j := 1) hh, kernelReadout_apply, kernelReadout_apply,
    kernelReadout_apply, show (1 : ℤ) + 1 = 2 * 1 by norm_num, negOnePowCast_two_mul,
    negOnePowCast_one] at hψ
  -- Both sides of `hψ` carry the output sign `(-1)^(μ₀ p₀)`, which cancels.
  have hψ' : negOnePowCast R n * (kernelComp h δ₀ p₂ p₀ + kernelComp δ₂ h p₂ p₀) =
      ∑ᶠ s, e.val s * t (s, p₂) p₀ - negOnePowCast R n * φ p₂ p₀ :=
    isLeftRegular_negOnePowCast (μ₀ p₀) (by linear_combination hψ)
  -- Multiplying by `(-1)^n`, whose square is `1`, turns `hψ'` into the claim.
  refine isLeftRegular_negOnePowCast n ?_
  simp only [hsum, hψ', mul_sub, ← mul_assoc, negOnePowCast_mul_self, one_mul]

/-- *A unit in the second input from a functional in the raw grading.* Let {lean}`t` be the raw
operator kernel of a product and $`m(p_1, p_2, p_0) = (-1)^{n \mu_1 p_1} t((p_1, p_2), p_0)` its
cochain kernel, let {lean}`e` be a completed combination of generators of the second input, and let
{lean}`h` be a kernel from the first input to the output raising the raw degree by one. Suppose that
the differential {lean}`δ₁` lowers the raw degree by one, and that the boundary of the readout of
{lean}`h`, taken for the input $`C_1 \otimes e` of raw degree $`\mu_1 + n` (for {lean}`e` of raw
degree {lean}`n`), whose tensor differential is that of $`C_1`, is the readout of the glued
composite $`\sum_s e(s)\, t((p_1, s), \cdot)` minus $`(-1)^{n \mu_1 p_1}` times the readout of
{lean}`φ`. Then $`k = (-1)^{n (\mu_1 p_1 - 1)} h` is a homotopy for the unit kernel identity of the
cochain grading,
$`\sum_s e(s)\, m(p_1, s, p_0) - \varphi(p_1, p_0) = (k \delta_0 + \delta_1 k)(p_1, p_0)`, as
consumed by {name}`NovikovModule.kernelProduct_sub_kernelMap_left`. The sign on {lean}`φ` is the
twist $`(-1)^{n \mu_1}` of the cochain kernel at the first input, and {lean}`k` carries the twist
$`(-1)^{n (\mu_1 - 1)}` of the exchange homotopy of
{name}`NovikovModule.sub_negOnePow_mul_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout`.
No degree condition on {lean}`e` is needed for the identity itself. -/
theorem finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left
    {φ h k : S₁ → S₀ → R} {δ₁ : S₁ → S₁ → R}
    (hmt : ∀ p₁ p₂ p₀, m p₁ p₂ p₀ = negOnePowCast R (n * μ₁ p₁) * t (p₁, p₂) p₀)
    (hkh : ∀ p₁ p₀, k p₁ p₀ = negOnePowCast R (n * (μ₁ p₁ - 1)) * h p₁ p₀)
    (hh : ∀ p₁ p₀, h p₁ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + 1)
    (hδ₁deg : ∀ p q, δ₁ p q ≠ 0 → μ₁ q = μ₁ p - 1) (e : NovikovModule R F₂) {p₁ : S₁} {p₀ : S₀}
    (hψ : functionalBoundary (fun p => μ₁ p + n) μ₀ δ₁ δ₀ (kernelReadout μ₀ h) p₁ p₀ =
      kernelReadout μ₀ (fun p₁ p₀ => ∑ᶠ s, e.val s * t (p₁, s) p₀) p₁ p₀ -
        negOnePowCast R (n * μ₁ p₁) * kernelReadout μ₀ φ p₁ p₀) :
    ∑ᶠ s, e.val s * m p₁ s p₀ - φ p₁ p₀ = kernelComp k δ₀ p₁ p₀ + kernelComp δ₁ k p₁ p₀ := by
  set A := negOnePowCast R (n * μ₁ p₁)
  have hsum : ∑ᶠ s, e.val s * m p₁ s p₀ = A * ∑ᶠ s, e.val s * t (p₁, s) p₀ := by
    rw [negOnePowCast_mul_finsum]
    exact finsum_congr fun s => by rw [hmt]; ring
  -- The homotopy carries the twist of its input, which `δ₁` changes by `(-1)^n`.
  have hk₀ : kernelComp k δ₀ p₁ p₀ = A * negOnePowCast R n * kernelComp h δ₀ p₁ p₀ := by
    rw [show A * negOnePowCast R n = negOnePowCast R (n * (μ₁ p₁ - 1)) by
        rw [show n * (μ₁ p₁ - 1) = n * μ₁ p₁ + -n by ring, negOnePowCast_add, negOnePowCast_neg],
      show k = fun p q => negOnePowCast R (n * (μ₁ p - 1)) * h p q from funext₂ hkh]
    exact kernelComp_mul_left h δ₀ (isLeftRegular_negOnePowCast _) p₀
  have hk₁ : kernelComp δ₁ k p₁ p₀ = A * kernelComp δ₁ h p₁ p₀ := by
    rw [kernelComp_apply, kernelComp_apply, negOnePowCast_mul_finsum]
    refine finsum_congr fun p => ?_
    by_cases hp : δ₁ p₁ p = 0
    · simp [hp]
    rw [hkh, hδ₁deg p₁ p hp, show n * (μ₁ p₁ - 1 - 1) = n * μ₁ p₁ + 2 * -n by ring,
      negOnePowCast_add, negOnePowCast_two_mul]
    ring
  -- Relative to the input `C₁ ⊗ e` of raw degree `μ₁ + n`, the kernel `h` has degree `1 - n`.
  have hb := functionalBoundary_kernelReadout (d := fun p => μ₁ p + n) (d₀ := μ₀) (δ := δ₁)
    (δ₀ := δ₀) (j := 1 - n) (t := h) (fun p p₀ hp => by rw [hh p p₀ hp]; ring) p₁ p₀
  rw [hb, kernelReadout_apply, kernelReadout_apply, kernelReadout_apply,
    show 1 - n + 1 = n + 2 * (1 - n) by ring, negOnePowCast_add, negOnePowCast_two_mul,
    show 1 - n = 1 + -n by ring, negOnePowCast_add, negOnePowCast_one, negOnePowCast_neg] at hψ
  -- Both sides of `hψ` carry the output sign `(-1)^(μ₀ p₀)`, which cancels.
  have hψ' : negOnePowCast R n * kernelComp h δ₀ p₁ p₀ +
      negOnePowCast R n * negOnePowCast R n * kernelComp δ₁ h p₁ p₀ =
      ∑ᶠ s, e.val s * t (p₁, s) p₀ - A * φ p₁ p₀ :=
    isLeftRegular_negOnePowCast (μ₀ p₀) (by linear_combination hψ)
  -- With `(-1)^n (-1)^n = 1`, the claim is `A` times `hψ'`, using `A A = 1` on `φ`.
  rw [negOnePowCast_mul_self, one_mul] at hψ'
  rw [hsum, hk₀, hk₁]
  linear_combination -A * hψ' + φ p₁ p₀ * negOnePowCast_mul_self (R := R) (n * μ₁ p₁)

end Identity

section Cohomology

variable {S : Type*} [DecidableEq S] {F : S → ℝ} {μ : S → ℤ} {ε : ℤ}
  {δ : S → S → R} (hδ : ∀ p q, δ p q ≠ 0 → F q ≤ F p + C₀)
  (hδfin : ∀ p, δ p ∈ NovikovModule R F)
  {h : S → S → R} (hk : ∀ p q, h p q ≠ 0 → F q ≤ F p + Ck) (hkfin : ∀ p, h p ∈ NovikovModule R F)
  (hh : ∀ p q, h p q ≠ 0 → μ q = μ p + 1)

section UnitMk

variable {t : S₁ × S → S → R} {m : S₁ → S → S → R}
  (hn : ∀ p₁ p p₀, m p₁ p p₀ ≠ 0 → F p₀ ≤ F₁ p₁ + F p + C)
  (hfin : ∀ p₁ p, m p₁ p ∈ NovikovModule R F)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + Cδ)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hdeg : ∀ {i j : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F},
    a ∈ gradeBy R F₁ (fun p => n - μ₁ p) i → b ∈ gradeBy R F (fun p => n - μ p) j →
      kernelProduct hn hfin a b ∈ gradeBy R F (fun p => n - μ p) (i + j + ε))
  (hL : ∀ {i : ℤ} {a : NovikovModule R F₁}, a ∈ gradeBy R F₁ (fun p => n - μ₁ p) i → ∀ b,
    kernelMap hδ hδfin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ hδfin b))

include hk hkfin hh in
/-- *The unit on cohomology, on the left, from a functional in the raw grading.* Let $`\star` be the
product of the cochain kernel $`m(p_1, p, p_0) = (-1)^{n \mu_1 p_1} t((p_1, p), p_0)` of a raw
kernel {lean}`t`, with a common complex as its second input and its output, obeying the Leibniz rule
(for instance by
{name}`NovikovModule.kernelMap_kernelProduct_eq_add_of_functionalBoundary_kernelReadout_eq_zero`)
and shifting the cochain degree by {lean}`ε`. Let {lean}`e` be a cocycle of cochain degree $`0` of
the first input and {lean}`h` a kernel on the common complex raising the raw degree by one. Suppose
that, for the input $`e \otimes C`, the boundary of the readout of {lean}`h` is the readout of the
glued composite $`\sum_s e(s)\, t((s, p), \cdot)` minus $`(-1)^n` times the readout of the identity,
as in {name}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right`.
Then the class of {lean}`e` is a left identity for the product on cohomology: $`[e] \star [b] = [b]`
for every cocycle {lean}`b` of cochain degree {lean}`j`. -/
theorem cohomologyProduct_kernelProduct_unit_mk_of_functionalBoundary_kernelReadout {j : ℤ}
    (hij : 0 + j + ε = j)
    (hmt : ∀ p₁ p p₀, m p₁ p p₀ = negOnePowCast R (n * μ₁ p₁) * t (p₁, p) p₀)
    (e : (kernelMap hδ₁ hδ₁fin).cocycles (gradeBy R F₁ (fun p => n - μ₁ p)) 0)
    (hψ : ∀ p p₀, functionalBoundary (fun p => n + μ p) μ (negOnePowCast R n • δ) δ
        (kernelReadout μ h) p p₀ =
      kernelReadout μ (fun p p₀ => ∑ᶠ s, (e : NovikovModule R F₁).val s * t (s, p) p₀) p p₀ -
        negOnePowCast R n * kernelReadout μ (fun p q => if p = q then 1 else 0) p p₀)
    (b : (kernelMap hδ hδfin).cocycles (gradeBy R F (fun p => n - μ p)) j) :
    LinearMap.cohomologyProduct (kernelProduct hn hfin) hdeg hL hij (Submodule.Quotient.mk e)
      (Submodule.Quotient.mk b) = Submodule.Quotient.mk b :=
  cohomologyProduct_kernelProduct_unit_mk hδ hδfin hk hkfin
    (fun p q hpq => by rw [hh p q hpq]; ring) hn hfin hδ₁ hδ₁fin hdeg hL hij e
    (fun p p₀ =>
      finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_right
        hmt (LinearMap.mem_cocycles_iff.1 e.property).2 hh (hψ p p₀)) b

end UnitMk

section MkUnit

variable {t : S × S₂ → S → R} {m : S → S₂ → S → R}
  (hn : ∀ p p₂ p₀, m p p₂ p₀ ≠ 0 → F p₀ ≤ F p + F₂ p₂ + C)
  (hfin : ∀ p p₂, m p p₂ ∈ NovikovModule R F)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + Cδ)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  (hdeg : ∀ {i j : ℤ} {a : NovikovModule R F} {b : NovikovModule R F₂},
    a ∈ gradeBy R F (fun p => n - μ p) i → b ∈ gradeBy R F₂ (fun p => n - μ₂ p) j →
      kernelProduct hn hfin a b ∈ gradeBy R F (fun p => n - μ p) (i + j + ε))
  (hL : ∀ {i : ℤ} {a : NovikovModule R F}, a ∈ gradeBy R F (fun p => n - μ p) i → ∀ b,
    kernelMap hδ hδfin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ hδfin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b))

include hk hkfin hh in
/-- *The unit on cohomology, on the right, from a functional in the raw grading.* Let $`\star` be
the product of the cochain kernel $`m(p, p_2, p_0) = (-1)^{n \mu p} t((p, p_2), p_0)` of a raw
kernel {lean}`t`, with a common complex as its first input and its output, obeying the Leibniz rule
and shifting the cochain degree by {lean}`ε`. Let {lean}`e` be a cocycle of cochain degree $`0` of
the second input and {lean}`h` a kernel on the common complex raising the raw degree by one, and
suppose that the differential lowers the raw degree by one. Suppose that, for the input
$`C \otimes e`, the boundary of the readout of {lean}`h` is the readout of the glued composite
$`\sum_s e(s)\, t((p, s), \cdot)` minus $`(-1)^{n \mu p}` times the readout of the identity, as in
{name}`finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left`. Then
the class of {lean}`e` is a right identity for the product on cohomology: $`[a] \star [e] = [a]` for
every cocycle {lean}`a` of cochain degree {lean}`i`. -/
theorem cohomologyProduct_kernelProduct_mk_unit_of_functionalBoundary_kernelReadout {i : ℤ}
    (hij : i + 0 + ε = i)
    (hmt : ∀ p p₂ p₀, m p p₂ p₀ = negOnePowCast R (n * μ p) * t (p, p₂) p₀)
    (hδdeg : ∀ p q, δ p q ≠ 0 → μ q = μ p - 1)
    (a : (kernelMap hδ hδfin).cocycles (gradeBy R F (fun p => n - μ p)) i)
    (e : (kernelMap hδ₂ hδ₂fin).cocycles (gradeBy R F₂ (fun p => n - μ₂ p)) 0)
    (hψ : ∀ p p₀, functionalBoundary (fun p => μ p + n) μ δ δ (kernelReadout μ h) p p₀ =
      kernelReadout μ (fun p p₀ => ∑ᶠ s, (e : NovikovModule R F₂).val s * t (p, s) p₀) p p₀ -
        negOnePowCast R (n * μ p) * kernelReadout μ (fun p q => if p = q then 1 else 0) p p₀) :
    LinearMap.cohomologyProduct (kernelProduct hn hfin) hdeg hL hij (Submodule.Quotient.mk a)
      (Submodule.Quotient.mk e) = Submodule.Quotient.mk a :=
  cohomologyProduct_kernelProduct_mk_unit hδ hδfin
    (k := fun p q => negOnePowCast R (n * (μ p - 1)) * h p q)
    (fun p q hpq => hk p q (right_ne_zero_of_mul hpq))
    (fun p => (NovikovModule R F).smul_mem (negOnePowCast R (n * (μ p - 1))) (hkfin p))
    (fun p q hpq => by rw [hh p q (right_ne_zero_of_mul hpq)]; ring) hn hfin hδ₂ hδ₂fin hdeg hL
    hij a e
    (fun p p₀ =>
      finsum_mul_sub_eq_kernelComp_add_kernelComp_of_functionalBoundary_kernelReadout_left
        hmt (fun _ _ => rfl) hh hδdeg _ (hψ p p₀))

end MkUnit

end Cohomology

end Readout

end NovikovModule

end TauCeti
