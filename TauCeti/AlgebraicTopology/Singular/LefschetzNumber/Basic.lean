/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
public import TauCeti.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Homotopic.Iterate
import TauCeti.Topology.Homotopy.Homotopic.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lefschetz number and the Lefschetz zeta function of a continuous map

Let $`k` be a field and $`f : X \to X` a continuous self-map of a topological space. The map $`f`
acts on the singular homology $`H_n(X; k)` by the linear map $`f_*`
({name}`ContinuousMap.singularHomologyMap`), and its *Lefschetz number* is the alternating sum of
the traces

$`L(f) = \sum_n (-1)^n \operatorname{tr}(f_* : H_n(X; k) \to H_n(X; k))`

({forward}`ContinuousMap.lefschetzNumber`). The sum is a {name}`finsum`: it is the honest
alternating sum as soon as the homology vanishes in all but finitely many degrees
({forward}`ContinuousMap.lefschetzNumber_eq_sum`), for instance for a space of finite CW type, such
as a compact smooth manifold. The trace of an endomorphism of an infinite-dimensional space is $`0`
by convention ({name}`LinearMap.trace`), so the Lefschetz number is meaningful when each
$`H_n(X; k)` is finite-dimensional.

The Lefschetz number depends only on the action of $`f` on homology, so it is a homotopy invariant
({forward}`ContinuousMap.lefschetzNumber_eq_of_homotopic`). The trace identity
$`\operatorname{tr}(g(f)) = \operatorname{tr}(f(g))` gives $`L(g \circ f) = L(f \circ g)` for maps
$`f : X \to Y` and $`g : Y \to X` between spaces whose homology is finite-dimensional in every
degree, such as spaces of finite CW type ({forward}`ContinuousMap.lefschetzNumber_comp_comm`).
Conjugating $`f` by a homeomorphism does not change its Lefschetz number, without any finiteness
hypothesis ({forward}`ContinuousMap.lefschetzNumber_homeomorph_conj`). The identity map has
Lefschetz number the Euler characteristic ({forward}`ContinuousMap.lefschetzNumber_id`), and every
self-map of a contractible space has Lefschetz number one
({forward}`ContinuousMap.lefschetzNumber_of_contractibleSpace`), so its Lefschetz zeta function
below is $`(1 - t)^{-1}`. In a topological additive monoid, a translation by an element joined to
$`0` is homotopic to the identity, so following a map by it does not change the Lefschetz number
({forward}`ContinuousMap.lefschetzNumber_addRight_comp`), and on a space of finite CW type the
translation itself has Lefschetz number the Euler characteristic
({forward}`ContinuousMap.lefschetzNumber_addRight`).

The iterates of $`f` act on homology by the powers of $`f_*`
({name}`ContinuousMap.singularHomologyMap_iterate`), so their Lefschetz numbers are the alternating
sums of the traces of these powers. Over a field of characteristic zero the *Lefschetz zeta
function*

$`\zeta_f = \exp\left(\sum_n L(f^n) t^n / n\right)`

({forward}`ContinuousMap.lefschetzZeta`) is a formal power series defined for every continuous map,
whether or not its fixed points are isolated. Homotopic maps have homotopic iterates, so it is a
homotopy invariant as well ({forward}`ContinuousMap.lefschetzZeta_eq_of_homotopic`). For a space of
finite CW type it is the alternating product of the reversed characteristic polynomials
$`\det(1 - t f_*)` of the actions of $`f` on homology:

$`\zeta_f = \prod_n \det(1 - t f_* \mid H_n(X; k))^{(-1)^{n+1}}`

({forward}`ContinuousMap.lefschetzZeta_eq_prod_odd_mul_inv`, and without inverses
{forward}`ContinuousMap.lefschetzZeta_mul_prod_even_eq_prod_odd`). The finite set of degrees in this
product is any set outside which the homology vanishes. This is the trace–determinant formula
{name}`LinearMap.subst_exp_eq_prod_odd_mul_inv`, applied to the graded action of $`f` on homology.
When every iterate of $`f` has only nondegenerate fixed points, the Lefschetz fixed point theorem
identifies $`L(f^n)` with the signed count of the fixed points of $`f^n`, and $`\zeta_f` becomes the
dynamical zeta function of $`f`: on a compact manifold this is
{name (scope := "TauCeti.Geometry.Manifold.FixedPointIndex.Lefschetz")}`TauCeti.intCast_finsum_sign_det_id_sub_fixedPointDerivative_eq_lefschetzNumber`,
and on a compact Euclidean neighbourhood retract $`\zeta_f` is the fixed-point index zeta function
({name (scope := "TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf")}`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`).

## Main definitions

* {forward}`ContinuousMap.lefschetzNumber` $`k` $`f`: the Lefschetz number of $`f` over the field
  $`k`.
* {forward}`ContinuousMap.lefschetzZeta` $`k` $`f`: the Lefschetz zeta function
  $`\exp\left(\sum_n L(f^n) t^n / n\right)`.

## Main results

* {forward}`ContinuousMap.lefschetzNumber_eq_sum`: the Lefschetz number as a finite alternating sum.
* {forward}`ContinuousMap.lefschetzNumber_eq_of_homotopic`: homotopy invariance.
* {forward}`ContinuousMap.lefschetzNumber_comp_comm`: $`L(g \circ f) = L(f \circ g)`.
* {forward}`ContinuousMap.lefschetzNumber_homeomorph_conj`: invariance under conjugation by a
  homeomorphism.
* {forward}`ContinuousMap.lefschetzNumber_id`: the Lefschetz number of the identity is the Euler
  characteristic.
* {forward}`ContinuousMap.lefschetzNumber_of_contractibleSpace`: a self-map of a contractible space
  has Lefschetz number one.
* {forward}`ContinuousMap.lefschetzNumber_addRight_comp`,
  {forward}`ContinuousMap.lefschetzNumber_addRight`: translations by elements joined to $`0` do not
  change Lefschetz numbers, and have the Euler characteristic as Lefschetz number.
* {forward}`ContinuousMap.lefschetzNumber_iterate_eq_of_homotopic`,
  {forward}`ContinuousMap.lefschetzZeta_eq_of_homotopic`: homotopy invariance of the Lefschetz
  numbers of the iterates and of the Lefschetz zeta function.
* {forward}`ContinuousMap.lefschetzZeta_eq_prod_odd_mul_inv`: the Lefschetz zeta function is the
  alternating product of the polynomials $`\det(1 - t f_* \mid H_n(X; k))`.
* {forward}`ContinuousMap.lefschetzZeta_of_contractibleSpace`: on a contractible space it is
  $`(1 - t)^{-1}`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.C (the Lefschetz number).
* S. Smale, _Differentiable dynamical systems_, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  Lefschetz zeta function and its determinant formula).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti
open scoped PowerSeries

universe u

namespace ContinuousMap

variable (k : Type u) [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The *Lefschetz number* of a continuous self-map {lean}`f` over a field {lean}`k`: the
alternating sum $`\sum_n (-1)^n \operatorname{tr}(f_* : H_n(X; k) \to H_n(X; k))` of the traces of
its actions on singular homology. It is a {name}`finsum`, the honest alternating sum when the
homology vanishes in all but finitely many degrees
({forward}`ContinuousMap.lefschetzNumber_eq_sum`). -/
def lefschetzNumber (f : C(X, X)) : k :=
  ∑ᶠ n : ℕ, (-1) ^ n * LinearMap.trace k _ (singularHomologyMap k n f)

variable {k}

/-- The Lefschetz number is the alternating sum of the traces of the actions on homology. -/
theorem lefschetzNumber_def (f : C(X, X)) :
    f.lefschetzNumber k = ∑ᶠ n : ℕ, (-1) ^ n * LinearMap.trace k _ (singularHomologyMap k n f) :=
  (rfl)

/-- If the singular homology of {lean}`X` vanishes outside a finite set {lean}`s` of degrees, the
Lefschetz number of a self-map {lean}`f` is the finite alternating sum of the traces of its actions
on homology in the degrees of {lean}`s`. -/
theorem lefschetzNumber_eq_sum {s : Finset ℕ}
    (hs : ∀ n ∉ s, Subsingleton (((singularChains k).obj (TopCat.of X)).homology n))
    (f : C(X, X)) :
    f.lefschetzNumber k =
      ∑ n ∈ s, (-1) ^ n * LinearMap.trace k _ (singularHomologyMap k n f) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  by_contra h
  have := hs n h
  refine hn ?_
  dsimp only
  rw [Subsingleton.elim (singularHomologyMap k n f) 0, map_zero, mul_zero]

/-- *Homotopy invariance.* Homotopic self-maps have the same Lefschetz number. -/
theorem lefschetzNumber_eq_of_homotopic {f g : C(X, X)} (H : f.Homotopic g) :
    f.lefschetzNumber k = g.lefschetzNumber k := by
  simp_rw [lefschetzNumber_def, singularHomologyMap_eq_of_homotopic k _ H]

/-- *Commutativity.* For maps $`f : X \to Y` and $`g : Y \to X` between spaces whose singular
homology is finite-dimensional in every degree, such as spaces of finite CW type, the composites
$`g \circ f` and $`f \circ g` have the same Lefschetz number, since
$`\operatorname{tr}(g_* f_*) = \operatorname{tr}(f_* g_*)` in every degree. -/
theorem lefschetzNumber_comp_comm
    [∀ n, FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n)]
    [∀ n, FiniteDimensional k (((singularChains k).obj (TopCat.of Y)).homology n)]
    (f : C(X, Y)) (g : C(Y, X)) :
    (g.comp f).lefschetzNumber k = (f.comp g).lefschetzNumber k := by
  simp_rw [lefschetzNumber_def, singularHomologyMap_comp']
  exact finsum_congr fun n ↦ by rw [LinearMap.trace_comp_comm']

/-- *Invariance under conjugation by a homeomorphism.* For a homeomorphism {lean}`e : X ≃ₜ Y` and a
self-map {lean}`f` of {lean}`X`, the self-map $`e \circ f \circ e^{-1}` of {lean}`Y` has the
Lefschetz number of {lean}`f`. Unlike {name}`ContinuousMap.lefschetzNumber_comp_comm`, this needs no
finiteness of the homology: $`e_*` is an isomorphism in every degree, and the trace is invariant
under conjugation by linear isomorphisms. -/
theorem lefschetzNumber_homeomorph_conj (e : X ≃ₜ Y) (f : C(X, X)) :
    (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)).lefschetzNumber k =
      f.lefschetzNumber k := by
  simp_rw [lefschetzNumber_def]
  refine finsum_congr fun n ↦ congrArg _ ?_
  -- `e_*` is a linear isomorphism with inverse `(e⁻¹)_*`.
  let E : _ ≃ₗ[k] _ := LinearEquiv.ofLinearMap (singularHomologyMap k n e.toContinuousMap)
    (singularHomologyMap k n e.symm.toContinuousMap)
    (LinearMap.ext e.singularHomologyMap_apply_symm_apply)
    (LinearMap.ext e.singularHomologyMap_symm_apply_apply)
  rw [← LinearMap.trace_conj' _ E]
  congr 1
  simp only [E, LinearEquiv.conj_apply, LinearEquiv.toLinearMap_ofLinearMap,
    LinearEquiv.symm_ofLinearMap, singularHomologyMap_comp', LinearMap.comp_assoc]

/-- The Lefschetz number of the identity map of a space of finite CW type is its Euler
characteristic. -/
@[simp]
theorem lefschetzNumber_id [FiniteCWType X] :
    (ContinuousMap.id X).lefschetzNumber k = eulerChar X := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_isZero_singularHomology_of_finiteCWType X (ModuleCat.of k k))
  rw [eulerChar_eq_finsum_finrank_singularHomology X k,
    ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range hN]
  simp_rw [singularHomologyFunctor_obj_obj] at hN
  rw [lefschetzNumber_eq_sum (s := Finset.range N)
      (fun n hn ↦ ModuleCat.isZero_iff_subsingleton.1 (hN n (by simpa using hn)))]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singularHomologyMap_id', LinearMap.trace_id, singularHomologyFunctor_obj_obj]

/-- Every self-map of a contractible space has Lefschetz number one: it is homotopic to the
identity, whose Lefschetz number is the Euler characteristic $`1`. -/
theorem lefschetzNumber_of_contractibleSpace [ContractibleSpace X] (f : C(X, X)) :
    f.lefschetzNumber k = 1 := by
  rw [lefschetzNumber_eq_of_homotopic (homotopic_of_contractibleSpace f (ContinuousMap.id X)),
    lefschetzNumber_id, eulerChar_of_contractibleSpace, Int.cast_one]

section Translation

variable {G : Type u} [TopologicalSpace G] [AddZeroClass G] [ContinuousAdd G] {c : G}

/-- *Translations joined to zero do not change the Lefschetz number.* In a topological additive
monoid {lean}`G`, following a self-map {lean}`f` by the translation $`x \mapsto x + c` by an element
{lean}`c` joined to $`0` gives a map homotopic to {lean}`f`, hence with the same Lefschetz number.
-/
theorem lefschetzNumber_addRight_comp (hc : Joined 0 c) (f : C(G, G)) :
    ((ContinuousMap.addRight c).comp f).lefschetzNumber k = f.lefschetzNumber k := by
  have h := hc.homotopic_id_addRight.symm.comp (Homotopic.refl f)
  rw [ContinuousMap.id_comp] at h
  exact lefschetzNumber_eq_of_homotopic h

/-- *The Lefschetz number of a translation.* In a topological additive monoid of finite CW type, the
translation $`x \mapsto x + c` by an element {lean}`c` joined to $`0` is homotopic to the identity,
so its Lefschetz number is the Euler characteristic. -/
theorem lefschetzNumber_addRight [FiniteCWType G] (hc : Joined 0 c) :
    (ContinuousMap.addRight c).lefschetzNumber k = eulerChar G := by
  rw [← ContinuousMap.comp_id (ContinuousMap.addRight c), lefschetzNumber_addRight_comp hc,
    lefschetzNumber_id]

end Translation

/-! ### Iterates and the Lefschetz zeta function -/

variable (k) in
/-- The *Lefschetz zeta function* of a continuous self-map {lean}`f` over a field {lean}`k` of
characteristic zero: the formal power series $`\exp\left(\sum_n L(f^n) t^n / n\right)` built from
the Lefschetz numbers of the iterates of {lean}`f`. -/
def lefschetzZeta [Algebra ℚ k] (f : C(X, X)) : k⟦X⟧ :=
  (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
    (n : ℚ)⁻¹ • (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).lefschetzNumber k)

/-- The Lefschetz zeta function is the exponential of the series $`\sum_n L(f^n) t^n / n`. -/
theorem lefschetzZeta_def [Algebra ℚ k] (f : C(X, X)) :
    f.lefschetzZeta k = (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).lefschetzNumber k) :=
  (rfl)

/-- If the homology of {lean}`X` vanishes outside a finite set {lean}`s` of degrees, the Lefschetz
zeta function of {lean}`f` is the exponential of
$`\sum_n \left(\sum_{i \in s} (-1)^i \operatorname{tr}(f_*^n \mid H_i(X; k))\right) t^n / n`. -/
private theorem lefschetzZeta_eq_subst [Algebra ℚ k] {s : Finset ℕ}
    (hs : ∀ n ∉ s, Subsingleton (((singularChains k).obj (TopCat.of X)).homology n))
    (f : C(X, X)) :
    f.lefschetzZeta k = (PowerSeries.exp k).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ •
      ∑ i ∈ s, (-1) ^ i * LinearMap.trace k _ (singularHomologyMap k i f ^ n)) := by
  simp_rw [lefschetzZeta_def, lefschetzNumber_eq_sum hs, singularHomologyMap_iterate]

/-- Homotopic self-maps have iterates with the same Lefschetz numbers, since the iterates of
homotopic maps are homotopic ({name}`ContinuousMap.Homotopic.iterate`). -/
theorem lefschetzNumber_iterate_eq_of_homotopic {f g : C(X, X)} (H : f.Homotopic g) (n : ℕ) :
    (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).lefschetzNumber k =
      (⟨g^[n], g.continuous.iterate n⟩ : C(X, X)).lefschetzNumber k :=
  lefschetzNumber_eq_of_homotopic (H.iterate n)

/-- *Homotopy invariance of the Lefschetz zeta function.* Homotopic self-maps have the same
Lefschetz zeta function: their iterates have the same Lefschetz numbers. -/
theorem lefschetzZeta_eq_of_homotopic [Algebra ℚ k] {f g : C(X, X)} (H : f.Homotopic g) :
    f.lefschetzZeta k = g.lefschetzZeta k := by
  simp_rw [lefschetzZeta_def, lefschetzNumber_iterate_eq_of_homotopic H]

/-- *The Lefschetz zeta function as a product*, stated without inverses. Let {lean}`X` have
finite-dimensional singular homology over a field {lean}`k` of characteristic zero, vanishing
outside a finite set {lean}`s` of degrees, as for a space of finite CW type. Multiplied by the
reversed characteristic polynomials $`\det(1 - t f_* \mid H_i(X; k))` of the actions of {lean}`f` in
the even degrees of {lean}`s`, the Lefschetz zeta function of {lean}`f` is the product of those in
the odd degrees. -/
theorem lefschetzZeta_mul_prod_even_eq_prod_odd [Algebra ℚ k]
    [∀ n, FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n)]
    {s : Finset ℕ}
    (hs : ∀ n ∉ s, Subsingleton (((singularChains k).obj (TopCat.of X)).homology n))
    (f : C(X, X)) :
    f.lefschetzZeta k * ∏ i ∈ s with Even i, ((singularHomologyMap k i f).charpoly.reverse : k⟦X⟧) =
      ∏ i ∈ s with Odd i, ((singularHomologyMap k i f).charpoly.reverse : k⟦X⟧) := by
  rw [lefschetzZeta_eq_subst hs]
  exact LinearMap.subst_exp_mul_prod_even_eq_prod_odd s fun i ↦ singularHomologyMap k i f

/-- *The determinant formula for the Lefschetz zeta function.* Let {lean}`X` have finite-dimensional
singular homology over a field {lean}`k` of characteristic zero, vanishing outside a finite set
{lean}`s` of degrees, as for a space of finite CW type. The Lefschetz zeta function of a self-map
{lean}`f` is the alternating product

$`\zeta_f = \prod_{i \in s} \det(1 - t f_* \mid H_i(X; k))^{(-1)^{i+1}}`

of the reversed characteristic polynomials of the actions of {lean}`f` on homology. -/
theorem lefschetzZeta_eq_prod_odd_mul_inv [Algebra ℚ k]
    [∀ n, FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n)]
    {s : Finset ℕ}
    (hs : ∀ n ∉ s, Subsingleton (((singularChains k).obj (TopCat.of X)).homology n))
    (f : C(X, X)) :
    f.lefschetzZeta k =
      (∏ i ∈ s with Odd i, ((singularHomologyMap k i f).charpoly.reverse : k⟦X⟧)) *
        (∏ i ∈ s with Even i, ((singularHomologyMap k i f).charpoly.reverse : k⟦X⟧))⁻¹ := by
  rw [lefschetzZeta_eq_subst hs]
  exact LinearMap.subst_exp_eq_prod_odd_mul_inv s fun i ↦ singularHomologyMap k i f

/-- The Lefschetz zeta function of a self-map of a contractible space is $`(1 - t)^{-1}`: every
iterate has Lefschetz number one, so $`\zeta_f = \exp\left(\sum_n t^n / n\right)`. -/
theorem lefschetzZeta_of_contractibleSpace [Algebra ℚ k] [ContractibleSpace X] (f : C(X, X)) :
    f.lefschetzZeta k = (1 - PowerSeries.X)⁻¹ := by
  -- `exp (∑ₙ tⁿ / n)` is the zeta function of the identity of a line, the `1 × 1` matrix `1`.
  have hrev : ((1 : Matrix (Fin 1) (Fin 1) k).charpolyRev : k⟦X⟧) = 1 - PowerSeries.X := by
    simp [Matrix.charpolyRev, Matrix.det_unique]
  rw [lefschetzZeta_def, ← hrev, ← Matrix.subst_exp_eq_inv_charpolyRev]
  simp [lefschetzNumber_of_contractibleSpace]

end ContinuousMap
