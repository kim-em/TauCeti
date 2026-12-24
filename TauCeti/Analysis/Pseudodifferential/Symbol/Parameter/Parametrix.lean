/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal composition and the parametrix of parameter-dependent symbols

The symbol of the composition of two pseudodifferential operators with symbols $`b` and $`a` has the
expansion
$`b \# a \sim \sum_\alpha \frac{(1/i)^{|\alpha|}}{\alpha!} \partial_\xi^\alpha b \, \partial_x^\alpha a`.
For strongly parameter-dependent symbols ({name}`TauCeti.ParameterSymbol`) the spectral parameter
$`z` is a passive variable of this expansion, and the term with $`k` derivatives on each factor
loses $`k` orders, uniformly in $`z`. Solving the expansion against a symbol $`a` that is elliptic
with parameter gives the formal parametrix of the family of operators with symbols
$`a(\cdot, \cdot, z)`. For the symbol of $`A - z`, with $`A` an elliptic differential operator and
$`z` in a sector, these are the terms of Seeley's approximation of the resolvent $`(A - z)^{-1}`,
before their asymptotic summation.

* {forward}`TauCeti.ParameterSymbol.sharpTerm` applied to $`b`, $`a` and $`k`: the
  parameter-dependent symbol
  $`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w b \circ \partial_x^w a` of order $`m' + m - k`,
  summed over the words $`w` of length $`k` in the coordinate directions
  ({forward}`TauCeti.ParameterSymbol.coefficient_sharpTerm`).
* {forward}`TauCeti.ParameterSymbol.coefficient_sharpTerm_eq_zero_of_coordinateDeriv_eq_zero`: if
  $`b` is polynomial of degree less than $`d` in the frequency, the terms
  $`\operatorname{sharpTerm}(b, a, k)` with $`k \ge d` vanish.
* {forward}`TauCeti.ParameterSymbol.leftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.rightInverseTerms`: for a symbol $`a` of order $`m` elliptic
  with parameter, symbols $`b_j` of order $`-m - j` with $`b_0 = a^{-1}` that solve the formal
  composition equations $`\sum_{j + k = N} \operatorname{sharpTerm}(b_j, a, k) = \delta_{N,0}`
  ({forward}`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_leftInverseTerms`) and
  $`\sum_{j + k = N} \operatorname{sharpTerm}(a, b_j, k) = \delta_{N,0}`
  ({forward}`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightInverseTerms`).
* {forward}`TauCeti.ParameterSymbol.leftInverseTerms_succ_eq_zero_of_spatialDeriv_eq_zero`: for a
  symbol that does not depend on the position, such as the symbol of $`s - \Delta - z`
  ({forward}`TauCeti.ParameterSymbol.leftInverseTerms_shiftedLaplacian_succ_eq_zero`), the
  correction terms vanish and the left parametrix is the inverse symbol alone.
* {forward}`TauCeti.ParameterSymbol.sharpTerms` applied to $`q` and $`p`: the terms
  $`c_k = \sum_{i + j + r = k} \operatorname{sharpTerm}(q_i, p_j, r)` of the formal composition of
  two expansions $`q \sim \sum_i q_i` and $`p \sim \sum_j p_j`.
* {forward}`TauCeti.ParameterSymbol.expansionLeftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.expansionRightInverseTerms`: the formal left and right inverses
  of an expansion $`a \sim \sum_j a_j`, with $`a_j` of order $`m - j` and $`a_0` elliptic with
  parameter. For a differential operator $`A` of order $`2` with symbol $`a_2 + a_1 + a_0`, the
  expansion of the symbol of $`A - z` is $`(a_2 - z, a_1, a_0, 0, \ldots)`. They are sequences of
  orders $`-m - k` starting from $`a_0^{-1}` whose formal composition with $`a` is the identity
  ({forward}`TauCeti.ParameterSymbol.sharpTerms_expansionLeftInverseTerms_succ` and its right-handed
  version), and they are the only such sequences
  ({forward}`TauCeti.ParameterSymbol.eq_expansionLeftInverseTerms_iff`,
  {forward}`TauCeti.ParameterSymbol.eq_expansionRightInverseTerms_iff`).
* {forward}`TauCeti.ParameterSymbol.expansionLeftInverseTerms_eq_leftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.expansionRightInverseTerms_eq_rightInverseTerms`: for the
  one-term expansion $`(a, 0, 0, \ldots)` of a single symbol $`a`, the formal inverses of the
  expansion are the parametrices
  {forward (full := TauCeti.ParameterSymbol.leftInverseTerms)}`leftInverseTerms` and
  {forward (full := TauCeti.ParameterSymbol.rightInverseTerms)}`rightInverseTerms` of $`a`.
* {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneous_expansionLeftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneous_expansionRightInverseTerms`: if each $`a_j`
  is jointly homogeneous of degree $`\mu - j` under $`(\xi, z) \mapsto (t \xi, t^2 z)`
  ({name}`TauCeti.ParameterSymbol.IsQuasiHomogeneous`), the $`k`-th term of either formal inverse is
  homogeneous of degree $`-\mu - k`. These are the jointly homogeneous terms of Seeley's resolvent
  symbol. The same holds for the composition terms
  ({forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneous.sharpTerm`,
  {forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneous.sharpTerms`) and for the parametrix of a
  single homogeneous symbol ({forward}`TauCeti.ParameterSymbol.isQuasiHomogeneous_leftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneous_rightInverseTerms`).
* {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_expansionLeftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_expansionRightInverseTerms`: the same at
  large frequencies. If each $`a_j` is quasi-homogeneous of degree $`\mu - j` above the radius $`R`
  ({name}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove`), the $`k`-th term of either formal
  inverse is quasi-homogeneous of degree $`-\mu - k` above every radius $`R' > R`. If $`0` is a
  spectral parameter, a quasi-homogeneous symbol of positive degree vanishes at $`(\xi, z) = (0, 0)`
  and is not elliptic with parameter. So for $`P` elliptic of order $`2` and $`z` near the closed
  negative real axis, the leading part $`p_2 - z` of the symbol of $`P - z` has to be modified near
  $`(\xi, z) = (0, 0)`; the formal inverse of the modified expansion consists of the terms of
  Seeley's resolvent parametrix in this cut-off form. The radius grows because frequency derivatives
  are only quasi-homogeneous above larger radii. The same holds for the composition terms
  ({forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove.sharpTerm`,
  {forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove.sharpTerms`) and for the parametrix of a
  single symbol ({forward}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_leftInverseTerms`,
  {forward}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_rightInverseTerms`).

The definition and closed form of {forward}`TauCeti.ParameterSymbol.sharpTerm` follow
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition")}`TauCeti.HomogeneousSymbol.sharpTerm`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Composition.SharpTerm")}`TauCeti.Symbol.sharpTerm`,
the formal composition of expansions {forward}`TauCeti.ParameterSymbol.sharpTerms` and its
recursions {forward}`TauCeti.ParameterSymbol.coefficient_sharpTerms_succ` and
{forward}`TauCeti.ParameterSymbol.coefficient_sharpTerms_succ'` follow
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition")}`TauCeti.ClassicalSymbol.sharpTerms`,
and the parametrix recursions adapt
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix")}`TauCeti.ClassicalSymbol.leftInverseTerms`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix")}`TauCeti.ClassicalSymbol.rightInverseTerms`
to the parameter-dependent class.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§9–11.
* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {m : ℝ}

/-! ### The terms of the formal composition -/

/-- The parameter-dependent symbol
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w b \circ \partial_x^w a` of order $`m' + m - k`,
the part of the formal composition $`b \# a` with {lean}`k` derivatives on each factor. It is
defined by the recursion $`\operatorname{sharpTerm}(b, a, 0) = b \circ a` and
$`\operatorname{sharpTerm}(b, a, k + 1) = \frac{-i}{k + 1} \sum_j \operatorname{sharpTerm}(\partial_{\xi_j} b, \partial_{x_j} a, k)`;
the closed form is {forward}`TauCeti.ParameterSymbol.coefficient_sharpTerm`. -/
def sharpTerm : {m' : ℝ} → ParameterSymbol n Λ W U m' → ParameterSymbol n Λ V W m → (k : ℕ) →
    ParameterSymbol n Λ V U (m' + m - k)
  | _, b, a, 0 => inclusion (by simp) (b.comp a)
  | _, b, a, k + 1 => (-Complex.I / (k + 1 : ℂ)) • ∑ j : Fin n,
      inclusion (by push_cast; linarith)
        ((b.frequencyDeriv (EuclideanSpace.single j 1)).sharpTerm
          (a.spatialDeriv (EuclideanSpace.single j 1)) k)

variable {m' : ℝ}

theorem sharpTerm_zero (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m) :
    b.sharpTerm a 0 = inclusion (by simp) (b.comp a) :=
  (rfl)

theorem sharpTerm_succ (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m) (k : ℕ) :
    b.sharpTerm a (k + 1) = (-Complex.I / (k + 1 : ℂ)) • ∑ j : Fin n,
      inclusion (by push_cast; linarith)
        ((b.frequencyDeriv (EuclideanSpace.single j 1)).sharpTerm
          (a.spatialDeriv (EuclideanSpace.single j 1)) k) :=
  (rfl)

/-- The term without derivatives is the pointwise composition. -/
@[simp]
theorem coefficient_sharpTerm_zero (b : ParameterSymbol n Λ W U m')
    (a : ParameterSymbol n Λ V W m) (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (b.sharpTerm a 0).coefficient p = b.coefficient p ∘L a.coefficient p := by
  simp [sharpTerm_zero]

/-- The coefficient of {lean}`sharpTerm b a k` only depends on the number {lean}`k` of derivatives,
not on how it is written. -/
private theorem coefficient_sharpTerm_congr {k k' : ℕ} (h : k = k')
    (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m) :
    (b.sharpTerm a k).coefficient = (b.sharpTerm a k').coefficient := by
  subst h
  rfl

/-- At a spectral parameter in {lean}`Λ`, a frequency derivative along a word of the frequency
derivative $`\partial_{\xi_j} b` is the frequency derivative of {lean}`b` along the word extended by
{lean}`j`. -/
private theorem coordinateDeriv_frequencyDeriv (b : ParameterSymbol n Λ W U m')
    (w : List (Fin n)) (j : Fin n) {x : CoordinateSpace n} {z : ℂ} (hz : z ∈ Λ) :
    coordinateDeriv w
        (fun η => (b.frequencyDeriv (EuclideanSpace.single j 1)).coefficient ((x, η), z)) =
      coordinateDeriv (w ++ [j]) (fun η => b.coefficient ((x, η), z)) :=
  coordinateDeriv_eq_append_singleton w j fun η => coefficient_frequencyDeriv b _ x η hz

/-- At a spectral parameter in {lean}`Λ`, a spatial derivative along a word of the spatial
derivative $`\partial_{x_j} a` is the spatial derivative of {lean}`a` along the word extended by
{lean}`j`.
-/
private theorem coordinateDeriv_spatialDeriv (a : ParameterSymbol n Λ V W m) (w : List (Fin n))
    (j : Fin n) {ξ : CoordinateSpace n} {z : ℂ} (hz : z ∈ Λ) :
    coordinateDeriv w
        (fun y => (a.spatialDeriv (EuclideanSpace.single j 1)).coefficient ((y, ξ), z)) =
      coordinateDeriv (w ++ [j]) (fun y => a.coefficient ((y, ξ), z)) :=
  coordinateDeriv_eq_append_singleton w j fun y => coefficient_spatialDeriv a _ y ξ hz

/-- *Closed form of the composition terms.* At a spectral parameter in {lean}`Λ`,
{lean}`sharpTerm b a k` is
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w b \circ \partial_x^w a`, the sum over the words
$`w` of length {lean}`k` in the coordinate directions. -/
theorem coefficient_sharpTerm (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m)
    (k : ℕ) (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (b.sharpTerm a k).coefficient ((x, ξ), z) =
      ((-Complex.I) ^ k / k.factorial : ℂ) • ∑ w : Fin k → Fin n,
        coordinateDeriv (List.ofFn w) (fun η => b.coefficient ((x, η), z)) ξ ∘L
          coordinateDeriv (List.ofFn w) (fun y => a.coefficient ((y, ξ), z)) x := by
  induction k generalizing m' b a with
  | zero => simp
  | succ k ih =>
    rw [sharpTerm_succ, coefficient_smul, Pi.smul_apply, coefficient_sum, Finset.sum_apply]
    simp only [coefficient_inclusion, ih, coordinateDeriv_frequencyDeriv _ _ _ hz,
      coordinateDeriv_spatialDeriv _ _ _ hz, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The composition terms vanish when the right factor is zero. -/
@[simp]
theorem sharpTerm_zero_right (b : ParameterSymbol n Λ W U m') (k : ℕ) :
    b.sharpTerm (0 : ParameterSymbol n Λ V W m) k = 0 := by
  induction k generalizing m' b with
  | zero => exact ext_of_mem fun x ξ z _ => by simp
  | succ k ih => simp [sharpTerm_succ, ih]

/-- The composition terms vanish when the left factor is zero. -/
@[simp]
theorem sharpTerm_zero_left (a : ParameterSymbol n Λ V W m) (k : ℕ) :
    (0 : ParameterSymbol n Λ W U m').sharpTerm a k = 0 := by
  induction k generalizing m' m a with
  | zero => exact ext_of_mem fun x ξ z _ => by simp
  | succ k ih => simp [sharpTerm_succ, ih]

/-- If the right factor does not depend on the position, the terms with derivatives vanish: only the
pointwise composition $`\operatorname{sharpTerm}(b, a, 0) = b \circ a` remains of the formal
composition. -/
theorem sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero (b : ParameterSymbol n Λ W U m')
    {a : ParameterSymbol n Λ V W m} (ha : ∀ v, a.spatialDeriv v = 0) (k : ℕ) :
    b.sharpTerm a (k + 1) = 0 := by
  simp [sharpTerm_succ, ha]

/-- If {lean}`b` is polynomial of degree less than {lean}`d` in the frequency, that is, its
frequency derivatives along all words of length {lean}`d` vanish, then the composition terms
{lean}`sharpTerm b a k` with $`k \ge d` vanish. -/
theorem coefficient_sharpTerm_eq_zero_of_coordinateDeriv_eq_zero {b : ParameterSymbol n Λ W U m'}
    {d : ℕ} (hb : ∀ x, ∀ z ∈ Λ, ∀ w : List (Fin n), w.length = d →
      coordinateDeriv w (fun η => b.coefficient ((x, η), z)) = 0)
    (a : ParameterSymbol n Λ V W m) {k : ℕ} (hk : d ≤ k) (x ξ : CoordinateSpace n) {z : ℂ}
    (hz : z ∈ Λ) : (b.sharpTerm a k).coefficient ((x, ξ), z) = 0 := by
  rw [coefficient_sharpTerm b a k x ξ hz, Finset.sum_eq_zero fun w _ => ?_, smul_zero]
  rw [← List.take_append_drop (k - d) (List.ofFn w), coordinateDeriv_append,
    hb x z hz _ (by simp; omega), coordinateDeriv_zero, Pi.zero_apply,
    ContinuousLinearMap.zero_comp]

/-- *Homogeneity of the composition terms.* If {lean}`b` and {lean}`a` are homogeneous of degrees
{lean}`μ'` and {lean}`μ` under $`(\xi, z) \mapsto (t \xi, t^2 z)`, the term {lean}`sharpTerm b a k`
is homogeneous of degree $`\mu' + \mu - k`. -/
theorem IsQuasiHomogeneous.sharpTerm {μ μ' : ℝ} {b : ParameterSymbol n Λ W U m'}
    {a : ParameterSymbol n Λ V W m} (hb : b.IsQuasiHomogeneous μ') (ha : a.IsQuasiHomogeneous μ)
    (k : ℕ) :
    (b.sharpTerm a k).IsQuasiHomogeneous (μ' + μ - k) := by
  induction k generalizing m' μ' b μ a with
  | zero =>
    rw [sharpTerm_zero]
    exact ((hb.comp ha).inclusion _).congr_degree (by simp)
  | succ k ih =>
    rw [sharpTerm_succ]
    refine (IsQuasiHomogeneous.sum fun j _ => ?_).smul _
    exact ((ih (hb.frequencyDeriv _) (ha.spatialDeriv _)).inclusion _).congr_degree
      (by push_cast; ring)

/-- *Homogeneity of the composition terms at large frequencies.* If {lean}`b` and {lean}`a` are
quasi-homogeneous of degrees {lean}`μ'` and {lean}`μ` above the radius {lean}`R`, the term
{lean}`sharpTerm b a k` is quasi-homogeneous of degree $`\mu' + \mu - k` above every larger radius
{lean}`R'`. The radius grows because a frequency derivative is only quasi-homogeneous above larger
radii ({name}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove.frequencyDeriv`). -/
theorem IsQuasiHomogeneousAbove.sharpTerm {μ μ' R R' : ℝ} {b : ParameterSymbol n Λ W U m'}
    {a : ParameterSymbol n Λ V W m} (hb : b.IsQuasiHomogeneousAbove μ' R)
    (ha : a.IsQuasiHomogeneousAbove μ R) (hR : R < R') (k : ℕ) :
    (b.sharpTerm a k).IsQuasiHomogeneousAbove (μ' + μ - k) R' := by
  induction k generalizing m' μ' b μ a R with
  | zero =>
    rw [sharpTerm_zero]
    exact (((hb.comp ha).mono hR.le).inclusion _).congr_degree (by simp)
  | succ k ih =>
    rw [sharpTerm_succ]
    refine (IsQuasiHomogeneousAbove.sum fun j _ => ?_).smul _
    have hR₁ : R < (R + R') / 2 := by linarith
    have hR₂ : (R + R') / 2 < R' := by linarith
    exact ((ih (hb.frequencyDeriv hR₁ _) ((ha.spatialDeriv _).mono hR₁.le) hR₂).inclusion
      _).congr_degree (by push_cast; ring)

/-! ### The formal composition of two expansions -/

section SharpTerms

/-- The terms $`c_k = \sum_{i + j + r = k} \operatorname{sharpTerm}(q_i, p_j, r)` of the formal
composition $`q \# p` of two expansions, with the terms $`q_i` of order $`m' - i` and $`p_j` of
order $`m - j`. The term $`c_k` has order $`m' + m - k`. -/
def sharpTerms (q : (i : ℕ) → ParameterSymbol n Λ W U (m' - i))
    (p : (j : ℕ) → ParameterSymbol n Λ V W (m - j)) (k : ℕ) :
    ParameterSymbol n Λ V U (m' + m - k) :=
  ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
    if h : i + j ≤ k then
      inclusion (by rw [Nat.cast_sub h]; push_cast; linarith) ((q i).sharpTerm (p j) (k - (i + j)))
    else 0

variable (q : (i : ℕ) → ParameterSymbol n Λ W U (m' - i))
  (p : (j : ℕ) → ParameterSymbol n Λ V W (m - j))

/-- The coefficient of $`c_k` is
$`\sum_{i + j \le k} \operatorname{sharpTerm}(q_i, p_j, k - i - j)`. -/
theorem coefficient_sharpTerms (k : ℕ) (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (sharpTerms q p k).coefficient x =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
        if i + j ≤ k then ((q i).sharpTerm (p j) (k - (i + j))).coefficient x else 0 := by
  simp only [sharpTerms, coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

@[simp]
theorem coefficient_sharpTerms_zero (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (sharpTerms q p 0).coefficient x = (q 0).coefficient x ∘L (p 0).coefficient x := by
  simp [coefficient_sharpTerms]

/-- The term $`c_{k+1}` of the formal composition is $`q_{k+1} \circ p_0` plus terms involving only
$`q_0, \ldots, q_k`. -/
theorem coefficient_sharpTerms_succ (k : ℕ) (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (sharpTerms q p (k + 1)).coefficient x =
      (q (k + 1)).coefficient x ∘L (p 0).coefficient x +
        ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 2),
          if i + j ≤ k + 1 then ((q i).sharpTerm (p j) (k + 1 - (i + j))).coefficient x
          else 0 := by
  rw [coefficient_sharpTerms, Finset.sum_range_succ, add_comm, Finset.sum_range_succ']
  congr 1
  rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), zero_add, ite_eq_left (by omega),
    coefficient_sharpTerm_congr (show k + 1 - (k + 1 + 0) = 0 by omega),
    coefficient_sharpTerm_zero]

/-- The term $`c_{k+1}` of the formal composition is $`q_0 \circ p_{k+1}` plus terms involving only
$`p_0, \ldots, p_k`. -/
theorem coefficient_sharpTerms_succ' (k : ℕ) (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (sharpTerms q p (k + 1)).coefficient x =
      (q 0).coefficient x ∘L (p (k + 1)).coefficient x +
        ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 2),
          if i + j ≤ k + 1 then ((q i).sharpTerm (p j) (k + 1 - (i + j))).coefficient x
          else 0 := by
  rw [coefficient_sharpTerms, Finset.sum_comm, Finset.sum_range_succ, add_comm,
    Finset.sum_range_succ']
  congr 1
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), zero_add, ite_eq_left (by omega),
    coefficient_sharpTerm_congr (show k + 1 - (0 + (k + 1)) = 0 by omega),
    coefficient_sharpTerm_zero]

/-- *Homogeneity of the formal composition.* If $`q_i` and $`p_j` are homogeneous of degrees
$`\mu' - i` and $`\mu - j`, the term $`c_k` of $`\operatorname{sharpTerms}(q, p)` is homogeneous of
degree $`\mu' + \mu - k`. -/
theorem IsQuasiHomogeneous.sharpTerms {μ μ' : ℝ} (hq : ∀ i, (q i).IsQuasiHomogeneous (μ' - i))
    (hp : ∀ j, (p j).IsQuasiHomogeneous (μ - j)) (k : ℕ) :
    (sharpTerms q p k).IsQuasiHomogeneous (μ' + μ - k) := by
  refine IsQuasiHomogeneous.sum fun i _ => IsQuasiHomogeneous.sum fun j _ => ?_
  split_ifs with h
  · exact (((hq i).sharpTerm (hp j) _).inclusion _).congr_degree
      (by rw [Nat.cast_sub h]; push_cast; ring)
  · exact isQuasiHomogeneous_zero

/-- *Homogeneity of the formal composition at large frequencies.* If $`q_i` and $`p_j` are
quasi-homogeneous of degrees $`\mu' - i` and $`\mu - j` above the radius {lean}`R`, the term $`c_k`
of {lean}`sharpTerms q p` is quasi-homogeneous of degree $`\mu' + \mu - k` above every larger radius
{lean}`R'`. -/
theorem IsQuasiHomogeneousAbove.sharpTerms {μ μ' R R' : ℝ}
    (hq : ∀ i, (q i).IsQuasiHomogeneousAbove (μ' - i) R)
    (hp : ∀ j, (p j).IsQuasiHomogeneousAbove (μ - j) R) (hR : R < R') (k : ℕ) :
    (sharpTerms q p k).IsQuasiHomogeneousAbove (μ' + μ - k) R' := by
  refine IsQuasiHomogeneousAbove.sum fun i _ => IsQuasiHomogeneousAbove.sum fun j _ => ?_
  split_ifs with h
  · exact (((hq i).sharpTerm (hp j) hR _).inclusion _).congr_degree
      (by rw [Nat.cast_sub h]; push_cast; ring)
  · exact isQuasiHomogeneousAbove_zero

end SharpTerms

/-! ### The formal parametrix -/

section Parametrix

variable [CompleteSpace V]

/-- The orders of the summands in the recursion for the left parametrix. -/
private theorem leftInverseTerms_order_le (N : ℕ) (j : Fin (N + 1)) :
    -m - (j : ℕ) + m - ((N + 1 - j : ℕ) : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

/-- The terms $`b_0, b_1, \ldots` of the formal left parametrix of a symbol {lean}`a` of order
{lean}`m` elliptic with parameter, with $`b_j` of order $`-m - j`: $`b_0 = a^{-1}` and
$`b_{N+1} = -\left(\sum_{j \le N} \operatorname{sharpTerm}(b_j, a, N + 1 - j)\right) \circ a^{-1}`.
They solve the formal composition equations
$`\sum_{j + k = N} \operatorname{sharpTerm}(b_j, a, k) = \delta_{N,0}`
({forward}`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_leftInverseTerms`). -/
def leftInverseTerms (a : ParameterSymbol n Λ V W m) (ha : a.IsElliptic) :
    (N : ℕ) → ParameterSymbol n Λ W V (-m - N)
  | 0 => inclusion (by simp) (a.inverse ha)
  | N + 1 => inclusion (le_of_eq (by push_cast; ring))
      (-((∑ j : Fin (N + 1), inclusion (leftInverseTerms_order_le N j)
        ((leftInverseTerms a ha j).sharpTerm a (N + 1 - j))).comp (a.inverse ha)))
decreasing_by exact j.isLt

variable {a : ParameterSymbol n Λ V W m}

/-- The leading term of the left parametrix is the inverse symbol. -/
@[simp]
theorem coefficient_leftInverseTerms_zero (ha : a.IsElliptic)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.leftInverseTerms ha 0).coefficient p = (a.coefficient p).inverse := by
  simp [leftInverseTerms]

theorem coefficient_leftInverseTerms_succ (ha : a.IsElliptic) (N : ℕ)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.leftInverseTerms ha (N + 1)).coefficient p =
      -((∑ j ∈ range (N + 1),
          ((a.leftInverseTerms ha j).sharpTerm a (N + 1 - j)).coefficient p) ∘L
        (a.coefficient p).inverse) := by
  rw [leftInverseTerms]
  simp [Fin.sum_univ_eq_sum_range
    (fun j => ((a.leftInverseTerms ha j).sharpTerm a (N + 1 - j)).coefficient p)]

/-- *The formal left parametrix with parameter.* For a symbol {lean}`a` of order {lean}`m` elliptic
with parameter, the symbols $`b_j` given by {lean}`a.leftInverseTerms ha` at $`j` of order $`-m - j`
solve the formal composition equations: $`\sum_{j + k = N} \operatorname{sharpTerm}(b_j, a, k)` is
the identity for $`N = 0` and vanishes for $`N \ge 1`, at every spectral parameter in {lean}`Λ`. -/
theorem sum_coefficient_sharpTerm_leftInverseTerms (ha : a.IsElliptic) (N : ℕ)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ∑ j ∈ range (N + 1),
        ((a.leftInverseTerms ha j).sharpTerm a (N - j)).coefficient ((x, ξ), z) =
      if N = 0 then ContinuousLinearMap.id ℂ V else 0 := by
  have h := (ha.isInvertible x ξ z hz).inverse_comp_self
  rcases N with _ | N
  · simpa using h
  rw [Finset.sum_range_succ, coefficient_sharpTerm_congr (Nat.sub_self (N + 1))]
  simp [coefficient_leftInverseTerms_succ, ContinuousLinearMap.comp_assoc, h]

/-- The orders of the summands in the recursion for the right parametrix. -/
private theorem rightInverseTerms_order_le (N : ℕ) (j : Fin (N + 1)) :
    m + (-m - (j : ℕ)) - ((N + 1 - j : ℕ) : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

variable (a) in
/-- The terms $`b_0, b_1, \ldots` of the formal right parametrix of a symbol {lean}`a` of order
{lean}`m` elliptic with parameter, with $`b_j` of order $`-m - j`: $`b_0 = a^{-1}` and
$`b_{N+1} = -a^{-1} \circ \sum_{j \le N} \operatorname{sharpTerm}(a, b_j, N + 1 - j)`. They solve
the formal composition equations
$`\sum_{j + k = N} \operatorname{sharpTerm}(a, b_j, k) = \delta_{N,0}`
({forward}`TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightInverseTerms`). -/
def rightInverseTerms (ha : a.IsElliptic) : (N : ℕ) → ParameterSymbol n Λ W V (-m - N)
  | 0 => inclusion (by simp) (a.inverse ha)
  | N + 1 => inclusion (le_of_eq (by push_cast; ring))
      (-((a.inverse ha).comp (∑ j : Fin (N + 1), inclusion (rightInverseTerms_order_le N j)
        (a.sharpTerm (rightInverseTerms ha j) (N + 1 - j)))))
decreasing_by exact j.isLt

/-- The leading term of the right parametrix is the inverse symbol. -/
@[simp]
theorem coefficient_rightInverseTerms_zero (ha : a.IsElliptic)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.rightInverseTerms ha 0).coefficient p = (a.coefficient p).inverse := by
  simp [rightInverseTerms]

theorem coefficient_rightInverseTerms_succ (ha : a.IsElliptic) (N : ℕ)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.rightInverseTerms ha (N + 1)).coefficient p =
      -((a.coefficient p).inverse ∘L
        ∑ j ∈ range (N + 1),
          (a.sharpTerm (a.rightInverseTerms ha j) (N + 1 - j)).coefficient p) := by
  rw [rightInverseTerms]
  simp [Fin.sum_univ_eq_sum_range
    (fun j => (a.sharpTerm (a.rightInverseTerms ha j) (N + 1 - j)).coefficient p)]

/-- *The formal right parametrix with parameter.* For a symbol {lean}`a` of order {lean}`m` elliptic
with parameter, the symbols $`b_j` given by {lean}`a.rightInverseTerms ha` at $`j` of order
$`-m - j` solve the formal composition equations:
$`\sum_{j + k = N} \operatorname{sharpTerm}(a, b_j, k)` is the identity for $`N = 0` and vanishes
for $`N \ge 1`, at every spectral parameter in {lean}`Λ`. -/
theorem sum_coefficient_sharpTerm_rightInverseTerms (ha : a.IsElliptic) (N : ℕ)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ∑ j ∈ range (N + 1),
        (a.sharpTerm (a.rightInverseTerms ha j) (N - j)).coefficient ((x, ξ), z) =
      if N = 0 then ContinuousLinearMap.id ℂ W else 0 := by
  have h := (ha.isInvertible x ξ z hz).self_comp_inverse
  rcases N with _ | N
  · simpa using h
  rw [Finset.sum_range_succ, coefficient_sharpTerm_congr (Nat.sub_self (N + 1))]
  simp [coefficient_rightInverseTerms_succ, ← ContinuousLinearMap.comp_assoc, h]

/-- For a symbol that does not depend on the position, the correction terms of the left
parametrix vanish: it consists of the inverse symbol alone. -/
theorem leftInverseTerms_succ_eq_zero_of_spatialDeriv_eq_zero (ha : a.IsElliptic)
    (h : ∀ v, a.spatialDeriv v = 0) (N : ℕ) : a.leftInverseTerms ha (N + 1) = 0 := by
  refine ext_of_mem fun x ξ z _ => ?_
  have hterm : ∀ j ∈ range (N + 1),
      ((a.leftInverseTerms ha j).sharpTerm a (N + 1 - j)).coefficient ((x, ξ), z) = 0 :=
    fun j hj => by
      rw [coefficient_sharpTerm_congr (show N + 1 - j = N - j + 1 by grind),
        sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero _ h]
      simp
  simp [coefficient_leftInverseTerms_succ, Finset.sum_eq_zero hterm]

/-- For the symbol of $`s - \Delta - z`, which does not depend on the position, the correction terms
of the left parametrix vanish: it consists of the resolvent symbol $`((s + \|\xi\|^2) - z)^{-1}`
alone ({name}`TauCeti.ParameterSymbol.coefficient_inverse_shiftedLaplacian`). -/
theorem leftInverseTerms_shiftedLaplacian_succ_eq_zero {s : ℝ}
    (h : (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic) (N : ℕ) :
    (shiftedLaplacian V s).leftInverseTerms h (N + 1) = 0 :=
  leftInverseTerms_succ_eq_zero_of_spatialDeriv_eq_zero h (spatialDeriv_shiftedLaplacian s) N

end Parametrix

/-! ### The formal left and right inverses of an expansion -/

section ExpansionParametrix

variable [CompleteSpace V] (a : (j : ℕ) → ParameterSymbol n Λ V W (m - j)) (ha : (a 0).IsElliptic)

/-- The terms $`q_k` of order $`-m - k` of the formal left inverse of an expansion
$`a \sim \sum_j a_j` whose leading term is elliptic with parameter: $`q_0 = a_0^{-1}` and, for
$`k \ge 0`, $`q_{k+1} = -\left(\sum' \operatorname{sharpTerm}(q_i, a_j, r)\right) \circ a_0^{-1}`,
where the sum runs over the terms of $`c_{k+1}` in {name}`sharpTerms` applied to $`q` and $`a` other
than $`q_{k+1} \circ a_0`. -/
def expansionLeftInverseTerms : (k : ℕ) → ParameterSymbol n Λ W V (-m - k)
  | 0 => inclusion (by simp) ((a 0).inverse ha)
  | k + 1 => inclusion (by push_cast; linarith) (-((∑ i ∈ (range (k + 1)).attach,
      ∑ j ∈ range (k + 2), if h : (i : ℕ) + j ≤ k + 1 then
        inclusion (m' := -(k + 1 : ℕ)) (by rw [Nat.cast_sub h]; push_cast; linarith)
          ((expansionLeftInverseTerms i).sharpTerm (a j) (k + 1 - (i + j)))
      else 0).comp ((a 0).inverse ha)))
  decreasing_by exact Finset.mem_range.1 i.property

@[simp]
theorem coefficient_expansionLeftInverseTerms_zero
    (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (expansionLeftInverseTerms a ha 0).coefficient x = ((a 0).coefficient x).inverse := by
  rw [expansionLeftInverseTerms]
  simp

/-- The recursion defining the formal left inverse of an expansion. -/
theorem coefficient_expansionLeftInverseTerms_succ (k : ℕ)
    (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (expansionLeftInverseTerms a ha (k + 1)).coefficient x =
      -((∑ i ∈ range (k + 1), ∑ j ∈ range (k + 2),
        if i + j ≤ k + 1 then ((expansionLeftInverseTerms a ha i).sharpTerm (a j)
          (k + 1 - (i + j))).coefficient x else 0) ∘L ((a 0).coefficient x).inverse) := by
  rw [expansionLeftInverseTerms]
  simp only [coefficient_inclusion, coefficient_neg, coefficient_comp, coefficient_inverse,
    Pi.neg_apply, coefficient_sum, Finset.sum_apply]
  congr 2
  rw [← Finset.sum_attach (range (k + 1)) fun i => ∑ j ∈ range (k + 2),
    if i + j ≤ k + 1 then
      ((expansionLeftInverseTerms a ha i).sharpTerm (a j) (k + 1 - (i + j))).coefficient x
    else 0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- *The formal left inverse of an expansion.* The leading term of
{lean}`sharpTerms (expansionLeftInverseTerms a ha) a` is the identity at every spectral parameter in
{lean}`Λ`. -/
theorem coefficient_sharpTerms_expansionLeftInverseTerms_zero (x ξ : CoordinateSpace n) {z : ℂ}
    (hz : z ∈ Λ) :
    (sharpTerms (expansionLeftInverseTerms a ha) a 0).coefficient ((x, ξ), z) =
      ContinuousLinearMap.id ℂ V := by
  simp [(ha.isInvertible x ξ z hz).inverse_comp_self]

/-- *The formal left inverse of an expansion.* All terms of
{lean}`sharpTerms (expansionLeftInverseTerms a ha) a` after the leading one vanish. -/
@[simp]
theorem sharpTerms_expansionLeftInverseTerms_succ (k : ℕ) :
    sharpTerms (expansionLeftInverseTerms a ha) a (k + 1) = 0 :=
  ext_of_mem fun x ξ z hz => by
    rw [coefficient_sharpTerms_succ, coefficient_expansionLeftInverseTerms_succ,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      (ha.isInvertible x ξ z hz).inverse_comp_self]
    simp

/-- *Uniqueness of the formal left inverse.* A sequence {lean}`q` of parameter-dependent symbols is
the formal left inverse of the expansion {lean}`a` exactly when the formal composition
{lean}`sharpTerms q a` is the identity. -/
theorem eq_expansionLeftInverseTerms_iff {q : (i : ℕ) → ParameterSymbol n Λ W V (-m - i)} :
    q = expansionLeftInverseTerms a ha ↔
      (∀ x ξ, ∀ z ∈ Λ, (sharpTerms q a 0).coefficient ((x, ξ), z) = ContinuousLinearMap.id ℂ V) ∧
        ∀ k, sharpTerms q a (k + 1) = 0 := by
  refine ⟨?_, fun ⟨h0, hsucc⟩ => funext fun k => ?_⟩
  · rintro rfl
    exact ⟨fun x ξ z hz => coefficient_sharpTerms_expansionLeftInverseTerms_zero a ha x ξ hz,
      sharpTerms_expansionLeftInverseTerms_succ a ha⟩
  induction k using Nat.strong_induction_on with | _ k ih
  refine ext_of_mem fun x ξ z hz => ?_
  have hinv := ha.isInvertible x ξ z hz
  -- In both cases `q k ∘ a₀` is determined by the earlier terms; compose with `a₀⁻¹`.
  rw [← ContinuousLinearMap.comp_id ((q k).coefficient ((x, ξ), z)), ← hinv.self_comp_inverse,
    ← ContinuousLinearMap.comp_assoc]
  cases k with
  | zero =>
    have h := h0 x ξ z hz
    rw [coefficient_sharpTerms_zero] at h
    simp [h]
  | succ k =>
    have h := congrArg (fun c => c.coefficient ((x, ξ), z)) (hsucc k)
    simp only [coefficient_sharpTerms_succ, coefficient_zero, Pi.zero_apply] at h
    rw [eq_neg_of_add_eq_zero_left h, coefficient_expansionLeftInverseTerms_succ,
      ContinuousLinearMap.neg_comp]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (by simpa using Finset.mem_range.1 hi)]

/-- *Homogeneity of the formal left inverse.* If each term $`a_j` is homogeneous of degree
$`\mu - j` under $`(\xi, z) \mapsto (t \xi, t^2 z)`, the term $`q_k` of the formal left inverse is
homogeneous of degree $`-\mu - k`. For $`a = \|\xi\|^2 - z` these are the jointly homogeneous terms
of the resolvent symbol. -/
theorem isQuasiHomogeneous_expansionLeftInverseTerms {μ : ℝ}
    (hhom : ∀ j, (a j).IsQuasiHomogeneous (μ - j)) (k : ℕ) :
    (expansionLeftInverseTerms a ha k).IsQuasiHomogeneous (-μ - k) := by
  induction k using Nat.strong_induction_on with | _ k ih
  cases k with
  | zero =>
    rw [expansionLeftInverseTerms]
    exact (((hhom 0).inverse ha).inclusion _).congr_degree (by simp)
  | succ k =>
    rw [expansionLeftInverseTerms]
    refine IsQuasiHomogeneous.inclusion (IsQuasiHomogeneous.neg ?_) _
    refine (IsQuasiHomogeneous.comp (μ' := -((k + 1 : ℕ) : ℝ))
      (IsQuasiHomogeneous.sum fun i _ => IsQuasiHomogeneous.sum fun j _ => ?_)
      ((hhom 0).inverse ha)).congr_degree (by push_cast; ring)
    split_ifs with h
    · exact (((ih i (Finset.mem_range.1 i.property)).sharpTerm (hhom j) _).inclusion _).congr_degree
        (by rw [Nat.cast_sub h]; push_cast; ring)
    · exact isQuasiHomogeneous_zero

/-- *Homogeneity of the formal left inverse at large frequencies.* If each term $`a_j` is
quasi-homogeneous of degree $`\mu - j` above the radius {lean}`R`, the term $`q_k` of the formal
left inverse is quasi-homogeneous of degree $`-\mu - k` above every larger radius {lean}`R'`. These
are the terms of Seeley's resolvent parametrix cut off near $`(\xi, z) = (0, 0)`, the form in which
the Balakrishnan integral of their asymptotic sum is classical
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Balakrishnan")}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`).
-/
theorem isQuasiHomogeneousAbove_expansionLeftInverseTerms {μ R R' : ℝ}
    (hhom : ∀ j, (a j).IsQuasiHomogeneousAbove (μ - j) R) (hR : R < R') (k : ℕ) :
    (expansionLeftInverseTerms a ha k).IsQuasiHomogeneousAbove (-μ - k) R' := by
  induction k using Nat.strong_induction_on generalizing R' with | _ k ih
  cases k with
  | zero =>
    rw [expansionLeftInverseTerms]
    exact ((((hhom 0).inverse ha).mono hR.le).inclusion _).congr_degree (by simp)
  | succ k =>
    rw [expansionLeftInverseTerms]
    have hR₁ : R < (R + R') / 2 := by linarith
    have hR₂ : (R + R') / 2 < R' := by linarith
    refine IsQuasiHomogeneousAbove.inclusion (IsQuasiHomogeneousAbove.neg ?_) _
    refine (IsQuasiHomogeneousAbove.comp (μ' := -((k + 1 : ℕ) : ℝ))
      (IsQuasiHomogeneousAbove.sum fun i _ => IsQuasiHomogeneousAbove.sum fun j _ => ?_)
      (((hhom 0).inverse ha).mono hR.le)).congr_degree (by push_cast; ring)
    split_ifs with h
    · exact (((ih i (Finset.mem_range.1 i.property) hR₁).sharpTerm ((hhom j).mono hR₁.le) hR₂
        _).inclusion _).congr_degree (by rw [Nat.cast_sub h]; push_cast; ring)
    · exact isQuasiHomogeneousAbove_zero

/-- The terms $`q_k` of order $`-m - k` of the formal right inverse of an expansion
$`a \sim \sum_i a_i` whose leading term is elliptic with parameter: $`q_0 = a_0^{-1}` and, for
$`k \ge 0`, $`q_{k+1} = -a_0^{-1} \circ \sum' \operatorname{sharpTerm}(a_i, q_j, r)`, where the sum
runs over the terms of $`c_{k+1}` in {name}`sharpTerms` applied to $`a` and $`q` other than
$`a_0 \circ q_{k+1}`. -/
def expansionRightInverseTerms : (k : ℕ) → ParameterSymbol n Λ W V (-m - k)
  | 0 => inclusion (by simp) ((a 0).inverse ha)
  | k + 1 => inclusion (by push_cast; linarith) (-(((a 0).inverse ha).comp
      (∑ j ∈ (range (k + 1)).attach, ∑ i ∈ range (k + 2), if h : i + (j : ℕ) ≤ k + 1 then
        inclusion (m' := -(k + 1 : ℕ)) (by rw [Nat.cast_sub h]; push_cast; linarith)
          ((a i).sharpTerm (expansionRightInverseTerms j) (k + 1 - (i + j)))
      else 0)))
  decreasing_by exact Finset.mem_range.1 j.property

@[simp]
theorem coefficient_expansionRightInverseTerms_zero
    (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (expansionRightInverseTerms a ha 0).coefficient x = ((a 0).coefficient x).inverse := by
  rw [expansionRightInverseTerms]
  simp

/-- The recursion defining the formal right inverse of an expansion. -/
theorem coefficient_expansionRightInverseTerms_succ (k : ℕ)
    (x : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (expansionRightInverseTerms a ha (k + 1)).coefficient x =
      -(((a 0).coefficient x).inverse ∘L ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 2),
        if i + j ≤ k + 1 then ((a i).sharpTerm (expansionRightInverseTerms a ha j)
          (k + 1 - (i + j))).coefficient x else 0) := by
  rw [expansionRightInverseTerms]
  simp only [coefficient_inclusion, coefficient_neg, coefficient_comp, coefficient_inverse,
    Pi.neg_apply, coefficient_sum, Finset.sum_apply]
  congr 2
  rw [← Finset.sum_attach (range (k + 1)) fun j => ∑ i ∈ range (k + 2),
    if i + j ≤ k + 1 then
      ((a i).sharpTerm (expansionRightInverseTerms a ha j) (k + 1 - (i + j))).coefficient x
    else 0]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- *The formal right inverse of an expansion.* The leading term of
{lean}`sharpTerms a (expansionRightInverseTerms a ha)` is the identity at every spectral parameter
in {lean}`Λ`. -/
theorem coefficient_sharpTerms_expansionRightInverseTerms_zero (x ξ : CoordinateSpace n) {z : ℂ}
    (hz : z ∈ Λ) :
    (sharpTerms a (expansionRightInverseTerms a ha) 0).coefficient ((x, ξ), z) =
      ContinuousLinearMap.id ℂ W := by
  simp [(ha.isInvertible x ξ z hz).self_comp_inverse]

/-- *The formal right inverse of an expansion.* All terms of
{lean}`sharpTerms a (expansionRightInverseTerms a ha)` after the leading one vanish. -/
@[simp]
theorem sharpTerms_expansionRightInverseTerms_succ (k : ℕ) :
    sharpTerms a (expansionRightInverseTerms a ha) (k + 1) = 0 :=
  ext_of_mem fun x ξ z hz => by
    rw [coefficient_sharpTerms_succ', coefficient_expansionRightInverseTerms_succ,
      ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
      (ha.isInvertible x ξ z hz).self_comp_inverse]
    simp

/-- *Uniqueness of the formal right inverse.* A sequence {lean}`q` of parameter-dependent symbols is
the formal right inverse of the expansion {lean}`a` exactly when the formal composition
{lean}`sharpTerms a q` is the identity. -/
theorem eq_expansionRightInverseTerms_iff {q : (j : ℕ) → ParameterSymbol n Λ W V (-m - j)} :
    q = expansionRightInverseTerms a ha ↔
      (∀ x ξ, ∀ z ∈ Λ, (sharpTerms a q 0).coefficient ((x, ξ), z) = ContinuousLinearMap.id ℂ W) ∧
        ∀ k, sharpTerms a q (k + 1) = 0 := by
  refine ⟨?_, fun ⟨h0, hsucc⟩ => funext fun k => ?_⟩
  · rintro rfl
    exact ⟨fun x ξ z hz => coefficient_sharpTerms_expansionRightInverseTerms_zero a ha x ξ hz,
      sharpTerms_expansionRightInverseTerms_succ a ha⟩
  induction k using Nat.strong_induction_on with | _ k ih
  refine ext_of_mem fun x ξ z hz => ?_
  have hinv := ha.isInvertible x ξ z hz
  -- In both cases `a₀ ∘ q k` is determined by the earlier terms; compose with `a₀⁻¹`.
  rw [← ContinuousLinearMap.id_comp ((q k).coefficient ((x, ξ), z)), ← hinv.inverse_comp_self,
    ContinuousLinearMap.comp_assoc]
  cases k with
  | zero =>
    have h := h0 x ξ z hz
    rw [coefficient_sharpTerms_zero] at h
    simp [h]
  | succ k =>
    have h := congrArg (fun c => c.coefficient ((x, ξ), z)) (hsucc k)
    simp only [coefficient_sharpTerms_succ', coefficient_zero, Pi.zero_apply] at h
    rw [eq_neg_of_add_eq_zero_left h, coefficient_expansionRightInverseTerms_succ,
      ContinuousLinearMap.comp_neg]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (by simpa using Finset.mem_range.1 hj)]

/-- *Homogeneity of the formal right inverse.* If each term $`a_i` is homogeneous of degree
$`\mu - i` under $`(\xi, z) \mapsto (t \xi, t^2 z)`, the term $`q_k` of the formal right inverse is
homogeneous of degree $`-\mu - k`. -/
theorem isQuasiHomogeneous_expansionRightInverseTerms {μ : ℝ}
    (hhom : ∀ i, (a i).IsQuasiHomogeneous (μ - i)) (k : ℕ) :
    (expansionRightInverseTerms a ha k).IsQuasiHomogeneous (-μ - k) := by
  induction k using Nat.strong_induction_on with | _ k ih
  cases k with
  | zero =>
    rw [expansionRightInverseTerms]
    exact (((hhom 0).inverse ha).inclusion _).congr_degree (by simp)
  | succ k =>
    rw [expansionRightInverseTerms]
    refine IsQuasiHomogeneous.inclusion (IsQuasiHomogeneous.neg ?_) _
    refine (((hhom 0).inverse ha).comp (μ := -((k + 1 : ℕ) : ℝ))
      (IsQuasiHomogeneous.sum fun j _ => IsQuasiHomogeneous.sum fun i _ => ?_)).congr_degree
      (by push_cast; ring)
    split_ifs with h
    · exact (((hhom i).sharpTerm (ih j (Finset.mem_range.1 j.property)) _).inclusion _).congr_degree
        (by rw [Nat.cast_sub h]; push_cast; ring)
    · exact isQuasiHomogeneous_zero

/-- *Homogeneity of the formal right inverse at large frequencies.* If each term $`a_i` is
quasi-homogeneous of degree $`\mu - i` above the radius {lean}`R`, the term $`q_k` of the formal
right inverse is quasi-homogeneous of degree $`-\mu - k` above every larger radius {lean}`R'`. -/
theorem isQuasiHomogeneousAbove_expansionRightInverseTerms {μ R R' : ℝ}
    (hhom : ∀ i, (a i).IsQuasiHomogeneousAbove (μ - i) R) (hR : R < R') (k : ℕ) :
    (expansionRightInverseTerms a ha k).IsQuasiHomogeneousAbove (-μ - k) R' := by
  induction k using Nat.strong_induction_on generalizing R' with | _ k ih
  cases k with
  | zero =>
    rw [expansionRightInverseTerms]
    exact ((((hhom 0).inverse ha).mono hR.le).inclusion _).congr_degree (by simp)
  | succ k =>
    rw [expansionRightInverseTerms]
    have hR₁ : R < (R + R') / 2 := by linarith
    have hR₂ : (R + R') / 2 < R' := by linarith
    refine IsQuasiHomogeneousAbove.inclusion (IsQuasiHomogeneousAbove.neg ?_) _
    refine ((((hhom 0).inverse ha).mono hR.le).comp (μ := -((k + 1 : ℕ) : ℝ))
      (IsQuasiHomogeneousAbove.sum fun j _ =>
        IsQuasiHomogeneousAbove.sum fun i _ => ?_)).congr_degree (by push_cast; ring)
    split_ifs with h
    · exact ((((hhom i).mono hR₁.le).sharpTerm (ih j (Finset.mem_range.1 j.property) hR₁) hR₂
        _).inclusion _).congr_degree (by rw [Nat.cast_sub h]; push_cast; ring)
    · exact isQuasiHomogeneousAbove_zero

end ExpansionParametrix

/-! ### Single symbols as one-term expansions -/

section OneTermExpansion

variable [CompleteSpace V] {a : ParameterSymbol n Λ V W m} (ha : a.IsElliptic)
  {e : (j : ℕ) → ParameterSymbol n Λ V W (m - j)} (he : (e 0).IsElliptic)

/-- *The parametrix of a single symbol.* For the one-term expansion $`e = (a, 0, 0, \ldots)` of a
symbol {lean}`a` elliptic with parameter, the formal left inverse of the expansion is the left
parametrix {name}`TauCeti.ParameterSymbol.leftInverseTerms` of {lean}`a`. -/
theorem expansionLeftInverseTerms_eq_leftInverseTerms (h₀ : (e 0).coefficient = a.coefficient)
    (h₁ : ∀ j, e (j + 1) = 0) : expansionLeftInverseTerms e he = a.leftInverseTerms ha := by
  refine ((eq_expansionLeftInverseTerms_iff e he).2 ⟨fun x ξ z hz => ?_, fun k => ?_⟩).symm
  · simp [h₀, (ha.isInvertible x ξ z hz).inverse_comp_self]
  refine ext_of_mem fun x ξ z hz => ?_
  have h := sum_coefficient_sharpTerm_leftInverseTerms ha (k + 1) x ξ hz
  rw [ite_eq_right k.succ_ne_zero] at h
  rw [coefficient_sharpTerms, coefficient_zero, Pi.zero_apply]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans h
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp [h₁], zero_add,
    ite_eq_left (by have := Finset.mem_range.1 hi; omega), coefficient_sharpTerm _ _ _ _ _ hz,
    coefficient_sharpTerm _ _ _ _ _ hz, h₀, add_zero]

/-- *The parametrix of a single symbol.* For the one-term expansion $`e = (a, 0, 0, \ldots)` of a
symbol {lean}`a` elliptic with parameter, the formal right inverse of the expansion is the right
parametrix {name}`TauCeti.ParameterSymbol.rightInverseTerms` of {lean}`a`. -/
theorem expansionRightInverseTerms_eq_rightInverseTerms (h₀ : (e 0).coefficient = a.coefficient)
    (h₁ : ∀ j, e (j + 1) = 0) : expansionRightInverseTerms e he = a.rightInverseTerms ha := by
  refine ((eq_expansionRightInverseTerms_iff e he).2 ⟨fun x ξ z hz => ?_, fun k => ?_⟩).symm
  · simp [h₀, (ha.isInvertible x ξ z hz).self_comp_inverse]
  refine ext_of_mem fun x ξ z hz => ?_
  have h := sum_coefficient_sharpTerm_rightInverseTerms ha (k + 1) x ξ hz
  rw [ite_eq_right k.succ_ne_zero] at h
  rw [coefficient_sharpTerms, coefficient_zero, Pi.zero_apply, Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [h₁], zero_add]
  refine (Finset.sum_congr rfl fun j hj => ?_).trans h
  rw [ite_eq_left (by have := Finset.mem_range.1 hj; omega), coefficient_sharpTerm _ _ _ _ _ hz,
    coefficient_sharpTerm _ _ _ _ _ hz, h₀, zero_add]

omit [CompleteSpace V] in
include ha in
/-- A symbol of order {lean}`m` is the one-term expansion $`(a, 0, 0, \ldots)`, elliptic with
parameter and homogeneous, or homogeneous above a radius, whenever {lean}`a` is. -/
private theorem exists_oneTermExpansion :
    ∃ (e : (j : ℕ) → ParameterSymbol n Λ V W (m - j)) (_ : (e 0).IsElliptic),
      (e 0).coefficient = a.coefficient ∧ (∀ j, e (j + 1) = 0) ∧
        (∀ μ, a.IsQuasiHomogeneous μ → ∀ j, (e j).IsQuasiHomogeneous (μ - j)) ∧
        ∀ μ R, a.IsQuasiHomogeneousAbove μ R → ∀ j, (e j).IsQuasiHomogeneousAbove (μ - j) R := by
  refine ⟨fun j => if h : j = 0 then inclusion (by simp [h]) a else 0,
    ⟨fun x ξ z hz => by simpa using ha.isInvertible x ξ z hz,
      fun K hK => by simpa using ha.exists_bound K hK⟩, by simp, by simp, fun μ hμ j => ?_,
    fun μ R hμ j => ?_⟩
  · rcases j with _ | j
    · simpa using hμ
    · simp
  · rcases j with _ | j
    · simpa using hμ
    · simp

/-- *Homogeneity of the left parametrix.* If {lean}`a` is homogeneous of degree {lean}`μ` under
$`(\xi, z) \mapsto (t \xi, t^2 z)`, the term $`b_k` of its left parametrix is homogeneous of degree
$`-\mu - k`. -/
theorem isQuasiHomogeneous_leftInverseTerms {μ : ℝ} (hμ : a.IsQuasiHomogeneous μ) (k : ℕ) :
    (a.leftInverseTerms ha k).IsQuasiHomogeneous (-μ - k) := by
  obtain ⟨e, he, h₀, h₁, hhom, -⟩ := exists_oneTermExpansion ha
  rw [← expansionLeftInverseTerms_eq_leftInverseTerms ha he h₀ h₁]
  exact isQuasiHomogeneous_expansionLeftInverseTerms e he (hhom μ hμ) k

/-- *Homogeneity of the right parametrix.* If {lean}`a` is homogeneous of degree {lean}`μ` under
$`(\xi, z) \mapsto (t \xi, t^2 z)`, the term $`b_k` of its right parametrix is homogeneous of degree
$`-\mu - k`. -/
theorem isQuasiHomogeneous_rightInverseTerms {μ : ℝ} (hμ : a.IsQuasiHomogeneous μ) (k : ℕ) :
    (a.rightInverseTerms ha k).IsQuasiHomogeneous (-μ - k) := by
  obtain ⟨e, he, h₀, h₁, hhom, -⟩ := exists_oneTermExpansion ha
  rw [← expansionRightInverseTerms_eq_rightInverseTerms ha he h₀ h₁]
  exact isQuasiHomogeneous_expansionRightInverseTerms e he (hhom μ hμ) k

/-- *Homogeneity of the left parametrix at large frequencies.* If {lean}`a` is quasi-homogeneous of
degree {lean}`μ` above the radius {lean}`R`, the term $`b_k` of its left parametrix is
quasi-homogeneous of degree $`-\mu - k` above every larger radius {lean}`R'`. -/
theorem isQuasiHomogeneousAbove_leftInverseTerms {μ R R' : ℝ}
    (hμ : a.IsQuasiHomogeneousAbove μ R) (hR : R < R') (k : ℕ) :
    (a.leftInverseTerms ha k).IsQuasiHomogeneousAbove (-μ - k) R' := by
  obtain ⟨e, he, h₀, h₁, -, hhom⟩ := exists_oneTermExpansion ha
  rw [← expansionLeftInverseTerms_eq_leftInverseTerms ha he h₀ h₁]
  exact isQuasiHomogeneousAbove_expansionLeftInverseTerms e he (hhom μ R hμ) hR k

/-- *Homogeneity of the right parametrix at large frequencies.* If {lean}`a` is quasi-homogeneous of
degree {lean}`μ` above the radius {lean}`R`, the term $`b_k` of its right parametrix is
quasi-homogeneous of degree $`-\mu - k` above every larger radius {lean}`R'`. -/
theorem isQuasiHomogeneousAbove_rightInverseTerms {μ R R' : ℝ}
    (hμ : a.IsQuasiHomogeneousAbove μ R) (hR : R < R') (k : ℕ) :
    (a.rightInverseTerms ha k).IsQuasiHomogeneousAbove (-μ - k) R' := by
  obtain ⟨e, he, h₀, h₁, -, hhom⟩ := exists_oneTermExpansion ha
  rw [← expansionRightInverseTerms_eq_rightInverseTerms ha he h₀ h₁]
  exact isQuasiHomogeneousAbove_expansionRightInverseTerms e he (hhom μ R hμ) hR k

end OneTermExpansion

end ParameterSymbol

end TauCeti
