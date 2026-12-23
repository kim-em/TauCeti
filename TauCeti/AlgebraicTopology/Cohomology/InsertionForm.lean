/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.BilinearForm.AlternatingFourForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Insertion forms of degree-one classes

Let $`X` be a space and $`H^n(X; \mathbb{Z})` its integral singular cohomology, with the integral
cup product {name}`TopCat.integralCup`. For degree-one classes
$`a_1, \ldots, a_r \in H^1(X; \mathbb{Z})` let
$`a_1 \smile \cdots \smile a_r \in H^r(X; \mathbb{Z})` be their iterated cup product
{name}`TopCat.integralCupProd`, a multilinear map. An iterated product with a repeated factor has
order at most two ({name}`TopCat.integralCupProd_add_self_eq_zero`). This weaker statement than
vanishing suffices for the integer pairing below, and no division by two is made in cohomology.

Now let $`N` be a compact oriented $`n`-manifold with a continuous map $`f : N \to X`, let $`\beta`
be a class of degree $`q`, and let $`r + q = n`. The *insertion form*
{forward}`TauCeti.HomologicalOrientation.cupInsertionForm` is

$`(a_1, \ldots, a_r) \mapsto \langle a_1 \smile \cdots \smile a_r \smile \beta, f_*[N] \rangle \in \mathbb{Z}`.

It is an alternating $`\mathbb{Z}`-multilinear form on $`H^1(X; \mathbb{Z})`: a repeated argument
gives a value $`y` with $`y + y = 0`, and $`\mathbb{Z}` is torsion free. For $`r = 0` it is the
evaluation $`\langle \beta, f_*[N] \rangle`
({forward}`TauCeti.HomologicalOrientation.cupInsertionForm_zero`). Composing with a linear map
$`\nu : G \to H^1(X; \mathbb{Z})` ({name}`AlternatingMap.compLinearMap`) gives alternating forms on
any abelian group $`G`.

For $`r = 2` and a class $`l` of degree two on a four-manifold, $`n = 4`, the insertion form is
$`(a, b) \mapsto \langle l \smile (a \smile b), f_*[N] \rangle`, the cup pairing
{name}`TauCeti.HomologicalOrientation.cupPairing` of $`l` with $`a \smile b`. When $`l` is
characteristic for the cup pairing, all its values are even
({forward}`TauCeti.HomologicalOrientation.two_dvd_cupInsertionForm_two`), and halving them gives the
integral alternating form {forward}`TauCeti.HomologicalOrientation.halfCupInsertionForm`,
$`(a, b) \mapsto \langle l \smile a \smile b, f_*[N] \rangle / 2`. For the first Chern class $`l` of
a $`\mathrm{Spin}^c` structure on a closed oriented four-manifold $`X`, its values on a basis
$`\alpha_1, \ldots, \alpha_b` of $`H^1(X; \mathbb{Z})` are the integer coefficients of the class
$`u = \tfrac{1}{2} \sum_{i<j} \langle l \smile \alpha_i \smile \alpha_j, [X] \rangle \nu_i \nu_j` on
the Picard torus in the Seiberg–Witten wall-crossing formula.

For $`r = 4`, $`\beta = 1` and a four-manifold, the insertion form is the fourfold pairing
$`(a, b, c, d) \mapsto \langle a \smile b \smile c \smile d, f_*[N] \rangle`, which by associativity
is the cup pairing of $`a \smile b` with $`c \smile d`
({forward}`TauCeti.HomologicalOrientation.cupPairing_integralCup_integralCup`). The pairings of the
products of degree-one classes are thus an alternating four-form, and if this form is nonzero the
extension of scalars of the cup pairing to $`\mathbb{R}` has both indices of inertia at least three
({name}`LinearMap.BilinForm.three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap`). Hence
when that extension has positive index at most two, as when $`b_2^+ = 1`, every fourfold product of
degree-one classes pairs to zero with $`f_*[N]` ({name}`TauCeti.HomologicalOrientation`.
{forward (full := TauCeti.HomologicalOrientation.cupInsertionForm_integralCohomologyOne_eq_zero_of_sigPos_lt_three)}`cupInsertionForm_integralCohomologyOne_eq_zero_of_sigPos_lt_three`),
and likewise for the negative index. This is the vanishing that removes the terms of degree four in
the degree-one classes from the Seiberg–Witten wall-crossing formula when $`b_2^+ = 1`.

These are the integral Seiberg–Witten invariants with insertions of loops, once the moduli space is
available: for a compact oriented moduli space $`M` of dimension $`d = r + 2m`, the class
$`\beta = \mu^m` of a power of the point class, and the map
$`\nu : H_1(X; \mathbb{Z}) \to H^1(M; \mathbb{Z})` given by slant product with the first Chern class
of the universal line, the invariant is the alternating form
$`(\gamma_1, \ldots, \gamma_r) \mapsto \langle \nu(\gamma_1) \smile \cdots \smile \nu(\gamma_r) \smile \mu^m, [M] \rangle`.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.cupInsertionForm`: the alternating form
  $`(a_1, \ldots, a_r) \mapsto \langle a_1 \smile \cdots \smile a_r \smile \beta, f_*[N] \rangle`.
* {forward}`TauCeti.HomologicalOrientation.halfCupInsertionForm`: for $`l` characteristic, the
  integral alternating form $`(a, b) \mapsto \langle l \smile a \smile b, f_*[N] \rangle / 2`.

## Main results

* {forward}`TauCeti.HomologicalOrientation.cupInsertionForm_apply`: the value of the insertion form,
  and {forward}`TauCeti.HomologicalOrientation.cupInsertionForm_zero`: for $`r = 0` it is
  $`\langle \beta, f_*[N] \rangle`.
* {forward}`TauCeti.HomologicalOrientation.cupInsertionForm_two_apply`: for $`r = 2` and $`l` of
  degree two it is $`(a, b) \mapsto \langle l \smile (a \smile b), f_*[N] \rangle`.
* {forward}`TauCeti.HomologicalOrientation.two_dvd_cupInsertionForm_two`: for $`l` characteristic
  its values are even, and
  {forward}`TauCeti.HomologicalOrientation.two_mul_halfCupInsertionForm_apply`: twice the half form
  is the insertion form.
* {forward}`TauCeti.HomologicalOrientation.cupPairing_integralCup_integralCup`:
  $`\langle (a \smile b) \smile (c \smile d), f_*[N] \rangle = \langle a \smile b \smile c \smile d, f_*[N] \rangle`,
  the fourfold insertion form.
* {name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.cupInsertionForm_integralCohomologyOne_eq_zero_of_sigPos_lt_three)}`cupInsertionForm_integralCohomologyOne_eq_zero_of_sigPos_lt_three`,
  {name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.cupInsertionForm_integralCohomologyOne_eq_zero_of_sigNeg_lt_three)}`cupInsertionForm_integralCohomologyOne_eq_zero_of_sigNeg_lt_three`:
  the fourfold insertion form vanishes when the extended cup pairing has positive, or negative,
  index at most two.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.2 and 3.3.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with $`b_+ = 1`, and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
-/

public section

noncomputable section

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : Module.finrank ℝ E = n)
  {X : Type} [TopologicalSpace X]

/-- *The insertion form* of a class {lean}`β` of degree {lean}`q` along a compact oriented
{lean}`n`-manifold $`f : N \to X`, for $`q + r = n`: the alternating $`\mathbb{Z}`-multilinear form
$`(a_1, \ldots, a_r) \mapsto \langle a_1 \smile \cdots \smile a_r \smile \beta, f_*[N] \rangle` on
$`H^1(X; \mathbb{Z})`. -/
def cupInsertionForm (f : C(N, X)) {q : ℕ} (β : (TopCat.of X).integralCohomology q) (r : ℕ)
    (h : r + q = n) :
    (TopCat.of X).integralCohomology 1 [⋀^Fin r]→ₗ[ℤ] ℤ where
  toMultilinearMap := MultilinearMap.mk'
    (fun v ↦ o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f
      ((TopCat.of X).integralCup r q n h ((TopCat.of X).integralCupProd r v) β))
    (fun v i a b ↦ by simp)
    (fun v i c a ↦ by simp)
  map_eq_zero_of_eq' v i j hv hij := by
    have h2 := congrArg (fun x ↦ o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f
      ((TopCat.of X).integralCup r q n h x β))
      ((TopCat.of X).integralCupProd_add_self_eq_zero r v hv hij)
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h2
    -- `ℤ` is torsion free, so an integer `y` with `y + y = 0` vanishes.
    have hy (y : ℤ) (hy : y + y = 0) : y = 0 := by omega
    exact hy _ h2

/-- The value of the insertion form,
$`\langle a_1 \smile \cdots \smile a_r \smile \beta, f_*[N] \rangle`. -/
theorem cupInsertionForm_apply (f : C(N, X)) {q : ℕ} (β : (TopCat.of X).integralCohomology q)
    (r : ℕ) (h : r + q = n) (v : Fin r → (TopCat.of X).integralCohomology 1) :
    o.cupInsertionForm hn f β r h v =
      o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f
        ((TopCat.of X).integralCup r q n h ((TopCat.of X).integralCupProd r v) β) :=
  (rfl)

/-- For $`r = 0` the insertion form is the evaluation $`\langle \beta, f_*[N] \rangle`. -/
@[simp]
theorem cupInsertionForm_zero (f : C(N, X)) (β : (TopCat.of X).integralCohomology n)
    (v : Fin 0 → (TopCat.of X).integralCohomology 1) :
    o.cupInsertionForm hn f β 0 (zero_add n) v =
      o.evalFundamentalClass hn (ModuleCat.of ℤ ℤ) f β := by
  rw [cupInsertionForm_apply, TopCat.integralCupProd_zero,
    TopCat.integralCup_integralCohomologyOne]

/-- For $`r = 2` and a class {lean}`l` of degree two on a four-manifold, the insertion form is the
cup pairing $`(a, b) \mapsto \langle l \smile (a \smile b), f_*[N] \rangle`. -/
theorem cupInsertionForm_two_apply (f : C(N, X)) (h : 2 + 2 = n)
    (l : (TopCat.of X).integralCohomology 2) (v : Fin 2 → (TopCat.of X).integralCohomology 1) :
    o.cupInsertionForm hn f l 2 h v =
      o.cupPairing hn f 2 h l ((TopCat.of X).integralCup 1 1 2 rfl (v 0) (v 1)) := by
  rw [cupInsertionForm_apply, cupPairing_apply, (TopCat.of X).integralCup_gradedComm h h,
    TopCat.integralCupProd_succ, TopCat.integralCupProd_succ, TopCat.integralCupProd_zero,
    TopCat.integralCup_integralCohomologyOne_right]
  norm_num [Fin.tail]

/-- *Half-integrality*: for a class {lean}`l` of degree two that is characteristic for the cup
pairing, every value $`\langle l \smile (a \smile b), f_*[N] \rangle` of the insertion form is even.
-/
theorem two_dvd_cupInsertionForm_two (f : C(N, X)) (h : 2 + 2 = n)
    {l : (TopCat.of X).integralCohomology 2} (hl : (o.cupPairing hn f 2 h).IsCharacteristic l)
    (v : Fin 2 → (TopCat.of X).integralCohomology 1) : 2 ∣ o.cupInsertionForm hn f l 2 h v := by
  rw [cupInsertionForm_two_apply]
  exact o.two_dvd_cupPairing_integralCup hn f (p := 1) (q := 1) odd_one rfl h hl (v 0) (v 1)

/-- *The half insertion form* of a class {lean}`l` of degree two that is characteristic for the cup
pairing of a four-manifold: the integral alternating form
$`(a, b) \mapsto \langle l \smile a \smile b, f_*[N] \rangle / 2` on $`H^1(X; \mathbb{Z})`, whose
values are integers by {name}`two_dvd_cupInsertionForm_two`. -/
def halfCupInsertionForm (f : C(N, X)) (h : 2 + 2 = n) (l : (TopCat.of X).integralCohomology 2)
    (hl : (o.cupPairing hn f 2 h).IsCharacteristic l) :
    (TopCat.of X).integralCohomology 1 [⋀^Fin 2]→ₗ[ℤ] ℤ where
  toMultilinearMap := MultilinearMap.mk' (fun v ↦ o.cupInsertionForm hn f l 2 h v / 2)
    (fun v i x y ↦ by
      rw [AlternatingMap.map_update_add, Int.add_ediv_of_dvd_left
        (o.two_dvd_cupInsertionForm_two hn f h hl _)])
    (fun v i c x ↦ by
      rw [AlternatingMap.map_update_smul, smul_eq_mul, smul_eq_mul,
        Int.mul_ediv_assoc c (o.two_dvd_cupInsertionForm_two hn f h hl _), RingHom.id_apply])
  map_eq_zero_of_eq' v i j hv hij := by
    simp [(o.cupInsertionForm hn f l 2 h).map_eq_zero_of_eq v hv hij]

/-- The value of the half insertion form, half of the insertion form. -/
theorem halfCupInsertionForm_apply (f : C(N, X)) (h : 2 + 2 = n)
    {l : (TopCat.of X).integralCohomology 2} (hl : (o.cupPairing hn f 2 h).IsCharacteristic l)
    (v : Fin 2 → (TopCat.of X).integralCohomology 1) :
    o.halfCupInsertionForm hn f h l hl v = o.cupInsertionForm hn f l 2 h v / 2 :=
  (rfl)

/-- Twice the half insertion form is the insertion form
$`(a, b) \mapsto \langle l \smile (a \smile b), f_*[N] \rangle`. -/
@[simp]
theorem two_mul_halfCupInsertionForm_apply (f : C(N, X)) (h : 2 + 2 = n)
    {l : (TopCat.of X).integralCohomology 2} (hl : (o.cupPairing hn f 2 h).IsCharacteristic l)
    (v : Fin 2 → (TopCat.of X).integralCohomology 1) :
    2 * o.halfCupInsertionForm hn f h l hl v = o.cupInsertionForm hn f l 2 h v :=
  Int.mul_ediv_cancel' (o.two_dvd_cupInsertionForm_two hn f h hl v)

/-- *A pairing of two products of degree-one classes is a fourfold insertion.* On a four-manifold,
$`\langle (a \smile b) \smile (c \smile d), f_*[N] \rangle` is the value
$`\langle a \smile b \smile c \smile d, f_*[N] \rangle` of the insertion form of the unit class at
$`(a, b, c, d)`, by associativity of the cup product. -/
theorem cupPairing_integralCup_integralCup (f : C(N, X)) (h : 2 + 2 = n)
    (a b c d : (TopCat.of X).integralCohomology 1) :
    o.cupPairing hn f 2 h ((TopCat.of X).integralCup 1 1 2 rfl a b)
        ((TopCat.of X).integralCup 1 1 2 rfl c d) =
      o.cupInsertionForm hn f (TopCat.of X).integralCohomologyOne 4 (by omega) ![a, b, c, d] := by
  subst h
  rw [cupPairing_apply, cupInsertionForm_apply, (TopCat.of X).integralCup_assoc (p := 1) (q := 1)
    (r := 2) (m := 2) (m' := 3) rfl rfl rfl rfl]
  simp [TopCat.integralCupProd_succ]

/-- The fourfold insertion form vanishes as soon as every pairing
$`\langle (a \smile b) \smile (c \smile d), f_*[N] \rangle` of products of degree-one classes does.
-/
private theorem cupInsertionForm_integralCohomologyOne_eq_zero (f : C(N, X)) (h : 2 + 2 = n)
    (H : ∀ a b c d, o.cupPairing hn f 2 h ((TopCat.of X).integralCup 1 1 2 rfl a b)
      ((TopCat.of X).integralCup 1 1 2 rfl c d) = 0) :
    o.cupInsertionForm hn f (TopCat.of X).integralCohomologyOne 4 (by omega) = 0 := by
  ext v
  rw [show v = ![v 0, v 1, v 2, v 3] from (FinVec.etaExpand_eq v).symm,
    ← cupPairing_integralCup_integralCup, H, _root_.zero_apply]

open scoped TensorProduct in
/-- *Fourfold cup products vanish when $`b_2^+ \le 2`.* Let {lean}`N` be a compact oriented
four-manifold and $`f : N \to X` a continuous map, and suppose that the extension of scalars of the
cup pairing on $`H^2(X; \mathbb{Z})` to an ordered field {lean}`K` has positive index of inertia at
most two. Then the fourfold insertion form
$`(a, b, c, d) \mapsto \langle a \smile b \smile c \smile d, f_*[N] \rangle` on
$`H^1(X; \mathbb{Z})` vanishes: a nonzero value would produce a three-dimensional positive definite
subspace of $`K \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z})`
({name}`LinearMap.BilinForm.three_le_sigPos_toQuadraticMap_baseChange_of_alternatingMap`). For
$`f = \operatorname{id}` and $`K = \mathbb{R}` the hypothesis says that the real extension of the
intersection form of {lean}`N` has positive index at most two, as for every four-manifold with
$`b_2^+ = 1`. -/
theorem cupInsertionForm_integralCohomologyOne_eq_zero_of_sigPos_lt_three (f : C(N, X))
    (h : 2 + 2 = n) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FiniteDimensional K (K ⊗[ℤ] (TopCat.of X).integralCohomology 2)]
    (hsig : sigPos ((o.cupPairing hn f 2 h).baseChange K).toQuadraticMap < 3) :
    o.cupInsertionForm hn f (TopCat.of X).integralCohomologyOne 4 (by omega) = 0 :=
  o.cupInsertionForm_integralCohomologyOne_eq_zero hn f h
    (LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigPos_baseChange_lt_three K
      (o.cupPairing_integralCup_integralCup hn f h) hsig)

open scoped TensorProduct in
/-- *Fourfold cup products vanish when $`b_2^- \le 2`.* Let {lean}`N` be a compact oriented
four-manifold and $`f : N \to X` a continuous map, and suppose that the extension of scalars of the
cup pairing on $`H^2(X; \mathbb{Z})` to an ordered field {lean}`K` has negative index of inertia at
most two. Then the fourfold insertion form
$`(a, b, c, d) \mapsto \langle a \smile b \smile c \smile d, f_*[N] \rangle` on
$`H^1(X; \mathbb{Z})` vanishes. -/
theorem cupInsertionForm_integralCohomologyOne_eq_zero_of_sigNeg_lt_three (f : C(N, X))
    (h : 2 + 2 = n) (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FiniteDimensional K (K ⊗[ℤ] (TopCat.of X).integralCohomology 2)]
    (hsig : sigNeg ((o.cupPairing hn f 2 h).baseChange K).toQuadraticMap < 3) :
    o.cupInsertionForm hn f (TopCat.of X).integralCohomologyOne 4 (by omega) = 0 :=
  o.cupInsertionForm_integralCohomologyOne_eq_zero hn f h
    (LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigNeg_baseChange_lt_three K
      (o.cupPairing_integralCup_integralCup hn f h) hsig)

end HomologicalOrientation

end TauCeti
