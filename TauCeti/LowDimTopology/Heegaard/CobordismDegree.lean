/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.RelativeSquare
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a cobordism map in Heegaard Floer homology

Let $`W` be a compact oriented four-dimensional cobordism whose boundary components carry torsion
restrictions of a spinᶜ structure $`\mathfrak{s}` on $`W`. The Heegaard Floer map of
$`(W, \mathfrak{s})` is homogeneous of degree

$`(c_1(\mathfrak{s})^2 - 2 \chi(W) - 3 \sigma(W)) / 4`

for the absolute rational gradings (Ozsváth–Szabó, Theorem 7.1). This file sets up that number from
the rational cohomology of $`W`: with $`A = H^2(W, \partial W; \mathbb{Q})`,
$`B = H^2(W; \mathbb{Q})`, $`j : A \to B` forgetting the boundary condition and
$`P x y = \langle x \cup y, [W, \partial W]\rangle`, the form $`P(x, j(y))` is the intersection form
of $`W`, and $`\sigma(W)` is its signature, the difference of its two indices of inertia. Since
$`c_1(\mathfrak{s})` is torsion on $`\partial W`, it has a rational lift to $`A`, and
$`c_1(\mathfrak{s})^2` is the relative square
$`\operatorname{relativeSquare}(P, j, c_1(\mathfrak{s}))`, which does not depend on the lift. The
*cobordism degree* $`\operatorname{cobordismDegree}(P, j, c, \chi)` is
$`(c^2 - 2 \chi - 3 \sigma) / 4` for a class $`c \in B` and an integer $`\chi`, the Euler
characteristic of $`W`. The intersection form may be degenerate, for instance when the boundary has
positive first Betti number; its radical contributes to neither index.

The normalizations of the degree are visible at this level.

* *Product cobordisms and one-handles.* When the relative group vanishes, the degree is $`-\chi / 2`
  ({forward}`LinearMap.cobordismDegree_of_subsingleton`). For $`Y \times [0, 1]` with $`Y` a
  rational homology sphere, the relative group
  $`H^2(Y \times [0, 1], Y \times \{0, 1\}; \mathbb{Q}) \cong H^1(Y; \mathbb{Q})` vanishes and
  $`\chi = 0`, so the degree is $`0`. Attaching a one-handle to it gives a cobordism to
  $`Y \# (S^1 \times S^2)` whose relative group $`H_2(Y; \mathbb{Q})` also vanishes, with
  $`\chi = -1`, so its degree is $`1 / 2`.
* *Orthogonal sums.* Squares, signatures and Euler characteristics add, so the degree is additive
  under orthogonal sums of the cohomological data
  ({forward}`LinearMap.cobordismDegree_compl₁₂_fst_add_compl₁₂_snd`).
* *Blowups.* Blowing up a point adds an orthogonal summand $`\langle-1\rangle`, spanned by the
  exceptional sphere, raises $`\chi` by one, lowers $`\sigma` by one, and adds an odd integer $`k`
  to $`c_1`, its value on the exceptional sphere. This summand alone has degree
  $`(-k^2 - 2 + 3) / 4 = (1 - k^2) / 4` ({forward}`LinearMap.cobordismDegree_neg_mul_one`), so the
  degree changes by $`(1 - k^2) / 4` ({forward}`LinearMap.cobordismDegree_blowup`). For $`k = \pm1`,
  the spinᶜ structures of maximal degree over the blowup, it is unchanged: $`-1 - 2 + 3 = 0`.
  Without the factor $`3` in front of $`\sigma` it would change.
* *Two-handles.* Attaching a two-handle to $`S^3 \times [0, 1]` along an unknot with framing $`-a`,
  $`a > 0`, gives rank-one groups with intersection form $`\langle-a\rangle`, Euler characteristic
  $`1` and signature $`-1`. If $`c_1` takes the value $`k` on the core of the handle, then
  $`c^2 = -k^2 / a` and the degree is $`(a - k^2) / (4 a)`
  ({forward}`LinearMap.cobordismDegree_neg_mul_smul_one`). For $`a = 1` this is the exceptional
  sphere of a blowup.
* *Changing the spinᶜ structure.* Twisting $`\mathfrak{s}` by a class $`l \in H^2(W, \partial W)`
  changes $`c_1` by $`2 j(l)`, and the degree by $`P(l, c) + P(l, j(l))`
  ({forward}`LinearMap.cobordismDegree_add_two_smul`).
* *Reversing the orientation.* It negates the intersection pairing, hence $`c^2` and $`\sigma`, so
  the degrees of $`W` and of its reverse add up to $`-\chi(W)`
  ({forward}`LinearMap.cobordismDegree_neg_add_cobordismDegree`).
* *Negative-definite cobordisms.* If the intersection form is negative definite, then
  $`\sigma = -\dim A` and the degree is $`(c^2 - 2 \chi + 3 \dim A) / 4`
  ({forward}`LinearMap.cobordismDegree_of_negDef`); for $`\chi = \dim A` this is
  $`(c^2 + \dim A) / 4`. For a negative-definite plumbing $`X` with a ball removed, a cobordism from
  $`S^3` with $`\chi = b_2(X)`, this is the familiar normalization $`(K^2 + |V|) / 4` of the lattice
  correction term.

## Main definitions

* {forward}`LinearMap.cobordismDegree`: the number $`(c^2 - 2 \chi - 3 \sigma) / 4`.

## Main results

* {forward}`LinearMap.cobordismDegree_of_subsingleton`: with a trivial relative group the degree is
  $`-\chi / 2`; product cobordisms have degree $`0` and one-handle cobordisms degree $`1 / 2`.
* {forward}`LinearMap.cobordismDegree_compl₁₂_fst_add_compl₁₂_snd`: additivity under orthogonal
  sums.
* {forward}`LinearMap.cobordismDegree_neg_mul_smul_one`: the two-handle along an unknot with framing
  $`-a` has degree $`(a - k^2) / (4 a)`.
* {forward}`LinearMap.cobordismDegree_blowup`: a blowup changes the degree by $`(1 - k^2) / 4`.
* {forward}`LinearMap.cobordismDegree_neg_add_cobordismDegree`: a cobordism and its reverse have
  degrees adding up to $`-\chi`.
* {forward}`LinearMap.cobordismDegree_add_two_smul`: the change of the degree under a twist of the
  spinᶜ structure.
* {forward}`LinearMap.cobordismDegree_of_negDef`: the degree $`(c^2 - 2 \chi + 3 \dim A) / 4` of a
  negative-definite cobordism.

## References

* P. Ozsváth and Z. Szabó, _Holomorphic triangles and invariants for smooth four-manifolds_,
  Adv. Math. *202* (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), Theorem 7.1
  and equation (11) (the degree of the cobordism maps).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §9 (the degree for negative-definite
  cobordisms).
-/

public section

namespace LinearMap

open QuadraticMap

variable {K A B : Type*} [Field K] [LinearOrder K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] (P : A →ₗ[K] B →ₗ[K] K) (j : A →ₗ[K] B)

/-- The *cobordism degree* $`(c^2 - 2 \chi - 3 \sigma) / 4`, where $`c^2` is the relative square of
{lean}`c` ({name}`LinearMap.relativeSquare`) and $`\sigma` is the signature of the intersection form
$`P(x, j(y))`, the difference of its positive and negative indices of inertia. For a cobordism $`W`
with $`A = H^2(W, \partial W; \mathbb{Q})`, $`B = H^2(W; \mathbb{Q})`, $`c = c_1(\mathfrak{s})` and
$`\chi = \chi(W)` it is the degree of the Heegaard Floer map of $`(W, \mathfrak{s})`. -/
noncomputable def cobordismDegree (c : B) (χ : ℤ) : K :=
  (P.relativeSquare j c - 2 * χ - 3 * ((sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) : ℤ) -
    sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)))) / 4

theorem cobordismDegree_def (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ =
      (P.relativeSquare j c - 2 * χ - 3 * ((sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) : ℤ) -
        sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)))) / 4 :=
  (rfl)

variable {P j}

/-- *Cobordisms with trivial relative group have degree $`-\chi / 2`.* If the relative group
{lean}`A` is trivial, then the square and the signature vanish. For the product $`Y \times [0, 1]`
of a rational homology sphere, whose Euler characteristic is $`0`, the degree is $`0`. For the
one-handle cobordism from $`Y` to $`Y \# (S^1 \times S^2)`, with $`A \cong H_2(Y; \mathbb{Q}) = 0`
and Euler characteristic $`-1`, it is $`1 / 2`. -/
@[simp]
theorem cobordismDegree_of_subsingleton [Subsingleton A] (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ = -χ / 2 := by
  have h0 : Module.finrank K A = 0 := Module.finrank_zero_of_subsingleton
  rw [cobordismDegree_def, relativeSquare_of_subsingleton,
    QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h0,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h0]
  -- `2 / 4 = 1 / 2` in every field, including those of characteristic two, where both vanish.
  have h4 : (2 : K) / 4 = 1 / 2 := by
    rw [show (4 : K) = 2 * 2 by norm_num, div_self_mul_self', one_div]
  linear_combination (-(χ : K)) * h4

variable [IsStrictOrderedRing K]

/-- *Changing the spinᶜ structure.* Replacing {lean}`c` by {lean}`c + (2 : K) • j l`, as twisting a
spinᶜ structure by a relative class {lean}`l` does to its first Chern class, changes the degree by
{lean}`P l c + P l (j l)`.
-/
theorem cobordismDegree_add_two_smul (hP : (P.compl₂ j).IsSymm) {x : A} {c : B} (hx : j x = c)
    (l : A) (χ : ℤ) :
    P.cobordismDegree j (c + (2 : K) • j l) χ =
      P.cobordismDegree j c χ + (P l c + P l (j l)) := by
  rw [cobordismDegree_def, cobordismDegree_def, relativeSquare_add_two_smul hP hx]
  field_simp
  ring

/-- *Negative-definite cobordisms.* If the intersection form $`P(x, j(y))` is negative definite on
the finite-dimensional space {lean}`A`, its signature is $`-\dim A` and the degree is
$`(c^2 - 2 \chi + 3 \dim A) / 4`; for $`\chi = \dim A` this is $`(c^2 + \dim A) / 4`. -/
theorem cobordismDegree_of_negDef [FiniteDimensional K A]
    (hneg : (-BilinMap.toQuadraticMap (P.compl₂ j)).PosDef) (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ =
      (P.relativeSquare j c - 2 * χ + 3 * Module.finrank K A) / 4 := by
  have hpos : sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) = 0 := by
    simpa using QuadraticForm.sigNeg_eq_zero_of_posDef hneg
  have hneg' : sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)) = Module.finrank K A := by
    rw [← sigPos_neg]
    exact QuadraticForm.sigPos_eq_finrank_of_posDef hneg
  rw [cobordismDegree_def, hpos, hneg']
  push_cast
  ring

/-- *Reversing the orientation.* Negating the pairing, as reversing the orientation of the cobordism
does, negates both the square of {lean}`c` and the signature, so the degrees of a cobordism and of
its reverse add up to $`-\chi`. -/
theorem cobordismDegree_neg_add_cobordismDegree (c : B) (χ : ℤ) :
    (-P).cobordismDegree j c χ + P.cobordismDegree j c χ = -χ := by
  have hP : (-P).compl₂ j = -P.compl₂ j := by
    ext
    simp
  rw [cobordismDegree_def, cobordismDegree_def, neg_relativeSquare, hP,
    BilinMap.toQuadraticMap_neg, sigPos_neg, sigNeg_neg]
  push_cast
  ring

section Prod

variable {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
  {P₁ : A₁ →ₗ[K] B₁ →ₗ[K] K} {P₂ : A₂ →ₗ[K] B₂ →ₗ[K] K} {j₁ : A₁ →ₗ[K] B₁} {j₂ : A₂ →ₗ[K] B₂}

/-- *Additivity under orthogonal sums.* For finite-dimensional relative groups, classes {lean}`c₁`,
{lean}`c₂` in the ranges of {lean}`j₁`, {lean}`j₂` and integers {lean}`χ₁`, {lean}`χ₂`, the degree
of the orthogonal sum at $`(c_1, c_2)` and $`\chi_1 + \chi_2` is the sum of the two degrees. -/
theorem cobordismDegree_compl₁₂_fst_add_compl₁₂_snd [FiniteDimensional K A₁]
    [FiniteDimensional K A₂] (h₁ : (P₁.compl₂ j₁).IsSymm) (h₂ : (P₂.compl₂ j₂).IsSymm)
    {c₁ : B₁} {c₂ : B₂} (hc₁ : c₁ ∈ range j₁) (hc₂ : c₂ ∈ range j₂) (χ₁ χ₂ : ℤ) :
    cobordismDegree
        (P₁.compl₁₂ (fst K A₁ A₂) (fst K B₁ B₂) + P₂.compl₁₂ (snd K A₁ A₂) (snd K B₁ B₂))
        (j₁.prodMap j₂) (c₁, c₂) (χ₁ + χ₂) =
      P₁.cobordismDegree j₁ c₁ χ₁ + P₂.cobordismDegree j₂ c₂ χ₂ := by
  rw [cobordismDegree_def, cobordismDegree_def, cobordismDegree_def,
    relativeSquare_compl₁₂_fst_add_compl₁₂_snd h₁ h₂ hc₁ hc₂,
    compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap, BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]
  push_cast
  ring

end Prod

section Blowup

/-- The rank-one intersection form $`-a s t` is negative definite for $`a > 0`. -/
private theorem posDef_neg_toQuadraticMap_compl₂_neg_mul_smul {a : K} (ha : 0 < a) :
    (-BilinMap.toQuadraticMap
      ((-(LinearMap.mul K K)).compl₂ (a • LinearMap.id : K →ₗ[K] K))).PosDef := by
  intro x hx
  simpa [mul_left_comm] using mul_pos ha (mul_self_pos.2 hx)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The intersection form $`-s t` of the exceptional sphere is symmetric. -/
private theorem isSymm_compl₂_neg_mul :
    ((-(LinearMap.mul K K)).compl₂ (LinearMap.id : K →ₗ[K] K)).IsSymm :=
  isSymm_def.2 fun _ _ ↦ by simp [mul_comm]

/-- *A two-handle along a framed unknot.* The rank-one cohomological data with pairing $`-s t` and
$`j` multiplication by $`a > 0`, whose intersection form $`-a s t` is that of the two-handle
cobordism attached along an unknot with framing $`-a`, has degree $`(a - k^2) / (4 a)` at the class
{lean}`k` and Euler characteristic $`1`. -/
theorem cobordismDegree_neg_mul_smul_one {a : K} (ha : 0 < a) (k : K) :
    (-(LinearMap.mul K K)).cobordismDegree (a • LinearMap.id) k 1 = (a - k ^ 2) / (4 * a) := by
  have hj : (a • LinearMap.id : K →ₗ[K] K) (k / a) = k := by simp [mul_div_cancel₀ _ ha.ne']
  have hsq : (-(LinearMap.mul K K)).relativeSquare (a • LinearMap.id) k = -(k ^ 2 / a) := by
    have := relativeSquare_of_injective (P := -(LinearMap.mul K K)) (j := a • LinearMap.id)
      (fun x y h => by simpa [ha.ne'] using h) (k / a)
    rw [hj] at this
    rw [this]
    simp only [LinearMap.neg_apply, LinearMap.mul_apply']
    ring
  rw [cobordismDegree_of_negDef (posDef_neg_toQuadraticMap_compl₂_neg_mul_smul ha), hsq,
    Module.finrank_self]
  field_simp
  ring

/-- *The exceptional sphere.* The summand $`\langle-1\rangle` of a blowup, with pairing $`-s t`,
Euler characteristic $`1` and first Chern class {lean}`k`, has degree $`(1 - k^2) / 4`. -/
theorem cobordismDegree_neg_mul_one (k : K) :
    (-(LinearMap.mul K K)).cobordismDegree LinearMap.id k 1 = (1 - k ^ 2) / 4 := by
  simpa using cobordismDegree_neg_mul_smul_one one_pos k

/-- *Blowing up a point.* Adding the orthogonal summand $`\langle-1\rangle` of the exceptional
sphere, on which the first Chern class takes the value {lean}`k`, and raising the Euler
characteristic by one changes the degree by $`(1 - k^2) / 4`. For $`k = \pm1` the degree is
unchanged. -/
theorem cobordismDegree_blowup [FiniteDimensional K A] (hP : (P.compl₂ j).IsSymm) {c : B}
    (hc : c ∈ range j) (k : K) (χ : ℤ) :
    (P.compl₁₂ (fst K A K) (fst K B K) + (-(LinearMap.mul K K)).compl₁₂ (snd K A K)
        (snd K B K)).cobordismDegree (j.prodMap LinearMap.id) (c, k) (χ + 1) =
      P.cobordismDegree j c χ + (1 - k ^ 2) / 4 := by
  rw [cobordismDegree_compl₁₂_fst_add_compl₁₂_snd (χ₁ := χ) (χ₂ := 1) hP
    isSymm_compl₂_neg_mul hc (⟨k, LinearMap.id_apply k⟩ : k ∈ range (LinearMap.id : K →ₗ[K] K)),
    cobordismDegree_neg_mul_one]

end Blowup

end LinearMap
