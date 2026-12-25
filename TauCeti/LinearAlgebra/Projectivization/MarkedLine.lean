/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The line through two points, marked at its point on a hyperplane

Let $`V` be a vector space over a field $`K`, let $`H = \mathbb{P}(\ker \varphi)` be the hyperplane
of a linear form $`\varphi` on $`V`, and let $`p \ne q` be two points of $`\mathbb{P}(V)` off $`H`.
A line of $`\mathbb{P}(V)` with three marked points is the image of the projective line
$`\mathbb{P}^1 = \mathbb{P}(K^2)` under the map $`[x] \mapsto [A x]` of an injective linear map
$`A : K^2 \to V` ({name}`Projectivization.map`), marked at the images of $`0 = [0 : 1]`,
$`1 = [1 : 1]` and $`\infty = [1 : 0]`, the points $`[t : 1]` of the affine coordinate $`t` at
$`t = 0, 1, \infty`. This file proves that *exactly one* such marked line has its first marked point
on $`H`, its second at $`p` and its third at $`q` ({forward}`TauCeti.existsUnique_markedLine`): the
line through $`p` and $`q`, marked at its point on $`H`. Over $`\mathbb{C}`, with
$`V = \mathbb{C}^{n+1}`, the maps $`[x] \mapsto [A x]` are the degree-one holomorphic maps
$`\mathbb{CP}^1 \to \mathbb{CP}^n`, and the statement says that among the three-pointed lines of
$`\mathbb{CP}^n` with an irreducible domain exactly one is sent to $`H \times \{p\} \times \{q\}` by
the evaluation map. This is the enumerative content of the three-point count
$`\langle x, x^n, x^n\rangle_L = 1` of a hyperplane class and two point classes in the class $`L` of
a line.

The three incidence conditions are linear in the homogeneous coordinates $`A` of the marked line.
For representatives $`v` of $`p` and $`w` of $`q` they are the vanishing of the *incidence map*
({forward}`TauCeti.markedLineIncidence` applied to φ, v and w)

$`A \mapsto (\varphi(A[0 : 1]), A[1 : 1] \bmod Kv, A[1 : 0] \bmod Kw) : \operatorname{Hom}(K^2, V) \to K \times V/Kv \times V/Kw`,

whose three components are the conditions $`[A [0 : 1]] \in H`, $`[A[1 : 1]] = p` and
$`[A[1 : 0]] = q`. Solving them gives the explicit *marked line* ({forward}`TauCeti.markedLine`
applied to φ, v and w)

$`(x_0, x_1) \mapsto x_0 \varphi(v) w + x_1 (\varphi(w) v - \varphi(v) w)`,

which, when $`\varphi v \ne 0` and $`\varphi w \ne 0`, sends $`[1 : 0]` to $`[\varphi(v) w] = [w]`,
$`[1 : 1]` to $`[\varphi(w) v] = [v]` and $`[0 : 1]` to the point $`[\varphi(w) v - \varphi(v) w]`
of the line $`[v]\,[w]` on $`H`.

* *The solutions.* As soon as $`\varphi v \ne 0`, the kernel of the incidence map is the line
  spanned by the marked line ({forward}`TauCeti.ker_markedLineIncidence`). The marked line is
  injective when $`v` and $`w` are linearly independent and off $`H`
  ({forward}`TauCeti.markedLine_injective`), and then so is every nonzero solution
  ({forward}`TauCeti.injective_of_mem_ker_markedLineIncidence`), so it defines a marked line of
  $`\mathbb{P}(V)`. When $`v` and $`w` are off $`H`, the image of the marked line is the plane
  $`\operatorname{span}\{v, w\}` ({forward}`TauCeti.range_markedLine`), so its projectivization is
  the line through $`p` and $`q`. That line meets $`H` only at the marked point $`0`
  ({forward}`TauCeti.range_markedLine_inf_ker`).
* *Transversality.* As soon as $`\varphi v \ne 0`, the incidence map is onto
  ({forward}`TauCeti.markedLineIncidence_surjective`), and it induces a linear isomorphism from the
  quotient of $`\operatorname{Hom}(K^2, V)` by the line of the marked line onto
  $`K \times V/Kv \times V/Kw` ({forward}`TauCeti.markedLineIncidenceEquiv`). Since the conditions
  are linear, the incidence map is its own linearization. The quotient by the line of $`A` is
  identified with the tangent space of $`\mathbb{P}(\operatorname{Hom}(K^2, V))` at $`[A]`, and the
  target with the normal space of $`H \times \{p\} \times \{q\}` in $`\mathbb{P}(V)^3` at the image
  point: $`V/\ker \varphi \cong K` along $`H`, and the full tangent spaces $`V/Kv` and $`V/Kw` at
  the two fixed points. In this sense the evaluation map of the three-pointed lines is transverse to
  $`H \times \{p\} \times \{q\}`. With $`V = \mathbb{C}^{n+1}` both sides have complex dimension
  $`2n + 1`, and the isomorphism is complex linear, which is why the intersection point counts with
  sign $`+1` for the complex orientations; that orientation comparison is not formalized here.
* *The projective statement.* For points $`p \ne q` of $`\mathbb{P}(V)` off $`H`, exactly one map
  $`\mathbb{P}(K^2) \to \mathbb{P}(V)` induced by an injective linear map sends $`[0 : 1]` into
  $`H`, $`[1 : 1]` to $`p` and $`[1 : 0]` to $`q` ({forward}`TauCeti.existsUnique_markedLine`). An
  injective linear map satisfies the incidence conditions for the representatives of $`p` and $`q`
  exactly when the map it induces satisfies these projective conditions
  ({forward}`TauCeti.mem_ker_markedLineIncidence_iff_map`). Two injective linear maps satisfying the
  conditions differ by a nonzero scalar, which does not change the induced map
  ({name}`Projectivization.map_smul_eq_map`).

The hypotheses cannot be dropped, except for one case over the field with two elements. If $`p` lies
on $`H` but $`q` does not, $`\varphi` vanishes at the marked points $`0` and $`1`, hence at the
difference $`A[1 : 0]` of their representatives, which lies on the line $`Kw` with
$`\varphi w \ne 0`; so $`A[1 : 0] = 0` and no marked line exists
({forward}`TauCeti.not_exists_markedLine_of_mem_projectivization`). If $`q` lies on $`H` but $`p`
does not, the line through $`p` and $`q` meets $`H` only at $`q`, so the marked points $`0` and
$`\infty` would both be sent to $`q`, which an injective $`A` cannot do. If $`p` and $`q` both lie
on $`H`, so does the whole line through them, and each of its points other than $`p` and $`q` can be
the marked point $`0`. When $`K` has more than two elements there are at least two such points, so
uniqueness fails; over the field with two elements the line has exactly three points, and the marked
line is still unique. If $`p = q`, an injective $`A` cannot send the distinct points $`[1 : 1]` and
$`[1 : 0]` to the same point.

A marked line is determined by its three marked points: the points $`[1 : 0]`, $`[0 : 1]` and
$`[1 : 1]` form a projective frame of $`\mathbb{P}^1`, so two injective linear maps $`K^2 \to V`
whose induced maps agree there differ by a nonzero scalar
({forward}`TauCeti.exists_smul_eq_of_map_eq_of_map_eq_of_map_eq`).

For $`V = R^{n+1}` the homogeneous coordinates $`A : R^2 \to R^{n+1}` of marked lines are themselves
identified with $`R^{2n+2}` by their two columns ({forward}`TauCeti.markedLineCoords`), and the
value of $`A` at a fixed vector is linear in these coordinates ({forward}`TauCeti.markedLineValue`).

## Main definitions

* {forward}`TauCeti.markedLine`: the homogeneous coordinates of the line through $`[v]` and $`[w]`
  marked at its point on $`\ker \varphi`.
* {forward}`TauCeti.markedLineIncidence`: the linear incidence conditions of a marked line.
* {forward}`TauCeti.markedLineIncidenceEquiv`: the incidence isomorphism from the quotient by the
  line of the marked line.
* {forward}`TauCeti.markedLineCoords`, {forward}`TauCeti.markedLineValue`: homogeneous coordinates
  of marked lines of $`\mathbb{P}^n`, and their value at a fixed vector.

## Main results

* {forward}`TauCeti.ker_markedLineIncidence`, {forward}`TauCeti.markedLineIncidence_surjective`: the
  solutions of the incidence conditions are the multiples of the marked line, and the conditions are
  independent.
* {forward}`TauCeti.markedLine_injective`: the marked line is a line.
* {forward}`TauCeti.range_markedLine`, {forward}`TauCeti.range_markedLine_inf_ker`: its image is the
  plane $`\operatorname{span}\{v, w\}`, which meets $`\ker \varphi` exactly in the span of the
  marked point $`0`.
* {forward}`TauCeti.existsUnique_markedLine`: there is exactly one line through $`p` and $`q` marked
  at its point on $`H`.
* {forward}`TauCeti.injective_of_mem_ker_of_ne`: a point of $`H` and two distinct points off $`H`
  are pairwise distinct.
* {forward}`TauCeti.markedLine_rep_injective`, {forward}`TauCeti.map_eq_map_markedLine`: the marked
  line built on the representatives of $`p` and $`q` is a line, and every line through $`p` and $`q`
  marked at its point on $`H` is the map it induces.
* {forward}`TauCeti.not_exists_markedLine_of_mem_projectivization`: there is none when $`p` lies on
  $`H` and $`q` does not.
* {forward}`TauCeti.exists_smul_eq_of_map_eq_of_map_eq_of_map_eq`: two marked lines with the same
  three marked points differ by a nonzero scalar.
* {forward}`TauCeti.exists_injective_map_eq_of_submodule_le_sup`: three distinct collinear points
  are the marked points of a marked line.
* {forward}`TauCeti.injective_markedPoints`: the marked points $`[0 : 1]`, $`[1 : 1]` and $`[1 : 0]`
  of $`\mathbb{P}^1` are pairwise distinct.
* {forward}`TauCeti.apply_ne_zero_pair_of_ne_zero`: a nonzero linear map on $`K^2` vanishes at no
  more than one of the three marked points.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, §10, for the count of lines through two points meeting a hyperplane in
  the quantum cohomology of $`\mathbb{P}^n`.
-/

public section

namespace TauCeti

open Function Module Projectivization Submodule
open scoped LinearAlgebra.Projectivization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The marked line -/

/-- *The line through $`[v]` and $`[w]` marked at its point on $`\ker \varphi`*, in homogeneous
coordinates: the linear map $`K^2 \to V` sending $`(x_0, x_1)` to
$`x_0 \varphi(v) w + x_1 (\varphi(w) v - \varphi(v) w)`. It sends $`[1 : 0]` to $`\varphi(v) w`,
$`[1 : 1]` to $`\varphi(w) v` and $`[0 : 1]` into $`\ker \varphi`; so when {lean}`φ v ≠ 0` and
{lean}`φ w ≠ 0` it sends $`[1 : 0]` to $`[w]` and $`[1 : 1]` to $`[v]`. -/
noncomputable def markedLine (φ : Dual K V) (v w : V) : (Fin 2 → K) →ₗ[K] V :=
  Fintype.linearCombination K ![φ v • w, φ w • v - φ v • w]

variable {φ : Dual K V} {v w : V}

/-- The marked line sends $`(x_0, x_1)` to $`x_0 \varphi(v) w + x_1 (\varphi(w) v - \varphi(v) w)`.
-/
theorem markedLine_apply (x : Fin 2 → K) :
    markedLine φ v w x = x 0 • φ v • w + x 1 • (φ w • v - φ v • w) := by
  simp [markedLine, Fintype.linearCombination_apply, Fin.sum_univ_two]

/-- The marked line sends $`[1 : 0]`, the marked point $`\infty`, to $`\varphi(v) w`. -/
@[simp]
theorem markedLine_single_zero_one : markedLine φ v w (Pi.single 0 1) = φ v • w := by
  simp [markedLine]

/-- The marked line sends $`[0 : 1]`, the marked point $`0`, to $`\varphi(w) v - \varphi(v) w`. -/
@[simp]
theorem markedLine_single_one_one : markedLine φ v w (Pi.single 1 1) = φ w • v - φ v • w := by
  simp [markedLine]

/-- The marked line sends $`[1 : 1]`, the marked point $`1`, to $`\varphi(w) v`. -/
@[simp]
theorem markedLine_one : markedLine φ v w 1 = φ w • v := by
  simp [markedLine_apply]

/-- The marked point $`0` of the marked line lies on the hyperplane $`\ker \varphi`. -/
theorem apply_markedLine_single_one_one_eq_zero : φ (markedLine φ v w (Pi.single 1 1)) = 0 := by
  simp [mul_comm]

/-- *The marked line is a line.* When {lean}`v` and {lean}`w` are linearly independent and neither
lies in $`\ker \varphi`, the marked line $`K^2 \to V` is injective. -/
theorem markedLine_injective (hvw : LinearIndependent K ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    Injective (markedLine φ v w) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- In the basis `v, w` the image of `x` has the coordinates `x₁ φ(w)` and `(x₀ - x₁) φ(v)`.
  have h : (x 1 * φ w) • v + ((x 0 - x 1) * φ v) • w = 0 := by
    rw [← hx, markedLine_apply]
    module
  obtain ⟨h₁, h₀⟩ := LinearIndependent.pair_iff.1 hvw _ _ h
  have hx₁ : x 1 = 0 := (mul_eq_zero.1 h₁).resolve_right hw
  have hx₀ : x 0 = 0 := by
    simpa [hx₁] using (mul_eq_zero.1 h₀).resolve_right hv
  ext i
  fin_cases i <;> simp [hx₀, hx₁]

/-- *The marked line has nonzero values off $`0`.* When {lean}`v` and {lean}`w` are linearly
independent and neither lies in $`\ker \varphi`, the marked line sends every nonzero $`t : K^2` to a
nonzero vector of {lean}`V`, so it defines a map $`\mathbb{P}^1 \to \mathbb{P}(V)`. -/
theorem markedLine_ne_zero (hvw : LinearIndependent K ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {t : Fin 2 → K} (ht : t ≠ 0) : markedLine φ v w t ≠ 0 :=
  fun h ↦ ht (markedLine_injective hvw hv hw (h.trans (map_zero _).symm))

/-- *The marked line passes through $`[v]` and $`[w]`.* When neither {lean}`v` nor {lean}`w` lies in
$`\ker \varphi`, the image of the marked line is the plane $`\operatorname{span}\{v, w\}`. -/
theorem range_markedLine (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    LinearMap.range (markedLine φ v w) = span K {v, w} := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    exact mem_span_pair.2 ⟨x 1 * φ w, (x 0 - x 1) * φ v, by rw [markedLine_apply]; module⟩
  · rintro u (rfl | rfl | -)
    · exact ⟨(φ w)⁻¹ • 1, by rw [map_smul, markedLine_one, inv_smul_smul₀ hw]⟩
    · exact ⟨(φ v)⁻¹ • Pi.single 0 1, by
        rw [map_smul, markedLine_single_zero_one, inv_smul_smul₀ hv]⟩

/-- *The marked line meets the hyperplane only at its marked point $`0`.* The image of the
marked line meets $`\ker \varphi` in the span of the value at $`[0 : 1]`. -/
theorem range_markedLine_inf_ker :
    LinearMap.range (markedLine φ v w) ⊓ LinearMap.ker φ =
      K ∙ markedLine φ v w (Pi.single 1 1) := by
  refine le_antisymm (fun u hu ↦ ?_) (le_inf ?_ ?_)
  · obtain ⟨⟨x, rfl⟩, hφx⟩ := hu
    rw [SetLike.mem_coe, LinearMap.mem_ker, markedLine_apply] at hφx
    rw [mem_span_singleton, markedLine_single_one_one, markedLine_apply]
    -- The hyperplane condition says `x₀ φ(v) φ(w) = 0`.
    have h : x 0 * φ v * φ w = 0 := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul] at hφx
      linear_combination hφx
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨x 1, by rw [h]; module⟩
      · exact ⟨x 1, by rw [h]; module⟩
    · exact ⟨x 1 - x 0, by rw [h]; module⟩
  · exact (span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range_self _ _)
  · exact (span_singleton_le_iff_mem _ _).2 apply_markedLine_single_one_one_eq_zero

/-! ### The incidence conditions -/

/-- *The incidence conditions of a marked line.* For homogeneous coordinates $`A : K^2 \to V` of a
marked line, the triple $`(\varphi(A[0 : 1]), A[1 : 1] \bmod Kv, A[1 : 0] \bmod Kw)`. It vanishes
exactly when the marked point $`0` lies on $`\ker \varphi`, the marked point $`1` on the line $`Kv`
and the marked point $`\infty` on the line $`Kw`. -/
noncomputable def markedLineIncidence (φ : Dual K V) (v w : V) :
    ((Fin 2 → K) →ₗ[K] V) →ₗ[K] K × (V ⧸ K ∙ v) × (V ⧸ K ∙ w) :=
  (φ ∘ₗ LinearMap.applyₗ (Pi.single 1 1)).prod
    (((K ∙ v).mkQ ∘ₗ LinearMap.applyₗ 1).prod ((K ∙ w).mkQ ∘ₗ LinearMap.applyₗ (Pi.single 0 1)))

@[simp]
theorem markedLineIncidence_apply (A : (Fin 2 → K) →ₗ[K] V) :
    markedLineIncidence φ v w A =
      (φ (A (Pi.single 1 1)), (K ∙ v).mkQ (A 1), (K ∙ w).mkQ (A (Pi.single 0 1))) :=
  (rfl)

/-- The homogeneous coordinates {lean}`A` of a marked line satisfy the incidence conditions exactly
when $`\varphi (A [0 : 1]) = 0`, $`A [1 : 1] \in K v` and $`A [1 : 0] \in K w`. -/
theorem mem_ker_markedLineIncidence_iff {A : (Fin 2 → K) →ₗ[K] V} :
    A ∈ LinearMap.ker (markedLineIncidence φ v w) ↔
      φ (A (Pi.single 1 1)) = 0 ∧ A 1 ∈ K ∙ v ∧ A (Pi.single 0 1) ∈ K ∙ w := by
  simp only [LinearMap.mem_ker, markedLineIncidence_apply, Prod.mk_eq_zero, mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

/-- The marked line satisfies its incidence conditions. -/
theorem markedLineIncidence_markedLine : markedLineIncidence φ v w (markedLine φ v w) = 0 :=
  mem_ker_markedLineIncidence_iff.2
    ⟨apply_markedLine_single_one_one_eq_zero, by simp [mem_span_singleton],
      by simp [mem_span_singleton]⟩

/-- *The solutions of the incidence conditions.* When $`[v]` lies off $`\ker \varphi`, the
homogeneous coordinates satisfying the incidence conditions are exactly the multiples of the marked
line. -/
theorem ker_markedLineIncidence (hv : φ v ≠ 0) :
    LinearMap.ker (markedLineIncidence φ v w) = K ∙ markedLine φ v w := by
  refine le_antisymm (fun A hA ↦ ?_)
    ((span_singleton_le_iff_mem _ _).2 markedLineIncidence_markedLine)
  obtain ⟨hφ, ha, hb⟩ := mem_ker_markedLineIncidence_iff.1 hA
  obtain ⟨a, ha⟩ := mem_span_singleton.1 ha
  obtain ⟨b, hb⟩ := mem_span_singleton.1 hb
  -- The marked point `0` is `A [1 : 1] - A [1 : 0] = a v - b w`, and it lies on `ker φ`.
  have h₁ : A (Pi.single 1 1) = a • v - b • w := by rw [A.map_single_one_one_eq_sub, ha, hb]
  have hab : a * φ v = b * φ w := by simpa [h₁, sub_eq_zero] using hφ
  -- Solving `hab` for `a`, the marked point `0` is `(b / φ v) (φ w v - φ v w)`.
  have ha' : a = b / φ v * φ w := by rw [div_mul_eq_mul_div, eq_div_iff hv]; exact hab
  refine mem_span_singleton.2 ⟨b / φ v, ?_⟩
  refine (Pi.basisFun K (Fin 2)).ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [← hb, smul_smul, div_mul_cancel₀ _ hv]
  · simp only [Pi.basisFun_apply, LinearMap.smul_apply, markedLine_single_one_one, h₁, ha']
    match_scalars <;> field_simp

/-- *Every nonzero solution of the incidence conditions is a line.* When {lean}`v` and {lean}`w` are
linearly independent and off $`\ker \varphi`, a nonzero {lean}`A` satisfying the incidence
conditions is injective. -/
theorem injective_of_mem_ker_markedLineIncidence (hvw : LinearIndependent K ![v, w])
    (hv : φ v ≠ 0) (hw : φ w ≠ 0) {A : (Fin 2 → K) →ₗ[K] V}
    (hA : A ∈ LinearMap.ker (markedLineIncidence φ v w)) (hA₀ : A ≠ 0) : Injective A := by
  rw [ker_markedLineIncidence hv] at hA
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hA
  have hc : c ≠ 0 := by rintro rfl; simp at hA₀
  exact (smul_right_injective V hc).comp (markedLine_injective hvw hv hw)

/-- *The incidence conditions are independent.* When $`[v]` lies off $`\ker \varphi`, the incidence
map is onto: every value of {lean}`φ` at the marked point $`0` and every position of the marked
points $`1` and $`\infty` modulo the lines $`Kv` and $`Kw` is attained. -/
theorem markedLineIncidence_surjective (hv : φ v ≠ 0) :
    Surjective (markedLineIncidence φ v w) := by
  rintro ⟨c, x, y⟩
  obtain ⟨x, rfl⟩ := (K ∙ v).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (K ∙ w).mkQ_surjective y
  -- Send `[1 : 0]` to `y` and `[0 : 1]` to `x - y + t v`, with `t` adjusting the value of `φ`.
  set t := (c - φ (x - y)) / φ v
  refine ⟨Fintype.linearCombination K ![y, x - y + t • v], ?_⟩
  have h₁ : Fintype.linearCombination K ![y, x - y + t • v] 1 = x + t • v := by
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    abel
  rw [markedLineIncidence_apply, h₁]
  simp only [Fintype.linearCombination_apply_single, one_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_smul, smul_eq_mul, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · rw [show t * φ v = c - φ (x - y) from div_mul_cancel₀ _ hv]
    ring
  · have hv₀ : (K ∙ v).mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton_self v)
    rw [hv₀, smul_zero, add_zero]

/-- *The incidence isomorphism.* When $`[v]` lies off $`\ker \varphi`, the incidence map induces a
linear isomorphism from the quotient of $`\operatorname{Hom}(K^2, V)` by the line of the marked line
onto $`K \times V/Kv \times V/Kw`. -/
noncomputable def markedLineIncidenceEquiv (hv : φ v ≠ 0) :
    (((Fin 2 → K) →ₗ[K] V) ⧸ K ∙ markedLine φ v w) ≃ₗ[K] K × (V ⧸ K ∙ v) × (V ⧸ K ∙ w) :=
  (quotEquivOfEq _ _ (ker_markedLineIncidence hv).symm).trans
    ((markedLineIncidence φ v w).quotKerEquivOfSurjective (markedLineIncidence_surjective hv))

@[simp]
theorem markedLineIncidenceEquiv_mk (hv : φ v ≠ 0) (A : (Fin 2 → K) →ₗ[K] V) :
    markedLineIncidenceEquiv hv (Submodule.Quotient.mk A) = markedLineIncidence φ v w A := by
  simp [markedLineIncidenceEquiv, quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-! ### The marked line through two points of projective space -/

/-- *The incidence conditions in projective terms.* An injective linear map {lean}`A` satisfies the
incidence conditions for the representatives of {lean}`p` and {lean}`q` exactly when the map it
induces sends $`[0 : 1]` into $`\mathbb{P}(\ker \varphi)`, $`[1 : 1]` to {lean}`p` and $`[1 : 0]` to
{lean}`q`. -/
theorem mem_ker_markedLineIncidence_iff_map {p q : ℙ K V} {A : (Fin 2 → K) →ₗ[K] V}
    (hA : Injective A) :
    A ∈ LinearMap.ker (markedLineIncidence φ p.rep q.rep) ↔
      map A hA (mk K (Pi.single 1 1) (by simp)) ∈ (LinearMap.ker φ).projectivization ∧
        map A hA (mk K 1 one_ne_zero) = p ∧ map A hA (mk K (Pi.single 0 1) (by simp)) = q := by
  rw [mem_ker_markedLineIncidence_iff, map_mk, map_mk, map_mk, mk_mem_projectivization_iff,
    LinearMap.mem_ker]
  conv_rhs => rw [← mk_rep p, ← mk_rep q, mk_eq_mk_iff_mem_span, mk_eq_mk_iff_mem_span]

/-- *The three marked points are distinct.* A point of the hyperplane $`\mathbb{P}(\ker \varphi)`
and two distinct points {lean}`p` and {lean}`q` off it are pairwise distinct: a triple {lean}`P`
with {lean}`P 0` on the hyperplane, {lean}`P 1 = p` and {lean}`P 2 = q` is injective. -/
theorem injective_of_mem_ker_of_ne {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {P : Fin 3 → ℙ K V} (h₀ : P 0 ∈ (LinearMap.ker φ).projectivization) (h₁ : P 1 = p)
    (h₂ : P 2 = q) : Injective P := by
  have h01 : P 0 ≠ P 1 := h₁ ▸ fun h ↦ hp (h ▸ h₀)
  have h02 : P 0 ≠ P 2 := h₂ ▸ fun h ↦ hq (h ▸ h₀)
  have h12 : P 1 ≠ P 2 := h₁ ▸ h₂ ▸ hpq
  intro l l' hll'
  match l, l', hll' with
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => rfl
  | 0, 1, h => exact absurd h h01
  | 1, 0, h => exact absurd h.symm h01
  | 0, 2, h => exact absurd h h02
  | 2, 0, h => exact absurd h.symm h02
  | 1, 2, h => exact absurd h h12
  | 2, 1, h => exact absurd h.symm h12

/-- The marked line through two distinct points {lean}`p` and {lean}`q` of $`\mathbb{P}(V)` off the
hyperplane $`\mathbb{P}(\ker \varphi)`, built on their representatives, is injective, so it is a
line of $`\mathbb{P}(V)`. -/
theorem markedLine_rep_injective {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization) :
    Injective (markedLine φ p.rep q.rep) := by
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  exact markedLine_injective (linearIndependent_pair_iff_ne.2 hpq) hp hq

/-- *Lines through two points marked on a hyperplane are the marked line.* Let $`p \ne q` be points
of $`\mathbb{P}(V)` off the hyperplane $`\mathbb{P}(\ker \varphi)`. A map
$`\mathbb{P}(K^2) \to \mathbb{P}(V)` induced by an injective linear map that sends $`[0 : 1]` into
the hyperplane, $`[1 : 1]` to {lean}`p` and $`[1 : 0]` to {lean}`q` is the map induced by the marked
line {lean}`TauCeti.markedLine φ p.rep q.rep`. -/
theorem map_eq_map_markedLine {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization)
    {A : (Fin 2 → K) →ₗ[K] V} (hA : Injective A)
    (h₀ : map A hA (mk K (Pi.single 1 1) (by simp)) ∈ (LinearMap.ker φ).projectivization)
    (h₁ : map A hA (mk K 1 one_ne_zero) = p) (h₂ : map A hA (mk K (Pi.single 0 1) (by simp)) = q) :
    map A hA = map (markedLine φ p.rep q.rep) (markedLine_rep_injective hpq hp hq) := by
  -- `A` solves the incidence conditions, so it is a nonzero multiple of the marked line.
  have hker := (mem_ker_markedLineIncidence_iff_map hA).2 ⟨h₀, h₁, h₂⟩
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp
  rw [ker_markedLineIncidence hp] at hker
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hker
  exact map_smul_eq_map _ hA

/-- *The line through two points, marked at its point on a hyperplane.* Let $`p \ne q` be points of
$`\mathbb{P}(V)` off the hyperplane $`\mathbb{P}(\ker \varphi)`. Exactly one map
$`\mathbb{P}(K^2) \to \mathbb{P}(V)` induced by an injective linear map sends the marked point
$`[0 : 1]` into the hyperplane, the marked point $`[1 : 1]` to {lean}`p` and the marked point
$`[1 : 0]` to {lean}`q`: the line through {lean}`p` and {lean}`q`, marked at its point on the
hyperplane. Over $`\mathbb{C}` this says that exactly one three-pointed line of $`\mathbb{CP}^n`
with an irreducible domain is sent to $`H \times \{p\} \times \{q\}` by the evaluation map, the
enumerative content of the three-point invariant $`\langle x, x^n, x^n\rangle_L`; it does not treat
stable maps or the invariant itself. -/
theorem existsUnique_markedLine {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p ∉ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization) :
    ∃! u : ℙ K (Fin 2 → K) → ℙ K V,
      (∃ (A : (Fin 2 → K) →ₗ[K] V) (hA : Injective A), map A hA = u) ∧
        u (mk K (Pi.single 1 1) (by simp)) ∈ (LinearMap.ker φ).projectivization ∧
        u (mk K 1 one_ne_zero) = p ∧ u (mk K (Pi.single 0 1) (by simp)) = q := by
  have hM := markedLine_rep_injective hpq hp hq
  refine ⟨map _ hM, ⟨⟨_, hM, rfl⟩, (mem_ker_markedLineIncidence_iff_map hM).1
    (LinearMap.mem_ker.2 markedLineIncidence_markedLine)⟩, ?_⟩
  rintro u ⟨⟨A, hA, rfl⟩, h₀, h₁, h₂⟩
  exact map_eq_map_markedLine hpq hp hq hA h₀ h₁ h₂

/-- *No marked line through a point of the hyperplane.* If {lean}`p` lies on the hyperplane
$`\mathbb{P}(\ker \varphi)` and {lean}`q` does not, no map $`\mathbb{P}(K^2) \to \mathbb{P}(V)`
induced by an injective linear map sends $`[0 : 1]` into the hyperplane, $`[1 : 1]` to {lean}`p` and
$`[1 : 0]` to {lean}`q`. -/
theorem not_exists_markedLine_of_mem_projectivization {p q : ℙ K V}
    (hp : p ∈ (LinearMap.ker φ).projectivization) (hq : q ∉ (LinearMap.ker φ).projectivization) :
    ¬∃ (A : (Fin 2 → K) →ₗ[K] V) (hA : Injective A),
      map A hA (mk K (Pi.single 1 1) (by simp)) ∈ (LinearMap.ker φ).projectivization ∧
        map A hA (mk K 1 one_ne_zero) = p ∧ map A hA (mk K (Pi.single 0 1) (by simp)) = q := by
  rintro ⟨A, hA, h₀, h₁, h₂⟩
  rw [mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  obtain ⟨hφ, ha, hb⟩ :=
    mem_ker_markedLineIncidence_iff.1 ((mem_ker_markedLineIncidence_iff_map hA).2 ⟨h₀, h₁, h₂⟩)
  obtain ⟨a, ha⟩ := mem_span_singleton.1 ha
  obtain ⟨b, hb⟩ := mem_span_singleton.1 hb
  -- `φ` vanishes at `A [1 : 0] = A [1 : 1] - A [0 : 1] = b q.rep`, so `b = 0`.
  have hφb : b * φ q.rep = 0 := by
    simpa [A.map_single_one_one_eq_sub, ← ha, ← hb, hp] using hφ
  have hb₀ : b = 0 := (mul_eq_zero.1 hφb).resolve_right hq
  have : A (Pi.single 0 1) = 0 := by rw [← hb, hb₀, zero_smul]
  exact (Pi.single_ne_zero_iff.2 one_ne_zero) (hA (this.trans (map_zero A).symm))

/-! ### A marked line is determined by its marked points -/

/-- *A marked line is determined by its three marked points.* If two injective linear maps
$`A B : K^2 \to V` induce maps $`\mathbb{P}(K^2) \to \mathbb{P}(V)` which agree at the marked points
$`[0 : 1]`, $`[1 : 1]` and $`[1 : 0]`, then {lean}`A` is a nonzero multiple of {lean}`B`; so the two
maps agree everywhere ({name}`Projectivization.map_smul_eq_map`). The three points $`[1 : 0]`,
$`[0 : 1]` and $`[1 : 1]` form a projective frame of $`\mathbb{P}^1`. -/
theorem exists_smul_eq_of_map_eq_of_map_eq_of_map_eq {A B : (Fin 2 → K) →ₗ[K] V}
    (hA : Injective A) (hB : Injective B)
    (h₀ : map A hA (mk K (Pi.single 1 1) (by simp)) = map B hB (mk K (Pi.single 1 1) (by simp)))
    (h₁ : map A hA (mk K 1 one_ne_zero) = map B hB (mk K 1 one_ne_zero))
    (h₂ : map A hA (mk K (Pi.single 0 1) (by simp)) = map B hB (mk K (Pi.single 0 1) (by simp))) :
    ∃ c : Kˣ, c • B = A := by
  rw [map_mk, map_mk, mk_eq_mk_iff'] at h₀ h₁ h₂
  obtain ⟨β, hβ⟩ := h₀
  obtain ⟨γ, hγ⟩ := h₁
  obtain ⟨α, hα⟩ := h₂
  -- The values of `B` at the basis vectors are independent, and `A 1 = A [1 : 0] + A [0 : 1]`
  -- forces the three scalars to agree.
  have hind : LinearIndependent K ![B (Pi.single 0 1), B (Pi.single 1 1)] := by
    have := ((Pi.basisFun K (Fin 2)).linearIndependent.map' B (LinearMap.ker_eq_bot.2 hB))
    convert this using 1
    ext i
    fin_cases i <;> simp
  have hsum : (α - γ) • B (Pi.single 0 1) + (β - γ) • B (Pi.single 1 1) = 0 := by
    have hA1 := A.map_single_one_one_eq_sub
    have hB1 := eq_sub_iff_add_eq.1 B.map_single_one_one_eq_sub
    rw [← hα, ← hβ, ← hγ, ← hB1] at hA1
    linear_combination (norm := module) hA1
  obtain ⟨hαγ, hβγ⟩ := LinearIndependent.pair_iff.1 hind _ _ hsum
  rw [sub_eq_zero] at hαγ hβγ
  have hγ₀ : γ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hγ
    exact one_ne_zero (hA (hγ.symm.trans (map_zero A).symm))
  refine ⟨Units.mk0 γ hγ₀, (Pi.basisFun K (Fin 2)).ext fun i ↦ ?_⟩
  fin_cases i
  · simpa [hαγ] using hα
  · simpa [hβγ] using hβ

/-- *Three distinct collinear points are the marked points of a marked line.* If a point {lean}`p₁`
of $`\mathbb{P}(V)`, other than {lean}`p₀` and {lean}`p₂`, lies on the line through {lean}`p₀` and
{lean}`p₂`, then some injective linear map $`A : K^2 \to V` induces a map
$`\mathbb{P}(K^2) \to \mathbb{P}(V)` sending $`[0 : 1]` to {lean}`p₀`, $`[1 : 1]` to {lean}`p₁` and
$`[1 : 0]` to {lean}`p₂`, and its range is the plane of that line. This is the existence counterpart
of {name}`TauCeti.exists_smul_eq_of_map_eq_of_map_eq_of_map_eq`, by which $`A` is unique up to a
nonzero scalar. -/
theorem exists_injective_map_eq_of_submodule_le_sup {p₀ p₁ p₂ : ℙ K V} (h₀₁ : p₀ ≠ p₁)
    (h₁₂ : p₁ ≠ p₂) (h : p₁.submodule ≤ p₀.submodule ⊔ p₂.submodule) :
    ∃ (A : (Fin 2 → K) →ₗ[K] V) (hA : Injective A),
      map A hA (mk K (Pi.single 1 1) (by simp)) = p₀ ∧ map A hA (mk K 1 one_ne_zero) = p₁ ∧
        map A hA (mk K (Pi.single 0 1) (by simp)) = p₂ ∧
        LinearMap.range A = p₀.submodule ⊔ p₂.submodule := by
  -- Write `p₁ = a p₀ + b p₂`; both coefficients are nonzero, since `p₁` is neither point.
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    mem_sup.1 (h (by rw [submodule_eq]; exact mem_span_singleton_self _))
  rw [submodule_eq, mem_span_singleton] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hne {v w : ℙ K V} {c : K} (hvw : v ≠ w) (hc : c • w.rep = v.rep) : False := by
    refine hvw ?_
    rw [← mk_rep v, ← mk_rep w, mk_eq_mk_iff']
    exact ⟨c, hc⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hne h₁₂ (by simpa using hxy)
  have hb : b ≠ 0 := by
    rintro rfl
    exact hne h₀₁.symm (by simpa using hxy)
  -- The outer points are distinct: otherwise `p₁` would lie on the line of `p₀`.
  have h₀₂ : p₀ ≠ p₂ := by
    rintro rfl
    rw [sup_idem] at h
    exact h₀₁ (submodule_injective (Submodule.eq_of_le_of_finrank_le h
      (by rw [finrank_submodule, finrank_submodule]))).symm
  have hind : LinearIndependent K ![b • p₂.rep, a • p₀.rep] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 (linearIndependent_pair_iff_ne.2 h₀₂.symm)
      (s * b) (t * a) (by simpa [mul_smul] using hst)
    exact ⟨(mul_eq_zero.1 hs).resolve_right hb, (mul_eq_zero.1 ht).resolve_right ha⟩
  refine ⟨Fintype.linearCombination K ![b • p₂.rep, a • p₀.rep],
    hind.fintypeLinearCombination_injective, ?_, ?_, ?_, ?_⟩
  · conv_rhs => rw [← mk_rep p₀]
    rw [map_mk, mk_eq_mk_iff']
    exact ⟨a, by simp [Fintype.linearCombination_apply]⟩
  · conv_rhs => rw [← mk_rep p₁]
    rw [map_mk, mk_eq_mk_iff']
    exact ⟨1, by simp [Fintype.linearCombination_apply, Fin.sum_univ_two, ← hxy, add_comm]⟩
  · conv_rhs => rw [← mk_rep p₂]
    rw [map_mk, mk_eq_mk_iff']
    exact ⟨b, by simp [Fintype.linearCombination_apply]⟩
  · rw [Fintype.range_linearCombination, Matrix.range_cons_cons_empty, span_insert,
      span_singleton_smul_eq (IsUnit.mk0 _ hb), span_singleton_smul_eq (IsUnit.mk0 _ ha),
      submodule_eq, submodule_eq, sup_comm]

/-- The marked points $`[0 : 1]`, $`[1 : 1]` and $`[1 : 0]` of $`\mathbb{P}^1` are pairwise
distinct. -/
theorem injective_markedPoints :
    Injective ![mk K (Pi.single 1 1 : Fin 2 → K) (by simp), mk K (1 : Fin 2 → K) one_ne_zero,
      mk K (Pi.single 0 1 : Fin 2 → K) (by simp)] := by
  -- Two of them are proportional only if their coordinates are, which they are not.
  intro l l' h
  fin_cases l <;> fin_cases l' <;>
    first
    | rfl
    | (obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _ _).1 h
       have h₀ := congrFun ha 0
       have h₁ := congrFun ha 1
       simp_all)

/-- A nonzero linear map on $`K^2` vanishes at no more than one of the three marked points
$`[0 : 1]`, $`[1 : 1]` and $`[1 : 0]`, since any two of them span $`K^2`. -/
theorem apply_ne_zero_pair_of_ne_zero {A : (Fin 2 → K) →ₗ[K] V} (hA : A ≠ 0) :
    (A (Pi.single 1 1) ≠ 0 ∧ A 1 ≠ 0) ∨ (A (Pi.single 1 1) ≠ 0 ∧ A (Pi.single 0 1) ≠ 0) ∨
      (A 1 ≠ 0 ∧ A (Pi.single 0 1) ≠ 0) := by
  have h1 := A.map_single_one_one_eq_sub
  -- If both columns of `A` vanish, then so does `A`.
  have hzero (h₀ : A (Pi.single 0 1) = 0) (h₁ : A (Pi.single 1 1) = 0) : False :=
    hA ((Pi.basisFun K (Fin 2)).ext fun i ↦ by fin_cases i <;> simp [h₀, h₁])
  by_contra h
  simp only [not_or, not_and_or, not_not] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases ha : A (Pi.single 1 1) = 0
  · rcases h₃ with h₃ | h₃
    · exact hzero (by rwa [ha, h₃, zero_sub, zero_eq_neg] at h1) ha
    · exact hzero h₃ ha
  · have hb : A (Pi.single 0 1) = 0 := h₂.resolve_left ha
    exact ha (by rw [h1, h₁.resolve_left ha, hb, sub_zero])

/-! ### Homogeneous coordinates of marked lines of $`\mathbb{P}^n` -/

section Coordinates

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The identification of {lean}`Fin 2 × Fin (n + 1)` with {lean}`Fin (2 * n + 1 + 1)` that lists
the first column of a linear map $`R^2 \to R^{n+1}` before the second. -/
def markedLineIndexEquiv (n : ℕ) : Fin 2 × Fin (n + 1) ≃ Fin (2 * n + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

/-- The entry {lean}`j` of the column {lean}`i` sits at position $`j + (n + 1) i`. -/
@[simp]
theorem coe_markedLineIndexEquiv_apply (n : ℕ) (i : Fin 2) (j : Fin (n + 1)) :
    (markedLineIndexEquiv n (i, j) : ℕ) = j + (n + 1) * i :=
  (rfl)

/-- Position {lean}`k` lies in the column $`k / (n + 1)`. -/
@[simp]
theorem coe_markedLineIndexEquiv_symm_apply_fst (n : ℕ) (k : Fin (2 * n + 1 + 1)) :
    (((markedLineIndexEquiv n).symm k).1 : ℕ) = k / (n + 1) :=
  (rfl)

/-- Position {lean}`k` is the entry {lean}`k % (n + 1)` of its column. -/
@[simp]
theorem coe_markedLineIndexEquiv_symm_apply_snd (n : ℕ) (k : Fin (2 * n + 1 + 1)) :
    (((markedLineIndexEquiv n).symm k).2 : ℕ) = k % (n + 1) :=
  (rfl)

variable (R) in
/-- *Homogeneous coordinates of marked lines.* The linear isomorphism between $`R^{2n+2}` and the
linear maps $`A : R^2 \to R^{n+1}` reading the coordinates of $`A[1 : 0]` and then of $`A[0 : 1]` as
a single vector ({forward}`TauCeti.markedLineCoords_single`). -/
noncomputable def markedLineCoords (n : ℕ) :
    (Fin (2 * n + 1 + 1) → R) ≃ₗ[R] (Fin 2 → R) →ₗ[R] Fin (n + 1) → R :=
  (LinearEquiv.funCongrLeft R R (markedLineIndexEquiv n)).trans <|
    (LinearEquiv.curry R R (Fin 2) (Fin (n + 1))).trans
      (LinearEquiv.piRing R (Fin (n + 1) → R) (Fin 2) R).symm

/-- The column {lean}`i` of the linear map with homogeneous coordinates {lean}`v` is the block
{lean}`i` of {lean}`v`. -/
@[simp]
theorem markedLineCoords_single (v : Fin (2 * n + 1 + 1) → R) (i : Fin 2) (j : Fin (n + 1)) :
    markedLineCoords R n v (Pi.single i 1) j = v (markedLineIndexEquiv n (i, j)) := by
  fin_cases i <;> simp [markedLineCoords]

/-- The homogeneous coordinates of a linear map $`A : R^2 \to R^{n+1}` list the entries of its
columns $`A[1 : 0]` and $`A[0 : 1]`. -/
@[simp]
theorem markedLineCoords_symm_apply (A : (Fin 2 → R) →ₗ[R] Fin (n + 1) → R) (i : Fin 2)
    (j : Fin (n + 1)) :
    (markedLineCoords R n).symm A (markedLineIndexEquiv n (i, j)) = A (Pi.single i 1) j := by
  simpa using (markedLineCoords_single ((markedLineCoords R n).symm A) i j).symm

/-- The value at $`t \in R^2` of the linear map with homogeneous coordinates $`v`, as a linear
function of $`v`. -/
noncomputable def markedLineValue (n : ℕ) (t : Fin 2 → R) :
    (Fin (2 * n + 1 + 1) → R) →ₗ[R] Fin (n + 1) → R :=
  LinearMap.applyₗ t ∘ₗ (markedLineCoords R n).toLinearMap

@[simp]
theorem markedLineValue_apply (t : Fin 2 → R) (v : Fin (2 * n + 1 + 1) → R) :
    markedLineValue n t v = markedLineCoords R n v t :=
  (rfl)

end Coordinates

end TauCeti
