/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The real extension of an integral form spanned by a hyperbolic pair

Let $`B` be a $`\mathbb{Z}`-valued bilinear form on an abelian group $`H`, and let $`v, t \in H` be
a hyperbolic pair, $`B(v, v) = B(t, t) = 0` and $`B(v, t) = B(t, v) = 1`, which spans $`H` modulo
torsion: every $`x \in H` differs from some $`a v + c t` by an element of finite additive order.
Such a form is even ({name}`LinearMap.BilinForm.even_apply_self_of_isOfFinAddOrder_span`) and
symmetric ({forward}`LinearMap.BilinForm.isSymm_of_isOfFinAddOrder_span`). This file computes its
scalar extension $`B_{\mathbb{k}} = \operatorname{baseChange}_{\mathbb{k}}(B)` to
$`\mathbb{k} \otimes_{\mathbb{Z}} H`, for a field $`\mathbb{k}` of characteristic zero, typically
$`\mathbb{R}`.

Torsion dies in $`\mathbb{k} \otimes_{\mathbb{Z}} H`
({name}`TauCeti.tmul_eq_zero_of_isOfFinAddOrder`), so $`\mathbb{k} \otimes_{\mathbb{Z}} H` is the
direct sum of the lines through $`1 \otimes v` and $`1 \otimes t`. The quadratic form
$`x \mapsto B_{\mathbb{k}} x x` vanishes on both lines, and its polar form pairs them perfectly:
$`\operatorname{polar}(a(1 \otimes v), c(1 \otimes t)) = 2ac`. Hence:

* $`\mathbb{k} \otimes_{\mathbb{Z}} H` has dimension two
  ({forward}`LinearMap.BilinForm.finrank_tensorProduct_eq_two_of_isOfFinAddOrder_span`);
* the quadratic form of $`B_{\mathbb{k}}` is nondegenerate
  ({forward}`LinearMap.BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span`);
* over a linearly ordered field both of its indices of inertia are one
  ({forward}`LinearMap.BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span`,
  {forward}`LinearMap.BilinForm.sigNeg_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span`),
  by the signature of a form split by complementary totally isotropic subspaces
  ({name}`QuadraticForm.sigPos_eq_finrank_of_isCompl`).

The vector $`1 \otimes t + L (1 \otimes v)` has square $`2L`
({forward}`LinearMap.BilinForm.baseChange_apply_tmul_add_smul_tmul_self`). Over a linearly ordered
field, the null vector $`1 \otimes t` then picks out a half of the positive cone
$`\{y \mid B_{\mathbb{k}}(y, y) > 0\}`: a vector $`y` of positive square pairs positively with
$`1 \otimes t + L (1 \otimes v)`, for one or every $`L > 0`, exactly when it pairs positively with
$`1 \otimes t` ({forward}`LinearMap.BilinForm.baseChange_apply_tmul_add_smul_tmul_pos_iff`), by the
light-cone lemma {name}`QuadraticForm.polar_pos_iff_polar_pos`.

Nondegeneracy holds more generally for a finite family of hyperbolic pairs $`v(i), t(i)` with
$`B(t(i), t(j)) = 0` and $`B(v(i), t(j)) = B(t(j), v(i)) = \delta_{ij}` spanning $`H` modulo torsion
({forward}`LinearMap.BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_sum`): the
span of the $`1 \otimes v i` is a complement of the totally isotropic span of the $`1 \otimes t i`,
and the polar form pairs the two perfectly. The single pair is the case of a one-element family. The
intersection form of $`(\mathbb{R} / \mathbb{Z}) \times Y` for any closed oriented three-manifold
$`Y` with finitely generated $`H_1(Y; \mathbb{Z})` has such a family (see
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm")}`TauCeti.HomologicalOrientation.nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle`).

The example is the intersection form of the symplectic product
$`X = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of the circle with the mapping torus
$`Y_{\varphi}` of a surface diffeomorphism with $`b_1(Y_{\varphi}) = 1`, in the setting of
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber")}`TauCeti.SmoothMappingTorus.apply_self_sub_apply_canonical_eq`:
$`H = H^2(X; \mathbb{Z})`, $`v` is the pullback of a class of $`H^2(Y_{\varphi}; \mathbb{Z})`
pairing to one with the fibre, and $`t = [ds \land dt]`. Writing $`t` as
$`[ds] \smile \operatorname{pr}_2^* a` for a generator $`a` of $`H^1(Y_{\varphi}; \mathbb{Z})`, the
classes $`v, t` span $`H^2(X; \mathbb{Z})` modulo torsion
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct")}`TauCeti.MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_addCircleProd`).
They form a hyperbolic pair for a generator $`a` with
$`\langle v \smile a, [Y_{\varphi}] \rangle = 1`, which Poincaré duality on $`Y_{\varphi}` provides
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm")}`TauCeti.MappingTorus.exists_forall_eq_zsmul_and_singularCupPairing_eq_one`).
The results then give $`b_2^+ = b_2^- = 1` for the real extension of the intersection form
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm")}`TauCeti.MappingTorus.sigPos_eq_one_and_sigNeg_eq_one_singularCupPairing_addCircleProd`);
with $`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})` this says
$`b_2(X) = 2` and $`b_2^+(X) = b_2^-(X) = 1`. Together with the evenness of the intersection form,
which excludes classes of square $`-1`, this places $`X` among the minimal four-manifolds with
$`b_2^+ = 1`, where Seiberg–Witten invariants depend on a chamber.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
-/

public section

open scoped TensorProduct

namespace LinearMap.BilinForm

variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module ℤ H] {B : LinearMap.BilinForm ℤ H}
  {v t : H}

/-- A $`\mathbb{Z}`-valued form on a group spanned modulo torsion by {lean}`v` and {lean}`t` is
symmetric as soon as {lean}`B v t = B t v`, since it sees each argument only modulo torsion. In
particular a form spanned by a hyperbolic pair is symmetric, as is its scalar extension
$`B_{\mathbb{k}}` ({name}`IsSymm.baseChange`). -/
theorem isSymm_of_isOfFinAddOrder_span (hvt : B v t = B t v)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) : B.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, c, hx⟩ := hspan x
  obtain ⟨a', c', hy⟩ := hspan y
  rw [B.apply_eq_apply_of_isOfFinAddOrder_sub_left hx,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_right hy,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_left hy,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_right hx]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvt]
  ring

/-- The scalar extension $`B_{\mathbb{k}}` of a $`\mathbb{Z}`-valued form spanned modulo torsion by
{lean}`v` and {lean}`t` is symmetric as soon as {lean}`B v t = B t v`. -/
theorem isSymm_baseChange_of_isOfFinAddOrder_span (hvt : B v t = B t v)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    (B.baseChange 𝕜).IsSymm :=
  isSymm_iff.mpr <| IsSymm.baseChange 𝕜 <| isSymm_iff.mp (isSymm_of_isOfFinAddOrder_span hvt hspan)

/-- For a hyperbolic pair $`v, t`, the vector $`1 \otimes t + L (1 \otimes v)` has square $`2L` for
$`B_{\mathbb{k}}`. -/
theorem baseChange_apply_tmul_add_smul_tmul_self (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1) (L : 𝕜) :
    B.baseChange 𝕜 ((1 : 𝕜) ⊗ₜ t + L • (1 : 𝕜) ⊗ₜ v) ((1 : 𝕜) ⊗ₜ t + L • (1 : 𝕜) ⊗ₜ v) =
      2 * L := by
  simp [hv, ht, hvt, htv]
  ring

/-- The polar form of $`B_{\mathbb{k}}` on $`a (1 \otimes v)` and $`c (1 \otimes t)`, for a
hyperbolic pair $`v, t`, is $`2ac`. -/
private theorem polar_toQuadraticMap_baseChange_smul_one_tmul (hvt : B v t = 1) (htv : B t v = 1)
    (a c : 𝕜) :
    QuadraticMap.polar (B.baseChange 𝕜).toQuadraticMap (a • (1 ⊗ₜ v)) (c • (1 ⊗ₜ t)) =
      2 * (a * c) := by
  rw [BilinMap.polar_toQuadraticMap]
  simp [hvt, htv]
  ring

section CharZero

variable [CharZero 𝕜]

/-- For a hyperbolic pair $`v, t`, the tensors $`1 \otimes v` and $`1 \otimes t` are nonzero, since
their polar pairing for $`B_{\mathbb{k}}` is $`2`. -/
private theorem one_tmul_ne_zero (hvt : B v t = 1) (htv : B t v = 1) :
    (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0 ∧ (1 : 𝕜) ⊗ₜ[ℤ] t ≠ 0 := by
  have h := polar_toQuadraticMap_baseChange_smul_one_tmul (𝕜 := 𝕜) hvt htv 1 1
  rw [one_smul, one_smul, mul_one, mul_one] at h
  constructor <;> intro h0
  · rw [h0, QuadraticMap.polar_zero_left] at h
    exact two_ne_zero h.symm
  · rw [h0, QuadraticMap.polar_zero_right] at h
    exact two_ne_zero h.symm

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v t : ι → H}

omit [CharZero 𝕜] in
/-- The polar form of $`B_{\mathbb{k}}` on a combination $`\sum_i a(i) (1 \otimes v(i))` and
$`1 \otimes t k`, for a family of hyperbolic pairs $`v(i), t(i)`, is {lean}`2 * a k`. -/
private theorem polar_toQuadraticMap_baseChange_sum_smul_one_tmul_left
    (hvt : ∀ i j, B (v i) (t j) = if i = j then 1 else 0)
    (htv : ∀ i j, B (t i) (v j) = if i = j then 1 else 0) (a : ι → 𝕜) (k : ι) :
    QuadraticMap.polar (B.baseChange 𝕜).toQuadraticMap (∑ i, a i • ((1 : 𝕜) ⊗ₜ v i))
      ((1 : 𝕜) ⊗ₜ t k) = 2 * a k := by
  rw [BilinMap.polar_toQuadraticMap]
  simp [map_sum, hvt, htv]
  ring

omit [CharZero 𝕜] in
/-- The polar form of $`B_{\mathbb{k}}` on $`1 \otimes v k` and a combination
$`\sum_i c(i) (1 \otimes t(i))`, for a family of hyperbolic pairs $`v(i), t(i)`, is {lean}`2 * c k`.
-/
private theorem polar_toQuadraticMap_baseChange_sum_smul_one_tmul_right
    (hvt : ∀ i j, B (v i) (t j) = if i = j then 1 else 0)
    (htv : ∀ i j, B (t i) (v j) = if i = j then 1 else 0) (c : ι → 𝕜) (k : ι) :
    QuadraticMap.polar (B.baseChange 𝕜).toQuadraticMap ((1 : 𝕜) ⊗ₜ v k)
      (∑ i, c i • ((1 : 𝕜) ⊗ₜ t i)) = 2 * c k := by
  rw [BilinMap.polar_toQuadraticMap]
  simp [map_sum, hvt, htv, eq_comm (a := k)]
  ring

omit [CharZero 𝕜] [Fintype ι] [DecidableEq ι] in
/-- The span of the $`1 \otimes t i` is totally isotropic for $`B_{\mathbb{k}}` when the $`t(i)` are
pairwise orthogonal isotropic vectors for {lean}`B`. -/
private theorem isTotallyIsotropic_span_range_one_tmul (ht : ∀ i j, B (t i) (t j) = 0) :
    (B.baseChange 𝕜).toQuadraticMap.IsTotallyIsotropic
      (Submodule.span 𝕜 (Set.range fun i ↦ (1 : 𝕜) ⊗ₜ[ℤ] t i)) := by
  refine QuadraticMap.isTotallyIsotropic_span_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    simp [BilinMap.toQuadraticMap_apply, ht]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp [BilinMap.polar_toQuadraticMap, ht]

omit [Fintype ι] in
/-- For a family of hyperbolic pairs $`v(i), t(i)`, a vector of the span of the $`1 \otimes v i`
which is polar orthogonal for $`B_{\mathbb{k}}` to the span of the $`1 \otimes t i` vanishes. -/
private theorem eq_zero_of_mem_span_range_one_tmul_of_polar_eq_zero [Finite ι]
    (hvt : ∀ i j, B (v i) (t j) = if i = j then 1 else 0)
    (htv : ∀ i j, B (t i) (v j) = if i = j then 1 else 0) {x : 𝕜 ⊗[ℤ] H}
    (hx : x ∈ Submodule.span 𝕜 (Set.range fun i ↦ (1 : 𝕜) ⊗ₜ[ℤ] v i))
    (h : ∀ y ∈ Submodule.span 𝕜 (Set.range fun i ↦ (1 : 𝕜) ⊗ₜ[ℤ] t i),
      QuadraticMap.polar (B.baseChange 𝕜).toQuadraticMap x y = 0) :
    x = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  have ha : a = 0 := funext fun k ↦ by
    have hk := h _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [polar_toQuadraticMap_baseChange_sum_smul_one_tmul_left hvt htv] at hk
    simpa using hk
  simp [ha]

/-- If a family of hyperbolic pairs $`v(i), t(i)` with $`B(t(i), t(j)) = 0` spans {lean}`H` modulo
torsion, then $`\mathbb{k} \otimes_{\mathbb{Z}} H` is the direct sum of the spans of the
$`1 \otimes v i` and of the $`1 \otimes t i`. -/
private theorem isCompl_span_range_one_tmul (ht : ∀ i j, B (t i) (t j) = 0)
    (hvt : ∀ i j, B (v i) (t j) = if i = j then 1 else 0)
    (htv : ∀ i j, B (t i) (v j) = if i = j then 1 else 0)
    (hspan : ∀ x : H, ∃ a c : ι → ℤ, IsOfFinAddOrder (x - (∑ i, a i • v i + ∑ i, c i • t i))) :
    IsCompl (Submodule.span 𝕜 (Set.range fun i ↦ (1 : 𝕜) ⊗ₜ[ℤ] v i))
      (Submodule.span 𝕜 (Set.range fun i ↦ (1 : 𝕜) ⊗ₜ[ℤ] t i)) :=
  -- The torsion of `H` dies in `𝕜 ⊗[ℤ] H`, so the two spans together span it; a vector of both is
  -- polar orthogonal to the span of the `1 ⊗ t i`, since that span is totally isotropic.
  ⟨Submodule.disjoint_def.mpr fun _ hxV hxW ↦
      eq_zero_of_mem_span_range_one_tmul_of_polar_eq_zero hvt htv hxV fun _ hy ↦
        (isTotallyIsotropic_span_range_one_tmul ht).polar_eq_zero hxW hy,
    codisjoint_iff.mpr
      (TauCeti.span_range_one_tmul_sup_span_range_one_tmul_eq_top_of_isOfFinAddOrder hspan)⟩

/-- *The scalar extension of a form spanned by finitely many hyperbolic pairs is nondegenerate.* Let
$`v(i), t(i)`, $`i \in \iota`, be a finite family of vectors of {lean}`H` with $`B(t(i), t(j)) = 0`
and $`B(v(i), t(j)) = B(t(j), v(i)) = \delta_{ij}`, which spans {lean}`H` modulo torsion: every
$`x \in H` differs from some $`\sum_i a(i) v(i) + \sum_i c(i) t(i)` by an element of finite additive
order. Then over any field {lean}`𝕜` of characteristic zero the quadratic form
$`x \mapsto B_{\mathbb{k}} x x` on $`\mathbb{k} \otimes_{\mathbb{Z}} H` is nondegenerate. For the
intersection form on $`H = H^2((\mathbb{R} / \mathbb{Z}) \times Y; \mathbb{Z})` of the product of a
circle with a closed oriented three-manifold, such a family comes from the classes of
$`H^2(Y; \mathbb{Z})` and $`H^1(Y; \mathbb{Z})` that Poincaré duality pairs perfectly modulo
torsion. -/
theorem nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_sum
    (ht : ∀ i j, B (t i) (t j) = 0) (hvt : ∀ i j, B (v i) (t j) = if i = j then 1 else 0)
    (htv : ∀ i j, B (t i) (v j) = if i = j then 1 else 0)
    (hspan : ∀ x : H, ∃ a c : ι → ℤ, IsOfFinAddOrder (x - (∑ i, a i • v i + ∑ i, c i • t i))) :
    (B.baseChange 𝕜).toQuadraticMap.Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_isCompl (isCompl_span_range_one_tmul ht hvt htv hspan)
    (isTotallyIsotropic_span_range_one_tmul ht)
    (fun _ hx h ↦ eq_zero_of_mem_span_range_one_tmul_of_polar_eq_zero hvt htv hx h)
    fun y hy h ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hy
  have hc : c = 0 := funext fun k ↦ by
    have hk := h _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [polar_toQuadraticMap_baseChange_sum_smul_one_tmul_right hvt htv] at hk
    simpa using hk
  simp [hc]

end Family

omit [Module ℤ H] [CharZero 𝕜] in
/-- A pair $`v, t` spanning {lean}`H` modulo torsion spans it as a family indexed by {name}`Unit`.
-/
private theorem exists_isOfFinAddOrder_sub_sum_unit
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) (x : H) :
    ∃ a c : Unit → ℤ, IsOfFinAddOrder (x - (∑ i, a i • v + ∑ i, c i • t)) := by
  obtain ⟨a, c, hx⟩ := hspan x
  exact ⟨fun _ ↦ a, fun _ ↦ c, by simpa using hx⟩

omit [CharZero 𝕜] in
/-- The line through $`1 \otimes x` is totally isotropic for $`B_{\mathbb{k}}` when {lean}`x` is
isotropic for {lean}`B`. -/
private theorem isTotallyIsotropic_span_one_tmul {x : H} (hx : B x x = 0) :
    (B.baseChange 𝕜).toQuadraticMap.IsTotallyIsotropic (𝕜 ∙ ((1 : 𝕜) ⊗ₜ[ℤ] x)) := by
  have h := isTotallyIsotropic_span_range_one_tmul (𝕜 := 𝕜) (B := B) (t := fun _ : Unit ↦ x)
    fun _ _ ↦ hx
  rwa [Set.range_const] at h

/-- If $`v, t` is a hyperbolic pair spanning {lean}`H` modulo torsion, then
$`\mathbb{k} \otimes_{\mathbb{Z}} H` is the direct sum of the lines through $`1 \otimes v` and
$`1 \otimes t`. -/
private theorem isCompl_span_one_tmul (ht : B t t = 0) (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    IsCompl (𝕜 ∙ ((1 : 𝕜) ⊗ₜ[ℤ] v)) (𝕜 ∙ ((1 : 𝕜) ⊗ₜ[ℤ] t)) := by
  have h := isCompl_span_range_one_tmul (𝕜 := 𝕜) (B := B) (v := fun _ : Unit ↦ v)
    (t := fun _ ↦ t) (fun _ _ ↦ ht) (fun _ _ ↦ by simpa using hvt) (fun _ _ ↦ by simpa using htv)
    (exists_isOfFinAddOrder_sub_sum_unit hspan)
  rwa [Set.range_const, Set.range_const] at h

/-- *The scalar extension of a form spanned by a hyperbolic pair is a plane.* If $`v, t` is a
hyperbolic pair of a $`\mathbb{Z}`-valued form {lean}`B` spanning {lean}`H` modulo torsion, then
$`\mathbb{k} \otimes_{\mathbb{Z}} H` has dimension two over any field {lean}`𝕜` of characteristic
zero. When {lean}`B` is the intersection form on $`H = H^2(X; \mathbb{Z})` of a closed oriented
four-manifold $`X`, this is $`b_2(X) = 2`. -/
theorem finrank_tensorProduct_eq_two_of_isOfFinAddOrder_span (ht : B t t = 0) (hvt : B v t = 1)
    (htv : B t v = 1) (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    Module.finrank 𝕜 (𝕜 ⊗[ℤ] H) = 2 := by
  have hAB := isCompl_span_one_tmul (𝕜 := 𝕜) ht hvt htv hspan
  have : Module.Finite 𝕜 (𝕜 ⊗[ℤ] H) := ⟨by
    rw [← hAB.sup_eq_top]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)⟩
  obtain ⟨hv0, ht0⟩ := one_tmul_ne_zero (𝕜 := 𝕜) hvt htv
  rw [← Submodule.finrank_add_eq_of_isCompl hAB, finrank_span_singleton hv0,
    finrank_span_singleton ht0]

/-- If $`v, t` is a hyperbolic pair of a $`\mathbb{Z}`-valued form {lean}`B` spanning {lean}`H`
modulo torsion, then $`\mathbb{k} \otimes_{\mathbb{Z}} H` is finite-dimensional over any field
{lean}`𝕜` of characteristic zero. -/
theorem finiteDimensional_tensorProduct_of_isOfFinAddOrder_span (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    FiniteDimensional 𝕜 (𝕜 ⊗[ℤ] H) :=
  Module.finite_of_finrank_eq_succ (finrank_tensorProduct_eq_two_of_isOfFinAddOrder_span ht hvt htv
    hspan)

/-- *The scalar extension of a form spanned by a hyperbolic pair is nondegenerate.* If $`v, t` is a
hyperbolic pair of a $`\mathbb{Z}`-valued form {lean}`B` spanning {lean}`H` modulo torsion, then
over any field {lean}`𝕜` of characteristic zero the quadratic form $`x \mapsto B_{\mathbb{k}} x x`
on $`\mathbb{k} \otimes_{\mathbb{Z}} H` is nondegenerate. -/
theorem nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    (B.baseChange 𝕜).toQuadraticMap.Nondegenerate :=
  nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_sum (ι := Unit) (v := fun _ ↦ v)
    (t := fun _ ↦ t) (fun _ _ ↦ ht) (fun _ _ ↦ by simpa using hvt) (fun _ _ ↦ by simpa using htv)
    (exists_isOfFinAddOrder_sub_sum_unit hspan)

end CharZero

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- *Positive index one.* If $`v, t` is a hyperbolic pair of a $`\mathbb{Z}`-valued form {lean}`B`
spanning {lean}`H` modulo torsion, then over a linearly ordered field {lean}`𝕜` the quadratic form
$`x \mapsto B_{\mathbb{k}} x x` on $`\mathbb{k} \otimes_{\mathbb{Z}} H` has positive index of
inertia one. When {lean}`B` is the intersection form on $`H = H^2(X; \mathbb{Z})` of a closed
oriented four-manifold $`X` and $`\mathbb{k} = \mathbb{R}`, this is $`b_2^+(X) = 1`. -/
theorem sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span (hv : B v v = 0)
    (ht : B t t = 0) (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    sigPos (B.baseChange 𝕜).toQuadraticMap = 1 := by
  have := finiteDimensional_tensorProduct_of_isOfFinAddOrder_span (𝕜 := 𝕜) ht hvt htv hspan
  rw [QuadraticForm.sigPos_eq_finrank_of_isCompl _
      (nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span ht hvt htv hspan)
      (isCompl_span_one_tmul ht hvt htv hspan)
      (isTotallyIsotropic_span_one_tmul hv)
      (isTotallyIsotropic_span_one_tmul ht),
    finrank_span_singleton (one_tmul_ne_zero hvt htv).1]

/-- *Negative index one.* If $`v, t` is a hyperbolic pair of a $`\mathbb{Z}`-valued form {lean}`B`
spanning {lean}`H` modulo torsion, then over a linearly ordered field {lean}`𝕜` the quadratic form
$`x \mapsto B_{\mathbb{k}} x x` on $`\mathbb{k} \otimes_{\mathbb{Z}} H` has negative index of
inertia one. When {lean}`B` is the intersection form on $`H = H^2(X; \mathbb{Z})` of a closed
oriented four-manifold $`X` and $`\mathbb{k} = \mathbb{R}`, this is $`b_2^-(X) = 1`. -/
theorem sigNeg_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span (hv : B v v = 0)
    (ht : B t t = 0) (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) :
    sigNeg (B.baseChange 𝕜).toQuadraticMap = 1 := by
  rw [QuadraticForm.sigNeg_eq_sigPos_of_isCompl _ (isCompl_span_one_tmul ht hvt htv hspan)
      (isTotallyIsotropic_span_one_tmul hv)
      (isTotallyIsotropic_span_one_tmul ht),
    sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span hv ht hvt htv hspan]

/-- *The half of the positive cone containing $`t + L v`.* Let $`v, t` be a hyperbolic pair of a
$`\mathbb{Z}`-valued form {lean}`B` spanning {lean}`H` modulo torsion. A vector {lean}`y` of
$`\mathbb{k} \otimes_{\mathbb{Z}} H` with $`B_{\mathbb{k}} y y > 0` pairs positively with
$`1 \otimes t + L (1 \otimes v)`, for some or equivalently every $`L > 0`, exactly when it pairs
positively with $`1 \otimes t`. In coordinates $`y = \alpha (1 \otimes t) + \beta (1 \otimes v)`
with $`\alpha\beta > 0`, both conditions say $`\alpha, \beta > 0`. -/
theorem baseChange_apply_tmul_add_smul_tmul_pos_iff (hv : B v v = 0) (ht : B t t = 0)
    (hvt : B v t = 1) (htv : B t v = 1)
    (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t))) {L : 𝕜} (hL : 0 < L)
    {y : 𝕜 ⊗[ℤ] H} (hy : 0 < B.baseChange 𝕜 y y) :
    0 < B.baseChange 𝕜 y ((1 : 𝕜) ⊗ₜ t + L • (1 : 𝕜) ⊗ₜ v) ↔
      0 < B.baseChange 𝕜 y ((1 : 𝕜) ⊗ₜ t) := by
  have := finiteDimensional_tensorProduct_of_isOfFinAddOrder_span (𝕜 := 𝕜) ht hvt htv hspan
  have hsymm := isSymm_baseChange_of_isOfFinAddOrder_span (𝕜 := 𝕜) (hvt.trans htv.symm) hspan
  -- `1 ⊗ t` is a nonzero null vector, and `1 ⊗ t + L (1 ⊗ v)` has square `2L > 0`.
  have h := QuadraticForm.polar_pos_iff_polar_pos (x := (1 : 𝕜) ⊗ₜ t) (y := y)
    (z := (1 : 𝕜) ⊗ₜ t + L • (1 : 𝕜) ⊗ₜ v)
    (nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span ht hvt htv hspan)
    (sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span hv ht hvt htv hspan).le
    (by simp [ht]) (one_tmul_ne_zero hvt htv).2 (by rwa [BilinMap.toQuadraticMap_apply])
    (by rw [BilinMap.toQuadraticMap_apply, baseChange_apply_tmul_add_smul_tmul_self hv ht hvt htv]
        positivity)
    (by rw [hsymm.polar_toQuadraticMap]; simp [ht, htv, hL])
  rw [hsymm.polar_toQuadraticMap, hsymm.polar_toQuadraticMap, hsymm.eq ((1 : 𝕜) ⊗ₜ t) y] at h
  exact ⟨fun h' ↦ by linarith [h.1 (by linarith)], fun h' ↦ by linarith [h.2 (by linarith)]⟩

end LinearMap.BilinForm
