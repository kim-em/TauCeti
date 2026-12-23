/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Data.SignType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local indices and local degrees under a change of frame of the target

A finite-dimensional reduction of a nonlinear elliptic equation counts the solutions of the equation
as the zeros of a section of an obstruction bundle over a finite-dimensional parameter space. In a
chart the parameters are points of an open set $`U` of a manifold $`M`, and the obstruction bundle
is trivialized, so the section becomes a map $`F : M \to V` into a finite-dimensional real vector
space; its zeros in $`U` are counted with orientation signs by the local degree of $`F` on $`U` at
$`0` ({name}`TauCeti.HomologicalOrientation.localDegree`). Another trivialization of the obstruction
bundle reads the section as $`p \mapsto T(p)(F(p))`, for a continuous family $`T(p)` of invertible
linear maps of $`V`, the _change of frame_. This file shows how the count transforms, and so when
two charts of the same finite model give the same count.

* *Local indices.* At a zero $`x` of $`F`, the local index of $`p \mapsto T(p)(F(p))` is
  $`\operatorname{sign}(\det(T, x))` times that of $`F`, provided $`T` is continuous at $`x` and
  $`T(x)` is invertible
  ({forward}`TauCeti.HomologicalOrientation.localIndex_eq_sign_det_mul_of_eventually_eq_apply`).
  Only the value of the frame at the zero matters: near $`x`, $`T(p)(F(p))` differs from
  $`T(x)(F(p))` by $`(T(p) - T(x))(F(p))`, which is $`o(\|F p\|)`, so Rouché's principle reduces to
  the constant frame $`T(x)`, whose effect is the sign of its determinant
  ({name}`TauCeti.HomologicalOrientation.localIndex_eq_sign_det_mul_of_isLittleO`). The hypothesis
  $`F(x) = 0` cannot be dropped: for $`F` constant and nonzero the local index of $`F` vanishes,
  while $`p \mapsto T(p)(F(p))` may be a local homeomorphism.
* *Local degrees.* When $`F` has finitely many zeros in $`U` and $`T` is invertible on $`U` and
  continuous at the zeros, the local degree of $`p \mapsto T(p)(F(p))` on $`U` is the sum over the
  zeros of $`F` of $`\operatorname{sign}(\det(T, x))` times the local index of $`F`
  ({forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_sign_det_mul`). In
  particular, a frame whose determinant has the same sign $`s` at every zero multiplies the count by
  $`s` ({forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul`), and an
  orientation-preserving frame does not change it
  ({forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_det_pos`).
* *Changes of chart.* Two charts of a finite model with parameters in a finite-dimensional real
  vector space $`E` are related near a zero $`x` by a change of parameters $`\varphi`, strictly
  differentiable at $`x` with derivative $`\varphi'`, and a change of frame $`T`:
  $`F_2(\varphi(p)) = T(p)(F_1(p))`. The local indices then satisfy
  $`\operatorname{ind}_{\varphi(x)} F_2 = \operatorname{sign}(\det \varphi' \cdot \det T(x)) \cdot \operatorname{ind}_x F_1`
  ({forward}`TauCeti.HomologicalOrientation.localIndex_apply_eq_sign_mul_of_eventually_eq_apply`),
  by the change of coordinates of the source
  ({name}`TauCeti.HomologicalOrientation.localIndex_comp_eq_mul_sign_det`). If $`\varphi` maps the
  zeros of $`F_1` in $`U_1` bijectively onto the zeros of $`F_2` in $`U_2`, so that no solution is
  omitted or counted twice, and the two changes together preserve orientations at every zero,
  $`\det \varphi' \cdot \det T > 0`, then the two charts give the same count
  ({forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_bijOn`). More generally, a
  change of chart with the same orientation sign $`s` at every zero multiplies the count by $`s`
  ({forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_bijOn`).

## Main results

* {forward}`TauCeti.HomologicalOrientation.localIndex_eq_sign_det_mul_of_eventually_eq_apply`: the
  local index at a zero under a change of frame.
* {forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_sign_det_mul`,
  {forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul`,
  {forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_det_pos`: the local degree on
  an open set with finitely many zeros under a change of frame.
* {forward}`TauCeti.HomologicalOrientation.localIndex_apply_eq_sign_mul_of_eventually_eq_apply`,
  {forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_bijOn`,
  {forward}`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_bijOn`: local indices and
  local degrees under a change of chart.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334 (the oriented count of the zeros of the obstruction
  section of a finite-dimensional reduction).
* K. Deimling, _Nonlinear Functional Analysis_, Springer, 1985, Chapter 1, §3 (Rouché's principle
  and the product formula for the degree).
-/

public section

open Filter Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

section Frame

variable {M G V : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [ChartedSpace G M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (o : HomologicalOrientation M G n)
  (o' : HomologicalOrientation V V n) (hV : finrank ℝ V = n)

include hV in
/-- *The local index at a zero under a change of frame of the target.* Let {lean}`x` be a zero of
$`F : M \to V`, and let {lean}`G'` agree near {lean}`x` with $`p \mapsto T(p)(F(p))` for a family
{lean}`T` of linear maps of {lean}`V` continuous at {lean}`x`, with {lean}`T x` invertible. Then the
local index of {lean}`G'` at {lean}`x` is $`\operatorname{sign}(\det(T, x))` times that of
{lean}`F`. -/
theorem localIndex_eq_sign_det_mul_of_eventually_eq_apply {F G' : C(M, V)}
    {T : M → V →L[ℝ] V} {x : M} (hG' : ∀ᶠ p in 𝓝 x, G' p = T p (F p)) (hT : ContinuousAt T x)
    (hdet : (T x).det ≠ 0) (hF : F x = 0) :
    o.localIndex o' G' x = SignType.sign (T x).det * o.localIndex o' F x := by
  refine o.localIndex_eq_sign_det_mul_of_isLittleO o' hV hF hdet ?_
  -- Near `x`, `G' p - T x (F p) = (T p - T x) (F p)`, and `‖T p - T x‖ → 0`.
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [hG', hT.eventually (Metric.ball_mem_nhds (T x) hc)] with p hp hTp
  rw [dist_eq_norm] at hTp
  calc ‖G' p - T x (F p)‖ = ‖(T p - T x) (F p)‖ := by simp [hp]
    _ ≤ ‖T p - T x‖ * ‖F p‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ c * ‖F p‖ := by gcongr

variable (hG : finrank ℝ G = n)

include hV hG in
/-- *The local degree under a change of frame of the target.* Let $`F : M \to V` have finitely many
zeros in the open set {lean}`U`, and let {lean}`G'` agree on {lean}`U` with $`p \mapsto T(p)(F(p))`
for a family {lean}`T` of invertible linear maps of {lean}`V`, continuous at the zeros of {lean}`F`
in {lean}`U`. Then the local degree of {lean}`G'` on {lean}`U` at $`0` is the sum over these zeros
of $`\operatorname{sign}(\det(T, x))` times the local index of {lean}`F`. -/
theorem localDegree_restrict_eq_sum_sign_det_mul {U : Opens M} {F G' : C(M, V)}
    {T : M → V →L[ℝ] V} (hG' : ∀ p ∈ U, G' p = T p (F p)) (hdet : ∀ p ∈ U, (T p).det ≠ 0)
    (hT : ∀ p ∈ U, F p = 0 → ContinuousAt T p) (hZ : (F ⁻¹' {0} ∩ U).Finite) :
    (o.comap U.isOpenEmbedding').localDegree o' hG (G'.restrict U) 0 =
      ∑ x ∈ hZ.toFinset, SignType.sign (T x).det * o.localIndex o' F x := by
  -- On `U` the zeros of `G'` are those of `F`, since every `T p` is injective there.
  have hZG : G' ⁻¹' {0} ∩ U = F ⁻¹' {0} ∩ U := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
    intro hp
    rw [hG' p hp, ← (T p).toContinuousLinearEquivOfDetNeZero_apply (hdet p hp)]
    exact ((T p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).map_eq_zero_iff
  have hZ' : (G' ⁻¹' {0} ∩ U).Finite := hZG ▸ hZ
  have hfin : hZ'.toFinset = hZ.toFinset := by simp [hZG]
  rw [o.localDegree_restrict_eq_sum_localIndex o' hG hV hZ', hfin]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finite.mem_toFinset, mem_inter_iff, mem_preimage, mem_singleton_iff] at hx
  exact o.localIndex_eq_sign_det_mul_of_eventually_eq_apply o' hV
    (eventually_of_mem (U.isOpen.mem_nhds hx.2) hG') (hT x hx.2 hx.1) (hdet x hx.2) hx.1

include hV hG in
/-- *A change of frame of constant orientation behaviour multiplies the local degree by its sign.*
If, in the situation of {name}`localDegree_restrict_eq_sum_sign_det_mul`, the determinant of the
frame has the same sign {lean}`s` at every zero of {lean}`F` in {lean}`U`, then the local degree of
{lean}`G'` on {lean}`U` at $`0` is {lean}`s` times that of {lean}`F`. -/
theorem localDegree_restrict_eq_sign_mul {U : Opens M} {F G' : C(M, V)} {T : M → V →L[ℝ] V}
    {s : SignType} (hG' : ∀ p ∈ U, G' p = T p (F p)) (hdet : ∀ p ∈ U, (T p).det ≠ 0)
    (hT : ∀ p ∈ U, F p = 0 → ContinuousAt T p) (hs : ∀ p ∈ U, F p = 0 → SignType.sign (T p).det = s)
    (hZ : (F ⁻¹' {0} ∩ U).Finite) :
    (o.comap U.isOpenEmbedding').localDegree o' hG (G'.restrict U) 0 =
      s * (o.comap U.isOpenEmbedding').localDegree o' hG (F.restrict U) 0 := by
  rw [o.localDegree_restrict_eq_sum_sign_det_mul o' hV hG hG' hdet hT hZ,
    o.localDegree_restrict_eq_sum_localIndex o' hG hV hZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finite.mem_toFinset, mem_inter_iff, mem_preimage, mem_singleton_iff] at hx
  rw [hs x hx.2 hx.1]

include hV hG in
/-- *An orientation-preserving change of frame does not change the local degree.* If, in the
situation of {name}`localDegree_restrict_eq_sum_sign_det_mul`, the determinant of the frame is
positive at every zero of {lean}`F` in {lean}`U`, then {lean}`G'` and {lean}`F` have the same local
degree on {lean}`U` at $`0`. -/
theorem localDegree_restrict_eq_of_det_pos {U : Opens M} {F G' : C(M, V)} {T : M → V →L[ℝ] V}
    (hG' : ∀ p ∈ U, G' p = T p (F p)) (hdet : ∀ p ∈ U, (T p).det ≠ 0)
    (hT : ∀ p ∈ U, F p = 0 → ContinuousAt T p) (hpos : ∀ p ∈ U, F p = 0 → 0 < (T p).det)
    (hZ : (F ⁻¹' {0} ∩ U).Finite) :
    (o.comap U.isOpenEmbedding').localDegree o' hG (G'.restrict U) 0 =
      (o.comap U.isOpenEmbedding').localDegree o' hG (F.restrict U) 0 := by
  simpa using o.localDegree_restrict_eq_sign_mul o' hV hG (s := 1) hG' hdet hT
    (fun p hp hFp ↦ sign_pos (hpos p hp hFp)) hZ

end Frame

section Chart

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation E E n) (o' : HomologicalOrientation V V n) (hV : finrank ℝ V = n)

include hV in
/-- *The local index at a zero under a change of chart.* Let {lean}`x` be a zero of
$`F_1 : E \to V`, and let $`F_2(\varphi(p)) = T(p)(F_1(p))` near {lean}`x`, for a change of
parameters {lean}`φ` strictly differentiable at {lean}`x` with derivative {lean}`φ'` and a family
{lean}`T` of linear maps of {lean}`V` continuous at {lean}`x`, with
$`\det \varphi' \cdot \det T x \ne 0`. Then the local index of {lean}`F₂` at {lean}`φ x` is
$`\operatorname{sign}(\det \varphi' \cdot \det(T, x))` times the local index of {lean}`F₁` at
{lean}`x`. -/
theorem localIndex_apply_eq_sign_mul_of_eventually_eq_apply {F₁ F₂ : C(E, V)} {φ : C(E, E)}
    {φ' : E →L[ℝ] E} {T : E → V →L[ℝ] V} {x : E} (hφ : HasStrictFDerivAt φ φ' x)
    (hrel : ∀ᶠ p in 𝓝 x, F₂ (φ p) = T p (F₁ p)) (hT : ContinuousAt T x)
    (hdet : φ'.det * (T x).det ≠ 0) (hF : F₁ x = 0) :
    o.localIndex o' F₂ (φ x) = SignType.sign (φ'.det * (T x).det) * o.localIndex o' F₁ x := by
  have hφ' : φ'.det ≠ 0 := left_ne_zero_of_mul hdet
  have h := o.localIndex_comp_eq_mul_sign_det o' hV (F := F₂) hφ hφ'
  rw [o.localIndex_eq_sign_det_mul_of_eventually_eq_apply o' hV (G' := F₂.comp φ) hrel hT
    (right_ne_zero_of_mul hdet) hF] at h
  -- Multiply `h` by `sign (det φ')`, whose square is `1`.
  rw [sign_mul, SignType.coe_mul, mul_assoc, h, mul_left_comm,
    coe_sign_mul_coe_sign_of_ne_zero hφ', mul_one]

variable (hE : finrank ℝ E = n)

include hV hE in
/-- *Two charts of a finite model give the same count, up to the orientation sign of the change of
chart.* Let {lean}`F₁` and {lean}`F₂` have finitely many zeros in the open sets {lean}`U₁` and
{lean}`U₂`, and let {lean}`φ` map the zeros of {lean}`F₁` in {lean}`U₁` bijectively onto those of
{lean}`F₂` in {lean}`U₂`, so that no zero is omitted or counted twice. Suppose that near each such
zero $`x`, $`F_2(\varphi(p)) = T(p)(F_1(p))` for a family {lean}`T` of linear maps of {lean}`V`
continuous at $`x`, that {lean}`φ` is strictly differentiable at $`x` with derivative $`\varphi' x`,
and that the change of chart has the same orientation sign {lean}`s` at every zero,
$`\operatorname{sign}(\det(\varphi'(x)) \cdot \det(T(x))) = s \ne 0`. Then the local degree of
{lean}`F₂` on {lean}`U₂` at $`0` is {lean}`s` times that of {lean}`F₁` on {lean}`U₁`. -/
theorem localDegree_restrict_eq_sign_mul_of_bijOn {U₁ U₂ : Opens E} {F₁ F₂ : C(E, V)}
    {φ : C(E, E)} {φ' : E → E →L[ℝ] E} {T : E → V →L[ℝ] V} {s : SignType}
    (hZ : (F₁ ⁻¹' {0} ∩ U₁).Finite) (hφZ : BijOn φ (F₁ ⁻¹' {0} ∩ U₁) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, HasStrictFDerivAt φ (φ' x) x)
    (hrel : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, ∀ᶠ p in 𝓝 x, F₂ (φ p) = T p (F₁ p))
    (hT : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, ContinuousAt T x) (hs : s ≠ 0)
    (hsign : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, SignType.sign ((φ' x).det * (T x).det) = s) :
    (o.comap U₂.isOpenEmbedding').localDegree o' hE (F₂.restrict U₂) 0 =
      s * (o.comap U₁.isOpenEmbedding').localDegree o' hE (F₁.restrict U₁) 0 := by
  have hZ₂ : (F₂ ⁻¹' {0} ∩ U₂).Finite := hφZ.image_eq ▸ hZ.image φ
  rw [o.localDegree_restrict_eq_sum_localIndex o' hE hV hZ₂,
    o.localDegree_restrict_eq_sum_localIndex o' hE hV hZ, Finset.mul_sum]
  -- Reindex the sum over the zeros of `F₂` by the zeros of `F₁`, through `φ`.
  refine (Finset.sum_nbij φ (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun y hy ↦ ?_)
    fun x hx ↦ ?_).symm
  · exact (Finite.mem_toFinset _).2 (hφZ.mapsTo ((Finite.mem_toFinset _).1 hx))
  · exact hφZ.injOn ((Finite.mem_toFinset _).1 hx) ((Finite.mem_toFinset _).1 hy) hxy
  · obtain ⟨x, hx, rfl⟩ := hφZ.surjOn ((Finite.mem_toFinset _).1 hy)
    exact ⟨x, (Finite.mem_toFinset _).2 hx, rfl⟩
  · rw [Finite.mem_toFinset] at hx
    have hdet : (φ' x).det * (T x).det ≠ 0 := by
      rw [← sign_ne_zero, hsign x hx]
      exact hs
    rw [o.localIndex_apply_eq_sign_mul_of_eventually_eq_apply o' hV (hφ x hx) (hrel x hx)
      (hT x hx) hdet hx.1, hsign x hx]

include hV hE in
/-- *Two charts of a finite model give the same count.* Let {lean}`F₁` and {lean}`F₂` have finitely
many zeros in the open sets {lean}`U₁` and {lean}`U₂`, and let {lean}`φ` map the zeros of {lean}`F₁`
in {lean}`U₁` bijectively onto those of {lean}`F₂` in {lean}`U₂`, so that no zero is omitted or
counted twice. Suppose that near each such zero $`x`, $`F_2(\varphi(p)) = T(p)(F_1(p))` for a family
{lean}`T` of linear maps of {lean}`V` continuous at $`x`, that {lean}`φ` is strictly differentiable
at $`x` with derivative $`\varphi' x`, and that the change of chart preserves orientations,
$`\det(\varphi'(x)) \cdot \det(T(x)) > 0`. Then {lean}`F₁` on {lean}`U₁` and {lean}`F₂` on
{lean}`U₂` have the same local degree at $`0`. -/
theorem localDegree_restrict_eq_of_bijOn {U₁ U₂ : Opens E} {F₁ F₂ : C(E, V)} {φ : C(E, E)}
    {φ' : E → E →L[ℝ] E} {T : E → V →L[ℝ] V} (hZ : (F₁ ⁻¹' {0} ∩ U₁).Finite)
    (hφZ : BijOn φ (F₁ ⁻¹' {0} ∩ U₁) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, HasStrictFDerivAt φ (φ' x) x)
    (hrel : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, ∀ᶠ p in 𝓝 x, F₂ (φ p) = T p (F₁ p))
    (hT : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, ContinuousAt T x)
    (hpos : ∀ x ∈ F₁ ⁻¹' {0} ∩ U₁, 0 < (φ' x).det * (T x).det) :
    (o.comap U₂.isOpenEmbedding').localDegree o' hE (F₂.restrict U₂) 0 =
      (o.comap U₁.isOpenEmbedding').localDegree o' hE (F₁.restrict U₁) 0 := by
  simpa using o.localDegree_restrict_eq_sign_mul_of_bijOn o' hV hE hZ hφZ hφ hrel hT
    one_ne_zero fun x hx ↦ sign_pos (hpos x hx)

end Chart

end HomologicalOrientation

end TauCeti
