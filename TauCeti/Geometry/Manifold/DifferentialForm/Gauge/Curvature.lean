/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariant derivatives and curvature of connections on a trivial bundle

Let $`P = M \times K` be the trivial principal bundle over a manifold $`M` with structure group a
Lie group $`K`, with Lie algebra $`\mathfrak{k}`. Its connections are the operators $`d + A` for the
$`\mathfrak{k}`-valued $`1`-forms $`A`. The bracket of $`\mathfrak{k}` enters as a continuous
bilinear map
$`\beta : \mathfrak{k} \to_{L[\mathbb{R}]} \mathfrak{k} \to_{L[\mathbb{R}]} \mathfrak{k}` (a curried
{name}`ContinuousLinearMap`), $`[a, b] = \beta a b`, and wedge products of $`\mathfrak{k}`-valued
forms are the paired wedges {name (full := TauCeti.SmoothForm.wedgeWith)}`SmoothForm.wedgeWith`
applied to $`\beta`. Each statement assumes only the identities of $`\beta` it uses.

* The connection $`d + A` has the covariant derivative $`d_A \xi = d\xi + [A, \xi]` on
  $`\mathfrak{k}`-valued functions ({forward}`TauCeti.gaugeCovariantDeriv`), the covariant exterior
  derivative $`d_A \alpha = d\alpha + [A \land \alpha]` on $`\mathfrak{k}`-valued forms of every
  degree ({forward}`TauCeti.gaugeCovariantExtDeriv`), which is $`d_A` on functions in degree $`0`
  ({forward}`TauCeti.gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv`), and the curvature
  $`F_A = dA + \frac{1}{2} [A \land A]` ({forward}`TauCeti.gaugeCurvature`). For a skew-symmetric
  bracket, $`F_A(v, w) = \operatorname{dA}(v, w) + [A(v), A(w)]`
  ({forward}`TauCeti.gaugeCurvature_val`). For any bracket, $`F_A(v, w) = \operatorname{dA}(v, w)`
  when $`A(v) = 0` ({forward}`TauCeti.gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero`).
* Along a line of connections, $`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]`
  ({forward}`TauCeti.gaugeCurvature_add_smul`).
* The square $`d_A(d_A \alpha) = [F_A \land \alpha]` and the Bianchi identity $`d_A F_A = 0` are in
  {module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi`.
* The trivial connection $`d` ($`A = 0`) is flat, $`F_0 = 0`
  ({forward}`TauCeti.gaugeCurvature_zero`), and its covariant derivatives are the exterior
  derivative.
* For the zero bracket of an abelian Lie algebra, both covariant derivatives are the exterior
  derivative and $`F_A = dA` ({forward}`TauCeti.gaugeCurvature_zero_bracket`).
* The curvature is natural. A coefficient map $`L : \mathfrak{k} \to \mathfrak{l}` intertwining the
  brackets carries $`F_A` to the curvature of $`L \circ A`
  ({forward}`TauCeti.mapCoeff_gaugeCurvature`), and pullback along a smooth map carries $`F_A` to
  the curvature of the pulled-back form ({forward}`TauCeti.mpullback_gaugeCurvature`). In particular
  a coefficient map killing all brackets, such as a covector $`\nu` of $`\mathfrak{k}` vanishing on
  $`[\mathfrak{k}, \mathfrak{k}]`, sees only the exterior derivative: $`L \circ F_A = d(L \circ A)`
  ({forward}`TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ`), and likewise
  $`L \circ d_A b = d(L \circ b)`
  ({forward}`TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`).

## Main definitions

* {forward}`TauCeti.gaugeCovariantDeriv`, {forward}`TauCeti.gaugeCovariantExtDeriv`: the covariant
  derivatives $`d_A` on $`\mathfrak{k}`-valued functions and on $`\mathfrak{k}`-valued forms of
  every degree.
* {forward}`TauCeti.gaugeCurvature`: the curvature $`F_A = dA + \frac{1}{2} [A \land A]`.

## Main results

* {forward}`TauCeti.gaugeCovariantDeriv_val_eq_mextDeriv`: $`d_A \xi = d\xi` for a function $`\xi`
  whose brackets all vanish, such as a function into the centre of $`\mathfrak{k}`.
* {forward}`TauCeti.gaugeCurvature_add_smul`: the curvature along a line of connections.
* {forward}`TauCeti.mapCoeff_gaugeCurvature`, {forward}`TauCeti.mpullback_gaugeCurvature`:
  naturality of the curvature in the coefficients and under pullback.
* {forward}`TauCeti.mpullback_gaugeCurvature_apply_pair`: the same under pullback along a map which
  is only $`C^2` at a point.
* {forward}`TauCeti.mapCoeff_gaugeCovariantDeriv`, {forward}`TauCeti.mpullback_gaugeCovariantDeriv`:
  naturality of the covariant derivative of $`\mathfrak{k}`-valued functions.
* {forward}`TauCeti.mpullback_gaugeCovariantExtDeriv`: naturality under pullback of the covariant
  exterior derivative of $`\mathfrak{k}`-valued one-forms.
* {forward}`TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ`: $`L \circ F_A = d(L \circ A)` when $`L`
  kills brackets.
* {forward}`TauCeti.gaugeCovariantExtDeriv_eq_mextDerivₗ`: $`d_A b = db` for a one-form $`b` whose
  brackets all vanish, such as a one-form with values in the centre of $`\mathfrak{k}`.
* {forward}`TauCeti.mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ`,
  {forward}`TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`:
  $`L \circ d_A \xi = d(L \circ \xi)` and $`L \circ d_A b = d(L \circ b)` when $`L` kills brackets.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) {k : ℕ}

/-- The *covariant derivative* $`d_A \xi = d\xi + [A, \xi]` of a {lean}`𝔨`-valued function $`\xi`,
regarded as a $`0`-form, for the connection $`d + A` of the trivial bundle given by a
{lean}`𝔨`-valued $`1`-form {lean}`A`, where the bracket of {lean}`𝔨` is the continuous bilinear map
{lean}`β`. -/
def gaugeCovariantDeriv (A : SmoothForm I M 𝔨 1) :
    SmoothForm I M 𝔨 0 →ₗ[ℝ] SmoothForm I M 𝔨 1 :=
  mextDerivₗ I 0 + SmoothForm.wedgeWith β A

/-- The *covariant exterior derivative* $`d_A \alpha = d\alpha + [A \land \alpha]` of a
{lean}`𝔨`-valued {lean}`k`-form $`\alpha`, for the connection $`d + A` of the trivial bundle. The
wedge $`[A \land \alpha]` has degree $`1 + k`, which is transported to the degree $`k + 1` of
$`d\alpha`. -/
def gaugeCovariantExtDeriv (A : SmoothForm I M 𝔨 1) :
    SmoothForm I M 𝔨 k →ₗ[ℝ] SmoothForm I M 𝔨 (k + 1) :=
  mextDerivₗ I k + (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q)
    (Nat.add_comm 1 k)).toLinearMap ∘ₗ SmoothForm.wedgeWith β A

/-- The *curvature* $`F_A = dA + \frac{1}{2} [A \land A]` of the connection $`d + A` of the trivial
bundle, given by a {lean}`𝔨`-valued $`1`-form {lean}`A`. -/
def gaugeCurvature (A : SmoothForm I M 𝔨 1) : SmoothForm I M 𝔨 2 :=
  mextDerivₗ I 1 A + (2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A

theorem gaugeCovariantDeriv_apply (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    gaugeCovariantDeriv β A ξ = mextDerivₗ I 0 ξ + SmoothForm.wedgeWith β A ξ :=
  (rfl)

/-- On {lean}`𝔨`-valued $`1`-forms the degree transport is trivial: $`d_A b = db + [A \land b]`. -/
theorem gaugeCovariantExtDeriv_apply (A b : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv β A b = mextDerivₗ I 1 b + SmoothForm.wedgeWith β A b :=
  (rfl)

theorem gaugeCurvature_def (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature β A = mextDerivₗ I 1 A + (2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A :=
  (rfl)

/-- The covariant exterior derivative $`d_A \alpha = d\alpha + [A \land \alpha]` of a
{lean}`𝔨`-valued {lean}`k`-form, the wedge transported from degree $`1 + k` to degree $`k + 1`. -/
theorem gaugeCovariantExtDeriv_def (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k) :
    gaugeCovariantExtDeriv β A α = mextDerivₗ I k α +
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q) (Nat.add_comm 1 k)
        (SmoothForm.wedgeWith β A α) :=
  (rfl)

/-- The covariant exterior derivative $`d_A \alpha = d\alpha + [A \land \alpha]` evaluated at
tangent vectors. -/
theorem gaugeCovariantExtDeriv_val_apply (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (gaugeCovariantExtDeriv β A α).val x v = mextDeriv α.val x v +
      (SmoothForm.wedgeWith β A α).val x (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [gaugeCovariantExtDeriv_def, Submodule.coe_add, Pi.add_apply, _root_.add_apply,
    mextDerivₗ_apply, SmoothForm.cast_apply]

/-- In degree $`0` the covariant exterior derivative is the covariant derivative
$`d_A \xi = d\xi + [A, \xi]` of {lean}`𝔨`-valued functions. -/
@[simp]
theorem gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv (k := 0) β A = gaugeCovariantDeriv β A :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantExtDeriv_val_apply, gaugeCovariantDeriv_apply, Submodule.coe_add,
      Pi.add_apply, _root_.add_apply, mextDerivₗ_apply, Fin.cast_refl, Function.comp_id]

/-- The covariant derivative $`d_A \xi = d\xi + [A, \xi]` evaluated at a tangent vector. -/
theorem gaugeCovariantDeriv_val (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    (gaugeCovariantDeriv β A ξ).val x v = mextDeriv ξ.val x v + β (A.val x v) (ξ.val x 0) := by
  rw [gaugeCovariantDeriv_apply, Submodule.coe_add, Pi.add_apply,
    _root_.add_apply, mextDerivₗ_apply]
  exact congrArg _ (SmoothForm.wedgeWith_apply_zero_right β A ξ x v)

/-- *The covariant derivative of a central function is its exterior derivative*: if every bracket
$`[a, \xi(x)]` vanishes, for instance when {lean}`ξ` takes values in the centre of {lean}`𝔨`, the
bracket term of $`d_A \xi = d\xi + [A, \xi]` vanishes. -/
theorem gaugeCovariantDeriv_val_eq_mextDeriv (A : SmoothForm I M 𝔨 1) {ξ : SmoothForm I M 𝔨 0}
    (hξ : ∀ x a, β a (ξ.val x 0) = 0) :
    (gaugeCovariantDeriv β A ξ).val = mextDeriv ξ.val :=
  funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantDeriv_val, hξ, add_zero]

/-- The covariant exterior derivative $`d_A b = db + [A \land b]` evaluated at two tangent vectors.
-/
theorem gaugeCovariantExtDeriv_val (A b : SmoothForm I M 𝔨 1) (x : M)
    (v w : TangentSpace I x) :
    (gaugeCovariantExtDeriv β A b).val x ![v, w] = mextDeriv b.val x ![v, w] +
      (β (A.val x ![v]) (b.val x ![w]) - β (A.val x ![w]) (b.val x ![v])) := by
  rw [gaugeCovariantExtDeriv_apply, Submodule.coe_add, Pi.add_apply,
    _root_.add_apply, mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one]

/-- The curvature $`F_A = dA + \frac{1}{2} [A \land A]` evaluated at two tangent vectors. For a
skew-symmetric bracket, $`\frac{1}{2} [A \land A](v, w) = [A(v), A(w)]`. -/
theorem gaugeCurvature_val (hβ : ∀ a b, β a b = -β b a) (A : SmoothForm I M 𝔨 1) (x : M)
    (v w : TangentSpace I x) :
    (gaugeCurvature β A).val x ![v, w] =
      mextDeriv A.val x ![v, w] + β (A.val x ![v]) (A.val x ![w]) := by
  simp only [gaugeCurvature_def, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, _root_.add_apply, _root_.smul_apply,
    mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one, hβ (A.val x ![w])]
  module

/-- On a pair of tangent vectors one of which is annihilated by {lean}`A`, the curvature is the
exterior derivative: $`F_A(v, w) = \operatorname{dA}(v, w)` when $`A(v) = 0`, for any bracket. -/
theorem gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero (A : SmoothForm I M 𝔨 1) {x : M}
    {v : TangentSpace I x} (hv : A.val x ![v] = 0) (w : TangentSpace I x) :
    (gaugeCurvature β A).val x ![v, w] = mextDeriv A.val x ![v, w] := by
  simp only [gaugeCurvature_def, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, _root_.add_apply, _root_.smul_apply, mextDerivₗ_apply,
    SmoothForm.wedgeWith_apply_one_one, hv, map_zero, zero_apply, sub_zero,
    smul_zero, add_zero]

/-- *The curvature along a line of connections.* For a skew-symmetric bracket,
$`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]`. -/
theorem gaugeCurvature_add_smul (hβ : ∀ a b, β a b = -β b a) (A b : SmoothForm I M 𝔨 1)
    (t : ℝ) :
    gaugeCurvature β (A + t • b) = gaugeCurvature β A + t • gaugeCovariantExtDeriv β A b +
      (t ^ 2 / 2) • SmoothForm.wedgeWith β b b := by
  simp only [gaugeCurvature_def, gaugeCovariantExtDeriv_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply,
    SmoothForm.wedgeWith_comm_one_one_of_antisymm β hβ A b]
  module

/-- The covariant derivative of the trivial connection $`d` is the exterior derivative. -/
@[simp]
theorem gaugeCovariantDeriv_zero :
    gaugeCovariantDeriv β (0 : SmoothForm I M 𝔨 1) = mextDerivₗ I 0 :=
  LinearMap.ext fun ξ ↦ by
    rw [gaugeCovariantDeriv_apply, map_zero, LinearMap.zero_apply, add_zero]

/-- The covariant exterior derivative of the trivial connection $`d` is the exterior derivative,
in every degree. -/
@[simp]
theorem gaugeCovariantExtDeriv_zero :
    gaugeCovariantExtDeriv β (0 : SmoothForm I M 𝔨 1) = mextDerivₗ I k :=
  LinearMap.ext fun α ↦ by
    rw [gaugeCovariantExtDeriv_def, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- The trivial connection $`d` is flat: $`F_0 = 0`. -/
@[simp]
theorem gaugeCurvature_zero : gaugeCurvature β (0 : SmoothForm I M 𝔨 1) = 0 := by
  rw [gaugeCurvature_def, map_zero, map_zero, smul_zero, add_zero]

/-- For the zero bracket, that of an abelian Lie algebra, the covariant derivative is the
exterior derivative. -/
@[simp]
theorem gaugeCovariantDeriv_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantDeriv (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I 0 :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantDeriv_val, zero_apply, zero_apply,
      add_zero, mextDerivₗ_apply]

/-- For the zero bracket, the covariant exterior derivative is the exterior derivative, in
every degree. -/
@[simp]
theorem gaugeCovariantExtDeriv_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I k :=
  LinearMap.ext fun α ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp [gaugeCovariantExtDeriv_val_apply, RoughForm.wedgeWith_apply, mextDerivₗ_apply]

/-- For the zero bracket, the curvature $`F_A = dA` is the exterior derivative of {lean}`A`. -/
@[simp]
theorem gaugeCurvature_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I 1 A :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply,
      gaugeCurvature_val (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) fun _ _ ↦ by simp, zero_apply, add_zero,
      mextDerivₗ_apply]

/-- *The curvature is natural in the coefficients.* If a coefficient map
$`L : \mathfrak{k} \to \mathfrak{l}` intertwines the brackets, $`L[a, b] = [L(a), L(b)]'`, it
carries the curvature of {lean}`A` to the curvature of $`L \circ A`: $`L \circ F_A = F_{L \circ A}`.
-/
theorem mapCoeff_gaugeCurvature {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCurvature β A) =
      gaugeCurvature β' (SmoothForm.mapCoeff L A) := by
  rw [gaugeCurvature_def, gaugeCurvature_def, map_add, map_smul, SmoothForm.mextDerivₗ_mapCoeff]
  -- The wedge has degree `1 + 1`, which `SmoothForm.mapCoeff_wedgeWith` states explicitly.
  exact congrArg (_ + (2 : ℝ)⁻¹ • ·) (SmoothForm.mapCoeff_wedgeWith β β' L L L hL A A)

/-- *A coefficient map killing all brackets sees only the exterior derivative.* If {lean}`L`
vanishes on every bracket $`[a, b]`, for instance a covector of {lean}`𝔨` vanishing on
$`[\mathfrak{k}, \mathfrak{k}]`, then $`L \circ F_A = d(L \circ A)`. -/
theorem mapCoeff_gaugeCurvature_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCurvature β A) = mextDerivₗ I 1 (SmoothForm.mapCoeff L A) := by
  rw [mapCoeff_gaugeCurvature β 0 L (by simpa using hL), gaugeCurvature_zero_bracket]

/-- *The covariant exterior derivative of a central one-form is its exterior derivative*: if every
bracket $`[a, b(v)]` vanishes, for instance when {lean}`b` takes values in the centre of {lean}`𝔨`,
the bracket term of $`d_A b = db + [A \land b]` vanishes, whatever the connection {lean}`A`. -/
theorem gaugeCovariantExtDeriv_eq_mextDerivₗ (A : SmoothForm I M 𝔨 1) {b : SmoothForm I M 𝔨 1}
    (hb : ∀ x v a, β a (b.val x v) = 0) :
    gaugeCovariantExtDeriv β A b = mextDerivₗ I 1 b :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply, gaugeCovariantExtDeriv_val, hb, sub_zero, add_zero,
      mextDerivₗ_apply]

/-- *A coefficient map killing all brackets turns the covariant exterior derivative into the
exterior derivative*: if {lean}`L` vanishes on every bracket $`[a, b]`, then
$`L \circ d_A b = d(L \circ b)`. -/
theorem mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A b : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCovariantExtDeriv β A b) =
      mextDerivₗ I 1 (SmoothForm.mapCoeff L b) :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply, SmoothForm.mextDerivₗ_mapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, gaugeCovariantExtDeriv_val, map_add,
      map_sub, hL, sub_zero, add_zero, mextDerivₗ_apply]

/-- *The curvature commutes with pullback.* For a smooth map {lean}`f`, $`f^* F_A = F_{f^* A}`. -/
theorem mpullback_gaugeCurvature {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mpullback f hf (gaugeCurvature β A) =
      gaugeCurvature β (SmoothForm.mpullback f hf A) := by
  rw [gaugeCurvature_def, gaugeCurvature_def, map_add, map_smul,
    SmoothForm.mextDerivₗ_mpullback]
  -- The wedge has degree `1 + 1`, which `SmoothForm.mpullback_wedgeWith` states explicitly.
  exact congrArg (_ + (2 : ℝ)⁻¹ • ·) (SmoothForm.mpullback_wedgeWith β f hf A A)

/-- *The covariant derivative is natural in the coefficients.* If a coefficient map
$`L : \mathfrak{k} \to \mathfrak{l}` intertwines the brackets, it carries $`d_A \xi` to
$`d_{L \circ A} (L \circ \xi)`. -/
theorem mapCoeff_gaugeCovariantDeriv {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β' (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L ξ) := by
  rw [gaugeCovariantDeriv_apply, gaugeCovariantDeriv_apply, map_add,
    SmoothForm.mextDerivₗ_mapCoeff]
  -- The wedge has degree `1 + 0`, which `SmoothForm.mapCoeff_wedgeWith` states explicitly.
  exact congrArg (_ + ·) (SmoothForm.mapCoeff_wedgeWith β β' L L L hL A ξ)

/-- *A coefficient map killing all brackets turns the covariant derivative into the exterior
derivative*: if {lean}`L` vanishes on every bracket $`[a, b]`, then
$`L \circ d_A \xi = d(L \circ \xi)`. This is the degree-zero companion of
{name}`TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`. -/
theorem mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A : SmoothForm I M 𝔨 1)
    (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      mextDerivₗ I 0 (SmoothForm.mapCoeff L ξ) := by
  rw [mapCoeff_gaugeCovariantDeriv β 0 L (by simpa using hL), gaugeCovariantDeriv_zero_bracket]

/-- *The covariant derivative commutes with pullback.* For a smooth map {lean}`f`,
$`f^*(d_A \xi) = d_{f^* A}(f^* \xi)`. -/
theorem mpullback_gaugeCovariantDeriv {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mpullback f hf (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β (SmoothForm.mpullback f hf A) (SmoothForm.mpullback f hf ξ) := by
  rw [gaugeCovariantDeriv_apply, gaugeCovariantDeriv_apply, map_add,
    SmoothForm.mextDerivₗ_mpullback]
  -- The wedge has degree `1 + 0`, which `SmoothForm.mpullback_wedgeWith` states explicitly.
  exact congrArg (_ + ·) (SmoothForm.mpullback_wedgeWith β f hf A ξ)

/-- *The covariant exterior derivative commutes with pullback.* For a smooth map {lean}`f`,
$`f^*(d_A b) = d_{f^* A}(f^* b)`. -/
theorem mpullback_gaugeCovariantExtDeriv {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A b : SmoothForm I M 𝔨 1) :
    SmoothForm.mpullback f hf (gaugeCovariantExtDeriv β A b) =
      gaugeCovariantExtDeriv β (SmoothForm.mpullback f hf A) (SmoothForm.mpullback f hf b) := by
  rw [gaugeCovariantExtDeriv_apply, gaugeCovariantExtDeriv_apply, map_add,
    SmoothForm.mextDerivₗ_mpullback]
  exact congrArg (_ + ·) (SmoothForm.mpullback_wedgeWith β f hf A b)

/-- *The curvature pulled back at a point.* For a skew-symmetric bracket and a map {lean}`f` which
is $`C^2` at {lean}`x`, the pullback of $`F_A` at {lean}`x` is computed from the pulled-back form
$`a = f^* A`, $`(f^* F_A)_x(v, w) = da_x(v, w) + [a_x(v), a_x(w)]`. Unlike
{name}`TauCeti.mpullback_gaugeCurvature`, {lean}`f` need not be smooth everywhere, as for a local
section of a principal bundle. -/
theorem mpullback_gaugeCurvature_apply_pair {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (hβ : ∀ a b, β a b = -β b a) {f : M' → M}
    {x : M'} (hf : ContMDiffAt I' I 2 f x) (A : SmoothForm I M 𝔨 1) (v w : TangentSpace I' x) :
    mpullback (F := 𝔨) I' I f (gaugeCurvature β A).val x ![v, w] =
      mextDeriv (mpullback (F := 𝔨) I' I f A.val) x ![v, w] +
        β (mpullback (F := 𝔨) I' I f A.val x ![v]) (mpullback (F := 𝔨) I' I f A.val x ![w]) := by
  rw [mpullback_apply_pair, gaugeCurvature_val β hβ, ← mpullback_apply_pair,
    mpullback_mextDeriv_at hf ((A.contMDiff (f x)).of_le (m := 1) (by simp)),
    mpullback_apply_one, mpullback_apply_one]

end TauCeti
