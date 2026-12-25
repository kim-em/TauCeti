/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LinearAlgebra.Matrix.Sigma0.Basic

import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of $`\Sigma_0(I)` on residue discs and its local matrices

Let $`O` be a commutative ring and $`I` an ideal of $`O` inside its Jacobson radical. For
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Sigma_0(I)`
({name}`TauCeti.Matrix.sigma0Submonoid`) and every $`x \in O` the denominator $`c x + d` is a unit,
so $`\gamma` acts on $`O` by the Möbius map $`w_{\gamma}(x) = (a x + b) / (c x + d)`
({forward}`TauCeti.Matrix.sigma0Moebius`), a left action:
$`w_{\gamma \delta} = w_{\gamma} \circ w_{\delta}`. The difference formula
$`w_{\gamma}(x) - w_{\gamma}(y) = \det \gamma \cdot (x - y) / ((c x + d) (c y + d))` shows that
$`w_{\gamma}` preserves congruences modulo every ideal $`J`, so $`\Sigma_0(I)` acts on $`O / J`
({forward}`TauCeti.Matrix.sigma0DiscMap`). For $`O = \mathcal{O}_v` and $`J = (\varpi_v^s)` the
classes of $`O / J` are the residue discs of radius $`|\varpi_v|^s` covering $`\mathcal{O}_v`; an
element with $`\det \gamma` a unit maps distinct discs to distinct discs, while an element with
$`\det \gamma \in J` maps them all into one.

Fix $`\pi \in O` and a centre $`s(D) \in O` of each disc $`D \in O / (\pi)`. The disc $`D` is the
image of $`O` under the affine chart $`w \mapsto s(D) + \pi w`, the Möbius map of
$`g_D = \begin{pmatrix} \pi & s(D) \\ 0 & 1 \end{pmatrix} \in \Sigma_0(I)`
({forward}`TauCeti.Matrix.sigma0Chart`). In these coordinates, $`\gamma` maps the disc $`D` into the
disc $`\gamma D` by the Möbius map of a *local matrix* $`\gamma_D \in \Sigma_0(I)`
({forward}`TauCeti.Matrix.sigma0DiscMatrix`), determined by the identity
$`\gamma g_D = g_{\gamma D} \gamma_D` ({forward}`TauCeti.Matrix.sigma0Chart_mul_sigma0DiscMatrix`).
Its lower row is $`(\pi c, c s(D) + d)`, the denominator of $`\gamma` at $`s(D) + \pi w`. When
$`\pi` is regular the identity determines $`\gamma_D`, and the local matrices form a cocycle for the
disc action, $`(\gamma \delta)_D = \gamma_{\delta D} \delta_D`
({forward}`TauCeti.Matrix.sigma0DiscMatrix_mul`).

Refining the cover by discs of $`\pi` to the cover by discs of $`\pi \pi'` is described in the same
way: a disc $`E` of $`\pi \pi'` lies in the disc $`D` of $`\pi` containing it, and the chart of $`E`
is that of $`D` followed by the chart {forward_lean}`!![π', e; 0, 1]`
({forward}`TauCeti.Matrix.sigma0RefineChart`) with $`s(D) + \pi e = s'(E)`.

These matrices describe the action of $`\Sigma_0(I)` on functions that are analytic on each residue
disc of a given radius, the coefficient modules of overconvergent automorphic forms; see
{module -checked}`TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DiscSlash`.

## Main definitions

* {forward}`TauCeti.Matrix.sigma0Moebius`: the Möbius map $`x \mapsto (a x + b) / (c x + d)` of
  $`\gamma \in \Sigma_0(I)` on $`O`.
* {forward}`TauCeti.Matrix.sigma0DiscMap`: the action of $`\Sigma_0(I)` on $`O / J`.
* {forward}`TauCeti.Matrix.sigma0Chart`: the chart matrix {forward_lean}`!![π, x; 0, 1]`.
* {forward}`TauCeti.Matrix.sigma0DiscMatrix`: the local matrix $`\gamma_D` of $`\gamma` at the disc
  $`D`.
* {forward}`TauCeti.Matrix.sigma0RefineOffset`, {forward}`TauCeti.Matrix.sigma0RefineChart`: the
  offset and the chart of a disc of $`\pi \pi'` inside a disc of $`\pi`.

## Main results

* {forward}`TauCeti.Matrix.sigma0Moebius_mul`: $`w_{\gamma \delta} = w_{\gamma} \circ w_{\delta}`.
* {forward}`TauCeti.Matrix.sigma0Moebius_sub_sigma0Moebius`: the difference formula.
* {forward}`TauCeti.Matrix.sigma0Chart_mul_sigma0DiscMatrix`: $`\gamma g_D = g_{\gamma D} \gamma_D`.
* {forward}`TauCeti.Matrix.sigma0Moebius_sigma0DiscMatrix`: $`\gamma` maps $`D` into $`\gamma D` by
  the Möbius map of $`\gamma_D`.
* {forward}`TauCeti.Matrix.sigma0DiscMatrix_one`, {forward}`TauCeti.Matrix.sigma0DiscMatrix_mul`:
  the cocycle laws.
* {forward}`TauCeti.Matrix.sigma0DiscMatrix_mul_sigma0RefineChart`: the local matrices of the two
  covers are intertwined by the refining charts.

## References

* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320 (2007), 59–120, §10.
-/

public section

namespace TauCeti.Matrix

variable {O : Type*} [CommRing O] {I : Ideal O} {hI : I ≤ Ring.jacobson O}

section Moebius

/-- The denominator $`c x + d` of $`\gamma \in \Sigma_0(I)` at $`x \in O`, as a unit. -/
noncomputable def sigma0Denom (γ : sigma0Submonoid I hI) (x : O) : Oˣ :=
  (isUnit_lowerLeft_mul_add_lowerRight_of_mem_sigma0Submonoid γ.property x).unit

@[simp]
theorem coe_sigma0Denom (γ : sigma0Submonoid I hI) (x : O) :
    (sigma0Denom γ x : O) =
      (γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1 :=
  IsUnit.unit_spec _

/-- The *Möbius map* $`w_{\gamma}(x) = (a x + b) / (c x + d)` of
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Sigma_0(I)` on {lean}`O`. -/
noncomputable def sigma0Moebius (γ : sigma0Submonoid I hI) (x : O) : O :=
  ((γ : Matrix (Fin 2) (Fin 2) O) 0 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 0 1) *
    ↑(sigma0Denom γ x)⁻¹

/-- $`w_{\gamma}(x)` is the unique {lean}`y` with $`y (c x + d) = a x + b`. -/
theorem eq_sigma0Moebius_iff (γ : sigma0Submonoid I hI) (x y : O) :
    y = sigma0Moebius γ x ↔
      y * ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) =
        (γ : Matrix (Fin 2) (Fin 2) O) 0 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 0 1 := by
  rw [← coe_sigma0Denom, sigma0Moebius, Units.eq_mul_inv_iff_mul_eq]

/-- $`w_{\gamma}(x) (c x + d) = a x + b`. -/
theorem sigma0Moebius_mul_lowerLeft_mul_add_lowerRight (γ : sigma0Submonoid I hI) (x : O) :
    sigma0Moebius γ x *
        ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) =
      (γ : Matrix (Fin 2) (Fin 2) O) 0 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 0 1 :=
  (eq_sigma0Moebius_iff γ x _).1 rfl

@[simp]
theorem sigma0Moebius_one (x : O) : sigma0Moebius (1 : sigma0Submonoid I hI) x = x :=
  ((eq_sigma0Moebius_iff 1 x x).2 (by simp)).symm

/-- The Möbius maps form a left action: $`w_{\gamma \delta} = w_{\gamma} \circ w_{\delta}`. -/
theorem sigma0Moebius_mul (γ δ : sigma0Submonoid I hI) (x : O) :
    sigma0Moebius (γ * δ) x = sigma0Moebius γ (sigma0Moebius δ x) := by
  refine ((eq_sigma0Moebius_iff _ x _).2 ?_).symm
  have hγ := sigma0Moebius_mul_lowerLeft_mul_add_lowerRight γ (sigma0Moebius δ x)
  have hδ := sigma0Moebius_mul_lowerLeft_mul_add_lowerRight δ x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination
    ((δ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (δ : Matrix (Fin 2) (Fin 2) O) 1 1) * hγ +
      ((γ : Matrix (Fin 2) (Fin 2) O) 0 0 -
        sigma0Moebius γ (sigma0Moebius δ x) * (γ : Matrix (Fin 2) (Fin 2) O) 1 0) * hδ

/-- *The difference formula*
$`(w_{\gamma}(x) - w_{\gamma}(y)) (c x + d) (c y + d) = \det \gamma \cdot (x - y)`. -/
theorem sigma0Moebius_sub_sigma0Moebius (γ : sigma0Submonoid I hI) (x y : O) :
    (sigma0Moebius γ x - sigma0Moebius γ y) *
        (((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) *
          ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * y + (γ : Matrix (Fin 2) (Fin 2) O) 1 1)) =
      (γ : Matrix (Fin 2) (Fin 2) O).det * (x - y) := by
  have hx := sigma0Moebius_mul_lowerLeft_mul_add_lowerRight γ x
  have hy := sigma0Moebius_mul_lowerLeft_mul_add_lowerRight γ y
  rw [Matrix.det_fin_two]
  linear_combination
    ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * y + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) * hx -
      ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) * hy

/-- The difference $`w_{\gamma}(x) - w_{\gamma}(y)` is a multiple of $`\det \gamma \cdot (x - y)`.
-/
theorem sigma0Moebius_sub_sigma0Moebius_mem_span (γ : sigma0Submonoid I hI) (x y : O) :
    sigma0Moebius γ x - sigma0Moebius γ y ∈
      Ideal.span {(γ : Matrix (Fin 2) (Fin 2) O).det * (x - y)} := by
  refine Ideal.mem_span_singleton.2 ⟨↑(sigma0Denom γ x * sigma0Denom γ y)⁻¹, ?_⟩
  rw [Units.eq_mul_inv_iff_mul_eq, Units.val_mul, coe_sigma0Denom, coe_sigma0Denom,
    sigma0Moebius_sub_sigma0Moebius]

end Moebius

section DiscAction

variable (J : Ideal O)

/-- Möbius maps of $`\Sigma_0(I)` preserve congruences modulo every ideal. -/
theorem sigma0Moebius_sub_sigma0Moebius_mem (γ : sigma0Submonoid I hI) {x y : O}
    (h : x - y ∈ J) : sigma0Moebius γ x - sigma0Moebius γ y ∈ J :=
  Ideal.span_singleton_le_iff_mem J |>.2 (J.mul_mem_left _ h)
    (sigma0Moebius_sub_sigma0Moebius_mem_span γ x y)

/-- The *action of $`\Sigma_0(I)` on $`O / J`* by Möbius maps, $`\gamma \cdot [x] = [w_{\gamma}(x)]`
({forward}`TauCeti.Matrix.sigma0DiscMap_mk`), a left action
({forward}`TauCeti.Matrix.sigma0DiscMap_mul`). For $`O = \mathcal{O}_v` and $`J = (\varpi_v^s)` it
is the action on the residue discs of radius $`|\varpi_v|^s`. -/
noncomputable def sigma0DiscMap (γ : sigma0Submonoid I hI) (a : O ⧸ J) : O ⧸ J :=
  Ideal.Quotient.mk J (sigma0Moebius γ (Quotient.out a))

/-- The disc action on classes: $`\gamma \cdot [x] = [w_{\gamma}(x)]`. -/
@[simp]
theorem sigma0DiscMap_mk (γ : sigma0Submonoid I hI) (x : O) :
    sigma0DiscMap J γ (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (sigma0Moebius γ x) :=
  Ideal.Quotient.eq.2 (sigma0Moebius_sub_sigma0Moebius_mem J γ
    (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _)))

@[simp]
theorem sigma0DiscMap_one (a : O ⧸ J) : sigma0DiscMap J (1 : sigma0Submonoid I hI) a = a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [sigma0DiscMap_mk, sigma0Moebius_one]

/-- The disc action is a left action: $`(\gamma \delta) \cdot D = \gamma \cdot (\delta \cdot D)`. -/
theorem sigma0DiscMap_mul (γ δ : sigma0Submonoid I hI) (a : O ⧸ J) :
    sigma0DiscMap J (γ * δ) a = sigma0DiscMap J γ (sigma0DiscMap J δ a) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [sigma0DiscMap_mk, sigma0DiscMap_mk, sigma0DiscMap_mk, sigma0Moebius_mul]

/-- An element whose determinant lies in {lean}`J` maps every class of $`O / J` to one class: a
contracting element maps all the residue discs into a single one. -/
theorem sigma0DiscMap_eq_of_det_mem {γ : sigma0Submonoid I hI}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O).det ∈ J) (a b : O ⧸ J) :
    sigma0DiscMap J γ a = sigma0DiscMap J γ b := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [sigma0DiscMap_mk, sigma0DiscMap_mk, Ideal.Quotient.eq]
  exact Ideal.span_singleton_le_iff_mem J |>.2 (J.mul_mem_right _ hγ)
    (sigma0Moebius_sub_sigma0Moebius_mem_span γ x y)

/-- An element with unit determinant acts injectively on $`O / J`: it maps distinct residue discs
to distinct ones. -/
theorem sigma0DiscMap_injective_of_isUnit_det {γ : sigma0Submonoid I hI}
    (hγ : IsUnit (γ : Matrix (Fin 2) (Fin 2) O).det) :
    Function.Injective (sigma0DiscMap J γ) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [sigma0DiscMap_mk, sigma0DiscMap_mk, Ideal.Quotient.eq] at hab
  rw [Ideal.Quotient.eq]
  have h := J.mul_mem_right
    (((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) *
      ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * y + (γ : Matrix (Fin 2) (Fin 2) O) 1 1)) hab
  rw [sigma0Moebius_sub_sigma0Moebius] at h
  simpa [← mul_assoc] using J.mul_mem_left ↑hγ.unit⁻¹ h

/-- The disc action commutes with coarsening the ideal: for $`J \le J'`, the map $`O / J \to O / J'`
sending a disc to the larger disc containing it is equivariant. -/
theorem factor_sigma0DiscMap {J' : Ideal O} (H : J ≤ J') (γ : sigma0Submonoid I hI)
    (a : O ⧸ J) :
    Ideal.Quotient.factor H (sigma0DiscMap J γ a) =
      sigma0DiscMap J' γ (Ideal.Quotient.factor H a) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [sigma0DiscMap_mk, Ideal.Quotient.factor_mk]

end DiscAction

section Chart

/-- The *chart matrix* $`\begin{pmatrix} \pi & x \\ 0 & 1 \end{pmatrix} \in \Sigma_0(I)`, whose
Möbius map $`w \mapsto x + \pi w` identifies {lean}`O` with the disc of radius $`|\pi|` about
{lean}`x`. -/
def sigma0Chart (π x : O) : sigma0Submonoid I hI :=
  ⟨!![π, x; 0, 1], by simp⟩

@[simp]
theorem coe_sigma0Chart (π x : O) :
    (sigma0Chart π x : sigma0Submonoid I hI) = (!![π, x; 0, 1] : Matrix (Fin 2) (Fin 2) O) :=
  (rfl)

@[simp]
theorem sigma0Moebius_sigma0Chart (π x w : O) :
    sigma0Moebius (sigma0Chart (hI := hI) π x) w = x + π * w :=
  ((eq_sigma0Moebius_iff _ w _).2 (by simp [add_comm])).symm

/-- Charts compose: the disc of radius $`|\pi \pi'|` about $`x + \pi y` is the image of the disc of
radius $`|\pi'|` about {lean}`y` under the chart of {lean}`x`. -/
theorem sigma0Chart_mul_sigma0Chart (π π' x y : O) :
    (sigma0Chart π x * sigma0Chart π' y : sigma0Submonoid I hI) =
      sigma0Chart (π * π') (x + π * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- A chart of a regular radius {lean}`π` is left regular in $`\Sigma_0(I)`. -/
theorem isLeftRegular_sigma0Chart {π : O} (hπ : IsRegular π) (x : O) :
    IsLeftRegular (sigma0Chart π x : sigma0Submonoid I hI) := by
  intro A B h
  have h' := congrArg Subtype.val h
  simp only [Submonoid.coe_mul, coe_sigma0Chart] at h'
  have hrow (j : Fin 2) : (A : Matrix (Fin 2) (Fin 2) O) 1 j = (B : Matrix (Fin 2) (Fin 2) O) 1 j :=
    by simpa [Matrix.mul_apply] using congrFun (congrFun h' 1) j
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i
  · refine hπ.left ?_
    simpa [Matrix.mul_apply, hrow j] using congrFun (congrFun h' 0) j
  · exact hrow j

end Chart

section DiscMatrix

variable (π : O) (s : O ⧸ Ideal.span {π} → O)
  (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)

include hs in
/-- The image $`w_{\gamma}(s(D))` of the centre of a disc $`D` lies in the disc $`\gamma D`. -/
theorem sigma0Moebius_sub_mem_span (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    sigma0Moebius γ (s a) - s (sigma0DiscMap _ γ a) ∈ Ideal.span {π} := by
  rw [← Ideal.Quotient.eq, hs, ← sigma0DiscMap_mk, hs]

/-- The offset $`e` with $`e \pi = w_{\gamma}(s(D)) - s(\gamma D)` of the image of the centre of
$`D` from the centre of $`\gamma D`. -/
noncomputable def sigma0DiscOffset (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) : O :=
  (Ideal.mem_span_singleton'.1 (sigma0Moebius_sub_mem_span π s hs γ a)).choose

theorem sigma0DiscOffset_mul (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    sigma0DiscOffset π s hs γ a * π = sigma0Moebius γ (s a) - s (sigma0DiscMap _ γ a) :=
  (Ideal.mem_span_singleton'.1 (sigma0Moebius_sub_mem_span π s hs γ a)).choose_spec

/-- The *local matrix* $`\gamma_D \in \Sigma_0(I)` of {lean}`γ` at the disc $`D` of radius $`|\pi|`,
in the charts $`w \mapsto s(D) + \pi w` of $`D` and $`w \mapsto s(\gamma D) + \pi w` of $`\gamma D`:
$`\gamma_D = \begin{pmatrix} a - s(\gamma D) c & (c s(D) + d) e \\ \pi c & c s(D) + d \end{pmatrix}`,
where $`e` is the offset {name}`TauCeti.Matrix.sigma0DiscOffset`. It is characterized by
$`\gamma g_D = g_{\gamma D} \gamma_D` ({forward}`TauCeti.Matrix.sigma0Chart_mul_sigma0DiscMatrix`,
{forward}`TauCeti.Matrix.sigma0DiscMatrix_eq_of_mul`). -/
noncomputable def sigma0DiscMatrix (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    sigma0Submonoid I hI :=
  ⟨!![(γ : Matrix (Fin 2) (Fin 2) O) 0 0 -
        s (sigma0DiscMap _ γ a) * (γ : Matrix (Fin 2) (Fin 2) O) 1 0,
      ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * s a + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) *
        sigma0DiscOffset π s hs γ a;
      π * (γ : Matrix (Fin 2) (Fin 2) O) 1 0,
      (γ : Matrix (Fin 2) (Fin 2) O) 1 0 * s a + (γ : Matrix (Fin 2) (Fin 2) O) 1 1],
    by
      simpa using ⟨I.mul_mem_left π (lowerLeft_mem_of_mem_sigma0Submonoid γ.property),
        isUnit_lowerLeft_mul_add_lowerRight_of_mem_sigma0Submonoid γ.property (s a)⟩⟩

/-- The lower row of $`\gamma_D` is $`(\pi c, c s(D) + d)`, so the denominator of $`\gamma_D` at
$`w` is the denominator of {lean}`γ` at $`s(D) + \pi w`. -/
@[simp]
theorem sigma0DiscMatrix_lowerLeft (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    (sigma0DiscMatrix π s hs γ a : Matrix (Fin 2) (Fin 2) O) 1 0 =
      π * (γ : Matrix (Fin 2) (Fin 2) O) 1 0 :=
  (rfl)

@[simp]
theorem sigma0DiscMatrix_lowerRight (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    (sigma0DiscMatrix π s hs γ a : Matrix (Fin 2) (Fin 2) O) 1 1 =
      (γ : Matrix (Fin 2) (Fin 2) O) 1 0 * s a + (γ : Matrix (Fin 2) (Fin 2) O) 1 1 :=
  (rfl)

/-- *The chart identity* $`\gamma g_D = g_{\gamma D} \gamma_D`: in the coordinates of the charts,
{lean}`γ` maps the disc $`D` into the disc $`\gamma D` by the Möbius map of the local matrix
$`\gamma_D`. -/
theorem sigma0Chart_mul_sigma0DiscMatrix (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π}) :
    sigma0Chart π (s (sigma0DiscMap _ γ a)) * sigma0DiscMatrix π s hs γ a =
      γ * sigma0Chart π (s a) := by
  have he := sigma0DiscOffset_mul π s hs γ a
  have hw := sigma0Moebius_mul_lowerLeft_mul_add_lowerRight γ (s a)
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [sigma0DiscMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  -- the lower right entry is closed by `simp`; only the upper right entry uses the defining
  -- equations of `e` and of `w_γ(s(D))`
  · ring
  · linear_combination
      ((γ : Matrix (Fin 2) (Fin 2) O) 1 0 * s a + (γ : Matrix (Fin 2) (Fin 2) O) 1 1) * he + hw
  · ring

/-- In the coordinates of the charts, {lean}`γ` maps the disc $`D` into the disc $`\gamma D` by the
Möbius map of the local matrix $`\gamma_D`:
$`s(\gamma D) + \pi w_{\gamma_D}(w) = w_{\gamma}(s(D) + \pi w)`. -/
@[simp]
theorem sigma0Moebius_sigma0DiscMatrix (γ : sigma0Submonoid I hI) (a : O ⧸ Ideal.span {π})
    (w : O) :
    s (sigma0DiscMap _ γ a) + π * sigma0Moebius (sigma0DiscMatrix π s hs γ a) w =
      sigma0Moebius γ (s a + π * w) := by
  rw [← sigma0Moebius_sigma0Chart (hI := hI) π (s (sigma0DiscMap _ γ a)),
    ← sigma0Moebius_sigma0Chart (hI := hI) π (s a) w, ← sigma0Moebius_mul, ← sigma0Moebius_mul,
    sigma0Chart_mul_sigma0DiscMatrix]

variable {π}

/-- The chart identity determines the local matrix when {lean}`π` is regular. -/
theorem sigma0DiscMatrix_eq_of_mul (hπ : IsRegular π) {γ δ : sigma0Submonoid I hI}
    {a : O ⧸ Ideal.span {π}}
    (h : sigma0Chart π (s (sigma0DiscMap _ γ a)) * δ = γ * sigma0Chart π (s a)) :
    sigma0DiscMatrix π s hs γ a = δ :=
  isLeftRegular_sigma0Chart hπ _ ((sigma0Chart_mul_sigma0DiscMatrix π s hs γ a).trans h.symm)

/-- The local matrices of the identity are trivial. -/
@[simp]
theorem sigma0DiscMatrix_one (hπ : IsRegular π) (a : O ⧸ Ideal.span {π}) :
    sigma0DiscMatrix π s hs (1 : sigma0Submonoid I hI) a = 1 :=
  sigma0DiscMatrix_eq_of_mul s hs hπ (by rw [sigma0DiscMap_one, mul_one, one_mul])

/-- *The cocycle law* $`(\gamma \delta)_D = \gamma_{\delta D} \delta_D` of the local matrices. -/
theorem sigma0DiscMatrix_mul (hπ : IsRegular π) (γ δ : sigma0Submonoid I hI)
    (a : O ⧸ Ideal.span {π}) :
    sigma0DiscMatrix π s hs (γ * δ) a =
      sigma0DiscMatrix π s hs γ (sigma0DiscMap _ δ a) * sigma0DiscMatrix π s hs δ a := by
  refine sigma0DiscMatrix_eq_of_mul s hs hπ ?_
  rw [sigma0DiscMap_mul, ← mul_assoc, sigma0Chart_mul_sigma0DiscMatrix, mul_assoc,
    sigma0Chart_mul_sigma0DiscMatrix, mul_assoc]

end DiscMatrix

section Refine

variable (π π' : O) (s : O ⧸ Ideal.span {π} → O)
  (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
  (s' : O ⧸ Ideal.span {π * π'} → O)
  (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)

include hs hs' in
/-- The centre of a disc $`E` of radius $`|\pi \pi'|` lies in the disc of radius $`|\pi|` containing
$`E`. -/
private theorem sub_mem_span_singleton_factor (b : O ⧸ Ideal.span {π * π'}) :
    s' b - s (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b) ∈ Ideal.span {π} := by
  rw [← Ideal.Quotient.eq, hs]
  conv_rhs => rw [← hs' b]
  rw [Ideal.Quotient.factor_mk]

/-- The *refining offset* $`e` with $`e \pi = s'(E) - s(D)` of the centre of a disc $`E` of radius
$`|\pi \pi'|` from the centre of the disc $`D` of radius $`|\pi|` containing it. -/
noncomputable def sigma0RefineOffset (b : O ⧸ Ideal.span {π * π'}) : O :=
  (Ideal.mem_span_singleton'.1 (sub_mem_span_singleton_factor π π' s hs s' hs' b)).choose

theorem sigma0RefineOffset_mul (b : O ⧸ Ideal.span {π * π'}) :
    sigma0RefineOffset π π' s hs s' hs' b * π =
      s' b - s (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b) :=
  (Ideal.mem_span_singleton'.1 (sub_mem_span_singleton_factor π π' s hs s' hs' b)).choose_spec

/-- The *refining chart* of a disc $`E` of radius $`|\pi \pi'|` inside the disc $`D` of radius
$`|\pi|` containing it: {forward_lean}`!![π', e; 0, 1]` with $`s(D) + \pi e = s'(E)`, where $`e` is
the offset {name}`TauCeti.Matrix.sigma0RefineOffset`, so that the chart of $`E` is the chart of $`D`
followed by this one ({forward}`TauCeti.Matrix.sigma0Chart_mul_sigma0RefineChart`). -/
noncomputable def sigma0RefineChart (b : O ⧸ Ideal.span {π * π'}) : sigma0Submonoid I hI :=
  sigma0Chart π' (sigma0RefineOffset π π' s hs s' hs' b)

/-- The refining chart of a disc $`E` is the chart {forward_lean}`!![π', e; 0, 1]` of the refining
offset $`e`. -/
theorem sigma0RefineChart_def (b : O ⧸ Ideal.span {π * π'}) :
    (sigma0RefineChart π π' s hs s' hs' b : sigma0Submonoid I hI) =
      sigma0Chart π' (sigma0RefineOffset π π' s hs s' hs' b) :=
  (rfl)

/-- The chart of a disc of radius $`|\pi \pi'|` factors through the chart of the disc of radius
$`|\pi|` containing it. -/
theorem sigma0Chart_mul_sigma0RefineChart (b : O ⧸ Ideal.span {π * π'}) :
    sigma0Chart π (s (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b)) *
        (sigma0RefineChart π π' s hs s' hs' b : sigma0Submonoid I hI) =
      sigma0Chart (π * π') (s' b) := by
  rw [sigma0RefineChart, sigma0Chart_mul_sigma0Chart]
  congr 1
  linear_combination sigma0RefineOffset_mul π π' s hs s' hs' b

variable {π}

/-- *The local matrices of a refinement*: the refining charts intertwine the local matrices
$`\gamma_D` of the discs of radius $`|\pi|` with the local matrices $`\gamma_E` of the discs of
radius $`|\pi \pi'|`, $`\gamma_D h_E = h_{\gamma E} \gamma_E` for $`E \subseteq D`. -/
theorem sigma0DiscMatrix_mul_sigma0RefineChart (hπ : IsRegular π) (γ : sigma0Submonoid I hI)
    (b : O ⧸ Ideal.span {π * π'}) :
    sigma0DiscMatrix π s hs γ (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b) *
        sigma0RefineChart π π' s hs s' hs' b =
      sigma0RefineChart π π' s hs s' hs' (sigma0DiscMap _ γ b) *
        sigma0DiscMatrix (π * π') s' hs' γ b := by
  -- cancel the chart of the disc `γ D` on the left
  refine isLeftRegular_sigma0Chart hπ (s (sigma0DiscMap _ γ (Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b))) ?_
  -- `IsLeftRegular g` is injectivity of `fun x ↦ g * x`; beta-reduce to an equation of products
  beta_reduce
  -- both sides equal `γ g_E`, by the chart identities of the two covers and the refining chart
  calc _ = γ * sigma0Chart (π * π') (s' b) := by
        rw [← mul_assoc, sigma0Chart_mul_sigma0DiscMatrix, mul_assoc,
          sigma0Chart_mul_sigma0RefineChart]
    _ = _ := by
        rw [← factor_sigma0DiscMap, ← mul_assoc, sigma0Chart_mul_sigma0RefineChart,
          sigma0Chart_mul_sigma0DiscMatrix]

end Refine

end TauCeti.Matrix
