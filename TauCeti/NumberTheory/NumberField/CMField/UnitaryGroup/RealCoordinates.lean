/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.LinearAlgebra.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The real and finite coordinates of Weil data

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`(j, \alpha, \upsilon)`, and let $`n`
be a finite set. The signature operator $`\varepsilon_s` is $`\operatorname{diag}(s)` at infinity
and the identity at finite places. The adelic Heisenberg datum
$`\beta_s(x, y) = \psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)` of signature $`s` lives on
$`\mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n` ({name}`TauCeti.adelicHeisenbergDatum`). Weil
data fix coordinates on this group:

* the *real coordinates*
  $`y \in \mathbb{C}^{\Phi \times n} \mapsto (\kappa_w y_{w,i})_{i,w} \in E_{\infty}^n`, where
  $`\kappa_w` is the real scale $`(2\pi \operatorname{Im} \Phi_w(j))^{-1/2}`
  ({name}`TauCeti.WeilData.realScale`) and a complex number is read as a component at $`w` through
  the embedding $`\Phi_w` of $`\Phi` above $`w` ({name}`TauCeti.CMType.completionRingEquiv`);
* the *finite coordinates* $`z \in \mathbb{A}_f^n \mapsto \alpha z`.

Together they identify $`\mathbb{C}^{\Phi \times n} \times \mathbb{A}_f^n` with $`\mathbb{A}^n`
({forward}`TauCeti.WeilData.coordEquiv`). The real vector of $`y` and the finite vector of $`z` are
$`\operatorname{realVec}(y) = (\kappa y, 0)` and $`\operatorname{finVec}(z) = (0, \alpha z)`; the
finite image of a rational vector $`\gamma \in E^n` is $`\alpha^{-1} \gamma \in \mathbb{A}_f^n`, so
that $`\operatorname{finVec}(\alpha^{-1} \gamma) = (0, \gamma)`. The measure $`\mu` on
$`\mathbb{A}^n` is the image under these coordinates of $`\pi^{-|\Phi \times n|}` times Lebesgue
measure on $`\mathbb{C}^{\Phi \times n}` times the Haar measure $`\lambda` on $`\mathbb{A}_f^n` with
$`\lambda(\hat{O}^n) = 1` ({forward}`TauCeti.WeilData.vacuumMeasure`); it is an additive Haar
measure.

The coordinates are chosen to split the Heisenberg datum and the adelic vacuum:

* in real coordinates, the infinite part
  $`\psi_\infty(\tfrac{1}{2} j \cdot (\kappa y)^* \varepsilon_s (\kappa x))` of the datum is the
  Fock datum $`\exp((y^* \varepsilon x - x^* \varepsilon y)/2)` on $`\mathbb{C}^{\Phi \times n}` for
  the signs $`\varepsilon(w, i) = s_i` ({forward}`TauCeti.WeilData.infiniteAdeleAddChar_realCoord`),
  as $`\operatorname{Im} \Phi_w(j) \kappa_w^2 = (2\pi)^{-1}`;
* for coordinate inputs $`(u, z)` and $`(v, z')`, $`\beta_s` is the Fock datum of $`u, v` times
  $`\psi_f(\tfrac{1}{2} j \cdot (\alpha z')^* (\alpha z))`
  ({forward}`TauCeti.WeilData.adelicHeisenbergDatum_coordEquiv`), and on real vectors it is the Fock
  datum ({forward}`TauCeti.WeilData.adelicHeisenbergDatum_realVec`);
* the adelic vacuum at $`(\kappa y, \alpha z)` is the Gaussian $`\exp(-|y|^2/2)` times
  $`\operatorname{semi}(z)` on $`\hat{O}^n` and $`0` off it
  ({forward}`TauCeti.WeilData.vacuum_adelicVectorEquiv_coordEquiv`), because
  $`\psi_f(-\tfrac{1}{4} (\alpha z)^* (\alpha z)) = \operatorname{semi}(z)` for every $`z`
  ({name}`TauCeti.WeilData.semichar_eq_finiteAdeleAddChar`).

## Main definitions

* {forward}`TauCeti.WeilData.realCoord`, {forward}`TauCeti.WeilData.finCoord`,
  {forward}`TauCeti.WeilData.coordEquiv`: the real, finite and adelic coordinates.
* {forward}`TauCeti.WeilData.realVec`, {forward}`TauCeti.WeilData.finVec`,
  {forward}`TauCeti.WeilData.finImage`: real and finite vectors and the finite image of a rational
  vector.
* {forward}`TauCeti.WeilData.realImage`: the real image
  $`u_{\gamma} = (\kappa_w^{-1} \Phi_w(\gamma_i))_{w,i}` of a rational vector $`\gamma \in E^n`, the
  real coordinates of the infinite adele $`\gamma`.
* {forward}`TauCeti.WeilData.mixedCoord`: the real coordinates
  $`\mathbb{C}^{\Phi \times n} \simeq E_{\infty}^n` read in the mixed space of $`E`; it sends real
  images to mixed embeddings ({forward}`TauCeti.WeilData.mixedCoord_realImage`).
* {forward}`TauCeti.WeilData.vacuumMeasure`: the measure $`\mu` on $`\mathbb{A}^n`.

## Main results

* {forward}`TauCeti.WeilData.denseRange_finImage`, {forward}`TauCeti.WeilData.realImage_injective`:
  finite images of rational vectors are dense in $`\mathbb{A}_f^n`, and a rational vector is
  determined by its real image.
* {forward}`TauCeti.WeilData.infiniteAdeleAddChar_realCoord`,
  {forward}`TauCeti.WeilData.adelicHeisenbergDatum_coordEquiv`,
  {forward}`TauCeti.WeilData.adelicHeisenbergDatum_realVec`: the Heisenberg datum in coordinates.
* {forward}`TauCeti.WeilData.norm_realCoord_symm_le`: componentwise bounds of $`x \in E_{\infty}^n`
  bound its real coordinates.
* {name}`TauCeti.WeilData.semichar_eq_finiteAdeleAddChar`:
  $`\operatorname{semi}(z) = \psi_f(-\tfrac{1}{4} (\alpha z)^* (\alpha z))`.
* {forward}`TauCeti.WeilData.vacuum_adelicVectorEquiv_coordEquiv`: the adelic vacuum in coordinates.
* {forward}`TauCeti.WeilData.measurePreserving_coordEquiv`: the coordinates carry the product
  measure to $`\mu`.

The index set $`\Phi \times n` of the real coordinates is written
{name (full := NumberField.InfinitePlace)}`InfinitePlace` $`E \times n`: a CM type picks exactly one
embedding $`\Phi_w` above each infinite place $`w` ({name}`TauCeti.CMType.embedding`).

## Attribution

The coordinates and the measure correspond to the source's real vector, the source's finite vector
and the source's vacuum measure in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The statements and
proofs here, through the identification $`E_w \cong \mathbb{C}` of a CM type and the Fock datum,
were written independently.

{forward}`TauCeti.WeilData.realImage` is adapted from the source's real image homomorphism in
[src/Lib/Weil/Construction/ThetaDictionary.lean][ThetaDictionary] of
https://github.com/leanprover-community/riemann-hypothesis at revision
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[AdelicRepresentation]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/AdelicRepresentation.lean
[ThetaDictionary]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/ThetaDictionary.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open NumberField.InfinitePlace.Completion MeasureTheory Measure Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*}

/-! ### The coordinates -/

/-- The *real coordinates* $`\mathbb{C}^{\Phi \times n} \simeq E_{\infty}^n`,
$`y \mapsto (\kappa_w y_{w,i})_{i,w}`, a complex number being read as a component at $`w` through
the embedding $`\Phi_w` of {lean}`Φ` above $`w`. -/
def realCoord : (InfinitePlace E × n → ℂ) ≃ₜ+ (n → InfiniteAdeleRing E) :=
  ContinuousAddEquiv.mk'
    (((Homeomorph.piCongrLeft (Equiv.prodComm (InfinitePlace E) n)).trans
      Homeomorph.piCurry).trans (Homeomorph.piCongrRight fun _ : n ↦
        Homeomorph.piCongrRight fun w : InfinitePlace E ↦
          (ContinuousAddEquiv.mulLeft
            (Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w))).toHomeomorph.trans
            { toEquiv := (Φ.completionRingEquiv w).symm.toEquiv
              continuous_toFun := Φ.continuous_completionRingEquiv_symm w
              continuous_invFun := by
                -- The inverse of `RingEquiv.symm.toEquiv` reduces to the original ring
                -- equivalence; `change` exposes that map in this anonymous homeomorphism,
                -- before an evaluation lemma for the homeomorphism can be stated.
                change Continuous fun z ↦ Φ.completionRingEquiv w z
                simp_rw [CMType.completionRingEquiv_apply]
                exact Φ.continuous_completionEmbedding w }))
    (fun x y ↦ funext₂ fun i w ↦ by
      -- the composite homeomorphism is, by definition, `y ↦ Φ_w⁻¹ (κ_w y_{w,i})` at `(i, w)`;
      -- `change` exposes this formula, as `realCoord_apply` is not yet available
      change (Φ.completionRingEquiv w).symm (W.realScale w * (x (w, i) + y (w, i))) =
        (Φ.completionRingEquiv w).symm (W.realScale w * x (w, i)) +
          (Φ.completionRingEquiv w).symm (W.realScale w * y (w, i))
      rw [mul_add, map_add])

/-- The defining formula of the real coordinates: the component at {lean}`w` of the {lean}`i`-th
coordinate of {lean}`W.realCoord y` is the complex number $`\kappa_w y_{w,i}` read in $`E_w` through
$`\Phi_w`. -/
theorem realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n) (w : InfinitePlace E) :
    W.realCoord y i w = (Φ.completionRingEquiv w).symm (W.realScale w * y (w, i)) :=
  (rfl)

/-- The real coordinates read through $`\Phi_w`: the component at {lean}`w` of the {lean}`i`-th
coordinate of {lean}`W.realCoord y` is $`\kappa_w y_{w,i}`. -/
@[simp]
theorem completionEmbedding_realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n)
    (w : InfinitePlace E) :
    Φ.completionEmbedding w (W.realCoord y i w) = W.realScale w * y (w, i) := by
  rw [← CMType.completionRingEquiv_apply, realCoord_apply, RingEquiv.apply_symm_apply]

/-- The inverse of the real coordinates: $`x \mapsto (\kappa_w^{-1} \Phi_w(x_{i,w}))_{w,i}`. -/
@[simp]
theorem realCoord_symm_apply (x : n → InfiniteAdeleRing E) (p : InfinitePlace E × n) :
    W.realCoord.symm x p = (W.realScale p.1 : ℂ)⁻¹ * Φ.completionEmbedding p.1 (x p.2 p.1) := by
  -- the inverse of the composite homeomorphism is, by definition, `x ↦ κ_w⁻¹ Φ_w(x_{i,w})` at
  -- `p = (w, i)`; `change` exposes this formula
  change (W.realScale p.1 : ℂ)⁻¹ * Φ.completionRingEquiv p.1 (x p.2 p.1) = _
  rw [CMType.completionRingEquiv_apply]

/-- The norm of a real coordinate: $`\|(\kappa y)_{i,w}\| = \kappa_w \|y_{w,i}\|`. -/
theorem norm_realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n) (w : InfinitePlace E) :
    ‖W.realCoord y i w‖ = W.realScale w * ‖y (w, i)‖ := by
  rw [← Φ.norm_completionEmbedding, completionEmbedding_realCoord_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (W.realScale_pos w).le]

/-- If every component of $`x \in E_{\infty}^n` has norm at most $`B \ge 0`, then the real
coordinates $`\kappa^{-1} x` have norm at most $`(\sum_w \kappa_w^{-1}) B`. -/
theorem norm_realCoord_symm_le [Fintype n] {x : n → InfiniteAdeleRing E} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i w, ‖x i w‖ ≤ B) :
    ‖W.realCoord.symm x‖ ≤ (∑ w : InfinitePlace E, (W.realScale w)⁻¹) * B := by
  have h_scale (w : InfinitePlace E) : 0 ≤ (W.realScale w)⁻¹ := (inv_pos.2 (W.realScale_pos w)).le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun w _ ↦ h_scale w)
    hB)).2 fun ⟨w, i⟩ ↦ ?_
  rw [realCoord_symm_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos w).le, Φ.norm_completionEmbedding]
  exact (mul_le_mul_of_nonneg_left (hx i w) (h_scale w)).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun w _ ↦ h_scale w) (Finset.mem_univ w)) hB)

/-- The *finite coordinates* $`\mathbb{A}_f^n \simeq \mathbb{A}_f^n`, $`z \mapsto \alpha z`. -/
def finCoord : (n → 𝔸ᶠ[E]) ≃ₜ+ (n → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mulLeft (MulEquiv.piUnits.symm (fun _ : n ↦ W.α))

@[simp]
theorem finCoord_apply (z : n → 𝔸ᶠ[E]) : W.finCoord z = W.α • z :=
  (rfl)

@[simp]
theorem finCoord_symm_apply (x : n → 𝔸ᶠ[E]) : W.finCoord.symm x = W.α⁻¹ • x :=
  (rfl)

/-- The *coordinates*
$`\mathbb{C}^{\Phi \times n} \times \mathbb{A}_f^n \simeq \mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n`,
$`(y, z) \mapsto (\kappa y, \alpha z)`. -/
def coordEquiv : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E]) ≃ₜ+
    (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mk' (W.realCoord.toHomeomorph.prodCongr W.finCoord.toHomeomorph)
    (fun x y ↦ by exact Prod.ext (map_add W.realCoord x.1 y.1) (map_add W.finCoord x.2 y.2))

@[simp]
theorem coordEquiv_apply (x : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E])) :
    W.coordEquiv x = (W.realCoord x.1, W.finCoord x.2) :=
  (rfl)

@[simp]
theorem coordEquiv_symm_apply (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.coordEquiv.symm x = (W.realCoord.symm x.1, W.finCoord.symm x.2) :=
  (rfl)

/-- The finite coordinate {lean}`z` is recovered from the finite part of $`(\kappa y, \alpha z)`:
$`\alpha^{-1} (\alpha z) = z`. -/
theorem inv_smul_coordEquiv_snd (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.α⁻¹ • (W.coordEquiv (y, z)).2 = z := by
  rw [coordEquiv_apply, finCoord_apply, inv_smul_smul]

/-- The *real vector* $`\operatorname{realVec}(y) = (\kappa y, 0)` of
$`y \in \mathbb{C}^{\Phi \times n}`. -/
def realVec (y : InfinitePlace E × n → ℂ) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  W.coordEquiv (y, 0)

/-- The *finite vector* $`\operatorname{finVec}(z) = (0, \alpha z)` of $`z \in \mathbb{A}_f^n`. -/
def finVec (z : n → 𝔸ᶠ[E]) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  W.coordEquiv (0, z)

theorem realVec_apply (y : InfinitePlace E × n → ℂ) : W.realVec y = (W.realCoord y, 0) := by
  simp [realVec]

theorem finVec_apply (z : n → 𝔸ᶠ[E]) : W.finVec z = (0, W.α • z) := by
  simp [finVec]

/-- The finite vector of {lean}`z` is the adelic vector with real coordinate $`0` and finite
coordinate {lean}`z`. -/
theorem finVec_eq_coordEquiv (z : n → 𝔸ᶠ[E]) : W.finVec z = W.coordEquiv (0, z) := by
  simp [finVec_apply]

/-- The real vector of {lean}`y` is the adelic vector with real coordinate {lean}`y` and finite
coordinate $`0`. -/
theorem realVec_eq_coordEquiv (y : InfinitePlace E × n → ℂ) :
    W.realVec y = W.coordEquiv (y, 0) := by
  simp [realVec_apply]

@[simp]
theorem realVec_zero : W.realVec (0 : InfinitePlace E × n → ℂ) = 0 := by
  simp [realVec]

@[simp]
theorem realVec_add (x y : InfinitePlace E × n → ℂ) :
    W.realVec (x + y) = W.realVec x + W.realVec y := by
  simp [realVec, ← map_add, Prod.mk_add_mk]

/-- The coordinate insertion is continuous. -/
@[fun_prop]
theorem continuous_realVec : Continuous (W.realVec (n := n)) := by
  unfold realVec
  fun_prop

@[simp]
theorem finVec_zero : W.finVec (0 : n → 𝔸ᶠ[E]) = 0 := by
  simp [finVec]

@[simp]
theorem finVec_add (x y : n → 𝔸ᶠ[E]) :
    W.finVec (x + y) = W.finVec x + W.finVec y := by
  simp [finVec, Prod.mk_add_mk]

/-- The finite coordinate insertion commutes with negation. -/
@[simp]
theorem finVec_neg (x : n → 𝔸ᶠ[E]) : W.finVec (-x) = -W.finVec x := by
  simp [finVec]

/-- The coordinate insertion is continuous. -/
@[fun_prop]
theorem continuous_finVec : Continuous (W.finVec (n := n)) := by
  unfold finVec
  fun_prop

/-- A real vector plus a finite vector is the adelic vector with those coordinates:
$`\operatorname{realVec}(y) + \operatorname{finVec}(z) = (\kappa y, \alpha z)`. -/
theorem realVec_add_finVec (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.realVec y + W.finVec z = W.coordEquiv (y, z) := by
  rw [realVec, finVec, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The *finite image* $`\alpha^{-1} \gamma \in \mathbb{A}_f^n` of a rational vector
$`\gamma \in E^n`. -/
def finImage (γ : n → E) : n → 𝔸ᶠ[E] := W.finCoord.symm fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)

theorem finImage_def (γ : n → E) :
    W.finImage γ = W.α⁻¹ • fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i) :=
  W.finCoord_symm_apply _

/-- The finite coordinates of the finite image of $`\gamma \in E^n` are the finite adele {lean}`γ`.
-/
@[simp]
theorem smul_finImage (γ : n → E) :
    W.α • W.finImage γ = fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i) := by
  rw [← finCoord_apply, finImage, ContinuousAddEquiv.apply_symm_apply]

/-- The finite vector of the finite image of $`\gamma \in E^n` is $`(0, \gamma)`. -/
@[simp]
theorem finVec_finImage (γ : n → E) :
    W.finVec (W.finImage γ) = (0, fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)) := by
  rw [finVec_apply, smul_finImage]

@[simp]
theorem finImage_zero : W.finImage (0 : n → E) = 0 := by
  ext i
  simp [finImage_def]

@[simp]
theorem finImage_add (x y : n → E) : W.finImage (x + y) = W.finImage x + W.finImage y := by
  ext i
  simp [finImage_def, smul_add]

/-- The finite image of $`c \gamma`, for $`c \in E`, is {lean}`c` times the finite image of
{lean}`γ`. -/
@[simp]
theorem finImage_smul (c : E) (γ : n → E) :
    W.finImage (c • γ) = algebraMap E 𝔸ᶠ[E] c • W.finImage γ := by
  ext i
  simp only [finImage_def, Pi.smul_apply, smul_eq_mul, map_mul, Units.smul_def]
  exact mul_left_comm _ _ _

/-- Finite images of rational vectors are dense in $`\mathbb{A}_f^n`. -/
theorem denseRange_finImage : DenseRange (W.finImage (n := n)) := by
  have h := (W.finCoord (n := n)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ ↦ denseRange_algebraMap (𝓞 E) E) (W.finCoord (n := n)).symm.continuous
  convert h using 1
  funext γ i
  rw [Function.comp_apply, finCoord_symm_apply, finImage_def, Pi.smul_apply, Pi.smul_apply,
    Pi.map_apply]

/-- The *real image*
$`u_{\gamma} = (\kappa_w^{-1} \Phi_w(\gamma_i))_{w,i} \in \mathbb{C}^{\Phi \times n}` of a rational
vector $`\gamma \in E^n`: the real coordinates of the infinite adelic vector $`\gamma`. -/
def realImage : (n → E) →+ InfinitePlace E × n → ℂ :=
  W.realCoord.symm.toAddEquiv.toAddMonoidHom.comp
    ((algebraMap E (InfiniteAdeleRing E)).toAddMonoidHom.compLeft n)

/-- The real image of {lean}`γ` is {lean}`W.realCoord.symm` of the infinite adele {lean}`γ`. -/
theorem realImage_def (γ : n → E) :
    W.realImage γ = W.realCoord.symm fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i) :=
  (rfl)

/-- The real coordinates of the real image of {lean}`γ` are the infinite adele {lean}`γ`. -/
@[simp]
theorem realCoord_realImage (γ : n → E) :
    W.realCoord (W.realImage γ) = fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i) := by
  rw [realImage_def, ContinuousAddEquiv.apply_symm_apply]

/-- The entries of the real image: $`(u_{\gamma})_{w,i} = \kappa_w^{-1} \Phi_w(\gamma_i)`. -/
@[simp]
theorem realImage_apply (γ : n → E) (p : InfinitePlace E × n) :
    W.realImage γ p = (W.realScale p.1 : ℂ)⁻¹ * Φ.embedding p.1 (γ p.2) := by
  simp [realImage_def]

/-- The real image of $`c \gamma`, for $`c \in E`, is $`\Phi_w(c)` times the real image of {lean}`γ`
at the places $`w`: $`(u_{c \gamma})_{w,i} = \Phi_w(c) (u_{\gamma})_{w,i}`. -/
theorem realImage_smul (c : E) (γ : n → E) :
    W.realImage (c • γ) = (fun p ↦ Φ.embedding p.1 c) * W.realImage γ := by
  funext p
  rw [Pi.mul_apply, realImage_apply, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_left_comm _ _ _

/-- A rational vector is determined by its real image. -/
theorem realImage_injective : Function.Injective (W.realImage (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun γ hγ ↦ funext fun i ↦ ?_
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h := congrFun hγ (w, i)
  rw [realImage_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, map_eq_zero] at h
  exact h.resolve_left (W.ofReal_realScale_ne_zero w)

/-- In coordinates, the real and finite images of a rational vector $`\gamma \in E^n` recover the
diagonal adelic vector $`(\gamma, \gamma) \in E_{\infty}^n \times \mathbb{A}_f^n`. -/
theorem coordEquiv_realImage_finImage (γ : n → E) :
    W.coordEquiv (W.realImage γ, W.finImage γ) =
      (fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i), fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)) := by
  rw [coordEquiv_apply, realCoord_realImage, finCoord_apply, smul_finImage]

variable (n) in
/-- The real coordinates $`\mathbb{C}^{\Phi \times n} \simeq E_{\infty}^n`, read in the mixed space
of {lean}`E`. -/
def mixedCoord : (InfinitePlace E × n → ℂ) ≃L[ℝ] (n → mixedEmbedding.mixedSpace E) :=
  -- `E_∞` is not a real vector space, so the two factors are composed as continuous additive
  -- equivalences before passing to real linear ones.
  let e := InfiniteAdeleRing.continuousAddEquivMixedSpace E
  let h := W.realCoord.toHomeomorph.trans (Homeomorph.piCongrRight fun _ : n ↦ e.toHomeomorph)
  (W.realCoord.toAddEquiv.trans (AddEquiv.piCongrRight fun _ ↦ e.toAddEquiv)).toRealLinearEquiv
    h.continuous h.symm.continuous

/-- The mixed coordinates are the real coordinates read in the mixed space. -/
@[simp]
theorem mixedCoord_apply (x : InfinitePlace E × n → ℂ) (i : n) :
    W.mixedCoord n x i = InfiniteAdeleRing.ringEquiv_mixedSpace E (W.realCoord x i) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace_apply E _

/-- The inverse of the mixed coordinates. -/
@[simp]
theorem mixedCoord_symm_apply (y : n → mixedEmbedding.mixedSpace E) :
    (W.mixedCoord n).symm y =
      W.realCoord.symm fun i ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm (y i) :=
  congrArg W.realCoord.symm <| funext fun i ↦
    InfiniteAdeleRing.continuousAddEquivMixedSpace_symm_apply E (y i)

/-- The mixed coordinates of a real image are the mixed embedding of the vector. -/
theorem mixedCoord_realImage (γ : n → E) :
    W.mixedCoord n (W.realImage γ) = fun i ↦ mixedEmbedding E (γ i) := by
  funext i
  rw [mixedCoord_apply, realCoord_realImage, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-! ### The Heisenberg datum in coordinates -/

variable [Fintype n]

/-- The infinite trace of the infinite datum in real coordinates. With
$`H = \sum_{w,i} s_i \operatorname{conj}(y_{w,i}) x_{w,i}`, the infinite adele
$`\tfrac{1}{2} j \cdot (\kappa y)^* \varepsilon_s (\kappa x)` has trace
$`-\operatorname{Im} H / (2\pi)`. -/
private theorem infiniteAdeleTrace_realCoord [DecidableEq n] (s : n → ℤˣ)
    (x y : InfinitePlace E × n → ℂ) :
    infiniteAdeleTrace E (algebraMap E (InfiniteAdeleRing E) (W.j / 2) *
        (star (W.realCoord y) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
          W.realCoord x)) =
      -(∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (y p) * x p)).im / (2 * π) := by
  have hc := (CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩)
  rw [infiniteAdeleTrace_apply, Fintype.sum_prod_type, Complex.im_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(hc.isComplex w).mult_eq_two, ← Φ.re_completionEmbedding]
  -- read the component at `w` in `ℂ` through `Φ_w`
  have hj : Φ.embedding w W.j = Complex.I * (w W.j : ℂ) := by
    apply Complex.ext <;> simp [W.re_embedding_j, W.im_embedding_j]
  have hκ := W.apply_j_mul_realScale_sq w
  -- evaluation at `w` followed by `Φ_w`, as a ring homomorphism `E_∞ →+* ℂ`
  set φ := Φ.infiniteAdeleToComplex w
  have hφ (a : InfiniteAdeleRing E) : Φ.completionEmbedding w (a w) = φ a :=
    (Φ.infiniteAdeleToComplex_apply w a).symm
  have hstar (a : InfiniteAdeleRing E) : φ (star a) = conj (φ a) :=
    Φ.infiniteAdeleToComplex_star w a
  have hR (v : InfinitePlace E × n → ℂ) (i : n) :
      φ (W.realCoord v i) = W.realScale w * v (w, i) := by
    rw [← hφ, completionEmbedding_realCoord_apply]
  have ht : φ (algebraMap E (InfiniteAdeleRing E) (W.j / 2)) = Complex.I * (w W.j : ℂ) / 2 := by
    rw [Φ.infiniteAdeleToComplex_algebraMap, map_div₀, hj, map_ofNat]
  rw [hφ]
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_mul, _root_.map_sum, map_intCast,
    hstar, hR, ht, Complex.conj_ofReal]
  simp only [Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- collect the real factor `|j|_w κ_w² = (2π)⁻¹`
  have h : Complex.I * (w W.j : ℂ) / 2 * (W.realScale w * conj (y (w, i)) *
      (((s i : ℤ) : ℂ) * (W.realScale w * x (w, i)))) =
      ((w W.j * W.realScale w ^ 2 : ℝ) : ℂ) *
        (Complex.I * (((s i : ℤ) : ℂ) * (conj (y (w, i)) * x (w, i)))) / 2 := by
    push_cast
    ring
  rw [h, hκ, Complex.div_ofNat_re, Complex.re_ofReal_mul, Complex.I_mul_re]
  field_simp
  push_cast
  ring

/-- *The infinite datum in real coordinates is the Fock datum.* For signs {lean}`s` on {lean}`n`,
the infinite part $`\psi_\infty(\tfrac{1}{2} j \cdot (\kappa y)^* \varepsilon_s (\kappa x))` of the
adelic Heisenberg datum is the Fock datum $`\exp((y^* \varepsilon x - x^* \varepsilon y)/2)` on
$`\mathbb{C}^{\Phi \times n}` for the signs $`\varepsilon(w, i) = s_i`. -/
theorem infiniteAdeleAddChar_realCoord [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : InfinitePlace E × n → ℂ) :
    (infiniteAdeleAddChar E (algebraMap E (InfiniteAdeleRing E) (W.j / 2) *
        (star (W.realCoord y) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
          W.realCoord x)) : ℂ) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y := by
  set H := ∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (y p) * x p)
  have hconj : ∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (x p) * y p) = conj H := by
    simpa [Fock.star_dotProduct_signMatrix_mulVec, Fock.blockSign, H] using
      (Fock.conj_star_dotProduct_signMatrix_mulVec
        (ε := Fock.blockSign (InfinitePlace E) s) y x).symm
  rw [infiniteAdeleAddChar_apply, W.infiniteAdeleTrace_realCoord, Real.fourierChar_apply,
    Fock.heisenbergDatum_apply, Fock.star_dotProduct_signMatrix_mulVec,
    Fock.star_dotProduct_signMatrix_mulVec]
  simp only [Fock.blockSign]
  rw [hconj, Complex.sub_conj]
  congr 1
  push_cast
  field_simp

/-- *The adelic Heisenberg datum in coordinates.* In the coordinates
$`(y, z) \mapsto (\kappa y, \alpha z)`, the adelic Heisenberg datum
$`\beta_s(x, y) = \psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)`, with
$`\varepsilon_s = \operatorname{diag}(s)` at infinity and the identity at finite places, is the Fock
datum of the real coordinates, for the signs $`(w, i) \mapsto s_i`, times the finite datum
$`\psi_f(\tfrac{1}{2} j \cdot (\alpha z')^* (\alpha z)) = \psi_0(\tfrac{1}{2} z'^* z)` of the finite
coordinates. -/
theorem adelicHeisenbergDatum_coordEquiv [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.coordEquiv x)
        (W.coordEquiv y) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x.1 y.1 *
        W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (2⁻¹ : E) * (star y.2 ⬝ᵥ x.2)) := by
  rw [adelicHeisenbergDatum_apply, coordEquiv_apply, coordEquiv_apply,
    infiniteAdeleAddChar_realCoord, selfDualAddChar_apply, coe_scaleIdele]
  congr 2
  simp only [finCoord_apply, Units.smul_def]
  rw [Matrix.star_smul_dotProduct_smul, div_eq_mul_inv, map_mul (algebraMap E 𝔸ᶠ[E])]
  congr 1
  ring

/-- The adelic Heisenberg datum on real vectors is the Fock datum, for the signs
$`(w, i) \mapsto s_i`. -/
theorem adelicHeisenbergDatum_realVec [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : InfinitePlace E × n → ℂ) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.realVec x) (W.realVec y) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y := by
  rw [realVec, realVec, adelicHeisenbergDatum_coordEquiv]
  simp

/-! ### The vacuum in coordinates -/

/-- The quadratic form $`\pi \sum_{i,w} |j|_w \|(\kappa y)_{i,w}\|^2` of the infinite vacuum in real
coordinates is $`|y|^2/2`. -/
private theorem pi_mul_sum_norm_realCoord_sq (y : InfinitePlace E × n → ℂ) :
    π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖W.realCoord y i w‖ ^ 2 =
      (∑ p : InfinitePlace E × n, ‖y p‖ ^ 2) / 2 := by
  have h (i : n) (w : InfinitePlace E) :
      w W.j * ‖W.realCoord y i w‖ ^ 2 = (2 * π)⁻¹ * ‖y (w, i)‖ ^ 2 := by
    rw [norm_realCoord_apply, mul_pow, ← mul_assoc, apply_j_mul_realScale_sq]
  simp only [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  field_simp

open scoped Classical in
/-- *The adelic vacuum in coordinates*: at $`(\kappa y, \alpha z)` the adelic vacuum is the Gaussian
$`\exp(-|y|^2/2)` of the Fock model ({name}`TauCeti.Fock.gaussian`) times $`\operatorname{semi}(z)`
if $`z \in \hat{O}^n`, and $`0` otherwise. -/
theorem vacuum_adelicVectorEquiv_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.vacuum (adelicVectorEquiv (𝓞 E) E n (W.coordEquiv (y, z))) =
      Fock.gaussian (InfinitePlace E × n) y *
        if ∀ i, z i ∈ integralAdeles (𝓞 E) E then (W.semichar z : ℂ) else 0 := by
  set x : n → AdeleRing (𝓞 E) E := adelicVectorEquiv (𝓞 E) E n (W.coordEquiv (y, z))
  have hx₁ (i : n) : (x i).1 = W.realCoord y i := by
    simp only [x, adelicVectorEquiv_apply, coordEquiv_apply]
  have hx₂ (i : n) : (x i).2 = W.α • z i := by
    simp only [x, adelicVectorEquiv_apply, coordEquiv_apply, finCoord_apply, Pi.smul_apply]
  have hiff : (∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E) ↔
      ∀ i, z i ∈ integralAdeles (𝓞 E) E := by
    simp only [hx₂, inv_smul_smul]
  have hexp : (Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖(x i).1 w‖ ^ 2)) : ℂ) =
      Fock.gaussian (InfinitePlace E × n) y := by
    simp only [hx₁]
    rw [W.pi_mul_sum_norm_realCoord_sq, Fock.gaussian_apply, Complex.ofReal_exp]
    push_cast
    rw [neg_div]
  by_cases h : ∀ i, z i ∈ integralAdeles (𝓞 E) E
  · rw [W.vacuum_of_forall_mem (hiff.mpr h), hexp, W.semichar_eq_finiteAdeleAddChar]
    simp only [h, implies_true, ↓reduceIte, hx₂]
  · rw [W.vacuum_of_not_forall_mem (hiff.not.mpr h)]
    simp only [h, ↓reduceIte, mul_zero]

/-! ### The measure -/

variable (n) in
/-- The *measure $`\mu` of the adelic vacuum* on
$`\mathbb{A}^n = E_{\infty}^n \times \mathbb{A}_f^n`: the image under the coordinates
$`(y, z) \mapsto (\kappa y, \alpha z)` of $`\pi^{-|\Phi \times n|}` times Lebesgue measure on
$`\mathbb{C}^{\Phi \times n}` ({name}`TauCeti.Fock.measure`) times the Haar measure $`\lambda` on
$`\mathbb{A}_f^n` with $`\lambda(\hat{O}^n) = 1`, the product of the Haar measures on
$`\mathbb{A}_f` giving {forward_lean}`Ô` mass one. -/
def vacuumMeasure : Measure ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :=
  ((Fock.measure (InfinitePlace E × n)).prod
    (finiteVectorMeasure (𝓞 E) E n)).map
      W.coordEquiv

theorem vacuumMeasure_def :
    W.vacuumMeasure n = ((Fock.measure (InfinitePlace E × n)).prod
      (finiteVectorMeasure (𝓞 E) E n)).map
        W.coordEquiv :=
  (rfl)

/-- The coordinates carry $`\pi^{-|\Phi \times n|}` Lebesgue measure times $`\lambda` to $`\mu`. -/
theorem measurePreserving_coordEquiv :
    MeasurePreserving W.coordEquiv ((Fock.measure (InfinitePlace E × n)).prod
      (finiteVectorMeasure (𝓞 E) E n))
      (W.vacuumMeasure n) :=
  ⟨W.coordEquiv.continuous.measurable, W.vacuumMeasure_def.symm⟩

/-- $`\mu` is an additive Haar measure on $`\mathbb{A}^n`. -/
instance isAddHaarMeasure_vacuumMeasure : (W.vacuumMeasure n).IsAddHaarMeasure := by
  rw [vacuumMeasure_def]
  exact W.coordEquiv.isAddHaarMeasure_map _

end WeilData

end TauCeti
