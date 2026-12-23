/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.WeierstrassCurve
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic twists of hyperelliptic Weierstrass models

Let $`R[\theta] = R[T] / (T^2 - tT + n)` be a quadratic algebra over a commutative ring $`R`, with
discriminant $`D = t^2 - 4n`. The *quadratic twist* of a model $`W : y^2 + h(x) y = f(x)` of genus
$`g` by $`(t, n)` is the model $`W_{t,n} : y^2 + t h(x) y = D f(x) - n h(x)^2`. When $`D` is a unit,
the substitution $`y \mapsto (t - 2\theta) y - \theta h(x)` over $`R[\theta]` carries $`W_{t,n}`
back to $`W`, and the two roots $`\theta` and $`t - \theta` give substitutions differing by the
hyperelliptic involution $`(x, y) \mapsto (x, -y - h(x))`. Over a field $`k` with $`T^2 - tT + n`
separable and irreducible, these are the two ingredients of the description of $`W_{t,n}` as the
twist of $`W` by the cocycle of $`\operatorname{Gal}(k(\theta)/k)` sending the nontrivial element to
the involution. In characteristic not $`2`, $`(t, n) = (0, -d)` gives the classical twist
$`y^2 = d (4f + h^2)`; in characteristic $`2`, $`(t, n) = (1, c)` gives the Artin–Schreier twist
$`y^2 + h y = f + c h^2`.

The Weierstrass form of the twist is $`D \cdot (4f + h^2)`, so its discriminant is
$`D^{2(2g+1)} \Delta(W)`, and the twist is smooth exactly when $`D` is a unit and $`W` is smooth.
Twisting commutes with base change and with changes of coordinates, so it is well defined on
isomorphism classes of models. In genus one it is, up to an explicit rescaling of $`x` and $`y` by
$`D`, the quadratic twist {name}`WeierstrassCurve.quadraticTwistOf` of a Weierstrass curve.

## Main definitions

* {forward}`TauCeti.HyperellipticCurve.Model.quadraticTwist`: the model $`(D f - n h^2, t h)`.
* {forward}`TauCeti.HyperellipticCurve.Model.quadraticTwistCoordChange`: the change of coordinates
  $`(1, t - 2\theta, -\theta h)` carrying the twist back to the model, for a root $`\theta` of
  $`T^2 - tT + n`.
* {forward}`TauCeti.HyperellipticCurve.CoordChange.quadraticTwist`: the change of coordinates
  $`(M, e, t s)` obtained from $`(M, e, s)`, which moves twists as $`(M, e, s)` moves models.

## Main results

* {forward (full := TauCeti.HyperellipticCurve.Model.weierstrassForm_quadraticTwist)}`Model.weierstrassForm_quadraticTwist`:
  the Weierstrass form of the twist is $`D \cdot (4f + h^2)`.
* {forward (full := TauCeti.HyperellipticCurve.Model.Δ_quadraticTwist)}`Model.Δ_quadraticTwist`:
  $`\Delta(W_{t,n}) = D^{2(2g+1)} \Delta(W)`, in every characteristic.
* {forward (full := TauCeti.HyperellipticCurve.Model.isSmooth_quadraticTwist_iff)}`Model.isSmooth_quadraticTwist_iff`:
  the twist is smooth iff $`D` is a unit and $`W` is smooth.
* {forward (full := TauCeti.HyperellipticCurve.Model.quadraticTwist_smul)}`Model.quadraticTwist_smul`:
  twisting commutes with changes of coordinates.
* {forward (full := TauCeti.HyperellipticCurve.Model.quadraticTwistCoordChange_smul_quadraticTwist)}`Model.quadraticTwistCoordChange_smul_quadraticTwist`:
  over a ring containing a root $`\theta` of $`T^2 - tT + n` with $`t - 2\theta` a unit, the twist
  is isomorphic to the model.
* {forward (full := TauCeti.HyperellipticCurve.Model.quadraticTwistCoordChange_sub)}`Model.quadraticTwistCoordChange_sub`:
  the substitutions for the two roots differ by the hyperelliptic involution.
* {forward (full := TauCeti.HyperellipticCurve.Model.ofWeierstrass_quadraticTwistOf)}`Model.ofWeierstrass_quadraticTwistOf`:
  the genus-one comparison with {name}`WeierstrassCurve.quadraticTwistOf`.

## Implementation notes

The discriminant formula is proved over the domain $`\mathbb{Z}[f_0, \ldots, h_{g+1}][t, n]`, where
it follows from the homogeneity of the binary-form discriminant ({name}`Polynomial.formDiscr_C_mul`)
after cancelling the power of $`2` relating $`\Delta` to $`\operatorname{disc}_{2g+2}(4f + h^2)`,
and then specialised to an arbitrary ring.

## References

* Q. Liu, _Conducteur et discriminant minimal de courbes de genre 2_, Compositio Math. 94 (1994),
  51–79, §1.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., GTM 106, Springer, 2009, §X.5.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-! ### The twisted model -/

/-- The *quadratic twist* of a model $`y^2 + h(x) y = f(x)` by the quadratic algebra
$`R[T] / (T^2 - tT + n)` of discriminant $`D = t^2 - 4n`: the model
$`y^2 + t h(x) y = D f(x) - n h(x)^2`. Over $`R[\theta]` it becomes isomorphic to the model by
$`y \mapsto (t - 2\theta) y - \theta h(x)`
({forward}`Model.quadraticTwistCoordChange_smul_quadraticTwist`). -/
noncomputable def quadraticTwist (W : Model R g) (t n : R) : Model R g where
  f := C (t ^ 2 - 4 * n) * W.f - C n * W.h ^ 2
  h := C t * W.h
  natDegree_f_le := by
    refine (natDegree_sub_le _ _).trans <| max_le
      ((natDegree_C_mul_le _ _).trans W.natDegree_f_le) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_pow_le.trans (by linarith [W.natDegree_h_le])
  natDegree_h_le := (natDegree_C_mul_le _ _).trans W.natDegree_h_le

variable (W : Model R g) (t n : R)

@[simp]
theorem quadraticTwist_f :
    (W.quadraticTwist t n).f = C (t ^ 2 - 4 * n) * W.f - C n * W.h ^ 2 :=
  (rfl)

@[simp]
theorem quadraticTwist_h : (W.quadraticTwist t n).h = C t * W.h :=
  (rfl)

/-- *The Weierstrass form of the quadratic twist* is $`D \cdot (4f + h^2)` with $`D = t^2 - 4n`. -/
theorem weierstrassForm_quadraticTwist :
    (W.quadraticTwist t n).weierstrassForm = C (t ^ 2 - 4 * n) * W.weierstrassForm := by
  simp only [weierstrassForm_def, quadraticTwist_f, quadraticTwist_h, map_sub, map_mul, map_pow,
    map_ofNat]
  ring

/-- The quadratic twist commutes with ring homomorphisms, in particular with base change. -/
@[simp]
theorem map_quadraticTwist (φ : R →+* S) :
    (W.quadraticTwist t n).map φ = (W.map φ).quadraticTwist (φ t) (φ n) := by
  ext : 1 <;> simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]

/-- Twisting by the split algebra $`R[T] / (T^2 - T) = R \times R`, the case $`(t, n) = (1, 0)`,
returns the model itself. -/
@[simp]
theorem quadraticTwist_one_zero : W.quadraticTwist 1 0 = W := by
  ext : 1 <;> simp

/-- The twist by $`(t, n) = (0, -d)`, the algebra $`R[\sqrt{d}]`, is the classical twist
$`y^2 = d (4f + h^2)`: its cross term $`0 \cdot h` vanishes, and its right-hand side is {lean}`d`
times the Weierstrass form. Away from characteristic $`2` this is the twist by $`\sqrt{d}`. -/
theorem quadraticTwist_zero_neg_f (d : R) :
    (W.quadraticTwist 0 (-d)).f = C d * W.weierstrassForm := by
  simp only [quadraticTwist_f, weierstrassForm_def, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_zero]
  ring

/-- Twisting twice by $`(t, n)` is twisting once by $`(t^2, 2t^2n - 4n^2)`, whose quadratic
$`T^2 - t^2T + 2t^2n - 4n^2` is split, with roots $`t^2 - 2n` and $`2n`. -/
theorem quadraticTwist_quadraticTwist :
    (W.quadraticTwist t n).quadraticTwist t n =
      W.quadraticTwist (t ^ 2) (2 * t ^ 2 * n - 4 * n ^ 2) := by
  ext : 1 <;> simp only [quadraticTwist_f, quadraticTwist_h, map_sub, map_mul, map_pow,
    map_ofNat] <;> ring

/-! ### The discriminant -/

/-- The discriminant of the twist over a domain of characteristic zero, where the power of $`2`
relating {name}`Δ` to the binary-form discriminant of the Weierstrass form can be cancelled. -/
private theorem Δ_quadraticTwist_of_charZero [IsDomain R] [CharZero R] :
    (W.quadraticTwist t n).Δ = (t ^ 2 - 4 * n) ^ (2 * (2 * g + 1)) * W.Δ := by
  refine mul_left_cancel₀ (pow_ne_zero (4 * (g + 1)) (two_ne_zero (α := R))) ?_
  rw [two_pow_mul_Δ, weierstrassForm_quadraticTwist, formDiscr_C_mul, mul_left_comm,
    two_pow_mul_Δ, show 2 * (2 * g + 2) - 2 = 2 * (2 * g + 1) by omega]

/-- *The discriminant of the quadratic twist.* $`\Delta(W_{t,n}) = D^{2(2g+1)} \Delta(W)` with
$`D = t^2 - 4n`, in every characteristic. -/
@[simp]
theorem Δ_quadraticTwist :
    (W.quadraticTwist t n).Δ = (t ^ 2 - 4 * n) ^ (2 * (2 * g + 1)) * W.Δ := by
  -- Specialise from the universal model with indeterminate twisting parameters.
  let A := MvPolynomial (Fin 2) (MvPolynomial (Fin (2 * g + 3) ⊕ Fin (g + 2)) ℤ)
  let W₀ : Model A g := (universal g).map MvPolynomial.C
  let φ : A →+* R :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := ℤ) W.coeffs : _ →+* R) ![t, n]
  have hW : W₀.map φ = W := by
    rw [map_map, MvPolynomial.eval₂Hom_comp_C, map_universal]
  have ht : φ (MvPolynomial.X 0) = t := MvPolynomial.eval₂Hom_X' _ _ _
  have hn : φ (MvPolynomial.X 1) = n := MvPolynomial.eval₂Hom_X' _ _ _
  have h := congrArg φ (Δ_quadraticTwist_of_charZero W₀ (MvPolynomial.X 0) (MvPolynomial.X 1))
  rw [← map_Δ, map_quadraticTwist] at h
  simp only [map_mul, map_pow, map_sub, map_ofNat, ← map_Δ, hW, ht, hn] at h
  exact h

/-- *The quadratic twist is smooth* exactly when the discriminant $`t^2 - 4n` of the quadratic
algebra is a unit and the model is smooth. -/
theorem isSmooth_quadraticTwist_iff :
    (W.quadraticTwist t n).IsSmooth ↔ IsUnit (t ^ 2 - 4 * n) ∧ W.IsSmooth := by
  rw [isSmooth_iff, isSmooth_iff, Δ_quadraticTwist, IsUnit.mul_iff, isUnit_pow_iff (by omega)]

end Model

/-! ### Changes of coordinates -/

namespace CoordChange

variable {R : Type*} [CommRing R] {g : ℕ}

/-- The change of coordinates $`(M, e, t s)` obtained from $`\gamma = (M, e, s)` by scaling its
shear by {name}`t`. It moves the twist by $`(t, n)` of a model as {lean}`γ` moves the model
({forward}`Model.quadraticTwist_smul`). -/
noncomputable def quadraticTwist (γ : CoordChange R g) (t : R) : CoordChange R g :=
  ⟨γ.M, γ.e, C t * γ.t, (natDegree_C_mul_le _ _).trans γ.natDegree_t_le⟩

variable (γ : CoordChange R g) (t : R)

@[simp]
theorem quadraticTwist_M : (γ.quadraticTwist t).M = γ.M :=
  (rfl)

@[simp]
theorem quadraticTwist_e : (γ.quadraticTwist t).e = γ.e :=
  (rfl)

@[simp]
theorem quadraticTwist_t : (γ.quadraticTwist t).t = C t * γ.t :=
  (rfl)

/-- Scaling the shear by $`1` does nothing; this matches the trivial twist
{name}`Model.quadraticTwist_one_zero`. -/
@[simp]
theorem quadraticTwist_one : γ.quadraticTwist 1 = γ := by
  ext : 1 <;> simp

@[simp]
theorem one_quadraticTwist : (1 : CoordChange R g).quadraticTwist t = 1 := by
  ext : 1 <;> simp

/-- Twisting changes of coordinates is multiplicative: the change of coordinates moving twists
along a composite is the composite of the twisted ones. -/
@[simp]
theorem mul_quadraticTwist (δ : CoordChange R g) :
    (γ * δ).quadraticTwist t = γ.quadraticTwist t * δ.quadraticTwist t := by
  ext : 1
  · simp
  · simp
  · simp only [quadraticTwist_t, mul_t, quadraticTwist_e, quadraticTwist_M, C_mul_homogSubst]
    ring

@[simp]
theorem inv_quadraticTwist : γ⁻¹.quadraticTwist t = (γ.quadraticTwist t)⁻¹ := by
  ext : 1
  · simp
  · simp
  · simp only [quadraticTwist_t, inv_t, quadraticTwist_e, quadraticTwist_M, C_mul_homogSubst]
    ring

/-- Twisting a change of coordinates commutes with ring homomorphisms. -/
@[simp]
theorem map_quadraticTwist {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (γ.quadraticTwist t) = (map φ γ).quadraticTwist (φ t) := by
  ext : 1
  · simp
  · simp
  · simp [Polynomial.map_mul]

end CoordChange

namespace Model

variable {R : Type*} [CommRing R] {g : ℕ}

/-- *Twisting commutes with changes of coordinates.* The twist of $`\gamma \cdot W` by $`(t, n)` is
the twist of {lean}`W` moved by the change of coordinates {lean}`CoordChange.quadraticTwist γ t`,
which is $`(M, e, t s)` for $`\gamma = (M, e, s)`. Hence the twists of isomorphic models are
isomorphic. -/
theorem quadraticTwist_smul (γ : CoordChange R g) (W : Model R g) (t n : R) :
    (γ • W).quadraticTwist t n = γ.quadraticTwist t • W.quadraticTwist t n := by
  have hsq : (W.h ^ 2).homogSubst (2 * g + 2) γ.M = (W.h.homogSubst (g + 1) γ.M) ^ 2 := by
    rw [← mul_add_one 2 g, sq_homogSubst _ W.natDegree_h_le]
  ext : 1
  · simp only [quadraticTwist_f, quadraticTwist_h, CoordChange.smul_f, CoordChange.smul_h,
      CoordChange.quadraticTwist_M, CoordChange.quadraticTwist_e, CoordChange.quadraticTwist_t,
      sub_homogSubst, C_mul_homogSubst, hsq]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  · simp only [quadraticTwist_h, CoordChange.smul_h, CoordChange.quadraticTwist_M,
      CoordChange.quadraticTwist_e, CoordChange.quadraticTwist_t, C_mul_homogSubst]
    ring

/-- The change of coordinates $`(1, t - 2\theta, -\theta h)`, which substitutes
$`y = (t - 2\theta) y' - \theta h(x)`. When {lean}`θ` is a root of $`T^2 - tT + n` it carries the
quadratic twist $`W_{t,n}` back to {lean}`W`
({forward}`Model.quadraticTwistCoordChange_smul_quadraticTwist`); the change of coordinates for the
other root $`t - \theta` is its composite with the hyperelliptic involution
({forward}`Model.quadraticTwistCoordChange_sub`). -/
noncomputable def quadraticTwistCoordChange (W : Model R g) {t θ : R} (hu : IsUnit (t - 2 * θ)) :
    CoordChange R g :=
  ⟨1, hu.unit, -(C θ * W.h), by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans W.natDegree_h_le⟩

variable (W : Model R g) {t n θ : R} (hu : IsUnit (t - 2 * θ))

@[simp]
theorem quadraticTwistCoordChange_M : (W.quadraticTwistCoordChange hu).M = 1 :=
  (rfl)

@[simp]
theorem quadraticTwistCoordChange_e : (W.quadraticTwistCoordChange hu).e = hu.unit :=
  (rfl)

@[simp]
theorem quadraticTwistCoordChange_t : (W.quadraticTwistCoordChange hu).t = -(C θ * W.h) :=
  (rfl)

/-- *The quadratic twist is isomorphic to the model over the quadratic algebra.* If {lean}`θ` is a
root of $`T^2 - tT + n` and $`t - 2\theta` is a unit (so that $`D = t^2 - 4n = (t - 2\theta)^2` is a
unit), the substitution $`y = (t - 2\theta) y' - \theta h(x)` carries $`W_{t,n}` to {lean}`W`.
Applied to the base change of {lean}`W` to $`R[T] / (T^2 - tT + n)` with {lean}`θ` the class of
$`T`, this exhibits $`W_{t,n}` as a twist of {lean}`W`. -/
theorem quadraticTwistCoordChange_smul_quadraticTwist (hθ : θ ^ 2 - t * θ + n = 0) :
    W.quadraticTwistCoordChange hu • W.quadraticTwist t n = W := by
  have he : C ((hu.unit⁻¹ : Rˣ) : R) * (C t - 2 * C θ) = 1 := by
    rw [← C_ofNat, ← C_mul, ← C_sub, ← C_mul, hu.val_inv_mul, C_1]
  have hθ' : C θ ^ 2 - C t * C θ + C n = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using congrArg C hθ
  have hf := homogSubst_one _ (W.quadraticTwist t n).natDegree_f_le
  have hh := homogSubst_one _ (W.quadraticTwist t n).natDegree_h_le
  ext : 1
  · rw [CoordChange.smul_f, quadraticTwistCoordChange_M, Units.val_one, hf, hh]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, quadraticTwist_f,
      quadraticTwist_h, map_sub, map_mul, map_pow, map_ofNat]
    -- `(t - 2θ)² = t² - 4n` modulo `θ² - tθ + n`, so the twist is undone by `(t - 2θ)⁻²`.
    linear_combination (C ((hu.unit⁻¹ : Rˣ) : R) * (C t - 2 * C θ) + 1) * W.f * he -
      C ((hu.unit⁻¹ : Rˣ) : R) ^ 2 * (4 * W.f + W.h ^ 2) * hθ'
  · rw [CoordChange.smul_h, quadraticTwistCoordChange_M, Units.val_one, hh]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, quadraticTwist_h]
    linear_combination W.h * he

/-- *The two roots differ by the hyperelliptic involution.* The change of coordinates for the
conjugate root $`t - \theta` is that for {lean}`θ` followed by the involution
$`(x, y) \mapsto (x, -y - h(x))`. Together with {forward}`Model.map_quadraticTwistCoordChange`, this
is the cocycle identity: an automorphism $`\sigma` of the coefficients fixing {lean}`W`, {lean}`t`
and $`n` and sending {lean}`θ` to $`t - \theta` conjugates the isomorphism $`W_{t,n} \cong W` into
its composite with the involution. -/
theorem quadraticTwistCoordChange_sub :
    W.quadraticTwistCoordChange (t := t) (θ := t - θ) (by convert hu.neg using 1; ring) =
      W.involution * W.quadraticTwistCoordChange hu := by
  ext : 1
  · simp
  · ext
    simp only [quadraticTwistCoordChange_e, CoordChange.mul_e, involution_e, Units.val_mul,
      Units.val_neg, Units.val_one, IsUnit.unit_spec]
    ring
  · rw [CoordChange.mul_t, involution_M, Units.val_one,
      homogSubst_one _ (W.quadraticTwistCoordChange hu).natDegree_t_le]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, involution_t,
      IsUnit.unit_spec, map_sub, map_mul, map_ofNat]
    ring

/-- The change of coordinates {name}`quadraticTwistCoordChange` commutes with ring homomorphisms. -/
@[simp]
theorem map_quadraticTwistCoordChange {S : Type*} [CommRing S] (φ : R →+* S) :
    CoordChange.map φ (W.quadraticTwistCoordChange hu) =
      (W.map φ).quadraticTwistCoordChange (t := φ t) (θ := φ θ)
        (by simpa [map_ofNat] using hu.map φ) := by
  ext : 1
  · simp
  · ext
    simp [map_ofNat]
  · simp [Polynomial.map_mul]

end Model

/-! ### Genus one -/

namespace Model

variable {R : Type*} [CommRing R]

/-- *The quadratic twist of a Weierstrass curve as a genus-one model.* When $`D = t^2 - 4n` is a
unit, the model of {lean}`WeierstrassCurve.quadraticTwistOf E t n` is the quadratic twist of the
model of {lean}`E`, moved by the rescaling {name}`CoordChange.rescale`
$`D = \left(\begin{pmatrix} 1 & 0 \\ 0 & D \end{pmatrix}, D, 0\right)`, that is $`x = x' / D`,
$`y = y' / D`. -/
theorem ofWeierstrass_quadraticTwistOf (E : WeierstrassCurve R) (t n : R)
    (hD : IsUnit (t ^ 2 - 4 * n)) :
    ofWeierstrass (E.quadraticTwistOf t n) =
      CoordChange.rescale (g := 1) hD.unit • (ofWeierstrass E).quadraticTwist t n := by
  have hu : (hD.unit : R) = t ^ 2 - 4 * n := hD.unit_spec
  generalize hD.unit = u at hu ⊢
  -- Write `x` as `u (u⁻¹ x)`: both sides then become polynomials in `u` and `u⁻¹ x`.
  have hX : (X : R[X]) = C (u : R) * (C ((u⁻¹ : Rˣ) : R) * X) := by
    rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  ext : 1
  · rw [CoordChange.rescale_smul_f]
    simp only [quadraticTwist_f, ofWeierstrass_f, ofWeierstrass_h,
      WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.a₄_quadraticTwistOf,
      WeierstrassCurve.a₆_quadraticTwistOf, ← hu]
    conv_lhs => rw [hX]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_sub, map_mul,
      map_pow, map_ofNat]
    ring
  · rw [CoordChange.rescale_smul_h]
    simp only [quadraticTwist_h, ofWeierstrass_h, WeierstrassCurve.a₁_quadraticTwistOf,
      WeierstrassCurve.a₃_quadraticTwistOf, ← hu]
    conv_lhs => rw [hX]
    simp only [add_comp, mul_comp, C_comp, X_comp, map_mul]
    ring

end Model

/-! ### Examples -/

section Examples

open Model

/-- In characteristic `2`, the Artin–Schreier twist of `y² + y = x⁵` by `(t, n) = (1, 1)` is
`y² + y = x⁵ + 1`, with `D = 1`. -/
example : (⟨X ^ 5, 1, by compute_degree!, by simp⟩ : Model (ZMod 2) 2).quadraticTwist 1 1 =
    ⟨X ^ 5 + 1, 1, by compute_degree!, by simp⟩ := by
  ext : 1
  · have h4 : (4 : ZMod 2) = 0 := by decide
    simp [h4, CharTwo.sub_eq_add]
  · simp

/-- At `D = 0`, for instance `(t, n) = (2, 1)`, the twist has discriminant `0` in every genus. -/
example {R : Type*} [CommRing R] {g : ℕ} (W : Model R g) : (W.quadraticTwist 2 1).Δ = 0 := by
  norm_num [Δ_quadraticTwist]

end Examples

end TauCeti.HyperellipticCurve
