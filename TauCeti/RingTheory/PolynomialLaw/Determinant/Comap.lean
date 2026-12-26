/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.RingTheory.TensorProduct.Maps

set_option doc.verso true

/-!
# Restriction of determinants and character twists

For an $`A`-algebra map $`\varphi : R' \to R` and a $`d`-dimensional determinant $`D` on $`R`,
the composite of the law of $`D` with the degree-one law of $`\varphi` is a $`d`-dimensional
determinant on $`R'`, the _restriction_ {forward}`TauCeti.Determinant.comap` of $`D` along
$`\varphi`, with value $`D(\varphi(x))` at $`x`. For a monoid map $`f : H \to G`, restriction
along $`A[H] \to A[G]` is the restriction of a determinant on $`G` to $`H`.

For a character $`\theta : G \to A^\times`, restriction along the algebra automorphism
$`g \mapsto \theta(g) g` of $`A[G]` ({name}`MonoidAlgebra.charTwist`) is the twist
$`D \otimes \theta`. Its characteristic coefficients at $`g` are $`\Lambda_i(g) \theta(g)^i`, its
value at $`g` is $`\theta(g)^d D(g)`, and its characteristic polynomial at $`g` is
$`\sum_i (-1)^i \theta(g)^i \Lambda_i(g) X^{d - i}`.

## Main declarations

* {forward}`TauCeti.Determinant.comap`: restriction of a determinant along an algebra map, with
  {forward (full := TauCeti.Determinant.comap_apply)}`comap_apply`,
  {forward (full := TauCeti.Determinant.comap_id)}`comap_id`,
  {forward (full := TauCeti.Determinant.comap_comp)}`comap_comp`, and invariance of the
  characteristic coefficients, trace and characteristic polynomial
  ({forward (full := TauCeti.Determinant.charCoeff_comap)}`charCoeff_comap`,
  {forward (full := TauCeti.Determinant.trace_comap)}`trace_comap`,
  {forward (full := TauCeti.Determinant.charpoly_comap)}`charpoly_comap`).
* {forward}`TauCeti.Determinant.algHomDet_comap`, {forward}`TauCeti.Determinant.algHomPow_comap`:
  restriction of $`\det \circ \rho` along $`\varphi` is $`\det \circ (\rho \circ \varphi)`, and
  likewise for powers of algebra maps.
* {forward}`TauCeti.Determinant.comap_mapDomainAlgHom_apply_of`: restriction along
  $`A[H] \to A[G]` computes $`D` on the images of elements of $`H`.
* {forward}`TauCeti.Determinant.twist`: the twist $`D \otimes \theta`, with
  {forward (full := TauCeti.Determinant.twist_apply)}`twist_apply`,
  {forward (full := TauCeti.Determinant.charCoeff_twist)}`charCoeff_twist`,
  {forward (full := TauCeti.Determinant.trace_twist)}`trace_twist` and
  {forward (full := TauCeti.Determinant.charpoly_twist)}`charpoly_twist` at a general element,
  and {forward (full := TauCeti.Determinant.charCoeff_twist_of)}`charCoeff_twist_of`,
  {forward (full := TauCeti.Determinant.twist_apply_of)}`twist_apply_of` and
  {forward (full := TauCeti.Determinant.charpoly_twist_of)}`charpoly_twist_of` at elements of
  $`G`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.5](https://arxiv.org/abs/0809.0415)
* [P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, _Potential automorphy over CM fields_, Ann. of Math. 197 (2023),
  §2.2.20–24, pp. 932–934](https://www.math.uchicago.edu/~fcale/papers/Ramanujan.pdf), for the
  twist by a character and its characteristic polynomial
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial

namespace TauCeti

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {R' : Type*} [Semiring R'] [Algebra A R'] {R'' : Type*} [Semiring R''] [Algebra A R'']
  {d : ℕ} (D : Determinant A R d)

/-- The restriction $`D \circ \varphi` of a determinant along an algebra map {lean}`φ : R' →ₐ[A] R`:
the composite of the law of {lean}`D` with the degree-one law of {lean}`φ`, a determinant of the
same dimension. -/
def comap (φ : R' →ₐ[A] R) : Determinant A R' d where
  toLaw := D.toLaw.comp φ.toLinearMap.toPolynomialLaw
  isHomogeneousOfDegree := by
    simpa using D.isHomogeneousOfDegree.comp φ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative := D.isMultiplicative.comp φ.isMultiplicative_toPolynomialLaw

theorem toLaw_comap (φ : R' →ₐ[A] R) :
    (D.comap φ).toLaw = D.toLaw.comp φ.toLinearMap.toPolynomialLaw :=
  (rfl)

/-- After scalar extension to {lean}`S`, the law of {lean}`D.comap φ` is the law of {lean}`D`
composed with {lean}`φ` extended to {lean}`S`. -/
@[simp]
theorem comap_toFun (φ : R' →ₐ[A] R) (S : Type*) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R') :
    (D.comap φ).toLaw.toFun S x =
      D.toLaw.toFun S (Algebra.TensorProduct.map (AlgHom.id A S) φ x) := by
  rw [toLaw_comap, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply]

/-- The {name}`PolynomialLaw.toFun'` form of {name}`comap_toFun`, for {lean}`S` in the universe of
{lean}`A`: the law of {lean}`D.comap φ` at {lean}`S` is the law of {lean}`D` at {lean}`S` composed
with {lean}`φ` extended to {lean}`S`. -/
@[simp]
theorem comap_toFun' (φ : R' →ₐ[A] R) (S : Type u) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R') :
    (D.comap φ).toLaw.toFun' S x =
      D.toLaw.toFun' S (Algebra.TensorProduct.map (AlgHom.id A S) φ x) := by
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun, comap_toFun]

/-- The value of the restriction {lean}`D.comap φ` at {lean}`x` is {lean}`D (φ x)`. -/
@[simp]
theorem comap_apply (φ : R' →ₐ[A] R) (x : R') : D.comap φ x = D (φ x) := by
  rw [apply_eq_lid_toFun, comap_toFun, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    ← apply_eq_lid_toFun]

/-- Restriction along the identity is the identity. -/
@[simp]
theorem comap_id : D.comap (AlgHom.id A R) = D := by
  ext S _ _ x
  rw [comap_toFun', Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- Restriction along $`\psi \circ \varphi` is restriction along {lean}`ψ`, then along {lean}`φ`. -/
theorem comap_comp (ψ : R' →ₐ[A] R) (φ : R'' →ₐ[A] R') :
    D.comap (ψ.comp φ) = (D.comap ψ).comap φ := by
  ext S _ _ x
  simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]

/-- The characteristic coefficients of a restriction:
$`\Lambda_i(D \circ \varphi, x) = \Lambda_i(D, \varphi x)`. -/
@[simp]
theorem charCoeff_comap (φ : R' →ₐ[A] R) (i : ℕ) (x : R') :
    (D.comap φ).charCoeff i x = D.charCoeff i (φ x) := by
  rcases lt_or_ge d i with hi | hi
  · rw [charCoeff_eq_zero _ hi, charCoeff_eq_zero _ hi]
  rw [← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi,
    ← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi, comap_toFun]
  simp

/-- The trace of a restriction is the trace composed with {lean}`φ`. -/
@[simp]
theorem trace_comap (φ : R' →ₐ[A] R) (x : R') : (D.comap φ).trace x = D.trace (φ x) := by
  rw [trace_apply, trace_apply, charCoeff_comap]

/-- Restriction of {lean}`algHomPow ψ d` along {lean}`φ` is
$`\operatorname{algHomPow}(\psi \circ \varphi, d)`. -/
@[simp]
theorem algHomPow_comap (ψ : R →ₐ[A] A) (φ : R' →ₐ[A] R) :
    (algHomPow ψ d).comap φ = algHomPow (ψ.comp φ) d := by
  ext S _ _ x
  simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]

/-- Restriction along $`A[H] \to A[G]` for a monoid map {lean}`f : H →* G` computes {lean}`D` at the
image of $`h \in H`: it is the restriction of a determinant on {lean}`G` to {lean}`H`. -/
theorem comap_mapDomainAlgHom_apply_of {G H : Type*} [Monoid G] [Monoid H]
    (D : Determinant A (MonoidAlgebra A G) d) (f : H →* G) (h : H) :
    D.comap (MonoidAlgebra.mapDomainAlgHom A A f) (MonoidAlgebra.of A H h) =
      D (MonoidAlgebra.of A G (f h)) := by
  simp

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
  {R' : Type*} [Semiring R'] [Algebra A R'] {d : ℕ} (D : Determinant A R d)

/-- The characteristic polynomial of a restriction:
$`\chi(D \circ \varphi, x) = \chi(D, \varphi x)`. -/
@[simp]
theorem charpoly_comap (φ : R' →ₐ[A] R) (x : R') : (D.comap φ).charpoly x = D.charpoly (φ x) := by
  simp [charpoly_eq_sum]

/-- Restriction of $`\det \circ \rho` along {lean}`φ` is $`\det \circ (\rho \circ \varphi)`. -/
@[simp]
theorem algHomDet_comap {n : Type*} [Fintype n] [DecidableEq n] (ρ : R →ₐ[A] Matrix n n A)
    (φ : R' →ₐ[A] R) : (algHomDet ρ).comap φ = algHomDet (ρ.comp φ) := by
  ext S _ _ x
  simp [toLaw_comap, toLaw_algHomDet, LinearMap.toPolynomialLaw_comp, PolynomialLaw.comp_assoc]

end CommRing

section Twist

variable {A : Type u} [CommSemiring A] {G : Type*} [Monoid G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The twist $`D \otimes \theta` of a determinant on {lean}`G` by a character {lean}`θ : G →* Aˣ`:
the restriction of {lean}`D` along $`g \mapsto \theta(g) g` (ACC §2.2.20–24). -/
def twist (θ : G →* Aˣ) : Determinant A (MonoidAlgebra A G) d :=
  D.comap (MonoidAlgebra.charTwist θ : MonoidAlgebra A G →ₐ[A] MonoidAlgebra A G)

theorem twist_eq_comap (θ : G →* Aˣ) :
    D.twist θ = D.comap (MonoidAlgebra.charTwist θ : MonoidAlgebra A G →ₐ[A] MonoidAlgebra A G) :=
  (rfl)

/-- The value of the twist at {lean}`x` is the value of {lean}`D` at the twisted element. -/
@[simp]
theorem twist_apply (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    D.twist θ x = D (MonoidAlgebra.charTwist θ x) := by
  rw [twist, comap_apply, AlgEquiv.coe_toAlgHom]

/-- The characteristic coefficients of the twist at {lean}`x` are those of {lean}`D` at the twisted
element. -/
@[simp]
theorem charCoeff_twist (θ : G →* Aˣ) (i : ℕ) (x : MonoidAlgebra A G) :
    (D.twist θ).charCoeff i x = D.charCoeff i (MonoidAlgebra.charTwist θ x) := by
  rw [twist, charCoeff_comap, AlgEquiv.coe_toAlgHom]

/-- The trace of the twist at {lean}`x` is the trace of {lean}`D` at the twisted element. -/
@[simp]
theorem trace_twist (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    (D.twist θ).trace x = D.trace (MonoidAlgebra.charTwist θ x) := by
  rw [trace_apply, trace_apply, charCoeff_twist]

/-- The characteristic coefficients of the twist at $`g \in G`:
$`\Lambda_i(D \otimes \theta, g) = \theta(g)^i \Lambda_i(D, g)`. -/
theorem charCoeff_twist_of (θ : G →* Aˣ) (i : ℕ) (g : G) :
    (D.twist θ).charCoeff i (MonoidAlgebra.of A G g) =
      (θ g : A) ^ i * D.charCoeff i (MonoidAlgebra.of A G g) := by
  rw [charCoeff_twist, MonoidAlgebra.charTwist_of, charCoeff_smul]

/-- The value of the twist at $`g \in G` is $`\theta(g)^d D(g)`: the determinant character changes
by $`\theta^d`. -/
theorem twist_apply_of (θ : G →* Aˣ) (g : G) :
    D.twist θ (MonoidAlgebra.of A G g) = (θ g : A) ^ d * D (MonoidAlgebra.of A G g) := by
  rw [twist_apply, MonoidAlgebra.charTwist_of, map_smul]

/-- Twisting by the trivial character does nothing. -/
@[simp]
theorem twist_one : D.twist 1 = D := by
  rw [twist, MonoidAlgebra.charTwist_one, AlgEquiv.refl_toAlgHom, comap_id]

/-- Twisting by {lean}`ψ` and then by {lean}`θ` is twisting by $`\theta\psi`. -/
@[simp]
theorem twist_twist (θ ψ : G →* Aˣ) : (D.twist ψ).twist θ = D.twist (θ * ψ) := by
  rw [twist, twist, twist, ← comap_comp]
  exact congrArg D.comap <| AlgHom.ext fun x ↦ by simp [mul_comm θ ψ]

end Twist

section TwistCharpoly

variable {A : Type u} [CommRing A] {G : Type*} [Monoid G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The characteristic polynomial of the twist at {lean}`x` is that of {lean}`D` at the twisted
element. -/
@[simp]
theorem charpoly_twist (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    (D.twist θ).charpoly x = D.charpoly (MonoidAlgebra.charTwist θ x) := by
  rw [twist, charpoly_comap, AlgEquiv.coe_toAlgHom]

/-- The characteristic polynomial of the twist at $`g \in G`:
$`\chi(D \otimes \theta, g) = \sum_i (-1)^i \theta(g)^i \Lambda_i(g) X^{d - i}` (ACC §2.2.20–24). -/
theorem charpoly_twist_of (θ : G →* Aˣ) (g : G) :
    (D.twist θ).charpoly (MonoidAlgebra.of A G g) =
      ∑ i ∈ Finset.range (d + 1),
        C ((-1) ^ i * (θ g : A) ^ i * D.charCoeff i (MonoidAlgebra.of A G g)) * X ^ (d - i) := by
  rw [charpoly_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [charCoeff_twist_of, mul_assoc]

end TwistCharpoly

end Determinant

end TauCeti
