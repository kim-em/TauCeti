/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial exponentials and logarithms commute with base change

Let $`H` be a commutative bialgebra over $`R`, the coordinate ring of an affine monoid $`G`, and let
$`S` be a commutative $`R`-algebra. A tangent vector $`d` of $`G` at the identity extends
$`S`-linearly to a tangent vector of the base change
$`G_S = \operatorname{Spec} (S \otimes_{R} H)`, which sends $`s \otimes h` to $`s \cdot d(h)`: the
image under {name}`TauCeti.tangentBaseChangeLieEquiv` of $`d` with values pushed along
{name}`Algebra.ofId` by {name}`Derivation.mapValue`.

The left-invariant vector field of the extended tangent vector is the scalar extension
{name}`Derivation.baseChange`, $`s \otimes h \mapsto s \otimes D h`, of the left-invariant vector
field $`D` of $`d`
({name}`TauCeti.Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue`). Hence, by
{name}`Derivation.exists_iterate_baseChange_eq_zero_iff`, local nilpotence of $`D` passes to the
base change, and it is reflected whenever $`h \mapsto 1 \otimes h` is injective, in particular along
every extension of fields. When $`D` is locally nilpotent and $`H` is a $`\mathbb{Q}`-algebra, the
polynomial exponential curve of the extended tangent vector is the base change of the exponential
curve of $`d`: its coordinate map sends $`s \otimes h` to $`s` times the image of the polynomial
$`\exp(t(d), h)`, and its points in an $`S`-algebra are the base changes of the points of the
exponential curve of $`d`.

A tangent vector $`d` of $`G` with values in a commutative $`R`-algebra $`A` extends in the same way
to a tangent vector of $`G_A`. For a homomorphism $`\varphi : A \to B` of $`R`-algebras the
exponentials of the extensions of $`d` and of $`\varphi \circ d`, when defined, correspond under
$`\varphi`: the exponential is natural in the value algebra.

For an affine group whose coordinate ring $`H` is a $`\mathbb{Q}`-algebra the exponential has an
inverse, the logarithm {name}`TauCeti.HopfAlgebra.logPoint` of a locally unipotent point, and it
commutes with base change as well: when $`S \otimes_{R} H` is a $`\mathbb{Q}`-algebra too, the
logarithm of the base change {name}`TauCeti.AlgHom.pointsBaseChange` to $`S` of a locally
unipotent point $`g` is the $`S`-linear extension of the logarithm of $`g`. Indeed the exponential
of that extension is the base change of $`\exp(\log g) = g`, and the logarithm inverts the
exponential. In particular the logarithm of a locally unipotent rational point of a group over a
field $`k` of characteristic zero does not change when the point is read in an extension of $`k`.

## Main declarations

* {forward}`TauCeti.Bialgebra.expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul`: the
  coordinate map of the exponential curve of the extended tangent vector.
* {forward}`TauCeti.Bialgebra.expPointAt_tangentBaseChangeLieEquiv_mapValue`: the exponential curve
  of the extended tangent vector is the base change of the exponential curve, in every $`S`-algebra.
* {forward}`TauCeti.Bialgebra.toConv_expPoint_tangentBaseChangeLieEquiv_mapValue`: the exponential
  of the extended tangent vector is the base change of the exponential point.
* {forward}`AlgHom.expPoint_tangentBaseChangeLieEquiv_mapValue_map`: the exponential of an extended
  coefficient-valued tangent vector is natural in the coefficient algebra.
* {forward}`WithConv.logPoint_pointsBaseChange`: the logarithm of the base change of a locally
  unipotent point is the extension of the logarithm of the point.
* {forward}`WithConv.algEquivSelf_logPoint_pointsBaseChange_tmul`: its value on $`s \otimes h`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapters 10 and 14.
* G. Freudenburg, _Algebraic Theory of Locally Nilpotent Derivations_, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
-/

public section

open TensorProduct Polynomial

namespace TauCeti.Bialgebra

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [_root_.Bialgebra R H]

section Exponential

variable [Algebra ℚ H] [Algebra ℚ (S ⊗[R] H)]
variable (d : Derivation R H (CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)
  (hdS : ∀ x : S ⊗[R] H, ∃ n, (leftInvariantDerivation
    (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)))^[n] x = 0)

/-- *The polynomial exponential curve commutes with base change*: the coordinate map of the
exponential curve of the {lean}`S`-linear extension of {lean}`d` sends $`s \otimes h` to {lean}`s`
times the image in $`S[X]` of the polynomial $`\exp(t(d), h)`. -/
theorem expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul (s : S) (h : H) :
    expPointPolynomial (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS
        (s ⊗ₜ[R] h) =
      C s * (expPointPolynomial d hd h).map (algebraMap R S) := by
  ext n
  -- Rational scalars pass through `s ⊗ₜ ·`, whichever `ℚ`-algebra structure `S ⊗[R] H` carries.
  have hsmul : (n.factorial : ℚ)⁻¹ • s ⊗ₜ[R] (leftInvariantDerivation d)^[n] h =
      s ⊗ₜ[R] ((n.factorial : ℚ)⁻¹ • (leftInvariantDerivation d)^[n] h) :=
    (map_rat_smul (TensorProduct.mk R S H s) _ _).symm
  rw [coeff_expPointPolynomial, leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue,
    Derivation.iterate_baseChange_tmul, hsmul]
  simp [coeff_expPointPolynomial, Algebra.smul_def, mul_comm]

/-- *The exponential curve of a base-changed tangent vector is the base change of the exponential
curve*, at every parameter {lean}`t` in every commutative {lean}`S`-algebra {lean}`B`: the point
$`\exp(t(d_S))` of $`S \otimes_{R} H` is the point $`s \otimes h \mapsto s \cdot \exp(t d)(h)`. -/
theorem expPointAt_tangentBaseChangeLieEquiv_mapValue {B : Type*} [CommRing B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] (t : B) :
    expPointAt (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS t =
      AlgHom.baseChangePointsMulEquiv (expPointAt d hd t) := by
  rw [← MulEquiv.symm_apply_eq]
  apply WithConv.ext
  ext h
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, expPointAt_apply, expPointAt_apply,
    expPointPolynomial_tangentBaseChangeLieEquiv_mapValue_tmul d hd hdS, C_1, one_mul,
    aeval_map_algebraMap]

/-- *The exponential point commutes with base change*: the exponential of the {lean}`S`-linear
extension of {lean}`d` is the base change $`s \otimes h \mapsto s \cdot \exp(d)(h)` of the
exponential point of {lean}`d`. -/
theorem toConv_expPoint_tangentBaseChangeLieEquiv_mapValue :
    WithConv.toConv
        (expPoint (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS) =
      AlgHom.pointsBaseChange S (WithConv.toConv (expPoint d hd)) := by
  rw [← expPointAt_one, ← expPointAt_one,
    expPointAt_tangentBaseChangeLieEquiv_mapValue d hd hdS (1 : S)]
  -- `AlgHom.mapValue_apply` would unfold the change of values before `mapValue_expPointAt` fires.
  simp [AlgHom.pointsBaseChange_def, mapValue_expPointAt, -AlgHom.mapValue_apply]

/-- The exponential of a base-changed tangent vector sends $`s \otimes h` to $`s \cdot \exp(d, h)`.
-/
theorem expPoint_tangentBaseChangeLieEquiv_mapValue_tmul (s : S) (h : H) :
    expPoint (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS
        (s ⊗ₜ[R] h) =
      s * algebraMap R S (expPoint d hd h) := by
  rw [← AlgHom.pointsBaseChange_apply_tmul (K := S) (WithConv.toConv (expPoint d hd)) s h,
    ← toConv_expPoint_tangentBaseChangeLieEquiv_mapValue d hd hdS]

/-- The exponential one-parameter subgroup of a base-changed tangent vector is the exponential
one-parameter subgroup of the tangent vector followed by base change of points, on every
commutative {lean}`S`-algebra. -/
theorem expPointHom_tangentBaseChangeLieEquiv_mapValue (B : Type*) [CommRing B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] :
    expPointHom (tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) d)) hdS B =
      (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := B)).toMonoidHom.comp
        (expPointHom d hd B) := by
  ext t
  simp [expPointHom_apply, expPointAt_tangentBaseChangeLieEquiv_mapValue d hd hdS]

end Exponential

section ValueAlgebra

variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [Algebra ℚ (A ⊗[R] H)] [Algebra ℚ (B ⊗[R] H)]

/-- *The exponential is natural in the value algebra.* Let {lean}`φ : A →ₐ[R] B` be a homomorphism
of commutative {lean}`R`-algebras and {lean}`d` an {lean}`A`-valued tangent vector of {lean}`H`,
with extension to a tangent vector of $`A \otimes_{R} H` over {lean}`A`. The exponential of the
extension of $`\varphi \circ d` to $`B \otimes_{R} H`, at the image of {lean}`x` under
$`\varphi \otimes id`, is the image under {lean}`φ` of the exponential of the extension of {lean}`d`
at {lean}`x`. Local nilpotence of the invariant vector field of $`\varphi \circ d` follows from that
of {lean}`d`. -/
theorem _root_.AlgHom.expPoint_tangentBaseChangeLieEquiv_mapValue_map (φ : A →ₐ[R] B)
    (d : Derivation R H (CounitAlgebra R H A))
    (hd : ∀ x : A ⊗[R] H, ∃ n,
      (leftInvariantDerivation (tangentBaseChangeLieEquiv d))^[n] x = 0) (x : A ⊗[R] H) :
    expPoint (tangentBaseChangeLieEquiv (Derivation.mapValue φ d))
        (φ.exists_iterate_leftInvariantDerivation_mapValue_eq_zero hd)
        (Algebra.TensorProduct.map φ (AlgHom.id R H) x) =
      φ (expPoint (tangentBaseChangeLieEquiv d) hd x) := by
  rw [expPoint_apply, expPoint_apply, ← Derivation.map_taylorExp _ hd _
    (φ.exists_iterate_leftInvariantDerivation_mapValue_eq_zero hd)
    (Algebra.TensorProduct.map φ (AlgHom.id R H))
    (φ.map_leftInvariantDerivation_tangentBaseChangeLieEquiv d)]
  -- The counits of `A ⊗[R] H` and `B ⊗[R] H` are intertwined by `φ ⊗ id` and `φ`.
  generalize (leftInvariantDerivation (tangentBaseChangeLieEquiv d)).taylorExp hd x = y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a h => simp

end ValueAlgebra

end TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra WithConv

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [_root_.HopfAlgebra R H] [Algebra ℚ H] [Algebra ℚ (S ⊗[R] H)]
variable (g : WithConv (H →ₐ[R] R))
  (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)
  (hgS : ∀ z : S ⊗[R] H, ∃ n : ℕ,
    (((rightTranslationAlgHom (AlgHom.pointsBaseChange S g)).toLinearMap - 1) ^ n) z = 0)

/-- *The logarithm commutes with base change*: the logarithm of the base change of a locally
unipotent point {lean}`g` is the {lean}`S`-linear extension of the logarithm of {lean}`g`. -/
theorem _root_.WithConv.logPoint_pointsBaseChange :
    logPoint (AlgHom.pointsBaseChange S g) hgS =
      tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) (logPoint g hg)) := by
  have hd := exists_iterate_leftInvariantDerivation_logPoint_eq_zero g hg
  have hdS : ∀ z : S ⊗[R] H, ∃ n, (leftInvariantDerivation (tangentBaseChangeLieEquiv
      (Derivation.mapValue (Algebra.ofId R S) (logPoint g hg))))^[n] z = 0 := by
    rw [leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue]
    exact Derivation.exists_iterate_baseChange_eq_zero hd
  -- Both tangent vectors exponentiate to the base change of `exp (log g) = g`, and the
  -- exponential is injective.
  have h : expPointEquiv ⟨logPoint (AlgHom.pointsBaseChange S g) hgS,
        exists_iterate_leftInvariantDerivation_logPoint_eq_zero _ hgS⟩ =
      expPointEquiv ⟨tangentBaseChangeLieEquiv
        (Derivation.mapValue (Algebra.ofId R S) (logPoint g hg)), hdS⟩ :=
    Subtype.ext <| by
      rw [coe_expPointEquiv_apply, coe_expPointEquiv_apply, expPoint_logPoint, toConv_ofConv,
        toConv_expPoint_tangentBaseChangeLieEquiv_mapValue _ hd hdS, expPoint_logPoint g hg hd,
        toConv_ofConv]
  exact congrArg Subtype.val (expPointEquiv.injective h)

/-- The logarithm of the base change of a locally unipotent point {lean}`g` sends $`s \otimes h` to
$`s \cdot \log(g, h)`. -/
theorem _root_.WithConv.algEquivSelf_logPoint_pointsBaseChange_tmul (s : S) (h : H) :
    CounitAlgebra.algEquivSelf S (S ⊗[R] H) S
        (logPoint (AlgHom.pointsBaseChange S g) hgS (s ⊗ₜ[R] h)) =
      s * algebraMap R S (CounitAlgebra.algEquivSelf R H R (logPoint g hg h)) := by
  rw [g.logPoint_pointsBaseChange hg hgS, tangentBaseChangeLieEquiv_tmul,
    AlgEquiv.apply_symm_apply, Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map,
    Algebra.ofId_apply]

end TauCeti.HopfAlgebra
