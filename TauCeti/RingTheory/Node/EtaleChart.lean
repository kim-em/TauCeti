/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import TauCeti.RingTheory.Node.Basic
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.Spectrum.Prime.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale charts of a node from a split quadratic equation

Let $`W` be a smooth $`A`-algebra with étale coordinates $`p, q`, that is, elements whose
differentials $`dp, dq` form a basis of $`\Omega_{W/A}`, and let $`P` be a prime of $`W` on the
section $`p = q = 0`. Consider the zero locus in $`\operatorname{Spec} W` of

$`f = a p^2 + b p q + c q^2 - h`, with $`a, b, c \in W` and $`h \in A`,

where the quadratic form $`a p^2 + b p q + c q^2` is nondegenerate at $`P` (its discriminant
$`b^2 - 4ac` does not vanish in $`\kappa(P)`) and split at $`P` (it is a product of two linear forms
over $`\kappa(P)`). Near a split node, the equation of a nodal curve inside a smooth relative
surface takes this shape once it is normalized to second order; producing that normalization is not
done here. This file shows that, étale locally around $`P` and without changing the residue field,
the quadratic form becomes $`s t` in new étale coordinates $`s, t` vanishing at $`P`. Consequently
the zero locus of $`f` is étale over the node chart $`A[u, v] / (uv - h)`. No hypothesis relates
$`h` to $`P`, so $`P` need not lie on this zero locus; when
$`\operatorname{algebraMap}(A, W, h) \in P` it does, and then the point $`P'` above $`P` maps into
the section $`u = v = 0` of the node chart.

The proof is algebraic. Let $`\rho` be a root of $`X^2 + bX + ac` with $`2\rho + b` and $`\rho + b`
invertible; adjoining it to $`W` is a standard étale extension $`W_1`, and a residue root of
$`X^2 + bX + ac` at $`P` lifts it to a point of $`W_1` above $`P` with the same residue field.
Writing $`u = \rho + b`, one has $`u^2 + ac = bu`, hence

$`(u p + c q) (a p + u q) = u (a p^2 + b p q + c q^2)`,

so $`s = u p + c q` and $`t = u^{-1} (a p + u q)` satisfy $`s t = a p^2 + b p q + c q^2`. Their
differentials are $`ds = u dp + c dq` and $`dt = u^{-1} a dp + dq` modulo $`p` and $`q`, with
determinant $`(u^2 - ac) / u = 2\rho + b`, a unit. Inverting the determinant of $`ds, dt` in the
basis $`dp, dq` makes $`ds, dt` a basis, so $`A[X, Y] \to W'` given by $`X \mapsto s` and
$`Y \mapsto t` is étale by the Jacobian criterion {name}`TauCeti.etale_aeval_of_basis`. The node
chart is its base change along $`A[X, Y] \to A[X, Y] / (XY - h)`
({forward}`TauCeti.NodeAlgebra.etale_lift_of_etale_aeval`).

## Main results

* {forward}`Module.Basis.exists_etale_mul_eq_quadratic_of_point`: the factorization at a
  field-valued point, allowing the value field to extend the residue field.
* {forward}`Module.Basis.exists_etale_mul_eq_quadratic`: after an étale extension preserving the
  residue field at $`P`, the quadratic form is a product $`s t` of étale coordinates vanishing at
  $`P`.
* {forward}`TauCeti.NodeAlgebra.etale_lift_of_etale_aeval`: if $`A[X, Y] \to T` given by
  $`X \mapsto s` and $`Y \mapsto t` is étale, then so is the map
  $`A[u, v] / (uv - h) \to T / (st - h)` given by $`u \mapsto s` and $`v \mapsto t`.
* {forward}`Module.Basis.exists_etale_nodeAlgebra_hom_of_point`: the node chart at a field-valued
  point, retaining the equation of the original hypersurface.
* {forward}`Module.Basis.exists_etale_nodeAlgebra_hom`: étale locally around $`P`, the zero locus of
  $`a p^2 + b p q + c q^2 - h` is étale over the node chart $`A[u, v] / (uv - h)`, by a map sending
  $`u, v` to elements $`s, t` of the prime $`P'` above $`P`.

## References

* [Stacks Project, Section 53.20, Tag 0C58](https://stacks.math.columbia.edu/tag/0C58): families
  of nodal curves and their étale local structure.
* [Stacks Project, Example 55.14.1, Tag 0CDC](https://stacks.math.columbia.edu/tag/0CDC): the
  local model $`uv = \pi^n` of a node over a discrete valuation ring.
-/

public section

noncomputable section

open KaehlerDifferential MvPolynomial

namespace TauCeti

universe u v w

namespace NodeAlgebra

variable {R : Type u} [CommRing R] (a : R)

/-- In $`T / (xy - a)`, the images of {lean}`x` and {lean}`y` satisfy the nodal equation. -/
theorem quotient_mk_mul_mk {T : Type*} [CommRing T] [Algebra R T] (x y : T) :
    Ideal.Quotient.mk (Ideal.span {x * y - algebraMap R T a}) x * Ideal.Quotient.mk _ y =
      algebraMap R _ a := by
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span rfl

/-- If $`R[X, Y] \to T` given by $`X \mapsto x` and $`Y \mapsto y` is étale, then so is the map
$`R[u, v] / (uv - a) \to T / (xy - a)` given by $`u \mapsto x` and $`v \mapsto y`: it is the base
change of the former along $`R[X, Y] \to R[X, Y] / (XY - a)`. -/
theorem etale_lift_of_etale_aeval {T : Type u} [CommRing T] [Algebra R T] (x y : T)
    (H : (aeval (R := R) ![x, y]).toRingHom.Etale) :
    (lift a _ _ (quotient_mk_mul_mk a x y)).toRingHom.Etale := by
  let I : Ideal (MvPolynomial (Fin 2) R) :=
    RingHom.ker (mk a : MvPolynomial (Fin 2) R →+* NodeAlgebra R a)
  have hI : I.map (aeval (R := R) ![x, y]) = Ideal.span {x * y - algebraMap R T a} := by
    rw [show I = Ideal.span {X 0 * X 1 - C a} from ker_mk a, Ideal.map_span,
      Set.image_singleton]
    simp
  let e₀ := Ideal.quotientKerAlgEquivOfSurjective (mk_surjective a)
  have heq : lift a _ _ (quotient_mk_mul_mk a x y) =
      ((Ideal.quotientEquivAlgOfEq R hI).toAlgHom.comp
        (Ideal.quotientMapₐ _ (aeval (R := R) ![x, y]) Ideal.le_comap_map)).comp
        e₀.symm.toAlgHom := by
    ext <;> simp [e₀, I, ← mk_X]
  rw [heq]
  exact RingHom.Etale.respectsIso.2 _ e₀.symm.toRingEquiv <|
    RingHom.Etale.respectsIso.1 _ (Ideal.quotientEquivAlgOfEq R hI).toRingEquiv <|
      RingHom.Etale.isStableUnderBaseChange.quotientMap _ I H

end NodeAlgebra

/-- The standard étale pair adjoining a root $`\rho` of $`X^2 + bX + e` and inverting $`2\rho + b`
and $`\rho + b`. -/
private def splittingPair {W : Type*} [CommRing W] (b e : W) : StandardEtalePair W where
  f := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C e
  monic_f := by monicity!
  g := Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C e) *
    (Polynomial.X + Polynomial.C b)
  cond := ⟨Polynomial.X + Polynomial.C b, 0, 1, by ring⟩

/-- A point of {lean}`splittingPair b e` is a root {lean}`x` of $`X^2 + bX + e` at which $`2x + b`
and $`x + b` are units. -/
private theorem splittingPair_hasMap_iff {W : Type*} [CommRing W] (b e : W) {T : Type*}
    [CommRing T] [Algebra W T] (x : T) :
    (splittingPair b e).HasMap x ↔ x ^ 2 + algebraMap W T b * x + algebraMap W T e = 0 ∧
      IsUnit (2 * x + algebraMap W T b) ∧ IsUnit (x + algebraMap W T b) := by
  simp [StandardEtalePair.HasMap, splittingPair, Polynomial.aeval_def, Polynomial.eval₂_mul,
    IsUnit.mul_iff, one_add_one_eq_two, map_ofNat]

/-- If $`X^2 + bX + e` has a root over a field and its discriminant is nonzero, then it has a root
$`r` with $`2r + b \ne 0` and $`r + b \ne 0`: if $`r + b = 0` then $`e = 0`, and the other root $`0`
works. -/
private theorem exists_root_add_ne_zero {K : Type*} [Field K] {b e : K}
    (hdisc : discrim 1 b e ≠ 0) (hroot : ∃ r : K, r ^ 2 + b * r + e = 0) :
    ∃ r : K, r ^ 2 + b * r + e = 0 ∧ 2 * r + b ≠ 0 ∧ r + b ≠ 0 := by
  have h₂ (r : K) (hr : r ^ 2 + b * r + e = 0) : 2 * r + b ≠ 0 := fun h ↦ hdisc <| by
    rw [discrim_eq_sq_of_quadratic_eq_zero (x := r) (by linear_combination hr), mul_one, h,
      zero_pow two_ne_zero]
  obtain ⟨r, hr⟩ := hroot
  by_cases hrb : r + b = 0
  · have h0 : (0 : K) ^ 2 + b * 0 + e = 0 := by linear_combination hr - r * hrb
    exact ⟨0, h0, h₂ 0 h0, by simpa using h₂ 0 h0⟩
  · exact ⟨r, hr, h₂ r hr, hrb⟩

/-- A residue root of $`X^2 + bX + e` with nonzero discriminant gives a point of
{lean}`splittingPair b e` with values in {lean}`K`, sending the adjoined root to a root $`r` with
$`2r + b \ne 0`. -/
private theorem exists_lift_splittingPair {W K : Type*} [CommRing W] [Field K] [Algebra W K]
    {b e : W} (hdisc : discrim 1 (algebraMap W K b) (algebraMap W K e) ≠ 0)
    (hroot : ∃ r : K, r ^ 2 + algebraMap W K b * r + algebraMap W K e = 0) :
    ∃ (r : K) (ψ : (splittingPair b e).Ring →ₐ[W] K), ψ (splittingPair b e).X = r ∧
      r ^ 2 + algebraMap W K b * r + algebraMap W K e = 0 ∧ 2 * r + algebraMap W K b ≠ 0 := by
  obtain ⟨r, hr, hr₂, hr₁⟩ := exists_root_add_ne_zero hdisc hroot
  exact ⟨r, (splittingPair b e).lift r
    ((splittingPair_hasMap_iff b e r).mpr ⟨hr, hr₂.isUnit, hr₁.isUnit⟩),
    (splittingPair b e).lift_X _ _, hr, hr₂⟩

/-- If {lean}`ρ` is a root of $`X^2 + bX + ac` and {lean}`v` is an inverse of $`u = \rho + b`, then
$`a p^2 + b p q + c q^2 = (u p + c q) (v (a p + u q))`. -/
private theorem mul_eq_quadratic_of_root {W : Type*} [CommRing W] {a b c ρ v : W}
    (hρ : ρ ^ 2 + b * ρ + a * c = 0) (huv : (ρ + b) * v = 1) (p q : W) :
    ((ρ + b) * p + c * q) * (v * (a * p + (ρ + b) * q)) = a * p ^ 2 + b * p * q + c * q ^ 2 := by
  linear_combination (v * p * q) * hρ + (a * p ^ 2 + b * p * q + c * q ^ 2) * huv

/-- Modulo {lean}`p` and {lean}`q`, the determinant of $`d(u p + c q), d(v (a p + u q))` in a basis
$`dp, dq` of {lean}`Ω[S⁄A]` is $`u (v u) - v a c`. -/
private theorem det_D_eq {A S K : Type*} [CommRing A] [CommRing S] [Algebra A S] [CommRing K]
    (B : Module.Basis (Fin 2) S Ω[S⁄A]) {p q : S} (hB₀ : D A S p = B 0) (hB₁ : D A S q = B 1)
    (ψ : S →+* K) (hp : ψ p = 0) (hq : ψ q = 0) (u v a c : S) :
    ψ (B.det ![D A S (u * p + c * q), D A S (v * (a * p + u * q))]) =
      ψ u * (ψ v * ψ u) - ψ v * ψ a * ψ c := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, hB₀, hB₁, hp, hq]

section

variable {A : Type u} {W : Type v} [CommRing A] [CommRing W] [Algebra A W]

/-- A split nondegenerate quadratic form at a field-valued point is étale locally a product
of étale coordinates vanishing at a lift of that point. The value field may extend the residue
field, so this also applies to tangent directions which are not rational over the residue field. -/
theorem _root_.Module.Basis.exists_etale_mul_eq_quadratic_of_point [Algebra.Smooth A W] {p q : W}
    (bW : Module.Basis (Fin 2) W Ω[W⁄A]) (hbW₀ : bW 0 = D A W p) (hbW₁ : bW 1 = D A W q)
    (a b c : W) (K : Type w) [Field K] [Algebra W K]
    (hp : algebraMap W K p = 0) (hq : algebraMap W K q = 0)
    (hdisc : algebraMap W K (discrim a b c) ≠ 0)
    (hsplit : ∃ r : K, r ^ 2 + algebraMap W K b * r + algebraMap W K (a * c) = 0) :
    ∃ (W' : Type v) (_ : CommRing W') (_ : Algebra W W') (_ : Algebra.Etale W W')
      (_ : Algebra A W') (_ : IsScalarTower A W W') (ψ : W' →ₐ[W] K) (s t : W'),
      ψ s = 0 ∧ ψ t = 0 ∧
      s * t = algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2) ∧
      (aeval (R := A) ![s, t]).toRingHom.Etale := by
  -- Adjoin a root `ρ` of `X² + bX + ac` lifting a residue root `r`, inverting `2ρ + b`, `ρ + b`.
  have hd : discrim 1 (algebraMap W K b) (algebraMap W K (a * c)) =
      algebraMap W K (discrim a b c) := by
    simp only [discrim, map_sub, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨r, ψ₁, hψ₁ρ, hr, hr₂⟩ := exists_lift_splittingPair (hd ▸ hdisc) hsplit
  let E := splittingPair b (a * c)
  let W₁ := E.Ring
  let : Algebra A W₁ := Algebra.compHom W₁ (algebraMap A W)
  have : IsScalarTower A W W₁ := .of_algebraMap_eq fun _ ↦ rfl
  let ρ : W₁ := E.X
  obtain ⟨hρ, -, hρ₁⟩ := (splittingPair_hasMap_iff b (a * c) ρ).mp E.hasMap_X
  have hψ₁ (w : W) : ψ₁ (algebraMap W W₁ w) = algebraMap W K w := ψ₁.commutes w
  -- The factorisation `a p² + b p q + c q² = s₁ t₁` in `W₁`, with `u = ρ + b` and `v = u⁻¹`.
  set u : W₁ := ρ + algebraMap W W₁ b with hu
  let v : W₁ := ↑hρ₁.unit⁻¹
  have huv : u * v = 1 := hρ₁.mul_val_inv
  let s₁ : W₁ := u * algebraMap W W₁ p + algebraMap W W₁ c * algebraMap W W₁ q
  let t₁ : W₁ := v * (algebraMap W W₁ a * algebraMap W W₁ p + u * algebraMap W W₁ q)
  have hst₁ : s₁ * t₁ = algebraMap W W₁ (a * p ^ 2 + b * p * q + c * q ^ 2) := by
    rw [map_mul] at hρ
    simpa using mul_eq_quadratic_of_root hρ huv (algebraMap W W₁ p) (algebraMap W W₁ q)
  -- The determinant `d` of `ds₁, dt₁` in the basis `dp, dq` is `2r + b ≠ 0` at the point `ψ₁`.
  let bW₁ := kaehlerBasisOfFormallyEtale A W W₁ bW
  have hb₀ : D A W₁ (algebraMap W W₁ p) = bW₁ 0 := by simp [bW₁, hbW₀]
  have hb₁ : D A W₁ (algebraMap W W₁ q) = bW₁ 1 := by simp [bW₁, hbW₁]
  let d : W₁ := bW₁.det ![D A W₁ s₁, D A W₁ t₁]
  have hψd : ψ₁ d ≠ 0 := by
    have hU : ψ₁ u = r + algebraMap W K b := by rw [hu, map_add, hψ₁ρ, hψ₁]
    have hwU : ψ₁ v * ψ₁ u = 1 := by rw [← map_mul, mul_comm v u, huv, map_one]
    have hdet := det_D_eq bW₁ hb₀ hb₁ (ψ₁ : W₁ →+* K) (by simp [hψ₁, hp]) (by simp [hψ₁, hq])
      u v (algebraMap W W₁ a) (algebraMap W W₁ c)
    simp only [RingHom.coe_coe, hψ₁] at hdet
    rw [map_mul] at hr
    have : ψ₁ d = 2 * r + algebraMap W K b := by
      rw [hdet]
      linear_combination (ψ₁ u + r) * hwU + (1 - ψ₁ v * r) * hU - ψ₁ v * hr
    rw [this]
    exact hr₂
  -- Invert `d`, and lift the field-valued point to `W' = W₁[1/d]` by `ρ ↦ r`.
  let W' := Localization.Away d
  let ψ : W' →ₐ[W] K := IsLocalization.Away.liftAlgHom d (f := ψ₁) hψd.isUnit
  have hψ (w : W₁) : ψ (algebraMap W₁ W' w) = ψ₁ w :=
    IsLocalization.Away.lift_eq d (g := ψ₁.toRingHom) hψd.isUnit w
  refine ⟨W', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ψ,
    algebraMap W₁ W' s₁, algebraMap W₁ W' t₁, ?_, ?_, ?_, ?_⟩
  · rw [hψ]
    simp [s₁, hψ₁, hp, hq]
  · rw [hψ]
    simp [t₁, hψ₁, hp, hq]
  · simp only [← map_mul, hst₁, ← IsScalarTower.algebraMap_apply]
  have : Algebra.Smooth A W₁ := .comp A W W₁
  convert bW₁.etale_aeval_localization_away_det ![s₁, t₁] d rfl using 3
  ext i
  fin_cases i <;> rfl

/-- *A split nondegenerate binary quadratic form in étale coordinates is étale locally a product of
étale coordinates.* Let {lean}`W` be a smooth {lean}`A`-algebra and $`p, q \in W` elements whose
differentials form a basis of {lean}`Ω[W⁄A]`, both lying in a prime {lean}`P`. Let $`a, b, c \in W`
be such that the discriminant $`\operatorname{discrim}(a, b, c) = b^2 - 4ac` does not vanish at
{lean}`P` and $`X^2 + bX + ac` has a root in $`\kappa(P)`; that is, the quadratic form
$`a X^2 + b XY + c Y^2` is nondegenerate and splits into linear factors over $`\kappa(P)`. Then
there are an étale {lean}`W`-algebra $`W'`, a prime $`P'` of $`W'` above {lean}`P` with the same
residue field, and $`s, t \in P'` with $`s t = a p^2 + b p q + c q^2`, such that $`A[X, Y] \to W'`
given by $`X \mapsto s` and $`Y \mapsto t` is étale. -/
theorem _root_.Module.Basis.exists_etale_mul_eq_quadratic [Algebra.Smooth A W] {p q : W}
    (bW : Module.Basis (Fin 2) W Ω[W⁄A]) (hbW₀ : bW 0 = D A W p) (hbW₁ : bW 1 = D A W q)
    (a b c : W) (P : Ideal W) [P.IsPrime] (hp : p ∈ P) (hq : q ∈ P)
    (hdisc : algebraMap W P.ResidueField (discrim a b c) ≠ 0)
    (hsplit : ∃ r : P.ResidueField,
      r ^ 2 + algebraMap W _ b * r + algebraMap W _ (a * c) = 0) :
    ∃ (W' : Type v) (_ : CommRing W') (_ : Algebra W W') (_ : Algebra.Etale W W')
      (_ : Algebra A W') (_ : IsScalarTower A W W') (P' : Ideal W') (_ : P'.IsPrime)
      (hP' : P = P'.comap (algebraMap W W')) (s t : W'),
      Function.Bijective (Ideal.ResidueField.map P P' (algebraMap W W') hP') ∧
      s ∈ P' ∧ t ∈ P' ∧ s * t = algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2) ∧
      (aeval (R := A) ![s, t]).toRingHom.Etale := by
  obtain ⟨W', _, _, _, _, _, ψ, s, t, hs, ht, hst, he⟩ :=
    bW.exists_etale_mul_eq_quadratic_of_point hbW₀ hbW₁ a b c P.ResidueField
      (Ideal.algebraMap_residueField_eq_zero.mpr hp)
      (Ideal.algebraMap_residueField_eq_zero.mpr hq) hdisc hsplit
  exact ⟨W', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RingHom.ker (ψ : W' →+* P.ResidueField), RingHom.ker_isPrime _,
    ψ.comap_ker_eq_of_residueField.symm, s, t,
    ψ.residueFieldMap_bijective, RingHom.mem_ker.mpr hs, RingHom.mem_ker.mpr ht, hst, he⟩

end

/-- At a field-valued point where a nondegenerate binary quadratic form splits, its zero
locus minus a base parameter is étale locally a node. Both node coordinates vanish at a lift
of the point, and their product minus the parameter equals the original equation. -/
theorem _root_.Module.Basis.exists_etale_nodeAlgebra_hom_of_point
    {A W : Type u} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {p q : W} (bW : Module.Basis (Fin 2) W Ω[W⁄A])
    (hbW₀ : bW 0 = D A W p) (hbW₁ : bW 1 = D A W q) (a b c : W) (h : A)
    (K : Type w) [Field K] [Algebra W K]
    (hp : algebraMap W K p = 0) (hq : algebraMap W K q = 0)
    (hdisc : algebraMap W K (discrim a b c) ≠ 0)
    (hsplit : ∃ r : K, r ^ 2 + algebraMap W K b * r + algebraMap W K (a * c) = 0) :
    ∃ (W' : Type u) (_ : CommRing W') (_ : Algebra W W') (_ : Algebra.Etale W W')
      (_ : Algebra A W') (_ : IsScalarTower A W W') (ψ : W' →ₐ[W] K) (s t : W')
      (φ : NodeAlgebra A h →ₐ[A]
        W' ⧸ Ideal.span {algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2 - algebraMap A W h)}),
      ψ s = 0 ∧ ψ t = 0 ∧
      s * t - algebraMap A W' h =
        algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2 - algebraMap A W h) ∧
      φ (NodeAlgebra.coord h 0) = Ideal.Quotient.mk _ s ∧
      φ (NodeAlgebra.coord h 1) = Ideal.Quotient.mk _ t ∧ φ.toRingHom.Etale := by
  obtain ⟨W', _, _, _, _, _, ψ, s, t, hs, ht, hst, H⟩ :=
    bW.exists_etale_mul_eq_quadratic_of_point hbW₀ hbW₁ a b c K hp hq hdisc hsplit
  have heq : s * t - algebraMap A W' h =
      algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2 - algebraMap A W h) := by
    rw [map_sub, ← hst, ← IsScalarTower.algebraMap_apply]
  let e := Ideal.quotientEquivAlgOfEq A (congrArg (fun g : W' ↦ Ideal.span {g}) heq)
  refine ⟨W', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ψ,
    s, t, e.toAlgHom.comp (NodeAlgebra.lift h _ _
      (NodeAlgebra.quotient_mk_mul_mk h s t)), hs, ht, heq, ?_, ?_, ?_⟩
  · simp [e]
  · simp [e]
  · exact RingHom.Etale.respectsIso.1 _ e.toRingEquiv
      (NodeAlgebra.etale_lift_of_etale_aeval h s t H)

/-- *Étale charts of a node from a split quadratic equation.* Let {lean}`W` be a smooth
{lean}`A`-algebra and $`p, q \in W` elements whose differentials form a basis of {lean}`Ω[W⁄A]`,
both lying in a prime {lean}`P`. Let $`a, b, c \in W` be such that the quadratic form
$`a X^2 + b XY + c Y^2` is nondegenerate and split at {lean}`P`, as in
{name}`Module.Basis.exists_etale_mul_eq_quadratic`, and let $`h \in A`. Then, after an étale
extension $`W \to W'` and at a prime $`P'` above {lean}`P` with the same residue field, the zero
locus of $`f = a p^2 + b p q + c q^2 - h` admits an étale map to the node chart
$`A[u, v] / (uv - h)`: there are $`s, t \in P'` and an étale {lean}`A`-algebra map
$`A[u, v] / (uv - h) \to W' / (f)` sending $`u \mapsto s` and $`v \mapsto t`. -/
theorem _root_.Module.Basis.exists_etale_nodeAlgebra_hom
    {A W : Type u} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {p q : W} (bW : Module.Basis (Fin 2) W Ω[W⁄A])
    (hbW₀ : bW 0 = D A W p) (hbW₁ : bW 1 = D A W q) (a b c : W) (h : A) (P : Ideal W)
    [P.IsPrime] (hp : p ∈ P) (hq : q ∈ P)
    (hdisc : algebraMap W P.ResidueField (discrim a b c) ≠ 0)
    (hsplit : ∃ r : P.ResidueField,
      r ^ 2 + algebraMap W _ b * r + algebraMap W _ (a * c) = 0) :
    ∃ (W' : Type u) (_ : CommRing W') (_ : Algebra W W') (_ : Algebra.Etale W W')
      (_ : Algebra A W') (_ : IsScalarTower A W W') (P' : Ideal W') (_ : P'.IsPrime)
      (hP' : P = P'.comap (algebraMap W W')) (s t : W')
      (φ : NodeAlgebra A h →ₐ[A]
        W' ⧸ Ideal.span {algebraMap W W' (a * p ^ 2 + b * p * q + c * q ^ 2 - algebraMap A W h)}),
      Function.Bijective (Ideal.ResidueField.map P P' (algebraMap W W') hP') ∧
      s ∈ P' ∧ t ∈ P' ∧ φ (NodeAlgebra.coord h 0) = Ideal.Quotient.mk _ s ∧
      φ (NodeAlgebra.coord h 1) = Ideal.Quotient.mk _ t ∧ φ.toRingHom.Etale := by
  obtain ⟨W', _, _, _, _, _, ψ, s, t, φ, hs, ht, -, hφ₀, hφ₁, hφ⟩ :=
    bW.exists_etale_nodeAlgebra_hom_of_point hbW₀ hbW₁ a b c h P.ResidueField
      (Ideal.algebraMap_residueField_eq_zero.mpr hp)
      (Ideal.algebraMap_residueField_eq_zero.mpr hq) hdisc hsplit
  exact ⟨W', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RingHom.ker (ψ : W' →+* P.ResidueField), RingHom.ker_isPrime _,
    ψ.comap_ker_eq_of_residueField.symm, s, t, φ,
    ψ.residueFieldMap_bijective, RingHom.mem_ker.mpr hs, RingHom.mem_ker.mpr ht, hφ₀, hφ₁, hφ⟩

end TauCeti
