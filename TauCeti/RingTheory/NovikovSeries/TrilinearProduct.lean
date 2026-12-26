/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.GradedTrilinearProduct
public import TauCeti.RingTheory.NovikovSeries.Convolution
public import TauCeti.RingTheory.NovikovSeries.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The product of a Novikov series of trilinear forms

Let $`p : M \times P \to R` be a perfect pairing over a commutative semiring $`R`, let $`H` be an
additive monoid with a period homomorphism $`N : H \to \mathbb{R}` of additive monoids, and let
$`\Omega = \sum_A q^A \Omega_A` be a Novikov series of trilinear forms
$`\Omega_A : V \times W \times P \to R`: only finitely many $`\Omega_A` are nonzero below each
period. Each coefficient has its product $`x \star_A y \in M`, the value of
{name}`LinearMap.trilinearProduct` at $`p`, $`\Omega_A`, $`x` and $`y`, characterised by
$`p(x \star_A y, z) = \Omega_A(x, y, z)`. This file assembles them into a bilinear product of
Novikov series with coefficients in $`V` and $`W`,

$`(a \star b)_h = \sum_{A + u + u' = h} a_u \star_A b_{u'}`,

a finite sum ({forward}`TauCeti.NovikovSeries.trilinearProduct`,
{forward}`TauCeti.NovikovSeries.coeff_trilinearProduct`).

This is the small quantum product of a closed symplectic manifold $`X`. There $`V = W = M = P` is
the rational cohomology $`H^*(X; \mathbb{Q})` with its Poincaré pairing, $`H = H_2(X; \mathbb{Z})`
with the symplectic area as period, the Novikov series with coefficients in $`V` are the completed
state module $`H^*(X; \mathbb{Q}) \mathbin{\hat{\otimes}} \Lambda_\omega`
({name}`TauCeti.NovikovSeries.module`), and $`\Omega_A` is the genus-zero three-point Gromov–Witten
form $`\langle I_{0,3,A}(a, b, c)\rangle` in the class $`A`. That $`\Omega` is a Novikov series,
with finitely many classes of nonzero invariants below each energy, is the input that makes the
product well defined. No basis enters the definition, so the product does not depend on one.

* *The formula on constant series.* The product of two constant series $`x, y \in V` is
  $`\sum_A q^A (x \star_A y)`, coefficient by coefficient
  ({forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero`). In a finite
  basis $`e` of $`P` with left dual basis $`e^j` this is the defining formula
  $`x \star y = \sum_A q^A \sum_j \Omega_A(x, y, e_j) e^j` of the quantum product
  ({forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero_eq_sum`).
* *The term $`A = 0`.* If $`\Omega_A(x, y, z) = p(x \cup y, z)` for a bilinear map $`\cup`, then the
  coefficient of $`q^A` in $`x \star y` is $`x \cup y`
  ({forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero_eq`). At $`A = 0`
  the three-point invariants of constant maps are the triple intersections
  $`\int x \smile y \smile z`, so the quantum product has the cup product as its term $`A = 0`.
* *Degree zero.* Let $`V`, $`W`, $`M`, $`P` be graded by an additive group, $`p` of degree $`n` and
  each $`\Omega_A` of degree $`n' + \delta A` for an additive degree $`\delta` of the exponents.
  Then the product of series of degrees $`i` and $`j`, in the sense of
  {name}`TauCeti.NovikovSeries.gradeByCoeff`, has the degree $`m` with $`i + j + n = m + n'`
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_mem_gradeByCoeff`). For the Poincaré pairing of
  a closed manifold of dimension $`2d`, with $`n = n' = 2d`, the degree axiom $`\delta A = 2 c_1(A)`
  and $`\deg q^A = 2 c_1(A)`, this says $`\deg(a \star b) = \deg a + \deg b`.
* *Structure constants.* For finite bases $`\operatorname{bV}`, $`\operatorname{bW}` and
  $`\operatorname{bM}` of $`V`, $`W` and $`M`, the structure constants
  $`M_{ijk} = \sum_A q^A b^*_k(\operatorname{bV}(i) \star_A \operatorname{bW}(j))` are Novikov
  series ({forward}`TauCeti.NovikovSeries.trilinearProductMatrix`); in the left dual basis of a
  basis $`e` of $`P` the coefficient of $`q^A` in $`M_{ijk}` is
  $`\Omega_A(\operatorname{bV}(i), \operatorname{bW}(j), e_k)`
  ({forward}`TauCeti.NovikovSeries.coeff_trilinearProductMatrix_leftDualBasis`). Over a commutative
  exponent monoid they determine the product: in coordinates,
  $`(a \star b)_k = \sum_i \sum_j a_i b_j M_{ijk}`
  ({forward}`TauCeti.NovikovSeries.basisCoords_trilinearProduct`). If $`\Omega_A` vanishes on basis
  vectors whose degrees do not add up to $`n + \delta A`, so do the structure constants in the left
  dual basis of $`e`
  ({forward}`TauCeti.NovikovSeries.add_add_eq_of_mem_support_trilinearProductMatrix_leftDualBasis`).
* *Bilinearity over the Novikov ring.* Over a commutative exponent monoid the product is bilinear
  for the action of $`\Lambda`, the {name}`TauCeti.NovikovSeries` with coefficients in $`R`,
  exponents in $`H` and period $`N` ({forward}`TauCeti.NovikovSeries.trilinearProduct_smul_left`,
  {forward}`TauCeti.NovikovSeries.trilinearProduct_smul_right`), and bundles into the
  $`\Lambda`-bilinear map {forward}`TauCeti.NovikovSeries.trilinearProductₗ`.
* *Commutativity.* If exchanging the factors of every product $`\star_A` costs a sign $`\varepsilon`
  on the coefficients of two series, then so does exchanging the series
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_smul`). For the Koszul sign of a
  correlator on a superspace this is graded commutativity, $`a \star b = (-1)^{i j} \cdot b \star a`
  for series whose coefficients have parities $`i` and $`j`
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_neg_one_pow_smul`); the monomials
  $`q^A` are even, so the parity of a series is that of its coefficients.
* *The unit.* If $`u` satisfies the fundamental class axiom, $`\Omega_0(a, u, c) = p(a, c)` and
  $`\Omega_A(a, u, c) = 0` for $`A \ne 0`, then the constant series $`u` is a right unit
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_right`), and likewise on the left
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_left`).
* *Naturality in the exponents.* Pushing the product forward along a period-rescaling homomorphism
  $`\varphi` of exponents gives the product of the pushforwards for the pushforward of $`\Omega`
  ({forward}`TauCeti.NovikovSeries.map_trilinearProduct`). So the coefficient comparison
  $`q^A \mapsto e^{-q A}` carries the quantum product to a product over the Floer Novikov ring. If
  the nonzero forms of $`\Omega` lie in the range of an injective $`\varphi`, as the three-point
  forms of a symplectic manifold lie in the spherical classes, the product of series pushed forward
  along $`\varphi` is computed by the restriction of $`\Omega`
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_map_map_of_support_subset`).
* *Associativity.* Over a commutative exponent monoid both bracketings of three series are triple
  convolutions with series of trilinear maps, so the product is associative as soon as it is
  associative on constant series
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_of_single`). The coefficients of
  $`(x \star y) \star z` and $`x \star (y \star z)` for constant $`x`, $`y`, $`z` are the sums of
  $`(x \star_B y) \star_A z` and $`x \star_A (y \star_B z)` over the splittings $`A + B = h`
  ({forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_trilinearProduct_single_zero`,
  {forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_trilinearProduct`). Hence the
  product is associative exactly when
  $`\sum_{A + B = h} \Omega_A(x \star_B y, z, w) = \sum_{A + B = h} \Omega_A(x, y \star_B z, w)` for
  every $`h` ({forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_iff`); in a finite basis of
  $`P` with left dual basis $`e^j` these are the WDVV equations, equating
  $`\sum_{A + B = h} \sum_j \Omega_B(a, b, e_j) \Omega_A(e^j, c, d)` with
  $`\sum_{A + B = h} \sum_j \Omega_B(b, c, e_j) \Omega_A(a, e^j, d)`
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_iff_sum`). For a superspace with even $`p`
  and $`\Omega_A` carrying the Koszul signs of $`S_3`, associativity follows from the splitting
  identity
  $`\sum_{A + B = h} \Omega_A(a \star_B b, c, d) = (-1)^{l (j + k)} \sum_{A + B = h} \Omega_A(a \star_B d, b, c)`
  ({forward}`TauCeti.NovikovSeries.trilinearProduct_assoc`): the splitting axiom in the class $`h`
  on $`\overline{M}_{0,4}`, integrated over the equal classes of the boundary divisors $`D(12|34)`
  and $`D(14|23)`, at whose node the class $`h` splits as $`A + B`.

## Main definitions

* {forward}`TauCeti.NovikovSeries.trilinearProduct` at $`\Omega` and $`p`: the product of Novikov
  series of a Novikov series of trilinear forms $`\Omega` through a perfect pairing $`p`.
* {forward}`TauCeti.NovikovSeries.trilinearProductₗ` at $`\Omega` and $`p`: the same product as a
  bilinear map over the Novikov ring.
* {forward}`TauCeti.NovikovSeries.trilinearProductMatrix`: the structure constants of the product in
  finite bases.

## Main results

* {forward}`TauCeti.NovikovSeries.coeff_trilinearProduct`,
  {forward}`TauCeti.NovikovSeries.apply_coeff_trilinearProduct`: the coefficients of the product,
  and their pairings.
* {forward}`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero`: on constant
  series the coefficient of $`q^A` is the product of $`\Omega_A`.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_mem_gradeByCoeff`: the product has degree zero
  for the degree axiom.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_smul_left`,
  {forward}`TauCeti.NovikovSeries.trilinearProduct_smul_right`: bilinearity over the Novikov ring.
* {forward}`TauCeti.NovikovSeries.map_trilinearProduct`: the product is natural in the exponents.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_map_map_of_support_subset`: if the support of
  $`\Omega` lies in the range of an injective $`\varphi`, the product of the pushforwards of two
  series along $`\varphi` is the pushforward of their product for the restriction
  $`\operatorname{comap}(\varphi, \Omega)`.
* {forward}`TauCeti.NovikovSeries.basisCoords_trilinearProduct`: the product in coordinates, through
  its structure constants.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_neg_one_pow_smul`: graded commutativity.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_right`,
  {forward}`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_left`: the unit.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_of_single`: associativity on constant
  series gives associativity.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_iff`,
  {forward}`TauCeti.NovikovSeries.trilinearProduct_assoc_iff_sum`: associativity is equivalent to
  the WDVV equations.
* {forward}`TauCeti.NovikovSeries.trilinearProduct_assoc`: associativity from the splitting
  identity.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. *164* (1994), 525–562, Theorem-Definition 4.5.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS, 2012,
  Section 11.1, on the small quantum product over the Novikov ring.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace NovikovSeries

variable {R H M P V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
  [Module R P] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *The product of a Novikov series of trilinear forms.* For a Novikov series
$`\Omega = \sum_A q^A \Omega_A` of trilinear forms and a perfect pairing {lean}`p`, the bilinear map
of Novikov series with $`(a \star b)_h = \sum_{A + u + u' = h} a_u \star_A b_{u'}`, where
$`x \star_A y` is {name}`LinearMap.trilinearProduct` at {lean}`p`, $`\Omega_A`, $`x` and $`y`
({forward}`TauCeti.NovikovSeries.coeff_trilinearProduct`): the series {lean}`Ω` of products is
convolved with $`a` and then with $`b`. For the three-point Gromov–Witten forms and the Poincaré
pairing it is the small quantum product. -/
def trilinearProduct : NovikovSeries V H N →ₗ[R] NovikovSeries W H N →ₗ[R] NovikovSeries M H N :=
  convolutionₗ (LinearMap.id : (W →ₗ[R] M) →ₗ[R] W →ₗ[R] M) ∘ₗ
    convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
      (mapLinearEquiv p.trilinearProduct Ω)

/-- The product as an iterated convolution. -/
theorem trilinearProduct_apply (a : NovikovSeries V H N) (b : NovikovSeries W H N) :
    Ω.trilinearProduct p a b =
      convolutionₗ (LinearMap.id : (W →ₗ[R] M) →ₗ[R] W →ₗ[R] M)
        (convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
          (mapLinearEquiv p.trilinearProduct Ω) a) b :=
  (rfl)

/-- *A constant series on the right.* The coefficient of $`a \star y` at {lean}`h`, for a constant
series {lean}`y`, is the sum of $`a_u \star_A y` over the pairs of support exponents of {lean}`Ω`
and {lean}`a` with $`A + u = h`. -/
theorem coeff_trilinearProduct_single_zero_right (a : NovikovSeries V H N) (y : W) (h : H) :
    (Ω.trilinearProduct p a (single 0 y)).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω a h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) (a.coeff q.2) y := by
  rw [trilinearProduct_apply, convolutionₗ_apply, coeff_convolution_single_zero_right,
    coeff_convolutionₗ_eq_sum _ (s := (finite_setOf_add_eq Ω a h).toFinset)
      (fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1) fun A u hAu hA hu =>
        (Set.Finite.mem_toFinset _).2
          ⟨hAu, fun hΩ => hA ((coeff_mapLinearEquiv_eq_zero_iff _ _ _).2 hΩ), hu⟩]
  simp

/-- *A constant series on the left.* The coefficient of $`x \star b` at {lean}`h`, for a constant
series {lean}`x`, is the sum of $`x \star_A b_u` over the pairs of support exponents of {lean}`Ω`
and {lean}`b` with $`A + u = h`. -/
theorem coeff_trilinearProduct_single_zero_left (x : V) (b : NovikovSeries W H N) (h : H) :
    (Ω.trilinearProduct p (single 0 x) b).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω b h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) x (b.coeff q.2) := by
  -- the inner convolution evaluates each product of `Ω` at `x`
  have hx (A : H) : (convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
      (mapLinearEquiv p.trilinearProduct Ω) (single 0 x)).coeff A =
        p.trilinearProduct (Ω.coeff A) x := by
    rw [convolutionₗ_apply, coeff_convolution_single_zero_right]
    simp
  rw [trilinearProduct_apply,
    coeff_convolutionₗ_eq_sum _ (s := (finite_setOf_add_eq Ω b h).toFinset)
      (fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1) fun A u hAu hA hu =>
      (Set.Finite.mem_toFinset _).2 ⟨hAu, fun hΩ => hA (by simp [hx, hΩ]), hu⟩]
  simp [hx]

/-- *The product of constant series.* The coefficient of $`q^A` in the product of the constant
series {lean}`x` and {lean}`y` is $`x \star_A y`, the product of the coefficient $`\Omega_A`: the
product of constant series is $`\sum_A q^A (x \star_A y)`. -/
@[simp]
theorem coeff_trilinearProduct_single_zero_single_zero (x : V) (y : W) (A : H) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A =
      p.trilinearProduct (Ω.coeff A) x y := by
  rw [trilinearProduct_apply, convolutionₗ_apply, coeff_convolution_single_zero_right,
    convolutionₗ_apply, coeff_convolution_single_zero_right]
  simp

/-- *The term of a class through a bilinear map.* If $`\Omega_A(x, y, z) = p(x \cup y, z)` for a
bilinear map $`\cup`, then the coefficient of $`q^A` in the product of constant series {lean}`x` and
{lean}`y` is $`x \cup y`. At $`A = 0`, where the three-point invariants of constant maps are the
triple intersections $`\int x \smile y \smile z = p(x \smile y, z)`, this makes the cup product the
term $`A = 0` of the quantum product. -/
theorem coeff_trilinearProduct_single_zero_single_zero_eq {μ : V →ₗ[R] W →ₗ[R] M} {A : H}
    (hμ : ∀ x y z, Ω.coeff A x y z = p (μ x y) z) (x : V) (y : W) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A = μ x y := by
  rw [coeff_trilinearProduct_single_zero_single_zero, eq_comm, p.eq_trilinearProduct_apply_iff]
  exact fun z => (hμ x y z).symm

/-- *The product of constant series in a basis.* For a finite basis {lean}`e` of {lean}`P` with left
dual basis $`e^j`, the coefficient of $`q^A` in the product of the constant series {lean}`x` and
{lean}`y` is $`\sum_j \Omega_A(x, y, e_j) e^j`: the product is
$`\sum_A q^A \sum_j \Omega_A(x, y, e_j) e^j`. -/
theorem coeff_trilinearProduct_single_zero_single_zero_eq_sum {ι : Type*} [DecidableEq ι]
    [Fintype ι] (e : Module.Basis ι R P) (x : V) (y : W) (A : H) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A =
      ∑ j, Ω.coeff A x y (e j) • p.leftDualBasis e j := by
  rw [coeff_trilinearProduct_single_zero_single_zero, p.trilinearProduct_apply_eq_sum e]

end AddZeroClass

section Map

variable {H' : Type*} [AddZeroClass H'] {N' : H' →+ ℝ} (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *The product is natural in the exponents.* Pushing the product $`a \star b` forward along a
period-rescaling homomorphism {lean}`φ` of exponents gives the product of the pushforwards of
{lean}`a` and {lean}`b` for the pushforward of {lean}`Ω`. For the coefficient comparison
$`q^A \mapsto e^{-q A}` from the classes of $`H_2(X; \mathbb{Z})` to the period group of capped
Floer theory, this carries the small quantum product over $`\Lambda_{\omega}` to the product over
the Floer Novikov ring of the compared series of three-point forms. -/
theorem map_trilinearProduct [AddZeroClass H] {N : H →+ ℝ}
    (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N) (φ : H →+ H')
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (a : NovikovSeries V H N) (b : NovikovSeries W H N) :
    map (AddMonoidHom.id M) φ hφ (Ω.trilinearProduct p a b) =
      (map (AddMonoidHom.id _) φ hφ Ω).trilinearProduct p (map (AddMonoidHom.id V) φ hφ a)
        (map (AddMonoidHom.id W) φ hφ b) := by
  rw [trilinearProduct_apply, trilinearProduct_apply,
    map_convolutionₗ φ hφ (β' := LinearMap.id) (ρ := AddMonoidHom.id _) (σ := AddMonoidHom.id _)
      (fun _ _ => by simp),
    map_convolutionₗ φ hφ (β' := LinearMap.id) (ρ := AddMonoidHom.id _) (σ := AddMonoidHom.id _)
      (fun _ _ => by simp),
    map_mapLinearEquiv]

/-- *The product of series supported on a subgroup of classes.* If the exponents of nonzero
coefficient of {lean}`Ω` lie in the range of an injective homomorphism {lean}`φ`, then the product
of the pushforwards of two series along {lean}`φ` is the pushforward of their product for the
restriction of {lean}`Ω`. For the inclusion of the spherical classes into $`H_2(X; \mathbb{Z})`,
whose three-point forms vanish outside the spherical classes, this computes the quantum product of
series of spherical classes by the spherical three-point forms alone. -/
theorem trilinearProduct_map_map_of_support_subset [AddGroup H] {N : H →+ ℝ}
    {Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H' N'} {φ : H →+ H'}
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hker : (φ.ker : Set H).Finite)
    (hinj : Function.Injective φ) (hΩ : Ω.support ⊆ Set.range φ) (a : NovikovSeries V H N)
    (b : NovikovSeries W H N) :
    Ω.trilinearProduct p (map (AddMonoidHom.id V) φ hφ a) (map (AddMonoidHom.id W) φ hφ b) =
      map (AddMonoidHom.id M) φ hφ ((comap φ hφ hker Ω).trilinearProduct p a b) := by
  rw [map_trilinearProduct, map_comap_of_support_subset φ hφ hker hinj hΩ]

end Map

section AddMonoid

variable [AddMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *The coefficients of the product.* The coefficient of $`a \star b` at {lean}`h` is the sum of
$`a_u \star_A b_{u'}` over the finitely many triples $`(A, u, u')` of support exponents of
{lean}`Ω`, {lean}`a` and {lean}`b` with $`A + u + u' = h`. -/
theorem coeff_trilinearProduct (a : NovikovSeries V H N) (b : NovikovSeries W H N) (h : H) :
    (Ω.trilinearProduct p a b).coeff h =
      ∑ t ∈ (finite_setOf_add_add_eq Ω a b h).toFinset,
        p.trilinearProduct (Ω.coeff t.1) (a.coeff t.2.1) (b.coeff t.2.2) := by
  have hT : (finite_setOf_add_add_eq (mapLinearEquiv p.trilinearProduct Ω) a b h).toFinset =
      (finite_setOf_add_add_eq Ω a b h).toFinset := by
    ext t
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq,
      coeff_mapLinearEquiv_eq_zero_iff]
  rw [trilinearProduct_apply, convolutionₗ_apply, convolutionₗ_apply,
    coeff_convolution_convolution_eq_sum, hT]
  simp

/-- *The coefficients of the product over any finite set of triples.* The coefficient of
$`a \star b` at {lean}`h` is the sum of $`a_u \star_A b_{u'}` over any finite set of triples
$`(A, u, u')` with $`A + u + u' = h` containing every such triple of support exponents. -/
theorem coeff_trilinearProduct_eq_sum {a : NovikovSeries V H N} {b : NovikovSeries W H N} {h : H}
    {s : Finset (H × H × H)} (hs : ∀ t ∈ s, t.1 + t.2.1 + t.2.2 = h)
    (hab : ∀ A u u', A + u + u' = h → Ω.coeff A ≠ 0 → a.coeff u ≠ 0 → b.coeff u' ≠ 0 →
      (A, u, u') ∈ s) :
    (Ω.trilinearProduct p a b).coeff h =
      ∑ t ∈ s, p.trilinearProduct (Ω.coeff t.1) (a.coeff t.2.1) (b.coeff t.2.2) := by
  rw [coeff_trilinearProduct]
  refine sum_subset (fun t ht => ?_) fun t hts ht => ?_
  · obtain ⟨htA, hΩ, ha, hb⟩ := (Set.Finite.mem_toFinset _).1 ht
    exact hab t.1 t.2.1 t.2.2 htA hΩ ha hb
  · -- a triple of `s` outside the support has a vanishing factor
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hs t hts, true_and, not_and_or,
      not_not] at ht
    rcases ht with ht | ht | ht <;> simp [ht]

/-- *The pairings of the coefficients of the product*: $`p((a \star b)_h, c)` is the sum of
$`\Omega_A(a_u, b_{u'}, c)` over the triples of support exponents with $`A + u + u' = h`. -/
theorem apply_coeff_trilinearProduct (a : NovikovSeries V H N) (b : NovikovSeries W H N) (h : H)
    (c : P) :
    p ((Ω.trilinearProduct p a b).coeff h) c =
      ∑ t ∈ (finite_setOf_add_add_eq Ω a b h).toFinset,
        Ω.coeff t.1 (a.coeff t.2.1) (b.coeff t.2.2) c := by
  simp only [coeff_trilinearProduct, map_sum, LinearMap.sum_apply,
    LinearMap.apply_trilinearProduct]

/-- *The product has degree zero for the degree axiom.* Let {lean}`p` have degree {lean}`n` and each
$`\Omega_A` degree {lean}`n' + δ A`, for an additive degree {lean}`δ` of the exponents. Then the
product of series of degrees {lean}`i` and {lean}`j` has the degree {lean}`m` with
$`i + j + n = m + n'`. For the quantum product of a closed symplectic manifold of dimension $`2d`,
with $`n = n' = 2d` and $`\delta A = 2 c_1(A)`, this is $`\deg(a \star b) = \deg a + \deg b`. -/
theorem trilinearProduct_mem_gradeByCoeff {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {ℳ : Γ → Submodule R M} {ℬ : Γ → Submodule R P} [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition ℬ]
    {𝒱 : Γ → Submodule R V} {𝒲 : Γ → Submodule R W} (δ : H →+ Γ) {n n' : Γ}
    (hp : ∀ i k, ∀ a ∈ ℳ i, ∀ c ∈ ℬ k, i + k ≠ n → p a c = 0)
    (hΩ : ∀ A i j k, ∀ a ∈ 𝒱 i, ∀ b ∈ 𝒲 j, ∀ c ∈ ℬ k, i + j + k ≠ n' + δ A →
      Ω.coeff A a b c = 0)
    {i j m : Γ} (hm : i + j + n = m + n') {a : NovikovSeries V H N} {b : NovikovSeries W H N}
    (ha : a ∈ gradeByCoeff N 𝒱 δ i) (hb : b ∈ gradeByCoeff N 𝒲 δ j) :
    Ω.trilinearProduct p a b ∈ gradeByCoeff N ℳ δ m := by
  rw [mem_gradeByCoeff] at ha hb ⊢
  intro h
  rw [coeff_trilinearProduct]
  refine Submodule.sum_mem _ fun t ht => p.trilinearProduct_mem hp (hΩ t.1) ?_ (ha t.2.1)
    (hb t.2.2)
  rw [← ((Set.Finite.mem_toFinset _).1 ht).1, map_add, map_add, eq_sub_of_add_eq hm.symm]
  abel

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *Novikov scalars in the first factor.* The product commutes with the action of the Novikov
ring on its first factor. -/
theorem trilinearProduct_smul_left (c : NovikovSeries R H N) (a : NovikovSeries V H N)
    (b : NovikovSeries W H N) :
    letI := module R V N
    letI := module R M N
    Ω.trilinearProduct p (c • a) b = c • Ω.trilinearProduct p a b := by
  rw [trilinearProduct_apply, trilinearProduct_apply, convolutionₗ_smul_right,
    convolutionₗ_smul_left]

/-- *Novikov scalars in the second factor.* The product commutes with the action of the Novikov
ring on its second factor. -/
theorem trilinearProduct_smul_right (c : NovikovSeries R H N) (a : NovikovSeries V H N)
    (b : NovikovSeries W H N) :
    letI := module R W N
    letI := module R M N
    Ω.trilinearProduct p a (c • b) = c • Ω.trilinearProduct p a b := by
  rw [trilinearProduct_apply, trilinearProduct_apply, convolutionₗ_smul_right]

/-- *The product as a bilinear map over the Novikov ring.* Over a commutative exponent monoid,
{name}`TauCeti.NovikovSeries.trilinearProduct` is bilinear for the action of $`\Lambda`, the
{name}`TauCeti.NovikovSeries` with coefficients in $`R`, exponents in $`H` and period $`N` on series
with coefficients in a module ({name}`TauCeti.NovikovSeries.module`). -/
def trilinearProductₗ :
    letI := module R V N
    letI := module R W N
    letI := module R M N
    NovikovSeries V H N →ₗ[NovikovSeries R H N] NovikovSeries W H N →ₗ[NovikovSeries R H N]
      NovikovSeries M H N :=
  letI := module R V N
  letI := module R W N
  letI := module R M N
  LinearMap.mk₂ _ (fun a b => Ω.trilinearProduct p a b)
    (fun a a' b => by rw [map_add, LinearMap.add_apply]) (Ω.trilinearProduct_smul_left p)
    (fun a b b' => map_add _ b b') (Ω.trilinearProduct_smul_right p)

/-- The bilinear map over the Novikov ring is the product of Novikov series. -/
@[simp]
theorem trilinearProductₗ_apply (a : NovikovSeries V H N) (b : NovikovSeries W H N) :
    letI := module R V N
    letI := module R W N
    letI := module R M N
    Ω.trilinearProductₗ p a b = Ω.trilinearProduct p a b :=
  (rfl)

end AddCommMonoid

section Commutativity

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] V →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *Commutativity of the product.* If exchanging the factors of every product $`\star_A` at the
coefficients of {lean}`a` and {lean}`b` multiplies it by {lean}`ε`, then
$`a \star b = \varepsilon \cdot (b \star a)`. -/
theorem trilinearProduct_apply_eq_smul {S : Type*} [Monoid S] [DistribMulAction S M]
    {a b : NovikovSeries V H N} {ε : S}
    (h : ∀ A u u', p.trilinearProduct (Ω.coeff A) (a.coeff u) (b.coeff u') =
      ε • p.trilinearProduct (Ω.coeff A) (b.coeff u') (a.coeff u)) :
    Ω.trilinearProduct p a b = ε • Ω.trilinearProduct p b a := by
  classical
  ext k
  set T := (finite_setOf_add_add_eq Ω b a k).toFinset
  have hT (t : H × H × H) : t ∈ T ↔ t.1 + t.2.1 + t.2.2 = k ∧ Ω.coeff t.1 ≠ 0 ∧
      b.coeff t.2.1 ≠ 0 ∧ a.coeff t.2.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- exchanging the last two exponents identifies the triples of `b ⋆ a` with those of `a ⋆ b`
  let σ : H × H × H → H × H × H := fun t => (t.1, t.2.2, t.2.1)
  have hσ : Function.Injective σ := fun t t' htt' => by
    simp only [σ, Prod.mk.injEq] at htt'
    exact Prod.ext htt'.1 (Prod.ext htt'.2.2 htt'.2.1)
  have hs : ∀ t ∈ T.image σ, t.1 + t.2.1 + t.2.2 = k := fun t ht => by
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    rw [← ((hT t').1 ht').1, add_right_comm]
  have hab : ∀ A u u', A + u + u' = k → Ω.coeff A ≠ 0 → a.coeff u ≠ 0 → b.coeff u' ≠ 0 →
      (A, u, u') ∈ T.image σ := fun A u u' hAu hA hu hu' =>
    mem_image.2 ⟨(A, u', u), (hT _).2 ⟨by rw [add_right_comm, hAu], hA, hu', hu⟩, rfl⟩
  rw [coeff_smul, coeff_trilinearProduct Ω p b a, smul_sum,
    coeff_trilinearProduct_eq_sum Ω p hs hab, sum_image hσ.injOn]
  exact sum_congr rfl fun t _ => h _ _ _

end Commutativity

section Super

variable [AddCommMonoid H] {N : H →+ ℝ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Ω : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] R) H N) (p : M →ₗ[R] M →ₗ[R] R) [p.IsPerfPair]
  {𝒜 : ZMod 2 → Submodule R M} [DirectSum.Decomposition 𝒜]

/-- *Graded commutativity of the product.* If exchanging the first two arguments of every
$`\Omega_A` costs the Koszul sign on homogeneous elements, then
$`a \star b = (-1)^{i j} \cdot b \star a` for series {lean}`a` and {lean}`b` whose coefficients have
parities {lean}`i` and {lean}`j`. -/
theorem trilinearProduct_apply_eq_neg_one_pow_smul
    (hswap : ∀ A i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      Ω.coeff A a b c = ((-1 : ℤˣ) ^ (i * j)) • Ω.coeff A b a c)
    {i j : ZMod 2} {a b : NovikovSeries M H N} (ha : ∀ u, a.coeff u ∈ 𝒜 i)
    (hb : ∀ u, b.coeff u ∈ 𝒜 j) :
    Ω.trilinearProduct p a b = ((-1 : ℤˣ) ^ (i * j)) • Ω.trilinearProduct p b a :=
  Ω.trilinearProduct_apply_eq_smul p fun A u u' =>
    p.trilinearProduct_apply_eq_neg_one_pow_smul (hswap A) (ha u) (hb u')

end Super

section Unit

variable [AddZeroClass H] {N : H →+ ℝ} (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *The right unit.* If {lean}`u` satisfies the fundamental class axiom in the second slot,
$`\Omega_0(a, u, c) = p(a, c)` and $`\Omega_A(a, u, c) = 0` for $`A \ne 0`, then the constant series
{lean}`u` is a right unit: $`a \star u = a`. -/
theorem trilinearProduct_apply_eq_self_right
    (Ω : NovikovSeries (M →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N) {u : W}
    (hu₀ : ∀ a c, Ω.coeff 0 a u c = p a c) (hu : ∀ A ≠ 0, ∀ a c, Ω.coeff A a u c = 0)
    (a : NovikovSeries M H N) :
    Ω.trilinearProduct p a (single 0 u) = a := by
  ext h
  rw [coeff_trilinearProduct_single_zero_right, sum_finite_setOf_add_eq_eq_single Ω a h
    (fun q hq => ?_) fun h₀ => ?_, p.trilinearProduct_apply_eq_self_right _ hu₀]
  · -- the classes `A ≠ 0` do not contribute
    refine ((p.eq_trilinearProduct_apply_iff).2 fun c => ?_).symm
    rw [map_zero, LinearMap.zero_apply, hu q.1 hq]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

/-- *The left unit.* If {lean}`u` satisfies the fundamental class axiom in the first slot,
$`\Omega_0(u, b, c) = p(b, c)` and $`\Omega_A(u, b, c) = 0` for $`A \ne 0`, then the constant series
{lean}`u` is a left unit: $`u \star b = b`. -/
theorem trilinearProduct_apply_eq_self_left
    (Ω : NovikovSeries (V →ₗ[R] M →ₗ[R] P →ₗ[R] R) H N) {u : V}
    (hu₀ : ∀ b c, Ω.coeff 0 u b c = p b c) (hu : ∀ A ≠ 0, ∀ b c, Ω.coeff A u b c = 0)
    (b : NovikovSeries M H N) :
    Ω.trilinearProduct p (single 0 u) b = b := by
  ext h
  rw [coeff_trilinearProduct_single_zero_left, sum_finite_setOf_add_eq_eq_single Ω b h
    (fun q hq => ?_) fun h₀ => ?_, p.trilinearProduct_apply_eq_self_left _ hu₀]
  · -- the classes `A ≠ 0` do not contribute
    refine ((p.eq_trilinearProduct_apply_iff).2 fun c => ?_).symm
    rw [map_zero, LinearMap.zero_apply, hu q.1 hq]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

end Unit

section ConstantTriple

variable [AddZeroClass H] {N : H →+ ℝ} (Ω : NovikovSeries (M →ₗ[R] M →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- *The coefficients of $`(x \star y) \star z` on constant series.* The coefficient at {lean}`h` is
the sum of $`(x \star_B y) \star_A z` over the pairs $`(A, B)` of support exponents of {lean}`Ω`
with $`A + B = h`.
-/
theorem coeff_trilinearProduct_trilinearProduct_single_zero (x y z : M) (h : H) :
    (Ω.trilinearProduct p (Ω.trilinearProduct p (single 0 x) (single 0 y)) (single 0 z)).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) (p.trilinearProduct (Ω.coeff q.2) x y) z := by
  rw [coeff_trilinearProduct_single_zero_right,
    sum_finite_setOf_add_eq_eq_of_support_subset Ω h (b' := Ω) (fun u hu hΩ => hu ?_)
      fun q hq => ?_]
  · simp_rw [coeff_trilinearProduct_single_zero_single_zero]
  · rw [coeff_trilinearProduct_single_zero_single_zero, hΩ, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · rw [hq, map_zero, LinearMap.zero_apply]

/-- *The coefficients of $`x \star (y \star z)` on constant series.* The coefficient at {lean}`h` is
the sum of $`x \star_A (y \star_B z)` over the pairs $`(A, B)` of support exponents of {lean}`Ω`
with $`A + B = h`.
-/
theorem coeff_trilinearProduct_single_zero_trilinearProduct (x y z : M) (h : H) :
    (Ω.trilinearProduct p (single 0 x) (Ω.trilinearProduct p (single 0 y) (single 0 z))).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) x (p.trilinearProduct (Ω.coeff q.2) y z) := by
  rw [coeff_trilinearProduct_single_zero_left,
    sum_finite_setOf_add_eq_eq_of_support_subset Ω h (b' := Ω) (fun u hu hΩ => hu ?_)
      fun q hq => ?_]
  · simp_rw [coeff_trilinearProduct_single_zero_single_zero]
  · rw [coeff_trilinearProduct_single_zero_single_zero, hΩ, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · rw [hq, map_zero]

end ConstantTriple

section Associativity

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (M →ₗ[R] M →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- The triple convolution of a Novikov series {lean}`L` of trilinear maps with three series: its
coefficient at $`h` is the sum of $`L_g (a_u) (b_v) (c_w)` over $`g + u + v + w = h`. -/
private def tripleConvolution (L : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) H N)
    (a b c : NovikovSeries M H N) : NovikovSeries M H N :=
  convolutionₗ LinearMap.id (convolutionₗ LinearMap.id (convolutionₗ LinearMap.id L a) b) c

/-- On constant series the triple convolution reads off the coefficients of {lean}`L`. -/
private theorem coeff_tripleConvolution_single_zero
    (L : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) H N) (x y z : M) (h : H) :
    (tripleConvolution L (single 0 x) (single 0 y) (single 0 z)).coeff h = L.coeff h x y z := by
  simp [tripleConvolution, convolutionₗ_apply, coeff_convolution_single_zero_right]

/-- The series of trilinear maps $`(x, y, z) \mapsto (x \star_B y) \star_A z`: the convolution of
$`T = (\star_A)_A` with itself along $`(f, g) \mapsto (x \mapsto f \circ g x)`. -/
private def assocLeftSeries : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) H N :=
  convolutionₗ (LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M →ₗ[R] M) ∘ₗ
    LinearMap.llcomp R M M (M →ₗ[R] M)) (mapLinearEquiv p.trilinearProduct Ω)
    (mapLinearEquiv p.trilinearProduct Ω)

/-- The series of trilinear maps $`(x, y, z) \mapsto x \star_A (y \star_B z)`: the convolution of
$`T = (\star_A)_A` with itself along $`(g, f) \mapsto (x y \mapsto f x \circ g y)`. -/
private def assocRightSeries : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) H N :=
  convolutionₗ (LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M →ₗ[R] M) ∘ₗ
    (LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M) ∘ₗ LinearMap.llcomp R M M M).flip)
    (mapLinearEquiv p.trilinearProduct Ω) (mapLinearEquiv p.trilinearProduct Ω)

/-- $`(a \star b) \star c` is the triple convolution of the series of trilinear maps
$`(x, y, z) \mapsto (x \star_B y) \star_A z`. -/
private theorem trilinearProduct_trilinearProduct_eq_tripleConvolution
    (a b c : NovikovSeries M H N) :
    Ω.trilinearProduct p (Ω.trilinearProduct p a b) c =
      tripleConvolution (assocLeftSeries Ω p) a b c := by
  set T := mapLinearEquiv p.trilinearProduct Ω
  -- `β₁ f s = f ∘ s`, and `β₂ f g = (x ↦ f ∘ g x)`, so that `β₂ f g x y z = f (g x y) z`
  let β₁ : (M →ₗ[R] M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M) →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
    LinearMap.llcomp R M M (M →ₗ[R] M)
  let β₂ : (M →ₗ[R] M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M →ₗ[R] M) →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
    LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M →ₗ[R] M) ∘ₗ β₁
  have hβ₁ (f : M →ₗ[R] M →ₗ[R] M) (s : M →ₗ[R] M) (x : M) : β₁ f s x = f (s x) := by
    simp only [β₁, LinearMap.llcomp_apply]
  have hβ₂ (f g : M →ₗ[R] M →ₗ[R] M) (x : M) : β₂ f g x = β₁ f (g x) := by
    simp only [β₂, LinearMap.comp_apply, LinearMap.llcomp_apply']
  calc Ω.trilinearProduct p (Ω.trilinearProduct p a b) c
      = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id T
          (convolutionₗ LinearMap.id (convolutionₗ LinearMap.id T a) b)) c := by
        rw [trilinearProduct_apply, trilinearProduct_apply]
    _ = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id
          (convolutionₗ β₁ T (convolutionₗ LinearMap.id T a)) b) c := by
        rw [convolutionₗ_assoc β₁ LinearMap.id LinearMap.id LinearMap.id hβ₁]
    _ = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id
          (convolutionₗ LinearMap.id (convolutionₗ β₂ T T) a) b) c := by
        rw [convolutionₗ_assoc β₂ LinearMap.id LinearMap.id β₁ hβ₂]
    _ = tripleConvolution (assocLeftSeries Ω p) a b c := by
        rw [tripleConvolution, assocLeftSeries]

/-- $`a \star (b \star c)` is the triple convolution of the series of trilinear maps
$`(x, y, z) \mapsto x \star_A (y \star_B z)`. -/
private theorem trilinearProduct_trilinearProduct_eq_tripleConvolution'
    (a b c : NovikovSeries M H N) :
    Ω.trilinearProduct p a (Ω.trilinearProduct p b c) =
      tripleConvolution (assocRightSeries Ω p) a b c := by
  set T := mapLinearEquiv p.trilinearProduct Ω
  -- `κ u v = u ∘ v`, `γ u g = (y ↦ u ∘ g y)` and `δ g f = (x ↦ γ (f x) g)`, so that
  -- `δ g f x y z = f x (g y z)`
  let κ : (M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M) →ₗ[R] M →ₗ[R] M := LinearMap.llcomp R M M M
  let γ : (M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M →ₗ[R] M) →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
    LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M) ∘ₗ κ
  let δ : (M →ₗ[R] M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M →ₗ[R] M) →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
    LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M →ₗ[R] M) ∘ₗ γ.flip
  have hκ (u v : M →ₗ[R] M) (x : M) : κ u v x = u (v x) := by
    simp only [κ, LinearMap.llcomp_apply]
  have hγ (u : M →ₗ[R] M) (g : M →ₗ[R] M →ₗ[R] M) (y : M) : γ u g y = κ u (g y) := by
    simp only [γ, LinearMap.comp_apply, LinearMap.llcomp_apply']
  have hδ (g f : M →ₗ[R] M →ₗ[R] M) (x : M) : δ g f x = γ.flip g (f x) := by
    simp only [δ, LinearMap.comp_apply, LinearMap.llcomp_apply']
  calc Ω.trilinearProduct p a (Ω.trilinearProduct p b c)
      = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id T a)
          (convolutionₗ LinearMap.id (convolutionₗ LinearMap.id T b) c) := by
        rw [trilinearProduct_apply, trilinearProduct_apply]
    _ = convolutionₗ LinearMap.id
          (convolutionₗ κ (convolutionₗ LinearMap.id T a) (convolutionₗ LinearMap.id T b)) c := by
        rw [convolutionₗ_assoc κ LinearMap.id LinearMap.id LinearMap.id hκ]
    _ = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id
          (convolutionₗ γ (convolutionₗ LinearMap.id T a) T) b) c := by
        rw [convolutionₗ_assoc γ LinearMap.id LinearMap.id κ hγ]
    _ = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id
          (convolutionₗ γ.flip T (convolutionₗ LinearMap.id T a)) b) c := by
        rw [convolutionₗ_flip γ]
    _ = convolutionₗ LinearMap.id (convolutionₗ LinearMap.id
          (convolutionₗ LinearMap.id (convolutionₗ δ T T) a) b) c := by
        rw [convolutionₗ_assoc δ LinearMap.id LinearMap.id γ.flip hδ]
    _ = tripleConvolution (assocRightSeries Ω p) a b c := by
        rw [tripleConvolution, assocRightSeries]

/-- *Associativity from constant series.* The product of Novikov series is associative as soon
as it is associative on constant series. -/
theorem trilinearProduct_assoc_of_single
    (h : ∀ x y z : M, Ω.trilinearProduct p (Ω.trilinearProduct p (single 0 x) (single 0 y))
      (single 0 z) = Ω.trilinearProduct p (single 0 x) (Ω.trilinearProduct p (single 0 y)
        (single 0 z)))
    (a b c : NovikovSeries M H N) :
    Ω.trilinearProduct p (Ω.trilinearProduct p a b) c =
      Ω.trilinearProduct p a (Ω.trilinearProduct p b c) := by
  have hLR : assocLeftSeries Ω p = assocRightSeries Ω p := by
    ext g x y z
    rw [← coeff_tripleConvolution_single_zero, ← coeff_tripleConvolution_single_zero,
      ← trilinearProduct_trilinearProduct_eq_tripleConvolution,
      ← trilinearProduct_trilinearProduct_eq_tripleConvolution', h]
  rw [trilinearProduct_trilinearProduct_eq_tripleConvolution,
    trilinearProduct_trilinearProduct_eq_tripleConvolution', hLR]

/-- *Associativity of the product.* The product of Novikov series is associative exactly when,
for every exponent $`h`,

$`\sum_{A + B = h} \Omega_A(x \star_B y, z, w) = \sum_{A + B = h} \Omega_A(x, y \star_B z, w)`

for all $`x`, $`y`, $`z` and $`w`, the sums running over the pairs of support exponents of
{lean}`Ω`. -/
theorem trilinearProduct_assoc_iff :
    (∀ a b c : NovikovSeries M H N, Ω.trilinearProduct p (Ω.trilinearProduct p a b) c =
        Ω.trilinearProduct p a (Ω.trilinearProduct p b c)) ↔
      ∀ h x y z w, ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) x y) z w =
        ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 x (p.trilinearProduct (Ω.coeff q.2) y z) w := by
  have key (x y z : M) (h : H) (w : P) :
      p ((Ω.trilinearProduct p (Ω.trilinearProduct p (single 0 x) (single 0 y))
          (single 0 z)).coeff h) w =
        ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) x y) z w ∧
      p ((Ω.trilinearProduct p (single 0 x)
          (Ω.trilinearProduct p (single 0 y) (single 0 z))).coeff h) w =
        ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 x (p.trilinearProduct (Ω.coeff q.2) y z) w := by
    simp only [coeff_trilinearProduct_trilinearProduct_single_zero,
      coeff_trilinearProduct_single_zero_trilinearProduct, map_sum, LinearMap.sum_apply,
      LinearMap.apply_trilinearProduct, and_self]
  refine ⟨fun hassoc h x y z w => ?_, fun hW => trilinearProduct_assoc_of_single Ω p ?_⟩
  · rw [← (key x y z h w).1, ← (key x y z h w).2, hassoc]
  · refine fun x y z => ext fun h => (LinearMap.IsPerfPair.bijective_left p).injective ?_
    exact LinearMap.ext fun w => by rw [(key x y z h w).1, (key x y z h w).2, hW]

/-- *Associativity in a basis: the WDVV equation.* For a finite basis {lean}`e` of {lean}`P` with
left dual basis $`e^j`, the product of Novikov series is associative exactly when, for every
exponent $`h`,

$`\sum_{A + B = h} \sum_j \Omega_B(a, b, e_j) \Omega_A(e^j, c, d) = \sum_{A + B = h} \sum_j \Omega_B(b, c, e_j) \Omega_A(a, e^j, d)`

for all $`a`, $`b`, $`c` and $`d`, the outer sums running over the pairs of support exponents of
{lean}`Ω`. For the three-point Gromov–Witten forms these are the WDVV equations. -/
theorem trilinearProduct_assoc_iff_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (e : Module.Basis ι R P) :
    (∀ a b c : NovikovSeries M H N, Ω.trilinearProduct p (Ω.trilinearProduct p a b) c =
        Ω.trilinearProduct p a (Ω.trilinearProduct p b c)) ↔
      ∀ h a b c d, ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          ∑ j, Ω.coeff q.2 a b (e j) * Ω.coeff q.1 (p.leftDualBasis e j) c d =
        ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          ∑ j, Ω.coeff q.2 b c (e j) * Ω.coeff q.1 a (p.leftDualBasis e j) d := by
  rw [trilinearProduct_assoc_iff]
  simp only [p.trilinearProduct_apply_eq_sum e, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

end Associativity

section SuperAssociativity

variable [AddCommMonoid H] {N : H →+ ℝ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Ω : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] R) H N) (p : M →ₗ[R] M →ₗ[R] R) [p.IsPerfPair]
  {𝒜 : ZMod 2 → Submodule R M} [DirectSum.Decomposition 𝒜]

/-- *Associativity from the splitting identity.* Let {lean}`p` and every $`\Omega_A` be even, let
the transposition of the first two arguments and the cyclic permutation of the arguments of every
$`\Omega_A` cost their Koszul signs on homogeneous elements, and let, for every exponent $`h`,

$`\sum_{A + B = h} \Omega_A(a \star_B b, c, d) = (-1)^{l (j + k)} \sum_{A + B = h} \Omega_A(a \star_B d, b, c)`

for homogeneous {lean}`a`, {lean}`b`, {lean}`c`, $`d` of parities $`i`, $`j`, $`k`, $`l`, the sums
running over the pairs of support exponents of {lean}`Ω`. Then the product of Novikov series is
associative. For the three-point Gromov–Witten forms the identity is the splitting axiom in the
class $`h` on the moduli space $`\overline{M}_{0,4}`, integrated over the equal classes of its
boundary divisors $`D(12|34)` and $`D(14|23)`: the class $`h` splits as $`A + B` between the two
components of the nodal curve. -/
theorem trilinearProduct_assoc
    (hp : ∀ i k, ∀ a ∈ 𝒜 i, ∀ c ∈ 𝒜 k, i + k ≠ 0 → p a c = 0)
    (hΩ : ∀ A i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k, i + j + k ≠ 0 → Ω.coeff A a b c = 0)
    (hswap : ∀ A i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      Ω.coeff A a b c = ((-1 : ℤˣ) ^ (i * j)) • Ω.coeff A b a c)
    (hcyc : ∀ A i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      Ω.coeff A a b c = ((-1 : ℤˣ) ^ (i * (j + k))) • Ω.coeff A b c a)
    (hsplit : ∀ h i j k l, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k, ∀ d ∈ 𝒜 l,
      ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) a b) c d =
        ((-1 : ℤˣ) ^ (l * (j + k))) • ∑ q ∈ (finite_setOf_add_eq Ω Ω h).toFinset,
          Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) a d) b c)
    (a b c : NovikovSeries M H N) :
    Ω.trilinearProduct p (Ω.trilinearProduct p a b) c =
      Ω.trilinearProduct p a (Ω.trilinearProduct p b c) := by
  refine (Ω.trilinearProduct_assoc_iff p).2 (fun h x y z w => ?_) a b c
  set S := (finite_setOf_add_eq Ω Ω h).toFinset
  have hsign : ∀ i j k l : ZMod 2, i * (j + k + l) + (i * (k + l) + j * i) = 0 := by decide
  -- On homogeneous `a`, `b`, `c`, `d` of parities `i`, `j`, `k`, `l`, by the cyclic symmetry, the
  -- splitting identity and graded commutativity,
  -- `∑ Ω_A(a, b ⋆_B c, d) = ± ∑ Ω_A(b ⋆_B c, d, a) = ± ∑ Ω_A(b ⋆_B a, c, d)`
  -- `= ± ∑ Ω_A(a ⋆_B b, c, d)`, and the three signs cancel.
  have hmem {i j k l : ZMod 2} {a b c d : M} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) (hc : c ∈ 𝒜 k)
      (hd : d ∈ 𝒜 l) :
      ∑ q ∈ S, Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) a b) c d =
        ∑ q ∈ S, Ω.coeff q.1 a (p.trilinearProduct (Ω.coeff q.2) b c) d := by
    have hcyc' : ∑ q ∈ S, Ω.coeff q.1 a (p.trilinearProduct (Ω.coeff q.2) b c) d =
        ((-1 : ℤˣ) ^ (i * (j + k + l))) •
          ∑ q ∈ S, Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) b c) d a := by
      rw [smul_sum]
      exact sum_congr rfl fun q _ =>
        hcyc q.1 i (j + k) l a ha _ (p.trilinearProduct_mem hp (hΩ q.2) rfl hb hc) d hd
    have hswap' : ∑ q ∈ S, Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) b a) c d =
        ((-1 : ℤˣ) ^ (j * i)) •
          ∑ q ∈ S, Ω.coeff q.1 (p.trilinearProduct (Ω.coeff q.2) a b) c d := by
      rw [smul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [p.trilinearProduct_apply_eq_neg_one_pow_smul (hswap q.2) hb ha, map_zsmul_unit,
        LinearMap.smul_apply, LinearMap.smul_apply]
    rw [hcyc', hsplit h j k l i b hb c hc d hd a ha, hswap']
    simp only [smul_smul, ← uzpow_add, hsign, uzpow_zero, one_smul]
  -- Both sides are bilinear in `(x, y)` and in `(z, w)`, so homogeneous elements suffice.
  have hext : ∑ q ∈ S, (p.trilinearProduct (Ω.coeff q.2)).compr₂ (Ω.coeff q.1) =
      ∑ q ∈ S, (LinearMap.llcomp R M M (M →ₗ[R] R) ∘ₗ Ω.coeff q.1).compl₂
        (p.trilinearProduct (Ω.coeff q.2)) :=
    DirectSum.decompose_lhom_ext₂ 𝒜 𝒜 fun i j a ha b hb =>
      DirectSum.decompose_lhom_ext₂ 𝒜 𝒜 fun k l c hc d hd => by
        simpa only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
          LinearMap.comp_apply, LinearMap.llcomp_apply] using hmem ha hb hc hd
  simpa only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.llcomp_apply] using congr($hext x y z w)

end SuperAssociativity

section StructureConstants

variable {ι₁ ι₂ ι₀ : Type*} [Finite ι₀] (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]
  (bV : Module.Basis ι₁ R V) (bW : Module.Basis ι₂ R W) (bM : Module.Basis ι₀ R M)

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)

/-- *The structure constants of the product* in bases {lean}`bV`, {lean}`bW` and {lean}`bM`: the
$`(i, j, k)` entry is the Novikov series of the {lean}`k`-th coordinates in {lean}`bM` of the
products of the basis vectors,
$`\sum_A q^A b^*_k(\operatorname{bV}(i) \star_A \operatorname{bW}(j))`, so that
$`\operatorname{bV}(i) \star \operatorname{bW}(j) = \sum_k M_{ijk} \operatorname{bM}(k)`. In the
left dual basis of a basis $`e` of {lean}`P` its coefficient at $`A` is
$`\Omega_A(\operatorname{bV}(i), \operatorname{bW}(j), e_k)`
({forward}`TauCeti.NovikovSeries.coeff_trilinearProductMatrix_leftDualBasis`). -/
def trilinearProductMatrix (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
    (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair] (bV : Module.Basis ι₁ R V) (bW : Module.Basis ι₂ R W)
    (bM : Module.Basis ι₀ R M) (i : ι₁) (j : ι₂) (k : ι₀) : NovikovSeries R H N :=
  basisCoords bM (Ω.trilinearProduct p (single 0 (bV i)) (single 0 (bW j))) k

/-- The coefficient of $`q^A` in a structure constant is the coordinate of the product $`\star_A` of
the basis vectors. -/
@[simp]
theorem coeff_trilinearProductMatrix (i : ι₁) (j : ι₂) (k : ι₀) (A : H) :
    (Ω.trilinearProductMatrix p bV bW bM i j k).coeff A =
      bM.repr (p.trilinearProduct (Ω.coeff A) (bV i) (bW j)) k := by
  rw [trilinearProductMatrix, coeff_basisCoords, coeff_trilinearProduct_single_zero_single_zero]

/-- *The structure constants in a left dual basis.* For the left dual basis $`e^k` of a basis
{lean}`e` of {lean}`P`, the coefficient of $`q^A` in the $`(i, j, k)` structure constant is the
value $`\Omega_A(\operatorname{bV}(i), \operatorname{bW}(j), e_k)` of the trilinear form:
$`\operatorname{bV}(i) \star \operatorname{bW}(j) = \sum_A q^A \sum_k \Omega_A(\operatorname{bV}(i), \operatorname{bW}(j), e_k) e^k`.
For the Poincaré pairing and the three-point Gromov–Witten forms this is the formula of the quantum
product through the left Poincaré duals. -/
theorem coeff_trilinearProductMatrix_leftDualBasis [DecidableEq ι₀] (e : Module.Basis ι₀ R P)
    (i : ι₁) (j : ι₂) (k : ι₀) (A : H) :
    (Ω.trilinearProductMatrix p bV bW (p.leftDualBasis e) i j k).coeff A =
      Ω.coeff A (bV i) (bW j) (e k) := by
  rw [coeff_trilinearProductMatrix, LinearMap.leftDualBasis_repr_apply,
    LinearMap.apply_trilinearProduct]

/-- *The index condition of the structure constants.* Let the basis vectors have degrees {lean}`dV`,
{lean}`dW` and {lean}`dP`, and let $`\Omega_A(\operatorname{bV}(i), \operatorname{bW}(j), e_l)`
vanish unless $`\operatorname{dV}(i) + \operatorname{dW}(j) + \operatorname{dP}(l) = n + \delta(A)`,
as for the three-point forms of a closed symplectic manifold of dimension {lean}`n` with
$`\delta A = 2 c_1(A)`. Then the structure constants in the left dual basis of {lean}`e` are
supported on the classes {lean}`A` with {lean}`dV i + dW j + dP k = n + δ A`. -/
theorem add_add_eq_of_mem_support_trilinearProductMatrix_leftDualBasis {Γ : Type*}
    [AddCommMonoid Γ] [DecidableEq ι₀] {dV : ι₁ → Γ} {dW : ι₂ → Γ} {dP : ι₀ → Γ} {δ : H → Γ} {n : Γ}
    (e : Module.Basis ι₀ R P)
    (hΩ : ∀ A i j l, Ω.coeff A (bV i) (bW j) (e l) ≠ 0 → dV i + dW j + dP l = n + δ A)
    {i : ι₁} {j : ι₂} {k : ι₀} {A : H}
    (hA : A ∈ (Ω.trilinearProductMatrix p bV bW (p.leftDualBasis e) i j k).support) :
    dV i + dW j + dP k = n + δ A := by
  refine hΩ A i j k ?_
  rw [← coeff_trilinearProductMatrix_leftDualBasis p bV bW Ω e]
  exact mem_support.1 hA

end AddZeroClass

section AddCommMonoid

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  [Fintype ι₁] [Fintype ι₂]

/-- *The product in coordinates.* In the coordinates of finite bases {lean}`bV`, {lean}`bW` and
{lean}`bM`, the product of two Novikov series is given by the structure constants:
$`(a \star b)_k = \sum_i \sum_j a_i b_j M_{ijk}`, products of Novikov series. Over the Novikov ring
the product is bilinear and the constant series of the basis vectors form a basis, so the product is
determined by the products of basis vectors. -/
theorem basisCoords_trilinearProduct (a : NovikovSeries V H N) (b : NovikovSeries W H N)
    (k : ι₀) :
    basisCoords bM (Ω.trilinearProduct p a b) k =
      ∑ i, ∑ j,
        basisCoords bV a i * basisCoords bW b j * Ω.trilinearProductMatrix p bV bW bM i j k := by
  let := module R V N
  let := module R W N
  let := module R M N
  have := Fintype.ofFinite ι₀
  have ha := (basis (N := N) bV).sum_repr a
  have hb := (basis (N := N) bW).sum_repr b
  simp only [basis_repr_apply, basis_apply] at ha hb
  conv_lhs => rw [← trilinearProductₗ_apply Ω p, ← ha, ← hb]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
    basisCoords_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trilinearProductMatrix, trilinearProductₗ_apply]
  ring

end AddCommMonoid

end StructureConstants

end NovikovSeries

end TauCeti
