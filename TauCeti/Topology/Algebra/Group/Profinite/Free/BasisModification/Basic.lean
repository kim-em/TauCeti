/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Deviation
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Pow
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Abelianization
public import TauCeti.Topology.Algebra.Group.Profinite.Free.DegreeOneForm
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Graded
import TauCeti.Topology.Algebra.Group.Profinite.Hopfian
import scripts.DocRoles

set_option doc.verso true

/-!
# Basis modifications of a free pro-$`p` group and the maps $`\delta`

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a finite
linearly ordered type $`X`, with canonical generators $`x_i =`
{name (full := TauCeti.freeProP.of)}`freeProP.of` $`i`, and let $`\lambda_k = \lambda_k(F)` be its
lower $`p`-series. A family $`w : X \to \lambda_m(F)` defines the *basis modification*
$`\theta_w : F \to F`, $`x_i \mapsto x_i \cdot w_i` ({forward}`TauCeti.freeProP.basisModification`).
It is congruent to the identity modulo $`\lambda_m`, so for a relator $`r \in \lambda_1(F)` it moves
$`r` inside its coset by the element $`r^{-1} \cdot \theta_w(r) \in \lambda_{m+1}(F)`, whose class
in $`gr_{m+1}(F)` is the graded deviation $`D_1 \rho` of $`\theta_w`
({name}`TauCeti.gradedDeviation`) on the class $`\rho \in gr_1(F)` of $`r`.

For $`m \ge 1` that class is given by the *basis-modification map*
{forward_lean}`δ = TauCeti.freeProP.basisModificationDelta`: writing $`\rho` in the standard basis
{name}`TauCeti.freeProP.degreeOneBasis` as
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]`, where $`\xi_i \in gr_0(F)` is
the class of $`x_i`, and writing $`\omega_i \in gr_m(F)` for the class of $`w_i`, the class of
$`r^{-1} \cdot \theta_w(r)` in $`gr_{m+1}(F)` is

  $`\delta(\omega) = \Sigma_i c_i (\pi \omega_i + \binom{p}{2} \cdot [\omega_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([\omega_i, \xi_k] - [\omega_k, \xi_i])`,

an $`\mathbb{F}_p`-linear function of the classes $`\omega_i` alone, and $`\mathbb{F}_p`-linear in
$`\rho` as well. The bracket part is the derivative of the commutator part of $`\rho` in the
direction $`\omega`, and for odd $`p` the $`p`-power part contributes $`\Sigma_i c_i \pi \omega_i`.
For $`p = 2` the $`p`-power part contributes in addition the brackets
$`\Sigma_i c_i [\omega_i, \xi_i]`: the square of $`x_i \cdot w_i` is
$`x_i^2 \cdot w_i^2 \cdot [w_i, x_i]` up to $`\lambda_{m+2}(F)`, and the commutator $`[w_i, x_i]`
lies in $`\lambda_{m+1}(F)` and may have a nonzero class in $`gr_{m+1}(F)`. That term is the trace,
in every degree, of the failure of additivity of $`\pi` on $`gr_0(F)` at $`p = 2`.

At level $`m = 0`, where $`\theta_w` is an arbitrary continuous endomorphism of $`F`, the class of
$`r^{-1} \cdot \theta_w(r)` in $`gr_1(F)` is still a function of the classes $`\omega_i \in gr_0(F)`
alone, but a quadratic one; that map and its polarization identity are in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.LevelZero`.

For $`p = 2` the normal-form arguments compare $`gr_j(F)` with the image of $`\delta` enlarged by
the span in $`gr_j(F)` of the iterated $`p`-powers $`\pi^j \xi_i` over a set $`S` of generators
({name}`TauCeti.freeProP.gradedPowIterSpan`). The *tail* $`T_j(\rho)`
({forward}`TauCeti.freeProP.basisModificationTail`) is the instance at the generators whose
coefficient $`c_i` in $`\rho` vanishes, which are the generators contributing no $`\pi`-term to
$`\delta`. For the dyadic relator $`x_1^2 x_2^{2^f} [x_2, x_3] \cdots` with $`f \ge 2` these are
$`x_2, \ldots, x_n`; for the even-rank relator $`x_1^{2+\alpha} [x_1, x_2] x_3^{2^f} \cdots` the
right index set is instead the complement of $`x_2`, which is not a tail.

Collecting the brackets of $`\delta` by their degree-$`m` entry gives the *partial derivatives*
$`\partial_i \rho \in gr_0(F)` ({forward}`TauCeti.freeProP.degreeOneDeriv`), the $`i`-th row of the
matrix $`(a_{ik})` completed skew-symmetrically with diagonal $`\binom{p}{2} c_i`, and the formula
$`\delta_{\rho}(\omega) = \pi (\Sigma_i c_i \omega_i) + \Sigma_i [\omega_i, \partial_i \rho]`. The
image of $`\delta_{\rho}` is then computed under the hypothesis that the derivatives
$`\partial_i \rho` span $`gr_0(F)`, which is the nondegeneracy of the form $`(a_{ik})` completed
with that diagonal, and holds for every Demushkin relator in normal form: the coordinates of
$`\partial_i \rho` in the basis of generator classes form the $`i`-th row of the matrix of the
degree-one form $`\operatorname{degreeOneForm}(\rho)` in the dual basis of the generators, so the
derivatives span exactly when that form is nondegenerate. The resulting image and span theorems are
in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Range`.

## Main definitions

* {forward}`TauCeti.freeProP.basisModification`: the endomorphism $`\theta_w : F \to F`,
  $`x_i \mapsto x_i \cdot w_i`.
* {forward}`TauCeti.freeProP.basisModificationEquiv`: for $`m \ge 1` and finite $`X`, the same map
  as a continuous automorphism of $`F`.
* {forward}`TauCeti.freeProP.basisModificationDelta`: for $`m \ge 1`, the $`\mathbb{F}_p`-bilinear
  map $`\delta : gr_1(F) \to gr_m(F)^X \to gr_{m+1}(F)`,
  $`(\rho, \omega) \mapsto \delta_{\rho}(\omega)`.
* {forward}`TauCeti.freeProP.basisModificationTail`: the tail $`T_j(\rho) \le gr_j(F)`, the span
  {name}`TauCeti.freeProP.gradedPowIterSpan` of the $`\pi^j \xi_i` with $`c_i = 0`.
* {forward}`TauCeti.freeProP.degreeOneDeriv`: the partial derivative
  $`\partial_i`, an $`\mathbb{F}_p`-linear map from $`gr_1(F)` to $`gr_0(F)`.

## Main results

* {forward}`TauCeti.freeProP.inv_mul_basisModification_mem_pLowerCentralSeries`: $`\theta_w` is
  congruent to the identity modulo $`\lambda_m(F)`.
* {forward}`TauCeti.freeProP.toAdd_exponentSum_basisModification`: the exponent vector of
  $`\theta_w g` is
  $`\Sigma_i \operatorname{exponentSum}(g)_i \cdot (e_i + \operatorname{exponentSum}(w_i))`.
* {forward}`TauCeti.freeProP.exponentSum_basisModification`: $`\theta_w` preserves the exponent
  vector of $`g` when $`w_i` lies in the closed commutator subgroup at every generator carrying a
  nonzero exponent of $`g`.
* {forward}`TauCeti.freeProP.gradedDeviation_basisModification`,
  {forward}`TauCeti.freeProP.gradedMk_inv_mul_basisModification`: the class of
  $`r^{-1} \cdot \theta_w(r)` in $`gr_{m+1}(F)` is $`\delta(\omega)`; in particular it depends only
  on the classes $`\omega_i`.
* {forward}`TauCeti.freeProP.finrank_basisModificationTail`: $`\dim T_j(\rho)` is the number of
  indices $`i` with $`c_i = 0`.
* {forward}`TauCeti.freeProP.basisModificationTail_succ`: $`\pi` carries $`T_j(\rho)` onto
  $`T_{j+1}(\rho)` for $`j \ge 1`.
* {forward}`TauCeti.freeProP.basisModificationDelta_eq_gradedPow_add_sum`,
  {forward}`TauCeti.freeProP.gradedPow_basisModificationDelta`:
  $`\delta_{\rho}(\omega) = \pi (\Sigma_i c_i \omega_i) + \Sigma_i [\omega_i, \partial_i \rho]`, and
  $`\pi (\delta_{\rho}(\omega)) = \delta_{\rho}(\pi \omega)`.
* {forward}`TauCeti.freeProP.exists_basisModificationDelta_smul_eq`,
  {forward}`TauCeti.freeProP.basisModificationDelta_smul_eq_gradedBracket_of_eq_zero`: on a family
  $`b \cdot v` proportional to one class, $`\delta_{\rho}(b \cdot v) = c \cdot \pi v + [v, y]` for
  $`y` in the span of the derivatives, and
  $`\delta_{\rho}(b \cdot v) = [v, \Sigma_i b_i \cdot \partial_i \rho]` when $`b` vanishes at the
  only generator carrying a $`p`-power coefficient.
* {forward}`TauCeti.freeProP.degreeZeroBasis_repr_degreeOneDeriv`,
  {forward}`TauCeti.freeProP.span_range_degreeOneDeriv_eq_top_iff_nondegenerate_degreeOneForm`: the
  coordinates of $`\partial_i \rho` are the $`i`-th row of the matrix of the degree-one form of
  $`\rho`, so the derivatives span $`gr_0(F)` exactly when that form is nondegenerate.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §3,
  Proposition 5 and the proof of Theorem 3.
-/

public section

namespace TauCeti.freeProP

open Subgroup Submodule
open scoped commutatorElement

universe u

variable {p : ℕ} {X : Type u} {m : ℕ}

/-! ### The basis modification $`x_i \mapsto x_i \cdot w_i` -/

/-- *The basis modification* $`\theta_w : F \to F`, $`x_i \mapsto x_i \cdot w_i`, of the free
pro-{lean}`p` group {forward_lean}`F = freeProP p X` by a family $`w : X \to \lambda_m(F)`. It is
congruent to the identity modulo $`\lambda_m(F)`
({forward}`TauCeti.freeProP.inv_mul_basisModification_mem_pLowerCentralSeries`). -/
noncomputable def basisModification (w : X → pLowerCentralSeries p (freeProP p X) m) :
    freeProP p X →ₜ* freeProP p X :=
  lift (isProP_freeProP p X) fun i ↦ of i * (w i : freeProP p X)

@[simp]
theorem basisModification_of (w : X → pLowerCentralSeries p (freeProP p X) m) (i : X) :
    basisModification w (of i) = of i * (w i : freeProP p X) :=
  lift_of _ _ i

/-- *Every continuous endomorphism of $`F` is a basis modification* at level $`0`, by the family
$`x_i^{-1} \cdot \varphi(x_i)`. -/
theorem eq_basisModification (φ : freeProP p X →ₜ* freeProP p X) :
    φ = basisModification fun i ↦
      (⟨(of i)⁻¹ * φ (of i), mem_pLowerCentralSeries_zero p _⟩ :
        pLowerCentralSeries p (freeProP p X) 0) :=
  hom_ext fun i ↦ by rw [basisModification_of, mul_inv_cancel_left]

/-- *The basis modification is congruent to the identity modulo $`\lambda_m(F)`.* -/
theorem inv_mul_basisModification_mem_pLowerCentralSeries
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    g⁻¹ * basisModification w g ∈ pLowerCentralSeries p (freeProP p X) m := by
  -- The quotient by the closed subgroup `λ_m(F)` is Hausdorff, so two continuous homomorphisms
  -- into it agreeing on the generators are equal.
  have h : (⟨QuotientGroup.mk' (pLowerCentralSeries p (freeProP p X) m),
        QuotientGroup.continuous_mk⟩ : freeProP p X →ₜ* _).comp (basisModification w) =
      ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ :=
    hom_ext fun i ↦ by
      rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, basisModification_of]
      exact QuotientGroup.mk_mul_of_mem _ (w i).property
  have hg : ((basisModification w g : freeProP p X) :
      freeProP p X ⧸ pLowerCentralSeries p (freeProP p X) m) = g :=
    DFunLike.congr_fun h g
  exact QuotientGroup.eq.mp hg.symm

/-! ### The basis modification as an automorphism -/

section Equiv

variable [Fact p.Prime] [Finite X]

/-- *The basis modification $`x_i \mapsto x_i \cdot w_i` by elements of $`\lambda_m(F)`, $`m \ge 1`,
as a continuous automorphism* of the free pro-{lean}`p` group of finite rank $`F`: the endomorphism
$`\theta_w` is congruent to the identity modulo $`\lambda_1(F) = \Phi(F)`, hence surjective by
Burnside's criterion, hence bijective by the Hopf property. Its underlying map is $`\theta_w`
({forward}`TauCeti.freeProP.basisModificationEquiv_apply`). -/
noncomputable def basisModificationEquiv (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) : freeProP p X ≃ₜ* freeProP p X :=
  (isTopologicallyFinitelyGenerated_freeProP p X).continuousMulEquivOfSurjective
    (f := (basisModification w).toMonoidHom) (basisModification w).continuous
    ((isProP_freeProP p X).surjective_of_forall_inv_mul_mem_pLowerCentralSeries_one
      (basisModification w).continuous fun g ↦
        pLowerCentralSeries_antitone hm (inv_mul_basisModification_mem_pLowerCentralSeries w g))

@[simp]
theorem basisModificationEquiv_apply (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    basisModificationEquiv hm w g = basisModification w g :=
  IsTopologicallyFinitelyGenerated.continuousMulEquivOfSurjective_apply _ _ _ g

/-- The inverse of the basis modification preserves every term of the lower {lean}`p`-series. -/
theorem basisModificationEquiv_symm_mem_pLowerCentralSeries (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) {k : ℕ} {g : freeProP p X}
    (hg : g ∈ pLowerCentralSeries p (freeProP p X) k) :
    (basisModificationEquiv hm w).symm g ∈ pLowerCentralSeries p (freeProP p X) k :=
  MonoidHom.map_pLowerCentralSeries_le
    ((basisModificationEquiv hm w).symm).toContinuousMonoidHom.toMonoidHom
    ((basisModificationEquiv hm w).symm).toContinuousMonoidHom.continuous k
    ⟨g, hg, rfl⟩

/-- *The inverse of the basis modification does not move the class of a relator in $`gr_1(F)`*:
$`\theta_w^{-1}(r) \equiv r \bmod \lambda_2(F)` for $`r \in \lambda_1(F)`, since $`\theta_w` is
congruent to the identity modulo $`\lambda_1(F)` and hence to the identity modulo $`\lambda_2(F)` on
$`\lambda_1(F)`. -/
theorem gradedMk_basisModificationEquiv_symm (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (r : pLowerCentralSeries p (freeProP p X) 1) :
    gradedMk p (freeProP p X) 1 ⟨(basisModificationEquiv hm w).symm r,
        basisModificationEquiv_symm_mem_pLowerCentralSeries hm w r.property⟩ =
      gradedMk p (freeProP p X) 1 r := by
  rw [gradedMk_eq_gradedMk_iff]
  refine QuotientGroup.eq.2 ?_
  have h : (r : freeProP p X)⁻¹ * basisModification w r ∈
      pLowerCentralSeries p (freeProP p X) 2 :=
    pLowerCentralSeries_antitone (by omega) (inv_mul_apply_mem_pLowerCentralSeries
      (basisModification w).toMonoidHom (basisModification w).continuous
      (inv_mul_basisModification_mem_pLowerCentralSeries w) r.property)
  have h' : ((basisModificationEquiv hm w).symm r)⁻¹ * r =
      (basisModificationEquiv hm w).symm ((r : freeProP p X)⁻¹ * basisModification w r) := by
    rw [map_mul, map_inv, ← basisModificationEquiv_apply hm w,
      (basisModificationEquiv hm w).symm_apply_apply]
  rw [h']
  exact basisModificationEquiv_symm_mem_pLowerCentralSeries hm w h

end Equiv

/-- *The deviation of the basis modification on a generator class* is the class of the modification:
$`D_0 \xi_i = \omega_i` in $`gr_m(F)`, where $`\xi_i` and $`\omega_i` are the classes of $`x_i` and
$`w_i`. -/
theorem gradedDeviation_basisModification_gradedMkZero_of
    (w : X → pLowerCentralSeries p (freeProP p X) m) (i : X) :
    gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
        (inv_mul_basisModification_mem_pLowerCentralSeries w) 0
        (gradedMkZero p (freeProP p X) (of i)) =
      gradedMk p (freeProP p X) m (w i) := by
  rw [gradedDeviation_gradedMkZero]
  congr 1
  exact Subtype.ext (by simp)

section ExponentSum

variable [Fact p.Prime]

/-- *The exponent vector of a basis modification.* For $`u = \operatorname{exponentSum}(g)`, the
exponent vector of $`\theta_w g` is $`\Sigma_i(u_i) \cdot (e_i + \operatorname{exponentSum}(w_i))`:
the generator $`x_i` contributes $`e_i` and its correction $`w_i` contributes
$`\operatorname{exponentSum}(w_i)`, each $`u_i` times. -/
@[simp]
theorem toAdd_exponentSum_basisModification [Fintype X] [DecidableEq X]
    (w : X → pLowerCentralSeries p (freeProP p X) m) (g : freeProP p X) :
    (exponentSum p X (basisModification w g)).toAdd =
      ∑ x, (exponentSum p X g).toAdd x • (Pi.single x 1 + (exponentSum p X (w x)).toAdd) := by
  have h := apply_eq_prod_padicPow_exponentSum p X (isProP_multiplicative_pi_padicInt p X)
    ((exponentSum p X).comp (basisModification w)) g
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h
  rw [h, toAdd_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.comp_apply, basisModification_of, map_mul, exponentSum_of,
    ← ofAdd_toAdd (exponentSum p X (w x)), ← ofAdd_add, IsProP.padicPow_ofAdd_pi, toAdd_ofAdd,
    toAdd_ofAdd]

/-- *A basis modification lying in the closed commutator subgroup at every generator carrying a
nonzero exponent preserves the exponent vector*: if $`w_i \in \operatorname{closure}[F, F]` for
every $`i` with $`\operatorname{exponentSum}(g)_i \ne 0`, then
$`\operatorname{exponentSum}(\theta_w(g)) = \operatorname{exponentSum}(g)`. -/
@[simp]
theorem exponentSum_basisModification [Finite X] (w : X → pLowerCentralSeries p (freeProP p X) m)
    {g : freeProP p X} (hw : ∀ i, (exponentSum p X g).toAdd i ≠ 0 →
      (w i : freeProP p X) ∈ (commutator (freeProP p X)).topologicalClosure) :
    exponentSum p X (basisModification w g) = exponentSum p X g := by
  cases nonempty_fintype X
  classical
  refine Multiplicative.toAdd.injective ?_
  -- Every correction term `exponentSum w_i` of `toAdd_exponentSum_basisModification` vanishes
  -- where it is weighted by a nonzero exponent.
  rw [toAdd_exponentSum_basisModification]
  conv_rhs => rw [← Finset.univ_sum_single (exponentSum p X g).toAdd]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (exponentSum p X g).toAdd x = 0
  · rw [hx, zero_smul, Pi.single_zero]
  · rw [(exponentSum_eq_one_iff p X _).mpr (hw x hx), toAdd_one, add_zero, ← Pi.single_smul,
      smul_eq_mul, mul_one]

/-- *A continuous endomorphism moving each generator carrying a nonzero exponent by an element of
the closed commutator subgroup preserves the exponent vector*: if
$`x_i^{-1} \cdot \varphi(x_i) \in \operatorname{closure}[F, F]` for every $`i` with
$`\operatorname{exponentSum}(g)_i \ne 0`, then
$`\operatorname{exponentSum}(\varphi(g)) = \operatorname{exponentSum}(g)`. -/
theorem exponentSum_apply_eq_of_forall_inv_mul_apply_mem [Finite X]
    (φ : freeProP p X →ₜ* freeProP p X) {g : freeProP p X}
    (hφ : ∀ i, (exponentSum p X g).toAdd i ≠ 0 →
      (of i)⁻¹ * φ (of i) ∈ (commutator (freeProP p X)).topologicalClosure) :
    exponentSum p X (φ g) = exponentSum p X g := by
  rw [congrArg (exponentSum p X) (DFunLike.congr_fun (eq_basisModification φ) g)]
  exact exponentSum_basisModification _ hφ

end ExponentSum

/-! ### The maps $`\delta` -/

section Delta

variable [Fact p.Prime] [LinearOrder X]

section

variable [Finite X]

variable (p X) in
/-- *The basis-modification map $`\delta`*, for $`m \ge 1`: the $`\mathbb{F}_p`-bilinear map
$`gr_1(F) \to gr_m(F)^X \to gr_{m+1}(F)` sending a class $`\rho \in gr_1(F)` and a family $`v` to

  $`\delta_{\rho}(v) = \Sigma_i c_i (\pi v_i + \binom{p}{2} \cdot [v_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([v_i, \xi_k] - [v_k, \xi_i])`

where $`c_i` and $`a_{ik}` are the coordinates of $`\rho` in the standard basis
{name}`TauCeti.freeProP.degreeOneBasis` of $`gr_1(F)`, that is
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]` with $`\xi_i \in gr_0(F)` the
class of $`x_i`. It is defined by its values on that basis
({forward}`TauCeti.freeProP.basisModificationDelta_degreeOneBasis_inl`,
{forward}`TauCeti.freeProP.basisModificationDelta_degreeOneBasis_inr`), and its value at a general
$`\rho` is {forward}`TauCeti.freeProP.basisModificationDelta_apply`. For a relator
$`r \in \lambda_1(F)` with class $`\rho`, and $`w : X \to \lambda_m(F)` with classes
$`v_i = \omega_i`, $`\delta_{\rho}(v)` is the class in $`gr_{m+1}(F)` of
$`r^{-1} \cdot \theta_w(r)`, the amount by which the basis modification $`\theta_w` moves $`r`
({forward}`TauCeti.freeProP.gradedMk_inv_mul_basisModification`). -/
noncomputable def basisModificationDelta (hm : 1 ≤ m) :
    gradedPiece p (freeProP p X) 1 →ₗ[ZMod p]
      (X → gradedPiece p (freeProP p X) m) →ₗ[ZMod p] gradedPiece p (freeProP p X) (m + 1) :=
  (degreeOneBasis p X).constr (ZMod p) <| Sum.elim
    (fun i ↦ ((gradedPowAddMonoidHom p (freeProP p X) hm).toZModLinearMap p +
        p.choose 2 • (gradedBracketLinear p (freeProP p X) m 0).flip
          (gradedMkZero p (freeProP p X) (of i))) ∘ₗ
      LinearMap.proj i)
    fun ij ↦ (gradedBracketLinear p (freeProP p X) m 0).flip
        (gradedMkZero p (freeProP p X) (of ij.val.2)) ∘ₗ LinearMap.proj ij.val.1 -
      (gradedBracketLinear p (freeProP p X) m 0).flip
        (gradedMkZero p (freeProP p X) (of ij.val.1)) ∘ₗ LinearMap.proj ij.val.2

/-- *The value of $`\delta` on a {lean}`p`-power basis vector*:
$`\delta_{\pi \xi_i}(v) = \pi v_i + \binom{p}{2} \cdot [v_i, \xi_i]`. -/
theorem basisModificationDelta_degreeOneBasis_inl (hm : 1 ≤ m) (i : X)
    (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm (degreeOneBasis p X (Sum.inl i)) v =
      gradedPow p (freeProP p X) m (v i) +
        p.choose 2 • gradedBracket p (freeProP p X) m 0 (v i)
          (gradedMkZero p (freeProP p X) (of i)) := by
  rw [basisModificationDelta, Module.Basis.constr_basis]
  simp

/-- *The value of $`\delta` on a bracket basis vector*:
$`\delta_{[\xi_i, \xi_k]}(v) = [v_i, \xi_k] - [v_k, \xi_i]`. -/
theorem basisModificationDelta_degreeOneBasis_inr (hm : 1 ≤ m)
    (ij : {ij : X × X // ij.1 < ij.2}) (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm (degreeOneBasis p X (Sum.inr ij)) v =
      gradedBracket p (freeProP p X) m 0 (v ij.val.1) (gradedMkZero p (freeProP p X)
          (of ij.val.2)) -
        gradedBracket p (freeProP p X) m 0 (v ij.val.2)
          (gradedMkZero p (freeProP p X) (of ij.val.1)) := by
  rw [basisModificationDelta, Module.Basis.constr_basis]
  simp

end

/-- *The value of $`\delta`*: with
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]`,
$`\delta_{\rho}(v) = \Sigma_i c_i (\pi v_i + \binom{p}{2} \cdot [v_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([v_i, \xi_k] - [v_k, \xi_i])`.
-/
theorem basisModificationDelta_apply [Fintype X] (hm : 1 ≤ m) (ρ : gradedPiece p (freeProP p X) 1)
    (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ v =
      ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) •
          (gradedPow p (freeProP p X) m (v i) +
            p.choose 2 • gradedBracket p (freeProP p X) m 0 (v i)
              (gradedMkZero p (freeProP p X) (of i))) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) m 0 (v ij.val.1)
              (gradedMkZero p (freeProP p X) (of ij.val.2)) -
            gradedBracket p (freeProP p X) m 0 (v ij.val.2)
              (gradedMkZero p (freeProP p X) (of ij.val.1))) := by
  conv_lhs => rw [← (degreeOneBasis p X).sum_repr ρ]
  simp only [Fintype.sum_sum_type, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, basisModificationDelta_degreeOneBasis_inl,
    basisModificationDelta_degreeOneBasis_inr]

variable [Finite X] in
/-- *The class of the moved relator is $`\delta_{\rho}(\omega)`.* For $`m \ge 1`,
$`w : X \to \lambda_m(F)` and $`\rho \in gr_1(F)`, the graded deviation of the basis modification
$`\theta_w` on {lean}`ρ` is $`\delta_{\rho}(\omega)`, where $`\omega_i \in gr_m(F)` is the class of
$`w_i`. -/
theorem gradedDeviation_basisModification (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m) (ρ : gradedPiece p (freeProP p X) 1) :
    gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
        (inv_mul_basisModification_mem_pLowerCentralSeries w) 1 ρ =
      basisModificationDelta p X hm ρ fun i ↦ gradedMk p (freeProP p X) m (w i) := by
  -- Both sides are linear in `ρ`, and they agree on the standard basis of `gr_1(F)` by the
  -- Leibniz rule and the `π`-compatibility of the deviation.
  have key : (gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
      (inv_mul_basisModification_mem_pLowerCentralSeries w) 1).toZModLinearMap p =
        (basisModificationDelta p X hm).flip fun i ↦ gradedMk p (freeProP p X) m (w i) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    rw [LinearMap.flip_apply, AddMonoidHom.coe_toZModLinearMap]
    rcases b with i | ij
    · rw [basisModificationDelta_degreeOneBasis_inl, degreeOneBasis_apply, degreeOneFamily_inl,
        gradedDeviation_gradedPow_zero, gradedDeviation_basisModification_gradedMkZero_of]
    · rw [basisModificationDelta_degreeOneBasis_inr, degreeOneBasis_apply, degreeOneFamily_inr,
        gradedDeviation_gradedBracket_zero _ _ _ hm,
        gradedDeviation_basisModification_gradedMkZero_of,
        gradedDeviation_basisModification_gradedMkZero_of]
  exact LinearMap.congr_fun key ρ

variable [Finite X] in
/-- *The basis modification $`\theta_w` moves a relator $`r \in \lambda_1(F)` by
$`\delta_{\rho}(\omega)`*: the class in $`gr_{m+1}(F)` of $`r^{-1} \cdot \theta_w(r)` is
$`\delta_{\rho}(\omega)`, for $`m \ge 1`, where $`\rho \in gr_1(F)` is the class of {lean}`r` and
$`\omega_i \in gr_m(F)` the class of $`w_i`. In particular that class depends only on the classes
$`\omega_i` of the modifications. -/
@[simp]
theorem gradedMk_inv_mul_basisModification (hm : 1 ≤ m)
    (w : X → pLowerCentralSeries p (freeProP p X) m)
    (r : pLowerCentralSeries p (freeProP p X) 1) :
    gradedMk p (freeProP p X) (m + 1) ⟨(r : freeProP p X)⁻¹ * basisModification w r,
        inv_mul_apply_mem_pLowerCentralSeries (basisModification w).toMonoidHom
          (basisModification w).continuous
          (inv_mul_basisModification_mem_pLowerCentralSeries w) r.property⟩ =
      basisModificationDelta p X hm (gradedMk p (freeProP p X) 1 r)
        fun i ↦ gradedMk p (freeProP p X) m (w i) := by
  have h := gradedDeviation_basisModification hm w (gradedMk p (freeProP p X) 1 r)
  rwa [gradedDeviation_gradedMk] at h

end Delta

/-! ### The partial derivatives $`\partial_i` -/

section Deriv

variable [Fact p.Prime] [LinearOrder X]

section

variable [Finite X]

variable (p X) in
/-- *The partial derivative $`\partial_i`* of a class in $`gr_1(F)`: the $`\mathbb{F}_p`-linear map
$`gr_1(F) \to gr_0(F)` given on the standard basis {name}`TauCeti.freeProP.degreeOneBasis` by
$`\partial_i (\pi \xi_i) = \binom{p}{2} \cdot \xi_i`, $`\partial_i (\pi \xi_j) = 0` for $`j \ne i`,
$`\partial_i [\xi_i, \xi_k] = \xi_k`, $`\partial_i [\xi_j, \xi_i] = -\xi_j` and
$`\partial_i [\xi_j, \xi_k] = 0` when $`i \notin \{j, k\}`. For
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{j<k} a_{jk} [\xi_j, \xi_k]` this is
$`\partial_i \rho = \binom{p}{2} c_i \cdot \xi_i + \Sigma_{k>i} a_{ik} \xi_k - \Sigma_{j<i} a_{ji} \xi_j`,
the {lean}`i`-th row of the matrix of the form $`(a_{jk})` completed skew-symmetrically, with
diagonal $`\binom{p}{2} c_i`, read as a vector of $`gr_0(F)`. The bracket terms of the
basis-modification map are $`\Sigma_i [v_i, \partial_i \rho]`
({forward}`TauCeti.freeProP.basisModificationDelta_eq_gradedPow_add_sum`). -/
noncomputable def degreeOneDeriv (i : X) :
    gradedPiece p (freeProP p X) 1 →ₗ[ZMod p] gradedPiece p (freeProP p X) 0 :=
  (degreeOneBasis p X).constr (ZMod p) <| Sum.elim
    (fun j ↦ if j = i then p.choose 2 • gradedMkZero p (freeProP p X) (of i) else 0)
    fun jk ↦ (if jk.val.1 = i then gradedMkZero p (freeProP p X) (of jk.val.2) else 0) -
      if jk.val.2 = i then gradedMkZero p (freeProP p X) (of jk.val.1) else 0

/-- $`\partial_i` on the {lean}`p`-power basis vectors:
$`\partial_i (\pi \xi_i) = \binom{p}{2} \cdot \xi_i` and $`\partial_i (\pi \xi_j) = 0` for
$`j \ne i`. -/
theorem degreeOneDeriv_degreeOneBasis_inl (i j : X) :
    degreeOneDeriv p X i (degreeOneBasis p X (Sum.inl j)) =
      if j = i then p.choose 2 • gradedMkZero p (freeProP p X) (of i) else 0 := by
  rw [degreeOneDeriv, Module.Basis.constr_basis, Sum.elim_inl]

/-- $`\partial_i` on the bracket basis vectors: $`\partial_i [\xi_j, \xi_k] = \xi_k` if $`j = i`,
$`-\xi_j` if $`k = i`, and $`0` otherwise, for $`j < k`. -/
theorem degreeOneDeriv_degreeOneBasis_inr (i : X) (jk : {ij : X × X // ij.1 < ij.2}) :
    degreeOneDeriv p X i (degreeOneBasis p X (Sum.inr jk)) =
      (if jk.val.1 = i then gradedMkZero p (freeProP p X) (of jk.val.2) else 0) -
        if jk.val.2 = i then gradedMkZero p (freeProP p X) (of jk.val.1) else 0 := by
  rw [degreeOneDeriv, Module.Basis.constr_basis, Sum.elim_inr]

/-- $`\partial_i (\pi \xi_i) = \binom{p}{2} \cdot \xi_i`. -/
theorem degreeOneDeriv_gradedPow_gradedMkZero_of_self (i : X) :
    degreeOneDeriv p X i (gradedPow p (freeProP p X) 0 (gradedMkZero p (freeProP p X) (of i))) =
      p.choose 2 • gradedMkZero p (freeProP p X) (of i) := by
  have h := degreeOneDeriv_degreeOneBasis_inl (p := p) i i
  rwa [degreeOneBasis_apply, degreeOneFamily_inl, ite_eq_left rfl] at h

/-- $`\partial_i (\pi \xi_j) = 0` for $`j \ne i`. -/
theorem degreeOneDeriv_gradedPow_gradedMkZero_of_of_ne {i j : X} (hji : j ≠ i) :
    degreeOneDeriv p X i (gradedPow p (freeProP p X) 0 (gradedMkZero p (freeProP p X) (of j))) =
      0 := by
  have h := degreeOneDeriv_degreeOneBasis_inl (p := p) i j
  rwa [degreeOneBasis_apply, degreeOneFamily_inl, ite_eq_right hji] at h

/-- The derivative of a bracket of generator classes, in either order. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero (i j k : X) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of k))) =
      (if j = i then gradedMkZero p (freeProP p X) (of k) else 0) -
        (if k = i then gradedMkZero p (freeProP p X) (of j) else 0) := by
  have h (a b : X) (hab : a < b) := degreeOneDeriv_degreeOneBasis_inr (p := p) i ⟨(a, b), hab⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simpa only [degreeOneBasis_apply, degreeOneFamily_inr] using h j k hjk
  · rw [gradedBracket_self, map_zero, sub_self]
  · have hs := gradedCast_gradedBracket_swap (gradedMkZero p (freeProP p X) (of k))
      (gradedMkZero p (freeProP p X) (of j))
    rw [gradedCast_rfl] at hs
    rw [hs, map_neg, neg_eq_iff_eq_neg, neg_sub]
    simpa only [degreeOneBasis_apply, degreeOneFamily_inr] using h k j hkj

/-- $`\partial_i [\xi_i, \xi_k] = \xi_k` for $`i \ne k`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_left {i k : X} (hik : i ≠ k) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of i)) (gradedMkZero p (freeProP p X) (of k))) =
      gradedMkZero p (freeProP p X) (of k) := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_left rfl, ite_eq_right hik.symm, sub_zero]

/-- $`\partial_i [\xi_j, \xi_i] = -\xi_j` for $`j \ne i`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_right {i j : X} (hji : j ≠ i) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of i))) =
      -gradedMkZero p (freeProP p X) (of j) := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_right hji, ite_eq_left rfl, zero_sub]

/-- $`\partial_i [\xi_j, \xi_k] = 0` for $`i \notin \{j, k\}`. -/
theorem degreeOneDeriv_gradedBracket_gradedMkZero_of_of_ne {i j k : X} (hj : j ≠ i)
    (hk : k ≠ i) :
    degreeOneDeriv p X i (gradedBracket p (freeProP p X) 0 0
        (gradedMkZero p (freeProP p X) (of j)) (gradedMkZero p (freeProP p X) (of k))) = 0 := by
  rw [degreeOneDeriv_gradedBracket_gradedMkZero,
    ite_eq_right hj, ite_eq_right hk, sub_zero]

/-- *A class with spanning derivatives, in rank two.* In {forward_lean}`F = freeProP p (Fin 2)` the
derivatives of the bracket class $`[\xi_0, \xi_1]` are $`\partial_0 = \xi_1` and
$`\partial_1 = -\xi_0`, which span $`gr_0(F)`. This is the class of the surface relation
$`(x_1, x_2)` of $`\mathbb{Z}_p \times \mathbb{Z}_p`. -/
theorem span_range_degreeOneDeriv_gradedBracket_gradedMkZero_fin_two :
    span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p (Fin 2) i
      (gradedBracket p (freeProP p (Fin 2)) 0 0 (gradedMkZero p (freeProP p (Fin 2)) (of 0))
        (gradedMkZero p (freeProP p (Fin 2)) (of 1)))) = ⊤ := by
  have h0 := Submodule.subset_span (R := ZMod p) (Set.mem_range_self
    (f := fun i ↦ degreeOneDeriv p (Fin 2) i (gradedBracket p (freeProP p (Fin 2)) 0 0
      (gradedMkZero p (freeProP p (Fin 2)) (of 0)) (gradedMkZero p (freeProP p (Fin 2)) (of 1))))
    (1 : Fin 2))
  have h1 := Submodule.subset_span (R := ZMod p) (Set.mem_range_self
    (f := fun i ↦ degreeOneDeriv p (Fin 2) i (gradedBracket p (freeProP p (Fin 2)) 0 0
      (gradedMkZero p (freeProP p (Fin 2)) (of 0)) (gradedMkZero p (freeProP p (Fin 2)) (of 1))))
    (0 : Fin 2))
  rw [degreeOneDeriv_gradedBracket_gradedMkZero_of_right (show (0 : Fin 2) ≠ 1 by decide)] at h0
  rw [degreeOneDeriv_gradedBracket_gradedMkZero_of_left (show (0 : Fin 2) ≠ 1 by decide)] at h1
  rw [eq_top_iff, ← span_gradedMkZero_image_eq_top
    ((isTopologicallyFinitelyGenerated_freeProP p (Fin 2)).isOpen_pLowerCentralSeries Fact.out 1)
    (topologicalClosure_closure_range_of_eq_top p (Fin 2)), Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  revert i
  exact Fin.forall_fin_two.mpr ⟨neg_mem_iff.mp h0, h1⟩

end

/-- *The basis-modification map through the partial derivatives*: for $`m \ge 1`,
$`\delta_{\rho}(v) = \pi (\Sigma_i c_i \cdot v_i) + \Sigma_i [v_i, \partial_i \rho]`, where $`c_i`
is the coefficient of $`\pi \xi_i` in {lean}`ρ`. The {lean}`p`-power part of {lean}`ρ` contributes
the single {lean}`p`-power $`\pi (\Sigma_i c_i v_i)`, and all brackets are collected in the
derivatives. -/
theorem basisModificationDelta_eq_gradedPow_add_sum [Fintype X] (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (v : X → gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ v =
      gradedPow p (freeProP p X) m (∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) • v i) +
        ∑ i, gradedBracket p (freeProP p X) m 0 (v i) (degreeOneDeriv p X i ρ) := by
  -- Both sides are linear in `ρ`; compare them on the standard basis of `gr_1(F)`.
  have key : (basisModificationDelta p X hm).flip v =
      (gradedPowAddMonoidHom p (freeProP p X) hm).toZModLinearMap p ∘ₗ
          (∑ i, (FunLike.evalLinearMap _ _ (Sum.inl i) ∘ₗ (degreeOneBasis p
              X).repr.toLinearMap).smulRight
            (v i)) +
        ∑ i, gradedBracketLinear p (freeProP p X) m 0 (v i) ∘ₗ degreeOneDeriv p X i := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    simp only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
          FunLike.evalLinearMap_apply,
      AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply, gradedBracketLinear_apply,
      Finsupp.single_apply]
    rcases b with j | jk
    · rw [basisModificationDelta_degreeOneBasis_inl]
      simp only [Sum.inl.injEq, ite_smul, one_smul, zero_smul,
        degreeOneDeriv_degreeOneBasis_inl]
      congr 1
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij])
          (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl]
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij), map_zero])
          (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl, map_nsmul]
    · rw [basisModificationDelta_degreeOneBasis_inr]
      simp only [reduceCtorEq, ite_false, zero_smul, Finset.sum_const_zero, gradedPow_zero,
        zero_add, degreeOneDeriv_degreeOneBasis_inr, map_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single jk.val.1 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
      · rw [Finset.sum_eq_single jk.val.2 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have h := LinearMap.congr_fun key ρ
  simpa only [LinearMap.flip_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply, gradedBracketLinear_apply]
    using h

/-- *$`\delta` on a family proportional to a single class*: for $`b : X \to \mathbb{F}_p` and
$`v \in gr_m(F)`,
$`\delta_{\rho}(b \cdot v) = (\Sigma_i b_i c_i) \cdot \pi v + [v, \Sigma_i b_i \cdot \partial_i \rho]`.
-/
theorem basisModificationDelta_smul [Fintype X] (hm : 1 ≤ m) (ρ : gradedPiece p (freeProP p X) 1)
    (b : X → ZMod p) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      (∑ i, b i * (degreeOneBasis p X).repr ρ (Sum.inl i)) • gradedPow p (freeProP p X) m v +
        gradedBracket p (freeProP p X) m 0 v (∑ i, b i • degreeOneDeriv p X i ρ) := by
  rw [basisModificationDelta_eq_gradedPow_add_sum]
  congr 1
  · have h : ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) • b i • v =
        (∑ i, b i * (degreeOneBasis p X).repr ρ (Sum.inl i)) • v := by
      simp only [smul_smul, Finset.sum_smul, mul_comm]
    rw [h, ← gradedPowAddMonoidHom_apply hm, ← AddMonoidHom.coe_toZModLinearMap p,
      map_smul, AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply]
  · simp only [← gradedBracketLinear_apply, map_sum, map_smul, LinearMap.smul_apply]

variable [Finite X] in
/-- *$`\delta` on a family supported at one generator*: for $`v \in gr_m(F)`,
$`\delta_{\rho}(\operatorname{single}(i, v)) = c_i \cdot \pi v + [v, \partial_i \rho]`, where $`c_i`
is the coefficient of $`\pi \xi_i` in {lean}`ρ`. -/
@[simp]
theorem basisModificationDelta_single [DecidableEq X] (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (i : X) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (Pi.single i v) =
      (degreeOneBasis p X).repr ρ (Sum.inl i) • gradedPow p (freeProP p X) m v +
        gradedBracket p (freeProP p X) m 0 v (degreeOneDeriv p X i ρ) := by
  cases nonempty_fintype X
  -- `single i v` is the proportional family with indicator coefficients `single i 1`.
  have h : (Pi.single i v : X → gradedPiece p (freeProP p X) m) =
      fun j ↦ Pi.single (M := fun _ ↦ ZMod p) i 1 j • v := by
    funext j
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul]
  rw [h, basisModificationDelta_smul]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [Finite X] in
/-- *$`\delta_{\rho}` realizes brackets with the span of the partial derivatives up to a multiple of
$`\pi v`.* For $`v \in gr_m(F)` and {lean}`y` in the span of the $`\partial_i \rho` there are
coefficients $`b : X \to \mathbb{F}_p` and a scalar $`c` with
$`\delta_{\rho}(b \cdot v) = c \cdot \pi v + [v, y]`, namely $`b` with
$`\Sigma_i b_i \cdot \partial_i \rho = y` and $`c = \Sigma_i b_i c_i`. -/
theorem exists_basisModificationDelta_smul_eq (hm : 1 ≤ m) {ρ : gradedPiece p (freeProP p X) 1}
    (v : gradedPiece p (freeProP p X) m) {y : gradedPiece p (freeProP p X) 0}
    (hy : y ∈ span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ)) :
    ∃ (b : X → ZMod p) (c : ZMod p), basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      c • gradedPow p (freeProP p X) m v + gradedBracket p (freeProP p X) m 0 v y := by
  cases nonempty_fintype X
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp hy
  exact ⟨b, _, by rw [basisModificationDelta_smul, hb]⟩

/-- *$`\delta_{\rho}` on a family proportional to {lean}`v` and vanishing at the {lean}`p`-power
generator*: if $`x_{i_0}` is the only generator whose coefficient $`c_i` of $`\pi \xi_i` in
{lean}`ρ` may be nonzero and {lean}`b i₀ = 0`, then
$`\delta_{\rho}(b \cdot v) = [v, \Sigma_i b_i \cdot \partial_i \rho]` has no {lean}`p`-power term.
-/
theorem basisModificationDelta_smul_eq_gradedBracket_of_eq_zero [Fintype X] (hm : 1 ≤ m)
    {ρ : gradedPiece p (freeProP p X) 1} {i₀ : X}
    (hc : ∀ i, i ≠ i₀ → (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) {b : X → ZMod p}
    (hb : b i₀ = 0) (v : gradedPiece p (freeProP p X) m) :
    basisModificationDelta p X hm ρ (fun i ↦ b i • v) =
      gradedBracket p (freeProP p X) m 0 v (∑ i, b i • degreeOneDeriv p X i ρ) := by
  rw [basisModificationDelta_smul, Finset.sum_eq_zero, zero_smul, zero_add]
  intro i _
  by_cases hi : i = i₀
  · rw [hi, hb, zero_mul]
  · rw [hc i hi, mul_zero]

variable [Finite X] in
/-- *Naturality of $`\delta` under $`\pi`*: for $`m \ge 1`,
$`\pi (\delta_{\rho}(v)) = \delta_{\rho}(\pi v)`, where $`\delta_{\rho}` on the left is the map in
degree {lean}`m` and on the right the map in degree $`m + 1`. -/
theorem gradedPow_basisModificationDelta (hm : 1 ≤ m)
    (ρ : gradedPiece p (freeProP p X) 1) (v : X → gradedPiece p (freeProP p X) m) :
    gradedPow p (freeProP p X) (m + 1) (basisModificationDelta p X hm ρ v) =
      basisModificationDelta p X (m := m + 1) (by omega) ρ
        fun i ↦ gradedPow p (freeProP p X) m (v i) := by
  cases nonempty_fintype X
  rw [basisModificationDelta_eq_gradedPow_add_sum, basisModificationDelta_eq_gradedPow_add_sum,
    gradedPow_add_of_one_le (by omega)]
  congr 1
  · congr 1
    rw [← gradedPowAddMonoidHom_apply hm, ← AddMonoidHom.coe_toZModLinearMap p, map_sum]
    simp only [map_smul, AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply]
  · rw [← gradedPowAddMonoidHom_apply (by omega : 1 ≤ m + 1), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradedPowAddMonoidHom_apply, gradedPow_gradedBracket_left_zero hm]

end Deriv

/-! ### The derivatives and the degree-one form -/

section DerivForm

variable [Fact p.Prime] [Finite X] [LinearOrder X]

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the continuous
-- dual is an additive group over the module structure of `ZMod p` on itself.
attribute [local instance 2000] Ring.toAddCommGroup

/-- *The coordinates of the partial derivatives are the matrix of the degree-one form*: the
{lean}`k`-th coordinate of $`\partial_i \rho` in the basis of generator classes of $`gr_0(F)` is
$`B_{\rho}(\chi_i, \chi_k)`, the $`(i, k)` entry of the matrix of the degree-one form of {lean}`ρ`
in the dual basis of the generators. -/
@[simp]
theorem degreeZeroBasis_repr_degreeOneDeriv (ρ : gradedPiece p (freeProP p X) 1) (i k : X) :
    (degreeZeroBasis p X).repr (degreeOneDeriv p X i ρ) k =
      degreeOneForm ρ (dualBasis p X i) (dualBasis p X k) := by
  -- Both sides are linear in `ρ`; compare them on the standard basis of `gr_1(F)`, where both are
  -- read off the coordinates of the basis vector.
  have key : (degreeZeroBasis p X).coord k ∘ₗ degreeOneDeriv p X i =
      ((degreeOneForm (p := p) (X := X)).flip (dualBasis p X i)).flip (dualBasis p X k) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rcases b with j | ⟨⟨a, b⟩, hab⟩
    · rw [degreeOneDeriv_degreeOneBasis_inl]
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [degreeOneForm_dualBasis_of_lt _ hik, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;>
          simp_all [hik.ne]
      · rw [degreeOneForm_dualBasis_self, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;> simp_all
      · rw [degreeOneForm_dualBasis_of_gt _ hki, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;>
          simp_all [hki.ne']
    · dsimp only at hab
      rw [degreeOneDeriv_degreeOneBasis_inr, map_sub]
      simp only [Module.Basis.coord_apply]
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [degreeOneForm_dualBasis_of_lt _ hik, Module.Basis.repr_self]
        -- If `b = i` then `a < b = i < k`, so the coordinate of `ξ_a` at `k` vanishes.
        have hak : b = i → a ≠ k := fun hb ha ↦ ((hab.trans_eq hb).trans hik).ne ha
        split_ifs <;> subst_vars <;>
          simp_all [Finsupp.single_apply, hik.ne, @eq_comm _ k]
      · rw [degreeOneForm_dualBasis_self, Module.Basis.repr_self]
        split_ifs <;> subst_vars <;> simp_all
      · rw [degreeOneForm_dualBasis_of_gt _ hki, Module.Basis.repr_self]
        -- If `a = i` then `k < i = a < b`, so the coordinate of `ξ_b` at `k` vanishes.
        have hbk : a = i → b ≠ k := fun ha hb ↦ ((hki.trans_eq ha.symm).trans hab).ne hb.symm
        split_ifs <;> subst_vars <;>
          simp_all [Finsupp.single_apply, hki.ne', @eq_comm _ k]
  have := LinearMap.congr_fun key ρ
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, Module.Basis.coord_apply] using this

/-- *The partial derivatives span $`gr_0(F)` exactly when the degree-one form is nondegenerate.* The
coordinates of $`\partial_i \rho` form the $`i`-th row of the matrix of $`B_{\rho}` in the dual
basis of the generators, so the derivatives span exactly when that matrix is invertible. This is the
spanning hypothesis of the span statements below, and it holds for every Demushkin relator. -/
theorem span_range_degreeOneDeriv_eq_top_iff_nondegenerate_degreeOneForm
    (ρ : gradedPiece p (freeProP p X) 1) :
    span (ZMod p) (Set.range fun i ↦ degreeOneDeriv p X i ρ) = ⊤ ↔
      (degreeOneForm ρ).Nondegenerate := by
  cases nonempty_fintype X
  set M := LinearMap.BilinForm.toMatrix (dualBasis p X) (degreeOneForm ρ) with hM
  -- The derivatives span exactly when `b ↦ Σ_i b_i ∂_i ρ` is onto, and in the coordinates of the
  -- generator classes that map is `b ↦ b ᵥ* M`.
  have hD : ⇑(Fintype.linearCombination (ZMod p) fun i ↦ degreeOneDeriv p X i ρ) =
      (degreeZeroBasis p X).equivFun.symm ∘ M.vecMul := by
    funext b
    apply (degreeZeroBasis p X).equivFun.injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
    ext k
    rw [Module.Basis.equivFun_apply, Fintype.linearCombination_apply, map_sum,
      sum_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, degreeZeroBasis_repr_degreeOneDeriv, hM,
      LinearMap.BilinForm.toMatrix_apply]
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top, hD,
    Function.Surjective.of_comp_iff' (degreeZeroBasis p X).equivFun.symm.bijective,
    Matrix.vecMul_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (dualBasis p X)]

end DerivForm

/-! ### The tails $`T_j` -/

section Tail

variable [Fact p.Prime] [Finite X] [LinearOrder X]

variable (p X) in
/-- *The tail $`T_j(\rho)`* of a class $`\rho \in gr_1(F)`: the span
{name}`TauCeti.freeProP.gradedPowIterSpan` in $`gr_j(F)` of the iterated {lean}`p`-powers
$`\pi^j \xi_i` of the generator classes $`\xi_i \in gr_0(F)`, over the indices $`i` whose
coefficient $`c_i` of $`\pi \xi_i` in {lean}`ρ`, in the standard basis
{name}`TauCeti.freeProP.degreeOneBasis`, vanishes. For the class {lean}`ρ` of a relator these are
the generators contributing no $`\pi`-term to the basis-modification map
{name}`TauCeti.freeProP.basisModificationDelta`. The vectors $`\pi^j \xi_i` are linearly
independent, so $`T_j(\rho)` has dimension the number of such indices
({forward}`TauCeti.freeProP.finrank_basisModificationTail`), and above degree zero $`\pi` carries
$`T_j(\rho)` onto $`T_{j+1}(\rho)` ({forward}`TauCeti.freeProP.basisModificationTail_succ`). -/
noncomputable def basisModificationTail (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    Submodule (ZMod p) (gradedPiece p (freeProP p X) j) :=
  gradedPowIterSpan p X {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} j

/-- The defining equation of {name}`TauCeti.freeProP.basisModificationTail`: the tail is the span of
the {lean}`p`-power classes over the indices whose coefficient in {lean}`ρ` vanishes. -/
theorem basisModificationTail_def (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    basisModificationTail p X ρ j =
      gradedPowIterSpan p X {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} j :=
  (rfl)

/-- An iterated power $`\pi^j \xi_i` belongs to $`T_j(\rho)` when its coefficient $`c_i` in
{lean}`ρ` vanishes. -/
theorem gradedPowIter_mem_basisModificationTail {ρ : gradedPiece p (freeProP p X) 1} {i : X}
    (hi : (degreeOneBasis p X).repr ρ (Sum.inl i) = 0) (j : ℕ) :
    gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈
      basisModificationTail p X ρ j := by
  rw [basisModificationTail_def]
  exact gradedPowIter_mem_gradedPowIterSpan_iff.2 hi

/-- A submodule contains $`T_j(\rho)` if and only if it contains every generator $`\pi^j \xi_i`
whose coefficient $`c_i` in {lean}`ρ` vanishes. -/
@[simp]
theorem basisModificationTail_le_iff {ρ : gradedPiece p (freeProP p X) 1} {j : ℕ}
    {W : Submodule (ZMod p) (gradedPiece p (freeProP p X) j)} :
    basisModificationTail p X ρ j ≤ W ↔ ∀ i, (degreeOneBasis p X).repr ρ (Sum.inl i) = 0 →
      gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈ W := by
  simp only [basisModificationTail_def, gradedPowIterSpan_le_iff, Set.mem_ofPred_eq]

section

attribute [local instance] Fintype.ofFinite

/-- *Membership in the tail*: the elements of $`T_j(\rho)` are the linear combinations of the
$`\pi^j \xi_i` over the indices $`i` with $`c_i = 0`, the instance of
{name}`TauCeti.freeProP.mem_gradedPowIterSpan_iff` at the index set of the tail. -/
theorem mem_basisModificationTail_iff {ρ : gradedPiece p (freeProP p X) 1} {j : ℕ}
    {v : gradedPiece p (freeProP p X) j} :
    v ∈ basisModificationTail p X ρ j ↔
      ∃ c : {i : X // (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} → ZMod p,
        ∑ i, c i • gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of (i : X))) =
          v := by
  rw [basisModificationTail_def]
  exact mem_gradedPowIterSpan_iff (p := p) (S := {i | (degreeOneBasis p X).repr ρ (Sum.inl i) = 0})

end

/-- *$`\pi` carries the tail onto the next tail above degree zero*: for $`j \ge 1`,
$`T_{j+1}(\rho) = \pi(T_j(\rho))`, since $`\pi` is additive on $`gr_j(F)` and
$`\pi (\pi^j \xi_i) = \pi^{j+1} \xi_i`. -/
theorem basisModificationTail_succ (ρ : gradedPiece p (freeProP p X) 1) {j : ℕ} (hj : 1 ≤ j) :
    basisModificationTail p X ρ (j + 1) =
      (basisModificationTail p X ρ j).map
        ((gradedPowAddMonoidHom p (freeProP p X) hj).toZModLinearMap p) := by
  rw [basisModificationTail_def, basisModificationTail_def]
  exact gradedPowIterSpan_succ _ hj

/-- *The dimension of the tail*: $`\dim T_j(\rho)` is the number of indices $`i` whose coefficient
$`c_i` of $`\pi \xi_i` in {lean}`ρ` vanishes, because the $`\pi^j \xi_i` are linearly independent
({name}`TauCeti.freeProP.linearIndependent_gradedPowIter_gradedMkZero_of`). -/
theorem finrank_basisModificationTail (ρ : gradedPiece p (freeProP p X) 1) (j : ℕ) :
    Module.finrank (ZMod p) (basisModificationTail p X ρ j) =
      Nat.card {i : X // (degreeOneBasis p X).repr ρ (Sum.inl i) = 0} := by
  rw [basisModificationTail_def]
  exact finrank_gradedPowIterSpan _ j

end Tail

end TauCeti.freeProP
