/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of multiplication on the symmetric functions

For a symmetric function $`f` the *skewing operator* $`f^{\perp}` on the ring $`\Lambda_R` of
symmetric functions is
$`f^{\perp} g = (\langle f, \cdot\rangle \otimes \operatorname{id})(\Delta g)`, with $`\Delta` the
comultiplication and $`\langle \cdot, \cdot \rangle` the Hall inner product. Since $`\Delta` is
adjoint to the multiplication ({name}`TauCeti.SymmetricFunction.hallInner_mul`), $`f^{\perp}` is the
adjoint of multiplication by $`f`: $`\langle f^{\perp} g, h\rangle = \langle g, f h\rangle`, and
this property determines it, the Hall inner product being nondegenerate.

Every property of $`f \mapsto f^{\perp}` below is read off this adjointness. It is an algebra
homomorphism from $`\Lambda_R` to the endomorphisms of $`\Lambda_R`
({forward}`TauCeti.SymmetricFunction.skew`), whose image commutes since $`\Lambda_R` is commutative.
It lowers degrees by $`n` for $`f` of degree $`n`. It satisfies the Leibniz rule
$`f^{\perp}(g h) = \sum (f_1^{\perp} g)(f_2^{\perp} h)` for $`\Delta f = \sum f_1 \otimes f_2`,
because $`\Delta` is multiplicative. For a primitive $`f`, such as a power sum $`p_n` with
$`n \ge 1`, this makes $`f^{\perp}` a derivation. For primitive $`f` and $`p`, moreover,
$`f^{\perp} p = \langle f, p\rangle`, so the commutator of $`f^{\perp}` with multiplication by $`p`
is multiplication by the scalar $`\langle f, p\rangle`. Since the involution $`\omega` is a ring
automorphism and an isometry, it conjugates $`f^{\perp}` into $`(\omega f)^{\perp}`. Since
$`f^{\perp}` is the matrix coefficient map of $`\langle f, \cdot\rangle` for $`\Lambda_R` as a
comodule over itself, coassociativity gives
$`\Delta(f^{\perp} x) = (f^{\perp} \otimes \operatorname{id})(\Delta x)`, and by cocommutativity
also $`(\operatorname{id} \otimes f^{\perp})(\Delta x)`, while
$`\varepsilon(f^{\perp} x) = \langle f, x\rangle`.

Since $`\Delta(h_n) = \sum_{a + b = n} h_a \otimes h_b`, skewing $`h_n` gives
$`f^{\perp} h_n = \sum \langle f, h_a\rangle h_b`, and likewise for $`e_n`. The $`h_a` are
orthonormal, as are the $`e_a`, while $`\langle e_a, h_b\rangle = \delta_{ab}` for $`a \le 1` and
vanishes for $`a \ge 2`. This gives $`h_i^{\perp} h_n = h_{n - i}`, $`e_i^{\perp} e_n = e_{n - i}`,
and $`e_i^{\perp} h_n = h_{n - i}`, $`h_i^{\perp} e_n = e_{n - i}` for $`i \le 1` and $`0` for
$`i \ge 2`, with $`h_k = e_k = 0` for $`k < 0` ({name}`TauCeti.SymmetricFunction.hsymmInt`,
{name}`TauCeti.SymmetricFunction.esymmInt`). Written as the operator identity
$`f^{\perp} \circ x = \sum (f_1^{\perp} x) \circ f_2^{\perp}`, the Leibniz rule turns these values
into commutation rules between skewing and multiplication:
$`h_m^{\perp} \circ h_n = \sum_{k \ge 0} h_{n - k} \circ h_{m - k}^{\perp}` and, for $`m \ge 1`,
$`e_m^{\perp} \circ h_n = h_n \circ e_m^{\perp} + h_{n - 1} \circ e_{m - 1}^{\perp}`, together with
their images $`e_m^{\perp} \circ e_n = \sum_{k \ge 0} e_{n - k} \circ e_{m - k}^{\perp}` and
$`h_m^{\perp} \circ e_n = e_n \circ h_m^{\perp} + e_{n - 1} \circ h_{m - 1}^{\perp}` under
$`\omega`. Here $`h_j` and $`e_j` on the left of a composition stand for multiplication by them.

Finally, since $`\langle h_{\rho}, m_{\mu}\rangle = \delta_{\rho\mu}`, skewing a monomial symmetric
function $`m_{\mu}` by $`h_k`, for $`k \ge 1`, removes one part $`k` from $`\mu`:
$`h_k^{\perp} m_{\mu} = m_{\nu}` when the parts of $`\mu` are those of $`\nu` together with one part
$`k`, and $`h_k^{\perp} m_{\mu} = 0` when $`\mu` has no part $`k`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.skew` applied to $`R`: the algebra homomorphism
  $`f \mapsto f^{\perp}` from $`\Lambda_R` to $`\operatorname{End}_R(\Lambda_R)`.

## Main results

* {forward}`TauCeti.SymmetricFunction.skew_apply`:
  $`f^{\perp} g = (\langle f, \cdot\rangle \otimes \operatorname{id})(\Delta g)`.
* {forward}`TauCeti.SymmetricFunction.hallInner_skew`:
  $`\langle f^{\perp} g, h\rangle = \langle g, f h\rangle`.
* {forward}`TauCeti.SymmetricFunction.eq_skew_iff`: an endomorphism $`\varphi` is $`f^{\perp}`
  exactly when $`\langle\varphi g, h\rangle = \langle g, f h\rangle` for all $`g` and $`h`.
* {forward}`TauCeti.SymmetricFunction.commute_skew`: the operators $`f^{\perp}` commute with each
  other.
* {forward}`TauCeti.SymmetricFunction.skew_of_of_apply_eq_zero`: for $`f` of degree $`n` and $`g` of
  degree $`m`, $`f^{\perp} g` has no component in degrees other than $`m - n`.
* {forward}`TauCeti.SymmetricFunction.skew_of_apply_of_eq_sum`: for $`f` of degree $`r` and $`g` of
  degree $`n + r`, $`f^{\perp} g = \sum_{\nu} \langle g, f s_{\nu}\rangle s_{\nu}` over the
  partitions $`\nu` of $`n`.
* {forward}`TauCeti.SymmetricFunction.skew_of_of_eq_zero_of_lt`,
  {forward}`TauCeti.SymmetricFunction.of_skew_of_of_apply`: for $`f` of degree $`n` and $`g` of
  degree $`m`, $`f^{\perp} g = 0` when $`m < n`, and $`f^{\perp} g` is its component in degree
  $`m - n`.
* {forward}`TauCeti.SymmetricFunction.exists_forall_skew_of_eq_zero`: $`f^{\perp} g = 0` for every
  $`f` of large enough degree.
* {forward}`TauCeti.SymmetricFunction.equivFinsuppOfBasisLeft_comul`,
  {forward}`TauCeti.SymmetricFunction.comul_eq_sum_tmul_skew`: the coefficient of
  $`s_{\mu} \otimes \cdot` in $`\Delta x` is $`s_{\mu}^{\perp} x`, so
  $`\Delta x = \sum_{\mu} s_{\mu} \otimes s_{\mu}^{\perp} x`.
* {forward}`TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor`,
  {forward}`TauCeti.SymmetricFunction.comul_skew_apply_eq_lTensor`:
  $`\Delta(f^{\perp} x) = (f^{\perp} \otimes \operatorname{id})(\Delta x)` and
  $`\Delta(f^{\perp} x) = (\operatorname{id} \otimes f^{\perp})(\Delta x)`.
* {forward}`TauCeti.SymmetricFunction.counit_skew_apply`:
  $`\varepsilon(f^{\perp} x) = \langle f, x\rangle`.
* {forward}`TauCeti.SymmetricFunction.skew_apply_mul`: the Leibniz rule
  $`f^{\perp}(g h) = \sum (f_1^{\perp} g)(f_2^{\perp} h)`.
* {forward}`TauCeti.SymmetricFunction.skew_apply_mul_of_isPrimitiveElem`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stablePsum_apply_mul`: skewing by a primitive element,
  such as a positive power sum $`p_n`, is a derivation.
* {forward}`TauCeti.SymmetricFunction.skew_apply_of_isPrimitiveElem`:
  $`f^{\perp} p = \varepsilon(f) p + \langle f, p\rangle` for a primitive $`p`.
* {forward}`TauCeti.SymmetricFunction.skew_comp_mulLeft_sub_mulLeft_comp_skew`: for primitive $`f`
  and $`p`, $`f^{\perp} \circ p - p \circ f^{\perp}` is multiplication by $`\langle f, p\rangle`.
* {forward}`TauCeti.SymmetricFunction.omega_skew_apply`:
  $`\omega(f^{\perp} g) = (\omega f)^{\perp}(\omega g)`.
* {forward}`TauCeti.SymmetricFunction.skew_comp_mulLeft`: the Leibniz rule as the operator identity
  $`f^{\perp} \circ x = \sum (f_1^{\perp} x) \circ f_2^{\perp}`.
* {forward}`TauCeti.SymmetricFunction.skew_apply_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_apply_of_stableEsymm`:
  $`f^{\perp} h_n = \sum \langle f, h_a\rangle h_b` and
  $`f^{\perp} e_n = \sum \langle f, e_a\rangle e_b`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableEsymm`: the values of
  $`h_i^{\perp}` and $`e_i^{\perp}` on $`h_n` and $`e_n`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableHsymm`: the
  commutation rules $`h_m^{\perp} \circ h_n = \sum_{k \ge 0} h_{n - k} \circ h_{m - k}^{\perp}` and
  $`e_m^{\perp} \circ h_n = h_n \circ e_m^{\perp} + h_{n - 1} \circ e_{m - 1}^{\perp}` for
  $`m \ge 1`; {forward}`TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableEsymm`: their images
  under $`\omega`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableMsymm`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableMsymm_eq_zero`:
  $`h_k^{\perp} m_{\mu}` is $`m_{\nu}` for $`\nu` the partition $`\mu` with one part $`k` removed,
  and $`0` when $`\mu` has no part $`k`.
* {forward}`TauCeti.SymmetricFunction.coeff_specialization_succ`: reading the last variable of a
  specialization through $`h_k^{\perp}`,
  $`x(y_0, \ldots, y_{d-1}, t) = \sum_k (h_k^{\perp} x)(y_0, \ldots, y_{d-1}) t^k`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Example 3: the adjoint $`f^{\perp}` of multiplication by $`f`.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, Definition 2.8.1: skewing operators.
-/

public section

open DirectSum Finset TensorProduct

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The endomorphism $`g \mapsto (\langle f, \cdot\rangle \otimes id)(\Delta g)`, before it is
bundled in {lean}`f`. -/
private noncomputable def skewAux (f : SymmetricFunction R) : Module.End R (SymmetricFunction R) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ (hallInner R f).rTensor _ ∘ₗ Coalgebra.comul

private theorem hallInner_skewAux (f g h : SymmetricFunction R) :
    hallInner R (skewAux f g) h = hallInner R g (f * h) := by
  rw [hallInner_comm g, hallInner_mul, skewAux, LinearMap.comp_apply, LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) g using TensorProduct.inductionOn with
  | tmul u v =>
    simp [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_comm v h, mul_comm]
  | add t t' ht ht' => rw [map_add, map_add, map_add, LinearMap.add_apply, ht, ht', map_add]

/-- Two endomorphisms of $`\Lambda_R` with the same Hall inner products are equal. -/
private theorem ext_hallInner {φ ψ : Module.End R (SymmetricFunction R)}
    (h : ∀ g k, hallInner R (φ g) k = hallInner R (ψ g) k) : φ = ψ :=
  LinearMap.ext fun g => hallInner_injective (LinearMap.ext (h g))

variable (R) in
/-- *The skewing operators*: the algebra homomorphism sending a symmetric function $`f` to the
adjoint $`f^{\perp}` of multiplication by $`f`, given by
$`f^{\perp} g = (\langle f, \cdot\rangle \otimes \operatorname{id})(\Delta g)`
({forward}`TauCeti.SymmetricFunction.skew_apply`) and characterized by
$`\langle f^{\perp} g, h\rangle = \langle g, f h\rangle`
({forward}`TauCeti.SymmetricFunction.hallInner_skew`). -/
noncomputable def skew : SymmetricFunction R →ₐ[R] Module.End R (SymmetricFunction R) where
  toFun := skewAux
  map_one' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_mul' f f' := ext_hallInner fun g k => by
    simp only [hallInner_skewAux, mul_apply_eq_comp]
    ring_nf
  map_zero' := ext_hallInner fun g k => by simp [hallInner_skewAux]
  map_add' f f' := ext_hallInner fun g k => by simp [hallInner_skewAux, add_mul]
  commutes' r := ext_hallInner fun g k => by
    simp [hallInner_skewAux, Algebra.algebraMap_eq_smul_one]

/-- *The skewing operator of {lean}`f` is
$`g \mapsto (\langle f, \cdot\rangle \otimes id)(\Delta g)`.* -/
theorem skew_apply (f g : SymmetricFunction R) :
    skew R f g = TensorProduct.lid R _ ((hallInner R f).rTensor _ (Coalgebra.comul g)) :=
  (rfl)

/-- *The skewing operator of {lean}`f` is the adjoint of multiplication by {lean}`f`*:
$`\langle f^{\perp} g, h\rangle = \langle g, f h\rangle`. -/
@[simp]
theorem hallInner_skew (f g h : SymmetricFunction R) :
    hallInner R (skew R f g) h = hallInner R g (f * h) :=
  hallInner_skewAux f g h

/-- *Adjointness determines the skewing operator*: an endomorphism {lean}`φ` of $`\Lambda_R` is
{lean}`f^⊥` exactly when $`\langle\varphi g, h\rangle = \langle g, f h\rangle` for all $`g` and
$`h`. -/
theorem eq_skew_iff {f : SymmetricFunction R} {φ : Module.End R (SymmetricFunction R)} :
    φ = skew R f ↔ ∀ g h, hallInner R (φ g) h = hallInner R g (f * h) := by
  refine ⟨fun hφ g h => hφ ▸ hallInner_skew f g h, fun hφ => ext_hallInner fun g k => ?_⟩
  rw [hφ, hallInner_skew]

/-- *The skewing operators commute with each other.* -/
theorem commute_skew (f g : SymmetricFunction R) : Commute (skew R f) (skew R g) :=
  (Commute.all f g).map (skew R)

/-- *Skewing by a function of degree {lean}`n` lowers degrees by {lean}`n`*: for {lean}`f` of degree
{lean}`n` and {lean}`g` of degree {lean}`m`, the component of $`f^{\perp} g` in degree {lean}`k`
vanishes unless $`k + n = m`. In particular $`f^{\perp} g = 0` when $`m < n`. -/
theorem skew_of_of_apply_eq_zero {n m k : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) (h : k + n ≠ m) :
    skew R (of _ n f) (of _ m g) k = 0 := by
  refine (stableSchurBasis R k).ext_elem fun μ => ?_
  rw [map_zero, _root_.zero_apply, ← hallInner_of_stableSchur_right, hallInner_skew, of_mul_of,
    hallInner_of_of_of_ne (by omega)]

/-- *Skewing by a function of larger degree gives zero*: for {lean}`f` of degree {lean}`n` and
{lean}`g` of degree $`m < n`, $`f^{\perp} g = 0`. -/
theorem skew_of_of_eq_zero_of_lt {n m : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) (h : m < n) : skew R (of _ n f) (of _ m g) = 0 :=
  DirectSum.ext fun _ => skew_of_of_apply_eq_zero f g (by omega)

/-- *Skewing a homogeneous function gives its component of degree $`m - n`*: for {lean}`f` of degree
{lean}`n` and {lean}`g` of degree {lean}`m`, the component of $`f^{\perp} g` in degree $`m - n`,
placed back in $`\Lambda_R`, is $`f^{\perp} g`. -/
@[simp]
theorem of_skew_of_of_apply {n m : ℕ} (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) :
    of _ (m - n) (skew R (of _ n f) (of _ m g) (m - n)) = skew R (of _ n f) (of _ m g) := by
  by_cases hnm : n ≤ m
  · refine DirectSum.ext fun k => ?_
    by_cases hk : m - n = k
    · subst hk
      rw [of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm hk), skew_of_of_apply_eq_zero f g (by omega)]
  · rw [skew_of_of_eq_zero_of_lt f g (by omega), DirectSum.zero_apply, map_zero]

/-- *Skewing by functions of large degree vanishes*: every symmetric function {lean}`g` has an $`N`,
one past its largest degree, such that $`f^{\perp} g = 0` for every $`f` of degree $`n \ge N`. -/
theorem exists_forall_skew_of_eq_zero (g : SymmetricFunction R) :
    ∃ N, ∀ n, N ≤ n → ∀ f : stableSymmetricSubmodule R n, skew R (of _ n f) g = 0 := by
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ f => map_zero _⟩
  | of m g => exact ⟨m + 1, fun n hn f => skew_of_of_eq_zero_of_lt f g (by omega)⟩
  | add g g' hg hg' =>
    obtain ⟨N, hN⟩ := hg
    obtain ⟨N', hN'⟩ := hg'
    exact ⟨max N N', fun n hn f => by
      rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩

/-- *Skewing a homogeneous symmetric function, in Schur coordinates*: for {lean}`f` of degree
{lean}`r` and {lean}`g` of degree $`m = n + r`,
$`f^{\perp} g = \sum_{\nu} \langle g, f s_{\nu}\rangle s_{\nu}`, the sum running over the partitions
$`\nu` of {lean}`n`. -/
theorem skew_of_apply_of_eq_sum {n r m : ℕ} (f : stableSymmetricSubmodule R r)
    (g : stableSymmetricSubmodule R m) (h : n + r = m) :
    skew R (of _ r f) (of _ m g) =
      ∑ ν : n.Partition, hallInner R (of _ m g) (of _ r f * of _ n (stableSchur R ν)) •
        of _ n (stableSchur R ν) := by
  refine hallInner_injective ((schurBasis R).ext fun ⟨k, κ⟩ => ?_)
  simp only [schurBasis_apply, hallInner_skew, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  by_cases hk : n = k
  · subst hk
    simp [Finsupp.single_apply]
  · simp [of_mul_of, hallInner_of_of_of_ne hk, hallInner_of_of_of_ne (by omega : m ≠ r + k)]

/-- *The Schur coordinates of the coproduct*: the coefficient of $`s_{\mu} \otimes \cdot` in
$`\Delta x` is $`s_{\mu}^{\perp} x`, since the {lean}`μ`-th coordinate functional of the Schur basis
is $`\langle s_{\mu}, \cdot\rangle`. -/
theorem equivFinsuppOfBasisLeft_comul (x : SymmetricFunction R) (μ : Σ n : ℕ, n.Partition) :
    equivFinsuppOfBasisLeft (schurBasis R) (Coalgebra.comul x) μ = skew R (schurBasis R μ) x := by
  have hcoord : (schurBasis R).coord μ = hallInner R (schurBasis R μ) := LinearMap.ext fun y => by
    rw [Module.Basis.coord_apply, hallInner_def, Module.Basis.toDual_apply_right]
  rw [equivFinsuppOfBasisLeft_apply, hcoord, ← skew_apply]

/-- *The coproduct in Schur coordinates of the first factor*:
$`\Delta x = \sum_{\mu} s_{\mu} \otimes s_{\mu}^{\perp} x`, the sum running over any finite set
{lean}`S` of partitions outside of which $`s_{\mu}^{\perp} x` vanishes. This is the coproduct
formula $`\Delta s_{\lambda} = \sum_{\mu} s_{\mu} \otimes s_{\lambda/\mu}` of Macdonald, Chapter I,
(5.10), for $`x = s_{\lambda}`. -/
theorem comul_eq_sum_tmul_skew (x : SymmetricFunction R) {S : Finset (Σ n : ℕ, n.Partition)}
    (hS : ∀ μ ∉ S, skew R (schurBasis R μ) x = 0) :
    Coalgebra.comul x = ∑ μ ∈ S, schurBasis R μ ⊗ₜ[R] skew R (schurBasis R μ) x := by
  classical
  have hsupp : (equivFinsuppOfBasisLeft (schurBasis R) (Coalgebra.comul x)).support ⊆ S :=
    fun μ hμ => by_contra fun h => Finsupp.mem_support_iff.1 hμ <| by
      rw [equivFinsuppOfBasisLeft_comul, hS μ h]
  rw [← (equivFinsuppOfBasisLeft (schurBasis R)).symm_apply_apply (Coalgebra.comul x),
    equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_of_support_subset _ hsupp _
      fun _ _ => tmul_zero _ _]
  simp only [equivFinsuppOfBasisLeft_comul]

/-- The skewing operator {lean}`f^⊥` is the matrix coefficient map of $`\langle f, \cdot\rangle` for
the regular comodule $`\Lambda_R` over itself, whose coaction is $`\Delta`. -/
private theorem skew_eq_matrixCoefficientLinear (f : SymmetricFunction R) :
    skew R f = Comodule.matrixCoefficientLinear (C := SymmetricFunction R) (hallInner R f) :=
  LinearMap.ext fun g => by
    rw [skew_apply, Comodule.matrixCoefficientLinear_apply, Comodule.matrixCoefficient_def,
      Comodule.instSelf_coact, LinearMap.rTensor_def]

/-- *Skewing commutes with the coproduct, in the first factor*:
$`\Delta(f^{\perp} x) = (f^{\perp} \otimes \operatorname{id})(\Delta x)`. This is coassociativity,
in the form of the comultiplication formula {name}`TauCeti.Comodule.comul_matrixCoefficient` for
matrix coefficients of the regular comodule. -/
theorem comul_skew_apply_eq_rTensor (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (skew R f x) = (skew R f).rTensor _ (Coalgebra.comul x) := by
  rw [skew_eq_matrixCoefficientLinear, Comodule.matrixCoefficientLinear_apply,
    Comodule.comul_matrixCoefficient, Comodule.instSelf_coact, LinearMap.rTensor_def]

/-- *Skewing commutes with the coproduct, in the second factor*:
$`\Delta(f^{\perp} x) = (\operatorname{id} \otimes f^{\perp})(\Delta x)`, which follows from
{name}`TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor` since $`\Delta` is cocommutative. -/
theorem comul_skew_apply_eq_lTensor (f x : SymmetricFunction R) :
    Coalgebra.comul (R := R) (skew R f x) = (skew R f).lTensor _ (Coalgebra.comul x) := by
  rw [← Coalgebra.comm_comul R (skew R f x), comul_skew_apply_eq_rTensor, ← LinearMap.lTensor_comm,
    Coalgebra.comm_comul]

/-- *The counit of a skewed symmetric function*: $`\varepsilon(f^{\perp} x) = \langle f, x\rangle`,
the counit formula {name}`TauCeti.Comodule.counit_matrixCoefficient` for matrix coefficients of the
regular comodule.
-/
@[simp]
theorem counit_skew_apply (f x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (skew R f x) = hallInner R f x := by
  rw [skew_eq_matrixCoefficientLinear, Comodule.matrixCoefficientLinear_apply,
    Comodule.counit_matrixCoefficient]

/-- Pairing with $`g \otimes h` turns multiplication by $`a \otimes b` into skewing by {lean}`a` and
{lean}`b`:
$`\langle g \otimes h, (a \otimes b) t\rangle = \langle a^{\perp} g \otimes b^{\perp} h, t\rangle`.
-/
private theorem tmul_hallInner_tmul_mul (a b g h : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (g ⊗ₜ h) ((a ⊗ₜ b) * t) =
      (hallInner R).tmul (hallInner R) (skew R a g ⊗ₜ skew R b h) t := by
  induction t using TensorProduct.inductionOn with
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
      LinearMap.BilinForm.tensorDistrib_tmul, hallInner_skew, hallInner_skew]
  | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht']

/-- *The Leibniz rule for skewing operators*:
$`f^{\perp}(g h) = \sum (f_1^{\perp} g)(f_2^{\perp} h)` for any representation
$`\Delta f = \sum f_1 \otimes f_2` of the coproduct of {lean}`f`. -/
theorem skew_apply_mul {ι : Type*} {f : SymmetricFunction R} (𝓡 : Coalgebra.Repr R f ι)
    (g h : SymmetricFunction R) :
    skew R f (g * h) = ∑ i ∈ 𝓡.index, skew R (𝓡.left i) g * skew R (𝓡.right i) h := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_mul, Bialgebra.comul_mul, ← 𝓡.eq, Finset.sum_mul, map_sum,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tmul_hallInner_tmul_mul, ← hallInner_mul]

/-- *Skewing by a primitive element is a derivation*: if {lean}`f` is primitive, that is
$`\varepsilon(f) = 0` and $`\Delta f = 1 \otimes f + f \otimes 1`, then
$`f^{\perp}(g h) = (f^{\perp} g) h + g (f^{\perp} h)`. -/
theorem skew_apply_mul_of_isPrimitiveElem {f : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (g h : SymmetricFunction R) :
    skew R f (g * h) = skew R f g * h + g * skew R f h := by
  let 𝓡 : Coalgebra.Repr R f (Fin 2) :=
    { index := Finset.univ
      left := ![1, f]
      right := ![f, 1]
      eq := by simp [Fin.sum_univ_two, hf.comul_eq_tmul_add_tmul] }
  rw [skew_apply_mul 𝓡, Fin.sum_univ_two, add_comm]
  simp [𝓡]

/-- *Skewing by a positive power sum is a derivation*:
$`p_n^{\perp}(g h) = (p_n^{\perp} g) h + g (p_n^{\perp} h)` for $`n \ne 0`. -/
theorem skew_of_stablePsum_apply_mul {n : ℕ} (hn : n ≠ 0) (g h : SymmetricFunction R) :
    skew R (of _ n (stablePsum R hn)) (g * h) =
      skew R (of _ n (stablePsum R hn)) g * h + g * skew R (of _ n (stablePsum R hn)) h :=
  skew_apply_mul_of_isPrimitiveElem (isPrimitiveElem_of_stablePsum R hn) g h

/-- *Skewing a primitive element*: if {lean}`p` is primitive, then
$`f^{\perp} p = \varepsilon(f) p + \langle f, p\rangle`, since
$`\langle p, f k\rangle = \langle f \otimes k, 1 \otimes p + p \otimes 1\rangle = \varepsilon(f) \langle k, p\rangle + \langle f, p\rangle \varepsilon(k)`.
-/
theorem skew_apply_of_isPrimitiveElem (f : SymmetricFunction R) {p : SymmetricFunction R}
    (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f p = Coalgebra.counit (R := R) f • p + hallInner R f p • 1 := by
  refine hallInner_injective (LinearMap.ext fun k => ?_)
  rw [hallInner_skew, hallInner_comm, hallInner_mul, hp.comul_eq_tmul_add_tmul]
  simp only [map_add, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_one_left,
    hallInner_one_right, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hallInner_comm k p]
  ring

/-- *The commutator of skewing and multiplication by primitive elements*: for primitive {lean}`f`
and {lean}`p`, $`f^{\perp} \circ p - p \circ f^{\perp}` is multiplication by the scalar
$`\langle f, p\rangle`, where {lean}`p` stands for multiplication by {lean}`p`. -/
theorem skew_comp_mulLeft_sub_mulLeft_comp_skew {f p : SymmetricFunction R}
    (hf : Bialgebra.IsPrimitiveElem R f) (hp : Bialgebra.IsPrimitiveElem R p) :
    skew R f ∘ₗ LinearMap.mulLeft R p - LinearMap.mulLeft R p ∘ₗ skew R f =
      hallInner R f p • LinearMap.id := by
  ext g
  simp [skew_apply_mul_of_isPrimitiveElem hf, skew_apply_of_isPrimitiveElem f hp,
    hf.counit_eq_zero]

/-- *$`\omega` conjugates skewing operators*: $`\omega(f^{\perp} g) = (\omega f)^{\perp}(\omega g)`
for all symmetric functions {lean}`f` and {lean}`g`. -/
theorem omega_skew_apply (f g : SymmetricFunction R) :
    omega R (skew R f g) = skew R (omega R f) (omega R g) := by
  refine hallInner_injective (LinearMap.ext fun h => ?_)
  calc hallInner R (omega R (skew R f g)) h
      = hallInner R g (f * omega R h) := by
        rw [← hallInner_omega_omega, omega_omega, hallInner_skew]
    _ = hallInner R (skew R (omega R f) (omega R g)) h := by
        rw [hallInner_skew, ← hallInner_omega_omega, map_mul, omega_omega]

/-- *The Leibniz rule as an operator identity*:
$`f^{\perp} \circ x = \sum (f_1^{\perp} x) \circ f_2^{\perp}` for any representation
$`\Delta f = \sum f_1 \otimes f_2` of the coproduct of {lean}`f`, where {lean}`x` and
$`f_1^{\perp} x` stand for multiplication by them. -/
theorem skew_comp_mulLeft {ι : Type*} {f : SymmetricFunction R} (𝓡 : Coalgebra.Repr R f ι)
    (x : SymmetricFunction R) :
    skew R f ∘ₗ LinearMap.mulLeft R x =
      ∑ i ∈ 𝓡.index, LinearMap.mulLeft R (skew R (𝓡.left i) x) ∘ₗ skew R (𝓡.right i) := by
  ext g
  simp [skew_apply_mul 𝓡]

/-! ### Skewing by complete homogeneous and elementary symmetric functions -/

/-- *Skewing a complete homogeneous symmetric function*:
$`f^{\perp} h_n = \sum_{a + b = n} \langle f, h_a\rangle h_b`, since
$`\Delta(h_n) = \sum_{a + b = n} h_a \otimes h_b`. -/
theorem skew_apply_of_stableHsymm (f : SymmetricFunction R) (n : ℕ) :
    skew R f (of _ n (stableHsymm R n)) = ∑ p ∈ antidiagonal n,
      hallInner R f (of _ p.1 (stableHsymm R p.1)) • of _ p.2 (stableHsymm R p.2) := by
  simp [skew_apply]

/-- *Skewing an elementary symmetric function*:
$`f^{\perp} e_n = \sum_{a + b = n} \langle f, e_a\rangle e_b`, since
$`\Delta(e_n) = \sum_{a + b = n} e_a \otimes e_b`. -/
theorem skew_apply_of_stableEsymm (f : SymmetricFunction R) (n : ℕ) :
    skew R f (of _ n (stableEsymm R n)) = ∑ p ∈ antidiagonal n,
      hallInner R f (of _ p.1 (stableEsymm R p.1)) • of _ p.2 (stableEsymm R p.2) := by
  simp [skew_apply]

/-- *$`h_i^{\perp} h_n = h_{n - i}`*, with $`h_k = 0` for $`k < 0`. -/
@[simp]
theorem skew_of_stableHsymm_apply_of_stableHsymm (i n : ℕ) :
    skew R (of _ i (stableHsymm R i)) (of _ n (stableHsymm R n)) = hsymmInt R (n - i) := by
  simp [skew_apply_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hsymmInt_natCast_sub, ite_smul]

/-- *$`e_i^{\perp} e_n = e_{n - i}`*, with $`e_k = 0` for $`k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_of_stableEsymm (i n : ℕ) :
    skew R (of _ i (stableEsymm R i)) (of _ n (stableEsymm R n)) = esymmInt R (n - i) := by
  simp [skew_apply_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    esymmInt_natCast_sub, ite_smul]

/-- *$`e_i^{\perp} h_n` is $`h_{n - i}` for $`i \le 1`, and $`0` for $`i \ge 2`*, with $`h_k = 0`
for $`k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_of_stableHsymm (i n : ℕ) :
    skew R (of _ i (stableEsymm R i)) (of _ n (stableHsymm R n)) =
      if i ≤ 1 then hsymmInt R (n - i) else 0 := by
  split_ifs with hi <;>
    simp [skew_apply_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      hsymmInt_natCast_sub, ite_smul, hi]

/-- *$`e_i^{\perp} h_k` is $`h_{k - i}` for $`i \le 1`, and $`0` for $`i \ge 2`*, for an integer
{lean}`k`, with $`h_k = 0` for $`k < 0`. -/
@[simp]
theorem skew_of_stableEsymm_apply_hsymmInt (i : ℕ) (k : ℤ) :
    skew R (of _ i (stableEsymm R i)) (hsymmInt R k) =
      if i ≤ 1 then hsymmInt R (k - i) else 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [hsymmInt_of_neg hk, hsymmInt_of_neg (show k - i < 0 by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hsymmInt_natCast, skew_of_stableEsymm_apply_of_stableHsymm]

/-- *$`h_i^{\perp} e_n` is $`e_{n - i}` for $`i \le 1`, and $`0` for $`i \ge 2`*, with $`e_k = 0`
for $`k < 0`. -/
@[simp]
theorem skew_of_stableHsymm_apply_of_stableEsymm (i n : ℕ) :
    skew R (of _ i (stableHsymm R i)) (of _ n (stableEsymm R n)) =
      if i ≤ 1 then esymmInt R (n - i) else 0 := by
  split_ifs with hi <;>
    simp [skew_apply_of_stableEsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      esymmInt_natCast_sub, ite_smul, hi]

/-- The Leibniz rule for $`h_m^{\perp}`:
$`h_m^{\perp} \circ x = \sum_{a + b = m} (h_a^{\perp} x) \circ h_b^{\perp}`. -/
private theorem skew_of_stableHsymm_comp_mulLeft (m : ℕ) (x : SymmetricFunction R) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R x =
      ∑ p ∈ antidiagonal m, LinearMap.mulLeft R (skew R (of _ p.1 (stableHsymm R p.1)) x) ∘ₗ
        skew R (of _ p.2 (stableHsymm R p.2)) :=
  skew_comp_mulLeft ⟨_, _, _, (comul_of_stableHsymm R m).symm⟩ x

/-- The Leibniz rule for $`e_m^{\perp}`:
$`e_m^{\perp} \circ x = \sum_{a + b = m} (e_a^{\perp} x) \circ e_b^{\perp}`. -/
private theorem skew_of_stableEsymm_comp_mulLeft (m : ℕ) (x : SymmetricFunction R) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R x =
      ∑ p ∈ antidiagonal m, LinearMap.mulLeft R (skew R (of _ p.1 (stableEsymm R p.1)) x) ∘ₗ
        skew R (of _ p.2 (stableEsymm R p.2)) :=
  skew_comp_mulLeft ⟨_, _, _, (comul_of_stableEsymm R m).symm⟩ x

/-- *The commutation rule of $`h_m^{\perp}` with multiplication by $`h_n`*:
$`h_m^{\perp} \circ h_n = \sum_{k \ge 0} h_{n - k} \circ h_{m - k}^{\perp}`, with $`h_j = 0` for
$`j < 0`, where $`h_j` on the left of a composition stands for multiplication by $`h_j`. -/
theorem skew_of_stableHsymm_comp_mulLeft_of_stableHsymm (m n : ℕ) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableHsymm R n)) =
      ∑ k ∈ range (m + 1),
        LinearMap.mulLeft R (hsymmInt R (n - k)) ∘ₗ
          skew R (of _ (m - k) (stableHsymm R (m - k))) := by
  rw [skew_of_stableHsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- *The commutation rule of $`e_m^{\perp}` with multiplication by $`e_n`*, the image of
{name}`TauCeti.SymmetricFunction.skew_of_stableHsymm_comp_mulLeft_of_stableHsymm` under $`\omega`:
$`e_m^{\perp} \circ e_n = \sum_{k \ge 0} e_{n - k} \circ e_{m - k}^{\perp}`, with $`e_j = 0` for
$`j < 0`. -/
theorem skew_of_stableEsymm_comp_mulLeft_of_stableEsymm (m n : ℕ) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableEsymm R n)) =
      ∑ k ∈ range (m + 1),
        LinearMap.mulLeft R (esymmInt R (n - k)) ∘ₗ
          skew R (of _ (m - k) (stableEsymm R (m - k))) := by
  rw [skew_of_stableEsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- *The commutation rule of $`e_m^{\perp}` with multiplication by $`h_n`*: for $`m \ge 1`,
$`e_m^{\perp} \circ h_n = h_n \circ e_m^{\perp} + h_{n - 1} \circ e_{m - 1}^{\perp}`, with
$`h_{-1} = 0`, where $`h_j` on the left of a composition stands for multiplication by $`h_j`. -/
theorem skew_of_stableEsymm_comp_mulLeft_of_stableHsymm {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    skew R (of _ m (stableEsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableHsymm R n)) =
      LinearMap.mulLeft R (of _ n (stableHsymm R n)) ∘ₗ skew R (of _ m (stableEsymm R m)) +
        LinearMap.mulLeft R (hsymmInt R (n - 1)) ∘ₗ
          skew R (of _ (m - 1) (stableEsymm R (m - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  rw [skew_of_stableEsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', Finset.sum_range_succ']
  -- only the terms `k = 0` and `k = 1` survive
  rw [Finset.sum_eq_zero fun i _ => ?_, zero_add, add_comm] <;>
    simp [skew_of_stableEsymm_apply_of_stableHsymm]

/-- *The commutation rule of $`h_m^{\perp}` with multiplication by $`e_n`*, the image of
{name}`TauCeti.SymmetricFunction.skew_of_stableEsymm_comp_mulLeft_of_stableHsymm` under $`\omega`:
for $`m \ge 1`,
$`h_m^{\perp} \circ e_n = e_n \circ h_m^{\perp} + e_{n - 1} \circ h_{m - 1}^{\perp}`, with
$`e_{-1} = 0`. -/
theorem skew_of_stableHsymm_comp_mulLeft_of_stableEsymm {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    skew R (of _ m (stableHsymm R m)) ∘ₗ LinearMap.mulLeft R (of _ n (stableEsymm R n)) =
      LinearMap.mulLeft R (of _ n (stableEsymm R n)) ∘ₗ skew R (of _ m (stableHsymm R m)) +
        LinearMap.mulLeft R (esymmInt R (n - 1)) ∘ₗ
          skew R (of _ (m - 1) (stableHsymm R (m - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  rw [skew_of_stableHsymm_comp_mulLeft, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', Finset.sum_range_succ']
  -- only the terms `k = 0` and `k = 1` survive
  rw [Finset.sum_eq_zero fun i _ => ?_, zero_add, add_comm] <;>
    simp [skew_of_stableHsymm_apply_of_stableEsymm]

/-! ### Skewing the monomial symmetric functions -/

/-- Pairing $`h_k^{\perp} m_{\mu}` with $`h_{\rho}` gives $`\langle m_{\mu}, h_k h_{\rho}\rangle`,
which is $`1` exactly when the parts of {lean}`μ` are those of {lean}`ρ` together with one part
{lean}`k`. -/
private theorem hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis {n k : ℕ} (hk : k ≠ 0)
    (μ : n.Partition) (ρ : Σ d : ℕ, d.Partition) :
    hallInner R (skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)))
        (hsymmPartBasis R ρ) = if μ.parts = k ::ₘ ρ.2.parts then 1 else 0 := by
  rw [hallInner_skew, hsymmPartBasis_apply, of_stableHsymmPart, ← Multiset.prod_cons,
    ← Multiset.map_cons fun i => (of _ i (stableHsymm R i) : SymmetricFunction R)]
  exact hallInner_of_stableMsymm_prod_map_of_stableHsymm μ
    (Multiset.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero hk, fun _ => ρ.2.parts_pos⟩)

/-- *Skewing $`m_{\mu}` by $`h_k` removes a part {lean}`k`*: if the parts of {lean}`μ` are those of
{lean}`ν` together with one part {lean}`k`, then $`h_k^{\perp} m_{\mu} = m_{\nu}`. -/
theorem skew_of_stableHsymm_apply_of_stableMsymm {n m k : ℕ} {μ : n.Partition} {ν : m.Partition}
    (h : μ.parts = k ::ₘ ν.parts) :
    skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)) = of _ m (stableMsymm R ν) := by
  have hk : k ≠ 0 := (μ.parts_pos (h ▸ Multiset.mem_cons_self k ν.parts)).ne'
  refine hallInner_injective ((hsymmPartBasis R).ext fun ρ => ?_)
  rw [hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis hk, hsymmPartBasis_apply,
    of_stableHsymmPart, hallInner_of_stableMsymm_prod_map_of_stableHsymm ν fun _ => ρ.2.parts_pos]
  simp only [h, Multiset.cons_inj_right]

/-- *Skewing $`m_{\mu}` by $`h_k` vanishes when {lean}`μ` has no part {lean}`k`*, for $`k \ge 1`. -/
theorem skew_of_stableHsymm_apply_of_stableMsymm_eq_zero {n k : ℕ} (hk : k ≠ 0) {μ : n.Partition}
    (h : k ∉ μ.parts) : skew R (of _ k (stableHsymm R k)) (of _ n (stableMsymm R μ)) = 0 := by
  refine hallInner_injective ((hsymmPartBasis R).ext fun ρ => ?_)
  rw [hallInner_skew_of_stableHsymm_of_stableMsymm_hsymmPartBasis hk, map_zero,
    LinearMap.zero_apply]
  exact ite_eq_right fun he => h (by rw [he]; exact Multiset.mem_cons_self k _)

/-! ### Coefficients through skewing operators -/

/-- *Reading off the last variable through $`h_k^{\perp}`*: the coefficient of $`x^a` in the
specialization of {lean}`x` to $`d + 1` variables is the coefficient of $`x^a` with the last
exponent $`k` dropped in the specialization of $`h_k^{\perp} x` to {lean}`d` variables.
Equivalently, $`x(y_0, \ldots, y_{d-1}, t) = \sum_k (h_k^{\perp} x)(y_0, \ldots, y_{d-1}) t^k`. -/
theorem coeff_specialization_succ {d : ℕ} (x : SymmetricFunction R) (a : Fin (d + 1) →₀ ℕ) :
    (specialization R (d + 1) x).coeff a =
      (specialization R d
        (skew R (of _ (a (Fin.last d)) (stableHsymm R (a (Fin.last d)))) x)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => a i.castSucc) := by
  rw [← hallInner_prod_of_stableHsymm, ← hallInner_prod_of_stableHsymm, Fin.prod_univ_castSucc,
    hallInner_comm, hallInner_comm _ (skew R _ x), hallInner_skew, mul_comm]
  refine congrArg (fun p => hallInner R x (_ * p)) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Finsupp.coe_equivFunOnFinite_symm]

end TauCeti.SymmetricFunction
