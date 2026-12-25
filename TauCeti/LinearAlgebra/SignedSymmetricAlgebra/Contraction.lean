/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Derivation
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.GroupTheory.GroupAction.Ring
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators
import scripts.DocRoles

set_option doc.verso true

/-!
# Contractions and partial derivatives of the signed symmetric algebra

Let $`G` be an internal grading of $`V` over a Koszul-signed degree semiring $`\iota` (such as
$`\mathbb{Z}` or {lean}`ZMod 2`). A linear form $`\varphi : V \to R` of degree $`k`, that is, one
vanishing on every piece {name}`TauCeti.InternalGrading.piece` of $`G` at $`p` with $`p + k \ne 0`,
extends to the _left contraction_ $`\iota_{\varphi}` of the free supercommutative algebra $`A(V)` =
{name}`TauCeti.SignedSym` of $`G` ({forward}`TauCeti.SignedSym.contractLeft`): the unique linear
endomorphism with $`\iota_{\varphi} x = \varphi x` on generators satisfying the Koszul-signed
Leibniz rule

$`\iota_{\varphi}(a b) = \iota_{\varphi}(a) b + (-1)^{k \cdot p} (a \, \iota_{\varphi}(b))` for $`a`
of degree $`p`.

It is the derivation {name}`TauCeti.SignedSym.liftDerivation` extending $`\varphi`. Contractions
shift degree by $`k`, supercommute,
$`\iota_{\varphi} \iota_{\psi} = (-1)^{k \cdot l} \iota_{\psi} \iota_{\varphi}` for $`\psi` of
degree $`l`, and an odd contraction squares to zero. On the exterior algebra (all of $`V` odd) these
are the interior products, and on the symmetric algebra (all of $`V` even) the directional
derivatives.

For a homogeneous basis of $`V`, assembled from bases $`b(p)` of the pieces
{name}`TauCeti.InternalGrading.piece` of $`G` at $`p`, the contractions with the coordinate forms
are the _partial derivatives_ {forward}`TauCeti.SignedSym.pderiv` of $`b` and $`i`, written
$`\partial/\partial x_i` along the basis vectors $`x_i`, of degree $`-|x_i|`. They satisfy
$`\partial x_j/\partial x_i = \delta_{ij}`, the Leibniz rule with the sign $`(-1)^{|x_i| \cdot p}`,
and supercommute. Each element of $`A(V)` involves only finitely many basis vectors, so it has only
finitely many nonzero partial derivatives
({forward}`TauCeti.SignedSym.finite_setOf_pderiv_ne_zero`), even when the basis is infinite.

In rational symplectic field theory $`A(V)` is the algebra of polynomials in the supercommuting
variables $`q_{\gamma}` of the good Reeb orbits $`\gamma`, and the partial derivatives
$`\partial/\partial q_{\gamma}` enter the Poisson bracket
$`\{p_{\gamma}, q_{\eta}\} = \delta_{\gamma\eta} \kappa_{\gamma}` of the rational SFT formalism
together with the derivatives in the variables $`p_{\gamma}` (Eliashberg–Givental–Hofer, §2.2;
Latschev, §2.1). The finiteness statement is what makes the sum over all orbits in that bracket
finite coefficient by coefficient.

## Main definitions

* {forward}`TauCeti.SignedSym.contractLeft` applied to φ and its degree hypothesis hφ: the left
  contraction with a linear form of degree $`k`.
* {forward}`TauCeti.SignedSym.pderiv` applied to $`b` and $`i`: the partial derivative along the
  basis vector $`x_i` of the homogeneous basis assembled from the bases $`b`.

## Main results

* {forward}`TauCeti.SignedSym.contractLeft_generator`,
  {forward}`TauCeti.SignedSym.contractLeft_mul`: the values on generators and the Koszul-signed
  Leibniz rule, and {forward}`TauCeti.SignedSym.eq_contractLeft`: these characterize the
  contraction.
* {forward}`TauCeti.SignedSym.isHomogeneous_contractLeft`: the contraction has degree $`k`.
* {forward}`TauCeti.SignedSym.contractLeft_contractLeft_comm`: contractions supercommute, and
  {forward}`TauCeti.SignedSym.contractLeft_contractLeft_self_of_odd`: odd contractions square to
  zero.
* {forward}`TauCeti.SignedSym.pderiv_generator_basis`,
  {forward}`TauCeti.SignedSym.pderiv_generator_basis_self`,
  {forward}`TauCeti.SignedSym.pderiv_generator_basis_of_ne`,
  {forward}`TauCeti.SignedSym.pderiv_mul`: $`\partial x_j/\partial x_i = \delta_{ij}` and the
  Leibniz rule.
* {forward}`TauCeti.SignedSym.eq_pderiv`: these characterize the partial derivative.
* {forward}`TauCeti.SignedSym.pderiv_pderiv_comm`: partial derivatives supercommute, and
  {forward}`TauCeti.SignedSym.pderiv_pderiv_self_of_odd`: an odd one squares to zero.
* {forward}`TauCeti.SignedSym.finite_setOf_pderiv_ne_zero`: only finitely many partial derivatives
  of an element are nonzero.

## References

* Y. Eliashberg, A. Givental and H. Hofer, _Introduction to symplectic field theory_, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, _Remarks on the rational SFT formalism_, arXiv:2212.01814, §2.1.
-/

public section

namespace TauCeti.SignedSym

universe u v

variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]

section Contraction

variable {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]
variable {G : InternalGrading R V ι}

/-- A linear form of degree {lean}`k`, composed with the unit of $`A(V)`, is a degree-{lean}`k`
assignment on generators. -/
private theorem isHomogeneous_algebraMap_comp {φ : V →ₗ[R] R} {k : ι}
    (hφ : ∀ ⦃p : ι⦄ ⦃x : V⦄, x ∈ G.piece p → p + k ≠ 0 → φ x = 0) :
    LinearMap.IsHomogeneous (Algebra.linearMap R (SignedSym G) ∘ₗ φ) G.piece (signedSymPiece G)
      k := by
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  by_cases h : p + k = 0
  · rw [h]
    exact SetLike.algebraMap_mem_graded _ _
  · simp [hφ hx h]

variable (φ : V →ₗ[R] R) {k : ι} (hφ : ∀ ⦃p : ι⦄ ⦃x : V⦄, x ∈ G.piece p → p + k ≠ 0 → φ x = 0)

/-- The *left contraction* $`\iota_{\varphi}` of $`A(V)` with a linear form $`\varphi : V \to R` of
degree {lean}`k`, that is, vanishing on {name}`TauCeti.InternalGrading.piece` of $`G` at $`p`
whenever $`p + k \ne 0`: the derivation extending {lean}`φ`, which satisfies the Leibniz rule
{forward}`TauCeti.SignedSym.contractLeft_mul` with the sign $`(-1)^{k \cdot p}`. -/
noncomputable def contractLeft : SignedSym G →ₗ[R] SignedSym G :=
  liftDerivation (Algebra.linearMap R (SignedSym G) ∘ₗ φ) (isHomogeneous_algebraMap_comp hφ)

/-- The contraction evaluates the linear form on generators. -/
@[simp]
theorem contractLeft_generator (x : V) :
    contractLeft φ hφ (generator G x) = algebraMap R (SignedSym G) (φ x) := by
  simp [contractLeft]

/-- *The Koszul-signed Leibniz rule*: for {lean}`a` of degree {lean}`p`,
$`\iota_{\varphi}(a b) = \iota_{\varphi}(a) b + (-1)^{k \cdot p} (a \, \iota_{\varphi}(b))`. -/
theorem contractLeft_mul {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (b : SignedSym G) :
    contractLeft φ hφ (a * b) =
      contractLeft φ hφ a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * contractLeft φ hφ b) :=
  liftDerivation_mul _ ha b

/-- The contraction annihilates the unit. -/
@[simp]
theorem contractLeft_one : contractLeft φ hφ 1 = 0 :=
  map_one_eq_zero_of_leibniz (signedSymPiece G) (contractLeft_mul φ hφ)

/-- The contraction annihilates the coefficients. -/
@[simp]
theorem contractLeft_algebraMap (r : R) : contractLeft φ hφ (algebraMap R _ r) = 0 :=
  map_algebraMap_of_leibniz (signedSymPiece G) (contractLeft_mul φ hφ) r

/-- The contraction shifts degree by {lean}`k`. -/
theorem isHomogeneous_contractLeft :
    LinearMap.IsHomogeneous (contractLeft φ hφ) (signedSymPiece G) (signedSymPiece G) k :=
  isHomogeneous_liftDerivation _

/-- *Uniqueness of the contraction*: a linear endomorphism of $`A(V)` satisfying the Koszul-signed
Leibniz rule of degree {lean}`k` and evaluating {lean}`φ` on generators is $`\iota_{\varphi}`. -/
theorem eq_contractLeft {d : SignedSym G →ₗ[R] SignedSym G}
    (hleibniz : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
      d (a * b) = d a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * d b))
    (hgen : ∀ x, d (generator G x) = algebraMap R (SignedSym G) (φ x)) :
    d = contractLeft φ hφ :=
  eq_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G) (s := fun p => (-1 : ℤˣ) ^ (k * p))
    hleibniz (contractLeft_mul φ hφ) (adjoin_range_generator G)
    (Set.forall_mem_range.2 fun x => (hgen x).trans (contractLeft_generator φ hφ x).symm)

/-- *Contractions supercommute*: for linear forms {lean}`φ` of degree {lean}`k` and {lean}`ψ` of
degree {lean}`l`, $`\iota_{\varphi} \iota_{\psi} = (-1)^{k \cdot l} \iota_{\psi} \iota_{\varphi}`.
-/
theorem contractLeft_contractLeft_comm (ψ : V →ₗ[R] R) {l : ι}
    (hψ : ∀ ⦃p : ι⦄ ⦃x : V⦄, x ∈ G.piece p → p + l ≠ 0 → ψ x = 0) (a : SignedSym G) :
    contractLeft φ hφ (contractLeft ψ hψ a) =
      ((-1 : ℤˣ) ^ (k * l)) • contractLeft ψ hψ (contractLeft φ hφ a) := by
  -- The graded commutator is a signed Leibniz map vanishing on generators.
  have h := eq_zero_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G)
    (comp_sub_smul_comp_mul_of_leibniz (signedSymPiece G) ((-1 : ℤˣ) ^ (k * l))
      (isHomogeneous_contractLeft φ hφ).map_mem (isHomogeneous_contractLeft ψ hψ).map_mem
      (contractLeft_mul φ hφ) (contractLeft_mul ψ hψ)
      (fun p => by rw [mul_add, uzpow_add, mul_comm ((-1 : ℤˣ) ^ (k * p))])
      (fun p => by rw [mul_add, uzpow_add, mul_comm l k, mul_comm ((-1 : ℤˣ) ^ (l * p))]))
    (adjoin_range_generator G) (Set.forall_mem_range.2 fun x => by
      -- The `ℤˣ`-action on linear maps here is `Units.instSMul` over the `zsmul` of
      -- `LinearMap.addCommGroup`, and on the `RingQuot` carrier `LinearMap.smul_apply` does not
      -- match it up to reducible unfolding (neither for `ℤˣ` nor, after `Units.smul_def`, for
      -- `ℤ`), so the application is unfolded definitionally.
      change contractLeft φ hφ (contractLeft ψ hψ (generator G x)) -
        ((-1 : ℤˣ) ^ (k * l)) • contractLeft ψ hψ (contractLeft φ hφ (generator G x)) = 0
      simp [Units.smul_def])
  exact sub_eq_zero.1 (LinearMap.congr_fun h a)

/-- *An odd contraction squares to zero*: $`\iota_{\varphi} \iota_{\varphi} = 0` when {lean}`φ` has
Koszul-odd degree. -/
theorem contractLeft_contractLeft_self_of_odd (hk : (-1 : ℤˣ) ^ k = -1) (a : SignedSym G) :
    contractLeft φ hφ (contractLeft φ hφ a) = 0 := by
  have hsq := (comp_self_eq_zero_iff (isHomogeneous_contractLeft φ hφ) hk
    (fun {p a} ha b => by rw [contractLeft_mul φ hφ ha, uzpow_mul, hk])).2 (by simp)
  exact LinearMap.congr_fun hsq a

end Contraction

section PartialDerivative

variable {ι : Type*} [DecidableEq ι] [CommRing ι] [Module ι (Additive ℤˣ)]
variable {G : InternalGrading R V ι} {α : ι → Type*}
variable (b : (p : ι) → Module.Basis (α p) R (G.piece p))

/-- The *partial derivative* $`\partial/\partial x_i` of $`A(V)` along the basis vector $`x_i` =
{lean}`b i.1 i.2` of the homogeneous basis of {lean}`V` assembled from bases $`b(p)` of the pieces
{name}`TauCeti.InternalGrading.piece` of $`G` at $`p`: the contraction with the {lean}`i`-th
coordinate form, of degree {lean}`-i.1`. -/
noncomputable def pderiv (i : Σ p, α p) : SignedSym G →ₗ[R] SignedSym G :=
  contractLeft ((G.isInternal.collectedBasis b).coord i) (k := -i.1)
    (fun _ _ hx hp => by exact (G.isInternal.collectedBasis_repr_of_mem_ne b
      (fun h => hp (by rw [h, add_neg_cancel])) hx))

/-- The partial derivative along $`x_i` is the contraction with the {lean}`i`-th coordinate form. -/
theorem pderiv_eq_contractLeft (i : Σ p, α p) :
    pderiv b i =
      contractLeft ((G.isInternal.collectedBasis b).coord i) (k := -i.1)
        (fun _ _ hx hp => by exact (G.isInternal.collectedBasis_repr_of_mem_ne b
          (fun h => hp (by rw [h, add_neg_cancel])) hx)) := by
  rw [pderiv]

/-- The partial derivative of a generator is its coordinate. -/
theorem pderiv_generator (i : Σ p, α p) (x : V) :
    pderiv b i (generator G x) =
      algebraMap R (SignedSym G) ((G.isInternal.collectedBasis b).repr x i) :=
  contractLeft_generator _ _ x

/-- $`\partial x_i/\partial x_i = 1`. -/
@[simp]
theorem pderiv_generator_basis_self (i : Σ p, α p) :
    pderiv b i (generator G (b i.1 i.2)) = 1 := by
  have h := pderiv_generator b i (G.isInternal.collectedBasis b i)
  rwa [Module.Basis.repr_self, Finsupp.single_eq_same, map_one,
    DirectSum.IsInternal.collectedBasis_coe] at h

/-- $`\partial x_j/\partial x_i = 0` for $`j \ne i`. -/
@[simp]
theorem pderiv_generator_basis_of_ne {i j : Σ p, α p} (h : j ≠ i) :
    pderiv b i (generator G (b j.1 j.2)) = 0 := by
  have h' := pderiv_generator b i (G.isInternal.collectedBasis b j)
  rwa [Module.Basis.repr_self, Finsupp.single_eq_of_ne h.symm, map_zero,
    DirectSum.IsInternal.collectedBasis_coe] at h'

/-- $`\partial x_j/\partial x_i = \delta_{ij}`. -/
theorem pderiv_generator_basis [DecidableEq (Σ p, α p)] (i j : Σ p, α p) :
    pderiv b i (generator G (b j.1 j.2)) = if j = i then 1 else 0 := by
  split_ifs with h
  · rw [h, pderiv_generator_basis_self]
  · exact pderiv_generator_basis_of_ne b h

/-- *The Leibniz rule* for the partial derivative along $`x_i`: for {lean}`a` of degree {lean}`p`,
$`\partial(a c) = \partial(a) c + (-1)^{|x_i| \cdot p} (a \, \partial(c))`. -/
theorem pderiv_mul (i : Σ p, α p) {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (c : SignedSym G) :
    pderiv b i (a * c) = pderiv b i a * c + ((-1 : ℤˣ) ^ (i.1 * p)) • (a * pderiv b i c) := by
  rw [pderiv_eq_contractLeft, contractLeft_mul _ _ ha, neg_mul, uzpow_neg, Int.units_inv_eq_self]

/-- *Uniqueness of the partial derivative*: a linear endomorphism of $`A(V)` satisfying the Leibniz
rule with the sign $`(-1)^{|x_i| \cdot p}` and taking each generator to its {lean}`i`-th coordinate
is $`\partial/\partial x_i`. -/
theorem eq_pderiv (i : Σ p, α p) {d : SignedSym G →ₗ[R] SignedSym G}
    (hleibniz : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ c : SignedSym G,
      d (a * c) = d a * c + ((-1 : ℤˣ) ^ (i.1 * p)) • (a * d c))
    (hgen : ∀ x, d (generator G x) =
      algebraMap R (SignedSym G) ((G.isInternal.collectedBasis b).repr x i)) :
    d = pderiv b i :=
  eq_contractLeft _ _
    (fun ha c => by rw [hleibniz ha c, neg_mul, uzpow_neg, Int.units_inv_eq_self]) hgen

/-- The partial derivative annihilates the unit. -/
@[simp]
theorem pderiv_one (i : Σ p, α p) : pderiv b i 1 = 0 :=
  contractLeft_one _ _

/-- The partial derivative annihilates the coefficients. -/
@[simp]
theorem pderiv_algebraMap (i : Σ p, α p) (r : R) : pderiv b i (algebraMap R _ r) = 0 :=
  contractLeft_algebraMap _ _ r

/-- The partial derivative along $`x_i` shifts degree by {lean}`-i.1`. -/
theorem isHomogeneous_pderiv (i : Σ p, α p) :
    LinearMap.IsHomogeneous (pderiv b i) (signedSymPiece G) (signedSymPiece G) (-i.1) :=
  isHomogeneous_contractLeft _ _

/-- *Partial derivatives supercommute*:
$`\partial_i \partial_j = (-1)^{|x_i| \cdot |x_j|} \partial_j \partial_i`. -/
theorem pderiv_pderiv_comm (i j : Σ p, α p) (a : SignedSym G) :
    pderiv b i (pderiv b j a) = ((-1 : ℤˣ) ^ (i.1 * j.1)) • pderiv b j (pderiv b i a) := by
  rw [pderiv_eq_contractLeft, pderiv_eq_contractLeft, contractLeft_contractLeft_comm,
    neg_mul_neg]

/-- *An odd partial derivative squares to zero.* -/
theorem pderiv_pderiv_self_of_odd {i : Σ p, α p} (hi : (-1 : ℤˣ) ^ i.1 = -1) (a : SignedSym G) :
    pderiv b i (pderiv b i a) = 0 :=
  contractLeft_contractLeft_self_of_odd _ _ (by rw [uzpow_neg, hi, Int.units_inv_eq_self]) a

/-- *Only finitely many partial derivatives are nonzero*: every element of $`A(V)` involves only
finitely many basis vectors, so all but finitely many of its partial derivatives vanish, even when
the basis is infinite. -/
theorem finite_setOf_pderiv_ne_zero (a : SignedSym G) : {i | pderiv b i a ≠ 0}.Finite := by
  -- Homogeneous elements, by induction on words in homogeneous generators.
  have key : ∀ {p : ι} {a : SignedSym G}, a ∈ signedSymPiece G p →
      (Function.support fun i => pderiv b i a).Finite := fun {p a} ha =>
    (homogeneous_induction G
      (P := fun p a => a ∈ signedSymPiece G p ∧ (Function.support fun i => pderiv b i a).Finite)
      ⟨SetLike.GradedOne.one_mem, by simp⟩
      (fun p x hx => ⟨generator_mem_signedSymPiece G hx,
        ((G.isInternal.collectedBasis b).repr x).hasFiniteSupport.subset <| by
          simp only [pderiv_generator]
          exact Function.support_comp_subset (map_zero _) _⟩)
      (fun p q a c ha hc => ⟨SetLike.GradedMul.mul_mem ha.1 hc.1,
        (ha.2.union hc.2).subset <| by
          simp only [pderiv_mul b _ ha.1 c]
          exact (Function.support_add _ _).trans <| Set.union_subset_union
            (Function.support_mul_subset_left _ _)
            ((Function.support_smul_subset_right (fun i : Σ p, α p => (-1 : ℤˣ) ^ (i.1 * p))
                fun i => a * pderiv b i c).trans
              (Function.support_mul_subset_right (fun _ => a) fun i => pderiv b i c))⟩)
      (fun _ => ⟨zero_mem _, by simp⟩)
      (fun _ a c ha hc => ⟨add_mem ha.1 hc.1, (ha.2.union hc.2).subset <| by
        simp only [map_add]
        exact Function.support_add _ _⟩)
      (fun _ r a ha => ⟨Submodule.smul_mem _ r ha.1, ha.2.subset <| by
        simp only [map_smul]
        exact Function.support_const_smul_subset r fun i => pderiv b i a⟩)
      ha).2
  -- A general element is the finite sum of its homogeneous components.
  classical
  rw [← DirectSum.sum_support_decompose (signedSymPiece G) a]
  refine (Set.Finite.biUnion
    (DFinsupp.support (DirectSum.decompose (signedSymPiece G) a)).finite_toSet fun p _ =>
      key (DirectSum.decompose (signedSymPiece G) a p).property).subset ?_
  simp only [map_sum]
  exact Finset.support_sum _ _

end PartialDerivative

end TauCeti.SignedSym
