/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.GradedBialgebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Bialgebra
import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The map from a connected graded bialgebra with a character to the quasisymmetric functions

Let $`B` be a bialgebra over a commutative semiring $`R`, graded by submodules $`\mathcal{A} n` for
$`n : \mathbb{N}`, whose comultiplication preserves degree and whose elements of degree $`0` are the
scalars, and let $`\zeta`, an $`R`-algebra map from $`B` to $`R`, be a character. For each $`d` the
$`R`-algebra map $`\Psi_d \colon B \to R[x_0, \ldots, x_{d-1}]` of
{name}`AlgHom.toQuasisymmetricPolynomial` has quasisymmetric values, sends elements of degree $`n`
to homogeneous polynomials of degree $`n`, and turns into $`\Psi_d` when the last variable of
$`\Psi_{d+1}` is set to zero. So the $`\Psi_d` are the specializations of one $`R`-algebra map
$`\Psi \colon B \to \operatorname{QSym}_R` to the ring of quasisymmetric functions,
{forward}`AlgHom.toQuasisymmetricFunction`.

The map $`\Psi` is graded, with $`\Psi(b) = \sum_{\alpha \models n} \zeta_{\alpha}(b) M_{\alpha}`
for $`b` of degree $`n`, where $`\zeta_{\alpha}` is the functional
{name}`AlgHom.compositionFunctional` and $`M_{\alpha}` the monomial quasisymmetric function. For
every $`b` the coordinate of $`\Psi(b)` at $`M_{\alpha}` is $`\zeta_{\alpha}(b)`. Substituting $`1`
for $`x_0` and $`0` for the other variables turns $`\Psi(b)` into $`\zeta(b)`: the character
$`\zeta_Q` of $`\operatorname{QSym}_R` given by this substitution,
{name}`TauCeti.QuasisymmetricFunction.eval` at $`(1, 0, \ldots, 0)`, satisfies
$`\zeta_Q \circ \Psi = \zeta`.

The map $`\Psi` is a morphism of bialgebras. Both comultiplications split an alphabet into an
initial and a final segment: for $`\Psi_d` this is
{name}`AlgHom.toConv_toQuasisymmetricPolynomial_add`, for $`\operatorname{QSym}_R` it is
{name}`TauCeti.QuasisymmetricFunction.splitSpecialization_comul`. Conversely, every morphism of
bialgebras $`\Phi \colon B \to \operatorname{QSym}_R` that preserves degree and satisfies
$`\zeta_Q \circ \Phi = \zeta` is $`\Psi`: its specializations satisfy the hypotheses of the
uniqueness of the maps $`\Psi_d`, {name}`AlgHom.eq_toQuasisymmetricPolynomial`. This is the
universal property of $`\operatorname{QSym}_R` among connected graded bialgebras with a character.

The map $`\Psi` is assembled from the $`\Psi_d` through
{name}`TauCeti.QuasisymmetricFunction.ext_specialization`, as the inclusion
{name}`TauCeti.SymmetricFunction.toQuasisymmetricFunction` of the symmetric functions is assembled
from the inclusions in each finite alphabet. The proof that $`\Psi` commutes with the
comultiplications and the counits follows the proofs of
{name}`TauCeti.SymmetricFunction.comul_toQuasisymmetricFunction` and
{name}`TauCeti.SymmetricFunction.counit_toQuasisymmetricFunction` for the inclusion $`\iota`.

## Main definitions

* {forward}`AlgHom.toQuasisymmetricFunction` of the character ζ and the hypotheses hΔ and h₀: the
  algebra map $`\Psi` over $`R` from $`B` to $`\operatorname{QSym}_R`.
* {forward}`AlgHom.toQuasisymmetricFunctionBialgHom` of the character ζ and the hypotheses hΔ and
  h₀: $`\Psi` as a morphism of bialgebras.

## Main results

* {forward}`AlgHom.specialization_toQuasisymmetricFunction`: the specialization of $`\Psi` to $`d`
  variables is $`\Psi_d`.
* {forward}`AlgHom.toQuasisymmetricFunction_of_mem`:
  $`\Psi(b) = \sum_{\alpha \models n} \zeta_{\alpha}(b) M_{\alpha}` for $`b` of degree $`n`.
* {forward}`AlgHom.monomialBasis_repr_toQuasisymmetricFunction`: the coordinate of $`\Psi(b)` at
  $`M_{\alpha}` is $`\zeta_{\alpha}(b)`.
* {forward}`AlgHom.eval_single_comp_toQuasisymmetricFunction`: $`\zeta_Q \circ \Psi = \zeta`.
* {forward}`AlgHom.comul_toQuasisymmetricFunction`,
  {forward}`AlgHom.counit_toQuasisymmetricFunction`: $`\Psi` commutes with the comultiplications and
  the counits.
* {forward}`AlgHom.eq_toQuasisymmetricFunctionBialgHom`: $`\Psi` is the only morphism of bialgebras
  that preserves degree and satisfies $`\zeta_Q \circ \Psi = \zeta`.

## References

* M. Aguiar, N. Bergeron, F. Sottile, *Combinatorial Hopf algebras and generalized Dehn–Sommerville
  relations*, Compos. Math. 142 (2006), Theorem 4.1, over a field and for finite-dimensional
  homogeneous components.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356v7, Theorem 7.1.3, over a
  commutative ring.
-/

public section

open MvPolynomial TauCeti

namespace AlgHom

variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B] (ζ : B →ₐ[R] R)
  {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := B)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)
  (h₀ : Function.Surjective (algebraMap R (𝒜 0)))

/-- The maps $`\Psi_d` on the elements of degree {lean}`n`, as a quasisymmetric function of degree
{lean}`n`. -/
private noncomputable def toStableQuasisymmetric (n : ℕ) :
    𝒜 n →ₗ[R] stableQuasisymmetricSubmodule R n :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d => (ζ.toQuasisymmetricPolynomial 𝒜 d).toLinearMap ∘ₗ (𝒜 n).subtype)
    fun b => mem_stableQuasisymmetricSubmodule.mpr fun d =>
      ⟨ζ.isQuasisymmetric_toQuasisymmetricPolynomial hΔ h₀ d b,
        ζ.isHomogeneous_toQuasisymmetricPolynomial hΔ h₀ d b.property,
        ζ.aeval_snoc_zero_toQuasisymmetricPolynomial hΔ h₀ d b⟩

/-- The linear map underlying $`\Psi`: apply the maps $`\Psi_d` to each homogeneous component. -/
private noncomputable def toQuasisymmetricFunctionLinearMap :
    B →ₗ[R] QuasisymmetricFunction R :=
  DirectSum.lmap (toStableQuasisymmetric ζ hΔ h₀) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private theorem specialization_toQuasisymmetricFunctionLinearMap (d : ℕ) (b : B) :
    QuasisymmetricFunction.specialization R d (toQuasisymmetricFunctionLinearMap ζ hΔ h₀ b) =
      ζ.toQuasisymmetricPolynomial 𝒜 d b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [map_zero]
  | homogeneous b =>
    -- An element of degree `n` decomposes as itself in degree `n`.
    simp only [toQuasisymmetricFunctionLinearMap, toStableQuasisymmetric, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
      DirectSum.lmap_of, QuasisymmetricFunction.specialization_of, stableQuasisymmetricProj_apply,
      LinearMap.codRestrict_apply, LinearMap.pi_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply]
  | add b c hb hc => rw [map_add, map_add, hb, hc, map_add]

/-- *The algebra map $`\Psi` from a connected graded bialgebra with a character to the
quasisymmetric functions.* Let the comultiplication of {lean}`B` preserve degree ({lean}`hΔ`) and
let every element of degree $`0` be a scalar ({lean}`h₀`). Then $`\Psi` sends $`b` to the
quasisymmetric function whose specialization to $`d` variables is $`\Psi_d(b)`
({forward}`AlgHom.specialization_toQuasisymmetricFunction`), with $`\Psi_d` the algebra map
{name}`AlgHom.toQuasisymmetricPolynomial`. It is graded, with
$`\Psi(b) = \sum_{\alpha \models n} \zeta_{\alpha}(b) M_{\alpha}` for $`b` of degree $`n`
({forward}`AlgHom.toQuasisymmetricFunction_of_mem`). -/
noncomputable def toQuasisymmetricFunction : B →ₐ[R] QuasisymmetricFunction R :=
  AlgHom.ofLinearMap (toQuasisymmetricFunctionLinearMap ζ hΔ h₀)
    (QuasisymmetricFunction.ext_specialization fun d => by
      rw [specialization_toQuasisymmetricFunctionLinearMap, map_one, map_one])
    fun a b => QuasisymmetricFunction.ext_specialization fun d => by
      simp only [map_mul, specialization_toQuasisymmetricFunctionLinearMap]

/-- *The specializations of $`\Psi` are the maps $`\Psi_d`*: the specialization to {lean}`d`
variables of the quasisymmetric function $`\Psi(b)` is $`\Psi_d(b)`. -/
@[simp]
theorem specialization_toQuasisymmetricFunction (d : ℕ) (b : B) :
    QuasisymmetricFunction.specialization R d (ζ.toQuasisymmetricFunction hΔ h₀ b) =
      ζ.toQuasisymmetricPolynomial 𝒜 d b := by
  rw [toQuasisymmetricFunction, AlgHom.ofLinearMap_apply,
    specialization_toQuasisymmetricFunctionLinearMap]

/-- *The expansion of $`\Psi` in the monomial quasisymmetric functions*: $`\Psi` is graded, and
$`\Psi(b) = \sum_{\alpha \models n} \zeta_{\alpha}(b) M_{\alpha}` for {lean}`b` of degree {lean}`n`.
-/
theorem toQuasisymmetricFunction_of_mem {n : ℕ} {b : B} (hb : b ∈ 𝒜 n) :
    ζ.toQuasisymmetricFunction hΔ h₀ b = DirectSum.of _ n
      (∑ α : Composition n, ζ.compositionFunctional 𝒜 α b • stableMonomialQuasisymmetric R α) :=
  QuasisymmetricFunction.ext_specialization fun d => by
    simp [ζ.toQuasisymmetricPolynomial_of_mem hΔ h₀ d hb]

/-- *The monomial coordinates of $`\Psi` are the functionals $`\zeta_{\alpha}`*: for every
{lean}`b`, the coordinate of $`\Psi(b)` at the monomial quasisymmetric function $`M_{\alpha}` is
$`\zeta_{\alpha}(b)`. -/
theorem monomialBasis_repr_toQuasisymmetricFunction (b : B) (α : Σ n : ℕ, Composition n) :
    (QuasisymmetricFunction.monomialBasis R).repr (ζ.toQuasisymmetricFunction hΔ h₀ b) α =
      ζ.compositionFunctional 𝒜 α.2 b := by
  -- Read the coordinate off the coefficient of `x_0^(a_0) ⋯ x_(k-1)^(a_(k-1))` in `k` variables.
  rw [QuasisymmetricFunction.monomialBasis_repr_eq_coeff_specialization _ α (φ := id)
      strictMono_id, specialization_toQuasisymmetricFunction,
    ζ.coeff_toQuasisymmetricPolynomial_eq_compositionFunctional hΔ h₀ b _
      (α.2.degree_sum_single_blocksFun id), α.2.ofFinsupp_sum_single strictMono_id]

/-- *$`\Psi` recovers the character*: evaluating $`\Psi(b)` at $`x_0 = 1` and $`x_i = 0` for
$`i \ge 1` gives $`\zeta(b)`, in every alphabet {lean}`Fin (d + 1)`. -/
@[simp]
theorem eval_single_toQuasisymmetricFunction (d : ℕ) (b : B) :
    QuasisymmetricFunction.eval R (Pi.single 0 1 : Fin (d + 1) → R)
      (ζ.toQuasisymmetricFunction hΔ h₀ b) = ζ b := by
  rw [QuasisymmetricFunction.eval_apply, specialization_toQuasisymmetricFunction,
    ζ.aeval_single_toQuasisymmetricPolynomial hΔ h₀]

/-- *$`\zeta_Q \circ \Psi = \zeta`*, for the character $`\zeta_Q` of $`\operatorname{QSym}_R` that
evaluates at $`x_0 = 1` and $`x_i = 0` for $`i \ge 1`, in any alphabet {lean}`Fin (d + 1)`. -/
theorem eval_single_comp_toQuasisymmetricFunction (d : ℕ) :
    (QuasisymmetricFunction.eval R (Pi.single 0 1 : Fin (d + 1) → R)).comp
      (ζ.toQuasisymmetricFunction hΔ h₀) = ζ :=
  AlgHom.ext (ζ.eval_single_toQuasisymmetricFunction hΔ h₀ d)

/-! ### $`\Psi` is a morphism of bialgebras -/

/-- *$`\Psi` commutes with the comultiplications*:
$`\Delta(\Psi(b)) = (\Psi \otimes \Psi)(\Delta(b))`. -/
@[simp]
theorem comul_toQuasisymmetricFunction (b : B) :
    Coalgebra.comul (R := R) (ζ.toQuasisymmetricFunction hΔ h₀ b) =
      Algebra.TensorProduct.map (ζ.toQuasisymmetricFunction hΔ h₀)
        (ζ.toQuasisymmetricFunction hΔ h₀) (Coalgebra.comul (R := R) b) := by
  refine QuasisymmetricFunction.ext_splitSpecialization fun d => ?_
  -- Both sides are the convolution product of `Ψ_d` in the first and in the second alphabet.
  have hmap : (QuasisymmetricFunction.splitSpecialization R d d).comp
      (Algebra.TensorProduct.map (ζ.toQuasisymmetricFunction hΔ h₀)
        (ζ.toQuasisymmetricFunction hΔ h₀)) =
      Algebra.TensorProduct.lift ((rename Sum.inl).comp (ζ.toQuasisymmetricPolynomial 𝒜 d))
        ((rename Sum.inr).comp (ζ.toQuasisymmetricPolynomial 𝒜 d)) fun _ _ => .all _ _ :=
    Algebra.TensorProduct.ext' fun x y => by simp
  have hsplit : (rename finSumFinEquiv.symm).comp (ζ.toQuasisymmetricPolynomial 𝒜 (d + d)) =
      WithConv.ofConv (WithConv.toConv ((rename Sum.inl).comp (ζ.toQuasisymmetricPolynomial 𝒜 d)) *
        WithConv.toConv ((rename Sum.inr).comp (ζ.toQuasisymmetricPolynomial 𝒜 d))) := by
    have hl : (finSumFinEquiv.symm ∘ Fin.castAdd d : Fin d → Fin d ⊕ Fin d) = Sum.inl :=
      funext finSumFinEquiv_symm_apply_castAdd
    have hr : (finSumFinEquiv.symm ∘ Fin.natAdd d : Fin d → Fin d ⊕ Fin d) = Sum.inr :=
      funext finSumFinEquiv_symm_apply_natAdd
    rw [← WithConv.ofConv_toConv (ζ.toQuasisymmetricPolynomial 𝒜 (d + d)),
      toConv_toQuasisymmetricPolynomial_add, comp_convMul_distrib]
    simp only [← AlgHom.comp_assoc, rename_comp_rename, hl, hr]
  rw [QuasisymmetricFunction.splitSpecialization_comul, specialization_toQuasisymmetricFunction,
    ← AlgHom.comp_apply, hsplit, ← AlgHom.comp_apply, hmap, convMul_apply,
    WithConv.ofConv_toConv, WithConv.ofConv_toConv]

/-- *$`\Psi` commutes with the counits.* -/
@[simp]
theorem counit_toQuasisymmetricFunction (b : B) :
    Coalgebra.counit (R := R) (ζ.toQuasisymmetricFunction hΔ h₀ b) = Coalgebra.counit (R := R) b :=
  C_injective (Fin 0) R (by
    rw [QuasisymmetricFunction.C_counit, specialization_toQuasisymmetricFunction,
      toQuasisymmetricPolynomial_zero_apply])

/-- *The morphism of bialgebras $`\Psi` over {lean}`R` from {lean}`B` to $`\operatorname{QSym}_R`*
defined by the character {lean}`ζ`, for a connected graded bialgebra {lean}`B`. -/
noncomputable def toQuasisymmetricFunctionBialgHom : B →ₐc[R] QuasisymmetricFunction R :=
  BialgHom.ofAlgHom (ζ.toQuasisymmetricFunction hΔ h₀)
    (AlgHom.ext fun b => ζ.counit_toQuasisymmetricFunction hΔ h₀ b)
    (AlgHom.ext fun b => (ζ.comul_toQuasisymmetricFunction hΔ h₀ b).symm)

/-- The bialgebra morphism {name}`AlgHom.toQuasisymmetricFunctionBialgHom` is $`\Psi`. -/
@[simp]
theorem toQuasisymmetricFunctionBialgHom_apply (b : B) :
    ζ.toQuasisymmetricFunctionBialgHom hΔ h₀ b = ζ.toQuasisymmetricFunction hΔ h₀ b :=
  (rfl)

/-- The algebra homomorphism underlying {name}`AlgHom.toQuasisymmetricFunctionBialgHom` is $`\Psi`.
-/
@[simp]
theorem toQuasisymmetricFunctionBialgHom_toAlgHom :
    (ζ.toQuasisymmetricFunctionBialgHom hΔ h₀ : B →ₐ[R] QuasisymmetricFunction R) =
      ζ.toQuasisymmetricFunction hΔ h₀ :=
  AlgHom.ext (ζ.toQuasisymmetricFunctionBialgHom_apply hΔ h₀)

/-- *The universal property of the quasisymmetric functions*: $`\Psi` is the only morphism of
bialgebras $`\Phi` over {lean}`R` from {lean}`B` to $`\operatorname{QSym}_R` that sends the elements
of degree $`n` to quasisymmetric functions of degree $`n` and satisfies
$`\zeta_Q \circ \Phi = \zeta`, where $`\zeta_Q` evaluates at $`x_0 = 1`. -/
theorem eq_toQuasisymmetricFunctionBialgHom (Φ : B →ₐc[R] QuasisymmetricFunction R)
    (hΦ : ∀ n, ∀ b ∈ 𝒜 n,
      Φ b ∈ DirectSum.summand R (fun n => stableQuasisymmetricSubmodule R n) n)
    (hζ : (QuasisymmetricFunction.eval R (Pi.single 0 1 : Fin 1 → R)).comp
      (Φ : B →ₐ[R] QuasisymmetricFunction R) = ζ) :
    Φ = ζ.toQuasisymmetricFunctionBialgHom hΔ h₀ := by
  -- The specializations of `Φ` satisfy the hypotheses of the uniqueness of the maps `Ψ_d`.
  have h := ζ.eq_toQuasisymmetricPolynomial hΔ h₀
    (fun d => (QuasisymmetricFunction.specialization R d).comp (Φ : B →ₐ[R] _)) ?_ ?_ ?_
  · refine BialgHom.ext fun b => QuasisymmetricFunction.ext_specialization fun d => ?_
    rw [toQuasisymmetricFunctionBialgHom_apply, specialization_toQuasisymmetricFunction, ← h d,
      AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  · intro d n b hb
    obtain ⟨f, hf⟩ := DirectSum.mem_summand.mp (hΦ n b hb)
    rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, ← hf, QuasisymmetricFunction.specialization_of]
    exact isHomogeneous_stableQuasisymmetricProj d f
  · -- `Φ` commutes with the comultiplications, which split the alphabet; `B` need not be
    -- commutative, so the precomposition with `Φ` uses `AlgHom.convMul_comp_bialgHom_distrib'`.
    intro d
    rw [← WithConv.ofConv_toConv (QuasisymmetricFunction.specialization R (d + 1)),
      QuasisymmetricFunction.toConv_specialization_add, convMul_comp_bialgHom_distrib']
    simp only [WithConv.toConv_ofConv, AlgHom.comp_assoc]
  · intro b
    have hsingle : (Pi.single 0 1 : Fin 1 → R) = 1 :=
      funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same, Pi.one_apply]
    rw [← hζ, AlgHom.comp_apply, AlgHom.comp_apply, QuasisymmetricFunction.eval_apply, hsingle]

end AlgHom
