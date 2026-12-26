/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Symmetric.Three.Eigenvector
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric powers of the standard representation of $`S_3`

The symmetric group $`S_3` acts on $`V_3 = \{(z_0, z_1, z_2) : z_0 + z_1 + z_2 = 0\}` by
$`(g \cdot z)_i = z_{g^{-1}(i)}`; this is {name}`TauCeti.standardRepresentation` applied to $`k` and
{lean}`Fin 3`. Let $`\omega` be a primitive cube root of unity in the field $`k`, for instance
$`\omega = \exp(2\pi i/3)` in $`\mathbb{C}`
({name (scope := "Mathlib.RingTheory.RootsOfUnity.Complex")}`Complex.isPrimitiveRoot_exp`), and let
$`\sigma = (0 1)` and $`\tau = (0 1 2) = \operatorname{finRotate}(3)`. The vectors

$`\alpha = (1, \omega, \omega^2)` and $`\beta = (\omega, 1, \omega^2)`

form a basis of $`V_3` in which $`\tau` is diagonal and $`\sigma` is a permutation:

$`\tau \alpha = \omega^2 \alpha`, $`\tau \beta = \omega \beta`, $`\sigma \alpha = \beta`,
$`\sigma \beta = \alpha`.

In terms of the eigenvectors $`v_{\zeta} = \delta_0 + \zeta^2 \delta_1 + \zeta \delta_2` of $`\tau`
({name}`TauCeti.symmetricGroupThreeEigenvector`, with $`\tau v_{\zeta} = \zeta v_{\zeta}`), these
are $`\alpha = v_{\omega^2}` and $`\beta = \omega v_{\omega}`.

On the symmetric powers this gives the monomial bases $`\alpha^2, \alpha\beta, \beta^2` of
$`\operatorname{Sym}^2 V_3` and $`\alpha^3, \alpha^2\beta, \alpha\beta^2, \beta^3` of
$`\operatorname{Sym}^3 V_3`, and the explicit equivariant isomorphisms

$`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3`,
$`(1, \alpha, \beta) \mapsto (\alpha\beta, \beta^2, \alpha^2)`,

$`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3`,
$`(1, 1, \alpha, \beta) \mapsto (\alpha^3 + \beta^3, \alpha^3 - \beta^3, \alpha^2\beta, \alpha\beta^2)`.

The second needs $`2 \ne 0` in $`k`, to recover $`\alpha^3` and $`\beta^3` from
$`\alpha^3 \pm \beta^3`. Both maps are checked to commute with $`\sigma` and $`\tau`, which generate
$`S_3`. In the class order identity, transposition, $`3`-cycle, the characters are computed in
{module -checked}`TauCeti.RepresentationTheory.Symmetric.Three.Character` over every commutative
ring, without a cube root of unity. Over the same rings, the trivial, sign and standard characters
give the rows of the dihedral table in the class order identity, $`3`-cycle, transposition.

## Main definitions

* {forward}`TauCeti.symmetricGroupThreeAlpha`, {forward}`TauCeti.symmetricGroupThreeBeta`: the
  vectors $`\alpha` and $`\beta`.
* {forward}`TauCeti.symmetricGroupThreeBasis`: the basis $`\alpha, \beta` of the standard module.
* {forward}`TauCeti.symmetricGroupThreeSymSqEquiv`: the equivariant isomorphism
  $`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3`.
* {forward}`TauCeti.symmetricGroupThreeSymCubeEquiv`: the equivariant isomorphism
  $`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3`.

## Main results

* {forward}`TauCeti.standardRepresentation_finRotate_symmetricGroupThreeAlpha` and its three
  companions: the action of $`\tau` and $`\sigma` on $`\alpha` and $`\beta`.
* {forward}`TauCeti.symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha` and its two
  companions: on the monomial basis $`\alpha^2, \beta^2, \alpha\beta` of $`\operatorname{Sym}^2 V_3`
  the eigenvalues of $`\tau` are $`\omega, \omega^2, 1`.
* {forward}`TauCeti.symmetricGroupThreeSymSqEquiv_apply_one_zero`,
  {forward}`TauCeti.symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha` and their companions: the two
  isomorphisms and their inverses on the generators and on the monomials.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Springer GTM 129 (1991),
  §1.3 and §2.1.
-/

public section

open MonoidAlgebra Module
open scoped TensorProduct

namespace TauCeti

section Eigenbasis

variable {k : Type*} [Field k] {ω : k}

/-! ### The eigenbasis of the standard module -/

/-- *The vector $`\alpha = (1, \omega, \omega^2)` of the standard module of $`S_3`*: the eigenvector
$`v_{\omega^2} = \delta_0 + \omega^4 \delta_1 + \omega^2 \delta_2` of $`\tau = (0 1 2)` for the
eigenvalue $`\omega^2`. -/
noncomputable def symmetricGroupThreeAlpha (hω : IsPrimitiveRoot ω 3) :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  symmetricGroupThreeEigenvector (hω.pow_of_coprime 2 (by norm_num))

/-- *The vector $`\beta = (\omega, 1, \omega^2)` of the standard module of $`S_3`*: the multiple
$`\omega v_{\omega}` of the eigenvector
$`v_{\omega} = \delta_0 + \omega^2 \delta_1 + \omega \delta_2` of $`\tau = (0 1 2)`, which is the
image of $`\alpha` under the transposition $`(0 1)`. -/
noncomputable def symmetricGroupThreeBeta (hω : IsPrimitiveRoot ω 3) :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  ω • symmetricGroupThreeEigenvector hω

variable (hω : IsPrimitiveRoot ω 3)

/-- The coordinates of $`\alpha`. -/
@[simp]
theorem coe_symmetricGroupThreeAlpha :
    (symmetricGroupThreeAlpha hω : MonoidAlgebra k (Fin 3)) =
      single 0 1 + ω • single 1 1 + ω ^ 2 • single 2 1 := by
  rw [symmetricGroupThreeAlpha, coe_symmetricGroupThreeEigenvector, ← pow_mul,
    show ω ^ (2 * 2) = ω by rw [show 2 * 2 = 3 + 1 by rfl, pow_succ, hω.pow_eq_one, one_mul]]

/-- The coordinates of $`\beta`. -/
@[simp]
theorem coe_symmetricGroupThreeBeta :
    (symmetricGroupThreeBeta hω : MonoidAlgebra k (Fin 3)) =
      ω • single 0 1 + single 1 1 + ω ^ 2 • single 2 1 := by
  rw [symmetricGroupThreeBeta, Submodule.coe_smul, coe_symmetricGroupThreeEigenvector]
  linear_combination (norm := module) hω.pow_eq_one • (single 1 1 : MonoidAlgebra k (Fin 3))

/-- *$`\tau \alpha = \omega^2 \alpha`.* -/
@[simp]
theorem standardRepresentation_finRotate_symmetricGroupThreeAlpha :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeAlpha hω) =
      ω ^ 2 • symmetricGroupThreeAlpha hω :=
  standardRepresentation_finRotate_symmetricGroupThreeEigenvector _

/-- *$`\tau \beta = \omega \beta`.* -/
@[simp]
theorem standardRepresentation_finRotate_symmetricGroupThreeBeta :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeBeta hω) =
      ω • symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeBeta, map_smul,
    standardRepresentation_finRotate_symmetricGroupThreeEigenvector]

/-- *$`\sigma \alpha = \beta`.* -/
@[simp]
theorem standardRepresentation_swap_symmetricGroupThreeAlpha :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeAlpha hω) =
      symmetricGroupThreeBeta hω := by
  rw [← toRepresentation_augmentationSubrepresentation,
    Subrepresentation.toRepresentation_apply_coe]
  simp only [coe_symmetricGroupThreeAlpha, coe_symmetricGroupThreeBeta, map_add, map_smul,
    Representation.ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  abel

/-- *$`\sigma \beta = \alpha`.* -/
@[simp]
theorem standardRepresentation_swap_symmetricGroupThreeBeta :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeBeta hω) =
      symmetricGroupThreeAlpha hω := by
  simpa using (standardRepresentation k (Fin 3)).inv_self_apply (Equiv.swap 0 1)
    (symmetricGroupThreeAlpha hω)

/-- The vectors $`\alpha` and $`\beta` are linearly independent: they are multiples of the
eigenvectors $`v_{\omega^2}` and $`v_{\omega}` of $`\tau` for the distinct eigenvalues $`\omega^2`
and {lean}`ω`. -/
private theorem linearIndependent_symmetricGroupThreeAlpha_beta :
    LinearIndependent k ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] := by
  have hne : ω ^ 2 ≠ ω := fun h => hω.ne_one (by norm_num) <|
    (mul_right_inj' (hω.ne_zero (by norm_num))).mp (by rw [← sq, h, mul_one])
  have h := (linearIndependent_symmetricGroupThreeEigenvector
    (hω.pow_of_coprime 2 (by norm_num)) hω hne).units_smul ![1, (hω.isUnit (by norm_num)).unit]
  convert h using 1
  ext i : 1
  fin_cases i <;> simp [symmetricGroupThreeAlpha, symmetricGroupThreeBeta, Units.smul_def]

/-- *The basis $`\alpha, \beta` of the standard module of $`S_3`*, in which $`\tau = (0 1 2)` is
diagonal with eigenvalues $`\omega^2, \omega` and $`\sigma = (0 1)` exchanges the two vectors. -/
noncomputable def symmetricGroupThreeBasis :
    Basis (Fin 2) k (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_symmetricGroupThreeAlpha_beta hω)
    (by rw [finrank_augmentationSubrepresentation]; simp)

/-- The first basis vector is $`\alpha`. -/
@[simp]
theorem symmetricGroupThreeBasis_zero :
    symmetricGroupThreeBasis hω 0 = symmetricGroupThreeAlpha hω := by
  simp [symmetricGroupThreeBasis]

/-- The second basis vector is $`\beta`. -/
@[simp]
theorem symmetricGroupThreeBasis_one :
    symmetricGroupThreeBasis hω 1 = symmetricGroupThreeBeta hω := by
  simp [symmetricGroupThreeBasis]

/-- $`\tau` is diagonal in the basis $`\alpha, \beta`, with eigenvalues $`\omega^2, \omega`. -/
private theorem standardRepresentation_finRotate_symmetricGroupThreeBasis (i : Fin 2) :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeBasis hω i) =
      ![ω ^ 2, ω] i • symmetricGroupThreeBasis hω i := by
  fin_cases i <;> simp

/-- $`\sigma` exchanges the two vectors of the basis $`\alpha, \beta`. -/
private theorem standardRepresentation_swap_symmetricGroupThreeBasis (i : Fin 2) :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeBasis hω i) =
      symmetricGroupThreeBasis hω (Equiv.swap 0 1 i) := by
  fin_cases i <;> simp

/-- The basis $`\alpha, \beta` lists $`\alpha` and then $`\beta`. -/
theorem coe_symmetricGroupThreeBasis :
    ⇑(symmetricGroupThreeBasis hω) =
      ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] := by
  ext i : 1
  fin_cases i <;> simp

end Eigenbasis

/-! ### The monomial bases of the symmetric powers -/

-- The symmetric power API asks for the scalars in `Type`.
variable {k : Type} [Field k] {ω : k} (hω : IsPrimitiveRoot ω 3)

/-- The monomial basis vector of $`\operatorname{Sym}^n V_3` indexed by the unordered tuple
{lean}`Sym.ofFn p` is the pure symmetric tensor of the basis vectors listed by {lean}`p`. -/
private theorem symmetricPower_symmetricGroupThreeBasis_ofFn {n : ℕ} {p : Fin n → Fin 2}
    {m : Fin n → (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule}
    (hm : ∀ i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] (p i) = m i) :
    (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p) = ⨂ₛ[k] i, m i := by
  rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
    coe_symmetricGroupThreeBasis]
  exact congrArg _ (funext hm)

/-- $`\tau` acts on the monomial basis vector of $`\operatorname{Sym}^n V_3` indexed by
{lean}`Sym.ofFn p` by the product of the eigenvalues $`\omega^2, \omega` listed by {lean}`p`. -/
private theorem symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn {n : ℕ}
    (p : Fin n → Fin 2) {c : k} (hc : ∏ i, ![ω ^ 2, ω] (p i) = c) :
    (standardRepresentation k (Fin 3)).symmetricPower n (finRotate 3)
        ((symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p)) =
      c • (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p) := by
  rw [Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
    Representation.symmetricPower_apply_tprod_of_apply_eq_smul _
      fun i => standardRepresentation_finRotate_symmetricGroupThreeBasis hω (p i), hc]

/-- $`\sigma` sends the monomial basis vector of $`\operatorname{Sym}^n V_3` indexed by
{lean}`Sym.ofFn p` to the one indexed by {lean}`Sym.ofFn q`, for any {lean}`q` listing the indices
of {lean}`p` with $`\alpha` and $`\beta` exchanged. -/
private theorem symmetricPower_swap_symmetricGroupThreeBasis_ofFn {n : ℕ}
    (p q : Fin n → Fin 2)
    (hq : (↑(List.ofFn (Equiv.swap 0 1 ∘ p)) : Multiset (Fin 2)) = ↑(List.ofFn q)) :
    (standardRepresentation k (Fin 3)).symmetricPower n (Equiv.swap 0 1)
        ((symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p)) =
      (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn q) := by
  rw [Representation.symmetricPower_apply,
    (symmetricGroupThreeBasis hω).map_symmetricPower_apply_eq_symmetricPower_map _ _ _
      (standardRepresentation_swap_symmetricGroupThreeBasis hω), Sym.map_ofFn]
  congr 1
  rwa [← Sym.coe_inj, Sym.coe_ofFn, Sym.coe_ofFn]

/-- *$`\tau \alpha^2 = \omega \alpha^2`*: the first eigenvalue of $`\tau` on the monomial basis
$`\alpha^2, \beta^2, \alpha\beta` of $`\operatorname{Sym}^2 V_3`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) =
      ω • (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := fun _ => ω ^ 2)
    fun _ => by simp]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination ω * hω.pow_eq_one

/-- *$`\tau \beta^2 = \omega^2 \beta^2`*: the second eigenvalue of $`\tau` on the monomial basis
$`\alpha^2, \beta^2, \alpha\beta` of $`\operatorname{Sym}^2 V_3`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeBeta :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) =
      ω ^ 2 • (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := fun _ => ω)
    fun _ => by simp]
  simp

/-- *$`\tau (\alpha\beta) = \alpha\beta`*: the third eigenvalue of $`\tau` on the monomial basis
$`\alpha^2, \beta^2, \alpha\beta` of $`\operatorname{Sym}^2 V_3` is $`1`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha_beta :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := ![ω ^ 2, ω])
    fun i => by fin_cases i <;> simp]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_succ, hω.pow_eq_one, one_smul]

/-! ### The symmetric square: $`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3` -/

/-- The linear map $`1 \oplus V_3 \to \operatorname{Sym}^2 V_3` sending the generator of the trivial
line to $`\alpha\beta`, and $`\alpha` and $`\beta` to $`\beta^2` and $`\alpha^2`. -/
private noncomputable def symSqMap :
    k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule →ₗ[k]
      Sym[k]^2 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  (LinearMap.toSpanSingleton k _ ((symmetricGroupThreeBasis hω).symmetricPower 2
      (Sym.ofFn ![0, 1]))).coprod
    ((symmetricGroupThreeBasis hω).constr k
      ![(symmetricGroupThreeBasis hω).symmetricPower 2 (Sym.ofFn ![1, 1]),
        (symmetricGroupThreeBasis hω).symmetricPower 2 (Sym.ofFn ![0, 0])])

private theorem symSqMap_inl (c : k) :
    symSqMap hω (c, 0) = c • (symmetricGroupThreeBasis hω).symmetricPower 2 (Sym.ofFn ![0, 1]) := by
  simp [symSqMap]

private theorem symSqMap_zero_smul (c : k)
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symSqMap hω (0, c • v) = c • symSqMap hω (0, v) := by
  rw [← map_smul, Prod.smul_mk, smul_zero]

private theorem symSqMap_alpha :
    symSqMap hω (0, symmetricGroupThreeAlpha hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 2 (Sym.ofFn ![1, 1]) := by
  simp [symSqMap, ← symmetricGroupThreeBasis_zero hω, -symmetricGroupThreeBasis_zero]

private theorem symSqMap_beta :
    symSqMap hω (0, symmetricGroupThreeBeta hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 2 (Sym.ofFn ![0, 0]) := by
  simp [symSqMap, ← symmetricGroupThreeBasis_one hω, -symmetricGroupThreeBasis_one]

private theorem symSqMap_surjective : Function.Surjective (symSqMap hω) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← ((symmetricGroupThreeBasis hω).symmetricPower 2).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rcases Sym.fin_two_two_cases s with rfl | rfl | rfl
  · exact ⟨(0, symmetricGroupThreeBeta hω), symSqMap_beta hω⟩
  · exact ⟨(1, 0), by rw [symSqMap_inl, one_smul]⟩
  · exact ⟨(0, symmetricGroupThreeAlpha hω), symSqMap_alpha hω⟩

private theorem symSqMap_bijective : Function.Bijective (symSqMap hω) := by
  -- The codomain is named explicitly: unifying it through `symSqMap` would have to identify the
  -- additive monoid structure of the symmetric power with the one underlying its additive group.
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V₂ := Sym[k]^2 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    ?_ (f := symSqMap hω)).2 (symSqMap_surjective hω), symSqMap_surjective hω⟩
  rw [Module.finrank_prod, SymmetricPower.finrank_eq, finrank_augmentationSubrepresentation]
  simp [Nat.multichoose_eq]

/-- {name}`symSqMap` commutes with $`\tau` and with $`\sigma`. -/
private theorem symSqMap_comp {g : Equiv.Perm (Fin 3)}
    (hg : g = finRotate 3 ∨ g = Equiv.swap 0 1) :
    symSqMap hω ∘ₗ ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
        (standardRepresentation k (Fin 3))) g =
      (standardRepresentation k (Fin 3)).symmetricPower 2 g ∘ₗ symSqMap hω := by
  have h3 := hω.pow_eq_one
  have τ01 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 1]
    (c := 1) (by simp [h3, ← pow_succ])
  have τ11 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![1, 1]
    (c := ω ^ 2) (by simp [sq])
  have τ00 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 0]
    (c := ω) (by simp; linear_combination ω * h3)
  have σ01 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 1] ![0, 1] (by decide)
  have σ11 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![1, 1] ![0, 0] (by decide)
  have σ00 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 0] ![1, 1] (by decide)
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) ((symmetricGroupThreeBasis hω).ext fun i => ?_)
  · rcases hg with rfl | rfl <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, Representation.prod_apply_apply,
        Representation.trivial_apply, map_zero, symSqMap_inl, one_smul, τ01, σ01]
  · rcases hg with rfl | rfl <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, symmetricGroupThreeBasis_zero,
        symmetricGroupThreeBasis_one, LinearMap.comp_apply, LinearMap.inr_apply,
        Representation.prod_apply_apply, map_zero,
        standardRepresentation_finRotate_symmetricGroupThreeAlpha,
        standardRepresentation_finRotate_symmetricGroupThreeBeta,
        standardRepresentation_swap_symmetricGroupThreeAlpha,
        standardRepresentation_swap_symmetricGroupThreeBeta, symSqMap_zero_smul,
        symSqMap_alpha, symSqMap_beta, τ11, τ00, σ11, σ00]

/-- *$`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3`.* The equivariant isomorphism from the sum of
the trivial and the standard representation of $`S_3` to the symmetric square of the standard
representation, sending the generator $`1` of the trivial line to $`\alpha\beta`, and $`\alpha` and
$`\beta` to $`\beta^2` and $`\alpha^2`. So the symmetric square is the sum of the trivial line
spanned by $`\alpha\beta` and a copy of the standard representation spanned by $`\alpha^2` and
$`\beta^2`. -/
noncomputable def symmetricGroupThreeSymSqEquiv :
    ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
      (standardRepresentation k (Fin 3))).Equiv
      ((standardRepresentation k (Fin 3)).symmetricPower 2) :=
  Representation.Equiv.ofClosureEqTop
    (LinearEquiv.ofBijective (symSqMap hω) (symSqMap_bijective hω))
    closure_finRotate_swap_eq_top (by
      rintro g (rfl | rfl)
      · exact LinearMap.congr_fun (symSqMap_comp hω (.inl rfl))
      · exact LinearMap.congr_fun (symSqMap_comp hω (.inr rfl)))

private theorem symmetricGroupThreeSymSqEquiv_apply
    (v : k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symmetricGroupThreeSymSqEquiv hω v = symSqMap hω v :=
  Representation.Equiv.ofClosureEqTop_apply _ _ _ _

/-- *$`1 \mapsto \alpha\beta`.* -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_one_zero :
    symmetricGroupThreeSymSqEquiv hω (1, 0) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i := by
  rw [symmetricGroupThreeSymSqEquiv_apply, symSqMap_inl, one_smul]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- *$`\alpha \mapsto \beta^2`.* -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_zero_alpha :
    symmetricGroupThreeSymSqEquiv hω (0, symmetricGroupThreeAlpha hω) =
      ⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeSymSqEquiv_apply, symSqMap_alpha]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- *$`\beta \mapsto \alpha^2`.* -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_zero_beta :
    symmetricGroupThreeSymSqEquiv hω (0, symmetricGroupThreeBeta hω) =
      ⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω := by
  rw [symmetricGroupThreeSymSqEquiv_apply, symSqMap_beta]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- The inverse of $`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3` sends $`\alpha\beta` to the
generator $`1` of the trivial line. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_alpha_beta :
    (symmetricGroupThreeSymSqEquiv hω).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i) = (1, 0) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_one_zero, Representation.Equiv.symm_apply_apply]

/-- The inverse of $`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3` sends $`\alpha^2` to $`\beta`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_alpha :
    (symmetricGroupThreeSymSqEquiv hω).symm (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) =
      (0, symmetricGroupThreeBeta hω) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_zero_beta, Representation.Equiv.symm_apply_apply]

/-- The inverse of $`1 \oplus V_3 \simeq \operatorname{Sym}^2 V_3` sends $`\beta^2` to $`\alpha`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_beta :
    (symmetricGroupThreeSymSqEquiv hω).symm (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) =
      (0, symmetricGroupThreeAlpha hω) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_zero_alpha, Representation.Equiv.symm_apply_apply]

/-! ### The symmetric cube:
$`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3` -/

/-- The linear map $`1 \oplus \operatorname{sgn} \oplus V_3 \to \operatorname{Sym}^3 V_3` sending
the generators of the trivial and sign lines to $`\alpha^3 + \beta^3` and $`\alpha^3 - \beta^3`, and
$`\alpha` and $`\beta` to $`\alpha^2\beta` and $`\alpha\beta^2`. -/
private noncomputable def symCubeMap :
    k × k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule →ₗ[k]
      Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  (LinearMap.toSpanSingleton k _
      ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) +
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))).coprod
    ((LinearMap.toSpanSingleton k _
      ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) -
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))).coprod
      ((symmetricGroupThreeBasis hω).constr k
        ![(symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 1]),
          (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 1, 1])]))

private theorem symCubeMap_trivial (c : k) :
    symCubeMap hω (c, 0) =
      c • ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) +
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1])) := by
  simp [symCubeMap]

private theorem symCubeMap_sign (c : k) :
    symCubeMap hω (0, c, 0) =
      c • ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) -
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1])) := by
  simp [symCubeMap]

private theorem symCubeMap_zero_smul (c : k)
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symCubeMap hω (0, 0, c • v) = c • symCubeMap hω (0, 0, v) := by
  rw [← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero]

private theorem symCubeMap_alpha :
    symCubeMap hω (0, 0, symmetricGroupThreeAlpha hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 1]) := by
  simp [symCubeMap, ← symmetricGroupThreeBasis_zero hω, -symmetricGroupThreeBasis_zero]

private theorem symCubeMap_beta :
    symCubeMap hω (0, 0, symmetricGroupThreeBeta hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 1, 1]) := by
  simp [symCubeMap, ← symmetricGroupThreeBasis_one hω, -symmetricGroupThreeBasis_one]

/-- $`\alpha^3` and $`\beta^3` are the images of $`(1/2, 1/2, 0)` and $`(1/2, -1/2, 0)`: half the
sum and half the difference of $`\alpha^3 + \beta^3` and $`\alpha^3 - \beta^3`. -/
private theorem symCubeMap_inv_two (h2 : (2 : k) ≠ 0) :
    symCubeMap hω (2⁻¹, 2⁻¹, 0) =
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) ∧
      symCubeMap hω (2⁻¹, -2⁻¹, 0) =
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]) := by
  have hsplit (a b : k) :
      symCubeMap hω (a, b, 0) = symCubeMap hω (a, 0) + symCubeMap hω (0, b, 0) := by
    rw [← map_add]
    simp
  -- The identities `x = (x + y) / 2 + (x - y) / 2` and `y = (x + y) / 2 - (x - y) / 2`, stated in
  -- an arbitrary vector space so that they are not elaborated against the additive monoid
  -- structure of the symmetric power.
  have hhalf : ∀ {W : Type} [AddCommGroup W] [Module k W] (x y : W),
      (2 : k)⁻¹ • (x + y) + (2 : k)⁻¹ • (x - y) = x ∧
        (2 : k)⁻¹ • (x + y) + (-(2 : k)⁻¹) • (x - y) = y := by
    intro W _ _ x y
    constructor
    · rw [← smul_add, show x + y + (x - y) = (2 : k) • x by rw [two_smul]; abel,
        inv_smul_smul₀ h2]
    · rw [neg_smul, ← sub_eq_add_neg, ← smul_sub,
        show x + y - (x - y) = (2 : k) • y by rw [two_smul]; abel, inv_smul_smul₀ h2]
  have h := hhalf
    (W := Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]))
    ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))
  constructor <;> rw [hsplit, symCubeMap_trivial, symCubeMap_sign]
  exacts [h.1, h.2]

private theorem symCubeMap_surjective (h2 : (2 : k) ≠ 0) : Function.Surjective (symCubeMap hω) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← ((symmetricGroupThreeBasis hω).symmetricPower 3).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rcases Sym.fin_two_three_cases s with rfl | rfl | rfl | rfl
  · exact ⟨_, (symCubeMap_inv_two hω h2).1⟩
  · exact ⟨(0, 0, symmetricGroupThreeAlpha hω), symCubeMap_alpha hω⟩
  · exact ⟨(0, 0, symmetricGroupThreeBeta hω), symCubeMap_beta hω⟩
  · exact ⟨_, (symCubeMap_inv_two hω h2).2⟩

private theorem symCubeMap_bijective (h2 : (2 : k) ≠ 0) : Function.Bijective (symCubeMap hω) := by
  -- The codomain is named explicitly, as in `symSqMap_bijective`.
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V₂ := Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    ?_ (f := symCubeMap hω)).2 (symCubeMap_surjective hω h2), symCubeMap_surjective hω h2⟩
  rw [Module.finrank_prod, Module.finrank_prod, SymmetricPower.finrank_eq,
    finrank_augmentationSubrepresentation]
  simp [Nat.multichoose_eq]

/-- The sign of $`\tau = (0 1 2)` is $`1`. -/
private theorem coe_signLinearCharacter_finRotate :
    ((signLinearCharacter k (Fin 3) (finRotate 3) : kˣ) : k) = 1 := by
  rw [coe_signLinearCharacter_apply, sign_finRotate]
  norm_num

/-- The sign of $`\sigma = (0 1)` is $`-1`. -/
private theorem coe_signLinearCharacter_swap :
    ((signLinearCharacter k (Fin 3) (Equiv.swap 0 1) : kˣ) : k) = -1 := by
  rw [signLinearCharacter_swap (by decide), Units.val_neg, Units.val_one]

/-- {name}`symCubeMap` commutes with $`\tau` and with $`\sigma`. -/
private theorem symCubeMap_comp {g : Equiv.Perm (Fin 3)}
    (hg : g = finRotate 3 ∨ g = Equiv.swap 0 1) :
    symCubeMap hω ∘ₗ ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
        ((Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).prod
          (standardRepresentation k (Fin 3)))) g =
      (standardRepresentation k (Fin 3)).symmetricPower 3 g ∘ₗ symCubeMap hω := by
  have h3 := hω.pow_eq_one
  have τ000 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 0, 0]
    (c := 1) (by simp [Fin.prod_univ_three]; linear_combination (ω ^ 3 + 1) * h3)
  have τ111 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![1, 1, 1]
    (c := 1) (by simp [Fin.prod_univ_three]; linear_combination h3)
  have τ001 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 0, 1]
    (c := ω ^ 2) (by simp [Fin.prod_univ_three]; linear_combination ω ^ 2 * h3)
  have τ011 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 1, 1]
    (c := ω) (by simp [Fin.prod_univ_three]; linear_combination ω * h3)
  have σ000 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 0, 0] ![1, 1, 1]
    (by decide)
  have σ111 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![1, 1, 1] ![0, 0, 0]
    (by decide)
  have σ001 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 0, 1] ![0, 1, 1]
    (by decide)
  have σ011 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 1, 1] ![0, 0, 1]
    (by decide)
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.prod_ext (LinearMap.ext_ring ?_)
    ((symmetricGroupThreeBasis hω).ext fun i => ?_))
  · rcases hg with rfl | rfl <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, Representation.prod_apply_apply,
        Representation.trivial_apply, map_zero, symCubeMap_trivial, one_smul, map_add, τ000,
        τ111, σ000, σ111]
    exact add_comm _ _
  · rcases hg with rfl | rfl <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        Representation.prod_apply_apply, Representation.ofLinearCharacter_apply,
        coe_signLinearCharacter_finRotate, coe_signLinearCharacter_swap, map_zero,
        symCubeMap_sign, mul_one, one_smul, map_sub, τ000, τ111, σ000, σ111]
    exact (neg_one_smul k _).trans (neg_sub _ _)
  · rcases hg with rfl | rfl <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, symmetricGroupThreeBasis_zero,
        symmetricGroupThreeBasis_one, LinearMap.comp_apply, LinearMap.inr_apply,
        Representation.prod_apply_apply, map_zero,
        standardRepresentation_finRotate_symmetricGroupThreeAlpha,
        standardRepresentation_finRotate_symmetricGroupThreeBeta,
        standardRepresentation_swap_symmetricGroupThreeAlpha,
        standardRepresentation_swap_symmetricGroupThreeBeta, symCubeMap_zero_smul,
        symCubeMap_alpha, symCubeMap_beta, τ001, τ011, σ001, σ011]

/-- *$`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3`.* When $`2 \ne 0` in
{lean}`k`, the equivariant isomorphism from the sum of the trivial, the sign and the standard
representation of $`S_3` to the symmetric cube of the standard representation, sending the
generators of the trivial and sign lines to $`\alpha^3 + \beta^3` and $`\alpha^3 - \beta^3`, and
$`\alpha` and $`\beta` to $`\alpha^2\beta` and $`\alpha\beta^2`. -/
noncomputable def symmetricGroupThreeSymCubeEquiv (h2 : (2 : k) ≠ 0) :
    ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
      ((Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).prod
        (standardRepresentation k (Fin 3)))).Equiv
      ((standardRepresentation k (Fin 3)).symmetricPower 3) :=
  Representation.Equiv.ofClosureEqTop
    (LinearEquiv.ofBijective (symCubeMap hω) (symCubeMap_bijective hω h2))
    closure_finRotate_swap_eq_top (by
      rintro g (rfl | rfl)
      · exact LinearMap.congr_fun (symCubeMap_comp hω (.inl rfl))
      · exact LinearMap.congr_fun (symCubeMap_comp hω (.inr rfl)))

private theorem symmetricGroupThreeSymCubeEquiv_apply (h2 : (2 : k) ≠ 0)
    (v : k × k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symmetricGroupThreeSymCubeEquiv hω h2 v = symCubeMap hω v :=
  Representation.Equiv.ofClosureEqTop_apply _ _ _ _

/-- The basis vector $`\alpha^3` of the monomial basis of $`\operatorname{Sym}^3 V_3`, as a pure
tensor. -/
private theorem symmetricPower_symmetricGroupThreeBasis_three_alpha :
    (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) =
      ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω :=
  symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- The basis vector $`\beta^3` of the monomial basis of $`\operatorname{Sym}^3 V_3`, as a pure
tensor. -/
private theorem symmetricPower_symmetricGroupThreeBasis_three_beta :
    (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]) =
      ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω :=
  symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- *$`1 \mapsto \alpha^3 + \beta^3`.* -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_one_zero (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (1, 0) =
      (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) +
        ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_trivial, one_smul,
    symmetricPower_symmetricGroupThreeBasis_three_alpha,
    symmetricPower_symmetricGroupThreeBasis_three_beta]

/-- *$`\operatorname{sgn} \mapsto \alpha^3 - \beta^3`*: the generator of the sign line goes to
$`\alpha^3 - \beta^3`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_one_zero (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 1, 0) =
      (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) -
        ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_sign, one_smul,
    symmetricPower_symmetricGroupThreeBasis_three_alpha,
    symmetricPower_symmetricGroupThreeBasis_three_beta]

/-- *$`\alpha \mapsto \alpha^2\beta`.* -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_zero_alpha (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 0, symmetricGroupThreeAlpha hω) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeAlpha hω,
        symmetricGroupThreeBeta hω] i := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_alpha]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- *$`\beta \mapsto \alpha\beta^2`.* -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_zero_beta (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 0, symmetricGroupThreeBeta hω) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω,
        symmetricGroupThreeBeta hω] i := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_beta]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- The inverse of $`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3` sends
$`\alpha^3` to $`(1/2, 1/2, 0)`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) = (2⁻¹, 2⁻¹, 0) := by
  rw [← symmetricPower_symmetricGroupThreeBasis_three_alpha, ← (symCubeMap_inv_two hω h2).1,
    ← symmetricGroupThreeSymCubeEquiv_apply hω h2, Representation.Equiv.symm_apply_apply]

/-- The inverse of $`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3` sends
$`\beta^3` to $`(1/2, -1/2, 0)`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω) = (2⁻¹, -2⁻¹, 0) := by
  rw [← symmetricPower_symmetricGroupThreeBasis_three_beta, ← (symCubeMap_inv_two hω h2).2,
    ← symmetricGroupThreeSymCubeEquiv_apply hω h2, Representation.Equiv.symm_apply_apply]

/-- The inverse of $`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3` sends
$`\alpha^2\beta` to $`\alpha`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha_alpha_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeAlpha hω,
          symmetricGroupThreeBeta hω] i) = (0, 0, symmetricGroupThreeAlpha hω) := by
  rw [← symmetricGroupThreeSymCubeEquiv_apply_zero_zero_alpha hω h2,
    Representation.Equiv.symm_apply_apply]

/-- The inverse of $`1 \oplus \operatorname{sgn} \oplus V_3 \simeq \operatorname{Sym}^3 V_3` sends
$`\alpha\beta^2` to $`\beta`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha_beta_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω,
          symmetricGroupThreeBeta hω] i) = (0, 0, symmetricGroupThreeBeta hω) := by
  rw [← symmetricGroupThreeSymCubeEquiv_apply_zero_zero_beta hω h2,
    Representation.Equiv.symm_apply_apply]

end TauCeti
