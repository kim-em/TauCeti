/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.CompleteLattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracted subgroups of the centralizer of a character kernel

Let $`T = D(X)` be a chosen split maximal torus of an affine group $`G = \operatorname{Spec} H` over
a commutative ring $`R`, with character lattice $`X = \mathbb{Z}^r` written additively. For a
character $`\alpha \in X` and a cocharacter $`\psi` of $`T`, with image $`\lambda` in $`G`, this
file defines the closed subgroup

$`U_G(\lambda) \cap Z_G(\ker \alpha)`

of points of the centralizer of $`\ker \alpha` which are contracted to the identity by conjugation
with $`\lambda(t)` as $`t \to 0`. Since $`Z_G(\ker \alpha)` is closed and contains the image of
$`\lambda`, this is the dynamic unipotent subgroup $`U_{Z_G(\ker \alpha)}(\lambda)` of the
centralizer itself ({name}`BialgHom.quotientSupUnipotentDefiningHopfIdealIso`). Consequently it is
geometrically connected whenever $`G` is of finite type over a field, and smooth whenever $`G` is
smooth of finite type over a Noetherian ring, because the centralizer $`Z_G(\ker \alpha)` then is.
Classically, when $`G` is connected reductive over a field, $`\alpha` is a root and
$`\langle\alpha, \psi\rangle > 0`, this is the root group $`U_{\alpha}`, and replacing $`\psi` by
$`\psi^{-1}` gives $`U_{-\alpha}`; that identification is not proved here.

Its Lie algebra is computed from the weight decomposition
$`\mathfrak{g} = \bigoplus \chi, \mathfrak{g}_{\chi}` of $`\operatorname{Lie} G` under $`T`. The Lie
algebra of $`Z_G(\ker \alpha)` is $`\bigsqcup_{n \in \mathbb{Z}} \mathfrak{g}_{n\alpha}` and that of
$`U_G(\lambda)` is the sum of the $`\mathfrak{g}_{\chi}` with $`\langle\chi, \psi\rangle > 0`. Since
the weight spaces are independent, the two meet in

$`\operatorname{Lie}(U_G(\lambda) \cap Z_G(\ker \alpha)) = \bigsqcup_{n \in \mathbb{Z},\ 0 < n \cdot \langle\alpha, \psi\rangle} \mathfrak{g}_{n\alpha}`.

In particular this is $`\bigsqcup_{n > 0} \mathfrak{g}_{n\alpha}` whenever
$`\langle\alpha, \psi\rangle > 0`, independently of $`\psi`, and it is zero when
$`\langle\alpha, \psi\rangle = 0`. For $`\langle\alpha, \psi\rangle \ne 0` the weights $`n\alpha`
split by the sign of $`n \cdot \langle\alpha, \psi\rangle`, so the Lie algebras of
$`U_G(\lambda) \cap Z_G(\ker \alpha)`, of $`Z_G(T)` and of
$`U_G(\lambda^{-1}) \cap Z_G(\ker \alpha)` span the Lie algebra of $`Z_G(\ker \alpha)`: this is the
tangent form of the open cell $`U_{-\alpha} \times Z_G(T) \times U_{\alpha}` in the rank-one
centralizer. Apart from the smoothness and connectedness statements, nothing here assumes a field,
smoothness, reductivity, or that $`\alpha` is a root; the Lie-algebra statements assume only that
the augmentation cotangent module of $`H` is finite projective.

## Main declarations

* {forward}`TauCeti.SplitMaximalTorus.unipotentCentralizerKerHopfIdeal`: the closed subgroup
  $`U_G(\lambda) \cap Z_G(\ker \alpha)`.
* {forward}`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal_le_unipotentCentralizerKerHopfIdeal`
  and
  {forward}`TauCeti.SplitMaximalTorus.unipotentDefiningHopfIdeal_le_unipotentCentralizerKerHopfIdeal`:
  it lies in $`Z_G(\ker \alpha)` and in $`U_G(\lambda)`.
* {forward (full := TauCeti.SplitMaximalTorus.smoothCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal)}`SplitMaximalTorus.smoothCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal`:
  it is smooth when $`G` is.
* {forward (full := TauCeti.SplitMaximalTorus.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal)}`geometricallyConnectedCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal`:
  it is geometrically connected when $`G` is of finite type over a field.
* {forward}`TauCeti.SplitMaximalTorus.lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule`:
  its Lie algebra is
  $`\bigsqcup_{n \in \mathbb{Z},\ 0 < n \cdot \langle\alpha, \psi\rangle} \mathfrak{g}_{n\alpha}`.
* {forward (full := TauCeti.SplitMaximalTorus.lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule_of_pairing_pos)}`SplitMaximalTorus.lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule_of_pairing_pos`:
  for $`\langle\alpha, \psi\rangle > 0` its Lie algebra is
  $`\bigsqcup_{n > 0} \mathfrak{g}_{n\alpha}`.
* {forward (full := TauCeti.SplitMaximalTorus.lieSubalgebra_unipotentCentralizerKerHopfIdeal_eq_bot_of_pairing_eq_zero)}`SplitMaximalTorus.lieSubalgebra_unipotentCentralizerKerHopfIdeal_eq_bot_of_pairing_eq_zero`:
  for $`\langle\alpha, \psi\rangle = 0` its Lie algebra is zero.
* {forward}`TauCeti.SplitMaximalTorus.lieSubalgebra_centralizerKerHopfIdeal_toSubmodule_eq_sup`: for
  $`\langle\alpha, \psi\rangle \ne 0` the Lie algebras of $`U_G(\lambda) \cap Z_G(\ker \alpha)`,
  $`Z_G(T)` and $`U_G(\lambda^{-1}) \cap Z_G(\ker \alpha)` span that of $`Z_G(\ker \alpha)`.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* T. A. Springer, _Linear Algebraic Groups_, 2nd ed. (1998), §§7.1 and 8.1.
* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), §13.18.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- *The subgroup $`U_G(\lambda) \cap Z_G(\ker \alpha)`* of points of the centralizer of the kernel
of the character {lean}`α` contracted to the identity by the cocharacter $`\lambda` of $`G` given by
the cocharacter {lean}`ψ` of the split maximal torus. -/
noncomputable def unipotentCentralizerKerHopfIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) : HopfIdeal R H :=
  T.centralizerKerHopfIdeal α ⊔ (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal

/-- $`U_G(\lambda) \cap Z_G(\ker \alpha)` is cut out by the equations of both subgroups. -/
theorem unipotentCentralizerKerHopfIdeal_def (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    T.unipotentCentralizerKerHopfIdeal α ψ =
      T.centralizerKerHopfIdeal α ⊔
        (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal :=
  (rfl)

/-- *$`U_G(\lambda) \cap Z_G(\ker \alpha) \subseteq Z_G(\ker \alpha)`*. -/
theorem centralizerKerHopfIdeal_le_unipotentCentralizerKerHopfIdeal
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    T.centralizerKerHopfIdeal α ≤ T.unipotentCentralizerKerHopfIdeal α ψ :=
  le_sup_left

/-- *$`U_G(\lambda) \cap Z_G(\ker \alpha) \subseteq U_G(\lambda)`*. -/
theorem unipotentDefiningHopfIdeal_le_unipotentCentralizerKerHopfIdeal
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal ≤
      T.unipotentCentralizerKerHopfIdeal α ψ :=
  le_sup_right

/-- The kernel of $`-\alpha` is the kernel of {lean}`α`, so the subgroup only depends on {lean}`α`
up to sign; the opposite subgroup is obtained by inverting the cocharacter instead. -/
@[simp]
theorem unipotentCentralizerKerHopfIdeal_neg (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    T.unipotentCentralizerKerHopfIdeal (-α) ψ = T.unipotentCentralizerKerHopfIdeal α ψ := by
  rw [unipotentCentralizerKerHopfIdeal_def, unipotentCentralizerKerHopfIdeal_def,
    centralizerKerHopfIdeal_neg]

/-! ### Smoothness and connectedness -/

/-- *$`U_G(\lambda) \cap Z_G(\ker \alpha)` is smooth* when $`G` is smooth of finite type over a
Noetherian ring: it is the dynamic unipotent subgroup of the centralizer $`Z_G(\ker \alpha)`, which
is then smooth. -/
theorem smoothCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal [IsNoetherianRing R]
    [Algebra.Smooth R H] (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (T.unipotentCentralizerKerHopfIdeal α ψ)) := by
  have hZ : smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (T.centralizerKerHopfIdeal α)) := by
    rw [centralizerKerHopfIdeal_def]
    exact BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of R H) (T.kerCoordinateMap α)
  rw [unipotentCentralizerKerHopfIdeal_def]
  exact BialgHom.smoothCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal
    (T.centralizerKerHopfIdeal_toIdeal_le_ker_cocharacter α ψ) hZ

/-- *$`U_G(\lambda) \cap Z_G(\ker \alpha)` is geometrically connected* when $`G` is of finite type
over a field, with no smoothness assumption on $`G`: it is the dynamic unipotent subgroup of the
centralizer $`Z_G(\ker \alpha)`. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_unipotentCentralizerKerHopfIdeal
    {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (T : SplitMaximalTorus k H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient H (T.unipotentCentralizerKerHopfIdeal α ψ)) := by
  rw [unipotentCentralizerKerHopfIdeal_def]
  exact BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal
    (T.centralizerKerHopfIdeal_toIdeal_le_ker_cocharacter α ψ)

/-! ### Lie algebras -/

section Lie

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- A tangent vector lies in the Lie algebra of $`U_G(\lambda) \cap Z_G(\ker \alpha)` exactly when
it is a sum of weight vectors of {lean}`T` whose weights are the multiples $`n \cdot \alpha` with
$`0 < n \cdot \langle\alpha, \psi\rangle`. -/
theorem cotangentLinearEquiv_mem_lieSubalgebra_unipotentCentralizerKerHopfIdeal_iff
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.cotangentLinearEquiv (B := R) x ∈
        (T.unipotentCentralizerKerHopfIdeal α ψ).lieSubalgebra (B := R) ↔
      x ∈ ⨆ (n : ℤ) (_ : 0 < n * DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ),
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (n • α)) := by
  let 𝔤 := Derivation.adjointWeightSpace (R := R) T.coordinateMap.hom
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let : DecidableEq (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := Classical.decEq _
  have hind := (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
  -- The Lie algebra of `U_G(λ)`, read in the cotangent dual.
  have hU : Derivation.cotangentLinearEquiv (B := R) x ∈
        (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := R) ↔
      x ∈ ⨆ (χ) (_ : 0 < DiagonalizableGroup.pairing χ ψ), 𝔤 χ := by
    rw [← LieSubalgebra.mem_toSubmodule,
      BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  -- The multiples of `α`, as a predicate on characters.
  have hZ : (⨆ n : ℤ, 𝔤 (Multiplicative.ofAdd (n • α))) =
      ⨆ (χ) (_ : ∃ n : ℤ, χ = Multiplicative.ofAdd (n • α)), 𝔤 χ := by
    simp only [iSup_exists]
    rw [iSup_comm]
    simp only [iSup_iSup_eq_left]
    -- The sides differ only in the carrier `SplitTorus.characterGroup`, which unfolds to
    -- `Multiplicative (ULift (Fin r) →₀ ℤ)` by definition.
    rfl
  rw [unipotentCentralizerKerHopfIdeal_def, HopfIdeal.mem_lieSubalgebra_sup_iff,
    cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff, hU, ← Submodule.mem_inf,
    hZ, hind.iSup₂_inf_iSup₂_eq_iSup₂_and]
  -- Reindex the characters `χ = n • α` by the integers `n`.
  simp only [iSup_and, iSup_exists]
  rw [iSup_comm]
  simp only [iSup_iSup_eq_left, ofAdd_zsmul, DiagonalizableGroup.pairing_zpow_left]
  -- The sides differ only in the carrier `SplitTorus.characterGroup`, which unfolds to
  -- `Multiplicative (ULift (Fin r) →₀ ℤ)` by definition.
  rfl

/-- *The Lie algebra of $`U_G(\lambda) \cap Z_G(\ker \alpha)` is
$`\bigsqcup_{n \in \mathbb{Z},\ 0 < n \cdot \langle\alpha, \psi\rangle} \mathfrak{g}_{n\alpha}`*,
transported along cotangent duality. -/
theorem lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    ((T.unipotentCentralizerKerHopfIdeal α ψ).lieSubalgebra (B := R)).toSubmodule =
      (⨆ (n : ℤ) (_ : 0 < n * DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ),
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (n • α))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) :
          Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R]
            Derivation R H (Bialgebra.CounitAlgebra R H R)) := by
  ext d
  rw [LieSubalgebra.mem_toSubmodule, Submodule.mem_map_equiv,
    ← cotangentLinearEquiv_mem_lieSubalgebra_unipotentCentralizerKerHopfIdeal_iff,
    LinearEquiv.apply_symm_apply]

/-- *For $`\langle\alpha, \psi\rangle > 0` the Lie algebra of $`U_G(\lambda) \cap Z_G(\ker \alpha)`
is $`\bigsqcup_{n > 0} \mathfrak{g}_{n\alpha}`*, the sum of the weight spaces of {lean}`T` on the
positive multiples of {lean}`α`; in particular it does not depend on the choice of such a {lean}`ψ`.
-/
theorem lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule_of_pairing_pos
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (hψ : 0 < DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ) :
    ((T.unipotentCentralizerKerHopfIdeal α ψ).lieSubalgebra (B := R)).toSubmodule =
      (⨆ (n : ℤ) (_ : 0 < n),
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (n • α))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) :
          Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R]
            Derivation R H (Bialgebra.CounitAlgebra R H R)) := by
  rw [lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule]
  simp only [mul_pos_iff_of_pos_right hψ]

/-- *For $`\langle\alpha, \psi\rangle = 0` the Lie algebra of $`U_G(\lambda) \cap Z_G(\ker \alpha)`
is zero.* -/
@[simp]
theorem lieSubalgebra_unipotentCentralizerKerHopfIdeal_eq_bot_of_pairing_eq_zero
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (hψ : DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ = 0) :
    (T.unipotentCentralizerKerHopfIdeal α ψ).lieSubalgebra (B := R) = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_eq_bot,
    lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule]
  simp [hψ]

/-- *The Lie algebra of $`Z_G(\ker \alpha)` is spanned by those of
$`U_G(\lambda) \cap Z_G(\ker \alpha)`, $`Z_G(T)` and $`U_G(\lambda^{-1}) \cap Z_G(\ker \alpha)`*
whenever $`\langle\alpha, \psi\rangle \ne 0`: the weight spaces $`\mathfrak{g}_{n\alpha}` split into
those with $`n \cdot \langle\alpha, \psi\rangle` positive, zero and negative. This is the tangent
form of the open cell $`U_{-\alpha} \times Z_G(T) \times U_{\alpha}` of the rank-one centralizer. -/
theorem lieSubalgebra_centralizerKerHopfIdeal_toSubmodule_eq_sup (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (hψ : DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ ≠ 0) :
    ((T.centralizerKerHopfIdeal α).lieSubalgebra (B := R)).toSubmodule =
      ((T.unipotentCentralizerKerHopfIdeal α ψ).lieSubalgebra (B := R)).toSubmodule ⊔
        ((BialgHom.centralizerHopfIdeal T.coordinateMap.hom).lieSubalgebra (B := R)).toSubmodule ⊔
        ((T.unipotentCentralizerKerHopfIdeal α ψ⁻¹).lieSubalgebra (B := R)).toSubmodule := by
  rw [← centralizerKerHopfIdeal_zero, lieSubalgebra_centralizerKerHopfIdeal_toSubmodule,
    lieSubalgebra_centralizerKerHopfIdeal_toSubmodule,
    lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule,
    lieSubalgebra_unipotentCentralizerKerHopfIdeal_toSubmodule,
    DiagonalizableGroup.pairing_inv_right, ← Submodule.map_sup,
    ← Submodule.map_sup]
  congr 1
  have h := iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg
    (fun n ↦ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (n • α))) hψ
  simp only [smul_zero, zero_smul, iSup_const] at h ⊢
  exact h

end Lie

end TauCeti.SplitMaximalTorus
