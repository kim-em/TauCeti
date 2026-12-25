/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid.Exponent
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Group.Units.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rescaled action of the positive parahoric monoid on the Schur lattice

Let $`O` be a discrete valuation ring with fraction field $`L`, $`\pi` a uniformizer and $`\varpi`
its image in $`L^x`. Let $`b : \operatorname{Fin}(N) \to \beta` be a monotone ranking of the indices
into consecutive blocks and $`K` an ideal of $`O` in its maximal ideal, so that the positive
parahoric monoid $`\Delta` = {name}`TauCeti.positiveParahoricMonoid` $`b`, $`K`, $`\varpi`
$`\subseteq \operatorname{GL}_N(L)` is the union of the double cosets
$`\mathcal{Q} \nu_a(\varpi) \mathcal{Q}` with $`a` antitone, and carries the exponent map
$`e : \Delta \to \mathbb{Z}^N` ({name}`TauCeti.positiveParahoricExponent`).

For a Young diagram $`\mu` and $`d \in \mathbb{Z}`, $`\operatorname{GL}_N(L)` acts on
$`L^{\operatorname{BoundedSSYT}(N, \mu)}` through $`\rho` = {name}`TauCeti.DualWeylModule.schurRep`
$`\mu` $`d`, the Schur matrices twisted by $`\det^d`, of highest weight
$`\lambda = \operatorname{rowLen}(\mu) + d`; over $`\mathbb{C}`, when $`\mu` has at most $`N` rows,
it is irreducible
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv")}`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`).
Its integral points $`O^{\operatorname{BoundedSSYT}(N, \mu)}` form a lattice stable under
$`\operatorname{GL}_N(O)`. The lowest weight of $`\lambda` is $`w_0 \lambda`, the row
$`i \mapsto \lambda(N - 1 - i)`. The *rescaled action* is

$`g \mapsto \alpha(g)^{-1} \cdot \rho(g)`, where
$`\alpha(g) = \varpi^{\langle e(g), w_0 \lambda\rangle}`,

with $`\alpha` the weight character {name}`TauCeti.positiveParahoricCharacter` of the single weight
$`w_0 \lambda` at $`u = \varpi`, indexed by {name}`Unit`. The main result is that the rescaled
action preserves the lattice: every rescaled matrix has entries in $`O`
({forward}`TauCeti.map_positiveParahoricSchurMatrix`), so that the rescaled action is a monoid
homomorphism {forward}`TauCeti.positiveParahoricSchurMatrix` from $`\Delta` to the matrices over
$`O`.

The matrix $`\rho(g)` is also the transpose of the matrix, in the standard bideterminant basis, of
the substitution $`f \mapsto \det(g)^d \cdot f(g \cdot y)` on the dual Weyl module of column degrees
$`\operatorname{rowLen}(\mu)` ({name}`TauCeti.DualWeylModule.mvPolynomialMulLeft_bideterminant`). So
the integrality of the rescaled matrices says equally that the integral dual Weyl module is stable
under the rescaled substitution.

The proof checks this on the two kinds of factors of $`q_1 \nu_a(\varpi) q_2`. On the parahoric
$`\mathcal{Q} \subseteq \operatorname{GL}_N(O)` the character $`\alpha` is trivial and $`\rho` is
integral. The matrix $`\rho(\nu_a(\varpi))` is diagonal, with entry
$`\varpi^{\langle a \circ b, \operatorname{wt}(U) + d\rangle}` at the tableau $`U` of weight
$`\operatorname{wt}(U)`. As $`a \circ b` is antitone,
$`\langle a \circ b, wt(U)\rangle \ge \langle a \circ b, w_0 \mu\rangle` for the lowest weight
$`w_0 \mu = (i \mapsto \operatorname{rowLen}(\mu, N - 1 - i))` of $`\mu`
({name}`TauCeti.BoundedSSYT.sum_mul_rowLen_rev_le_sum_mul_weight`), so the rescaled matrix of
$`\nu_a(\varpi)` is the diagonal matrix of the nonnegative powers
$`\pi^{\langle a \circ b, wt(U)\rangle - \langle a \circ b, w_0 \mu\rangle}`.

In the setting of Caraiani–Newton, $`N = 2n`, the ranking $`b` describes the blocks of a standard
parabolic $`Q` contained in the Siegel parabolic, $`L` is the completion of the totally real field
at a place above $`p` that splits in the CM field, and $`\lambda` is the weight at an embedding
$`\tau` of $`L` into the coefficient field $`E`. Base change along $`\tau`
({forward}`TauCeti.map_positiveParahoricSchurMatrix_comp`) gives the integrality of the rescaled
action on the matrix model $`\operatorname{schurRep}(\mu, d)` at the single embedding $`\tau`. Its
identification with their coefficient module at $`\tau`, and their rescaling character over all
embeddings, are not formalized here.

## Main definitions

* {forward}`TauCeti.positiveParahoricSchurMatrix`: the rescaled integral action
  $`g \mapsto \alpha(g)^{-1} \cdot \rho(g)` of the positive parahoric monoid on
  $`O^{\operatorname{BoundedSSYT}(N, \mu)}`.

## Main results

* {forward}`TauCeti.map_positiveParahoricSchurMatrix`: its image over $`L` is
  $`\alpha(g)^{-1} \cdot \rho(g)`; in other words, the lattice is stable under the rescaled action.
* {forward}`TauCeti.map_positiveParahoricSchurMatrix_comp`: the same after base change along a ring
  homomorphism $`\tau` from $`L` to $`E`.
* {forward}`TauCeti.positiveParahoricSchurMatrix_map`: on the parahoric $`\mathcal{Q}` the rescaled
  action is the integral action $`\rho(q)` of $`\operatorname{GL}_N(O)`.
* {forward}`TauCeti.positiveParahoricSchurMatrix_blockCocharacter`: on $`\nu_a(\varpi)` it is the
  diagonal matrix of the powers
  $`\pi^{\langle a \circ b, wt(U)\rangle - \langle a \circ b, w_0 \mu\rangle}`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 (the rescaled action (2.1.7)) and Lemma 2.1.17 (stability of the lattice).
-/

public section

open Matrix

namespace TauCeti

open DualWeylModule

variable {O L β : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] [LinearOrder β] {N : ℕ} {b : Fin N → β} {K : Ideal O}
  {π : O} {ϖ : Lˣ} (μ : YoungDiagram) (d : ℤ) [DecidableEq (BoundedSSYT N μ)]
  (hK : K ≤ Ring.jacobson O) (hπ : Irreducible π) (hϖ : algebraMap O L π = ϖ)

/-- The rescaled action $`g \mapsto \alpha(g)^{-1} \cdot \rho(g)` over {lean}`L`, before its
integrality is known. -/
private noncomputable def rescaledSchurMatrixAux :
    positiveParahoricMonoid b K ϖ →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) L where
  toFun g := (((positiveParahoricCharacter b K hK hπ hϖ (fun _ : Unit ↦ ϖ)
      (fun _ i ↦ (μ.rowLen (Fin.rev i) : ℤ) + d) g)⁻¹ : Lˣ) : L) •
      (schurRep μ d (g : GL (Fin N) L) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) L)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv, Units.val_mul, Submonoid.coe_mul, smul_mul_smul_comm]

private theorem rescaledSchurMatrixAux_apply (g : positiveParahoricMonoid b K ϖ) :
    rescaledSchurMatrixAux μ d hK hπ hϖ g =
      (((positiveParahoricCharacter b K hK hπ hϖ (fun _ : Unit ↦ ϖ)
        (fun _ i ↦ (μ.rowLen (Fin.rev i) : ℤ) + d) g)⁻¹ : Lˣ) : L) •
        (schurRep μ d (g : GL (Fin N) L) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) L) :=
  (rfl)

private theorem rescaledSchurMatrixAux_map {q : GL (Fin N) O}
    (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    rescaledSchurMatrixAux μ d hK hπ hϖ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ =
      (schurRep μ d q : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O).map (algebraMap O L) := by
  ext T U
  simp only [rescaledSchurMatrixAux_apply, positiveParahoricCharacter_map hK hπ hϖ _ _ hq, inv_one,
    Units.val_one, one_smul, schurRep_map, GeneralLinearGroup.map_apply, Matrix.map_apply]

private theorem rescaledSchurMatrixAux_blockCocharacter (hb : Monotone b) {a : β → ℤ}
    (ha : Antitone a) :
    rescaledSchurMatrixAux μ d hK hπ hϖ
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      (diagonal fun U : BoundedSSYT N μ ↦ π ^ ((a ∘ b) ⬝ᵥ (fun i ↦ (U.weight i : ℤ)) -
        (a ∘ b) ⬝ᵥ fun i ↦ (μ.rowLen (Fin.rev i) : ℤ)).toNat).map (algebraMap O L) := by
  have hdet : GeneralLinearGroup.det (blockCocharacter b ϖ a) =
      ϖ ^ ((a ∘ b) ⬝ᵥ fun _ ↦ (1 : ℤ)) := by
    simp [blockCocharacter_def, dotProduct, Finset.prod_zpow_eq_zpow_sum]
  have hS : schurMatrix μ (blockCocharacter b ϖ a : Matrix (Fin N) (Fin N) L) =
      diagonal fun U : BoundedSSYT N μ ↦
        ((ϖ ^ ((a ∘ b) ⬝ᵥ fun i ↦ (U.weight i : ℤ)) : Lˣ) : L) := by
    rw [coe_blockCocharacter, schurMatrix_diagonal]
    congr 1
    funext U
    rw [dotProduct, ← Finset.prod_zpow_eq_zpow_sum, Units.coe_prod]
    simp [_root_.zpow_mul, Units.val_pow_eq_pow_val]
  ext U V
  simp only [rescaledSchurMatrixAux_apply, coe_schurRep_apply,
    positiveParahoricCharacter_blockCocharacter hK hπ hϖ _ _ ha, Fintype.prod_unique, hdet, hS,
    Matrix.smul_apply, Matrix.map_apply, diagonal_apply, smul_eq_mul]
  split_ifs with hUV
  · subst hUV
    have hle : (a ∘ b) ⬝ᵥ (fun i ↦ (μ.rowLen (Fin.rev i) : ℤ)) ≤
        (a ∘ b) ⬝ᵥ fun i ↦ (U.weight i : ℤ) := by
      simpa only [dotProduct, Function.comp_apply] using
        U.sum_mul_rowLen_rev_le_sum_mul_weight (ha.comp_monotone hb)
    -- both sides are powers of `ϖ`, whose exponents agree
    rw [map_pow_toNat_eq_val_zpow (algebraMap O L) hϖ (sub_nonneg.mpr hle)]
    simp only [← Units.val_mul, ← _root_.zpow_mul, ← _root_.zpow_neg, ← _root_.zpow_add]
    refine congrArg (fun k : ℤ ↦ ((ϖ ^ k : Lˣ) : L)) ?_
    simp only [dotProduct, Function.comp_apply, mul_add, Finset.sum_add_distrib, mul_one,
      ← Finset.sum_mul]
    ring
  · simp

/-- *Integrality of the rescaled action.* Every element of the positive parahoric monoid is a
product $`q_1 \nu_a(\varpi) q_2`, and the rescaled matrices of the three factors are integral. -/
private theorem exists_map_eq_rescaledSchurMatrixAux (hb : Monotone b)
    (g : positiveParahoricMonoid b K ϖ) :
    ∃ M : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O,
      M.map (algebraMap O L) = rescaledSchurMatrixAux μ d hK hπ hϖ g := by
  obtain ⟨q₁, hq₁, q₂, hq₂, a, ha, hg⟩ := (mem_positiveParahoricMonoid_iff hK hϖ).mp g.property
  have hg' : g = ⟨_, map_mem_positiveParahoricMonoid hq₁ ϖ⟩ *
      ⟨_, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ *
      ⟨_, map_mem_positiveParahoricMonoid hq₂ ϖ⟩ := Subtype.ext hg.symm
  refine ⟨(schurRep μ d q₁ : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O) *
    diagonal (fun U : BoundedSSYT N μ ↦ π ^ ((a ∘ b) ⬝ᵥ (fun i ↦ (U.weight i : ℤ)) -
      (a ∘ b) ⬝ᵥ fun i ↦ (μ.rowLen (Fin.rev i) : ℤ)).toNat) *
    (schurRep μ d q₂ : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O), ?_⟩
  rw [hg', map_mul, map_mul, rescaledSchurMatrixAux_map μ d hK hπ hϖ hq₁,
    rescaledSchurMatrixAux_map μ d hK hπ hϖ hq₂,
    rescaledSchurMatrixAux_blockCocharacter μ d hK hπ hϖ hb ha, Matrix.map_mul, Matrix.map_mul]

variable (b K) in
/-- The *rescaled action of the positive parahoric monoid on the Schur lattice* of highest weight
$`\lambda = \operatorname{rowLen}(\mu) + d`, for a monotone ranking {lean}`b`: the monoid
homomorphism to the matrices over {lean}`O` whose image over {lean}`L` is
$`g \mapsto \alpha(g)^{-1} \cdot \operatorname{schurRep}(\mu, d)(g)`, where
$`\alpha(g) = \varpi^{\langle e(g), w_0 \lambda\rangle}` is the weight character
{name}`TauCeti.positiveParahoricCharacter` of the lowest weight
$`w_0 \lambda = (i \mapsto \operatorname{rowLen}(\mu, N - 1 - i) + d)` at $`u = \varpi`
({forward}`TauCeti.map_positiveParahoricSchurMatrix`). That the rescaled matrices are integral is
the stability of the lattice $`O^{\operatorname{BoundedSSYT}(N, \mu)}` under the rescaled action. -/
noncomputable def positiveParahoricSchurMatrix (hb : Monotone b) :
    positiveParahoricMonoid b K ϖ →* Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O where
  toFun g := (exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb g).choose
  map_one' := Matrix.map_injective (IsFractionRing.injective O L) <| by
    dsimp only
    rw [(exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb 1).choose_spec, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' g h := Matrix.map_injective (IsFractionRing.injective O L) <| by
    dsimp only
    rw [Matrix.map_mul, (exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb _).choose_spec,
      (exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb _).choose_spec,
      (exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb _).choose_spec, map_mul]

variable (hb : Monotone b)

private theorem map_positiveParahoricSchurMatrix_eq_aux (g : positiveParahoricMonoid b K ϖ) :
    (positiveParahoricSchurMatrix b K μ d hK hπ hϖ hb g).map (algebraMap O L) =
      rescaledSchurMatrixAux μ d hK hπ hϖ g :=
  (exists_map_eq_rescaledSchurMatrixAux μ d hK hπ hϖ hb g).choose_spec

/-- *Stability of the Schur lattice under the rescaled action.* For {lean}`g` in the positive
parahoric monoid, $`\alpha(g)^{-1} \cdot \operatorname{schurRep}(\mu, d)(g)` is the integral matrix
{name}`TauCeti.positiveParahoricSchurMatrix` applied to {lean}`g`, where $`\alpha` is the weight
character {name}`TauCeti.positiveParahoricCharacter` of the lowest weight
$`w_0 \lambda = (i \mapsto \operatorname{rowLen}(\mu, N - 1 - i) + d)` at $`u = \varpi`, so that
$`\alpha(g) = \varpi^{\langle e(g), w_0 \lambda\rangle}`. -/
theorem map_positiveParahoricSchurMatrix (g : positiveParahoricMonoid b K ϖ) :
    (positiveParahoricSchurMatrix b K μ d hK hπ hϖ hb g).map (algebraMap O L) =
      (((positiveParahoricCharacter b K hK hπ hϖ (fun _ : Unit ↦ ϖ)
        (fun _ i ↦ (μ.rowLen (Fin.rev i) : ℤ) + d) g)⁻¹ : Lˣ) : L) •
        (schurRep μ d (g : GL (Fin N) L) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) L) :=
  (map_positiveParahoricSchurMatrix_eq_aux μ d hK hπ hϖ hb g).trans
    (rescaledSchurMatrixAux_apply μ d hK hπ hϖ g)

/-- *Stability of the lattice after base change.* For a ring homomorphism {lean}`τ : L →+* E`, the
rescaled action of {lean}`g` over {lean}`E` through {lean}`τ`,
$`\tau(\alpha(g))^{-1} \cdot \operatorname{schurRep}(\mu, d)(\tau(g))`, is the image of the integral
matrix {name}`TauCeti.positiveParahoricSchurMatrix` applied to {lean}`g` under {lean}`τ`. -/
theorem map_positiveParahoricSchurMatrix_comp {E : Type*} [CommRing E] (τ : L →+* E)
    (g : positiveParahoricMonoid b K ϖ) :
    (positiveParahoricSchurMatrix b K μ d hK hπ hϖ hb g).map (τ.comp (algebraMap O L)) =
      τ (((positiveParahoricCharacter b K hK hπ hϖ (fun _ : Unit ↦ ϖ)
        (fun _ i ↦ (μ.rowLen (Fin.rev i) : ℤ) + d) g)⁻¹ : Lˣ) : L) •
        (schurRep μ d (GeneralLinearGroup.map τ (g : GL (Fin N) L)) :
          Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) E) := by
  rw [RingHom.coe_comp, ← Matrix.map_map, map_positiveParahoricSchurMatrix, schurRep_map]
  ext T U
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    GeneralLinearGroup.map_apply]

/-- On the parahoric $`\mathcal{Q}`, where $`\alpha` is trivial, the rescaled action is the action
{lean}`schurRep μ d q` of $`\operatorname{GL}_N(O)` on the lattice. -/
@[simp]
theorem positiveParahoricSchurMatrix_map {q : GL (Fin N) O}
    (hq : q ∈ blockCongruenceSubgroup b ⊤ K) :
    positiveParahoricSchurMatrix b K μ d hK hπ hϖ hb
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ =
      (schurRep μ d q : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) O) :=
  Matrix.map_injective (IsFractionRing.injective O L) <| by
    dsimp only
    rw [map_positiveParahoricSchurMatrix_eq_aux]
    exact rescaledSchurMatrixAux_map μ d hK hπ hϖ hq

/-- The rescaled action of $`\nu_a(\varpi)`, for {lean}`a` antitone, is the diagonal matrix with
entry $`\pi^{\langle a \circ b, wt(U)\rangle - \langle a \circ b, w_0 \mu\rangle}` at the tableau
$`U`, where $`\operatorname{wt}(U)` is the weight of $`U` and
$`w_0 \mu = (i \mapsto \operatorname{rowLen}(\mu, N - 1 - i))`; the exponent is nonnegative
({name}`TauCeti.BoundedSSYT.sum_mul_rowLen_rev_le_sum_mul_weight`) and does not depend on {lean}`d`.
-/
@[simp]
theorem positiveParahoricSchurMatrix_blockCocharacter {a : β → ℤ} (ha : Antitone a) :
    positiveParahoricSchurMatrix b K μ d hK hπ hϖ hb
        ⟨blockCocharacter b ϖ a, blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      diagonal fun U : BoundedSSYT N μ ↦ π ^ ((a ∘ b) ⬝ᵥ (fun i ↦ (U.weight i : ℤ)) -
        (a ∘ b) ⬝ᵥ fun i ↦ (μ.rowLen (Fin.rev i) : ℤ)).toNat :=
  Matrix.map_injective (IsFractionRing.injective O L) <| by
    dsimp only
    rw [map_positiveParahoricSchurMatrix_eq_aux]
    exact rescaledSchurMatrixAux_blockCocharacter μ d hK hπ hϖ hb ha

end TauCeti
