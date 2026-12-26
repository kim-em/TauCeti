/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Idempotent
public import TauCeti.RepresentationTheory.Symmetric.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# The Specht module of the conjugate partition

Tensoring a Specht module with the sign representation gives the Specht module of the conjugate
partition: $`S^{\mu} \otimes \operatorname{sgn} \cong S^{\mu^t}`. This is the representation-level
form of the row/column symmetry of Young diagrams, and its trace is the character identity
$`\chi^{\mu^t}(\sigma) = \operatorname{sgn}(\sigma) \chi^{\mu}(\sigma)`.

The isomorphism comes from an explicit map between the Young-symmetrizer left ideals. Let $`\psi` =
{name}`TauCeti.YoungTableau.signTransposeAlgEquiv` applied to $`\mu` be the sign-transpose
isomorphism of group algebras, so that $`\psi(a_t) = b_{t^t}` and $`\psi(b_t) = a_{t^t}`. Then

$`F_t : \mathbb{Q}[S_n] c_t \to \mathbb{Q}[S_n] c_{t^t}`, $`F_t(x) = \psi(x) b_{t^t}`

is well defined: $`\psi(y c_t) b_{t^t} = \psi(y) b_{t^t} a_{t^t} b_{t^t}`. The right factor
$`b_{t^t}` matters, since $`\psi(y c_t)` itself lies in the opposite-order ideal
$`\mathbb{Q}[S_n] b_{t^t} a_{t^t}`. The map $`F_t` is $`\psi`-semilinear, so it intertwines the
action on the source twisted by the sign with the action on the target.

$`F_t` is not an involution: $`F_{t^t} (F_t x) = \psi(\psi(x)) c_{t^{tt}} = \kappa_t \psi(\psi(x))`,
where $`\psi \circ \psi` is the relabelling from $`\mu` to $`\mu^{tt}` and
$`\kappa_t = n! / \dim \mathbb{Q}[S_n] c_t` is the scalar of the essential idempotence
$`c_t c_t = \kappa_t c_t`. Already for $`\mu = (2)` this scalar is $`2`. It is nonzero, so $`F_t` is
nonzero, and Schur's lemma makes it bijective.

## Main definitions

* {forward}`TauCeti.YoungTableau.spechtIdealSignTranspose`: the intertwiner $`F_t`.
* {forward}`TauCeti.YoungTableau.spechtIdealSignTransposeEquiv`: $`F_t` as an equivalence of
  representations.
* {forward}`TauCeti.YoungTableau.spechtSubrepresentationTensorSignEquiv`: the resulting equivalence
  $`S^{\mu} \otimes \operatorname{sgn} \simeq S^{\mu^t}` between the polytabloid Specht modules of
  the diagrams $`\mu` and $`\mu^t`.
* {forward}`TauCeti.spechtModuleTensorSignIso`: the partition-level isomorphism
  $`S^{\mu} \otimes \operatorname{sgn} \cong S^{\mu^t}`, chosen by the row-superstandard tableau.
* {forward}`TauCeti.spechtModuleCharTwistSignEquiv`: the same isomorphism as an equivalence of
  representations out of the sign twist {name}`Representation.charTwist`.

## Main results

* {forward}`TauCeti.YoungTableau.spechtIdealSignTranspose_transpose_apply_coe`: the composite
  $`F_{t^t} \circ F_t` is $`\kappa_t` times the relabelling.
* {forward}`TauCeti.YoungTableau.coe_spechtIdealSignTransposeEquiv_symm_apply`: the inverse of
  $`F_t` is $`\kappa_t^{-1} F_{t^t}` after the relabelling.
* {forward}`TauCeti.YoungTableau.spechtIdealSignTranspose_relabelEquiv_apply_coe`: changing the
  tableau changes $`F_t` by the sign of the relabelling.
* {forward}`TauCeti.YoungTableau.factorial_div_finrank_spechtIdeal_transpose`:
  $`\kappa_{t^t} = \kappa_t`.
* {forward}`TauCeti.isoToLinearEquiv_spechtModuleTensorSignIso_apply`: the partition-level
  isomorphism is the tableau-level equivalence of the row-superstandard tableau.
* {forward}`TauCeti.spechtModuleCharTwistSignEquiv_apply`,
  {forward}`TauCeti.spechtModuleCharTwistSignEquiv_symm_apply`: the sign-twist form on elements.
* {forward}`TauCeti.spechtModule_tensor_sign_iso`:
  *$`S^{\mu} \otimes \operatorname{sgn} \cong S^{\mu^t}`* in
  {forward_lean}`FDRep ℚ (Equiv.Perm (Fin n))`.
* {forward}`TauCeti.spechtChar_conjugate`:
  *$`\chi^{\mu^t}(\sigma) = \operatorname{sgn}(\sigma) \chi^{\mu}(\sigma)`*.
* {forward}`TauCeti.spechtChar_eq_zero_of_conjugate_eq`: the character of a self-conjugate shape
  vanishes on the odd permutations.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4, Exercise 4.4.
* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Theorem
  8.15.
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace TauCeti

namespace YoungTableau

variable {μ : YoungDiagram}

noncomputable section

/-- $`\psi(x) b_{t^t}` lies in the left ideal of $`c_{t^t}` for {lean}`x` in the left ideal of
$`c_t`. -/
private theorem signTransposeAlgEquiv_mul_columnAntisymmetrizer_mem {t : YoungTableau μ}
    {x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))} (hx : x ∈ spechtIdeal t) :
    signTransposeAlgEquiv ℚ μ x * columnAntisymmetrizer (transpose t) ∈
      spechtIdeal (transpose t) := by
  obtain ⟨a, rfl⟩ := (mem_spechtIdeal_iff t x).mp hx
  rw [mem_spechtIdeal_iff]
  refine ⟨signTransposeAlgEquiv ℚ μ a * columnAntisymmetrizer (transpose t), ?_⟩
  rw [map_mul, signTransposeAlgEquiv_youngSymmetrizer, youngSymmetrizer_def]
  simp only [mul_assoc]

/-- The underlying linear map $`x \mapsto \psi(x) b_{t^t}` of the sign-transpose intertwiner. -/
private def spechtIdealSignTransposeLinearMap (t : YoungTableau μ) :
    spechtIdeal t →ₗ[ℚ] spechtIdeal (transpose t) where
  toFun x :=
    ⟨signTransposeAlgEquiv ℚ μ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) *
        columnAntisymmetrizer (transpose t),
      signTransposeAlgEquiv_mul_columnAntisymmetrizer_mem x.property⟩
  map_add' x y := Subtype.ext <| by
    simp only [Submodule.coe_add, map_add, add_mul]
  map_smul' r x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc, RingHom.id_apply]

private theorem coe_spechtIdealSignTransposeLinearMap_apply (t : YoungTableau μ)
    (x : spechtIdeal t) :
    (spechtIdealSignTransposeLinearMap t x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.card))) =
      signTransposeAlgEquiv ℚ μ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) *
        columnAntisymmetrizer (transpose t) :=
  rfl

/-- The *sign-transpose intertwiner* $`F_t : \mathbb{Q}[S_n] c_t \to \mathbb{Q}[S_n] c_{t^t}`,
$`x \mapsto \psi(x) b_{t^t}`. It intertwines the action on $`\mathbb{Q}[S_n] c_t` twisted by the
sign with the action on $`\mathbb{Q}[S_n] c_{t^t}`, the symmetric groups on the labels of {lean}`μ`
and of $`\mu^t` being identified. It is not the bare $`\psi`, which lands in the opposite-order
ideal $`\mathbb{Q}[S_n] b_{t^t} a_{t^t}`. -/
def spechtIdealSignTranspose (t : YoungTableau μ) :
    (Representation.charTwist (signLinearCharacter ℚ (Fin μ.card))
        (spechtIdealRep t).ρ).IntertwiningMap
      ((spechtIdealRep (transpose t)).ρ.comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) where
  toLinearMap := spechtIdealSignTransposeLinearMap t
  isIntertwining' g := LinearMap.ext fun x => Subtype.ext <| by
    -- Unpack the two actions into products in the group algebras.
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply,
      Representation.charTwist_apply_apply, MulEquiv.coe_toMonoidHom, map_smul,
      spechtIdealRep_ρ_apply_coe, coe_spechtIdealSignTransposeLinearMap_apply,
      Submodule.coe_smul_of_tower, coe_spechtIdealSignTransposeLinearMap_apply,
      spechtIdealRep_ρ_apply_coe, coe_signLinearCharacter_apply]
    -- `ψ(g x) = ψ(g) ψ(x)` and `sgn(g) ψ(g)` is the group element `g` read on the labels of `μᵗ`.
    rw [map_mul, ← signTransposeAlgEquiv_sign_smul_single, map_smul]
    simp only [smul_mul_assoc, mul_assoc]

/-- The sign-transpose intertwiner is $`x \mapsto \psi(x) b_{t^t}`. -/
@[simp]
theorem coe_spechtIdealSignTranspose_apply (t : YoungTableau μ) (x : spechtIdeal t) :
    ((spechtIdealSignTranspose t x : spechtIdeal (transpose t)) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.card))) =
      signTransposeAlgEquiv ℚ μ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) *
        columnAntisymmetrizer (transpose t) :=
  (rfl)

/-- *The composite $`F_{t^t} \circ F_t` is $`\kappa_t` times the relabelling*, for
$`\kappa_t = n! / \dim \mathbb{Q}[S_n] c_t`: the two signs cancel and the factors
$`a_{t^{tt}} b_{t^{tt}}` left behind are $`c_{t^{tt}}`, which is $`c_t` relabelled. In particular
$`F_t` is not an involution in general. -/
theorem spechtIdealSignTranspose_transpose_apply_coe (t : YoungTableau μ) (x : spechtIdeal t) :
    ((spechtIdealSignTranspose (transpose t) (spechtIdealSignTranspose t x) :
        spechtIdeal (transpose (transpose t))) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.transpose.card))) =
      ((μ.card.factorial : ℚ) / (finrank ℚ (spechtIdeal t) : ℚ)) •
        MonoidAlgebra.domCongr ℚ ℚ
          (finCongr ((YoungDiagram.card_transpose μ).symm.trans
            (YoungDiagram.card_transpose μ.transpose).symm)).permCongrHom
          (x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) := by
  rw [← map_smul, ← mul_youngSymmetrizer_of_mem_spechtIdeal x.property, map_mul,
    ← signTransposeAlgEquiv_transpose_apply, ← signTransposeAlgEquiv_transpose_apply,
    coe_spechtIdealSignTranspose_apply, coe_spechtIdealSignTranspose_apply]
  simp [mul_assoc]

/-- The scalar $`\kappa_t = n! / \dim \mathbb{Q}[S_n] c_t` is nonzero. -/
private theorem factorial_div_finrank_spechtIdeal_ne_zero (t : YoungTableau μ) :
    (μ.card.factorial : ℚ) / (finrank ℚ (spechtIdeal t) : ℚ) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr μ.card.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (finrank_spechtIdeal_pos t).ne')

/-- The sign-transpose intertwiner is nonzero: $`F_{t^t} (F_t c_t)` is a nonzero multiple of the
nonzero element $`c_t`, relabelled. -/
theorem spechtIdealSignTranspose_ne_zero (t : YoungTableau μ) : spechtIdealSignTranspose t ≠ 0 := by
  intro h
  have hc := spechtIdealSignTranspose_transpose_apply_coe t
    ⟨youngSymmetrizer (R := ℚ) t, youngSymmetrizer_mem_spechtIdeal t⟩
  have h0 : spechtIdealSignTranspose t
      ⟨youngSymmetrizer (R := ℚ) t, youngSymmetrizer_mem_spechtIdeal t⟩ = 0 := by
    rw [h, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  rw [h0, map_zero, Submodule.coe_zero, eq_comm, smul_eq_zero, EmbeddingLike.map_eq_zero_iff] at hc
  exact youngSymmetrizer_ne_zero t (hc.resolve_left (factorial_div_finrank_spechtIdeal_ne_zero t))

/-- *The sign-transpose intertwiner is an equivalence of representations*, by Schur's lemma: it
is a nonzero map between irreducible representations. -/
def spechtIdealSignTransposeEquiv (t : YoungTableau μ) :
    (Representation.charTwist (signLinearCharacter ℚ (Fin μ.card)) (spechtIdealRep t).ρ).Equiv
      ((spechtIdealRep (transpose t)).ρ.comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) :=
  haveI : Representation.IsIrreducible ((spechtIdealRep (transpose t)).ρ.comp
      (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) :=
    (MulEquiv.isIrreducible_comp_equiv_iff
      (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom
      (spechtIdealRep (transpose t)).ρ).mpr inferInstance
  (spechtIdealSignTranspose t).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero
      (spechtIdealSignTranspose t)).resolve_right (spechtIdealSignTranspose_ne_zero t))

/-- The equivalence $`F_t` is the sign-transpose intertwiner on elements. -/
@[simp]
theorem spechtIdealSignTransposeEquiv_apply (t : YoungTableau μ) (x : spechtIdeal t) :
    spechtIdealSignTransposeEquiv t x = spechtIdealSignTranspose t x :=
  (rfl)

/-- *The inverse of $`F_t` is $`\kappa_t^{-1} F_{t^t}` after the relabelling* from $`\mu^{tt}` back
to {lean}`μ`. -/
theorem coe_spechtIdealSignTransposeEquiv_symm_apply (t : YoungTableau μ)
    (y : spechtIdeal (transpose t)) :
    (((spechtIdealSignTransposeEquiv t).symm y : spechtIdeal t) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card))) =
      ((μ.card.factorial : ℚ) / (finrank ℚ (spechtIdeal t) : ℚ))⁻¹ •
        (MonoidAlgebra.domCongr ℚ ℚ
          (finCongr ((YoungDiagram.card_transpose μ).symm.trans
            (YoungDiagram.card_transpose μ.transpose).symm)).permCongrHom).symm
          ((spechtIdealSignTranspose (transpose t) y : spechtIdeal (transpose (transpose t))) :
            MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.transpose.card))) := by
  have hy : spechtIdealSignTranspose t ((spechtIdealSignTransposeEquiv t).symm y) = y :=
    (spechtIdealSignTransposeEquiv t).apply_symm_apply y
  rw [eq_inv_smul_iff₀ (factorial_div_finrank_spechtIdeal_ne_zero t), AlgEquiv.eq_symm_apply,
    map_smul, ← spechtIdealSignTranspose_transpose_apply_coe, hy]

/-- *The sign-transpose intertwiners of {lean}`t` and of a relabelling $`\sigma t` differ by the
sign of {lean}`σ`*, through the native relabelling isomorphisms $`x \mapsto x \sigma` of the left
ideals on either side: $`F_t(x \sigma) = \operatorname{sgn}(\sigma) F_{\sigma t}(x) \sigma`. -/
theorem spechtIdealSignTranspose_relabelEquiv_apply_coe (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) (x : spechtIdeal (relabel σ t)) :
    ((spechtIdealSignTranspose t (spechtIdealRelabelEquiv σ t x) : spechtIdeal (transpose t)) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.card))) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        (((spechtIdealSignTranspose (relabel σ t) x : spechtIdeal (transpose (relabel σ t))) :
          MonoidAlgebra ℚ (Equiv.Perm (Fin μ.transpose.card))) *
            MonoidAlgebra.single ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom σ)
              1) := by
  have hunit (τ : Equiv.Perm (Fin μ.transpose.card)) :
      MonoidAlgebra.single τ⁻¹ (1 : ℚ) * MonoidAlgebra.single τ 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
  have hsign (τ : Equiv.Perm (Fin μ.transpose.card)) (r : ℚ) :
      MonoidAlgebra.single τ (r * 1) = r • MonoidAlgebra.single τ 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul]
  rw [coe_spechtIdealSignTranspose_apply, coe_spechtIdealSignTranspose_apply,
    spechtIdealRelabelEquiv_apply_coe, transpose_relabel, columnAntisymmetrizer_relabel, map_mul,
    signTransposeAlgEquiv_single, hsign, Equiv.permCongrHom_coe]
  simp only [mul_assoc, hunit, mul_one, mul_smul_comm, smul_mul_assoc]

/-- The left ideals of $`c_t` and of $`c_{t^t}` have the same dimension. -/
theorem finrank_spechtIdeal_transpose (t : YoungTableau μ) :
    finrank ℚ (spechtIdeal (transpose t)) = finrank ℚ (spechtIdeal t) :=
  (spechtIdealSignTransposeEquiv t).toLinearEquiv.finrank_eq.symm

/-- *The scalars of essential idempotence of {lean}`t` and of $`t^t` agree*:
$`\kappa_{t^t} = \kappa_t`. -/
theorem factorial_div_finrank_spechtIdeal_transpose (t : YoungTableau μ) :
    (μ.transpose.card.factorial : ℚ) / (finrank ℚ (spechtIdeal (transpose t)) : ℚ) =
      (μ.card.factorial : ℚ) / (finrank ℚ (spechtIdeal t) : ℚ) := by
  rw [finrank_spechtIdeal_transpose, YoungDiagram.card_transpose]

/-- *The polytabloid Specht modules of {lean}`μ` and $`\mu^t` are exchanged by the sign*: tensoring
$`S^{\mu}` with the sign representation gives $`S^{\mu^t}`, the symmetric groups on the labels of
{lean}`μ` and of $`\mu^t` being identified. The tableau {lean}`t` chooses the map: it is $`F_t` read
through the comparison of each Specht module with its Young-symmetrizer ideal. -/
def spechtSubrepresentationTensorSignEquiv (t : YoungTableau μ) :
    ((spechtSubrepresentation (R := ℚ) μ).toRepresentation.tprod
        (Representation.ofLinearCharacter (signLinearCharacter ℚ (Fin μ.card)))).Equiv
      ((spechtSubrepresentation (R := ℚ) μ.transpose).toRepresentation.comp
        (finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom.toMonoidHom) :=
  (((spechtIdealEquivSpechtSubrepresentation t).symm.tprod (.refl _)).trans
    (Representation.tprodOfLinearCharacterEquivCharTwist _ _)).trans
      ((spechtIdealSignTransposeEquiv t).trans
        ((spechtIdealEquivSpechtSubrepresentation (transpose t)).res _))

/-- On a pure tensor, the equivalence $`S^{\mu} \otimes \operatorname{sgn} \simeq S^{\mu^t}` chosen
by {lean}`t` is $`F_t` read through the comparisons of the two Specht modules with their
Young-symmetrizer ideals. -/
@[simp]
theorem spechtSubrepresentationTensorSignEquiv_tmul (t : YoungTableau μ)
    (v : (spechtSubrepresentation (R := ℚ) μ).toSubmodule) (r : ℚ) :
    spechtSubrepresentationTensorSignEquiv t (v ⊗ₜ[ℚ] r) =
      r • spechtIdealEquivSpechtSubrepresentation (transpose t)
        (spechtIdealSignTranspose t ((spechtIdealEquivSpechtSubrepresentation t).symm v)) := by
  simp only [spechtSubrepresentationTensorSignEquiv, Representation.Equiv.trans_apply,
    Representation.Equiv.tprod_tmul, Representation.Equiv.refl_apply,
    Representation.tprodOfLinearCharacterEquivCharTwist_tmul, map_smul,
    Representation.Equiv.res_apply]
  -- this is `spechtIdealSignTransposeEquiv_apply`, which `simp` does not match since it reads the
  -- source carrier as `spechtIdealRep t` rather than `spechtIdeal t`
  rfl

end

end YoungTableau

section Partition

variable {n : ℕ}

/-- *The isomorphism $`S^{\mu} \otimes \operatorname{sgn}_n \cong S^{\mu^t}`* in
{lean}`FDRep ℚ (Equiv.Perm (Fin n))`, chosen by the row-superstandard tableau of {lean}`μ`: it is
{name}`YoungTableau.spechtSubrepresentationTensorSignEquiv` of that tableau, followed by the
transport along the identification {name}`YoungDiagram.ofPartition_conjugate` of the diagram of
$`\mu^t` with the transpose of the diagram of {lean}`μ`. -/
noncomputable def spechtModuleTensorSignIso (μ : n.Partition) :
    spechtModule (R := ℚ) μ ⊗ FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) ≅
      spechtModule (R := ℚ) μ.conjugate :=
  let t := (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
  let hD := (YoungDiagram.card_ofPartition μ).symm
  let e := ((YoungTableau.spechtSubrepresentationTensorSignEquiv t).res
      (finCongr hD).permCongrHom.toMonoidHom).trans
    (spechtSubrepresentationCongr (YoungDiagram.ofPartition_conjugate μ).symm
      (hD.trans (YoungDiagram.card_transpose _).symm)
      (YoungDiagram.card_ofPartition μ.conjugate).symm)
  whiskerLeftIso (spechtModule (R := ℚ) μ)
      (eqToIso (FDRep.ofLinearCharacter_def (signLinearCharacter ℚ (Fin n)))) ≪≫
    -- `Action.mkIso` rather than `LinearEquiv.toFDRepIso`, whose body is not exposed, so that
    -- `isoToLinearEquiv_spechtModuleTensorSignIso_apply` can compute the underlying map
    Action.mkIso (M := spechtModule (R := ℚ) μ ⊗
        FDRep.of (Representation.ofLinearCharacter (signLinearCharacter ℚ (Fin n))))
      (N := spechtModule (R := ℚ) μ.conjugate) e.toLinearEquiv.toFGModuleCatIso fun g => by
      refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have hsource : Representation.tprod
          ((spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition μ)).toRepresentation.comp
            (finCongr hD).permCongrHom.toMonoidHom)
          (Representation.ofLinearCharacter (signLinearCharacter ℚ (Fin n))) =
          ((spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition μ)).toRepresentation.tprod
            (Representation.ofLinearCharacter
              (signLinearCharacter ℚ (Fin (YoungDiagram.ofPartition μ).card)))).comp
            (finCongr hD).permCongrHom.toMonoidHom := by
        rw [← signLinearCharacter_comp_permCongrHom (finCongr hD),
          ← Representation.ofLinearCharacter_comp]
        -- the action on a tensor product is computed pointwise in the group
        rfl
      exact (congrArg e (DFunLike.congr_fun (DFunLike.congr_fun hsource g) x)).trans
        (DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x)

/-- $`S^{\mu} \otimes \operatorname{sgn}_n \cong S^{\mu^t}` is the equivalence
{name}`YoungTableau.spechtSubrepresentationTensorSignEquiv` of the row-superstandard tableau of
{lean}`μ`, transported along {name}`YoungDiagram.ofPartition_conjugate`, once the sign
representation is unfolded by {name}`FDRep.ofLinearCharacter_def`. -/
theorem isoToLinearEquiv_spechtModuleTensorSignIso_apply (μ : n.Partition)
    (x : (spechtModule (R := ℚ) μ ⊗ FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) :
      FDRep ℚ (Equiv.Perm (Fin n)))) :
    FDRep.isoToLinearEquiv (spechtModuleTensorSignIso μ) x =
      spechtSubrepresentationCongr (YoungDiagram.ofPartition_conjugate μ).symm
        ((YoungDiagram.card_ofPartition μ).symm.trans (YoungDiagram.card_transpose _).symm)
        (YoungDiagram.card_ofPartition μ.conjugate).symm
        (YoungTableau.spechtSubrepresentationTensorSignEquiv
          (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
          (FDRep.isoToLinearEquiv (whiskerLeftIso (spechtModule (R := ℚ) μ)
            (eqToIso (FDRep.ofLinearCharacter_def (signLinearCharacter ℚ (Fin n))))) x)) := by
  rw [spechtModuleTensorSignIso, FDRep.isoToLinearEquiv_trans, LinearEquiv.trans_apply]
  exact (Representation.Equiv.trans_apply _ _ _).trans
    (congrArg _ (Representation.Equiv.res_apply _ _ _))

/-- *The sign twist of a Specht module is the Specht module of the conjugate partition*,
$`S^{\mu} \otimes \operatorname{sgn} \cong S^{\mu^t}`, as an equivalence of representations out of
the twist {name}`Representation.charTwist`: it is {name}`TauCeti.spechtModuleTensorSignIso` with the
line of the sign absorbed. -/
noncomputable def spechtModuleCharTwistSignEquiv (μ : n.Partition) :
    (Representation.charTwist (signLinearCharacter ℚ (Fin n)) (spechtModule (R := ℚ) μ).ρ).Equiv
      (spechtModule (R := ℚ) μ.conjugate).ρ :=
  -- the action on `S^μ ⊗ FDRep.of (ofLinearCharacter sgn)` is `tprod` of the two actions by
  -- definition (`FDRep.tensor_ρ` and `FDRep.of_ρ'` are both `rfl`)
  (Representation.tprodOfLinearCharacterEquivCharTwist _ _).symm.trans <|
    FDRep.isoToEquiv ((whiskerLeftIso (spechtModule (R := ℚ) μ)
      (eqToIso (FDRep.ofLinearCharacter_def (signLinearCharacter ℚ (Fin n))))).symm ≪≫
        spechtModuleTensorSignIso μ)

/-- {name}`TauCeti.spechtModuleCharTwistSignEquiv` sends {lean}`v` to the image of $`v \otimes 1`
under the equivalence {name}`YoungTableau.spechtSubrepresentationTensorSignEquiv` of the
row-superstandard tableau of {lean}`μ`, transported along
{name}`YoungDiagram.ofPartition_conjugate`, as in
{name}`TauCeti.isoToLinearEquiv_spechtModuleTensorSignIso_apply`. -/
theorem spechtModuleCharTwistSignEquiv_apply (μ : n.Partition) (v : spechtModule (R := ℚ) μ) :
    spechtModuleCharTwistSignEquiv μ v =
      spechtSubrepresentationCongr (YoungDiagram.ofPartition_conjugate μ).symm
        ((YoungDiagram.card_ofPartition μ).symm.trans (YoungDiagram.card_transpose _).symm)
        (YoungDiagram.card_ofPartition μ.conjugate).symm
        (YoungTableau.spechtSubrepresentationTensorSignEquiv
          (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
          (v ⊗ₜ[ℚ] (1 : ℚ))) := by
  refine (Representation.Equiv.trans_apply _ _ v).trans <|
    (DFunLike.congr_fun (FDRep.toLinearEquiv_isoToEquiv _) _).trans ?_
  rw [Representation.tprodOfLinearCharacterEquivCharTwist_symm_apply,
    FDRep.isoToLinearEquiv_trans, LinearEquiv.trans_apply,
    isoToLinearEquiv_spechtModuleTensorSignIso_apply, FDRep.isoToLinearEquiv_symm,
    LinearEquiv.apply_symm_apply]

/-- The inverse of {name}`TauCeti.spechtModuleCharTwistSignEquiv`, through the inverse of
{name}`YoungTableau.spechtSubrepresentationTensorSignEquiv`. -/
theorem spechtModuleCharTwistSignEquiv_symm_apply (μ : n.Partition)
    (w : spechtModule (R := ℚ) μ.conjugate) :
    (spechtModuleCharTwistSignEquiv μ).symm w =
      TensorProduct.rid ℚ _ ((YoungTableau.spechtSubrepresentationTensorSignEquiv
          (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau).symm
        ((spechtSubrepresentationCongr (YoungDiagram.ofPartition_conjugate μ).symm
          ((YoungDiagram.card_ofPartition μ).symm.trans (YoungDiagram.card_transpose _).symm)
          (YoungDiagram.card_ofPartition μ.conjugate).symm).symm w)) := by
  rw [← (spechtModuleCharTwistSignEquiv μ).symm_apply_apply (TensorProduct.rid ℚ _ _),
    spechtModuleCharTwistSignEquiv_apply, ← TensorProduct.rid_symm_apply,
    LinearEquiv.symm_apply_apply, Representation.Equiv.apply_symm_apply,
    Representation.Equiv.apply_symm_apply]

/-- *The Specht module of the conjugate partition is the sign twist*:
$`S^{\mu} \otimes \operatorname{sgn}_n \cong S^{\mu^t}` in {lean}`FDRep ℚ (Equiv.Perm (Fin n))`. -/
theorem spechtModule_tensor_sign_iso (μ : n.Partition) :
    Nonempty (spechtModule (R := ℚ) μ ⊗ FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) ≅
      spechtModule (R := ℚ) μ.conjugate) :=
  ⟨spechtModuleTensorSignIso μ⟩

/-- *The character of the Specht module of the conjugate partition*:
$`\chi^{\mu^t}(\sigma) = \operatorname{sgn}(\sigma) \chi^{\mu}(\sigma)`. -/
theorem spechtChar_conjugate (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ.conjugate σ = (Equiv.Perm.sign σ : ℤ) * spechtChar μ σ := by
  obtain ⟨e⟩ := spechtModule_tensor_sign_iso μ
  have h := congrFun (FDRep.char_iso e) σ
  rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_ofLinearCharacter,
    coe_signLinearCharacter_apply] at h
  rw [← Int.cast_inj (α := ℚ), Int.cast_mul, spechtChar_cast, spechtChar_cast, ← h, mul_comm]

/-- *The character of a self-conjugate shape vanishes on the odd permutations*: if $`\mu^t = \mu`
and $`\operatorname{sgn} \sigma = -1`, then $`\chi^{\mu}(\sigma) = 0`. -/
theorem spechtChar_eq_zero_of_conjugate_eq {μ : n.Partition} (hμ : μ.conjugate = μ)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = -1) : spechtChar μ σ = 0 := by
  have h := spechtChar_conjugate μ σ
  rw [hμ, hσ, Units.val_neg, Units.val_one] at h
  omega

end Partition

end TauCeti
