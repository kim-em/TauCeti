/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Geometry.Manifold.ContMDiff.Submodule
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth Cartan decomposition of a closed matrix group stable under conjugate transpose

Let $`H` be a closed subgroup of $`\operatorname{GL}(n, \mathbb{k})`, for $`\mathbb{k} = \mathbb{R}`
or $`\mathbb{C}`, stable under the conjugate transpose and with finitely many connected components.
{name}`Subgroup.cartanHomeomorphOfIsClosed` identifies $`H` topologically with the product of its
unitary part $`K_H` = {name}`Subgroup.unitaryPart` $`H` and the Hermitian part $`\mathfrak{p}_H` =
{name}`Subgroup.hermitianLieSubmodule` $`H` of its Lie algebra, by $`(k, X) \mapsto k \cdot \exp X`.
This file proves that this homeomorphism is a diffeomorphism, for any smooth parametrisation of
$`K_H`.

The smooth structures are those of embedded submanifolds: $`H` carries any manifold structure for
which the inclusion $`H \to \operatorname{GL}(n, \mathbb{k})` is a smooth embedding,
$`\mathfrak{p}_H` is a real vector subspace of the matrices, and the compact factor is any manifold
$`K` with a smooth embedding $`\kappa` into the native unitary Lie group whose image is $`K_H`. For
instance $`K` may be $`K_H`, a subgroup of the unitary group, with $`\kappa` its inclusion; the
closed-subgroup theorem ({name}`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` with
{name}`TauCeti.Lie.EmbeddedLieSubgroupData.isSmoothEmbedding_subtypeVal`) supplies such structures
on $`H` and $`K_H`. For subgroups of $`\operatorname{GL}(2n, \mathbb{R})` whose unitary part is the
realified $`U(n)`, $`K` may instead be $`U(n)` itself
({name (scope := "TauCeti.Analysis.Matrix.Cartan.Realify.Diffeomorph")}`Subgroup.realifyUnitaryCartanDiffeomorph`).

Both directions reduce to the smooth Cartan decomposition
{name}`Matrix.GeneralLinearGroup.cartanDiffeomorph` of $`\operatorname{GL}(n, \mathbb{k})` itself: a
map into a smoothly embedded submanifold is smooth exactly when its composite with the embedding is
({name}`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`), and a map into the finite-dimensional
subspace $`\mathfrak{p}_H` is smooth when its composite with the inclusion is
({name}`ContMDiff.codRestrict_submodule`).

{name (scope := "TauCeti.Analysis.Matrix.Cartan.Diffeomorph")}`Subgroup.cartanDiffeomorph` (in
{module -checked}`TauCeti.Analysis.Matrix.Cartan.Diffeomorph`) is the same diffeomorphism with
$`K_H` taken as the subgroup
$`H \sqcap \operatorname{unitarySubgroup}(\operatorname{GL}(n, \mathbb{k}))` of
$`\operatorname{GL} n \mathbb{k}` and the line hypothesis of {name}`Subgroup.cartanHomeomorph` in
place of finitely many components; here the compact factor is any manifold smoothly embedded in the
unitary group onto {name}`Subgroup.unitaryPart` $`H`.

## Main definitions and results

* {forward}`Subgroup.cartanDiffeomorphOfIsClosed`: *the smooth Cartan decomposition*
  $`K \times \mathfrak{p}_H \simeq_{m} H`, $`(k, X) \mapsto \kappa(k) \cdot \exp(X)`, with
  {forward}`Subgroup.val_cartanDiffeomorphOfIsClosed_apply`,
  {forward}`Subgroup.apply_cartanDiffeomorphOfIsClosed_symm_apply_fst` and
  {forward}`Subgroup.coe_cartanDiffeomorphOfIsClosed_symm_apply_snd`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 1.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Manifold

open scoped ContDiff Manifold MatrixOrder ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝕜)}

variable {EH EK HK K : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [ChartedSpace EH H]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK] [TopologicalSpace K]
  [ChartedSpace HK K] {IK : ModelWithCorners ℝ EK HK} {κ : K → unitaryGroup n 𝕜}

/-- The Hermitian factor of the Cartan decomposition of {lean}`GL n 𝕜` at $`g \in H` is the
Hermitian factor of the Cartan decomposition of {lean}`H`. -/
private theorem cartanDiffeomorph_symm_apply_snd_eq (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    ((((cartanDiffeomorph n 𝕜).symm g).2 : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) =
      (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) :=
  (coe_cartanDiffeomorph_symm_apply_snd _).trans
    (coe_cartanHomeomorphOfIsClosed_symm_apply_snd hH hstar hfin g).symm

/-- An embedding {lean}`κ` of {lean}`K` onto $`K_H` identifies {lean}`K` with $`K_H` and keeps the
values of {lean}`κ`. -/
private theorem coe_unitaryPartHomeomorph_apply (hκ : Topology.IsEmbedding κ)
    (hκH : Set.range κ = H.unitaryPart) (k : K) :
    ((hκ.toHomeomorph.trans (Homeomorph.setCongr hκH) k : H.unitaryPart) : unitaryGroup n 𝕜) =
      κ k :=
  rfl

/-- The inverse of the identification of {lean}`K` with $`K_H` by an embedding {lean}`κ` is a right
inverse of {lean}`κ`. -/
private theorem apply_unitaryPartHomeomorph_symm_apply (hκ : Topology.IsEmbedding κ)
    (hκH : Set.range κ = H.unitaryPart) (k : H.unitaryPart) :
    κ ((hκ.toHomeomorph.trans (Homeomorph.setCongr hκH)).symm k) = k := by
  rw [← coe_unitaryPartHomeomorph_apply hκ hκH, Homeomorph.apply_symm_apply]

variable (H) in
/-- *The smooth Cartan decomposition of a closed matrix group stable under the conjugate transpose.*
Let {lean}`H` be a closed subgroup of {lean}`GL n 𝕜`, for $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, stable under the conjugate transpose and with finitely many connected components.
Give {lean}`H` a manifold structure for which its inclusion into {lean}`GL n 𝕜` is a smooth
embedding, and let $`\kappa : K \to U(n)` be a smooth embedding of a manifold {lean}`K` onto the
unitary part $`K_H` of {lean}`H`: for instance the inclusion of $`K_H` with the closed-subgroup
structures {name}`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`. Then
$`(k, X) \mapsto \kappa(k) \cdot \exp(X)` is a diffeomorphism from $`K \times \mathfrak{p}_H` onto
{lean}`H`.

Matrices carry the $`\mathcal{l}^2` operator norm: run
{syntax command}`open scoped Matrix.Norms.L2Operator` and enable
{name}`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def cartanDiffeomorphOfIsClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (hHe : IsSmoothEmbedding 𝓘(ℝ, EH) 𝓘(ℝ, Matrix n n 𝕜) ∞ (Subtype.val : H → GL n 𝕜))
    (hκ : IsSmoothEmbedding IK (Unitary.model (Matrix n n 𝕜)) ∞ κ)
    (hκH : Set.range κ = H.unitaryPart) :
    (K × H.hermitianLieSubmodule) ≃ₘ^∞⟮IK.prod 𝓘(ℝ, H.hermitianLieSubmodule), 𝓘(ℝ, EH)⟯ H where
  toEquiv := ((((hκ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hκH)).prodCongr
    (Homeomorph.refl _))).trans (H.cartanHomeomorphOfIsClosed hH hstar hfin)).toEquiv
  contMDiff_toFun := by
    refine hHe.contMDiff_iff_comp.2 ?_
    -- The inclusion of `𝔭_H` into the Hermitian matrices is linear, hence smooth.
    let ι : H.hermitianLieSubmodule →ₗ[ℝ] selfAdjoint (Matrix n n 𝕜) :=
      { toFun X := ⟨X, (mem_hermitianLieSubmodule.1 X.property).1⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have h := (cartanDiffeomorph n 𝕜).contMDiff.comp ((hκ.contMDiff.comp contMDiff_fst).prodMk
      (ι.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd))
    refine h.congr fun p ↦ Units.ext ?_
    exact (val_cartanHomeomorphOfIsClosed_apply hH hstar hfin _).trans
      (val_cartanDiffeomorph_apply (κ p.1, ι p.2)).symm
  contMDiff_invFun := by
    have hsymm := (cartanDiffeomorph n 𝕜).symm.contMDiff.comp hHe.contMDiff
    refine ContMDiff.prodMk ?_ ?_
    · refine hκ.contMDiff_iff_comp.2 ((contMDiff_fst.comp hsymm).congr fun g ↦ ?_)
      exact (apply_unitaryPartHomeomorph_symm_apply hκ.isEmbedding hκH _).trans
        ((coe_cartanHomeomorphOfIsClosed_symm_apply_fst hH hstar hfin g).trans
          (cartanDiffeomorph_symm_apply_fst _).symm)
    · -- The Hermitian factor lies in the subspace `𝔭_H`, which is complemented: the matrices are
      -- finite-dimensional.
      refine (((selfAdjoint.contDiff_subtype_val ℝ).contMDiff.comp
        (contMDiff_snd.comp hsymm)).codRestrict_submodule
          (.of_finiteDimensional_quotient (Submodule.isClosed_of_finiteDimensional _))
            fun g ↦ ?_).congr fun g ↦
          Subtype.ext (cartanDiffeomorph_symm_apply_snd_eq hH hstar hfin g).symm
      change ((((cartanDiffeomorph n 𝕜).symm g).2 : selfAdjoint (Matrix n n 𝕜)) :
        Matrix n n 𝕜) ∈ H.hermitianLieSubmodule
      rw [cartanDiffeomorph_symm_apply_snd_eq hH hstar hfin]
      exact ((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2.property

variable (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
  (hfin : Finite (ConnectedComponents H))
  (hHe : IsSmoothEmbedding 𝓘(ℝ, EH) 𝓘(ℝ, Matrix n n 𝕜) ∞ (Subtype.val : H → GL n 𝕜))
  (hκ : IsSmoothEmbedding IK (Unitary.model (Matrix n n 𝕜)) ∞ κ)
  (hκH : Set.range κ = H.unitaryPart)

/-- The smooth Cartan decomposition has as underlying map the Cartan homeomorphism, read through
the identification of {lean}`K` with $`K_H` by {lean}`κ`. -/
@[simp]
theorem cartanDiffeomorphOfIsClosed_toHomeomorph :
    (H.cartanDiffeomorphOfIsClosed hH hstar hfin hHe hκ hκH).toHomeomorph =
      (((hκ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hκH)).prodCongr
        (Homeomorph.refl _))).trans (H.cartanHomeomorphOfIsClosed hH hstar hfin) :=
  Homeomorph.ext fun _ ↦ rfl

/-- The smooth Cartan decomposition of {lean}`H` sends $`(k, X)` to $`\kappa(k) \cdot \exp X`. -/
@[simp]
theorem val_cartanDiffeomorphOfIsClosed_apply (p : K × H.hermitianLieSubmodule) :
    ((H.cartanDiffeomorphOfIsClosed hH hstar hfin hHe hκ hκH p : GL n 𝕜) : Matrix n n 𝕜) =
      ((κ p.1 : unitaryGroup n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) :=
  val_cartanHomeomorphOfIsClosed_apply hH hstar hfin _

/-- The compact factor of the smooth Cartan decomposition of $`g \in H` is sent by {lean}`κ` to the
polar unitary factor of {lean}`g`. -/
theorem apply_cartanDiffeomorphOfIsClosed_symm_apply_fst (g : H) :
    κ ((H.cartanDiffeomorphOfIsClosed hH hstar hfin hHe hκ hκH).symm g).1 =
      (g : GL n 𝕜).polarUnitary :=
  (apply_unitaryPartHomeomorph_symm_apply hκ.isEmbedding hκH _).trans
    (coe_cartanHomeomorphOfIsClosed_symm_apply_fst hH hstar hfin g)

/-- The Hermitian factor of the smooth Cartan decomposition of $`g \in H` is the logarithm of
$`\sqrt{g^{H} g}`. -/
@[simp]
theorem coe_cartanDiffeomorphOfIsClosed_symm_apply_snd (g : H) :
    (((H.cartanDiffeomorphOfIsClosed hH hstar hfin hHe hκ hκH).symm g).2 : Matrix n n 𝕜) =
      cfc Real.log (CFC.sqrt (star ((g : GL n 𝕜) : Matrix n n 𝕜) * (g : GL n 𝕜))) :=
  coe_cartanHomeomorphOfIsClosed_symm_apply_snd hH hstar hfin g

end Subgroup
