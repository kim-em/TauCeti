/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.Matrix.Cartan.Closed.Diffeomorph
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Topology.Algebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth Cartan decompositions of the real symplectic group and of the realified
$`\operatorname{GL}(n, \mathbb{C})`

Let $`G` be a closed subgroup of
$`\operatorname{GL}(2n, \mathbb{R}) = \operatorname{GL} (n \oplus n) \mathbb{R}`, stable under
transposition, with finitely many connected components, whose orthogonal part $`G \cap O(2n)` is the
realified unitary group $`U(n)`. The generic Cartan decomposition of a closed matrix group
({name}`Subgroup.cartanHomeomorphOfIsClosed`) writes every $`g \in G` uniquely as $`k \cdot \exp X`
with $`k \in G \cap O(2n)` and $`X` in the symmetric part $`\mathfrak{p}_G` of the Lie algebra of
$`G` ({name}`Subgroup.hermitianLieSubmodule`). Reading $`k` as
{forward_lean (ns := Matrix.GeneralLinearGroup)}`realify U` for a unitary $`U`, this file proves
that

$`U(n) \times \mathfrak{p}_G \to G`,  $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X`,

is a *diffeomorphism* ({forward}`Subgroup.realifyUnitaryCartanDiffeomorph`), for the native Lie
group structure of $`U(n)` ({name}`Unitary.instChartedSpace`), the vector space structure of
$`\mathfrak{p}_G` and any manifold structure on $`G` whose inclusion into
$`\operatorname{GL} (n \oplus n) \mathbb{R}` is a smooth embedding, such as the closed-subgroup
charts. The unitary factor of $`g` realifies to the orthogonal polar factor of $`g`, and the
symmetric factor is the logarithm $`\log \sqrt{g^T g}` of its positive polar factor.

It is the generic smooth Cartan decomposition {name}`Subgroup.cartanDiffeomorphOfIsClosed`, with
compact factor $`U(n)` embedded in $`O(2n)` by realification. Realification is an injective real
linear map of matrices, so it is a smooth embedding of $`U(n)` into $`O(2n)`: a linear left inverse
recovers the inclusion of $`U(n)` into its matrices, which is an immersion.

Two subgroups satisfy these hypotheses: the real symplectic group
$`\operatorname{Sp}(2n, \mathbb{R})` ({forward}`TauCeti.GLSymplectic.cartanDiffeomorph`) and the
realification $`C_{\mathbb{R}}` of $`\operatorname{GL}(n, \mathbb{C})`, the invertible real matrices
commuting with $`J` ({forward}`Matrix.GeneralLinearGroup.realifyCartanDiffeomorph`). Both are
closed, stable under transposition and path connected, and in both cases $`G \cap O(2n)` is the
realified $`U(n)` ({name}`TauCeti.GLSymplectic.inf_unitarySubgroup`,
{name}`Matrix.GeneralLinearGroup.unitarySubgroup_inf_range_realify`). Their symmetric Lie algebra
parts are the symmetric matrices in $`\mathfrak{sp}(2n, \mathbb{R})`
({name}`TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`) and the symmetric matrices commuting
with $`J` ({name}`Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`). These
diffeomorphisms are given by the same formula as the Cartan homeomorphisms
{name}`TauCeti.GLSymplectic.cartanHomeomorph` and
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, whose symmetric factor is a subtype of
the symmetric matrices rather than a vector subspace. For $`\operatorname{Sp}(2n, \mathbb{R})` the
unitary factor is the direct polar factor {name}`TauCeti.GLSymplectic.polarUnitary`
({forward}`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanDiffeomorph_symm_apply_fst`).

As for {name}`Matrix.GeneralLinearGroup.cartanDiffeomorph`, the matrices carry the $`\mathcal{l}^2`
operator norm: to use these declarations, use {syntax command}`open scoped Matrix.Norms.L2Operator`
and enable {name}`Matrix.l2OpNormedAlgebraReal` as a local instance.

## Main definitions

* {forward}`Subgroup.realifyUnitaryCartanDiffeomorph`: the diffeomorphism
  $`U(n) \times \mathfrak{p}_G \simeq_{\mathrm{m}} G`,
  $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X`, for a closed transpose-stable
  $`G \le \operatorname{GL}(2n, \mathbb{R})` with finitely many components whose orthogonal part is
  the realified $`U(n)`.
* {forward}`TauCeti.GLSymplectic.cartanDiffeomorph`: the smooth Cartan decomposition of
  $`\operatorname{Sp}(2n, \mathbb{R})`.
* {forward}`Matrix.GeneralLinearGroup.realifyCartanDiffeomorph`: the smooth Cartan decomposition of
  the realified $`\operatorname{GL}(n, \mathbb{C})`.

## Main results

* {forward}`Subgroup.val_realifyUnitaryCartanDiffeomorph_apply`,
  {forward}`Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst`,
  {forward}`Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd`, and their specializations:
  the diffeomorphisms send $`(U, X)` to $`\operatorname{realify}(U) \cdot \exp X`, and their
  inverses send $`g` to the unitary matrix realifying to the orthogonal polar factor of $`g` and to
  $`\log \sqrt{g^T g}`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17 and Chapter VI, Section 2.
* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2.
-/

public section

noncomputable section

open TauCeti Matrix Matrix.GeneralLinearGroup Manifold

open scoped ContDiff Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL (n ⊕ n) ℝ)}

variable (hG : G ⊓ unitarySubgroup (GL (n ⊕ n) ℝ) = (unitarySubgroup (GL n ℂ)).map (realify n ℂ))
  (hH : IsClosed (G : Set (GL (n ⊕ n) ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
  (hfin : Finite (ConnectedComponents G))

/-- Realification is a smooth embedding of $`U(n)` into $`O(2n)`: realification is an injective real
linear map of matrices, and the inclusions of both unitary groups into the matrices are smooth
embeddings. -/
private theorem isSmoothEmbedding_realifyUnitaryHomeomorph :
    IsSmoothEmbedding (Unitary.model (Matrix n n ℂ)) (Unitary.model (Matrix (n ⊕ n) (n ⊕ n) ℝ)) ∞
      (fun U ↦ (realifyUnitaryHomeomorph hG U : unitaryGroup (n ⊕ n) ℝ)) := by
  have hr : ContMDiff (Unitary.model (Matrix n n ℂ)) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
      (fun U : unitaryGroup n ℂ ↦ (U : Matrix n n ℂ).realify) :=
    ((realifyLinearMap n n ℂ).toContinuousLinearMap.contDiff.comp_contMDiff
      Unitary.contMDiff_val).congr fun _ ↦ by simp
  have hU : ContMDiff (Unitary.model (Matrix n n ℂ)) (Unitary.model (Matrix (n ⊕ n) (n ⊕ n) ℝ))
      ∞ (fun U ↦ (realifyUnitaryHomeomorph hG U : unitaryGroup (n ⊕ n) ℝ)) :=
    Unitary.contMDiff_iff.2 (hr.congr (coe_realifyUnitaryHomeomorph_apply hG))
  -- A linear left inverse of realification recovers the inclusion of `U(n)`, an immersion.
  obtain ⟨L, hL⟩ := (realifyLinearMap n n ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun _ _ h ↦ Matrix.realify_injective (by simpa using h))
  have himm : IsImmersion (Unitary.model (Matrix n n ℂ)) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
      (fun U : unitaryGroup n ℂ ↦ (U : Matrix n n ℂ).realify) :=
    have hLr : (L.toContinuousLinearMap ∘ fun U : unitaryGroup n ℂ ↦ (U : Matrix n n ℂ).realify) =
        Subtype.val :=
      funext fun U ↦ by simpa using LinearMap.congr_fun hL (U : Matrix n n ℂ)
    ContMDiff.isImmersion_of_isImmersion_comp hr (by simp)
      (fun _ ↦ L.toContinuousLinearMap.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
      (by rw [hLr]; exact Unitary.isImmersion_val)
  refine ⟨ContMDiff.isImmersion_of_isImmersion_comp hU (by simp)
    (fun _ ↦ Unitary.contMDiff_val.mdifferentiableAt (by simp)) ?_,
    Topology.IsEmbedding.subtypeVal.comp (realifyUnitaryHomeomorph hG).isEmbedding⟩
  rwa [show Subtype.val ∘ _ = _ from funext (coe_realifyUnitaryHomeomorph_apply hG)]

/-- The realified unitary matrices are the unitary part of {lean}`G`. -/
private theorem range_realifyUnitaryHomeomorph :
    Set.range (fun U ↦ (realifyUnitaryHomeomorph hG U : unitaryGroup (n ⊕ n) ℝ)) =
      G.unitaryPart := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨(realifyUnitaryHomeomorph hG).symm ⟨u, mem_unitaryPart.1 hu⟩, by simp⟩⟩
  rintro ⟨U, rfl⟩
  exact mem_unitaryPart.2 (realifyUnitaryHomeomorph hG U).property

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : G → GL (n ⊕ n) ℝ))

variable (G) in
/-- *The smooth Cartan decomposition of a closed matrix group with realified unitary compact part.*
Let {lean}`G` be a closed subgroup of {lean}`GL (n ⊕ n) ℝ`, stable under transposition, with
finitely many connected components, whose orthogonal elements are the realified unitary matrices.
Give {lean}`G` a manifold structure for which its inclusion into {lean}`GL (n ⊕ n) ℝ` is a smooth
embedding. Then $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X` is a diffeomorphism from
the product of the unitary group $`U(n)`, with its native Lie group structure, and the symmetric
part $`\mathfrak{p}_G` of the Lie algebra of {lean}`G` onto {lean}`G`.

Matrices carry the $`\mathcal{l}^2` operator norm: use
{syntax command}`open scoped Matrix.Norms.L2Operator` and enable
{name}`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def realifyUnitaryCartanDiffeomorph :
    (unitaryGroup n ℂ × G.hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, G.hermitianLieSubmodule), 𝓘(ℝ, E)⟯ G :=
  G.cartanDiffeomorphOfIsClosed hH hstar hfin hGe (isSmoothEmbedding_realifyUnitaryHomeomorph hG)
    (range_realifyUnitaryHomeomorph hG)

/-- The smooth Cartan decomposition of {lean}`G` sends $`(U, X)` to
$`\operatorname{realify}(U) \cdot \exp X`. -/
@[simp]
theorem val_realifyUnitaryCartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × G.hermitianLieSubmodule) :
    ((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe p : GL (n ⊕ n) ℝ) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  (val_cartanDiffeomorphOfIsClosed_apply hH hstar hfin hGe _ _ p).trans
    (congrArg (· * _) (coe_realifyUnitaryHomeomorph_apply hG p.1))

/-- The unitary factor of the smooth Cartan decomposition of $`g \in G` realifies to the orthogonal
polar factor of {lean}`g`. -/
@[simp]
theorem realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst (g : G) :
    ((((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe).symm g).1 : unitaryGroup n ℂ) :
        Matrix n n ℂ).realify =
      ((g : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  (coe_realifyUnitaryHomeomorph_apply hG _).symm.trans
    (congrArg Subtype.val (apply_cartanDiffeomorphOfIsClosed_symm_apply_fst hH hstar hfin hGe
      (isSmoothEmbedding_realifyUnitaryHomeomorph hG) (range_realifyUnitaryHomeomorph hG) g))

/-- The symmetric factor of the smooth Cartan decomposition of $`g \in G` is the logarithm of
$`\sqrt{g^T g}`. -/
@[simp]
theorem coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd (g : G) :
    (((G.realifyUnitaryCartanDiffeomorph hG hH hstar hfin hGe).symm g).2 :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((g : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  coe_cartanDiffeomorphOfIsClosed_symm_apply_snd hH hstar hfin hGe _ _ g

end Subgroup

/-! ### The real symplectic group -/

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E (GLSymplectic n ℝ)]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : GLSymplectic n ℝ → GL (n ⊕ n) ℝ))

/-- *The smooth Cartan decomposition of the real symplectic group*: for any manifold structure on
$`\operatorname{Sp}(2n, \mathbb{R})` whose inclusion into {lean}`GL (n ⊕ n) ℝ` is a smooth
embedding, $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X` is a diffeomorphism from the
product of the unitary group $`U(n)` and the symmetric matrices in $`\mathfrak{sp}(2n, \mathbb{R})`
({name}`TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`) onto
$`\operatorname{Sp}(2n, \mathbb{R})`. It has the formula of the Cartan homeomorphism
{name}`TauCeti.GLSymplectic.cartanHomeomorph`.

Matrices carry the $`\mathcal{l}^2` operator norm: use
{syntax command}`open scoped Matrix.Norms.L2Operator` and enable
{name}`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def cartanDiffeomorph :
    (unitaryGroup n ℂ × (GLSymplectic n ℝ).hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, (GLSymplectic n ℝ).hermitianLieSubmodule),
      𝓘(ℝ, E)⟯ GLSymplectic n ℝ :=
  (GLSymplectic n ℝ).realifyUnitaryCartanDiffeomorph inf_unitarySubgroup
    (isClosed_GLSymplectic n ℝ) (fun _ ↦ star_mem) inferInstance hGe

/-- The smooth Cartan decomposition of $`\operatorname{Sp}(2n, \mathbb{R})` sends $`(U, X)` to
$`\operatorname{realify}(U) \cdot \exp X`. -/
@[simp]
theorem val_cartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × (GLSymplectic n ℝ).hermitianLieSubmodule) :
    ((cartanDiffeomorph hGe p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.val_realifyUnitaryCartanDiffeomorph_apply _ _ _ _ hGe p

/-- The unitary factor of the smooth Cartan decomposition of
$`A \in \operatorname{Sp}(2n, \mathbb{R})` realifies to the orthogonal polar factor of {lean}`A`. -/
@[simp]
theorem realify_cartanDiffeomorph_symm_apply_fst (A : GLSymplectic n ℝ) :
    ((((cartanDiffeomorph hGe).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst _ _ _ _ hGe A

/-- The unitary factor of the smooth Cartan decomposition of
$`A \in \operatorname{Sp}(2n, \mathbb{R})` is the orthogonal polar factor
{lean}`TauCeti.GLSymplectic.polarUnitary A` of the direct polar argument, under the identification
{name}`Matrix.unitaryGroupEquivSymplecticInfOrthogonal` of $`U(n)` with
$`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`. -/
theorem unitaryGroupEquivSymplecticInfOrthogonal_cartanDiffeomorph_symm_apply_fst
    (A : GLSymplectic n ℝ) :
    unitaryGroupEquivSymplecticInfOrthogonal ((cartanDiffeomorph hGe).symm A).1 =
      polarUnitary A :=
  Subtype.ext (Units.ext (by simp))

/-- The symmetric factor of the smooth Cartan decomposition of
$`A \in \operatorname{Sp}(2n, \mathbb{R})` is the logarithm of its positive polar factor
$`\sqrt{A^T A}`. -/
@[simp]
theorem coe_cartanDiffeomorph_symm_apply_snd (A : GLSymplectic n ℝ) :
    ((((cartanDiffeomorph hGe).symm A).2 : (GLSymplectic n ℝ).hermitianLieSubmodule) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd _ _ _ _ hGe A

end TauCeti.GLSymplectic

/-! ### The realified complex general linear group -/

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E (realify n ℂ).range]
  (hGe : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Matrix (n ⊕ n) (n ⊕ n) ℝ) ∞
    (Subtype.val : (realify n ℂ).range → GL (n ⊕ n) ℝ))

/-- *The smooth Cartan decomposition of the realified complex general linear group*: for any
manifold structure on the subgroup $`C_{\mathbb{R}}` of {lean}`GL (n ⊕ n) ℝ` of invertible real
matrices commuting with {name}`J` whose inclusion is a smooth embedding,
$`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X` is a diffeomorphism from the product of the
unitary group $`U(n)` and the symmetric matrices commuting with {name}`J`
({name}`Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`) onto
$`C_{\mathbb{R}}`. It has the formula of the Cartan homeomorphism
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`.

Matrices carry the $`\mathcal{l}^2` operator norm: use
{syntax command}`open scoped Matrix.Norms.L2Operator` and enable
{name}`Matrix.l2OpNormedAlgebraReal` as a local instance. -/
def realifyCartanDiffeomorph :
    (unitaryGroup n ℂ × (realify n ℂ).range.hermitianLieSubmodule) ≃ₘ^∞⟮
      (Unitary.model (Matrix n n ℂ)).prod 𝓘(ℝ, (realify n ℂ).range.hermitianLieSubmodule),
      𝓘(ℝ, E)⟯ (realify n ℂ).range :=
  (realify n ℂ).range.realifyUnitaryCartanDiffeomorph
    (inf_comm (realify n ℂ).range _ ▸ unitarySubgroup_inf_range_realify)
    (isClosed_range_realify n ℂ) (fun _ ↦ star_mem_range_realify) inferInstance hGe

/-- The smooth Cartan decomposition of the realified $`\operatorname{GL}(n, \mathbb{C})` sends
$`(U, X)` to $`\operatorname{realify}(U) \cdot \exp X`. -/
@[simp]
theorem val_realifyCartanDiffeomorph_apply
    (p : unitaryGroup n ℂ × (realify n ℂ).range.hermitianLieSubmodule) :
    ((realifyCartanDiffeomorph hGe p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify * NormedSpace.exp (p.2 : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.val_realifyUnitaryCartanDiffeomorph_apply _ _ _ _ hGe p

/-- The unitary factor of the smooth Cartan decomposition of an element {lean}`A` of the realified
$`\operatorname{GL}(n, \mathbb{C})` realifies to the orthogonal polar factor of {lean}`A`. -/
@[simp]
theorem realify_realifyCartanDiffeomorph_symm_apply_fst (A : (realify n ℂ).range) :
    ((((realifyCartanDiffeomorph hGe).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  Subgroup.realify_realifyUnitaryCartanDiffeomorph_symm_apply_fst _ _ _ _ hGe A

/-- The symmetric factor of the smooth Cartan decomposition of an element {lean}`A` of the realified
$`\operatorname{GL}(n, \mathbb{C})` is the logarithm of its positive polar factor $`\sqrt{A^T A}`.
-/
@[simp]
theorem coe_realifyCartanDiffeomorph_symm_apply_snd (A : (realify n ℂ).range) :
    ((((realifyCartanDiffeomorph hGe).symm A).2 : (realify n ℂ).range.hermitianLieSubmodule) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :=
  Subgroup.coe_realifyUnitaryCartanDiffeomorph_symm_apply_snd _ _ _ _ hGe A

end Matrix.GeneralLinearGroup
