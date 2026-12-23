/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Cover
import TauCeti.GroupTheory.Coset.Fiber
public import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Proper
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite central covers of closed transpose-stable matrix groups

A *global matrix-cover model* ({forward}`TauCeti.FiniteCartanMatrixModel` $`G`) of a topological
group $`G` consists of a closed subgroup $`H \le \operatorname{GL}(N, \mathbb{R})`, stable under the
transpose and with finitely many connected components, and a covering homomorphism $`\pi` from $`G`
to $`H` which is surjective, with finite kernel contained in the centre of $`G`: a finite central
covering of {forward (full := TauCeti.FiniteCartanMatrixModel.H)}`H`.

The Cartan decomposition and Cartan involution of
{forward (full := TauCeti.FiniteCartanMatrixModel.H)}`H` lift to such a $`G`
({name}`Subgroup.coverCartanHomeomorphOfIsClosed`,
{name}`Subgroup.coverCartanInvolutionOfIsClosed`). This file records them on the model:

* {forward}`TauCeti.FiniteCartanMatrixModel.cartanInvolution`: the Cartan automorphism $`\theta` of
  $`G`, the lift of $`h \mapsto (h^T)^{-1}` that fixes the whole preimage
  $`K = \pi^{-1}(H \cap O(N))` pointwise, kernel included; it is continuous and involutive, its
  fixed points are exactly $`K`
  ({forward}`TauCeti.FiniteCartanMatrixModel.cartanInvolution_eq_self_iff`), and it is the only
  continuous lift of $`h \mapsto (h^T)^{-1}` fixing $`K` pointwise
  ({forward}`TauCeti.FiniteCartanMatrixModel.eq_cartanInvolution`);
* {forward}`TauCeti.FiniteCartanMatrixModel.coverExp`: the lift $`\widetilde{\exp}` of the
  exponential of $`\mathfrak{p}_H` along {forward (full := TauCeti.FiniteCartanMatrixModel.π)}`π`,
  the only continuous one with $`\widetilde{\exp}(0) = 1`
  ({forward}`TauCeti.FiniteCartanMatrixModel.eq_coverExp`), so that
  $`\widetilde{\exp}(-X) = \widetilde{\exp}(X)^{-1}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.coverExp_neg`) and
  $`\widetilde{\exp}((s + t) X) = \widetilde{\exp}(s X) \, \widetilde{\exp}(t X)`
  ({forward}`TauCeti.FiniteCartanMatrixModel.coverExp_add_smul`);
* {forward}`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`: the global Cartan decomposition
  homeomorphism $`K \times \mathfrak{p}_H \to G`, $`(k, X) \mapsto k \, \widetilde{\exp}(X)`, on
  which the Cartan automorphism is $`k \, \widetilde{\exp}(X) \mapsto k \, \widetilde{\exp}(X)^{-1}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.cartanInvolution_mul_coverExp`); left multiplication by
  $`K` acts on the first coordinate only
  ({forward}`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph_symm_mul`);
* {forward (full := TauCeti.FiniteCartanMatrixModel.π)}`π` is proper, since its fibres are cosets of
  the finite kernel ({forward}`TauCeti.FiniteCartanMatrixModel.isProperMap`), so $`K` is compact
  ({forward}`TauCeti.FiniteCartanMatrixModel.isCompact_compactSubgroup`), and it is a maximal
  compact subgroup of $`G`
  ({forward}`TauCeti.FiniteCartanMatrixModel.maximal_isCompact_compactSubgroup`).

A merely compatible lift of $`h \mapsto (h^T)^{-1}` need not fix the kernel of
{forward (full := TauCeti.FiniteCartanMatrixModel.π)}`π` (on $`\operatorname{SL}_2(\mathbb{R})`, the
double cover of $`\operatorname{SO}_0(2, 1)`, the map $`g \mapsto -(g^T)^{-1}` also lifts it but is
not a homomorphism), so the model uses the lift fixing all of $`K`. A topological group isomorphic
to a closed transpose-stable {forward (full := TauCeti.FiniteCartanMatrixModel.H)}`H` is a model of
it, with {forward (full := TauCeti.FiniteCartanMatrixModel.π)}`π` the isomorphism
({forward}`TauCeti.FiniteCartanMatrixModel.ofContinuousMulEquiv`); in particular
{forward (full := TauCeti.FiniteCartanMatrixModel.H)}`H` is its own model, with
{forward (full := TauCeti.FiniteCartanMatrixModel.π)}`π` the identity
({forward}`TauCeti.FiniteCartanMatrixModel.ofSubgroup`), and its $`K` is then $`O(N) \cap H`
({forward}`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_ofSubgroup`). There, any
factorization $`g = k \cdot \exp Y` with $`k` orthogonal and $`Y \in \mathfrak{p}_H` gives the
Cartan coordinates of $`g`
({forward}`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq`), and the Cartan
automorphism is $`h \mapsto (h^T)^{-1}` itself
({forward}`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanInvolution`).

## Main definitions

* {forward}`TauCeti.FiniteCartanMatrixModel`: a finite central covering of a closed transpose-stable
  subgroup of $`\operatorname{GL}(N, \mathbb{R})` with finitely many components.
* {forward}`TauCeti.FiniteCartanMatrixModel.compactSubgroup`: the preimage $`K` of $`H \cap O(N)`.
* {forward}`TauCeti.FiniteCartanMatrixModel.coverExp`: the lifted exponential
  $`\widetilde{\exp} \colon \mathfrak{p}_H \to G`.
* {forward}`TauCeti.FiniteCartanMatrixModel.cartanInvolution`: the Cartan automorphism of $`G`.
* {forward}`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`: the Cartan decomposition
  homeomorphism $`K \times \mathfrak{p}_H \to G`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

/-- *A global matrix-cover model* of a topological group {lean}`G`: a closed subgroup
$`H \le \operatorname{GL}(N, \mathbb{R})`, stable under the transpose and with finitely many
connected components, and a surjective covering homomorphism $`\pi` from $`G` to $`H` with finite
kernel contained in the centre of {lean}`G`.
-/
structure FiniteCartanMatrixModel (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The size of the matrices. -/
  N : ℕ
  /-- The closed transpose-stable matrix group covered by {lean}`G`. -/
  H : Subgroup (GL (Fin N) ℝ)
  isClosed : IsClosed (H : Set (GL (Fin N) ℝ))
  star_mem : ∀ g ∈ H, star g ∈ H
  finite_connectedComponents : Finite (ConnectedComponents H)
  /-- The covering homomorphism. -/
  π : G →* H
  isCoveringMap : IsCoveringMap π
  surjective : Function.Surjective π
  finite_ker : Finite π.ker
  ker_le_center : π.ker ≤ Subgroup.center G

namespace FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)

/-- The compact subgroup $`K = \pi^{-1}(H \cap O(N))` of {lean}`G`. -/
def compactSubgroup : Subgroup G :=
  ((unitarySubgroup (GL (Fin M.N) ℝ)).subgroupOf M.H).comap M.π

/-- $`g \in K` exactly when $`\pi g` is orthogonal. -/
@[simp]
theorem mem_compactSubgroup_iff {g : G} :
    g ∈ M.compactSubgroup ↔ ((M.π g : GL (Fin M.N) ℝ)) ∈ unitarySubgroup (GL (Fin M.N) ℝ) :=
  Iff.rfl

/-- The covering homomorphism is continuous. -/
theorem continuous_π : Continuous M.π :=
  M.isCoveringMap.continuous

/-- The covering homomorphism of a model is a proper map: its fibres are finite, since the kernel
is ({name}`MonoidHom.finite_fiber`). -/
theorem isProperMap : IsProperMap M.π :=
  have := M.finite_ker
  M.isCoveringMap.isProperMap M.π.finite_fiber

/-- $`K = \pi^{-1}(H \cap O(N))` is compact. -/
theorem isCompact_compactSubgroup : IsCompact (M.compactSubgroup : Set G) :=
  M.isProperMap.isCompact_preimage
    (Subgroup.maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed M.isClosed M.star_mem
      M.finite_connectedComponents).prop

/-- *$`K` is a maximal compact subgroup* of {lean}`G`. -/
theorem maximal_isCompact_compactSubgroup :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G)) M.compactSubgroup :=
  Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed M.isClosed M.star_mem
    M.finite_connectedComponents M.continuous_π M.surjective M.isCompact_compactSubgroup

/-- The lift $`\widetilde{\exp} \colon \mathfrak{p}_H \to G` of the exponential $`X \mapsto \exp X`
of $`\mathfrak{p}_H` along {name}`π`, normalized by $`\widetilde{\exp}(0) = 1`. -/
def coverExp : M.H.hermitianLieSubmodule → G :=
  Subgroup.coverExpOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents M.isCoveringMap

/-- The lifted exponential is continuous. -/
theorem continuous_coverExp : Continuous M.coverExp :=
  Subgroup.continuous_coverExpOfIsClosed _ _ _ _

/-- The lifted exponential sends $`0` to $`1`. -/
@[simp]
theorem coverExp_zero : M.coverExp 0 = 1 :=
  Subgroup.coverExpOfIsClosed_zero _ _ _ _

/-- The lifted exponential lies over $`\exp X`. -/
@[simp]
theorem map_coverExp (X : M.H.hermitianLieSubmodule) :
    M.π (M.coverExp X) =
      M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
        (1, X) :=
  Subgroup.map_coverExpOfIsClosed _ _ _ _ X

/-- The lifted exponential lies over $`\exp X`, as matrices. -/
theorem val_map_coverExp (X : M.H.hermitianLieSubmodule) :
    ((M.π (M.coverExp X) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) =
      NormedSpace.exp (X : Matrix (Fin M.N) (Fin M.N) ℝ) :=
  Subgroup.val_map_coverExpOfIsClosed _ _ _ _ X

/-- *Uniqueness of the lifted exponential*: a continuous lift {lean}`ε` of $`X \mapsto \exp X` along
{name}`π` with {lean}`ε 0 = 1` is {name}`coverExp`. -/
theorem eq_coverExp {ε : M.H.hermitianLieSubmodule → G} (hεc : Continuous ε) (hε₀ : ε 0 = 1)
    (hε : ∀ X, ((M.π (ε X) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) =
      NormedSpace.exp (X : Matrix (Fin M.N) (Fin M.N) ℝ)) :
    ε = M.coverExp :=
  Subgroup.eq_coverExpOfIsClosed _ _ _ _ hεc hε₀ hε

/-- *The lifted exponential is a one-parameter subgroup on each line*:
$`\widetilde{\exp}((s + t) X) = \widetilde{\exp}(s X) \, \widetilde{\exp}(t X)`. -/
theorem coverExp_add_smul [ContinuousMul G] (s t : ℝ) (X : M.H.hermitianLieSubmodule) :
    M.coverExp ((s + t) • X) = M.coverExp (s • X) * M.coverExp (t • X) := by
  -- both sides are continuous lifts along `π` of `Y ↦ exp ((s + t) Y)` that agree at `Y = 0`
  have hc (c : ℝ) : Continuous fun Y : M.H.hermitianLieSubmodule ↦ M.coverExp (c • Y) :=
    M.continuous_coverExp.comp (continuous_const_smul _)
  refine congrFun (M.isCoveringMap.eq_of_comp_eq (hc _) ((hc s).mul (hc t)) ?_ 0 (by simp)) X
  funext Y
  refine Subtype.ext (Units.ext ?_)
  rw [Function.comp_apply, Function.comp_apply, Pi.mul_apply, map_mul, Subgroup.coe_mul,
    Units.val_mul, val_map_coverExp, val_map_coverExp, val_map_coverExp, SetLike.val_smul,
    SetLike.val_smul, SetLike.val_smul, add_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _)]

variable [IsTopologicalGroup G]

/-- *The Cartan decomposition of a model*: $`(k, X) \mapsto k \, \widetilde{\exp}(X)` is a
homeomorphism from $`K \times \mathfrak{p}_H` onto {lean}`G`, where $`\widetilde{\exp}` is the lift
of the exponential of $`\mathfrak{p}_H` through {name}`π`. -/
def cartanHomeomorph : M.compactSubgroup × M.H.hermitianLieSubmodule ≃ₜ G :=
  Subgroup.coverCartanHomeomorphOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
    M.isCoveringMap

/-- The Cartan decomposition sends $`(k, X)` to $`k \, \widetilde{\exp}(X)`. -/
@[simp]
theorem cartanHomeomorph_apply (p : M.compactSubgroup × M.H.hermitianLieSubmodule) :
    M.cartanHomeomorph p = p.1 * M.coverExp p.2 :=
  Subgroup.coverCartanHomeomorphOfIsClosed_apply _ _ _ _ p

/-- The $`\mathfrak{p}_H`-coordinate of {lean}`g` in the Cartan decomposition is that of $`\pi g`.
-/
@[simp]
theorem cartanHomeomorph_symm_apply_snd (g : G) :
    (M.cartanHomeomorph.symm g).2 =
      ((M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem
        M.finite_connectedComponents).symm (M.π g)).2 :=
  Subgroup.coverCartanHomeomorphOfIsClosed_symm_apply_snd _ _ _ _ g

/-- The $`K`-coordinate of {lean}`g` in the Cartan decomposition is
$`g \, \widetilde{\exp}(X)^{-1}`, for $`X` the $`\mathfrak{p}_H`-coordinate of $`\pi g`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_fst (g : G) :
    ((M.cartanHomeomorph.symm g).1 : G) =
      g * (M.coverExp ((M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem
        M.finite_connectedComponents).symm (M.π g)).2)⁻¹ :=
  Subgroup.coe_coverCartanHomeomorphOfIsClosed_symm_apply_fst _ _ _ _ g

/-- The lifted exponential sends $`-X` to the inverse of $`\widetilde{\exp}(X)`. -/
@[simp]
theorem coverExp_neg (X : M.H.hermitianLieSubmodule) : M.coverExp (-X) = (M.coverExp X)⁻¹ := by
  -- `X ↦ (exp~ (-X))⁻¹` is another continuous lift of the exponential with value `1` at `0`
  have h := M.eq_coverExp (ε := fun X ↦ (M.coverExp (-X))⁻¹)
    (M.continuous_coverExp.comp continuous_neg).inv (by simp) fun X ↦ by
      rw [map_inv, Subgroup.coe_inv, Matrix.coe_units_inv, val_map_coverExp, NegMemClass.coe_neg,
        ← Matrix.exp_neg, neg_neg]
  have hX : (M.coverExp (-X))⁻¹ = M.coverExp X := congrFun h X
  rw [← hX, inv_inv]

/-- The Cartan coordinates of $`k \in K` are $`(k, 0)`. -/
@[simp]
theorem cartanHomeomorph_symm_coe (k : M.compactSubgroup) :
    M.cartanHomeomorph.symm k = (k, 0) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, coverExp_zero, mul_one]

/-- The Cartan coordinates of $`\widetilde{\exp}(X)` are $`(1, X)`. -/
@[simp]
theorem cartanHomeomorph_symm_coverExp (X : M.H.hermitianLieSubmodule) :
    M.cartanHomeomorph.symm (M.coverExp X) = (1, X) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, OneMemClass.coe_one, one_mul]

/-- Left multiplication by $`k \in K` multiplies the $`K`-coordinate in the Cartan decomposition by
{lean}`k` and keeps the $`\mathfrak{p}_H`-coordinate. -/
@[simp]
theorem cartanHomeomorph_symm_mul (k : M.compactSubgroup) (g : G) :
    M.cartanHomeomorph.symm (k * g) =
      (k * (M.cartanHomeomorph.symm g).1, (M.cartanHomeomorph.symm g).2) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, Subgroup.coe_mul, mul_assoc,
    ← cartanHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- *The Cartan automorphism of a model*: the continuous involutive automorphism of {lean}`G`
lifting $`h \mapsto (h^T)^{-1}` and fixing $`K` pointwise. -/
def cartanInvolution : G ≃* G :=
  Subgroup.coverCartanInvolutionOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
    M.isCoveringMap

/-- The Cartan automorphism lifts $`h \mapsto (h^T)^{-1}`. -/
@[simp]
theorem map_cartanInvolution (g : G) :
    M.π (M.cartanInvolution g) = M.H.restrictStarInv M.star_mem (M.π g) :=
  Subgroup.map_coverCartanInvolutionOfIsClosed _ _ _ _ g

/-- The Cartan automorphism fixes $`K` pointwise, including the kernel of {name}`π`. -/
theorem cartanInvolution_of_mem {k : G} (hk : k ∈ M.compactSubgroup) :
    M.cartanInvolution k = k :=
  Subgroup.coverCartanInvolutionOfIsClosed_of_mem_comap _ _ _ _ hk

/-- The fixed points of the Cartan automorphism are exactly $`K`. -/
theorem cartanInvolution_eq_self_iff (g : G) :
    M.cartanInvolution g = g ↔ g ∈ M.compactSubgroup :=
  Subgroup.coverCartanInvolutionOfIsClosed_eq_self_iff _ _ _ _ g

/-- The Cartan automorphism is involutive. -/
@[simp]
theorem cartanInvolution_cartanInvolution (g : G) :
    M.cartanInvolution (M.cartanInvolution g) = g :=
  Subgroup.coverCartanInvolutionOfIsClosed_coverCartanInvolutionOfIsClosed _ _ _ _ g

/-- The Cartan automorphism is its own inverse. -/
@[simp]
theorem cartanInvolution_symm : M.cartanInvolution.symm = M.cartanInvolution :=
  Subgroup.coverCartanInvolutionOfIsClosed_symm _ _ _ _

/-- The Cartan automorphism is continuous. -/
theorem continuous_cartanInvolution : Continuous M.cartanInvolution :=
  Subgroup.continuous_coverCartanInvolutionOfIsClosed _ _ _ _

/-- The Cartan automorphism sends $`k \, \widetilde{\exp}(X)` to $`k \, \widetilde{\exp}(X)^{-1}`,
for $`k \in K`. -/
@[simp]
theorem cartanInvolution_mul_coverExp (k : M.compactSubgroup) (X : M.H.hermitianLieSubmodule) :
    M.cartanInvolution (k * M.coverExp X) = k * (M.coverExp X)⁻¹ :=
  Subgroup.coverCartanInvolutionOfIsClosed_mul_coverExpOfIsClosed _ _ _ _ k X

/-- The Cartan automorphism sends $`\widetilde{\exp}(X)` to $`\widetilde{\exp}(X)^{-1}`. -/
@[simp]
theorem cartanInvolution_coverExp (X : M.H.hermitianLieSubmodule) :
    M.cartanInvolution (M.coverExp X) = (M.coverExp X)⁻¹ :=
  Subgroup.coverCartanInvolutionOfIsClosed_coverExpOfIsClosed _ _ _ _ X

/-- *Uniqueness of the Cartan automorphism*: a continuous map $`G \to G` lifting
$`h \mapsto (h^T)^{-1}` and fixing $`K` pointwise is {name}`cartanInvolution`. -/
theorem eq_cartanInvolution {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, M.π (θ g) = M.H.restrictStarInv M.star_mem (M.π g))
    (hθK : ∀ k ∈ M.compactSubgroup, θ k = k) :
    θ = M.cartanInvolution :=
  Subgroup.eq_coverCartanInvolutionOfIsClosed _ _ _ _ hθc hθπ hθK

end FiniteCartanMatrixModel

/-- *A topological group isomorphic to a closed transpose-stable matrix group is a model of it*,
with {name (full := TauCeti.FiniteCartanMatrixModel.π)}`π` the isomorphism. It is exposed and
reducible so that the dependent field {lean}`N` reduces, also for instance search and coercions on
models built from it, and so that
{forward (full := TauCeti.FiniteCartanMatrixModel.ofContinuousMulEquiv_H)}`ofContinuousMulEquiv_H`
can be stated. -/
@[expose, reducible, simps]
def FiniteCartanMatrixModel.ofContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    {N : ℕ} {H : Subgroup (GL (Fin N) ℝ)} (e : G ≃ₜ* H)
    (hH : IsClosed (H : Set (GL (Fin N) ℝ))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) : FiniteCartanMatrixModel G where
  N := N
  H := H
  isClosed := hH
  star_mem := hstar
  finite_connectedComponents := hfin
  π := e.toMulEquiv.toMonoidHom
  isCoveringMap := e.toHomeomorph.isCoveringMap
  surjective := e.surjective
  finite_ker := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.injective]
    infer_instance
  ker_le_center := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.injective]
    exact bot_le

/-- *A closed transpose-stable matrix group is its own model*, with
{name (full := TauCeti.FiniteCartanMatrixModel.π)}`π` the identity. The body is exposed so that the
dependent field {lean}`N` reduces, which lets
{forward (full := TauCeti.FiniteCartanMatrixModel.ofSubgroup_H)}`ofSubgroup_H` be stated. -/
@[expose, simps!]
def FiniteCartanMatrixModel.ofSubgroup {N : ℕ} (H : Subgroup (GL (Fin N) ℝ))
    (hH : IsClosed (H : Set (GL (Fin N) ℝ))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) : FiniteCartanMatrixModel H :=
  ofContinuousMulEquiv (.refl H) hH hstar hfin

/-- In the ambient general linear group, the compact subgroup $`K` of the model
{lean}`FiniteCartanMatrixModel.ofSubgroup H` is $`O(N) \cap H`. -/
theorem FiniteCartanMatrixModel.map_subtype_compactSubgroup_ofSubgroup {N : ℕ}
    (H : Subgroup (GL (Fin N) ℝ)) (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    (ofSubgroup H hH hstar hfin).compactSubgroup.map H.subtype =
      unitarySubgroup (GL (Fin N) ℝ) ⊓ H := by
  rw [← Subgroup.subgroupOf_map_subtype]
  refine congrArg (Subgroup.map H.subtype) (Subgroup.ext fun g ↦ ?_)
  rw [mem_compactSubgroup_iff, Subgroup.mem_subgroupOf]
  -- `π` is the identity of `H` and the size field reduces to `N` (`ofSubgroup` is exposed), but
  -- the matrix type depends on that field, so `ofSubgroup_π` cannot be rewritten here: the two
  -- sides agree by unfolding
  exact Iff.rfl

/-- *The Cartan coordinates in the model {lean}`FiniteCartanMatrixModel.ofSubgroup H`.* If
$`g = k \cdot \exp Y` with $`k \in H` orthogonal and $`Y \in \mathfrak{p}_H`, then $`(k, Y)` are the
coordinates of {lean}`g` in the Cartan decomposition homeomorphism $`K \times \mathfrak{p}_H \to H`.
-/
theorem FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq {N : ℕ}
    {H : Subgroup (GL (Fin N) ℝ)} (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : H}
    {k : GL (Fin N) ℝ} (hkH : k ∈ H) (hk : k ∈ unitarySubgroup (GL (Fin N) ℝ))
    {Y : Matrix (Fin N) (Fin N) ℝ} (hY : Y ∈ H.hermitianLieSubmodule)
    (hg : ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = k * NormedSpace.exp Y) :
    (ofSubgroup H hH hstar hfin).cartanHomeomorph.symm g =
      (⟨⟨k, hkH⟩, (mem_compactSubgroup_iff _).2 hk⟩, ⟨Y, hY⟩) := by
  -- the covering map is the identity, so the lifted exponential `exp~ Y` is the matrix `exp Y`
  have hexp : ((((ofSubgroup H hH hstar hfin).coverExp ⟨Y, hY⟩ : H) : GL (Fin N) ℝ) :
      Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp Y :=
    (ofSubgroup H hH hstar hfin).val_map_coverExp ⟨Y, hY⟩
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (Units.ext ?_)
  rw [hg, cartanHomeomorph_apply, Subgroup.coe_mul, Units.val_mul, hexp]

/-- *The Cartan automorphism of the model {lean}`FiniteCartanMatrixModel.ofSubgroup H`* is
$`h \mapsto (h^T)^{-1}` on {lean}`H` itself. -/
@[simp]
theorem FiniteCartanMatrixModel.ofSubgroup_cartanInvolution {N : ℕ}
    {H : Subgroup (GL (Fin N) ℝ)} (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    (ofSubgroup H hH hstar hfin).cartanInvolution = H.restrictStarInv hstar :=
  -- the covering map is the identity, so `map_cartanInvolution` is the claim
  MulEquiv.ext fun g ↦ (ofSubgroup H hH hstar hfin).map_cartanInvolution g

end TauCeti
