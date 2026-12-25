/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Real.Star
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonal centralizer and normalizer of a space of matrices

Let $`G` be a subgroup of $`\operatorname{GL} m \mathbb{R}` and
$`K = G \sqcap \operatorname{unitarySubgroup}(\operatorname{GL}(m, \mathbb{R}))` its orthogonal
part, the fixed group of the Cartan involution $`g \mapsto (g^T)^{-1}`. For a space $`\mathfrak{a}`
of real matrices, typically a maximal abelian subspace of the symmetric part of the Lie algebra of
$`G`, this file defines

* {forward}`Subgroup.orthogonalCentralizer` applied to $`G` and $`s`, the group $`M = Z_K(s)` of the
  $`k \in K` commuting with every matrix of a set $`s`;
* {forward}`Subgroup.orthogonalNormalizer` applied to $`G` and $`\mathfrak{a}`, the group
  $`N_K(\mathfrak{a})` of the $`k \in K` with $`k \cdot \mathfrak{a} \cdot k^T = \mathfrak{a}`.

Both are written through Mathlib's conjugation action of $`\operatorname{GL} m \mathbb{R}` on
matrices
({lean}`∀ {m : Type} [Fintype m] [DecidableEq m] (k : GL m ℝ) (H : Matrix m m ℝ), ConjAct.toConjAct k • H = k * H * k⁻¹`),
as a fixing subgroup and as the stabilizer of $`\mathfrak{a}` under the induced pointwise action on
subspaces; for $`k \in K`, $`k^{-1} = k^T`.

The point of the normalizer is that a one-sided condition suffices: an orthogonal $`k` with
$`k \cdot H \cdot k^T \in \mathfrak{a}` for every $`H \in \mathfrak{a}` already normalizes
$`\mathfrak{a}` ({forward}`Subgroup.mem_orthogonalNormalizer`), because
$`H \mapsto k \cdot H \cdot k^T` is injective and $`\mathfrak{a}` is finite-dimensional. So
$`N_K(\mathfrak{a})` acts on $`\mathfrak{a}` by the linear automorphisms
$`H \mapsto k \cdot H \cdot k^T` ({forward}`Subgroup.orthogonalNormalizerRepresentation`). The
kernel of this action is $`M` ({forward}`Subgroup.ker_orthogonalNormalizerRepresentation`), so $`M`
is normal in $`N_K(\mathfrak{a})` and the quotient $`N_K(\mathfrak{a}) / M` acts faithfully on
$`\mathfrak{a}` ({forward}`Subgroup.orthogonalWeylRepresentation_injective`). When $`G` is a closed
self-adjoint linear group with finitely many components and $`\mathfrak{a}` is maximal abelian in
the symmetric part of its Lie algebra, this quotient is Knapp's $`W(G, A)`; that identification is
not proved here. When $`G` is closed both groups are compact, being closed in the compact orthogonal
group.

For example, for $`G = \operatorname{GL}_2(\mathbb{R})` and diagonal $`\mathfrak{a}`, $`M` is the
four diagonal sign matrices and $`N_K(\mathfrak{a})` the eight signed permutation matrices; for
$`G = \operatorname{SL}_2(\mathbb{R})` and
$`\mathfrak{a} = \mathbb{R} \cdot \operatorname{diag}(1, -1)`, $`M = \{\pm 1\}` and
$`N_K(\mathfrak{a})` adds the two rotations through $`\pm\pi/2`, which act on $`\mathfrak{a}` by
$`-1`. For $`\mathfrak{a} = 0`, $`M = N_K(\mathfrak{a}) = K`. The case of $`\operatorname{GL} n`
with the positive diagonal subgroup in place of $`\mathfrak{a}` is
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RestrictedWeylGroup")}`TauCeti.unitaryNormalizerPosDiagonal`.

## Main definitions

* {forward}`Subgroup.orthogonalCentralizer`, {forward}`Subgroup.orthogonalNormalizer`: $`M = Z_K(s)`
  and $`N_K(\mathfrak{a})`.
* {forward}`Subgroup.orthogonalNormalizerRepresentation`: the action of $`N_K(\mathfrak{a})` on
  $`\mathfrak{a}`.
* {forward}`Subgroup.orthogonalWeylRepresentation`: the induced faithful action of
  $`N_K(\mathfrak{a}) / M` on $`\mathfrak{a}`.

## Main results

* {forward}`Subgroup.mem_orthogonalCentralizer`, {forward}`Subgroup.mem_orthogonalNormalizer`:
  membership in terms of commuting matrices and of $`k \cdot H \cdot k^T \in \mathfrak{a}`.
* {forward}`Subgroup.smul_eq_of_mem_orthogonalNormalizer`: an element of $`N_K(\mathfrak{a})`
  carries $`\mathfrak{a}` onto itself.
* {forward}`Subgroup.orthogonalCentralizer_le_orthogonalNormalizer`: $`M \le N_K(\mathfrak{a})`.
* {forward}`Subgroup.ker_orthogonalNormalizerRepresentation`: the kernel of the action on
  $`\mathfrak{a}` is $`M`.
* {forward}`Subgroup.orthogonalWeylRepresentation_injective`: $`N_K(\mathfrak{a}) / M` acts
  faithfully on $`\mathfrak{a}`.
* {forward}`Subgroup.isClosed_orthogonalCentralizer`,
  {forward}`Subgroup.isClosed_orthogonalNormalizer`,
  {forward}`Subgroup.isCompact_orthogonalCentralizer`,
  {forward}`Subgroup.isCompact_orthogonalNormalizer`: closedness and compactness for closed $`G`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 5 (the groups $`M = Z_K(\mathfrak{a})`,
  $`M' = N_K(\mathfrak{a})` and $`W(G, A) = M' / M`), and Chapter VII, Section 2.
-/

public section

noncomputable section

open Matrix Pointwise

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- *The orthogonal centralizer* $`M = Z_K(s)` of a set {lean}`s` of matrices in a subgroup
{lean}`G` of {lean}`GL m ℝ`: the elements $`k` of {lean}`G` with $`k^T \cdot k = 1` that commute
with every matrix of {lean}`s` ({forward}`Subgroup.mem_orthogonalCentralizer`). -/
def orthogonalCentralizer (G : Subgroup (GL m ℝ)) (s : Set (Matrix m m ℝ)) : Subgroup (GL m ℝ) :=
  G ⊓ unitarySubgroup (GL m ℝ) ⊓
    (fixingSubgroup (ConjAct (GL m ℝ)) s).comap ConjAct.toConjAct.toMonoidHom

/-- *The orthogonal normalizer* $`N_K(\mathfrak{a})` of a space {lean}`𝔞` of matrices in a subgroup
{lean}`G` of {lean}`GL m ℝ`: the elements $`k` of {lean}`G` with $`k^T \cdot k = 1` and
$`k \cdot \mathfrak{a} \cdot k^T = \mathfrak{a}`. By finite dimension the inclusion
$`k \cdot \mathfrak{a} \cdot k^T \subseteq \mathfrak{a}` suffices
({forward}`Subgroup.mem_orthogonalNormalizer`). -/
def orthogonalNormalizer (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    Subgroup (GL m ℝ) :=
  G ⊓ unitarySubgroup (GL m ℝ) ⊓
    (MulAction.stabilizer (ConjAct (GL m ℝ)) 𝔞).comap ConjAct.toConjAct.toMonoidHom

variable {G : Subgroup (GL m ℝ)} {s : Set (Matrix m m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)}
  {k : GL m ℝ}

/-- An element of {lean}`GL m ℝ` lies in $`M = Z_K(s)` exactly when it lies in {lean}`G`, is
orthogonal and commutes with every matrix of {lean}`s`. -/
@[simp]
theorem mem_orthogonalCentralizer : k ∈ G.orthogonalCentralizer s ↔
    k ∈ G ∧ k ∈ unitarySubgroup (GL m ℝ) ∧ ∀ H ∈ s, Commute (k : Matrix m m ℝ) H := by
  simp only [orthogonalCentralizer, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom,
    mem_fixingSubgroup_iff, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
    Units.mul_inv_eq_iff_eq_mul, commute_iff_eq, and_assoc]

/-- An element of {lean}`GL m ℝ` lies in $`N_K(\mathfrak{a})` exactly when it lies in {lean}`G`, is
orthogonal and satisfies $`k \cdot H \cdot k^T \in \mathfrak{a}` for every $`H \in \mathfrak{a}`. -/
@[simp]
theorem mem_orthogonalNormalizer : k ∈ G.orthogonalNormalizer 𝔞 ↔
    k ∈ G ∧ k ∈ unitarySubgroup (GL m ℝ) ∧
      ∀ H ∈ 𝔞, (k : Matrix m m ℝ) * H * (k : Matrix m m ℝ)ᵀ ∈ 𝔞 := by
  simp only [orthogonalNormalizer, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom,
    Submodule.mem_stabilizer_iff_forall_smul_mem, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hk ↦ ?_
  simp only [TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hk]

/-- An element of $`N_K(\mathfrak{a})` carries {lean}`𝔞` onto itself under conjugation. -/
theorem smul_eq_of_mem_orthogonalNormalizer (hk : k ∈ G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct k • 𝔞 = 𝔞 :=
  MulAction.mem_stabilizer_iff.1 (mem_comap.1 (mem_inf.1 hk).2)

/-- $`M = Z_K(s)` lies in the orthogonal part
$`K = G \sqcap \operatorname{unitarySubgroup}(\operatorname{GL}(m, \mathbb{R}))` of {lean}`G`. -/
theorem orthogonalCentralizer_le (G : Subgroup (GL m ℝ)) (s : Set (Matrix m m ℝ)) :
    G.orthogonalCentralizer s ≤ G ⊓ unitarySubgroup (GL m ℝ) :=
  inf_le_left

/-- $`N_K(\mathfrak{a})` lies in the orthogonal part
$`K = G \sqcap \operatorname{unitarySubgroup}(\operatorname{GL}(m, \mathbb{R}))` of {lean}`G`. -/
theorem orthogonalNormalizer_le (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 ≤ G ⊓ unitarySubgroup (GL m ℝ) :=
  inf_le_left

/-- $`M = Z_K(\mathfrak{a})` lies in $`N_K(\mathfrak{a})`. -/
theorem orthogonalCentralizer_le_orthogonalNormalizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) : G.orthogonalCentralizer 𝔞 ≤ G.orthogonalNormalizer 𝔞 := by
  intro k hk
  obtain ⟨hG, hu, hc⟩ := mem_orthogonalCentralizer.1 hk
  refine mem_orthogonalNormalizer.2 ⟨hG, hu, fun H hH ↦ ?_⟩
  rwa [(TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).2 (hc H hH)]

/-- For $`\mathfrak{a} = 0`, $`M = Z_K(\mathfrak{a})` is the whole orthogonal part $`K` of
{lean}`G`. -/
@[simp]
theorem orthogonalCentralizer_singleton_zero (G : Subgroup (GL m ℝ)) :
    G.orthogonalCentralizer {0} = G ⊓ unitarySubgroup (GL m ℝ) := by
  ext k
  simp [mem_orthogonalCentralizer]

/-- For $`\mathfrak{a} = 0`, $`N_K(\mathfrak{a})` is the whole orthogonal part $`K` of {lean}`G`. -/
@[simp]
theorem orthogonalNormalizer_bot (G : Subgroup (GL m ℝ)) :
    G.orthogonalNormalizer ⊥ = G ⊓ unitarySubgroup (GL m ℝ) := by
  ext k
  simp [mem_orthogonalNormalizer]

/-! ### The action of $`N_K(\mathfrak{a})` on $`\mathfrak{a}` -/

variable (G 𝔞) in
/-- *The action of $`N_K(\mathfrak{a})` on {lean}`𝔞`* by $`H \mapsto k \cdot H \cdot k^T`
({forward}`Subgroup.coe_orthogonalNormalizerRepresentation_apply`): the conjugation action of
{lean}`GL m ℝ` on matrices, restricted to $`N_K(\mathfrak{a})` and to the invariant subspace
{lean}`𝔞`. -/
def orthogonalNormalizerRepresentation :
    Representation ℝ (G.orthogonalNormalizer 𝔞) 𝔞 :=
  (⟨𝔞, fun k H hH ↦ by
      have h := Submodule.smul_mem_pointwise_smul H (ConjAct.toConjAct (k : GL m ℝ)) 𝔞 hH
      rw [smul_eq_of_mem_orthogonalNormalizer k.property] at h
      simpa using h⟩ :
    Subrepresentation ((Representation.ofDistribMulAction ℝ (ConjAct (GL m ℝ))
      (Matrix m m ℝ)).comp
        (ConjAct.toConjAct.toMonoidHom.comp (G.orthogonalNormalizer 𝔞).subtype))).toRepresentation

@[simp]
theorem coe_orthogonalNormalizerRepresentation_apply (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    (G.orthogonalNormalizerRepresentation 𝔞 k H : Matrix m m ℝ) =
      ((k : GL m ℝ) : Matrix m m ℝ) * H * ((k : GL m ℝ) : Matrix m m ℝ)ᵀ := by
  rw [← TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup
    (mem_orthogonalNormalizer.1 k.property).2.1]
  simp [orthogonalNormalizerRepresentation, Subrepresentation.toRepresentation]

/-- The kernel of the action of $`N_K(\mathfrak{a})` on {lean}`𝔞` is $`M = Z_K(\mathfrak{a})`. -/
theorem ker_orthogonalNormalizerRepresentation (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    (G.orthogonalNormalizerRepresentation 𝔞).ker =
      (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) := by
  ext k
  obtain ⟨hG, hu, -⟩ := mem_orthogonalNormalizer.1 k.property
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_orthogonalCentralizer]
  simp only [hG, hu, true_and]
  refine ⟨fun h H hH ↦ ?_, fun h ↦ LinearMap.ext fun H ↦ Subtype.ext ?_⟩
  · have hH' := congrArg Subtype.val (LinearMap.congr_fun h ⟨H, hH⟩)
    rw [coe_orthogonalNormalizerRepresentation_apply, one_apply_eq_self] at hH'
    exact (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).1 hH'
  · rw [coe_orthogonalNormalizerRepresentation_apply, one_apply_eq_self]
    exact (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).2
      (h H H.property)

/-- $`M = Z_K(\mathfrak{a})` is a normal subgroup of $`N_K(\mathfrak{a})`. -/
instance normal_orthogonalCentralizer_subgroupOf (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    ((G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)).Normal :=
  ker_orthogonalNormalizerRepresentation G 𝔞 ▸ MonoidHom.normal_ker _

variable (G 𝔞) in
/-- *The action of the quotient $`N_K(\mathfrak{a}) / M` on {lean}`𝔞`* (the restricted Weyl group
when {lean}`G` is a closed self-adjoint linear group with finitely many components and {lean}`𝔞` is
maximal abelian in the symmetric part of its Lie algebra), induced by
{name}`Subgroup.orthogonalNormalizerRepresentation`; it is faithful
({forward}`Subgroup.orthogonalWeylRepresentation_injective`). -/
def orthogonalWeylRepresentation :
    Representation ℝ
      (G.orthogonalNormalizer 𝔞 ⧸ (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞))
      𝔞 :=
  QuotientGroup.lift _ (G.orthogonalNormalizerRepresentation 𝔞)
    (ker_orthogonalNormalizerRepresentation G 𝔞).ge

@[simp]
theorem orthogonalWeylRepresentation_mk (k : G.orthogonalNormalizer 𝔞) :
    G.orthogonalWeylRepresentation 𝔞 (k : G.orthogonalNormalizer 𝔞 ⧸
        (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)) =
      G.orthogonalNormalizerRepresentation 𝔞 k :=
  QuotientGroup.lift_mk _ _ _

/-- The quotient $`N_K(\mathfrak{a}) / M` acts faithfully on {lean}`𝔞`. -/
theorem orthogonalWeylRepresentation_injective (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    Function.Injective (G.orthogonalWeylRepresentation 𝔞) := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ ?_
  induction w using QuotientGroup.induction_on with
  | H k =>
    rw [orthogonalWeylRepresentation_mk] at hw
    rw [QuotientGroup.eq_one_iff, ← ker_orthogonalNormalizerRepresentation]
    exact hw

/-! ### Closedness and compactness -/

/-- For closed {lean}`G`, $`M = Z_K(s)` is closed in {lean}`GL m ℝ`. -/
theorem isClosed_orthogonalCentralizer (hG : IsClosed (G : Set (GL m ℝ)))
    (s : Set (Matrix m m ℝ)) : IsClosed (G.orthogonalCentralizer s : Set (GL m ℝ)) := by
  have heq : (G.orthogonalCentralizer s : Set (GL m ℝ)) = (G : Set (GL m ℝ)) ∩
      (unitarySubgroup (GL m ℝ) : Set (GL m ℝ)) ∩
        ⋂ H ∈ s, {k : GL m ℝ | (k : Matrix m m ℝ) * H = H * k} := by
    ext k
    simp [mem_orthogonalCentralizer, Commute, SemiconjBy, and_assoc]
  rw [heq]
  exact (hG.inter Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.isClosed).inter
    (isClosed_biInter fun H _ ↦ isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val))

/-- For closed {lean}`G`, $`N_K(\mathfrak{a})` is closed in {lean}`GL m ℝ`. -/
theorem isClosed_orthogonalNormalizer (hG : IsClosed (G : Set (GL m ℝ)))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    IsClosed (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) := by
  have heq : (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) = (G : Set (GL m ℝ)) ∩
      (unitarySubgroup (GL m ℝ) : Set (GL m ℝ)) ∩
        ⋂ H ∈ 𝔞, (fun k : GL m ℝ ↦ (k : Matrix m m ℝ) * H * (k : Matrix m m ℝ)ᵀ) ⁻¹'
          (𝔞 : Set (Matrix m m ℝ)) := by
    ext k
    simp [mem_orthogonalNormalizer, and_assoc]
  rw [heq]
  exact (hG.inter Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.isClosed).inter
    (isClosed_biInter fun H _ ↦ (Submodule.isClosed_of_finiteDimensional 𝔞).preimage
      ((Units.continuous_val.mul continuous_const).mul
        Units.continuous_val.matrix_transpose))

/-- For closed {lean}`G`, $`M = Z_K(s)` is compact. -/
theorem isCompact_orthogonalCentralizer (hG : IsClosed (G : Set (GL m ℝ)))
    (s : Set (Matrix m m ℝ)) : IsCompact (G.orthogonalCentralizer s : Set (GL m ℝ)) :=
  Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset
    (isClosed_orthogonalCentralizer hG s) ((orthogonalCentralizer_le G s).trans inf_le_right)

/-- For closed {lean}`G`, $`N_K(\mathfrak{a})` is compact. -/
theorem isCompact_orthogonalNormalizer (hG : IsClosed (G : Set (GL m ℝ)))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    IsCompact (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) :=
  Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset
    (isClosed_orthogonalNormalizer hG 𝔞) ((orthogonalNormalizer_le G 𝔞).trans inf_le_right)

end Subgroup
