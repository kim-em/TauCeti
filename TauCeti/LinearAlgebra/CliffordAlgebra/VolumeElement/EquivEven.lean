/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.EquivEven
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Eigenspace
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.End.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The odd volume element under the dimension-raising equivalence

Let $`V` be an oriented real inner product space of odd dimension $`n = 2\mathcal{l} + 1` with a
quadratic form $`Q`, and let $`V \oplus \mathbb{R}` be the $`L^2` product
{forward_lean}`WithLp 2 (V × ℝ)`, carrying the form $`Q_1 (m, r) = Q m - r^2` of Mathlib's
{name}`CliffordAlgebra.EquivEven.Q'`. Write $`e_0 = (0, 1)` for the new unit vector. For the
negative-metric convention $`Q(v) = -\|v\|^2` the form $`Q_1` is again $`Q_1(x) = -\|x\|^2`
({name}`CliffordAlgebra.EquivEven.Q'_ofLp_eq_neg_norm_sq`). Mathlib's {name}`CliffordAlgebra.toEven`
identifies $`\mathrm{C}\ell(V, Q)` with the even part of $`\mathrm{C}\ell(V \times \mathbb{R}, Q')`;
over $`\mathbb{C}` it is the identification $`\mathrm{C}\ell_n \cong \mathrm{C}\ell^0_{n+1}` that
compares the odd Clifford modules of $`V` with the half-spin modules of $`V \oplus \mathbb{R}`.

This file complexifies that comparison and computes it on volume elements. The complexified algebra
of $`Q` is $`\mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})`, and
$`\operatorname{toEven}(Q_{\mathbb{C}})` lands in the even part of
$`\mathrm{C}\ell((\mathbb{C} \otimes V) \times \mathbb{C}, Q'(Q_{\mathbb{C}}))`. The quadratic
isometry {name}`CliffordAlgebra.EquivEven.complexProdIsometryEquiv` between
$`\mathbb{C} \otimes (V \oplus \mathbb{R})` with $`{Q_1}_{\mathbb{C}}` and
$`(\mathbb{C} \otimes V) \times \mathbb{C}` with $`Q'(Q_{\mathbb{C}})` (distributing the tensor
product over the product), set up with the rest of the dimension-raising dictionary in
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Even.EquivEven`, identifies the target with the
complexified Clifford algebra of $`V \oplus \mathbb{R}`. The resulting map
$`\psi : \mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}}) \to \mathrm{C}\ell(\mathbb{C} \otimes (V \oplus \mathbb{R}), {Q_1}_{\mathbb{C}})`
sends $`c(v)` to $`c(e_0) c(v)`.

The main result pins the normalized volume elements of {name}`CliffordAlgebra.complexVolume` against
each other. Let $`e_1, \ldots, e_n` be a positively oriented orthonormal basis of $`V` that is
orthogonal for $`Q` (automatic when $`Q(v) = -\|v\|^2`), and orient $`V \oplus \mathbb{R}` by
$`(e_1, \ldots, e_n, e_0)`, which puts $`e_0` last as Mathlib's $`Q'` does. Then

  $`\psi(\omega_{\mathbb{C}}) = -\Gamma_{V \oplus \mathbb{R}}`,

where $`\omega_{\mathbb{C}} = i^{\mathcal{l}+1} c(e_1) \cdots c(e_n)` is the central volume element
of $`V` and $`\Gamma_{V \oplus \mathbb{R}} = i^{\mathcal{l}+1} c(e_1) \cdots c(e_n) c(e_0)` the
chirality element of $`V \oplus \mathbb{R}`. If instead $`e_0` is put first, the sign disappears:
$`\psi(\omega_{\mathbb{C}}) = \Gamma_{V \oplus \mathbb{R}}` for the orientation
$`(e_0, e_1, \ldots, e_n)`. Moving $`e_0` to the front is a cyclic permutation of the $`n + 1` basis
vectors, which is odd because $`n + 1` is even, so the two orientations are opposite and the two
labels are exchanged.

Consequently, on any module $`E` over
$`\mathrm{C}\ell(\mathbb{C} \otimes (V \oplus \mathbb{R}), {Q_1}_{\mathbb{C}})`, each eigenspace
$`E^{\mu}` of $`\Gamma` is stable under the image of $`\psi`, since that image is even, and for the
orientation $`(e_1, \ldots, e_n, e_0)` the element $`\omega_{\mathbb{C}}` acts on $`E^{\mu}` through
$`\psi` by $`-\mu`. Thus $`\mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` acts through
$`\psi` on the negative half-spinors $`E^-` with $`\omega_{\mathbb{C}} = 1`, and on the positive
half-spinors $`E^+` with $`\omega_{\mathbb{C}} = -1`. This restricted action is
{forward}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction`.

## Main definitions

* {forward}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction`: the action of
  $`\mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` through $`\psi` on an eigenspace
  $`E^{\mu}` of $`\Gamma_{V \oplus \mathbb{R}}`.

## Main results

* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_complexVolume`:
  $`\psi(\omega_{\mathbb{C}}) = -\Gamma_{V \oplus \mathbb{R}}` for the orientation
  $`(e_1, \ldots, e_n, e_0)`.
* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_complexVolume_of_cons`:
  $`\psi(\omega_{\mathbb{C}}) = \Gamma_{V \oplus \mathbb{R}}` for the orientation
  $`(e_0, e_1, \ldots, e_n)`.
* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_smul_mem_eigenspace_complexVolume`: the
  image of $`\psi` preserves each eigenspace $`E^{\mu}` of $`\Gamma_{V \oplus \mathbb{R}}`.
* {forward}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_complexVolume_smul`:
  $`\omega_{\mathbb{C}}` acts on $`E^{\mu}` through $`\psi` by $`-\mu`.
* {forward}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction_complexVolume` and
  {forward}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction_complexVolume_of_cons`: the same
  as operators on $`E^{\mu}`, by $`-\mu` for the orientation $`(e_1, \ldots, e_n, e_0)` and by
  $`\mu` for $`(e_0, e_1, \ldots, e_n)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §3 and §5.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace CliffordAlgebra

namespace EquivEven

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {Q₁ : QuadraticForm ℝ (WithLp 2 (V × ℝ))}

variable (hQ₁ : ∀ x, Q₁ x = Q' Q (WithLp.ofLp x))
include hQ₁

/-! ### The volume elements -/

variable [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n)]
  [Fact (finrank ℝ (WithLp 2 (V × ℝ)) = n + 1)]
  (o : Orientation ℝ V (Fin n)) (o' : Orientation ℝ (WithLp 2 (V × ℝ)) (Fin (n + 1)))

/-- *The odd volume element is minus the chirality element of $`V \oplus \mathbb{R}`*: for {lean}`n`
odd, a positively oriented orthonormal basis $`e_1, \ldots, e_n` of {lean}`V` orthogonal for
{lean}`Q`, and $`V \oplus \mathbb{R}` oriented by $`(e_1, \ldots, e_n, e_0)`, the complexified
dimension-raising map $`\psi` sends the normalized volume element $`\omega_{\mathbb{C}}` of
{lean}`V` to minus the normalized volume element $`\Gamma` of $`V \oplus \mathbb{R}`. -/
theorem equivOfIsometry_toEven_complexVolume (hn : Odd n) (b : OrthonormalBasis (Fin n) ℝ V)
    (hb : b.toBasis.orientation = o) (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).toBasis.orientation = o') :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) (complexVolume Q o)) = -complexVolume Q₁ o' := by
  have hexp : (n + 1 + 1) / 2 = (n + 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [complexVolume_eq o b hb hQb,
    complexVolume_eq o' _ ho' (isOrthoᵢ_associated_prod_singleton hQ₁ b hQb _),
    hexp, map_smul, Subalgebra.coe_smul, map_smul,
    equivOfIsometry_toEven_prod_eq_neg_mul_of_odd_length hQ₁ (by simpa using hn),
    List.finRange_succ_last]
  simp [Function.comp_def, smul_neg, finSumFinEquiv_symm_apply_castSucc]

/-- *Putting $`e_0` first removes the sign*: for {lean}`n` odd, a positively oriented orthonormal
basis $`e_1, \ldots, e_n` of {lean}`V` orthogonal for {lean}`Q`, and $`V \oplus \mathbb{R}` oriented
by $`(e_0, e_1, \ldots, e_n)`, the complexified dimension-raising map $`\psi` sends the normalized
volume element $`\omega_{\mathbb{C}}` of {lean}`V` to the normalized volume element $`\Gamma` of
$`V \oplus \mathbb{R}`. Since {lean}`n` is odd, this orientation is opposite to the one of
{name}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_complexVolume`. -/
theorem equivOfIsometry_toEven_complexVolume_of_cons (hn : Odd n)
    (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = o)
    (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      (((Equiv.sumComm _ _).trans finSumFinEquiv).trans
        (finCongr (add_comm 1 n)))).toBasis.orientation = o') :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) (complexVolume Q o)) = complexVolume Q₁ o' := by
  set e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (add_comm 1 n))
  have he0 : e.symm 0 = Sum.inr 0 := (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [e]))
  have hes (i : Fin n) : e.symm i.succ = Sum.inl i :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [e]))
  have hexp : (n + 1 + 1) / 2 = (n + 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [complexVolume_eq o b hb hQb,
    complexVolume_eq o' _ ho' (isOrthoᵢ_associated_prod_singleton hQ₁ b hQb _),
    hexp, map_smul, Subalgebra.coe_smul, map_smul,
    equivOfIsometry_toEven_prod_of_odd_length hQ₁ (by simpa using hn), List.finRange_succ]
  simp [Function.comp_def, he0, hes]

/-! ### Restricting modules along the dimension-raising map -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module (CliffordAlgebra (Q₁.baseChange ℂ)) E]
  [IsScalarTower ℂ (CliffordAlgebra (Q₁.baseChange ℂ)) E]

omit [Fact (finrank ℝ V = n)] in
/-- *The image of {lean}`ψ` preserves the half-spinors of $`V \oplus \mathbb{R}`*: every element
$`\psi(x)` of the image of the complexified dimension-raising map is even, so it maps each
eigenspace of the normalized volume element $`\Gamma` of $`V \oplus \mathbb{R}` on a module
{lean}`E` to itself, for either orientation. -/
theorem equivOfIsometry_toEven_smul_mem_eigenspace_complexVolume
    (x : CliffordAlgebra (Q.baseChange ℂ)) {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q₁ o')).eigenspace μ) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm (toEven (Q.baseChange ℂ) x) • ψ ∈
      (Algebra.lsmul ℂ ℂ E (complexVolume Q₁ o')).eigenspace μ := by
  refine smul_mem_eigenspace_complexVolume_of_mem_even o' ?_ hψ
  rw [← even_toSubmodule, Subalgebra.mem_toSubmodule, equivOfIsometry_apply]
  exact map_mem_even _ (toEven (Q.baseChange ℂ) x).property

/-- *The label of the restricted half-spinors*: for {lean}`n` odd and $`V \oplus \mathbb{R}`
oriented by $`(e_1, \ldots, e_n, e_0)`, the volume element $`\omega_{\mathbb{C}}` of {lean}`V` acts
through {lean}`ψ` by $`-\mu` on the {lean}`μ`-eigenspace of the chirality element $`\Gamma` of
$`V \oplus \mathbb{R}` in any module {lean}`E`. Together with
{name}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_smul_mem_eigenspace_complexVolume`, this
says that $`\mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` acts through {lean}`ψ` on the
negative half-spinors with $`\omega_{\mathbb{C}} = 1`, and on the positive half-spinors with
$`\omega_{\mathbb{C}} = -1`. -/
theorem equivOfIsometry_toEven_complexVolume_smul (hn : Odd n)
    (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = o)
    (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).toBasis.orientation = o')
    {μ : ℂ} {ψ : E} (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q₁ o')).eigenspace μ) :
    equivOfIsometry (complexProdIsometryEquiv hQ₁).symm
        (toEven (Q.baseChange ℂ) (complexVolume Q o)) • ψ = -μ • ψ := by
  simp only [Module.End.mem_eigenspace_iff, Algebra.lsmul_coe] at hψ
  rw [equivOfIsometry_toEven_complexVolume hQ₁ o o' hn b hb hQb ho', neg_smul, hψ, neg_smul]

omit [Fact (finrank ℝ V = n)] in
/-- *The action of $`\mathrm{C}\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` on a half-spinor space of
$`V \oplus \mathbb{R}`*: the image of the complexified dimension-raising map $`\psi` preserves each
eigenspace $`E^{\mu}` of the normalized volume element $`\Gamma` of $`V \oplus \mathbb{R}` on a
module {lean}`E`
({name}`CliffordAlgebra.EquivEven.equivOfIsometry_toEven_smul_mem_eigenspace_complexVolume`), so
$`x` acts on $`E^{\mu}` by the restriction of $`\psi(x)`. -/
noncomputable def eigenspaceComplexVolumeAction (μ : ℂ) :
    CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ]
      Module.End ℂ ((Algebra.lsmul ℂ ℂ E (complexVolume Q₁ o')).eigenspace μ) :=
  ((Algebra.lsmul ℂ ℂ E).comp ((equivOfIsometry (complexProdIsometryEquiv hQ₁).symm).toAlgHom.comp
      ((even _).val.comp (toEven (Q.baseChange ℂ))))).restrictEnd _ fun x _ hψ ↦
    equivOfIsometry_toEven_smul_mem_eigenspace_complexVolume hQ₁ o' x hψ

omit [Fact (finrank ℝ V = n)] in
@[simp]
theorem coe_eigenspaceComplexVolumeAction_apply (μ : ℂ) (x : CliffordAlgebra (Q.baseChange ℂ))
    (ψ : (Algebra.lsmul ℂ ℂ E (complexVolume Q₁ o')).eigenspace μ) :
    (eigenspaceComplexVolumeAction hQ₁ o' μ x ψ : E) =
      equivOfIsometry (complexProdIsometryEquiv hQ₁).symm (toEven (Q.baseChange ℂ) x) • (ψ : E) :=
  AlgHom.coe_restrictEnd_apply _ _ _ x ψ

/-- *The label of the restricted half-spinors, as an operator*: for {lean}`n` odd and
$`V \oplus \mathbb{R}` oriented by $`(e_1, \ldots, e_n, e_0)`, the volume element
$`\omega_{\mathbb{C}}` of {lean}`V` acts on the {lean}`μ`-eigenspace of the chirality element
$`\Gamma` of $`V \oplus \mathbb{R}` by the scalar $`-\mu`. -/
theorem eigenspaceComplexVolumeAction_complexVolume (hn : Odd n)
    (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = o)
    (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).toBasis.orientation = o') (μ : ℂ) :
    eigenspaceComplexVolumeAction (E := E) hQ₁ o' μ (complexVolume Q o) = algebraMap ℂ _ (-μ) := by
  ext ψ
  rw [coe_eigenspaceComplexVolumeAction_apply,
    equivOfIsometry_toEven_complexVolume_smul hQ₁ o o' hn b hb hQb ho' ψ.property]
  simp

/-- *Putting $`e_0` first interchanges the labels*: for {lean}`n` odd and $`V \oplus \mathbb{R}`
oriented by $`(e_0, e_1, \ldots, e_n)`, the volume element $`\omega_{\mathbb{C}}` of {lean}`V` acts
on the {lean}`μ`-eigenspace of the chirality element $`\Gamma` of $`V \oplus \mathbb{R}` by the
scalar {lean}`μ` (rather than $`-\mu`), the orientation of $`V \oplus \mathbb{R}` being reversed. -/
theorem eigenspaceComplexVolumeAction_complexVolume_of_cons (hn : Odd n)
    (b : OrthonormalBasis (Fin n) ℝ V) (hb : b.toBasis.orientation = o)
    (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis)
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      (((Equiv.sumComm _ _).trans finSumFinEquiv).trans
        (finCongr (add_comm 1 n)))).toBasis.orientation = o') (μ : ℂ) :
    eigenspaceComplexVolumeAction (E := E) hQ₁ o' μ (complexVolume Q o) = algebraMap ℂ _ μ := by
  ext ψ
  have hψ := ψ.property
  simp only [Module.End.mem_eigenspace_iff, Algebra.lsmul_coe] at hψ
  rw [coe_eigenspaceComplexVolumeAction_apply,
    equivOfIsometry_toEven_complexVolume_of_cons hQ₁ o o' hn b hb hQb ho', hψ]
  simp

end EquivEven

end CliffordAlgebra
