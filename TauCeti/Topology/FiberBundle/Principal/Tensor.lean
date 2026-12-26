/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Extension
public import TauCeti.Topology.FiberBundle.Principal.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse and tensor product of principal bundles with commutative structure group

For a commutative topological group $`G`, inversion $`g \mapsto g^{-1}` and multiplication
$`(g, h) \mapsto g h` are continuous homomorphisms (Mathlib's {name}`ContinuousMonoidHom.inv` and
{name}`ContinuousMonoidHom.mul`). Extending structure group along them
({name}`TauCeti.PrincipalBundle.Extend`) gives

* the *inverse* $`P^{-1} = P \times_{g \mapsto g^{-1}} G` of a principal $`G`-bundle $`P`
  ({forward}`TauCeti.PrincipalBundle.Inverse`);
* the *tensor product* $`P \otimes Q = (P \times_B Q) \times_{(g, h) \mapsto g h} G` of two
  principal $`G`-bundles ({forward}`TauCeti.PrincipalBundle.Tensor`), the extension of their fibre
  product ({name}`TauCeti.PrincipalBundle.FiberProd`).

For $`G = U(1)` these are the inverse and the tensor product of the associated complex lines. Both
are abbreviations, so the {name (full := TauCeti.PrincipalBundle.Extend)}`Extend` API
({name (full := TauCeti.PrincipalBundle.Extend.inl)}`Extend.inl`,
{name (full := TauCeti.PrincipalBundle.Extend.mk)}`Extend.mk`,
{name (full := TauCeti.PrincipalBundle.Extend.smul_inl)}`Extend.smul_inl`, the principal bundle
instance) applies to them directly. The point $`[(p, q), 1]` of $`P \otimes Q` given by $`p` and
$`q` is {forward}`TauCeti.PrincipalBundle.Tensor.mk`, with
$`[(p \cdot g, q \cdot h), 1] = [(p, q), 1] \cdot (g h)`
({forward}`TauCeti.PrincipalBundle.Tensor.mk_smul`).

*$`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q`.* The equivalence
{forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv` sends
$`p \otimes [p \otimes [q, 1], 1]` to $`q` for all points $`p` of $`P` and $`q` of $`Q` over the
same base point
({forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv_toEquiv_tensorMk`): the point
$`p` cancels. For $`G = U(1)` it is the isomorphism of Hermitian lines
$`K \otimes (K \otimes E^{-1})^{-1} \simeq E`, which says that applying the map of labels
$`E \mapsto K \otimes E^{-1}` of Seiberg–Witten charge conjugation twice returns the original label.
It is constructed through the fibre product $`P \times_B Q`: the map
$`(p, q) \mapsto p \otimes [p \otimes [q, 1], 1]` is equivariant along the second projection
$`G \times G \to G`, since
$`(p g) \otimes [(p g) \otimes [q h, 1], 1] = (p \otimes [p \otimes [q, 1], 1]) g (g h^{-1})^{-1}`
in a commutative group, and so is $`(p, q) \mapsto q`; both induce equivalences of principal bundles
out of the extension of $`P \times_B Q` along the second projection, the second being
{name}`TauCeti.PrincipalBundle.FiberProd.extendSndEquiv`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.Inverse`: the inverse of a principal $`G`-bundle.
* {forward}`TauCeti.PrincipalBundle.Tensor`: the tensor product of two principal $`G`-bundles.
* {forward}`TauCeti.PrincipalBundle.Tensor.mk`: the point $`[(p, q), 1]` of $`P \otimes Q`.
* {forward}`TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor`: for continuous homomorphisms
  $`\chi, \psi : G' \to G` from a topological group $`G'` and a principal $`G'`-bundle $`P`, the
  equivalence $`P \times_{\chi \psi} G \simeq (P \times_\chi G) \otimes (P \times_\psi G)`.
* {forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv`: for principal $`G`-bundles
  $`P` and $`Q`, the equivalence $`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q`.

## Main results

* {forward}`TauCeti.PrincipalBundle.Tensor.mk_smul`:
  $`[(p \cdot g, q \cdot h), 1] = [(p, q), 1] \cdot (g h)`.
* {forward}`Continuous.totalSpaceMk_tensorMk`:
  {forward (full := TauCeti.PrincipalBundle.Tensor.mk)}`Tensor.mk` is continuous on total spaces.
* {forward}`TauCeti.PrincipalBundle.Extend.mulPrincipalEquivTensor_toEquiv_inl`: the equivalence
  $`P \times_{\chi \psi} G \simeq (P \times_\chi G) \otimes (P \times_\psi G)` sends $`[p, 1]` to
  $`[p, 1] \otimes [p, 1]`.
* {forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv_toEquiv_tensorMk`,
  {forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv_toEquiv_symm_apply`: the
  equivalence $`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q` sends $`p \otimes [p \otimes [q, 1], 1]`
  to $`q`, and its inverse sends $`q` to $`p \otimes [p \otimes [q, 1], 1]` for any $`p`.

## References

* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 6, §§2–3.
-/

public section

open Bundle MulOpposite

namespace TauCeti.PrincipalBundle

variable {B : Type*} [TopologicalSpace B] (G : Type*) [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The *inverse* $`P^{-1} = P \times_{g \mapsto g^{-1}} G` of a principal {lean}`G`-bundle
{lean}`P` for a commutative topological group {lean}`G`: the extension of {lean}`P` along inversion.
A point $`p` of {lean}`P` gives the point $`[p, 1]` ({name}`TauCeti.PrincipalBundle.Extend.inl`),
and $`[p \cdot g, 1] = [p, 1] \cdot g^{-1}` ({name}`TauCeti.PrincipalBundle.Extend.inl_smul`). -/
abbrev Inverse (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] : B → Type _ :=
  Extend P (ContinuousMonoidHom.inv G : G →* G) (map_continuous (ContinuousMonoidHom.inv G))

/-- The *tensor product* $`P \otimes Q = (P \times_B Q) \times_{(g, h) \mapsto g h} G` of two
principal {lean}`G`-bundles {lean}`P` and {lean}`Q` for a commutative topological group {lean}`G`:
the extension of the fibre product {lean}`TauCeti.PrincipalBundle.FiberProd P Q` along
multiplication $`G \times G \to G`. A pair $`(p, q)` gives the point $`[(p, q), 1]`, and
$`[(p \cdot g, q \cdot h), 1] = [(p, q), 1] \cdot (g h)`
({name}`TauCeti.PrincipalBundle.Extend.inl_smul`). -/
abbrev Tensor (P Q : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
    [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] : B → Type _ :=
  Extend (FiberProd P Q) (ContinuousMonoidHom.mul G : G × G →* G)
    (map_continuous (ContinuousMonoidHom.mul G))

section TensorMk

variable {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- The point $`[(p, q), 1]` of the tensor product $`P \otimes Q` given by points {lean}`p` of
{lean}`P` and {lean}`q` of {lean}`Q` over the same base point: the image of $`(p, q)` under
{name}`TauCeti.PrincipalBundle.Extend.inl`. -/
noncomputable def Tensor.mk {b : B} (p : P b) (q : Q b) : Tensor G P Q b :=
  Extend.inl (ContinuousMonoidHom.mul G : G × G →* G) (map_continuous (ContinuousMonoidHom.mul G))
    (FiberProd.mk p q)

/-- Unfolding {lean}`Tensor.mk G p q` as the class $`[(p, q), 1]`. -/
theorem Tensor.mk_def {b : B} (p : P b) (q : Q b) :
    Tensor.mk G p q = Extend.inl (ContinuousMonoidHom.mul G : G × G →* G)
      (map_continuous (ContinuousMonoidHom.mul G)) (FiberProd.mk p q) :=
  (rfl)

/-- $`[(p \cdot g, q \cdot h), 1] = [(p, q), 1] \cdot (g h)` in the tensor product. -/
@[simp]
theorem Tensor.mk_smul {b : B} (p : P b) (q : Q b) (g h : G) :
    Tensor.mk G (op g • p) (op h • q) = op (g * h) • Tensor.mk G p q := by
  rw [Tensor.mk_def, Tensor.mk_def, ← FiberProd.op_smul_mk, Extend.inl_smul, MonoidHom.coe_ofClass,
    ContinuousMonoidHom.mul_toFun]

variable {G} in
/-- A pair of continuous families of points of {lean}`P` and {lean}`Q` over the same varying base
point gives a continuous family {name}`Tensor.mk` of points of $`P \otimes Q`. -/
theorem _root_.Continuous.totalSpaceMk_tensorMk {Z : Type*} [TopologicalSpace Z] {f : Z → B}
    {p : ∀ z, P (f z)} {q : ∀ z, Q (f z)} (hp : Continuous fun z ↦ TotalSpace.mk' G (f z) (p z))
    (hq : Continuous fun z ↦ TotalSpace.mk' G (f z) (q z)) :
    Continuous fun z ↦ TotalSpace.mk' G (E := Tensor G P Q) (f z) (Tensor.mk G (p z) (q z)) :=
  (Extend.continuous_inl (FiberProd P Q) (ContinuousMonoidHom.mul G : G × G →* G)
    (map_continuous (ContinuousMonoidHom.mul G))).comp (hp.totalSpaceMk_fiberProdMk hq)

end TensorMk

section MulEquivTensor

variable {G} {G' : Type*} [Group G'] [TopologicalSpace G'] (P : B → Type*)
  [TopologicalSpace (TotalSpace G' P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G' P]
  [∀ b, MulAction G'ᵐᵒᵖ (P b)] [PrincipalBundle G' P] (χ ψ : G' →ₜ* G)

/-- *Extension along a product of homomorphisms is the tensor product of the extensions*: for
continuous homomorphisms $`\chi, \psi : G' \to G` into a commutative topological group, the map
$`p \mapsto [p, 1] \otimes [p, 1]` is $`\chi \psi`-equivariant from {lean}`P` to
$`(P \times_\chi G) \otimes (P \times_\psi G)`, so it induces an equivalence of principal
{lean}`G`-bundles $`P \times_{\chi \psi} G \simeq (P \times_\chi G) \otimes (P \times_\psi G)`,
$`[p, g] \mapsto ([p, 1] \otimes [p, 1]) \cdot g`. For $`G = U(1)` and characters {lean}`χ`,
{lean}`ψ`, it says that the line of the product character is the tensor product of the lines of
{lean}`χ` and {lean}`ψ`. -/
noncomputable def Extend.mulPrincipalEquivTensor :
    Equiv G (Extend P ((χ * ψ : G' →ₜ* G) : G' →* G) (map_continuous (χ * ψ)))
      (Tensor G (Extend P (χ : G' →* G) (map_continuous χ))
        (Extend P (ψ : G' →* G) (map_continuous ψ))) :=
  Extend.principalEquivOfEquivariant (P := P) ((χ * ψ : G' →ₜ* G) : G' →* G)
    (map_continuous (χ * ψ))
    (fun _ p ↦ Tensor.mk G (Extend.inl (χ : G' →* G) (map_continuous χ) p)
      (Extend.inl (ψ : G' →* G) (map_continuous ψ) p))
    (fun _ p g ↦ by
      rw [Extend.inl_smul, Extend.inl_smul, Tensor.mk_smul]
      simp only [MonoidHom.coe_ofClass, mul_apply])
    ((Extend.continuous_inl P _ _).totalSpaceMk_tensorMk (Extend.continuous_inl P _ _))

/-- The equivalence $`P \times_{\chi \psi} G \simeq (P \times_\chi G) \otimes (P \times_\psi G)`
sends $`[p, 1]` to $`[p, 1] \otimes [p, 1]`. -/
@[simp]
theorem Extend.mulPrincipalEquivTensor_toEquiv_inl {b : B} (p : P b) :
    (Extend.mulPrincipalEquivTensor P χ ψ).toEquiv b
        (Extend.inl ((χ * ψ : G' →ₜ* G) : G' →* G) (map_continuous (χ * ψ)) p) =
      Tensor.mk G (Extend.inl (χ : G' →* G) (map_continuous χ) p)
        (Extend.inl (ψ : G' →* G) (map_continuous ψ) p) := by
  rw [Extend.mulPrincipalEquivTensor, Extend.principalEquivOfEquivariant_toEquiv,
    Extend.equivOfEquivariant_inl]

end MulEquivTensor

/-! ### $`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q` -/

section TensorInverse

variable {G}
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Inversion of `G`, along which a principal `G`-bundle extends to its inverse. -/
local notation "ν" => (ContinuousMonoidHom.inv G : G →* G)

/-- Inversion of `G` is continuous. -/
local notation "hν" => map_continuous (ContinuousMonoidHom.inv G)

/-- The second projection `G × G → G`. -/
local notation "π₂" => (ContinuousMonoidHom.snd G G : G × G →* G)

/-- The second projection is continuous. -/
local notation "hπ₂" => map_continuous (ContinuousMonoidHom.snd G G)

/-- The point `p ⊗ [p ⊗ [q, 1], 1]` of `P ⊗ (P ⊗ Q⁻¹)⁻¹` given by points `p` of `P` and `q` of `Q`
over the same base point. -/
local notation "τ₂" p:max q:max =>
  Tensor.mk G p (Extend.inl ν hν (Tensor.mk G p (Extend.inl ν hν q)))

/-- The map $`(p, q) \mapsto p \otimes [p \otimes [q, 1], 1]` is equivariant along the second
projection $`G \times G \to G`:
$`(p g) \otimes [(p g) \otimes [q h, 1], 1] = (p \otimes [p \otimes [q, 1], 1]) h`, since {lean}`G`
is commutative. -/
private theorem tensorMk_inl_tensorMk_inl_smul {b : B} (z : FiberProd P Q b) (g : G × G) :
    τ₂ (op g • z).fst (op g • z).snd = op (π₂ g) • τ₂ z.fst z.snd := by
  rw [FiberProd.fst_smul, FiberProd.snd_smul, unop_op, Extend.inl_smul, Tensor.mk_smul,
    Extend.inl_smul, Tensor.mk_smul]
  congr 2
  simp only [MonoidHom.coe_ofClass, ContinuousMonoidHom.inv_toFun, ContinuousMonoidHom.snd_toFun,
    mul_inv_rev, inv_inv]
  rw [mul_comm g.1, inv_mul_cancel_right]

variable (P Q) in
/-- The equivalence $`[(p, q), g] \mapsto (p \otimes [p \otimes [q, 1], 1]) g` from the extension of
$`P \times_B Q` along the second projection to $`P \otimes (P \otimes Q^{-1})^{-1}`. The map
$`(p, q) \mapsto p \otimes [p \otimes [q, 1], 1]` is equivariant along the second projection because
{lean}`G` is commutative. -/
private noncomputable def fiberProdExtendSndEquivTensorInverseTensorInverse :
    Equiv G (Extend (FiberProd P Q) π₂ hπ₂)
      (Tensor G P (Inverse G (Tensor G P (Inverse G Q)))) :=
  Extend.principalEquivOfEquivariant (P := FiberProd P Q) π₂ hπ₂
    (fun _ z ↦ τ₂ z.fst z.snd)
    (fun _ z g ↦ tensorMk_inl_tensorMk_inl_smul z g)
    (FiberProd.continuous_totalSpaceMk_fst.totalSpaceMk_tensorMk
      ((Extend.continuous_inl _ ν hν).comp
        (FiberProd.continuous_totalSpaceMk_fst.totalSpaceMk_tensorMk
          ((Extend.continuous_inl Q ν hν).comp FiberProd.continuous_totalSpaceMk_snd))))

/-- The equivalence $`[(p, q), g] \mapsto (p \otimes [p \otimes [q, 1], 1]) g` sends $`[(p, q), 1]`
to $`p \otimes [p \otimes [q, 1], 1]`. -/
private theorem fiberProdExtendSndEquivTensorInverseTensorInverse_toEquiv_inl {b : B} (p : P b)
    (q : Q b) :
    (fiberProdExtendSndEquivTensorInverseTensorInverse P Q).toEquiv b
        (Extend.inl π₂ hπ₂ (FiberProd.mk p q)) = τ₂ p q := by
  rw [fiberProdExtendSndEquivTensorInverseTensorInverse, Extend.principalEquivOfEquivariant_toEquiv,
    Extend.equivOfEquivariant_inl, FiberProd.fst_mk, FiberProd.snd_mk]

variable (P Q) in
/-- *$`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q`.* For principal bundles {lean}`P` and {lean}`Q`
with commutative structure group {lean}`G`, the equivalence of principal {lean}`G`-bundles sending
$`p \otimes [p \otimes [q, 1], 1]` to $`q`
({forward}`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv_toEquiv_tensorMk`). For
$`G = U(1)` it is the isomorphism of Hermitian lines $`K \otimes (K \otimes E^{-1})^{-1} \simeq E`.
-/
noncomputable def tensorInverseTensorInverseEquiv :
    Equiv G (Tensor G P (Inverse G (Tensor G P (Inverse G Q)))) Q :=
  (fiberProdExtendSndEquivTensorInverseTensorInverse P Q).symm.trans (FiberProd.extendSndEquiv P Q)

/-- *The equivalence $`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q` in points*: it sends
$`p \otimes [p \otimes [q, 1], 1]` to {lean}`q`. -/
@[simp]
theorem tensorInverseTensorInverseEquiv_toEquiv_tensorMk {b : B} (p : P b) (q : Q b) :
    (tensorInverseTensorInverseEquiv P Q).toEquiv b (τ₂ p q) = q := by
  rw [tensorInverseTensorInverseEquiv, Equiv.trans_toEquiv, _root_.Equiv.trans_apply,
    Equiv.symm_toEquiv, (_root_.Equiv.symm_apply_eq _).2
      (fiberProdExtendSndEquivTensorInverseTensorInverse_toEquiv_inl p q).symm,
    FiberProd.extendSndEquiv_toEquiv_inl]

/-- *The inverse of $`P \otimes (P \otimes Q^{-1})^{-1} \simeq Q` in points*: it sends {lean}`q` to
$`p \otimes [p \otimes [q, 1], 1]` for every point {lean}`p` of {lean}`P` over the same base point.
-/
theorem tensorInverseTensorInverseEquiv_toEquiv_symm_apply {b : B} (p : P b) (q : Q b) :
    ((tensorInverseTensorInverseEquiv P Q).toEquiv b).symm q = τ₂ p q :=
  (_root_.Equiv.symm_apply_eq _).2 (tensorInverseTensorInverseEquiv_toEquiv_tensorMk p q).symm

end TensorInverse

end TauCeti.PrincipalBundle
