/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant circle bundle of a $`\operatorname{Spin}^c` lift and its map to $`P \times_B Q`

Let $`R` be a principal $`\operatorname{Spin}^c(n)`-bundle over $`B` and $`P` a principal
$`\operatorname{SO}(n)`-bundle, and let $`\varphi : R \to P` be a fibrewise map equivariant along
the rotation part $`[s, z] \mapsto \pi(s)` of $`\operatorname{Spin}^c(n)`
({name}`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalRange`). For $`P` the oriented orthonormal
frame bundle of an oriented Riemannian manifold this is a $`\operatorname{Spin}^c` structure: a lift
of the frame bundle along $`\operatorname{Spin}^c(n) \to \operatorname{SO}(n)`.

The *determinant circle bundle* of $`R` is the principal $`U(1)`-bundle $`Q = R \times_{\det} U(1)`
({forward}`TauCeti.PrincipalBundle.spinCDetCircleBundle`), the extension of structure group of $`R`
along the determinant character $`[s, z] \mapsto z^2`; it is a $`C^k` principal bundle when $`R` is.
The map $`r \mapsto [r, 1]` from $`R` to $`Q` is equivariant along $`\det`
({forward}`TauCeti.PrincipalBundle.inl_op_smul_spinCDetCircleBundle`) and then $`C^k`
({forward}`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inl_spinCDetCircleBundle`). The
determinant line $`R \times_{\det} \mathbb{C}` of $`R` is the line associated with $`Q` by the
standard character of $`U(1)`.

The map $`r \mapsto (\varphi r, [r, 1])` ({forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle`)
from $`R` to the fibre product $`P \times_B Q`

* covers the identity of $`B`, being fibrewise;
* is smooth when $`\varphi` is
  ({forward}`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`, for any
  structure group of $`P`);
* is equivariant along the homomorphism
  $`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)`
  ({forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_op_smul` on fibres,
  {forward}`TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul` on total spaces, for
  $`\varphi` equivariant along any homomorphism $`\psi` from $`\operatorname{Spin}^c(n)` to the
  structure group of $`P`), whose differential at the identity is the isomorphism
  $`\operatorname{spin}^c(n) \simeq \operatorname{so}(n) \times \operatorname{u}(1)`
  ({name}`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`);
* is a fibrewise double cover: it is onto every fibre of $`P \times_B Q`
  ({forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_surjective`), and two points of a fibre of
  $`R` have the same image exactly when they agree or differ by the central element $`[1, -1]`
  ({forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_eq_spinCToProdDetCircle_iff`), the kernel
  of $`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)`.

These are the properties along which a connection form on $`P \times Q`, such as a Levi-Civita
connection together with a unitary connection on the determinant line, lifts to a connection form on
$`R`
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback")}`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`),
the $`\operatorname{Spin}^c` connection. The general facts used, for pairs of equivariant maps into
a fibre product, are {name}`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_mk_iff`,
{name}`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_mk_op_smul`,
{name}`TauCeti.PrincipalBundle.FiberProd.mk_eq_mk_iff_division_mem_ker` and
{name}`TauCeti.PrincipalBundle.FiberProd.mk_surjective_of_surjective`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.spinCDetCircleBundle`: the determinant circle bundle
  $`R \times_{\det} U(1)`.
* {forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle`: the map $`r \mapsto (\varphi r, [r, 1])`
  into $`P \times_B Q`.

## Main results

* {forward}`TauCeti.PrincipalBundle.inl_op_smul_spinCDetCircleBundle`,
  {forward}`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inl_spinCDetCircleBundle`:
  $`r \mapsto [r, 1]` is equivariant along $`\det` and $`C^k`.
* {forward}`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`: it is $`C^k`
  exactly when $`\varphi` is.
* {forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_op_smul`,
  {forward}`TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul`: it is equivariant
  along $`g \mapsto (\psi g, \det g)` when $`\varphi` is equivariant along $`\psi`, for instance
  along $`[s, z] \mapsto (\pi(s), z^2)`.
* {forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_surjective`,
  {forward}`TauCeti.PrincipalBundle.spinCToProdDetCircle_eq_spinCToProdDetCircle_iff`: it is a
  fibrewise double cover.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.PrincipalBundle

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "ISO" => 𝓘(ℝ, SpecialOrthogonalLieModel(n))
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (R : B → Type*) [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)]
  [∀ b, TopologicalSpace (R b)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [∀ b, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (R b)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) R]

/-! ### The determinant circle bundle -/

/-- The *determinant circle bundle* $`R \times_{\det} U(1)` of a principal
$`\operatorname{Spin}^c(n)`-bundle {lean}`R`: the principal $`U(1)`-bundle obtained by extending the
structure group of {lean}`R` along the determinant character $`[s, z] \mapsto z^2`. -/
abbrev spinCDetCircleBundle : B → Type _ :=
  Extend R (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
    (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun

/-- The determinant circle bundle of a $`C^k` principal $`\operatorname{Spin}^c(n)`-bundle is a
$`C^k` principal $`U(1)`-bundle. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffFiberBundle k G R IB IC] :
    ContMDiffFiberBundle k Circle (spinCDetCircleBundle n hQ R) IB (𝓡 1) :=
  Extend.contMDiffFiberBundle IC ((contMDiff_detContinuousMonoidHom n hQ).of_le ENat.LEInfty.out)

/-! ### The map to the fibre product -/

variable {R} {P : B → Type*}

/-- *Equivariance of $`r \mapsto [r, 1]`.* The canonical map from a principal
$`\operatorname{Spin}^c(n)`-bundle {lean}`R` to its determinant circle bundle is equivariant along
the determinant character: $`[r \cdot g, 1] = [r, 1] \cdot \det g`. -/
theorem inl_op_smul_spinCDetCircleBundle {b : B} (r : R b) (g : G) :
    (Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
        (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun (op g • r) :
          spinCDetCircleBundle n hQ R b) =
      op (det (realCliffordForm n 0) hQ g) •
        Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
          (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun r := by
  rw [← detContinuousMonoidHom_apply]
  simp only [Extend.inl_smul, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- The map $`r \mapsto (\varphi r, [r, 1])` from a principal $`\operatorname{Spin}^c(n)`-bundle
{lean}`R` with a fibrewise map $`\varphi : R \to P` to the fibre product of {lean}`P` and the
determinant circle bundle of {lean}`R`. When {lean}`P` is a principal $`\operatorname{SO}(n)`-bundle
and {lean}`φ` is equivariant along $`\operatorname{Spin}^c(n) \to \operatorname{SO}(n)`, it is
equivariant along
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)` and
a fibrewise double cover. -/
def spinCToProdDetCircle (φ : ∀ b, R b → P b) (b : B) (r : R b) :
    FiberProd P (spinCDetCircleBundle n hQ R) b :=
  FiberProd.mk (φ b r) (Extend.inl _ _ r)

variable (φ : ∀ b, R b → P b)

/-- {lean}`spinCToProdDetCircle n hQ φ` sends $`r` to $`(\varphi r, [r, 1])`. -/
theorem spinCToProdDetCircle_def :
    spinCToProdDetCircle n hQ φ = fun b r ↦ FiberProd.mk (φ b r) (Extend.inl _ _ r) :=
  (rfl)

@[simp]
theorem fst_spinCToProdDetCircle (b : B) (r : R b) :
    (spinCToProdDetCircle n hQ φ b r).fst = φ b r :=
  (rfl)

@[simp]
theorem snd_spinCToProdDetCircle (b : B) (r : R b) :
    (spinCToProdDetCircle n hQ φ b r).snd = Extend.inl _ _ r :=
  (rfl)

section Smooth

variable {H : Type*} [One H] [TopologicalSpace H] {EH : Type*} [NormedAddCommGroup EH]
  [NormedSpace ℝ EH] {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [ChartedSpace HH H] [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] {k : ℕ∞ω} [ENat.LEInfty k]

/-- *Smoothness of $`r \mapsto [r, 1]`.* The map from a principal $`\operatorname{Spin}^c(n)`-bundle
{lean}`R` to its determinant circle bundle $`R \times_{\det} U(1)` is $`C^k` on total spaces,
because the determinant character is smooth. -/
theorem contMDiff_fiberwiseMap_inl_spinCDetCircleBundle :
    ContMDiff (IB.prod IC) (IB.prod (𝓡 1)) k
      (fiberwiseMap (F := G) (F' := Circle) fun b (r : R b) ↦
        Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
          (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun r) := by
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Extend.contMDiff_inl _ ((contMDiff_detContinuousMonoidHom n hQ).of_le ENat.LEInfty.out)

/-- *Smoothness of $`r \mapsto (\varphi r, [r, 1])`.* It is $`C^k` on total spaces exactly when
{lean}`φ` is. The model fibre {lean}`H` of {lean}`P` is arbitrary: it is $`\operatorname{SO}(n)` for
an oriented frame bundle and $`O(n)` for the orthonormal frame bundle of a Riemannian vector bundle.
-/
theorem contMDiff_fiberwiseMap_spinCToProdDetCircle_iff :
    ContMDiff (IB.prod IC) (IB.prod (IH.prod (𝓡 1))) k
        (fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ)) ↔
      ContMDiff (IB.prod IC) (IB.prod IH) k (fiberwiseMap (F := G) (F' := H) φ) := by
  rw [spinCToProdDetCircle_def]
  exact FiberProd.contMDiff_fiberwiseMap_mk_iff.trans
    (and_iff_left (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle n hQ))

end Smooth

section Equivariant

variable {H : Type*} [Group H] [∀ b, MulAction Hᵐᵒᵖ (P b)]
  {ψ : spinCGroup (realCliffordForm n 0) hQ →* H} {φ}
  (hφ : ∀ b (r : R b) (g : spinCGroup (realCliffordForm n 0) hQ),
    φ b (op g • r) = op (ψ g) • φ b r)
include hφ

/-- *Equivariance of $`r \mapsto (\varphi r, [r, 1])` on fibres.* If {lean}`φ` is equivariant along
a homomorphism $`\psi` from $`\operatorname{Spin}^c(n)` to $`H`, then
$`r \mapsto (\varphi r, [r, 1])` is equivariant along
$`g \mapsto (\psi(g), \det g) : \operatorname{Spin}^c(n) \to H \times U(1)`. For {lean}`ψ` the
rotation part $`[s, z] \mapsto \pi(s)` into $`\operatorname{SO}(n)` this is
$`[s, z] \mapsto (\pi(s), z^2)`
({name}`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetSmoothRange`). -/
theorem spinCToProdDetCircle_op_smul (b : B) (r : R b) (g : G) :
    spinCToProdDetCircle n hQ φ b (op g • r) =
      op (ψ g, det (realCliffordForm n 0) hQ g) • spinCToProdDetCircle n hQ φ b r := by
  simp only [spinCToProdDetCircle_def, hφ, inl_op_smul_spinCDetCircleBundle,
    FiberProd.op_smul_mk]

variable [TopologicalSpace (TotalSpace H P)]

/-- *Equivariance of $`r \mapsto (\varphi r, [r, 1])`.* If {lean}`φ` is equivariant along a
homomorphism $`\psi` from $`\operatorname{Spin}^c(n)` to $`H`, then $`r \mapsto (\varphi r, [r, 1])`
is equivariant along $`g \mapsto (\psi(g), \det g) : \operatorname{Spin}^c(n) \to H \times U(1)` on
the charted total spaces. -/
theorem fiberwiseMap_spinCToProdDetCircle_op_smul (g : G) (x : ManifoldTotalSpace G R) :
    fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ) (op g • x) =
      op (ψ g, det (realCliffordForm n 0) hQ g) •
        fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ) x := by
  rw [spinCToProdDetCircle_def, ← detContinuousMonoidHom_apply]
  exact FiberProd.fiberwiseMap_mk_op_smul (χ := (detContinuousMonoidHom _ hQ).toMonoidHom) hφ
    (fun _ ↦ Extend.inl_smul _ _) g x

end Equivariant

section Principal

variable [∀ b, MulAction (SpecialOrthogonalUnitsRange(n))ᵐᵒᵖ (P b)] {φ}
  (hφ : ∀ b (r : R b) (g : spinCGroup (realCliffordForm n 0) hQ),
    φ b (op g • r) = op (realToSpecialOrthogonalRange n hQ g) • φ b r)
include hφ

variable [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
  [PrincipalBundle (SpecialOrthogonalUnitsRange(n)) P]

/-- *$`r \mapsto (\varphi r, [r, 1])` is onto every fibre of $`P \times_B Q`* when {lean}`φ` is
equivariant along $`[s, z] \mapsto \pi(s)`: every pair of a point of {lean}`P` and a point of the
determinant circle bundle over the same base point comes from a point of {lean}`R`. -/
theorem spinCToProdDetCircle_surjective (b : B) :
    Function.Surjective (spinCToProdDetCircle n hQ φ b) := by
  have := nonempty_fiber_of_nonempty G R
  rw [spinCToProdDetCircle_def]
  refine FiberProd.mk_surjective_of_surjective hφ (fun _ ↦ Extend.inl_smul _ _) ?_
  intro y
  obtain ⟨g, rfl⟩ := realToSpecialOrthogonalProdDetSmoothRange_surjective n hQ y
  exact ⟨g, (realToSpecialOrthogonalProdDetSmoothRange_eq_prod n hQ g).symm⟩

/-- *The fibres of $`r \mapsto (\varphi r, [r, 1])` are the orbits of $`\{1, [1, -1]\}`* when
{lean}`φ` is equivariant along $`[s, z] \mapsto \pi(s)`: two points of a fibre of {lean}`R` have the
same image exactly when they agree or differ by the central element $`[1, -1]` of
$`\operatorname{Spin}^c(n)`, the kernel of $`[s, z] \mapsto (\pi(s), z^2)`. -/
theorem spinCToProdDetCircle_eq_spinCToProdDetCircle_iff {b : B} (r r' : R b) :
    spinCToProdDetCircle n hQ φ b r = spinCToProdDetCircle n hQ φ b r' ↔
      r' = r ∨ r' = op (ofCircle (realCliffordForm n 0) hQ (-1)) • r := by
  simp only [spinCToProdDetCircle_def]
  rw [FiberProd.mk_eq_mk_iff_division_mem_ker hφ (fun _ ↦ Extend.inl_smul _ _), MonoidHom.mem_ker,
    ← realToSpecialOrthogonalProdDetSmoothRange_eq_prod,
    realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff]
  simp [division_eq_iff, eq_comm]

end Principal

end TauCeti.PrincipalBundle
