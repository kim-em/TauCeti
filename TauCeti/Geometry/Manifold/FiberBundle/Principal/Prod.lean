/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.FiberBundle.Prod
public import TauCeti.Topology.FiberBundle.Principal.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth fibre products of principal bundles

{forward}`TauCeti.PrincipalBundle.FiberProd.instContMDiffFiberBundle` specializes
{name}`Bundle.Prod.instContMDiffFiberBundle` to the principal-bundle fibre product.

The two projections $`(p, q) \mapsto p` and $`(p, q) \mapsto q` from the total space of the fibre
product to those of the factors are smooth
({forward}`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_fst`,
{forward}`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_snd`), and they are equivariant
along the projections of $`G \times H` onto its factors
({forward}`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_fst_op_smul`,
{forward}`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_snd_op_smul`).

Conversely, fibrewise maps $`\varphi : R \to P` and $`\psi : R \to Q` from a third bundle $`R`
combine to the map $`r \mapsto (\varphi r, \psi r)` into the fibre product, which is smooth exactly
when $`\varphi` and $`\psi` are
({forward}`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_mk_iff`), and equivariant along
$`(\rho, \chi)`, a monoid homomorphism from $`K` to $`G \times H` when $`\varphi` is equivariant
along $`\rho` and $`\psi` along $`\chi`
({forward}`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_mk_op_smul`).
-/

public section

open Bundle MulOpposite
open scoped Manifold ContDiff
open TauCeti.ManifoldTotalSpace (fiberwiseMap)

variable {𝕜 B G H : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB EG EH : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HB HG HH : Type*} [TopologicalSpace HB] [TopologicalSpace HG] [TopologicalSpace HH]
  {IB : ModelWithCorners 𝕜 EB HB} {IG : ModelWithCorners 𝕜 EG HG}
  {IH : ModelWithCorners 𝕜 EH HH}
  [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace H] [ChartedSpace HH H]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

namespace TauCeti.PrincipalBundle.FiberProd

variable [One G] [One H]

/-- The principal-bundle fibre product inherits the smooth atlas of the fibrewise product. -/
instance instContMDiffFiberBundle [ContMDiffFiberBundle n G P IB IG]
    [ContMDiffFiberBundle n H Q IB IH] :
    ContMDiffFiberBundle n (G × H) (FiberProd P Q) IB (IG.prod IH) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  inferInstanceAs (ContMDiffFiberBundle n (G × H) (P ×ᵇ Q) IB (IG.prod IH))

/-- The projection $`(p, q) \mapsto p` from the total space of the fibre product to that of
{lean}`P` is smooth. -/
theorem contMDiff_fiberwiseMap_fst :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IG) n
      (fiberwiseMap (F := G × H) (F' := G) fun b (z : FiberProd P Q b) ↦ z.fst) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_totalSpaceMk_fst (P := P) (Q := Q)

/-- The projection $`(p, q) \mapsto q` from the total space of the fibre product to that of
{lean}`Q` is smooth. -/
theorem contMDiff_fiberwiseMap_snd :
    ContMDiff (IB.prod (IG.prod IH)) (IB.prod IH) n
      (fiberwiseMap (F := G × H) (F' := H) fun b (z : FiberProd P Q b) ↦ z.snd) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_totalSpaceMk_snd (P := P) (Q := Q)

section Pair

variable {K EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK] [TopologicalSpace HK]
  {IK : ModelWithCorners 𝕜 EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] {φ : ∀ b, R b → P b} {ψ : ∀ b, R b → Q b}

/-- *Smooth maps into the fibre product.* For fibrewise maps $`\varphi : R \to P` and
$`\psi : R \to Q` over the identity of the base, $`r \mapsto (\varphi r, \psi r)` is smooth on total
spaces exactly when {lean}`φ` and {lean}`ψ` are. -/
theorem contMDiff_fiberwiseMap_mk_iff :
    ContMDiff (IB.prod IK) (IB.prod (IG.prod IH)) n
        (fiberwiseMap (F := K) (F' := G × H) fun b (r : R b) ↦ mk (φ b r) (ψ b r)) ↔
      ContMDiff (IB.prod IK) (IB.prod IG) n (fiberwiseMap (F := K) (F' := G) φ) ∧
        ContMDiff (IB.prod IK) (IB.prod IH) n (fiberwiseMap (F := K) (F' := H) ψ) := by
  let : ∀ b, Zero (P b) := zeroFromOne (G := G)
  let : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  simp only [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Bundle.Prod.contMDiff_iff (P := P) (Q := Q)

end Pair

end TauCeti.PrincipalBundle.FiberProd

namespace TauCeti.PrincipalBundle.FiberProd

omit [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

variable [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

/-- The projection $`(p, q) \mapsto p` is equivariant along the projection $`G \times H \to G`:
$`(p \cdot g, q \cdot h) \mapsto p \cdot g`. -/
theorem fiberwiseMap_fst_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) (op g • z) =
      op g.1 • fiberwiseMap (F := G × H) (F' := G) (fun b (z : FiberProd P Q b) ↦ z.fst) z :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : (G × H)ᵐᵒᵖ ↦ op (unop a).1)
    (fun _ _ _ ↦ fst_smul _ _) (op g) z

/-- The projection $`(p, q) \mapsto q` is equivariant along the projection $`G \times H \to H`:
$`(p \cdot g, q \cdot h) \mapsto q \cdot h`. -/
theorem fiberwiseMap_snd_op_smul (g : G × H) (z : ManifoldTotalSpace (G × H) (FiberProd P Q)) :
    fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) (op g • z) =
      op g.2 • fiberwiseMap (F := G × H) (F' := H) (fun b (z : FiberProd P Q b) ↦ z.snd) z :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : (G × H)ᵐᵒᵖ ↦ op (unop a).2)
    (fun _ _ _ ↦ snd_smul _ _) (op g) z

/-- *Equivariance of a pair of maps into the fibre product.* If $`\varphi : R \to P` is equivariant
along {lean}`ρ : K →* G` and $`\psi : R \to Q` along {lean}`χ : K →* H`, then
$`r \mapsto (\varphi r, \psi r)` is equivariant along {lean}`(ρ, χ) : K →* G × H` on the charted
total spaces. -/
theorem fiberwiseMap_mk_op_smul {K : Type*} [Group K] {R : B → Type*}
    [∀ b, MulAction Kᵐᵒᵖ (R b)] [TopologicalSpace (TotalSpace K R)] {ρ : K →* G} {χ : K →* H}
    {φ : ∀ b, R b → P b} {ψ : ∀ b, R b → Q b}
    (hφ : ∀ b (r : R b) (k : K), φ b (op k • r) = op (ρ k) • φ b r)
    (hψ : ∀ b (r : R b) (k : K), ψ b (op k • r) = op (χ k) • ψ b r) (k : K)
    (x : ManifoldTotalSpace K R) :
    fiberwiseMap (F := K) (F' := G × H) (fun b (r : R b) ↦ mk (φ b r) (ψ b r)) (op k • x) =
      op (ρ.prod χ k) •
        fiberwiseMap (F := K) (F' := G × H) (fun b (r : R b) ↦ mk (φ b r) (ψ b r)) x :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : Kᵐᵒᵖ ↦ op (ρ.prod χ (unop a)))
    (fun _ _ a ↦ by
      induction a using MulOpposite.rec'
      simp only [hφ, hψ, unop_op, MonoidHom.prod_apply, op_smul_mk]) (op k) x

end TauCeti.PrincipalBundle.FiberProd
