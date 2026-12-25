/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Representation
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.OfGL
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight representations of the infinite unitary group

A weight $`(\kappa, e)` of $`U(n)` at the infinite places of a CM field $`E` lists, at each infinite
place $`\tau`, the number $`\kappa_{\tau}(h)` of columns of height $`h` and the power $`e_{\tau}` of
the determinant. Its highest weight at $`\tau` is
$`\mu_{\tau,p} = e_{\tau} + \sum_{p<h<n} \kappa_{\tau}(h)`. For a CM type $`\Phi`, the
representation of weight $`(\kappa, e)` is $`z \mapsto \rho_{\kappa,e}(\operatorname{conj}(z))`: at
each infinite place $`\tau`, the component of $`z` read through the embedding $`\Phi_{\tau}`,
conjugated entrywise, acts on the rational Weyl module of highest weight $`\mu_{\tau}`.

A weight can also be given by a Young diagram and a power of the determinant at each infinite place.
Its representation is stated here on coordinates indexed by bounded semistandard tableaux, the model
with a rational Gram matrix and integral structure.

## Main definitions

* {forward}`TauCeti.columnEmbeddingWeight` applied to $`n`, $`κ`, $`e`: the highest weights
  $`\mu_{\tau,p}` of $`(\kappa, e)`.
* {forward}`TauCeti.CMType.columnWeightRep` applied to $`Φ`, $`n`, $`κ`, $`e`: the representation
  $`z \mapsto \rho_{\kappa,e}(\operatorname{conj}(z))` of $`U(n)^{\Phi}`.
* {forward}`TauCeti.CMType.schurWeightRep` applied to $`Φ`, $`n`, $`μ`, $`e`: the representation
  $`z \mapsto \rho_{\mu,e}(\operatorname{conj}(z))` for a weight given by Young diagrams, on the
  Weyl coordinate space {name}`TauCeti.DualWeylModule.WeylCoord`.

## Main results

* {forward}`TauCeti.columnEmbeddingWeight_apply_coe`: the entries of
  {forward (full := TauCeti.columnEmbeddingWeight)}`columnEmbeddingWeight` are those of
  {forward_lean (ns := TauCeti.CMType)}`columnHighestWeight`.
* {forward}`TauCeti.CMType.columnWeightRep_apply`: $`z` acts through
  {name (full := TauCeti.EmbeddingWeight.coefficientRep)}`coefficientRep`, by the entrywise
  conjugates of its components on the Weyl modules.
* {forward}`TauCeti.CMType.coords_schurWeightRep_apply`: $`z` acts on coordinates by the matrix of
  {name}`TauCeti.DualWeylModule.prodSchurRep` at the entrywise conjugates of its components.

## Provenance

{forward}`TauCeti.CMType.columnWeightRep` follows the source's New.Space.weightRep in
[grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean)
of lsernau/grh-lean at revision [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here it is stated for the standard definite space,
whose infinite unitary group is $`U(n)^{\Phi}`, and through the coefficient representation of an
embedding weight. {forward}`TauCeti.CMType.schurWeightRep` follows the same the source's
New.Space.weightRep, read in the tableau coordinates of the source's New.weylRep of
[grh/src/Lib/GLn/SchurModule/SchurMatrix.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/GLn/SchurModule/SchurMatrix.lean)
at the same revision.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The highest weights $`\mu_{\tau,p} = e_{\tau} + \sum_{p<h<n} \kappa_{\tau}(h)` of the weight
$`(\kappa, e)`, with $`\kappa_{\tau}(h)` columns of height $`h` and the $`e_{\tau}`-th power of the
determinant at each infinite place $`\tau`. -/
def columnEmbeddingWeight (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) :
    EmbeddingWeight (InfinitePlace E) n :=
  EmbeddingWeight.ofAntitone (fun τ p ↦ columnHighestWeight n (κ τ) (e τ) p) fun τ ↦
    (columnHighestWeight_antitone n (κ τ) (e τ)).comp_monotone Fin.val_strictMono.monotone

omit [NumberField E] [IsCMField E] in
/-- The entries of {name}`columnEmbeddingWeight` are those of {name}`columnHighestWeight`. -/
@[simp]
theorem columnEmbeddingWeight_apply_coe (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (τ : InfinitePlace E) (p : Fin n) :
    (columnEmbeddingWeight n κ e τ).val p = columnHighestWeight n (κ τ) (e τ) p := by
  rw [columnEmbeddingWeight, EmbeddingWeight.ofAntitone_apply_coe]

namespace CMType

/-- The representation $`\rho(z) = \rho_{\kappa,e}(\operatorname{conj}(z))` of $`U(n)^{\Phi}` of
weight $`(\kappa, e)`: at each infinite place $`\tau`, the component of $`z` read through the
embedding $`\Phi_{\tau}` of the CM type, conjugated entrywise, acts on the rational Weyl module of
highest weight {lean}`fun τ ↦ columnEmbeddingWeight n κ e τ` at $`\tau`. -/
def columnWeightRep (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n κ e).CoefficientSpace :=
  (columnEmbeddingWeight n κ e).coefficientRep.comp <| MonoidHom.pi fun τ ↦
    (GeneralLinearGroup.map (starRingEnd ℂ)).comp ((unitaryGroupOf _).subtype.comp
      (Φ.unitaryAt τ (1 : Fin n → ℤˣ)))

/-- {lean}`z` acts in {name}`columnWeightRep` through
{name (full := TauCeti.EmbeddingWeight.coefficientRep)}`coefficientRep` on the Weyl modules: at each
$`\tau`, the entrywise conjugate of the component of {lean}`z` read through $`\Phi_{\tau}` acts on
the Weyl module of highest weight {lean}`fun τ ↦ columnEmbeddingWeight n κ e τ` at $`\tau`. -/
@[simp]
theorem columnWeightRep_apply (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    Φ.columnWeightRep n κ e z = (columnEmbeddingWeight n κ e).coefficientRep
      (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)) := by
  rw [columnWeightRep, MonoidHom.comp_apply]
  exact congrArg _ (funext fun τ ↦ by
    simp only [MonoidHom.pi_apply, MonoidHom.comp_apply, Subgroup.coe_subtype])

variable [DecidableEq (InfinitePlace E)]

/-- The representation $`\rho(z) = \rho_{\mu,e}(\operatorname{conj}(z))` of $`U(n)^{\Phi}` of the
weight with the Young diagram $`\mu \tau` and the $`e \tau`-th power of the determinant at the
infinite place $`\tau`, on the coordinate space {name}`TauCeti.DualWeylModule.WeylCoord`: at each
$`\tau`, the component of $`z` read through the embedding $`\Phi_{\tau}` of the CM type, conjugated
entrywise, acts on the coordinates through {name}`TauCeti.DualWeylModule.prodSchurRep`. -/
def schurWeightRep (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
  (Representation.ofGL <| (DualWeylModule.prodSchurRep (N := fun _ ↦ n) μ e).comp <|
    MonoidHom.pi fun τ ↦ (GeneralLinearGroup.map (starRingEnd ℂ)).comp
      ((unitaryGroupOf _).subtype.comp (Φ.unitaryAt τ (1 : Fin n → ℤˣ)))).transport
    (DualWeylModule.WeylCoord.toCoords _ μ).symm

/-- {lean}`z` acts in {name}`schurWeightRep` on coordinates by the matrix of
{name}`TauCeti.DualWeylModule.prodSchurRep` at the entrywise conjugates of its components, read
through the embeddings of the CM type. -/
@[simp]
theorem coords_schurWeightRep_apply (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (ξ : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    (Φ.schurWeightRep n μ e z ξ).coords =
      (DualWeylModule.prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)).val *ᵥ
          ξ.coords := by
  simp [schurWeightRep, Representation.transport_apply, smul_mulVec]

end CMType

end TauCeti
