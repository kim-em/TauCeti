/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Reduction
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import Mathlib.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked residual lifts

Let $`A` be a local ring with residue field $`k = k_A`, let $`\rho` be a continuous representation
of $`\Gamma` on an $`A`-module $`M`, and let $`\bar{\rho}` be a continuous representation of
$`\Gamma` on a $`k`-vector space $`V`. A _marking_ is a $`k`-linear equivalence
$`\iota : k \otimes_{A} M \simeq_{k} V`, and $`\rho` is a _lift of $`\bar{\rho}` marked by $`\iota`_
($`\operatorname{IsLiftOf}(\rho, \bar{\rho}, \iota)`) when $`\iota` intertwines the raw reduction of
$`\rho` (the action of $`\rho` extended to $`k \otimes_{A} M`, as in
{name}`TauCeti.ContinuousRep.reduction`) with $`\bar{\rho}`, in the sense of Mathlib's
{name}`Representation.IsIntertwiningMap`. The marking is part of the data, and the raw reduction is
used without semisimplification.

Marked lifts compose with isomorphisms on both sides
({forward (full := TauCeti.ContinuousRep.IsLiftOf.trans_iso)}`IsLiftOf.trans_iso`,
{forward (full := TauCeti.ContinuousRep.IsLiftOf.iso_trans)}`IsLiftOf.iso_trans`), and a second
marking $`\iota` followed by $`s` marks the same lift exactly when $`s` commutes with $`\bar{\rho}`
({forward (full := TauCeti.ContinuousRep.IsLiftOf.trans_iff)}`IsLiftOf.trans_iff`). Marked lifts
extend along local homomorphisms $`A \to B`, marked through the identifications of
{name}`TauCeti.ContinuousRep.baseChangeTransIso`
({forward (full := TauCeti.ContinuousRep.IsLiftOf.baseChange)}`IsLiftOf.baseChange`). When the
reduction carries its module topology, a marked lift is the same as an isomorphism
$`\operatorname{reduction}(\rho) \cong \bar{\rho}` of continuous representations
({forward (full := TauCeti.ContinuousRep.IsLiftOf.toIso)}`IsLiftOf.toIso`,
{forward (full := TauCeti.ContinuousRep.Iso.isLiftOf)}`Iso.isLiftOf`, inverse to each other by
{forward (full := TauCeti.ContinuousRep.Iso.toIso_isLiftOf)}`Iso.toIso_isLiftOf` and
{forward (full := TauCeti.ContinuousRep.IsLiftOf.toLinearEquiv_toIso)}`IsLiftOf.toLinearEquiv_toIso`).
In frame form
({forward (full := TauCeti.ContinuousRep.isLiftOf_iff_toMatrix)}`isLiftOf_iff_toMatrix`): for a
basis $`b` of $`M`, $`\rho` is a lift of $`\bar{\rho}` marked by $`\iota` if and only if in the
basis $`\iota(1 \otimes b(i))` of $`V` the matrices of $`\bar{\rho}` are the reductions of the
matrices of $`\rho` in $`b`. Two bases of $`M` lifting the same marked residual basis differ by a
matrix reducing to $`1`: this is the case $`S = k_A` of
{name}`Module.Basis.toMatrix_map_algebraMap_eq_one` in
{module}`TauCeti.LinearAlgebra.TensorProduct.Basis`, which holds for any commutative algebra $`S`
over the coefficient ring.

## Main definitions

* {forward}`TauCeti.ContinuousRep.IsLiftOf`: $`\rho` is a lift of $`\bar{\rho}` marked by $`\iota`.
* {forward}`TauCeti.ContinuousRep.baseChangeMarking`: the marking of a scalar extension.

## Main results

* {forward}`TauCeti.ContinuousRep.isLiftOf_iff_tmul`: the lift condition on pure tensors
  $`1 \otimes m`.
* {forward}`TauCeti.ContinuousRep.IsLiftOf.trans_iff`: two markings of the same lift differ by an
  automorphism of $`V` commuting with $`\bar{\rho}`, and every such automorphism gives a second
  marking.
* {forward}`TauCeti.ContinuousRep.IsLiftOf.baseChange`: scalar extension along a local homomorphism.
* {forward}`TauCeti.ContinuousRep.IsLiftOf.res`: restriction along a continuous monoid homomorphism.
* {forward}`TauCeti.ContinuousRep.IsLiftOf.toIso`, {forward}`TauCeti.ContinuousRep.Iso.isLiftOf`:
  marked lifts are isomorphisms between the reduction and $`\bar{\rho}`.
* {forward}`TauCeti.ContinuousRep.isLiftOf_iff_toMatrix`: the frame description.

## References

* K. Ribet, _Galois representations attached to eigenforms with Nebentypus_, §2.
* H. Darmon, F. Diamond and R. Taylor, _Fermat's Last Theorem_, §2.1.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ A M M' V W : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [IsLocalRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [AddCommGroup M'] [Module A M'] [TopologicalSpace M']
  [AddCommGroup V] [Module (ResidueField A) V] [TopologicalSpace V]
  [AddCommGroup W] [Module (ResidueField A) W] [TopologicalSpace W]

/-- *Marked residual lift.* The continuous representation {lean}`ρ` over the local ring {lean}`A` is
a lift of the continuous representation {lean}`ρbar` over the residue field $`k_A`, marked by the
$`k_A`-linear equivalence $`\iota : k_A \otimes_{A} M \simeq V`, when {lean}`ι` intertwines the raw
reduction of {lean}`ρ`, the action $`g \mapsto k_A \otimes \rho g` on $`k_A \otimes_{A} M`, with
{lean}`ρbar`. -/
abbrev IsLiftOf (ρ : ContinuousRep Γ A M) (ρbar : ContinuousRep Γ (ResidueField A) V)
    (ι : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] V) : Prop :=
  (ρ.toRepresentation.baseChange (ResidueField A)).IsIntertwiningMap ρbar.toRepresentation
    ι.toLinearMap

variable {ρ : ContinuousRep Γ A M} {ρ' : ContinuousRep Γ A M'}
  {ρbar : ContinuousRep Γ (ResidueField A) V} {σbar : ContinuousRep Γ (ResidueField A) W}
  {ι : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] V}

/-- *The lift condition on pure tensors*: {lean}`ρ` is a lift of {lean}`ρbar` marked by {lean}`ι`
exactly when {lean}`∀ (g : Γ) (m : M), ι (1 ⊗ₜ ρ g m) = ρbar g (ι (1 ⊗ₜ m))` for all $`g` and $`m`.
-/
theorem isLiftOf_iff_tmul :
    IsLiftOf ρ ρbar ι ↔ ∀ (g : Γ) (m : M), ι (1 ⊗ₜ ρ g m) = ρbar g (ι (1 ⊗ₜ m)) := by
  refine ⟨fun h g m ↦ by simpa using h.isIntertwining g (1 ⊗ₜ m), fun h ↦ ⟨fun g x ↦ ?_⟩⟩
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (Γ) in
/-- The trivial representation on {lean}`M` is a lift of the trivial representation on {lean}`V`,
for every marking. -/
theorem isLiftOf_trivial (ι : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] V) :
    IsLiftOf (trivial Γ A M) (trivial Γ (ResidueField A) V) ι :=
  isLiftOf_iff_tmul.2 fun _ _ ↦ by simp

/-- *Restriction of a marked lift*: if {lean}`ρ` lifts {lean}`ρbar` with the marking {lean}`ι`, then
$`\operatorname{Res}_{\varphi} \rho` lifts $`\operatorname{Res}_{\varphi} \bar{\rho}` with the same
marking, for every continuous monoid homomorphism {lean}`φ`. -/
theorem IsLiftOf.res {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] (h : IsLiftOf ρ ρbar ι)
    (φ : Γ' →ₜ* Γ) : IsLiftOf (ρ.res φ) (ρbar.res φ) ι :=
  isLiftOf_iff_tmul.2 fun g m ↦ by simpa using isLiftOf_iff_tmul.1 h (φ g) m

/-- *Changing the marking of a lift.* If {lean}`ρ` lifts {lean}`ρbar` with the marking {lean}`ι`,
then {lean}`ι` followed by an automorphism {lean}`s` of {lean}`V` marks the same lift exactly when
{lean}`s` commutes with every $`\bar{\rho}(g)`. -/
theorem IsLiftOf.trans_iff (h : IsLiftOf ρ ρbar ι) {s : V ≃ₗ[ResidueField A] V} :
    IsLiftOf ρ ρbar (ι.trans s) ↔
      ρbar.toRepresentation.IsIntertwiningMap ρbar.toRepresentation s.toLinearMap := by
  have h' := h.isIntertwining
  simp only [Representation.baseChange_apply, coe_toRepresentation,
      LinearEquiv.coe_toLinearMap] at h'
  refine ⟨fun hs ↦ ⟨fun g v ↦ ?_⟩, fun hs ↦ ⟨fun g x ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ι.surjective v
    simpa [h'] using hs.isIntertwining g x
  · simpa [h'] using hs.isIntertwining g (ι x)

/-- *Composition with an isomorphism of residual representations.* -/
theorem IsLiftOf.trans_iso (h : IsLiftOf ρ ρbar ι) (e : Iso ρbar σbar) :
    IsLiftOf ρ σbar (ι.trans e.toContinuousLinearEquiv.toLinearEquiv) :=
  ⟨fun g x ↦ by simpa [e.isIntertwining] using congrArg e (h.isIntertwining g x)⟩

/-- *Composition with an isomorphism of lifts*: if $`e : \rho' \cong \rho` and {lean}`ρ` is a lift
of {lean}`ρbar` marked by {lean}`ι`, then {lean}`ρ'` is a lift of {lean}`ρbar` marked by
$`k_A \otimes e` followed by {lean}`ι`. -/
theorem IsLiftOf.iso_trans (e : Iso ρ' ρ) (h : IsLiftOf ρ ρbar ι) :
    IsLiftOf ρ' ρbar
      ((e.toContinuousLinearEquiv.toLinearEquiv.baseChange A (ResidueField A) M' M).trans ι) := by
  refine isLiftOf_iff_tmul.2 fun g m ↦ ?_
  simpa [e.isIntertwining] using isLiftOf_iff_tmul.1 h g (e m)

section Topology

variable [TopologicalSpace A] [IsModuleTopology A M] [Module.Finite A M]
  [TopologicalSpace (ResidueField A)] [IsTopologicalRing (ResidueField A)]
  [ContinuousSMul A (ResidueField A)] [TopologicalSpace (ResidueField A ⊗[A] M)]
  [IsModuleTopology (ResidueField A) (ResidueField A ⊗[A] M)] [IsModuleTopology (ResidueField A) V]

/-- A lift of {lean}`ρbar` marked by {lean}`ι` gives the isomorphism {lean}`ι` :
{lean}`Iso ρ.reduction ρbar` of continuous representations. -/
noncomputable def IsLiftOf.toIso (h : IsLiftOf ρ ρbar ι) : Iso ρ.reduction ρbar :=
  .ofEquiv (.mk ι fun g ↦ LinearMap.ext fun x ↦ by
    simpa [baseChange_apply] using h.isIntertwining g x)

@[simp]
theorem IsLiftOf.toIso_apply (h : IsLiftOf ρ ρbar ι) (x : ResidueField A ⊗[A] M) :
    h.toIso x = ι x := by
  simp [IsLiftOf.toIso]

/-- The marking underlying the isomorphism of a marked lift is the marking itself. -/
@[simp]
theorem IsLiftOf.toLinearEquiv_toIso (h : IsLiftOf ρ ρbar ι) :
    h.toIso.toContinuousLinearEquiv.toLinearEquiv = ι :=
  LinearEquiv.ext h.toIso_apply

omit [IsModuleTopology (ResidueField A) V] in
/-- An isomorphism {lean}`e` : {lean}`Iso ρ.reduction ρbar` makes {lean}`ρ` a lift of {lean}`ρbar`
marked by {lean}`e`. -/
theorem Iso.isLiftOf (e : Iso ρ.reduction ρbar) :
    IsLiftOf ρ ρbar e.toContinuousLinearEquiv.toLinearEquiv :=
  ⟨fun g x ↦ by simpa [baseChange_apply] using e.isIntertwining g x⟩

/-- The isomorphism of the marked lift given by {lean}`e` : {lean}`Iso ρ.reduction ρbar` is
{lean}`e` itself. -/
@[simp]
theorem Iso.toIso_isLiftOf (e : Iso ρ.reduction ρbar) : e.isLiftOf.toIso = e :=
  Iso.ext e.isLiftOf.toIso_apply

end Topology

section ScalarExtension

open TensorProduct

variable (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- *The marking of a scalar extension.* For a local homomorphism $`A \to B` with residue fields
$`k_A \to k_B`, a marking $`\iota : k_A \otimes_{A} M \simeq V` induces the marking
$`k_B \otimes_{B} (B \otimes_{A} M) \simeq k_B \otimes_{A} M \simeq k_B \otimes_{k_A} (k_A \otimes_{A} M) \simeq k_B \otimes_{k_A} V`;
the first two steps are the identifications of {name}`TauCeti.ContinuousRep.baseChangeTransIso`. -/
noncomputable def baseChangeMarking (ι : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] V) :
    ResidueField B ⊗[B] (B ⊗[A] M) ≃ₗ[ResidueField B] ResidueField B ⊗[ResidueField A] V :=
  (AlgebraTensorModule.cancelBaseChange A B (ResidueField B) (ResidueField B) M).trans <|
    (AlgebraTensorModule.cancelBaseChange A (ResidueField A) (ResidueField B) (ResidueField B)
      M).symm.trans <|
    LinearEquiv.baseChange (ResidueField A) (ResidueField B) _ _ ι

omit [TopologicalSpace M] [TopologicalSpace V] in
@[simp]
theorem baseChangeMarking_tmul (ι : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] V)
    (c : ResidueField B) (b : B) (m : M) :
    baseChangeMarking B ι (c ⊗ₜ (b ⊗ₜ m)) = (b • c) ⊗ₜ ι (1 ⊗ₜ m) := by
  simp [baseChangeMarking]

/-- *Scalar extension of a marked lift.* If {lean}`ρ` is a lift of {lean}`ρbar` marked by {lean}`ι`,
then for a local homomorphism $`A \to B` the extension $`B \otimes_{A} \rho` is a lift of
$`k_B \otimes_{k_A} \bar{\rho}`, marked by {lean}`baseChangeMarking B ι`. -/
theorem IsLiftOf.baseChange [TopologicalSpace A] [IsModuleTopology A M] [Module.Finite A M]
    [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousSMul A B]
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
    [TopologicalSpace (ResidueField A)] [TopologicalSpace (ResidueField B)]
    [IsTopologicalSemiring (ResidueField B)] [ContinuousSMul (ResidueField A) (ResidueField B)]
    [IsModuleTopology (ResidueField A) V] [Module.Finite (ResidueField A) V]
    [TopologicalSpace (ResidueField B ⊗[ResidueField A] V)]
    [IsModuleTopology (ResidueField B) (ResidueField B ⊗[ResidueField A] V)]
    (h : IsLiftOf ρ ρbar ι) :
    IsLiftOf (ρ.baseChange B) (ρbar.baseChange (ResidueField B)) (baseChangeMarking B ι) := by
  refine isLiftOf_iff_tmul.2 fun g x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m => simp [baseChange_apply, isLiftOf_iff_tmul.1 h]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

end ScalarExtension

section Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *Frame description of a marked lift.* For a basis {lean}`b` of {lean}`M`, {lean}`ρ` is a lift of
{lean}`ρbar` marked by {lean}`ι` if and only if, in the basis $`\iota(1 \otimes b(i))` of {lean}`V`,
the matrix of every $`\bar{\rho}(g)` is the reduction of the matrix of $`\rho g` in {lean}`b`. -/
theorem isLiftOf_iff_toMatrix (b : Module.Basis n A M) :
    IsLiftOf ρ ρbar ι ↔ ∀ g : Γ,
      (LinearMap.toMatrix b b (ρ g)).map (residue A) =
        LinearMap.toMatrix ((Algebra.TensorProduct.basis (ResidueField A) b).map ι)
          ((Algebra.TensorProduct.basis (ResidueField A) b).map ι) (ρbar g) := by
  refine (Representation.isIntertwiningMap_iff _ _ _).trans (forall_congr' fun g ↦ ?_)
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, ← ResidueField.algebraMap_eq,
    ← LinearMap.toMatrix_baseChange, (LinearMap.toMatrix _ _).injective.eq_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp [LinearEquiv.eq_symm_apply]

end Frame

end TauCeti.ContinuousRep
