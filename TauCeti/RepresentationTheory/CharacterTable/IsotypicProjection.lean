/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.Unitary
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive central idempotents act as the isotypic projections

Let $`G` be a finite group, $`k` an algebraically closed field in which $`|G|` is invertible, and
$`\rho` an irreducible representation of $`G` over $`k` with character $`\chi`. The primitive
central idempotent $`e_{\rho} = (\chi(1)/|G|) \sum_g \chi(g^{-1}) g` of
{module}`TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent` acts as the identity on
$`\rho` and as zero on every irreducible representation not isomorphic to $`\rho`. This file reads
that off on an arbitrary representation $`\sigma` of $`G`: the operator $`\sigma(e_{\rho})` is a
projection whose range is the $`\rho`-isotypic component of $`\sigma`, the sum of the
subrepresentations isomorphic to $`\rho`. No finiteness is asked of $`\sigma`: Maschke's theorem
makes it the sum of its simple subrepresentations, and each of those is finite-dimensional, being
cyclic over the finite-dimensional algebra $`k[G]`.

Over $`\mathbb{C}` this projection is orthogonal as soon as $`\sigma` is unitary on an inner product
space. Inversion conjugates character values, so the coefficients of $`e_{\rho}` satisfy
$`e_{\rho}(g^{-1}) = \operatorname{conj}(e_{\rho}(g))`, and such a group-algebra element acts on a
unitary representation by a symmetric operator ({name}`Representation.isSymmetric_asAlgebraHom`). A
symmetric idempotent operator is the orthogonal projection onto its range, so the $`\rho`-isotypic
component of a unitary representation has an orthogonal projection, even in infinite dimensions, and
that projection is the explicit operator

$`\frac{\chi(1)}{|G|} \sum_g \overline{\chi(g)}\, \sigma(g)`.

## Main statements

* {forward}`Representation.primitiveCentralIdempotent_smul_of_mem`: $`e_{\rho}` acts on a simple
  submodule as the identity or as zero, according to whether it is isomorphic to $`\rho`.
* {forward}`Representation.primitiveCentralIdempotent_smul_eq_self_iff`: a vector is fixed by
  $`e_{\rho}` exactly when it lies in the $`\rho`-isotypic component.
* {forward}`Representation.range_asAlgebraHom_primitiveCentralIdempotent`: *the range of the action
  of $`e_{\rho}` is the $`\rho`-isotypic component*.
* {forward}`Representation.primitiveCentralIdempotent_coeff_inv`: over $`\mathbb{C}`, the
  coefficients of $`e_{\rho}` are conjugate-symmetric.
* {forward}`Representation.isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent`: over
  $`\mathbb{C}`, $`e_{\rho}` acts on a unitary representation by a symmetric projection.
* {forward}`Representation.hasOrthogonalProjection_isotypicComponent`: the $`\rho`-isotypic
  component of a unitary representation has an orthogonal projection.
* {forward}`Representation.asAlgebraHom_primitiveCentralIdempotent_eq_starProjection`: *$`e_{\rho}`
  acts on a unitary representation as the orthogonal projection onto its $`\rho`-isotypic
  component*, and {forward}`Representation.starProjection_isotypicComponent_apply` writes that
  projection as $`\frac{\chi(1)}{|G|} \sum_g \overline{\chi(g)}\, \sigma(g)`.

## References

See J.-P. Serre, _Linear Representations of Finite Groups_, Section 2.6, Theorem 8, or
I. M. Isaacs, _Character Theory of Finite Groups_, Theorem 2.12.

The proof of {forward}`Representation.range_asAlgebraHom_primitiveCentralIdempotent` adapts the
range argument of
{name (scope := "TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic")}`ContRepresentation.range_isotypicProjector`
in {module -checked}`TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic`: there the
isotypic projector of a compact group is a Haar integral, while here it is the action of the
group-algebra element $`e_{\rho}`, and the argument is carried out algebraically, simple submodule
by simple submodule.
-/

public section

open scoped InnerProductSpace MonoidAlgebra

open TauCeti.Representation

namespace Representation

/-! ### The range of the action of a primitive central idempotent -/

section Range

variable {k G V W : Type*} [Field k] [Group G] [Fintype G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) [ρ.IsIrreducible] (σ : Representation k G W)

open scoped Classical in
/-- *A primitive central idempotent acts on a simple $`k[G]`-submodule* of a representation as the
identity if the submodule is isomorphic to {lean}`ρ`, and as zero otherwise. No finiteness is asked
of the representation: the submodule is cyclic over $`k[G]`, hence finite-dimensional, and carries
an irreducible subrepresentation to which
{name}`TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent` applies. -/
theorem primitiveCentralIdempotent_smul_of_mem (m : Submodule k[G] σ.asModule)
    [IsSimpleModule k[G] m] {x : σ.asModule} (hx : x ∈ m) :
    primitiveCentralIdempotent ρ • x =
      if Nonempty (m ≃ₗ[k[G]] ρ.asModule) then x else 0 := by
  classical
  -- The submodule of the subrepresentation `ofSubmodule' m` is `m` itself, by `rfl`: this is the
  -- `right_inv` field of `Subrepresentation.subrepresentationSubmoduleOrderIso`.
  let τ : Subrepresentation σ := Subrepresentation.ofSubmodule' m
  have hatom : IsAtom τ := Subrepresentation.isSimpleModule_asSubmodule_iff.mp ‹_›
  have : τ.toRepresentation.IsIrreducible :=
    isIrreducible_toRepresentation_of_isAtom hatom
  let eτ : τ.toRepresentation.asModule ≃ₗ[k[G]] m := τ.asModuleEquivAsSubmodule
  have : IsSimpleModule k[G] τ.toRepresentation.asModule := IsSimpleModule.congr eτ
  -- A simple `k[G]`-module is cyclic, hence finite-dimensional over `k`.
  have : FiniteDimensional k τ.toSubmodule := by
    have := IsSimpleModule.nontrivial k[G] τ.toRepresentation.asModule
    obtain ⟨y, hy⟩ := exists_ne (0 : τ.toRepresentation.asModule)
    have : Module.Finite k τ.toRepresentation.asModule :=
      Module.Finite.of_surjective ((LinearMap.toSpanSingleton k[G] _ y).restrictScalars k)
        (IsSimpleModule.toSpanSingleton_surjective k[G] hy)
    exact Module.Finite.equiv τ.toRepresentation.asModuleEquiv
  have hiff : Nonempty (ρ.Equiv τ.toRepresentation) ↔ Nonempty (m ≃ₗ[k[G]] ρ.asModule) :=
    nonempty_equiv_iff.trans
      ⟨fun ⟨f⟩ => ⟨(f.trans eτ).symm⟩, fun ⟨f⟩ => ⟨(eτ.trans f).symm⟩⟩
  -- `ofSubmodule'` has the same carrier as `m`; Mathlib states this membership on `W` directly.
  have hxτ : σ.asModuleEquiv x ∈ τ.toSubmodule := Subrepresentation.mem_ofSubmodule'_iff.mpr hx
  apply σ.asModuleEquiv.injective
  rw [σ.asModuleEquiv_map_smul,
    ← Subrepresentation.coe_toRepresentation_asAlgebraHom_apply τ _ ⟨_, hxτ⟩,
    asAlgebraHom_primitiveCentralIdempotent, hiff]
  split_ifs
  · rw [LinearMap.id_apply]
  · rw [LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]

/-- *A vector is fixed by the primitive central idempotent exactly when it lies in the
{lean}`ρ`-isotypic component*, the sum of the simple $`k[G]`-submodules isomorphic to {lean}`ρ`. -/
theorem primitiveCentralIdempotent_smul_eq_self_iff {x : σ.asModule} :
    primitiveCentralIdempotent ρ • x = x ↔ x ∈ isotypicComponent k[G] σ.asModule ρ.asModule := by
  classical
  -- Being central, `e_ρ` acts by a `k[G]`-linear endomorphism.
  let p : σ.asModule →ₗ[k[G]] σ.asModule :=
    { toFun := (primitiveCentralIdempotent ρ • ·)
      map_add' := smul_add _
      map_smul' := fun a y => by
        rw [RingHom.id_apply, smul_smul, smul_smul,
          (Subalgebra.mem_center_iff.mp (primitiveCentralIdempotent_mem_center ρ) a)] }
  have hp (y : σ.asModule) : p y = primitiveCentralIdempotent ρ • y := rfl
  constructor
  · -- `e_ρ` maps each simple submodule into the isotypic component, hence maps everything there.
    intro hx
    have htop : ⊤ ≤ (isotypicComponent k[G] σ.asModule ρ.asModule).comap p := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top k[G] σ.asModule]
      refine sSup_le fun m (hm : IsSimpleModule k[G] m) y hy => ?_
      rw [Submodule.mem_comap, hp, primitiveCentralIdempotent_smul_of_mem ρ σ m hy]
      split_ifs with h
      · rw [← h.some.isotypicComponent_eq]
        exact m.le_isotypicComponent hy
      · exact Submodule.zero_mem _
    rw [← hx]
    exact htop Submodule.mem_top
  · -- `e_ρ` fixes each submodule isomorphic to `ρ`, hence fixes their sum.
    intro hx
    rw [isotypicComponent] at hx
    refine (sSup_le fun m (hm : Nonempty (m ≃ₗ[k[G]] ρ.asModule)) y hy => ?_ :
      _ ≤ LinearMap.eqLocus p LinearMap.id) hx
    have : IsSimpleModule k[G] m := IsSimpleModule.congr hm.some
    rw [LinearMap.mem_eqLocus, hp, LinearMap.id_apply,
      primitiveCentralIdempotent_smul_of_mem ρ σ m hy, ite_eq_left hm]

/-- *The primitive central idempotent projects onto the isotypic component.* The range of its action
on any representation {lean}`σ` is the {lean}`ρ`-isotypic component of {lean}`σ`, read as a subspace
of the carrier of {lean}`σ`. -/
theorem range_asAlgebraHom_primitiveCentralIdempotent :
    LinearMap.range (σ.asAlgebraHom (primitiveCentralIdempotent ρ)) =
      ((isotypicComponent k[G] σ.asModule ρ.asModule).restrictScalars k).comap
        σ.asModuleEquiv.symm.toLinearMap := by
  ext w
  rw [LinearMap.IsIdempotentElem.mem_range_iff
      ((isIdempotentElem_primitiveCentralIdempotent ρ).map σ.asAlgebraHom),
    Submodule.mem_comap, Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap,
    ← primitiveCentralIdempotent_smul_eq_self_iff, ← σ.asModuleEquiv.injective.eq_iff,
    σ.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]

end Range

/-! ### Orthogonality over $`\mathbb{C}` -/

section Complex

variable {G V W : Type*} [Group G] [Fintype G] [Invertible (Nat.card G : ℂ)]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
  [ρ.IsIrreducible] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : Representation ℂ G W)

omit [Invertible (Nat.card G : ℂ)] [ρ.IsIrreducible] in
/-- *The coefficients of a complex primitive central idempotent are conjugate-symmetric*: inverting
the group element conjugates the coefficient, because inversion conjugates character values
({name (scope := "TauCeti.RepresentationTheory.CharacterTable.Values")}`TauCeti.Representation.conj_char`)
and the degree $`\chi(1)` is real. -/
theorem primitiveCentralIdempotent_coeff_inv (g : G) :
    (primitiveCentralIdempotent ρ).coeff g⁻¹ = star ((primitiveCentralIdempotent ρ).coeff g) := by
  simp

/-- *Over $`\mathbb{C}`, a primitive central idempotent acts on a unitary representation by a
symmetric projection*, that is, by an orthogonal projection. -/
theorem isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent
    (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ) :
    (σ.asAlgebraHom (primitiveCentralIdempotent ρ)).IsSymmetricProjection :=
  σ.isSymmetricProjection_asAlgebraHom hσ (primitiveCentralIdempotent_coeff_inv ρ)
    (isIdempotentElem_primitiveCentralIdempotent ρ)

omit [Fintype G] in
/-- *The isotypic component of a unitary representation has an orthogonal projection*, namely
the action of the primitive central idempotent. No finiteness or completeness is asked of the
carrier of {lean}`σ`; in finite dimensions this instance is also found automatically. -/
theorem hasOrthogonalProjection_isotypicComponent [Finite G]
    (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ) :
    (((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
      σ.asModuleEquiv.symm.toLinearMap).HasOrthogonalProjection := by
  have := Fintype.ofFinite G
  rw [← range_asAlgebraHom_primitiveCentralIdempotent]
  exact (isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent ρ σ hσ)
    |>.hasOrthogonalProjection_range

variable [(((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
  σ.asModuleEquiv.symm.toLinearMap).HasOrthogonalProjection]

/-- *A primitive central idempotent acts on a unitary representation as the orthogonal projection
onto the isotypic component*: $`\sigma(e_{\rho})` is the orthogonal projection of the carrier of
{lean}`σ` onto its {lean}`ρ`-isotypic component. That projection exists by
{name}`hasOrthogonalProjection_isotypicComponent`. -/
theorem asAlgebraHom_primitiveCentralIdempotent_eq_starProjection
    (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ) :
    σ.asAlgebraHom (primitiveCentralIdempotent ρ) =
      (((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
        σ.asModuleEquiv.symm.toLinearMap).starProjection.toLinearMap := by
  have h := isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent ρ σ hσ
  rw [LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range,
    range_asAlgebraHom_primitiveCentralIdempotent] at h
  obtain ⟨_, h⟩ := h
  exact h

/-- *The orthogonal projection onto an isotypic component, explicitly.* In a unitary representation
{lean}`σ`, the orthogonal projection onto the {lean}`ρ`-isotypic component is
$`w \mapsto \sum_g \frac{\chi(1)}{|G|} \overline{\chi(g)}\, \sigma(g)(w)`, where $`\chi` is the
character of {lean}`ρ`. -/
theorem starProjection_isotypicComponent_apply (hσ : ∀ g v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (w : W) :
    (((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
        σ.asModuleEquiv.symm.toLinearMap).starProjection w =
      ∑ g, ((Nat.card G : ℂ)⁻¹ * ρ.character 1 * starRingEnd ℂ (ρ.character g)) • σ g w := by
  rw [← ContinuousLinearMap.coe_coe,
    ← asAlgebraHom_primitiveCentralIdempotent_eq_starProjection ρ σ hσ, σ.asAlgebraHom_eq_sum]
  simp

end Complex

end Representation
