/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RepresentationTheory.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois descent of a field along a semilinear action

Let $`L / k` be a Galois extension, possibly of infinite degree, and let $`F` be a field containing
$`L`. A _semilinear action_ of $`\operatorname{Gal}(L/k)` on $`F` is a group homomorphism $`\rho`
from $`\operatorname{Gal}(L/k)` to the group of $`k`-algebra automorphisms of $`F` such that each
$`\rho \sigma` restricts to $`\sigma` on $`L`:

$`\rho \sigma (a \cdot x) = \sigma a \cdot \rho \sigma x`   for $`a \in L` and $`x \in F`.

This is the form a Weil descent datum takes once the conjugates of $`F` along
$`\sigma \in \operatorname{Gal}(L/k)` are all realised on the field $`F` itself: an isomorphism from
the conjugate of $`F` along $`\sigma` to $`F` is a field automorphism of $`F` acting on $`L` as
$`\sigma`, and the cocycle condition on a family of such isomorphisms says that
$`\sigma \mapsto \rho \sigma` is a group homomorphism.

Equip $`\operatorname{Gal}(L/k)` with its Krull topology. When every element of $`F` has an open
stabilizer under $`\rho` (which is automatic via {name}`isOpen_discrete` when $`L / k` is finite),
the fixed field $`F_0 = F^{\rho}` of the action is a $`k`-form of $`F`: extending its scalars back
to $`L` recovers $`F`,

$`L \otimes_k F_0 \simeq_{L} F`,   $`a \otimes x \mapsto a \cdot x`

({forward}`TauCeti.GaloisDescent.fixedFieldBaseChangeEquiv`). Surjectivity says that $`F` is spanned
over $`L` by $`F_0`, which is equivalent to openness of stabilizers by Speiser's theorem
({forward}`TauCeti.GaloisDescent.span_fixedField_eq_top_iff_forall_isOpen`), and injectivity says
that $`F_0` and $`L` are linearly disjoint over $`k`; both come from the Galois descent theorems for
discrete semilinear representations in
{module}`TauCeti.RepresentationTheory.GaloisDescent.Discrete`. No finiteness of $`F` over $`L` is
needed, so the result applies to function fields, where $`F` has transcendence degree one over $`L`.

Conversely, a $`k`-form $`E` of $`F`, an intermediate field for which
$`a \otimes x \mapsto a \cdot x` is a bijection $`L \otimes_{k} E \to F`, carries the semilinear
action {forward}`TauCeti.GaloisDescent.baseChangeAction` of $`\operatorname{Gal}(L/k)` on its first
factor, with open stabilizers ({forward}`TauCeti.GaloisDescent.isOpen_baseChangeAction`), and this
is the only semilinear action fixing $`E` pointwise
({forward}`TauCeti.GaloisDescent.eq_baseChangeAction`). Its fixed field is $`E` for any Galois
extension $`L / k` ({forward}`TauCeti.GaloisDescent.fixedField_baseChangeAction`), and the action
attached to the fixed field of a discrete semilinear action $`\rho` is $`\rho`
({forward}`TauCeti.GaloisDescent.baseChangeAction_fixedField`). So discrete semilinear actions of
$`\operatorname{Gal}(L/k)` on $`F` and $`k`-forms of $`F` determine each other.

If $`L` is relatively algebraically closed in $`F`, then $`k` is relatively algebraically closed in
$`F_0` ({forward}`TauCeti.GaloisDescent.isIntegrallyClosedIn_fixedField`), for any Galois extension
$`L / k`, finite or not: an element of $`F_0` algebraic over $`k` is algebraic over $`L`, hence lies
in $`L`, and being fixed by every $`\sigma` it lies in $`k`. For function fields this says that the
exact constant field descends.

## Main definitions

* {forward}`TauCeti.GaloisDescent.openStabilizerSubfield`: the intermediate field over $`L` of
  elements of $`F` with open stabilizer in $`\operatorname{Gal}(L/k)`.
* {forward}`TauCeti.GaloisDescent.fixedFieldBaseChangeEquiv`: the isomorphism
  $`L \otimes_k F_0 \simeq_{L} F` for a semilinear action with open stabilizers.
* {forward}`TauCeti.GaloisDescent.baseChangeAction`: the semilinear action of
  $`\operatorname{Gal}(L/k)` attached to a $`k`-form of $`F`.

## Main results

* {forward}`TauCeti.GaloisDescent.span_fixedField_eq_top_of_isOpen`,
  {forward}`TauCeti.GaloisDescent.span_fixedField_eq_top_iff_forall_isOpen`, and
  {forward}`TauCeti.GaloisDescent.span_fixedField_eq_top`: $`F` is spanned over $`L` by the fixed
  field iff all stabilizers are open (in particular whenever $`\operatorname{Aut}_k(L)` is finite).
* {forward}`TauCeti.GaloisDescent.isOpen_of_adjoin_eq_top`: openness of stabilizers propagates from
  field generators over $`L` to all of $`F`.
* {forward}`TauCeti.GaloisDescent.liftEquiv_fixedField_bijective`: the multiplication map
  $`L \otimes_{k} F_0 \to F` is bijective when stabilizers are open.
* {forward}`TauCeti.GaloisDescent.isOpen_baseChangeAction`,
  {forward}`TauCeti.GaloisDescent.fixedField_baseChangeAction`, and
  {forward}`TauCeti.GaloisDescent.baseChangeAction_fixedField`: discrete semilinear actions and
  $`k`-forms correspond.
* {forward}`TauCeti.GaloisDescent.isIntegrallyClosedIn_fixedField`: relative algebraic closure
  descends.

## References

* A. Speiser, _Zahlentheoretische Sätze aus der Gruppentheorie_, Mathematische Zeitschrift 5
  (1919), 1–6.
* B. Köck, _Belyi's theorem revisited_, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  (1.9) Theorem and (1.10) Lemma.
* J.-M. Couveignes, _Calcul et rationalité de fonctions de Belyi en genre 0_, Annales de
  l'Institut Fourier 44 (1994), Théorème 3 (critère de Weil).
* J. S. Milne, _Algebraic Groups_ (2017), Appendix A.64 (Galois descent).
-/

public section

open IntermediateField

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L F : Type*} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]

/-- The {lean}`k`-linear representation of $`\operatorname{Gal}(L/k)` on {lean}`F` underlying a
semilinear action. -/
private noncomputable def toRepresentation (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)) :
    Representation k (L ≃ₐ[k] L) F :=
  (AlgEquiv.toLinearMapHom k F).comp ρ

@[simp]
private theorem toRepresentation_apply (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F))
    (σ : L ≃ₐ[k] L) (x : F) :
    toRepresentation ρ σ x = ρ σ x :=
  rfl

private theorem mem_invariants_toRepresentation_iff {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)} {x : F} :
    x ∈ (toRepresentation ρ).invariants ↔ x ∈ fixedField ρ.range := by
  simp [Representation.mem_invariants, mem_fixedField_iff]

private theorem invariants_toRepresentation_eq_fixedField (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)) :
    ((toRepresentation ρ).invariants : Set F) = fixedField ρ.range :=
  Set.ext fun _ ↦ mem_invariants_toRepresentation_iff

private theorem mem_stabilizer_toRepresentation {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    {x : F} {σ : L ≃ₐ[k] L} :
    σ ∈ (toRepresentation ρ).stabilizer x ↔ ρ σ x = x := by
  rw [Representation.mem_stabilizer, toRepresentation_apply]

private theorem coe_stabilizer_toRepresentation (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)) (x : F) :
    ((toRepresentation ρ).stabilizer x : Set (L ≃ₐ[k] L)) = {σ : L ≃ₐ[k] L | ρ σ x = x} := by
  simp_rw [(toRepresentation ρ).coe_stabilizer, toRepresentation_apply]

private theorem isSmooth_toRepresentation_iff (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)) :
    (toRepresentation ρ).IsSmooth ↔ ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} := by
  simp_rw [Representation.isSmooth_iff, coe_stabilizer_toRepresentation]

/-- If every automorphism in an open subgroup {lean}`H` fixes {lean}`z` under {lean}`ρ`, then the
stabilizer of {lean}`z` is open. -/
private theorem isOpen_stabilizer_of_forall_eq {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    {H : Subgroup (L ≃ₐ[k] L)} (hH : IsOpen (H : Set (L ≃ₐ[k] L))) {z : F}
    (hz : ∀ σ ∈ H, ρ σ z = z) :
    IsOpen {σ : L ≃ₐ[k] L | ρ σ z = z} := by
  rw [← coe_stabilizer_toRepresentation]
  exact Subgroup.isOpen_mono (H₂ := (toRepresentation ρ).stabilizer z)
    (fun σ hσ ↦ mem_stabilizer_toRepresentation.mpr (hz σ hσ)) hH

/-- If $`\rho \sigma z = z` whenever $`\rho \sigma x = x` and $`\rho \sigma y = y`, and {lean}`x`
and {lean}`y` have open stabilizers, then so does {lean}`z`. -/
private theorem isOpen_stabilizer_of_inter {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)} {x y z : F}
    (hx : IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) (hy : IsOpen {σ : L ≃ₐ[k] L | ρ σ y = y})
    (hz : ∀ σ, ρ σ x = x → ρ σ y = y → ρ σ z = z) :
    IsOpen {σ : L ≃ₐ[k] L | ρ σ z = z} := by
  refine isOpen_stabilizer_of_forall_eq
    (H := (toRepresentation ρ).stabilizer x ⊓ (toRepresentation ρ).stabilizer y) ?_
    fun σ hσ ↦ ?_
  · rw [Subgroup.coe_inf, coe_stabilizer_toRepresentation, coe_stabilizer_toRepresentation]
    exact hx.inter hy
  · obtain ⟨hσx, hσy⟩ := Subgroup.mem_inf.mp hσ
    exact hz σ (mem_stabilizer_toRepresentation.mp hσx)
      (mem_stabilizer_toRepresentation.mp hσy)

variable [Algebra L F]

/-- A semilinear automorphism multiplies a scalar multiple by the conjugate scalar. -/
private theorem apply_smul {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) (σ : L ≃ₐ[k] L) (a : L)
    (x : F) : ρ σ (a • x) = σ a • ρ σ x := by
  rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def]

private theorem toRepresentation_apply_smul {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) (σ : L ≃ₐ[k] L) (a : L)
    (x : F) : toRepresentation ρ σ (a • x) = σ a • toRepresentation ρ σ x := by
  simp_rw [toRepresentation_apply, apply_smul hρ]

/-- *The fixed field spans.* For a semilinear action {lean}`ρ` of the automorphism group of $`L / k`
on {lean}`F`, every element of {lean}`F` is an {lean}`L`-linear combination of elements fixed by the
action. Only finiteness of the automorphism group of $`L / k` is used. -/
theorem span_fixedField_eq_top [Finite (L ≃ₐ[k] L)] {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) :
    Submodule.span L (fixedField ρ.range : Set F) = ⊤ := by
  rw [← invariants_toRepresentation_eq_fixedField]
  exact span_invariants_eq_top fun σ a x ↦ by
    rw [AlgEquiv.smul_def, toRepresentation_apply_smul hρ]

/-- Over an algebraic extension $`L / k`, if {lean}`F` is spanned over {lean}`L` by the fixed field
of a semilinear action {lean}`ρ`, then every element of {lean}`F` has an open stabilizer in
$`\operatorname{Gal}(L/k)`. -/
theorem isOpen_of_span_fixedField_eq_top [Algebra.IsIntegral k L]
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hspan : Submodule.span L (fixedField ρ.range : Set F) = ⊤) (x : F) :
    IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} := by
  rw [← invariants_toRepresentation_eq_fixedField] at hspan
  exact (isSmooth_toRepresentation_iff ρ).mp
    (isSmooth_of_span_invariants_eq_top (toRepresentation_apply_smul hρ) hspan) x

/-- The intermediate field over {lean}`L` of elements of {lean}`F` whose stabilizer in
$`\operatorname{Gal}(L/k)` is open for the Krull topology under a semilinear action {lean}`ρ`. -/
def openStabilizerSubfield [Algebra.IsIntegral k L]
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) :
    IntermediateField L F :=
  have hmem (x : F) :
      x ∈ openStabilizerSubmodule (toRepresentation_apply_smul hρ) ↔
        IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} := by
    rw [mem_openStabilizerSubmodule, Representation.mem_smoothVectors_iff,
      coe_stabilizer_toRepresentation]
  have h1 : IsOpen {σ : L ≃ₐ[k] L | ρ σ 1 = 1} :=
    isOpen_stabilizer_of_forall_eq (H := ⊤) isOpen_univ fun σ _ ↦ map_one (ρ σ)
  { carrier := {x : F | IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}}
    zero_mem' := (hmem 0).mp (zero_mem _)
    add_mem' {x y} hx hy := (hmem (x + y)).mp (add_mem ((hmem x).mpr hx) ((hmem y).mpr hy))
    one_mem' := h1
    mul_mem' {x y} hx hy := isOpen_stabilizer_of_inter hx hy fun σ hσx hσy ↦ by
      rw [map_mul, hσx, hσy]
    inv_mem' {x} hx := isOpen_stabilizer_of_inter hx hx fun σ hσ _ ↦ by
      rw [map_inv₀, hσ]
    algebraMap_mem' c := Algebra.algebraMap_eq_smul_one (A := F) c ▸
      (hmem (c • 1)).mp (Submodule.smul_mem _ c ((hmem 1).mpr h1)) }

/-- Membership in {lean}`openStabilizerSubfield hρ` is openness of the stabilizer in
$`\operatorname{Gal}(L/k)`. -/
@[simp]
theorem mem_openStabilizerSubfield [Algebra.IsIntegral k L]
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) (x : F) :
    x ∈ openStabilizerSubfield hρ ↔ IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} :=
  Iff.rfl

/-- Over an algebraic extension $`L / k`, if {lean}`F` is generated as a field over {lean}`L` by
elements with open stabilizer under a semilinear action {lean}`ρ`, then every element of {lean}`F`
has an open stabilizer in $`\operatorname{Gal}(L/k)`. -/
theorem isOpen_of_adjoin_eq_top [Algebra.IsIntegral k L]
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    {S : Set F} (hS : ∀ x ∈ S, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x})
    (hadj : adjoin L S = ⊤) (x : F) :
    IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} :=
  (mem_openStabilizerSubfield hρ x).mp
    ((adjoin_le_iff.mpr fun y hy ↦ (mem_openStabilizerSubfield hρ y).mpr (hS y hy))
      (hadj ▸ mem_top))

variable [IsScalarTower k L F]

/-- *The fixed field of a discrete semilinear action spans.* For an arbitrary Galois extension
$`L / k`, if every element of {lean}`F` has an open stabilizer in $`\operatorname{Gal}(L/k)` under a
semilinear action {lean}`ρ`, then {lean}`F` is spanned over {lean}`L` by {lean}`fixedField ρ.range`.
-/
theorem span_fixedField_eq_top_of_isOpen [IsGalois k L] {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) :
    Submodule.span L (fixedField ρ.range : Set F) = ⊤ := by
  rw [← invariants_toRepresentation_eq_fixedField]
  have := (isSmooth_toRepresentation_iff ρ).mpr hopen
  exact span_invariants_eq_top_of_isSmooth (toRepresentation_apply_smul hρ)

/-- For a Galois extension $`L / k` and a semilinear action {lean}`ρ` of $`\operatorname{Gal}(L/k)`
on {lean}`F`, the fixed field {lean}`fixedField ρ.range` spans {lean}`F` over {lean}`L` if and only
if every element of {lean}`F` has an open stabilizer in $`\operatorname{Gal}(L/k)`. -/
theorem span_fixedField_eq_top_iff_forall_isOpen [IsGalois k L]
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a)) :
    Submodule.span L (fixedField ρ.range : Set F) = ⊤ ↔
      ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x} :=
  ⟨isOpen_of_span_fixedField_eq_top hρ, span_fixedField_eq_top_of_isOpen hρ⟩

/-- *The exact constant field descends.* If {lean}`L` is relatively algebraically closed in
{lean}`F`, then {lean}`k` is relatively algebraically closed in the fixed field of a semilinear
action of $`\operatorname{Gal}(L/k)` on {lean}`F`. The extension $`L / k` may be infinite. -/
theorem isIntegrallyClosedIn_fixedField [IsGalois k L] {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hL : IsIntegrallyClosedIn L F) : IsIntegrallyClosedIn k (fixedField ρ.range) := by
  refine (isIntegrallyClosedIn_iff).mpr ⟨(algebraMap k _).injective, fun {x} hx ↦ ?_⟩
  -- An element of `F^ρ` integral over `k` is integral over `L`, hence comes from `L`.
  obtain ⟨a, ha⟩ := hL.isIntegral_iff.mp
    ((hx.map (fixedField ρ.range).val).tower_top (A := L))
  -- That element of `L` is fixed by `Gal(L/k)`, hence lies in `k`.
  have hfix : ∀ σ : L ≃ₐ[k] L, σ a = a := fun σ ↦ (algebraMap L F).injective <| by
    rw [← hρ, ha]
    exact (mem_fixedField_iff _ _).mp x.property (ρ σ) ⟨σ, rfl⟩
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed a).mpr hfix)
  exact ⟨c, Subtype.ext <| by simpa [← IsScalarTower.algebraMap_apply] using ha⟩

section FixedField

variable [IsGalois k L]

/-- *Discrete Galois descent of a field.* For an arbitrary Galois extension $`L / k` and a
semilinear action {lean}`ρ` of $`\operatorname{Gal}(L/k)` on {lean}`F` whose stabilizers are open
(automatic via {name}`isOpen_discrete` when $`L / k` is finite), the multiplication map
$`L \otimes_{k} F^{\rho} \to F`, $`a \otimes x \mapsto a \cdot x`, is bijective. -/
theorem liftEquiv_fixedField_bijective {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) :
    Function.Bijective
      (AlgHom.liftEquiv k L (fixedField ρ.range) F (fixedField ρ.range).val) := by
  let e : (toRepresentation ρ).invariants ≃ₗ[k] fixedField ρ.range :=
    { Equiv.subtypeEquivRight fun _ ↦ mem_invariants_toRepresentation_iff with
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hval : (fixedField ρ.range).val.toLinearMap.comp e.toLinearMap =
      (toRepresentation ρ).invariants.subtype := by
    ext x
    simp [e]
  have hcomp := congrArg (LinearMap.liftBaseChange L) hval
  rw [LinearMap.liftBaseChange_comp, ← AlgHom.liftEquiv_toLinearMap,
    ← LinearEquiv.coe_baseChange] at hcomp
  refine (Function.Bijective.of_comp_iff _ (e.baseChange k L _ _).bijective).mp ?_
  have := (isSmooth_toRepresentation_iff ρ).mpr hopen
  have hbij := liftBaseChange_invariants_bijective (toRepresentation_apply_smul hρ)
  simpa only [← AlgHom.coe_toLinearMap, ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp,
    hcomp] using hbij

/-- *Discrete Galois descent of a field.* A semilinear action {lean}`ρ` of
$`\operatorname{Gal}(L/k)` on {lean}`F` with open stabilizers exhibits its fixed field as a
{lean}`k`-form of {lean}`F`: extending scalars from {lean}`k` to {lean}`L` recovers {lean}`F`, by
$`a \otimes x \mapsto a \cdot x`. -/
noncomputable def fixedFieldBaseChangeEquiv {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) :
    L ⊗[k] fixedField ρ.range ≃ₐ[L] F :=
  AlgEquiv.ofBijective _ (liftEquiv_fixedField_bijective hρ hopen)

/-- {name}`TauCeti.GaloisDescent.fixedFieldBaseChangeEquiv` sends $`a \otimes x` to $`a \cdot x`. -/
@[simp]
theorem fixedFieldBaseChangeEquiv_tmul {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) (a : L)
    (x : fixedField ρ.range) :
    fixedFieldBaseChangeEquiv hρ hopen (a ⊗ₜ x) = a • (x : F) := by
  simp [fixedFieldBaseChangeEquiv]

/-- The inverse of {name}`TauCeti.GaloisDescent.fixedFieldBaseChangeEquiv` sends an element of the
fixed field to its pure tensor with $`1`. -/
@[simp]
theorem fixedFieldBaseChangeEquiv_symm_apply_coe {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) (x : fixedField ρ.range) :
    (fixedFieldBaseChangeEquiv hρ hopen).symm (x : F) = 1 ⊗ₜ x :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

end FixedField

/-! ### The semilinear action of a $`k`-form -/

section Form

variable {E : IntermediateField k F}

/-- The identification $`L \otimes_{k} E \simeq F` of a {lean}`k`-form {lean}`E` of {lean}`F`, over
{lean}`k`. -/
private noncomputable abbrev formEquiv (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val)) :
    L ⊗[k] E ≃ₐ[k] F :=
  (AlgEquiv.ofBijective _ hE).restrictScalars k

/-- The *semilinear action of a {lean}`k`-form*. If {lean}`E` is a {lean}`k`-form of {lean}`F`, in
the sense that $`a \otimes x \mapsto a \cdot x` is a bijection $`L \otimes_{k} E \to F`, then
$`\operatorname{Gal}(L/k)` acts on $`F = L \otimes_{k} E` through the first factor
({name}`TauCeti.ScalarAut.toAlgAut`): $`\sigma (a \cdot x) = \sigma a \cdot x` for $`a \in L` and
$`x \in E` ({forward}`TauCeti.GaloisDescent.baseChangeAction_apply_smul`). -/
noncomputable def baseChangeAction (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val)) :
    (L ≃ₐ[k] L) →* (F ≃ₐ[k] F) :=
  (AlgEquiv.autCongr (formEquiv hE)).toMonoidHom.comp (ScalarAut.toAlgAut (A := E))

/-- The semilinear action of a {lean}`k`-form {lean}`E` acts on $`a \cdot x`, for $`a \in L` and
$`x \in E`, through {lean}`a`. -/
@[simp]
theorem baseChangeAction_apply_smul (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val))
    (σ : L ≃ₐ[k] L) (a : L) (x : E) : baseChangeAction hE σ (a • (x : F)) = σ a • (x : F) := by
  have h (b : L) : b • (x : F) = formEquiv hE (b ⊗ₜ x) := by simp
  rw [h, h]
  -- Cancel `formEquiv hE` against its inverse before evaluating it on the pure tensor.
  simp [baseChangeAction, -AlgHom.liftEquiv_tmul]

/-- The action of a {lean}`k`-form fixes the elements of the form. -/
@[simp]
theorem baseChangeAction_apply_coe (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val))
    (σ : L ≃ₐ[k] L) (x : E) : baseChangeAction hE σ (x : F) = x := by
  simpa using baseChangeAction_apply_smul hE σ 1 x

/-- The action of a {lean}`k`-form is semilinear: it acts on {lean}`L` through
$`\operatorname{Gal}(L/k)`. -/
@[simp]
theorem baseChangeAction_algebraMap (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val))
    (σ : L ≃ₐ[k] L) (a : L) : baseChangeAction hE σ (algebraMap L F a) = algebraMap L F (σ a) := by
  simpa [Algebra.smul_def] using baseChangeAction_apply_smul hE σ a 1

/-- *The semilinear action of a {lean}`k`-form has open stabilizers.* Over any algebraic extension
$`L / k`, every element of {lean}`F` has an open stabilizer in $`\operatorname{Aut}_k(L)` under
{lean}`baseChangeAction hE`. -/
theorem isOpen_baseChangeAction [Algebra.IsIntegral k L]
    (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val)) (y : F) :
    IsOpen {σ : L ≃ₐ[k] L | baseChangeAction hE σ y = y} := by
  refine isOpen_of_span_fixedField_eq_top (baseChangeAction_algebraMap hE) (eq_top_iff.mpr ?_) y
  rintro z -
  obtain ⟨t, rfl⟩ := hE.2 z
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    simpa using Submodule.smul_mem _ a (Submodule.subset_span <|
      (mem_fixedField_iff (baseChangeAction hE).range _).mpr fun _ ⟨σ, hσ⟩ ↦
        hσ ▸ baseChangeAction_apply_coe hE σ x)
  | add t u ht hu => simpa only [map_add] using add_mem ht hu

/-- *A semilinear action is determined by a {lean}`k`-form it fixes.* A semilinear action of
$`\operatorname{Gal}(L/k)` on {lean}`F` fixing every element of a {lean}`k`-form {lean}`E` is the
action of {lean}`E`. -/
theorem eq_baseChangeAction (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val))
    {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hfix : ∀ σ (x : E), ρ σ x = x) : ρ = baseChangeAction hE := by
  ext σ y
  obtain ⟨t, rfl⟩ := hE.2 y
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp [apply_smul hρ, hfix]
  | add t u ht hu => simp only [map_add, ht, hu]

variable [IsGalois k L]

/-- *The fixed field of the action of a {lean}`k`-form is the form.* Together with
{forward}`TauCeti.GaloisDescent.baseChangeAction_fixedField`, this makes $`E \mapsto`
{name}`TauCeti.GaloisDescent.baseChangeAction` and
{lean}`fun ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F) => fixedField ρ.range` mutually inverse between the
{lean}`k`-forms of {lean}`F` and the discrete semilinear actions of $`\operatorname{Gal}(L/k)` on
{lean}`F` for any Galois extension $`L / k`. -/
theorem fixedField_baseChangeAction (hE : Function.Bijective (AlgHom.liftEquiv k L E F E.val)) :
    fixedField (baseChangeAction hE).range = E := by
  have h := range_eq_invariants_of_liftBaseChange_surjective_of_isGalois
    (ρ := toRepresentation (baseChangeAction hE)) (f := E.val.toLinearMap)
    (toRepresentation_apply_smul (baseChangeAction_algebraMap hE))
    (fun (σ : L ≃ₐ[k] L) (x : E) ↦ by
      rw [AlgHom.toLinearMap_apply, IntermediateField.coe_val, toRepresentation_apply]
      exact baseChangeAction_apply_coe hE σ x)
    (by rw [← AlgHom.liftEquiv_toLinearMap, AlgHom.coe_toLinearMap]; exact hE.2)
  ext x
  simpa [mem_invariants_toRepresentation_iff] using (SetLike.ext_iff.mp h x).symm

/-- *A discrete semilinear action is the action of its fixed field.* -/
theorem baseChangeAction_fixedField {ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)}
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x}) :
    baseChangeAction (liftEquiv_fixedField_bijective hρ hopen) = ρ :=
  (eq_baseChangeAction (liftEquiv_fixedField_bijective hρ hopen) hρ fun σ x ↦
    (mem_fixedField_iff _ _).mp x.property (ρ σ) ⟨σ, rfl⟩).symm

end Form

end TauCeti.GaloisDescent
