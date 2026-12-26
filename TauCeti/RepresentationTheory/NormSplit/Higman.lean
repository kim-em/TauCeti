/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
public import TauCeti.RepresentationTheory.NormSplit.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Unramified.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Higman's criterion for modules over a group algebra

Let $`\Delta` be a finite group and $`R` a semiring. An $`R[\Delta]`-module $`P` satisfies Higman's
criterion if some additive endomorphism $`\tau` of $`P` has
$`\sum_g g \cdot \tau(g^{-1} \cdot x) = x` for every $`x`; following Higman, such a module is called
Higman-projective. The scalars of $`R` play no role, so $`\tau` is only asked to be additive.

When $`P` is killed by $`n`, that is, a {forward_lean}`ZMod n`-module, additive maps of $`P` are
{forward_lean}`ZMod n`-linear, and the criterion says that the identity of $`P` is a norm for the
conjugation action of $`\Delta` on $`\operatorname{End}_{\operatorname{ZMod} n}(P)`. For
{forward_lean}`R = ZMod ℓ` with $`\mathcal{l}` prime, this norm condition characterizes the
projective modules
({name (scope := "TauCeti.RepresentationTheory.NormSplit.Projective")}`Rep.projective_iff_id_mem_range_norm_linHom`).

Over a separable base, the criterion is projectivity. Over any commutative ring $`k`, a projective
$`k[\Delta]`-module is Higman-projective. Conversely, if $`k` is a formally unramified
{forward_lean}`ZMod n`-algebra of essentially finite type, such as a finite field of characteristic
$`n`, a Higman-projective $`k[\Delta]`-module that is projective over $`k` is projective over
$`k[\Delta]`. So for a finite field $`k`, an $`R[\Delta]`-module that is also a $`k[\Delta]`-module
with the same action of $`\Delta`, for instance because $`R` acts through a quotient $`R \to k`,
satisfies Higman's criterion exactly when it is a projective $`k[\Delta]`-module; for
{forward_lean}`k = ZMod ℓ` this is projectivity over $`\mathbb{F}_{\mathcal{l}}[\Delta]`.

## Main definitions

* {forward}`TauCeti.IsHigmanProjective`: an $`R[\Delta]`-module satisfies Higman's criterion.
* {forward}`TauCeti.zmodGroupAlgebraModule`: the $`\operatorname{ZMod} \ell[\Delta]`-module
  structure on an $`R[\Delta]`-module that is a {forward_lean}`ZMod ℓ`-module, through the action of
  $`\Delta` alone ({forward}`TauCeti.zmodRepresentation`).

## Main results

* {forward}`TauCeti.isHigmanProjective_iff`, {forward}`TauCeti.isHigmanProjective_iff'`: the
  criterion in terms of its witness $`\tau`, as $`\sum_g g \cdot \tau(g^{-1} \cdot x) = x` and as
  $`\sum_g g^{-1} \cdot \tau(g \cdot x) = x`.
* {forward}`TauCeti.isHigmanProjective_iff_of_smul_eq`: the criterion depends only on the action of
  $`\Delta`.
* {forward}`TauCeti.of_smul_sum_smul_trace_eq_add`: averaging along an orbit with a Higman trace
  turns a function moved by $`g` up to a constant $`c` into an element moved by $`g` exactly by
  $`c`.
* {forward}`TauCeti.isHigmanProjective_iff_id_mem_range_norm_linHom`: for a module killed by $`n`,
  the criterion says that the identity is a norm for the conjugation action on
  $`\operatorname{End}_{\operatorname{ZMod} n}(P)`.
* {forward}`TauCeti.isHigmanProjective_of_moduleProjective`: a projective $`k[\Delta]`-module is
  Higman-projective.
* {forward}`TauCeti.isHigmanProjective_iff_moduleProjective`: over a formally unramified
  {forward_lean}`ZMod n`-algebra $`k` of essentially finite type, a $`k[\Delta]`-module projective
  over $`k` is Higman-projective if and only if it is projective over $`k[\Delta]`.
* {forward}`TauCeti.isHigmanProjective_iff_moduleProjective_of_finite`,
  {forward}`TauCeti.isHigmanProjective_iff_moduleProjective_of_smul_eq`: the same over a finite
  field $`k`, and for an $`R[\Delta]`-module on which $`\Delta` acts through a $`k[\Delta]`-module
  structure.

## Provenance

{forward}`TauCeti.of_smul_sum_smul_trace_eq_add` is adapted from the source's lemma
Representation.apply_sum_trace_eq_add (file
[src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean][CocycleCounts]) in grh-lean
(https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). There it is stated for a representation of $`\Delta` over $`\mathbb{Z}` on $`V`; here
$`R[\Delta]` acts distributively on $`P`, for instance through an $`R[\Delta]`-module structure, and
for a module the trace condition is the witness of {forward}`TauCeti.IsHigmanProjective`.

## References

* D. G. Higman, _Modules with a group of operators_, Duke Math. J. 21 (1954), 369–376.
* P. Webb, _A Course in Finite Group Representation Theory_, Proposition 11.3.4, pp. 198–199
  (the case $`H = 1`).

[CocycleCounts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

section Semiring

variable (R Δ P : Type*) [Semiring R] [Group Δ] [Fintype Δ] [AddCommMonoid P] [Module R[Δ] P]

/-- An $`R[\Delta]`-module {lean}`P` is *Higman-projective*, that is, satisfies Higman's criterion,
if some additive endomorphism $`\tau` of {lean}`P` has $`\sum_g g \cdot \tau(g^{-1} \cdot x) = x`
for every $`x`. -/
def IsHigmanProjective : Prop :=
  ∃ τ : P →+ P, ∀ x : P, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x

/-- Higman's criterion holds when some additive $`\tau` has
$`\sum_g g \cdot \tau(g^{-1} \cdot x) = x`. -/
theorem isHigmanProjective_iff : IsHigmanProjective R Δ P ↔
    ∃ τ : P →+ P, ∀ x : P,
      ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x :=
  Iff.rfl

/-- Higman's criterion holds when some additive $`\tau` has
$`\sum_g g^{-1} \cdot \tau(g \cdot x) = x`. -/
theorem isHigmanProjective_iff' : IsHigmanProjective R Δ P ↔
    ∃ τ : P →+ P, ∀ x : P,
      ∑ g : Δ, MonoidAlgebra.of R Δ g⁻¹ • τ (MonoidAlgebra.of R Δ g • x) = x := by
  refine (isHigmanProjective_iff R Δ P).trans <| exists_congr fun τ ↦ forall_congr' fun x ↦ ?_
  rw [← Equiv.sum_comp (Equiv.inv Δ)]
  simp only [Equiv.inv_apply, inv_inv]

variable {R Δ P} in
/-- Higman's criterion depends only on the action of {lean}`Δ`: it holds for an $`R[\Delta]`-module
exactly when it holds for an $`S[\Delta]`-module structure on the same group in which {lean}`Δ` acts
in the same way. -/
theorem isHigmanProjective_iff_of_smul_eq {S : Type*} [Semiring S] [Module S[Δ] P]
    (h : ∀ (g : Δ) (x : P), MonoidAlgebra.of R Δ g • x = MonoidAlgebra.of S Δ g • x) :
    IsHigmanProjective R Δ P ↔ IsHigmanProjective S Δ P := by
  simp only [isHigmanProjective_iff, h]

variable {R Δ P} in
omit [Module R[Δ] P] in
/-- *Averaging with a Higman trace.* Let $`R[\Delta]` act distributively on {lean}`P`, for instance
through an $`R[\Delta]`-module structure, and let {lean}`τ` satisfy the trace condition
$`\sum_g g \cdot \tau(g^{-1} \cdot x) = x` of Higman's criterion. Let {lean}`X` be a {lean}`Δ`-set,
and let $`F : X \to P` satisfy $`g \cdot F x = F (g \cdot x) + c` for all $`x`, for some
$`g : \Delta` and $`c : P`. Then {lean}`g` moves the average
$`\sum_\delta \delta \cdot \tau(\delta^{-1} \cdot F(\delta \cdot x_0))` of {lean}`F` along the orbit
of {lean}`x₀` by {lean}`c`. -/
theorem of_smul_sum_smul_trace_eq_add [DistribMulAction R[Δ] P] {X : Type*} [MulAction Δ X]
    (τ : P →+ P)
    (hτ : ∀ x : P, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (F : X → P) (x₀ : X) (g : Δ) (c : P)
    (hF : ∀ x : X, MonoidAlgebra.of R Δ g • F x = F (g • x) + c) :
    MonoidAlgebra.of R Δ g •
        ∑ δ : Δ, MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) =
      ∑ δ : Δ, MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) + c := by
  -- each term is moved to the term at `g * δ`, plus the term of the average of `c` at `g * δ`
  have h_shift (δ : Δ) :
      MonoidAlgebra.of R Δ g •
          MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) =
        MonoidAlgebra.of R Δ (g * δ) •
            τ (MonoidAlgebra.of R Δ (g * δ)⁻¹ • F ((g * δ) • x₀)) +
          MonoidAlgebra.of R Δ (g * δ) • τ (MonoidAlgebra.of R Δ (g * δ)⁻¹ • c) := by
    rw [← smul_add, ← map_add, ← smul_add, mul_smul g δ x₀, ← hF, mul_inv_rev, map_mul,
      map_mul, mul_smul, mul_smul, ← mul_smul (MonoidAlgebra.of R Δ g⁻¹), ← map_mul,
      inv_mul_cancel, map_one, one_smul]
  rw [Finset.smul_sum, Fintype.sum_equiv (Equiv.mulLeft g) _
    (fun δ ↦ MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) +
      MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • c)) h_shift,
    Finset.sum_add_distrib, hτ c]

end Semiring

variable {R Δ P : Type*} [Semiring R] [Group Δ] [Fintype Δ] [AddCommGroup P] [Module R[Δ] P]

/-- *Higman's criterion as a norm condition.* For an $`R[\Delta]`-module {lean}`P` killed by
{lean}`n`, Higman's criterion says that the identity of {lean}`P` is the norm of a
{lean}`ZMod n`-linear endomorphism for the conjugation action of {lean}`Δ`, acting on {lean}`P`
through $`R[\Delta]`. -/
theorem isHigmanProjective_iff_id_mem_range_norm_linHom (n : ℕ) [Module (ZMod n) P] :
    IsHigmanProjective R Δ P ↔ LinearMap.id ∈ LinearMap.range (Representation.linHom
      ((Module.toModuleEnd (ZMod n) (S := R[Δ]) P).toMonoidHom.comp (MonoidAlgebra.of R Δ))
      ((Module.toModuleEnd (ZMod n) (S := R[Δ]) P).toMonoidHom.comp
        (MonoidAlgebra.of R Δ))).norm := by
  rw [isHigmanProjective_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.toZModLinearMap n, LinearMap.ext fun x ↦ ?_⟩
    simp only [Representation.norm_linHom_apply, LinearMap.id_apply, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Module.toModuleEnd_apply,
      DistribSMul.toLinearMap_apply, AddMonoidHom.coe_toZModLinearMap]
    exact hτ x
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.toAddMonoidHom, fun x ↦ ?_⟩
    have h := LinearMap.congr_fun hφ x
    simp only [Representation.norm_linHom_apply, LinearMap.id_apply, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Module.toModuleEnd_apply,
      DistribSMul.toLinearMap_apply] at h
    exact h

section Projective

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [Module k[G] V] [IsScalarTower k k[G] V]

/-- A projective $`k[G]`-module is Higman-projective. -/
theorem isHigmanProjective_of_moduleProjective [Module.Projective k[G] V] :
    IsHigmanProjective k G V := by
  obtain ⟨φ, hφ⟩ := exists_sumOfConjugates_eq_id_of_moduleProjective (k := k) (G := G) (V := V)
  refine (isHigmanProjective_iff' k G V).2 ⟨φ.toAddMonoidHom, fun x ↦ ?_⟩
  simpa [LinearMap.sumOfConjugates_apply, LinearMap.conjugate_apply] using LinearMap.congr_fun hφ x

/-- Let {lean}`k` be a formally unramified {lean}`ZMod n`-algebra of essentially finite type. A
Higman-projective $`k[G]`-module that is projective over {lean}`k` is projective over $`k[G]`. -/
theorem moduleProjective_of_isHigmanProjective (n : ℕ) [Algebra (ZMod n) k]
    [Algebra.FormallyUnramified (ZMod n) k] [Algebra.EssFiniteType (ZMod n) k]
    [Module.Projective k V] (h : IsHigmanProjective k G V) : Module.Projective k[G] V := by
  let : Module (ZMod n) V := Module.compHom V (algebraMap (ZMod n) k)
  have := IsScalarTower.of_compHom (ZMod n) k V
  obtain ⟨τ, hτ⟩ := (isHigmanProjective_iff' k G V).1 h
  exact moduleProjective_of_sumOfConjugates_eq_id
    (sumOfConjugates_extendScalars_eq_id (φ := τ.toZModLinearMap n) fun v ↦ by simpa using hτ v)

/-- *Higman's criterion.* Let {lean}`k` be a formally unramified {lean}`ZMod n`-algebra of
essentially finite type, such as a finite field of characteristic {lean}`n`. A $`k[G]`-module that
is projective over {lean}`k` is Higman-projective if and only if it is projective over $`k[G]`. -/
theorem isHigmanProjective_iff_moduleProjective (n : ℕ) [Algebra (ZMod n) k]
    [Algebra.FormallyUnramified (ZMod n) k] [Algebra.EssFiniteType (ZMod n) k]
    [Module.Projective k V] : IsHigmanProjective k G V ↔ Module.Projective k[G] V :=
  ⟨moduleProjective_of_isHigmanProjective n, fun _ ↦ isHigmanProjective_of_moduleProjective⟩

end Projective

section FiniteField

variable {k G V : Type*} [Field k] [Finite k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [Module k[G] V] [IsScalarTower k k[G] V]

/-- *Higman's criterion over a finite field.* A module over the group algebra $`k[G]` of a finite
group over a finite field {lean}`k` is Higman-projective if and only if it is projective. -/
theorem isHigmanProjective_iff_moduleProjective_of_finite :
    IsHigmanProjective k G V ↔ Module.Projective k[G] V := by
  let := ZMod.algebra k (ringChar k)
  have := Fact.mk (CharP.prime_ringChar k)
  have : Module.Finite (ZMod (ringChar k)) k := .of_finite
  have := Algebra.FormallyUnramified.of_isSeparable (ZMod (ringChar k)) k
  exact isHigmanProjective_iff_moduleProjective (ringChar k)

/-- *Higman's criterion through a finite field.* Let {lean}`V` be an $`R[G]`-module and {lean}`k` a
finite field such that {lean}`V` is also a $`k[G]`-module on which {lean}`G` acts in the same way,
for instance because {lean}`R` acts on {lean}`V` through a quotient $`R \to k`. Then {lean}`V`
satisfies Higman's criterion if and only if it is a projective $`k[G]`-module. -/
theorem isHigmanProjective_iff_moduleProjective_of_smul_eq {R : Type*} [Semiring R]
    [Module R[G] V]
    (h : ∀ (g : G) (x : V), MonoidAlgebra.of R G g • x = MonoidAlgebra.of k G g • x) :
    IsHigmanProjective R G V ↔ Module.Projective k[G] V :=
  (isHigmanProjective_iff_of_smul_eq h).trans isHigmanProjective_iff_moduleProjective_of_finite

end FiniteField

section ZModGroupAlgebra

variable (R Δ P : Type*) [Semiring R] [Monoid Δ] [AddCommGroup P] [Module R[Δ] P]
  (ℓ : ℕ) [Module (ZMod ℓ) P]

/-- The representation of {lean}`Δ` over {lean}`ZMod ℓ` on an $`R[\Delta]`-module that is a
{lean}`ZMod ℓ`-module: $`g` acts as {lean}`MonoidAlgebra.of R Δ` applied to $`g`, which is
{lean}`ZMod ℓ`-linear. -/
noncomputable def zmodRepresentation : Representation (ZMod ℓ) Δ P :=
  (Module.toModuleEnd (ZMod ℓ) (S := R[Δ]) P).toMonoidHom.comp (MonoidAlgebra.of R Δ)

/-- In {name}`TauCeti.zmodRepresentation`, {lean}`g` acts as {lean}`MonoidAlgebra.of R Δ g`. -/
@[simp]
theorem zmodRepresentation_apply (g : Δ) (x : P) :
    zmodRepresentation R Δ P ℓ g x = MonoidAlgebra.of R Δ g • x := by
  simp [zmodRepresentation]

/-- The $`\operatorname{ZMod} \ell[\Delta]`-module structure on an $`R[\Delta]`-module that is a
{lean}`ZMod ℓ`-module, through the action of {lean}`Δ` alone. It is not an instance: it would make a
second {name}`Module` structure on {lean}`P` over the group algebra. -/
noncomputable abbrev zmodGroupAlgebraModule : Module (ZMod ℓ)[Δ] P :=
  Module.compHom P (zmodRepresentation R Δ P ℓ).asAlgebraHom.toRingHom

/-- In {name}`TauCeti.zmodGroupAlgebraModule`, an element {lean}`a` of
$`\operatorname{ZMod} \ell[\Delta]` acts through the algebra map of
{name}`TauCeti.zmodRepresentation`. -/
theorem zmodGroupAlgebraModule_smul_def (a : (ZMod ℓ)[Δ]) (x : P) :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    a • x = (zmodRepresentation R Δ P ℓ).asAlgebraHom a x :=
  -- `Module.compHom` acts through the given ring map; Mathlib states no lemma for it.
  (rfl)

/-- In {name}`TauCeti.zmodGroupAlgebraModule`, an element of {lean}`Δ` acts as in the
$`R[\Delta]`-module structure. -/
theorem zmodGroupAlgebraModule_of_smul (g : Δ) (x : P) :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    MonoidAlgebra.of (ZMod ℓ) Δ g • x = MonoidAlgebra.of R Δ g • x := by
  simp only [zmodGroupAlgebraModule_smul_def, Representation.asAlgebraHom_of,
    zmodRepresentation_apply]

/-- The scalars of {lean}`ZMod ℓ` act on {lean}`P` through {name}`TauCeti.zmodGroupAlgebraModule` as
through the given {lean}`ZMod ℓ`-module structure. -/
theorem isScalarTower_zmodGroupAlgebraModule :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    IsScalarTower (ZMod ℓ) (ZMod ℓ)[Δ] P :=
  letI := zmodGroupAlgebraModule R Δ P ℓ
  ⟨fun c a x ↦ by simp only [zmodGroupAlgebraModule_smul_def, map_smul, LinearMap.smul_apply]⟩

end ZModGroupAlgebra

end TauCeti
