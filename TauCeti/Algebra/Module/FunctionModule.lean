/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.Pi.Detection
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Pi.Generators
import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual
import TauCeti.RingTheory.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules of functions with values in $`O / (p)`

Let $`O` be a commutative ring and $`N \subseteq F` a submodule over a ring $`R` acting on $`F`
compatibly with $`O`. Fix an $`O`-linear map $`\Phi : V \to F`, a map $`z : G \to V` from a set
$`G`, and $`p \in O`. The _module of functions_ of $`N` is the $`O`-module of the functions
$`g \mapsto \Psi(z(g))` on $`G`, for the $`O`-linear $`\Psi : V \to O / (p)` vanishing on
$`\Phi^{-1}(N)`: the image of $`\operatorname{Hom}_O(V / \Phi^{-1}(N), O / (p))` under evaluation at
the classes of the $`z(g)` ({forward}`Submodule.toFunctionModule`). When $`G` is a group and $`N`
contains cocycle relations, these functions are cocycles with values in $`O / (p)`; the definition
uses no structure on $`G`, so it stands in for a module of cocycles over any group.

Over a principal ideal domain, when $`p \ne 0` kills $`V / \Phi^{-1}(N)`, duality with values in
$`O / (p)` ({name}`TauCeti.length_linearMap_quotient_span_singleton_right`) turns the module of
functions into a measure of the relations. If $`N \subseteq O^{\iota}` and the
$`\Phi(z(\operatorname{gen}(i)))` are congruent to the standard basis vectors modulo $`N`, the
classes of the $`z(\operatorname{gen}(i))` span $`V / \Phi^{-1}(N)`
({name}`Submodule.span_range_mkQ_comap_eq_top`), so the module of functions has the length of
$`O^{\iota} / N` and is detected by the $`\operatorname{gen}(i)`; over a discrete valuation ring,
the colength of $`N` is then bounded by a length modulo $`C`-torsion. For any $`A \subseteq G`, the
image in $`F / N` of the relations $`\Phi(z(a))`, $`a \in A`, is no longer than the quotient of the
module of functions by its members vanishing on $`A`, because linear maps to $`O / (p)` extend
({name}`TauCeti.exists_linearMap_quotient_span_singleton_comp_eq`).

## Main definitions

* {forward_lean}`Submodule.functionModule N Φ z p`: the module of functions of $`N`.
* {forward_lean}`Submodule.toFunctionModule N Φ z p`: evaluation at the classes of the $`z(g)`, from
  $`\operatorname{Hom}_O(V / \Phi^{-1}(N), O / (p))` onto the module of functions.

## Main results

* {forward}`Submodule.mem_functionModule`, {forward}`Submodule.functionModule_le_functionModule`:
  membership, and more relations give fewer functions.
* {forward}`Submodule.toFunctionModule_surjective`,
  {forward}`Submodule.apply_mkQ_mem_functionModule`: evaluation is onto the module of functions.
* {forward}`Submodule.functionModule_isDetectedBy_range`,
  {forward}`Submodule.length_functionModule`: for a module of relations in $`O^{\iota}` in which
  $`\Phi(z(\operatorname{gen}(i))) \equiv e_i`, the module of functions is detected by the
  $`\operatorname{gen}(i)` and, over a principal ideal domain, has the length of $`O^{\iota} / N`.
* {forward}`Submodule.length_quotient_le_length_functionModule_quotient_add`: over a discrete
  valuation ring, the colength of such an $`N` is at most the length of its module of functions
  modulo $`C`-torsion plus $`\#\iota \, v(C)`.
* {forward}`Submodule.length_map_mkQ_span_image_le`: over a principal ideal domain, the image of the
  relations $`\Phi(z(a))`, $`a \in A`, is no longer than the module of functions modulo its members
  vanishing on $`A`.
* {forward}`Submodule.mem_of_forall_mem_functionModule_apply_eq_zero`: over a principal ideal
  domain, if every function vanishes at $`g`, then $`\Phi(z(g)) \in N`.

## Provenance

These modules of functions carry the duality step of the method of the grh-lean theorem
New.Selmer.exists\_mul\_prod\_X\_mem\_fittingIdeal in grh-lean (https://github.com/lsernau/grh-lean,
file [src/New/Congruences/FirstOrder/FittingBlock.lean][FittingBlock], Apache 2.0, Copyright 2026
Anthropic, PBC), used in {module -checked}`TauCeti.RingTheory.FittingIdeal.TriangleCost`; for that
part no grh-lean code was read or copied.
{forward}`Submodule.mem_of_forall_mem_functionModule_apply_eq_zero` is the duality step of the
grh-lean lemma New.Selmer.exists\_unit\_row and the grh-lean lemma
New.Selmer.exists\_row\_apply\_eq\_zero in the same grh-lean file (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]), used in
{module -checked}`TauCeti.RepresentationTheory.GroupAlgebra.Character.Rows`.

[FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IsDiscreteValuationRing Module

namespace Submodule

section FunctionModule

variable {O R F V G : Type*} [CommRing O] [Semiring R] [AddCommMonoid F] [Module O F]
  [Module R F] [SMul O R] [IsScalarTower O R F] [AddCommGroup V] [Module O V]

/-- The _module of functions_ of a submodule $`N \subseteq F` along $`\Phi : V \to F` and
$`z : G \to V`, with values in $`O / (p)`: the {lean}`O`-module of the functions
$`g \mapsto \Psi(z(g))` on {lean}`G`, for the {lean}`O`-linear maps $`\Psi : V \to O / (p)`
vanishing on $`\Phi^{-1}(N)` ({forward}`Submodule.mem_functionModule`). -/
def functionModule (N : Submodule R F) (Φ : V →ₗ[O] F) (z : G → V) (p : O) :
    Submodule O (G → O ⧸ Ideal.span {p}) :=
  LinearMap.range <| LinearMap.pi fun g ↦
    LinearMap.applyₗ (((N.restrictScalars O).comap Φ).mkQ (z g))

/-- Evaluation at the classes of the $`z(g)`: the map onto the module of functions of {lean}`N`
sending an {lean}`O`-linear $`\Psi : V / \Phi^{-1}(N) \to O / (p)` to the function
$`g \mapsto \Psi(z(g))`. -/
def toFunctionModule (N : Submodule R F) (Φ : V →ₗ[O] F) (z : G → V) (p : O) :
    (V ⧸ (N.restrictScalars O).comap Φ →ₗ[O] O ⧸ Ideal.span {p}) →ₗ[O]
      N.functionModule Φ z p :=
  LinearMap.rangeRestrict _

variable {N : Submodule R F} {Φ : V →ₗ[O] F} {z : G → V} {p : O}

@[simp]
theorem coe_toFunctionModule_apply (Ψ : V ⧸ (N.restrictScalars O).comap Φ →ₗ[O] O ⧸ Ideal.span {p})
    (g : G) :
    (N.toFunctionModule Φ z p Ψ : G → O ⧸ Ideal.span {p}) g =
      Ψ (((N.restrictScalars O).comap Φ).mkQ (z g)) := by
  rfl

/-- Evaluation at the classes of the $`z(g)` is onto the module of functions. -/
theorem toFunctionModule_surjective : Function.Surjective (N.toFunctionModule Φ z p) :=
  LinearMap.surjective_rangeRestrict _

/-- Each {lean}`O`-linear $`\Psi : V / \Phi^{-1}(N) \to O / (p)` gives the member
$`g \mapsto \Psi(z(g))` of the module of functions of {lean}`N`. -/
theorem apply_mkQ_mem_functionModule
    (Ψ : V ⧸ (N.restrictScalars O).comap Φ →ₗ[O] O ⧸ Ideal.span {p}) :
    (fun g ↦ Ψ (((N.restrictScalars O).comap Φ).mkQ (z g))) ∈ N.functionModule Φ z p := by
  have h := (N.toFunctionModule Φ z p Ψ).property
  rwa [show (N.toFunctionModule Φ z p Ψ : G → O ⧸ Ideal.span {p}) = _ from
    funext (coe_toFunctionModule_apply Ψ)] at h

/-- The members of the module of functions of {lean}`N` are the functions $`g \mapsto \Psi(z(g))`
for the {lean}`O`-linear $`\Psi : V \to O / (p)` vanishing on $`\Phi^{-1}(N)`. -/
@[simp]
theorem mem_functionModule {c : G → O ⧸ Ideal.span {p}} :
    c ∈ N.functionModule Φ z p ↔
      ∃ Ψ : V →ₗ[O] O ⧸ Ideal.span {p}, (∀ v, Φ v ∈ N → Ψ v = 0) ∧ ∀ g, Ψ (z g) = c g := by
  constructor
  · intro hc
    obtain ⟨Ψ, hΨ⟩ := toFunctionModule_surjective (N := N) (z := z) ⟨c, hc⟩
    refine ⟨Ψ ∘ₗ ((N.restrictScalars O).comap Φ).mkQ, fun v hv ↦ ?_, fun g ↦ ?_⟩
    · rw [LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero _).2 (by simpa using hv),
        map_zero]
    · rw [LinearMap.comp_apply, ← coe_toFunctionModule_apply, hΨ]
  · rintro ⟨Ψ, hΨ, hc⟩
    refine ⟨((N.restrictScalars O).comap Φ).liftQ Ψ (comap_le_ker hΨ), funext fun g ↦ ?_⟩
    simp [hc]

/-- More relations give fewer functions: if $`\Phi v \in N` implies $`\Phi' v \in N'`, every
function of {lean}`N'` along {lean}`Φ'` is a function of {lean}`N` along {lean}`Φ`. -/
theorem functionModule_le_functionModule {R' F' : Type*} [Semiring R'] [AddCommMonoid F']
    [Module O F'] [Module R' F'] [SMul O R'] [IsScalarTower O R' F'] {N' : Submodule R' F'}
    {Φ' : V →ₗ[O] F'} (h : ∀ v, Φ v ∈ N → Φ' v ∈ N') :
    N'.functionModule Φ' z p ≤ N.functionModule Φ z p := fun c hc ↦ by
  obtain ⟨Ψ, hΨ, hc⟩ := mem_functionModule.1 hc
  exact mem_functionModule.2 ⟨Ψ, fun v hv ↦ hΨ v (h v hv), hc⟩

end FunctionModule

section Coordinates

variable {O V G ι : Type*} [CommRing O] [AddCommGroup V] [Module O V] [DecidableEq ι]
  {N : Submodule O (ι → O)} {Φ : V →ₗ[O] ι → O} {z : G → V} {gen : ι → G}

/-- If $`\Phi(z(\operatorname{gen}(i))) \equiv e_i` modulo a submodule $`N \subseteq O^{\iota}`, the
module of functions of {lean}`N` is detected by the $`\operatorname{gen}(i)`. -/
theorem functionModule_isDetectedBy_range [Finite ι]
    (h : ∀ i, Φ (z (gen i)) - Pi.single i 1 ∈ N) (p : O) :
    (N.functionModule Φ z p).IsDetectedBy (Set.range gen) := by
  refine isDetectedBy_iff.2 fun c hc hcs ↦ ?_
  obtain ⟨Ψ, hΨ⟩ := toFunctionModule_surjective (N := N) (z := z) ⟨c, hc⟩
  have hΨ0 : Ψ = 0 :=
    eq_zero_of_forall_apply_mkQ_comap_eq_zero (N := N.restrictScalars O) h fun i ↦ by
      rw [← coe_toFunctionModule_apply, hΨ]
      exact hcs _ ⟨i, rfl⟩
  simpa [hΨ0] using congrArg Subtype.val hΨ.symm

/-- If $`\Phi(z(\operatorname{gen}(i))) \equiv e_i` and $`\Phi (p \cdot v) \equiv 0` modulo a
submodule $`N \subseteq O^{\iota}` over a principal ideal domain, with $`p \ne 0`, the module of
functions of {lean}`N` has the length of $`O^{\iota} / N`. -/
theorem length_functionModule [Finite ι] [IsDomain O] [IsPrincipalIdealRing O] {p : O}
    (hp : p ≠ 0) (hpN : ∀ v, Φ (p • v) ∈ N) (h : ∀ i, Φ (z (gen i)) - Pi.single i 1 ∈ N) :
    length O (N.functionModule Φ z p) = length O ((ι → O) ⧸ N) := by
  have := Fintype.ofFinite ι
  set W := (N.restrictScalars O).comap Φ
  -- Evaluation at the `z g` identifies `Hom_O(V ⧸ Φ⁻¹(N), O ⧸ (p))` with the module of functions.
  have hinj : Function.Injective (N.toFunctionModule Φ z p) :=
    (injective_iff_map_eq_zero _).2 fun Ψ hΨ ↦
      eq_zero_of_forall_apply_mkQ_comap_eq_zero (N := N.restrictScalars O) h fun i ↦ by
        rw [← coe_toFunctionModule_apply, hΨ]
        rfl
  -- `Φ` induces an isomorphism `V ⧸ Φ⁻¹(N) ≃ O^ι ⧸ N`.
  have hW : W ≤ N.comap Φ := le_rfl
  have hinj' : Function.Injective (W.mapQ N Φ hW) := by
    rw [← LinearMap.ker_eq_bot, ker_mapQ]
    exact mkQ_map_self W
  have hsurj : Function.Surjective (W.mapQ N Φ hW) := fun y ↦ by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    refine ⟨W.mkQ (∑ i, y i • z (gen i)), (Quotient.eq _).2 ?_⟩
    simpa using neg_mem (sub_sum_smul_mem h y)
  calc length O (N.functionModule Φ z p) = length O (V ⧸ W →ₗ[O] O ⧸ Ideal.span {p}) :=
        (LinearEquiv.ofBijective _ ⟨hinj, toFunctionModule_surjective⟩).length_eq.symm
    _ = length O (V ⧸ W) :=
        TauCeti.length_linearMap_quotient_span_singleton_right hp (smul_quotient_comap_eq_zero hpN)
    _ = length O ((ι → O) ⧸ N) := (LinearEquiv.ofBijective _ ⟨hinj', hsurj⟩).length_eq

/-- If $`\Phi(z(\operatorname{gen}(i))) \equiv e_i` and $`\Phi (p \cdot v) \equiv 0` modulo a
submodule $`N \subseteq O^{\iota}` over a discrete valuation ring, with $`p \ne 0`, the colength of
{lean}`N` is at most the length of its module of functions modulo {lean}`C`-torsion plus
$`\#\iota \, v(C)`: the module of functions is detected by the {lean}`Fintype.card ι` points
$`\operatorname{gen}(i)`, and $`O / (p)` has {lean}`C`-torsion of length at most $`v(C)`. -/
theorem length_quotient_le_length_functionModule_quotient_add [Fintype ι] [IsDomain O]
    [IsDiscreteValuationRing O] {p : O} (hp : p ≠ 0) (hpN : ∀ v, Φ (p • v) ∈ N)
    (h : ∀ i, Φ (z (gen i)) - Pi.single i 1 ∈ N) (C : O) :
    length O ((ι → O) ⧸ N) ≤ length O (N.functionModule Φ z p ⧸
      torsionBy O (N.functionModule Φ z p) C) + Fintype.card ι • addVal O C := by
  classical
  have hdet : (N.functionModule Φ z p).IsDetectedBy ↑(Finset.univ.image gen) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact functionModule_isDetectedBy_range h p
  rw [← length_functionModule hp hpN h]
  refine (hdet.length_le C).trans ?_
  gcongr
  · exact length_torsionBy_quotient_span_singleton_le p C
  · exact Finset.card_image_le.trans (by simp)

end Coordinates

section Relations

variable {O R F V G : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Semiring R]
  [AddCommGroup F] [Module O F] [Module R F] [SMul O R] [IsScalarTower O R F] [AddCommGroup V]
  [Module O V]

/-- *Points at which every function vanishes.* Over a principal ideal domain, if
$`\Phi (p \cdot v) \in N` for all $`v` with $`p \ne 0`, and every member of the module of functions
of {lean}`N` vanishes at {lean}`g`, then {lean}`Φ (z g) ∈ N`: functions to $`O / (p)` separate the
points of $`V / \Phi^{-1}(N)`. -/
theorem mem_of_forall_mem_functionModule_apply_eq_zero {N : Submodule R F} {Φ : V →ₗ[O] F}
    {z : G → V} {p : O} (hp : p ≠ 0) (hpN : ∀ v, Φ (p • v) ∈ N) {g : G}
    (h : ∀ c ∈ N.functionModule Φ z p, c g = 0) : Φ (z g) ∈ N := by
  by_contra hx
  set W := (N.restrictScalars O).comap Φ
  obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_linearMap_quotient_span_singleton_apply_ne_zero hp
    (smul_quotient_comap_eq_zero hpN) (x := W.mkQ (z g)) (by
      rw [ne_eq, mkQ_apply, Quotient.mk_eq_zero]
      simpa [W] using hx)
  exact hΨ (h _ (apply_mkQ_mem_functionModule Ψ))

/-- *The cost of the relations $`\Phi(z(a))`.* Over a principal ideal domain, if
$`\Phi (p \cdot v) \in N` for all $`v` with $`p \ne 0`, the image in $`F / N` of the relations
$`\Phi(z(a))`, $`a \in A`, is no longer than the quotient of the module of functions of {lean}`N` by
its members vanishing on {lean}`A`. -/
theorem length_map_mkQ_span_image_le {N : Submodule R F} {Φ : V →ₗ[O] F} {z : G → V} {p : O}
    (hp : p ≠ 0) (hpN : ∀ v, Φ (p • v) ∈ N) (A : Set G) :
    length O ((span O (Φ '' (z '' A))).map (N.restrictScalars O).mkQ) ≤
      length O (N.functionModule Φ z p ⧸
        (pi A fun _ ↦ ⊥).comap (N.functionModule Φ z p).subtype) := by
  -- Both are dual to the span `QA` of the classes of the `z a` in `V ⧸ Φ⁻¹(N)`.
  set W := (N.restrictScalars O).comap Φ
  set Z := N.functionModule Φ z p
  set QA := span O (W.mkQ '' (z '' A))
  -- The image of the relations is the image of `QA` under `V ⧸ Φ⁻¹(N) → F ⧸ N`.
  have hmap : (span O (Φ '' (z '' A))).map (N.restrictScalars O).mkQ =
      QA.map (W.mapQ (N.restrictScalars O) Φ le_rfl) := by
    simp only [QA, map_span, Set.image_image, mkQ_apply, mapQ_apply]
  -- Restriction to `QA` is onto the dual of `QA`, and kills what vanishes on `A`.
  let ρ := LinearMap.lcomp O (O ⧸ Ideal.span {p}) QA.subtype
  have hρ : Function.Surjective ρ := fun θ ↦
    TauCeti.exists_linearMap_quotient_span_singleton_comp_eq hp (smul_quotient_comap_eq_zero hpN)
      QA.injective_subtype θ
  let ψ := ((pi A fun _ ↦ ⊥).comap Z.subtype).mkQ ∘ₗ N.toFunctionModule Φ z p
  have hψ : Function.Surjective ψ := (mkQ_surjective _).comp toFunctionModule_surjective
  have hker : LinearMap.ker ψ ≤ LinearMap.ker ρ := fun Ψ hΨ ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, mem_comap,
      mem_pi] at hΨ
    have hQA : QA ≤ LinearMap.ker Ψ := span_le.2 <| by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact (mem_bot O).1 (hΨ a ha)
    exact LinearMap.ext fun x ↦ hQA x.property
  calc length O ((span O (Φ '' (z '' A))).map (N.restrictScalars O).mkQ)
      ≤ length O QA := hmap ▸ length_le_of_surjective _ (LinearMap.submoduleMap_surjective _ _)
    _ = length O (QA →ₗ[O] O ⧸ Ideal.span {p}) :=
        (TauCeti.length_linearMap_quotient_span_singleton_right hp
          fun x ↦ Subtype.ext (smul_quotient_comap_eq_zero hpN x)).symm
    _ = length O (LinearMap.range ρ) := by rw [LinearMap.range_eq_top.2 hρ, length_top]
    _ ≤ length O ((V ⧸ W →ₗ[O] O ⧸ Ideal.span {p}) ⧸ LinearMap.ker ψ) :=
        TauCeti.length_range_le_length_quotient ρ hker
    _ = length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype) := (ψ.quotKerEquivOfSurjective hψ).length_eq

end Relations

end Submodule
