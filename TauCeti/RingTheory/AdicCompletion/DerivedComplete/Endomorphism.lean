/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.LinearMap.End
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms, algebras, and linear maps of derived complete modules

Let $`I` be an ideal of a commutative ring $`R`, and let $`M` be a derived $`I`-complete
$`R`-module. This file develops the basic properties of linear maps into $`M`, endomorphisms of
$`M`, and $`R`-algebras that are derived $`I`-complete as $`R`-modules:

* For any $`R`-module $`N`, the module $`\operatorname{Hom}_R(N, M)` of $`R`-linear maps into $`M`
  is again derived $`I`-complete ({forward}`TauCeti.IsDerivedComplete.linearMap`), because the
  telescope map on $`\operatorname{Hom}_R(N, M)` acts pointwise on $`M`. In particular,
  $`\operatorname{End}_R(M)` is derived $`I`-complete.
* For every $`f \in I` and every endomorphism $`W \in \operatorname{End}_R(M)`, the operator
  $`1 - f \cdot W` is bijective ({forward}`TauCeti.IsDerivedComplete.bijective_one_sub_smul`). This
  only uses that the telescope map of $`f` is bijective
  ({name}`Function.Bijective.bijective_one_sub_smul_of_seqTelescope`), which sends the orbit
  $`n \mapsto (W^n) x` to the orbit of $`(1 - f \cdot W) x`.
* For any (not necessarily commutative) $`R`-algebra $`A` that is derived $`I`-complete as an
  $`R`-module, applying bijectivity to left and right multiplication shows that $`1 - f \cdot a` and
  $`1 + f \cdot a` are units of $`A` for all $`f \in I` and $`a : A`
  ({forward}`TauCeti.IsDerivedComplete.isUnit_one_sub_smul`,
  {forward}`TauCeti.IsDerivedComplete.isUnit_one_add_smul`), and hence the image {name}`Ideal.map`
  of $`I` along {name}`algebraMap` from $`R` to $`A` lies in the Jacobson radical
  {name}`Ring.jacobson` of $`A` ({forward}`TauCeti.IsDerivedComplete.map_le_jacobson`). Specializing
  to $`A = R` and $`A = \operatorname{End}_R(M)` (via
  {forward (full := TauCeti.IsDerivedComplete.linearMap)}`linearMap`) yields
  {forward}`TauCeti.IsDerivedComplete.le_jacobson` and
  {forward}`TauCeti.IsDerivedComplete.map_le_jacobson_end`.
* More generally, bijectivity of an $`R`-linear map $`u` from $`M` to $`N` is preserved under
  perturbations by $`f \cdot w` for $`f \in I`
  ({forward}`TauCeti.IsDerivedComplete.bijective_sub_smul`,
  {forward}`TauCeti.IsDerivedComplete.bijective_add_smul`,
  {forward}`TauCeti.IsDerivedComplete.bijective_iff_of_sub_eq_smul`), with no completeness
  assumption on $`N`.

## Main results

* {forward}`TauCeti.IsDerivedComplete.linearMap`: $`\operatorname{Hom}_R(N, M)` is derived
  $`I`-complete whenever $`M` is.
* {forward}`TauCeti.IsDerivedComplete.bijective_one_sub_smul`: $`1 - f \cdot W` is bijective for
  $`f \in I` and $`W \in \operatorname{End}_R(M)`.
* {forward}`TauCeti.IsDerivedComplete.isUnit_one_sub_smul`,
  {forward}`TauCeti.IsDerivedComplete.isUnit_one_add_smul`: $`1 - f \cdot a` and $`1 + f \cdot a`
  are units in any derived $`I`-complete $`R`-algebra $`A`.
* {forward}`TauCeti.IsDerivedComplete.map_le_jacobson`,
  {forward}`TauCeti.IsDerivedComplete.algebraMap_mem_jacobson`: the image {name}`Ideal.map` of $`I`
  along {name}`algebraMap` from $`R` to $`A` is contained in {name}`Ring.jacobson` of $`A` for any
  derived $`I`-complete $`R`-algebra $`A`.
* {forward}`TauCeti.IsDerivedComplete.le_jacobson`,
  {forward}`TauCeti.IsDerivedComplete.map_le_jacobson_end`: specializations to $`A = R` and
  $`A = \operatorname{End}_R(M)`.
* {forward}`IsAdicComplete.map_le_of_isMaximal`: every maximal ideal of an $`I`-adically complete
  $`R`-algebra contains the image {name}`Ideal.map` of $`I` along {name}`algebraMap` from $`R` to
  $`A`.
* {forward}`TauCeti.IsDerivedComplete.bijective_sub_smul`,
  {forward}`TauCeti.IsDerivedComplete.bijective_add_smul`,
  {forward}`TauCeti.IsDerivedComplete.bijective_iff_of_sub_eq_smul`: bijectivity of linear maps out
  of $`M` is invariant under perturbations by $`f \cdot w` with $`f \in I`.

## References

* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), Tags 091N and 091P.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean][DividedPowerEnvelope]
(the source's theorem on bijectivity of $`1 - f \cdot W` for complete torsion-free varieties).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DividedPowerEnvelope]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
-/

public section

open Function
open scoped Pointwise

namespace TauCeti.IsDerivedComplete

variable {R : Type*} [CommRing R] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- If {lean}`M` is derived {lean}`I`-complete, then {lean}`N →ₗ[R] M` is derived {lean}`I`-complete
for every {lean}`R`-module {lean}`N`. In particular, {lean}`Module.End R M` is derived
{lean}`I`-complete. -/
theorem linearMap {N : Type*} [AddCommMonoid N] [Module R N] (hM : IsDerivedComplete I M) :
    IsDerivedComplete I (N →ₗ[R] M) := by
  refine isDerivedComplete_iff.mpr fun f hf ↦
    ⟨fun φ ψ hφψ ↦ funext fun n ↦ LinearMap.ext fun x ↦ ?_, fun ψ ↦ ?_⟩
  · have h : telescope M f (fun k ↦ φ k x) = telescope M f (fun k ↦ ψ k x) :=
      funext fun k ↦ by simpa [telescope_apply] using LinearMap.congr_fun (congrFun hφψ k) x
    exact congrFun ((hM.bijective hf).injective h) n
  · choose z hz using fun x : N ↦ (hM.bijective hf).surjective fun k ↦ ψ k x
    have hadd (x y : N) : z (x + y) = z x + z y :=
      (hM.bijective hf).injective <| by rw [map_add, hz, hz, hz]; ext k; simp
    have hsmul (r : R) (x : N) : z (r • x) = r • z x :=
      (hM.bijective hf).injective <| by rw [map_smul, hz, hz]; ext k; simp
    refine ⟨fun n ↦
      { toFun := fun x ↦ z x n
        map_add' := fun x y ↦ congrFun (hadd x y) n
        map_smul' := fun r x ↦ congrFun (hsmul r x) n },
      funext fun n ↦ LinearMap.ext fun x ↦ ?_⟩
    simpa [telescope_apply] using congrFun (hz x) n

/-- *Neumann invertibility on derived complete modules.* If {lean}`M` is derived {lean}`I`-complete
and $`f \in I`, then $`1 - f \cdot W` is bijective for every {lean}`R`-linear endomorphism {lean}`W`
of {lean}`M`. -/
theorem bijective_one_sub_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    (W : Module.End R M) : Bijective (1 - f • W : Module.End R M) := by
  refine Bijective.bijective_one_sub_smul_of_seqTelescope ?_ W
  rw [seqTelescope_const]
  exact hM.bijective hf

/-- *Neumann invertibility in derived complete algebras.* If an {lean}`R`-algebra {lean}`A` is
derived {lean}`I`-complete as an {lean}`R`-module and $`f \in I`, then $`1 - f \cdot a` is a unit of
{lean}`A` for every $`a : A`. -/
theorem isUnit_one_sub_smul {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) (a : A) : IsUnit (1 - f • a) := by
  obtain ⟨b, hb⟩ := (hA.bijective_one_sub_smul hf (LinearMap.mulLeft R a)).surjective 1
  obtain ⟨c, hc⟩ := (hA.bijective_one_sub_smul hf (LinearMap.mulRight R a)).surjective 1
  have hb' : (1 - f • a) * b = 1 := by simpa [sub_mul, smul_mul_assoc] using hb
  have hc' : c * (1 - f • a) = 1 := by simpa [mul_sub, mul_smul_comm] using hc
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨b, hb'⟩, ⟨c, hc'⟩⟩

/-- If an {lean}`R`-algebra {lean}`A` is derived {lean}`I`-complete as an {lean}`R`-module and
$`f \in I`, then $`1 + f \cdot a` is a unit of {lean}`A` for every $`a : A`. -/
theorem isUnit_one_add_smul {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) (a : A) : IsUnit (1 + f • a) := by
  simpa [sub_neg_eq_add] using hA.isUnit_one_sub_smul hf (-a)

/-- If an {lean}`R`-algebra {lean}`A` is derived {lean}`I`-complete as an {lean}`R`-module, then the
extension of {lean}`I` to {lean}`A` lies in the Jacobson radical of {lean}`A`. -/
theorem map_le_jacobson {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A) :
    I.map (algebraMap R A) ≤ Ring.jacobson A :=
  Ideal.map_le_iff_le_comap.mpr fun f hf ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun a ↦ by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hA.isUnit_one_add_smul hf a

/-- If an {lean}`R`-algebra {lean}`A` is derived {lean}`I`-complete as an {lean}`R`-module and
$`f \in I`, then {lean}`algebraMap R A f` lies in the Jacobson radical of {lean}`A`. -/
theorem algebraMap_mem_jacobson {A : Type*} [Ring A] [Algebra R A] (hA : IsDerivedComplete I A)
    {f : R} (hf : f ∈ I) : algebraMap R A f ∈ Ring.jacobson A :=
  hA.map_le_jacobson (Ideal.mem_map_of_mem _ hf)

/-- *Derived completeness puts the ideal in the Jacobson radical.* If {lean}`R` is derived
{lean}`I`-complete, then {lean}`I` lies in the Jacobson radical of {lean}`R`. -/
theorem le_jacobson (h : IsDerivedComplete I R) : I ≤ Ring.jacobson R := by
  simpa using h.map_le_jacobson

/-- If {lean}`M` is derived {lean}`I`-complete, then the extension of {lean}`I` to
{lean}`Module.End R M` lies in the Jacobson radical of {lean}`Module.End R M`. -/
theorem map_le_jacobson_end (hM : IsDerivedComplete I M) :
    I.map (algebraMap R (Module.End R M)) ≤ Ring.jacobson (Module.End R M) :=
  hM.linearMap.map_le_jacobson

/-- If {lean}`M` is derived {lean}`I`-complete, $`f \in I`, and {lean}`u : M →ₗ[R] N` is bijective,
then $`u - f \cdot w` is bijective for every {lean}`w : M →ₗ[R] N`. No completeness assumption on
{lean}`N` is needed. -/
theorem bijective_sub_smul {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u - f • w) := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective u hu
  have hcomp : u - f • w = e.toLinearMap ∘ₗ (1 - f • (e.symm.toLinearMap ∘ₗ w)) := by
    ext x
    simp [e]
  rw [hcomp]
  exact e.bijective.comp (hM.bijective_one_sub_smul hf (e.symm.toLinearMap ∘ₗ w))

/-- If {lean}`M` is derived {lean}`I`-complete, $`f \in I`, and {lean}`u : M →ₗ[R] N` is bijective,
then $`u + f \cdot w` is bijective for every {lean}`w : M →ₗ[R] N`. No completeness assumption on
{lean}`N` is needed. -/
theorem bijective_add_smul {N : Type*} [AddCommMonoid N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I) {u : M →ₗ[R] N}
    (hu : Bijective u) (w : M →ₗ[R] N) : Bijective (u + f • w) := by
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  simpa [sub_neg_eq_add] using hM.bijective_sub_smul hf hu (-w)

/-- If {lean}`M` is derived {lean}`I`-complete, $`f \in I`, and $`u - v = f \cdot w` for linear maps
{lean}`u`, {lean}`v`, {lean}`w` of type {lean}`M →ₗ[R] N`, then {lean}`u` is bijective if and only
if {lean}`v` is bijective. -/
theorem bijective_iff_of_sub_eq_smul {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {u v w : M →ₗ[R] N} (h : u - v = f • w) : Bijective u ↔ Bijective v := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hv : v = u - f • w := by rw [← h, sub_sub_cancel]
    rw [hv]
    exact hM.bijective_sub_smul hf hu w
  · have hu : u = v + f • w := by rw [← h, add_sub_cancel]
    rw [hu]
    exact hM.bijective_add_smul hf hv w

end TauCeti.IsDerivedComplete

namespace IsAdicComplete

variable {R : Type*} [CommRing R] (I : Ideal R) {A : Type*} [Ring A] [Algebra R A]

/-- *Maximal ideals of a complete algebra contain the ideal.* Every maximal left ideal of an
{lean}`I`-adically complete {lean}`R`-algebra {lean}`A` contains the extension of {lean}`I`, since
that extension lies in the Jacobson radical of {lean}`A`. -/
theorem map_le_of_isMaximal [IsAdicComplete I A] (𝔫 : Ideal A) [𝔫.IsMaximal] :
    I.map (algebraMap R A) ≤ 𝔫 :=
  (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := A)).map_le_jacobson.trans
    (Ring.jacobson_le_of_isMaximal 𝔫)

end IsAdicComplete
