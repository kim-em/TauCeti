/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import TauCeti.RingTheory.AdicCompletion.Exactness
import scripts.DocRoles

set_option doc.verso true

/-!
# Module adic completion vs. completion along an extended ideal

Let $`S` be a commutative $`R`-algebra, $`I` an ideal of $`R`, and $`M` an $`S`-module with an
instance of {name}`IsScalarTower` for $`R`, $`S` and $`M`. Since $`I^n \cdot \top` (in the
$`R`-submodules of $`M`) and $`(I S)^n \cdot \top` (in the $`S`-submodules of $`M`) agree as
$`R`-submodules ({name}`Submodule.restrictScalars_map_smul_eq`),
$`\operatorname{AdicCompletion}(I, M)` and $`\operatorname{AdicCompletion}(I S, M)` are
canonically $`R`-linearly isomorphic without Noetherian or finite-generation hypotheses. This
bridges module-level exactness with {name}`AdicCompletion.mapₐ`, yielding Artin–Rees injectivity
{forward}`AdicCompletion.mapₐ_ofId_injective`.

## Main definitions and results

* {forward}`AdicCompletion.mapAlgebraMapLinearEquiv`: an $`R`-linear equivalence from
  $`\operatorname{AdicCompletion}(I, M)` to $`\operatorname{AdicCompletion}(I S, M)`, characterized
  on arbitrary coordinates by
  {forward (full := AdicCompletion.val_mapAlgebraMapLinearEquiv)}`val_mapAlgebraMapLinearEquiv` and
  {forward (full := AdicCompletion.val_mapAlgebraMapLinearEquiv_symm)}`val_mapAlgebraMapLinearEquiv_symm`,
  on Cauchy sequences by
  {forward (full := AdicCompletion.val_mapAlgebraMapLinearEquiv_mk)}`val_mapAlgebraMapLinearEquiv_mk`
  and
  {forward (full := AdicCompletion.val_mapAlgebraMapLinearEquiv_symm_mk)}`val_mapAlgebraMapLinearEquiv_symm_mk`,
  and on {name}`AdicCompletion.of` by
  {forward (full := AdicCompletion.mapAlgebraMapLinearEquiv_of)}`mapAlgebraMapLinearEquiv_of` and
  {forward (full := AdicCompletion.mapAlgebraMapLinearEquiv_symm_of)}`mapAlgebraMapLinearEquiv_symm_of`.
* {forward}`AdicCompletion.mapAlgebraMapLinearEquiv_map_restrictScalars`,
  {forward}`AdicCompletion.mapAlgebraMapLinearEquiv_map_algebraLinearMap`, and
  {forward}`AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom`: naturality for $`S`-linear maps,
  the map {name}`Algebra.linearMap` from $`R` to $`S`, and $`R`-algebra homomorphisms.
* {forward}`AdicCompletion.mapₐ_ofId_injective`: injectivity of
  {name}`AdicCompletion.mapₐ` applied to {name}`Algebra.ofId` for a module-finite faithful extension
  $`S` of a Noetherian ring $`R`.
* {forward}`AdicCompletion.mapₐ_surjective`: surjectivity of {name}`AdicCompletion.mapₐ` applied to
  $`f` and $`hf` when $`f` is surjective modulo $`I'`
  and $`I' \le f(I)`, the image ideal ({name}`Ideal.map`).

## References

* N. Bourbaki, _Commutative Algebra_, Chapter III, §2, no. 6.
* H. Matsumura, _Commutative Ring Theory_, §8.
-/

public section

namespace AdicCompletion

section Module

variable {R : Type*} [CommRing R] (I : Ideal R) (S M : Type*) [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Completing an {lean}`S`-module {lean}`M` as an {lean}`R`-module along {lean}`I` is canonically
{lean}`R`-linearly isomorphic to completing {lean}`M` as an {lean}`S`-module along the extended
ideal {lean}`I.map (algebraMap R S)`. -/
noncomputable def mapAlgebraMapLinearEquiv :
    AdicCompletion I M ≃ₗ[R] AdicCompletion (I.map (algebraMap R S)) M :=
  let e (n : ℕ) :=
    Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
      ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
      (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
        Submodule.restrictScalars_top])
  { toFun := fun x ↦ ⟨fun n ↦ e n (x.val n), fun {m n} hmn ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have hx : x.val m = transitionMap I M hmn (x.val n) := (x.property hmn).symm
      simp [e, hx, ← ha]⟩
    invFun := fun y ↦ ⟨fun n ↦ (e n).symm (y.val n), fun {m n} hmn ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
      have hy : y.val m = transitionMap (I.map (algebraMap R S)) M hmn (y.val n) :=
        (y.property hmn).symm
      simp [e, hy, ← ha]⟩
    map_add' := fun x y ↦ ext fun n ↦ map_add (e n) (x.val n) (y.val n)
    map_smul' := fun r x ↦ ext fun n ↦ map_smul (e n) r (x.val n)
    left_inv := fun x ↦ ext fun n ↦ (e n).symm_apply_apply (x.val n)
    right_inv := fun y ↦ ext fun n ↦ (e n).apply_symm_apply (y.val n) }

/-- The {lean}`n`-th coordinate of {lean}`mapAlgebraMapLinearEquiv I S M x` transports
{lean}`x.val n` along {name}`Submodule.quotEquivOfEqRestrictScalars`. -/
@[simp] theorem val_mapAlgebraMapLinearEquiv (x : AdicCompletion I M) (n : ℕ) :
    (mapAlgebraMapLinearEquiv I S M x).val n =
      Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
        ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
        (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
          Submodule.restrictScalars_top]) (x.val n) :=
  (rfl)

/-- The {lean}`n`-th coordinate of {lean}`(mapAlgebraMapLinearEquiv I S M).symm y` transports
{lean}`y.val n` backward along {name}`Submodule.quotEquivOfEqRestrictScalars`. -/
@[simp] theorem val_mapAlgebraMapLinearEquiv_symm
    (y : AdicCompletion (I.map (algebraMap R S)) M) (n : ℕ) :
    ((mapAlgebraMapLinearEquiv I S M).symm y).val n =
      (Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
        ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
        (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
          Submodule.restrictScalars_top])).symm (y.val n) :=
  (rfl)

/-- On a Cauchy sequence {lean}`c`, the {lean}`n`-th coordinate of
{lean}`mapAlgebraMapLinearEquiv I S M (mk I M c)` is the class of {lean}`c n` modulo
{lean}`(I.map (algebraMap R S)) ^ n • (⊤ : Submodule S M)`. -/
theorem val_mapAlgebraMapLinearEquiv_mk (c : AdicCauchySequence I M) (n : ℕ) :
    (mapAlgebraMapLinearEquiv I S M (mk I M c)).val n = Submodule.Quotient.mk (c n) := by
  simp

/-- On a Cauchy sequence {lean}`c`, the {lean}`n`-th coordinate of
{lean}`(mapAlgebraMapLinearEquiv I S M).symm (mk (I.map (algebraMap R S)) M c)` is {lean}`c n` mod
$`I^n \cdot \top`.
-/
theorem val_mapAlgebraMapLinearEquiv_symm_mk
    (c : AdicCauchySequence (I.map (algebraMap R S)) M) (n : ℕ) :
    ((mapAlgebraMapLinearEquiv I S M).symm (mk (I.map (algebraMap R S)) M c)).val n =
      Submodule.Quotient.mk (c n) := by
  simp

/-- {name}`mapAlgebraMapLinearEquiv` commutes with {name}`AdicCompletion.of`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_of (m : M) :
    mapAlgebraMapLinearEquiv I S M (of I M m) = of (I.map (algebraMap R S)) M m :=
  ext fun _ ↦ by simp

/-- The inverse of {name}`mapAlgebraMapLinearEquiv` commutes with {name}`AdicCompletion.of`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_symm_of (m : M) :
    (mapAlgebraMapLinearEquiv I S M).symm (of (I.map (algebraMap R S)) M m) = of I M m :=
  ext fun _ ↦ by simp

/-- {name}`mapAlgebraMapLinearEquiv` commutes with completions of {lean}`S`-linear maps. -/
theorem mapAlgebraMapLinearEquiv_map_restrictScalars {N : Type*} [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[S] N) (x : AdicCompletion I M) :
    mapAlgebraMapLinearEquiv I S N (map I (f.restrictScalars R) x) =
      map (I.map (algebraMap R S)) f (mapAlgebraMapLinearEquiv I S M x) := by
  refine ext fun n ↦ ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  simp [← hm]

end Module

section Algebra

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
  (I : Ideal R)

/-- On an {lean}`R`-algebra {lean}`S`, {name}`mapAlgebraMapLinearEquiv` intertwines the module-level
completion of {lean}`Algebra.linearMap R S` with {lean}`AdicCompletion.mapₐ (Algebra.ofId R S)`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_map_algebraLinearMap (x : AdicCompletion I R) :
    mapAlgebraMapLinearEquiv I S S (map I (Algebra.linearMap R S) x) =
      mapₐ (Algebra.ofId R S)
        (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem (algebraMap R S) hx)) x := by
  refine ext_evalₐ fun n ↦ ?_
  rw [evalₐ_mapₐ, ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    ← factor_eval_eq_evalₐ I x ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    eval_apply, eval_apply, val_mapAlgebraMapLinearEquiv, map_val_apply]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hr, LinearMap.reduceModIdeal_apply, Submodule.quotEquivOfEqRestrictScalars_mk,
    ← Submodule.mkQ_apply, Submodule.factor_mk, ← Submodule.mkQ_apply, Submodule.factor_mk]
  simp

/-- An {lean}`R`-algebra homomorphism {lean}`f : S →ₐ[R] S'` maps {lean}`I.map (algebraMap R S)`
into {lean}`I.map (algebraMap R S')`, and {name}`mapAlgebraMapLinearEquiv` intertwines
{lean}`map I f.toLinearMap` with {lean}`mapₐ f`. -/
theorem mapAlgebraMapLinearEquiv_map_algHom (f : S →ₐ[R] S')
    (hf : I.map (algebraMap R S) ≤ (I.map (algebraMap R S')).comap f :=
      Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Ideal.mem_comap.mpr
        (Ideal.mem_comap.mpr ((f.commutes r).symm ▸ Ideal.mem_map_of_mem (algebraMap R S') hr)))
    (x : AdicCompletion I S) :
    mapAlgebraMapLinearEquiv I S' S' (map I f.toLinearMap x) =
      mapₐ f hf (mapAlgebraMapLinearEquiv I S S x) := by
  refine ext_evalₐ fun n ↦ ?_
  rw [evalₐ_mapₐ, ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    eval_apply, eval_apply, val_mapAlgebraMapLinearEquiv, val_mapAlgebraMapLinearEquiv,
    map_val_apply]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hs, LinearMap.reduceModIdeal_apply, Submodule.quotEquivOfEqRestrictScalars_mk,
    Submodule.quotEquivOfEqRestrictScalars_mk]
  simp [Ideal.Quotient.factor_mk]

/-- For a module-finite faithful extension {lean}`S` of a Noetherian ring {lean}`R` and any ideal
{lean}`I` of {lean}`R`, {lean}`AdicCompletion I R →ₐ[R] AdicCompletion (I.map (algebraMap R S)) S`
is injective. -/
theorem mapₐ_ofId_injective [FaithfulSMul R S] [IsNoetherianRing R] [Module.Finite R S]
    (hle : I ≤ (I.map (algebraMap R S)).comap (Algebra.ofId R S) :=
      fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem (algebraMap R S) hx)) :
    Function.Injective (mapₐ (Algebra.ofId R S) hle) := by
  let f := Algebra.linearMap R S
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective R S
  have hmap : Function.Injective (map I f) := map_injective_of_injective I hf
  have hcomp : ⇑(mapₐ (Algebra.ofId R S) hle) = ⇑(mapAlgebraMapLinearEquiv I S S) ∘ ⇑(map I f) :=
    funext fun x ↦ (mapAlgebraMapLinearEquiv_map_algebraLinearMap I x).symm
  exact hcomp ▸ (mapAlgebraMapLinearEquiv I S S).injective.comp hmap

/-- The map of completions {lean}`mapₐ f hf` is surjective when {lean}`f` is surjective modulo
{lean}`I'` and {lean}`I' ≤ I.map f`. -/
theorem mapₐ_surjective {I : Ideal S} {I' : Ideal S'} (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (hsurj : Function.Surjective (Ideal.Quotient.mk I' ∘ f)) (hI' : I' ≤ I.map f) :
    Function.Surjective (mapₐ f hf) := by
  obtain rfl : I' = I.map f := le_antisymm hI' (Ideal.map_le_iff_le_comap.mpr hf)
  let _ : Algebra S S' := f.toRingHom.toAlgebra
  have hmkQ : Function.Surjective
      ((I • ⊤ : Submodule S S').mkQ ∘ₗ Algebra.linearMap S S') := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, hs⟩ := hsurj (Ideal.Quotient.mk (I.map (f : S →+* S')) a)
    refine ⟨s, ?_⟩
    suffices f s - a ∈ I.map (f : S →+* S') by
      simpa [Submodule.Quotient.eq, Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra]
    exact Ideal.Quotient.eq.mp hs
  have hmap := map_surjective_of_mkQ_comp_surjective hmkQ
  have hcomp : ⇑(mapₐ f hf) =
      ⇑(mapAlgebraMapLinearEquiv I S' S') ∘ ⇑(map I (Algebra.linearMap S S')) :=
    funext fun x ↦ by
      rw [Function.comp_apply, mapAlgebraMapLinearEquiv_map_algebraLinearMap]
      exact mapₐ_congr (R₁ := R) (R₂ := S) (fun _ ↦ rfl) x
  exact hcomp ▸ (mapAlgebraMapLinearEquiv I S' S').surjective.comp hmap

end Algebra

end AdicCompletion
