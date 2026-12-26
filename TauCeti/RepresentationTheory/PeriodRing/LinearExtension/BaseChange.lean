/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
import TauCeti.LinearAlgebra.End.Aeval
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of linear extensions on Fontaine's period invariants

For a representation $`\rho : \operatorname{Representation}(R, G, V)` over an $`F`-algebra $`R`, a
free $`R`-algebra $`S` (with no finiteness hypothesis, covering infinite coefficient-field
extensions such as $`R = L`, $`S = \mathbb{Q}_p^{\mathrm{alg}}` for a finite extension
$`L/\mathbb{Q}_p`), and a period ring $`B` over $`F` with $`G`-invariant scalar subring $`E`, this
file shows how {name}`Representation.periodLinearExt` and annihilating polynomials behave under
scalar extension from $`R` to $`S`.

Using an $`R`-basis $`b_S` of $`S` indexed by $`\iota` (a {name}`Module.Basis`), the $`B`-linear
equivalence {name}`Representation.periodBaseChangeEquiv` $`B` $`b_S` from
$`B \otimes_{F} (S \otimes_{R} V)` to $`\iota \to_0 (B \otimes_{F} V)` intertwines
{forward_lean (ns := Representation)}`periodLinearExt` of any operator $`T_S` on
$`D_B(S \otimes_{R} V)` compatible with $`T` on $`D_B(V)` (in particular
{forward_lean (ns := Representation)}`periodInvariantsEnd` of
$`\varphi \otimes \operatorname{baseChange}_S(f)`) with the coordinatewise
{forward_lean (ns := Representation)}`periodLinearExt` of $`T`. For $`P \in R[X]`,
{name}`Polynomial.map` ({name}`algebraMap` $`R` $`S`) $`P` annihilates the linear extension on
$`S \otimes_{R} V` if and only if $`P` annihilates it on $`V` (provided $`\iota` is nonempty).

## Main results

* {forward}`Representation.periodInvariantsBaseChangeEquiv_periodInvariantsEnd`: coordinatewise
  action of {forward_lean (ns := Representation)}`periodInvariantsEnd` for $`\varphi \otimes f_S`
  (with $`f_S` the base change {name}`LinearMap.baseChange` of $`f` to $`S`) on
  $`D_B(S \otimes_{R} V)`.
* {forward}`Representation.periodBaseChangeEquiv_comp_periodLinearExt`,
  {forward}`Representation.periodBaseChangeEquiv_periodLinearExt_apply`,
  {forward}`Representation.periodBaseChangeEquiv_periodLinearExt_periodInvariantsEnd`: compatibility
  of {forward_lean (ns := Representation)}`periodLinearExt` with scalar extension.
* {forward}`Representation.periodBaseChangeEquiv_eval₂_periodLinearExt`,
  {forward}`Representation.eval₂_map_periodLinearExt_baseChange_eq_zero_iff`: preservation and
  reflection of annihilating polynomials under scalar extension.

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009).
* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) at commit
  [647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe)
  (Apache 2.0, Copyright 2026 Anthropic, PBC),
  [src/Lib/PadicHodge/Crystalline/Regularity.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicHodge/Crystalline/Regularity.lean).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G R S V ι : Type*} (B E : Type*) [Field F] [CommRing B] [Algebra F B]
  [CommSemiring R] [Algebra F R] [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- {name}`periodInvariantsBaseChangeEquiv` intertwines {name}`periodInvariantsEnd` of
$`\varphi \otimes \operatorname{baseChange}_S(f)` with the coordinatewise
{name}`periodInvariantsEnd` of $`\varphi \otimes f`. -/
theorem periodInvariantsBaseChangeEquiv_periodInvariantsEnd (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (φ : B →ₐ[F] B) (f : Module.End R V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι) :
    periodInvariantsBaseChangeEquiv B E bS ρ
        (((ρ.baseChange S).restrictScalars F).periodInvariantsEnd B E φ
          ((f.baseChange S).restrictScalars F) hφE
          (fun _ hx ↦ tensorMap_baseChange_mem_periodInvariants B E bS ρ φ f hmem hx) x) i =
      (ρ.restrictScalars F).periodInvariantsEnd B E φ (f.restrictScalars F) hφE hmem
        (periodInvariantsBaseChangeEquiv B E bS ρ x i) := by
  ext
  simp

/-- Elementwise compatibility of {name}`periodLinearExt` with {name}`periodBaseChangeEquiv`. -/
theorem periodBaseChangeEquiv_periodLinearExt_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S y) i =
      (ρ.restrictScalars F).periodLinearExt B E hbij T (periodBaseChangeEquiv B bS y i) :=
  LinearMap.congr_fun
    (((ρ.baseChange S).restrictScalars F).comp_periodLinearExt_eq hbijS hbij
      (ψ := (FunLike.evalLinearMap B _ i).comp (periodBaseChangeEquiv B bS).toLinearMap)
      (fun x ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ]
        exact (periodInvariantsBaseChangeEquiv B E bS ρ x i).prop)
      fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ, hT x i]) y

/-- If {lean}`T_S` on $`D_B(S \otimes_{R} V)` corresponds coordinatewise to {lean}`T` on $`D_B(V)`
under {name}`periodInvariantsBaseChangeEquiv`, then {name}`periodBaseChangeEquiv` intertwines their
{lean}`B`-linear extensions on $`B \otimes_{F} (S \otimes_{R} V)` and {lean}`ι →₀ (B ⊗[F] V)`. -/
theorem periodBaseChangeEquiv_comp_periodLinearExt (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i)) :
    (periodBaseChangeEquiv B bS).toLinearMap ∘ₗ
        ((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S =
      Finsupp.mapRange.linearMap ((ρ.restrictScalars F).periodLinearExt B E hbij T) ∘ₗ
        (periodBaseChangeEquiv B bS).toLinearMap :=
  LinearMap.ext fun y ↦ Finsupp.ext fun i ↦
    periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS T T_S hT y i

/-- The {lean}`B`-linear extension of $`\varphi \otimes \operatorname{baseChange}_S(f)` on
$`B \otimes_{F} (S \otimes_{R} V)` corresponds coordinatewise under {name}`periodBaseChangeEquiv` to
the {lean}`B`-linear extension of $`\varphi \otimes f` on $`B \otimes_{F} V`. -/
theorem periodBaseChangeEquiv_periodLinearExt_periodInvariantsEnd (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End R V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS
          (((ρ.baseChange S).restrictScalars F).periodInvariantsEnd B E φ
            ((f.baseChange S).restrictScalars F) hφE
            (fun _ hx ↦ tensorMap_baseChange_mem_periodInvariants B E bS ρ φ f hmem hx)) y) i =
      (ρ.restrictScalars F).periodLinearExt B E hbij
        ((ρ.restrictScalars F).periodInvariantsEnd B E φ (f.restrictScalars F) hφE hmem)
        (periodBaseChangeEquiv B bS y i) :=
  periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS _ _
    (periodInvariantsBaseChangeEquiv_periodInvariantsEnd B E bS ρ φ f hφE hmem) y i

/-- {name}`periodBaseChangeEquiv` intertwines evaluation of {lean}`P.map (algebraMap R S)` at the
linear extension on $`S \otimes_{R} V` with coordinatewise evaluation of {lean}`P` at the linear
extension on {lean}`V`. -/
theorem periodBaseChangeEquiv_eval₂_periodLinearExt (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (P : Polynomial R) (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (Polynomial.eval₂
          ((Module.End.baseChangeHom F B (S ⊗[R] V)).comp (Algebra.lsmul F F (S ⊗[R] V))).toRingHom
          (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S)
          (P.map (algebraMap R S)) y) i =
      Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P (periodBaseChangeEquiv B bS y i) := by
  rw [Polynomial.eval₂_map]
  simpa [Polynomial.map_id] using LinearMap.congr_fun
    (LinearMap.comp_eval₂_eq_eval₂_map_comp
      ((FunLike.evalLinearMap B _ i).comp (periodBaseChangeEquiv B bS).toLinearMap)
      (LinearMap.ext fun z ↦
        periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS T T_S hT z i)
      (φ := RingHom.id R)
      (c := (((Module.End.baseChangeHom F B (S ⊗[R] V)).comp
        (Algebra.lsmul F F (S ⊗[R] V))).toRingHom).comp (algebraMap R S))
      (c' := ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom)
      (fun r ↦ LinearMap.ext fun z ↦
        periodBaseChangeEquiv_lsmul_baseChange_algebraMap B bS r z i) P) y

/-- For a nonempty {lean}`R`-basis {lean}`bS` of {lean}`S`, a polynomial $`P \in R[X]` mapped to
$`S[X]` annihilates the linear extension of {lean}`T_S` on $`B \otimes_{F} (S \otimes_{R} V)` if and
only if {lean}`P` annihilates the linear extension of {lean}`T` on $`B \otimes_{F} V`. -/
theorem eval₂_map_periodLinearExt_baseChange_eq_zero_iff [Nonempty ι] (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (P : Polynomial R) :
    Polynomial.eval₂
        ((Module.End.baseChangeHom F B (S ⊗[R] V)).comp (Algebra.lsmul F F (S ⊗[R] V))).toRingHom
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S)
        (P.map (algebraMap R S)) = 0 ↔
      Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hy := periodBaseChangeEquiv_eval₂_periodLinearExt B E bS ρ hbij hbijS T T_S hT P
      ((periodBaseChangeEquiv B bS).symm (Finsupp.single i y)) i
    simp only [h, LinearMap.zero_apply, map_zero, zero_apply,
      LinearEquiv.apply_symm_apply, Finsupp.single_eq_same] at hy
    exact hy.symm
  · intro h
    refine LinearMap.ext fun y ↦ (periodBaseChangeEquiv B bS).injective (Finsupp.ext fun i ↦ ?_)
    rw [periodBaseChangeEquiv_eval₂_periodLinearExt B E bS ρ hbij hbijS T T_S hT, h]
    simp

end Representation
