/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Exponential
public import TauCeti.RingTheory.Nilpotent.BaseChangeAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Root subgroup actions on base changes of Kostant-stable additive subgroups

Let $`L` be a Lie algebra over $`\mathbb{Q}`, and let
$`U_{\mathbb{Z}} = \operatorname{kostantForm}(e, h)` be the Kostant integral form in
$`\operatorname{UniversalEnvelopingAlgebra}(\mathbb{Q}, L)`. When $`M \le V` is stable under
$`\rho(U_{\mathbb{Z}})`, every divided power of $`\rho(e_i)` preserves $`M`, since those divided
powers lie in $`U_{\mathbb{Z}}`.

Combining this with the generic base-change exponential from
{module}`TauCeti.RingTheory.Nilpotent.BaseChangeAction`, we obtain the additive one-parameter action
of an arbitrary commutative ring $`R` on $`R \otimes_{\mathbb{Z}} M` attached to each root vector
$`e_i` whose image $`\rho(e_i)` is nilpotent.

## Main definitions and results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.baseChangeKostantExpHom`: the root-vector
  one-parameter subgroup on an arbitrary base change of a Kostant-stable additive subgroup for each
  root vector whose image is nilpotent.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.baseChangeKostantExpHom_toLinearMap`: its underlying
  linear map is the base-changed exponential.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.coe_baseChangeKostantExpHom`: coercing the
  base-changed Kostant root subgroup to a function yields the base-changed exponential.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §§26--27.
* R. W. Carter, _Simple Groups of Lie Type_, §4.4.
-/

public section

namespace TauCeti

open TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v w

-- Match tensor products to the explicit `ℤ`-algebra instance supplied by a value-ring object.
attribute [local instance high] Algebra.toModule

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {R : Type v} [CommRing R] [Algebra ℤ R]
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type w} {κ : Type*}

/-- The root-vector one-parameter subgroup on an arbitrary base change of a Kostant-stable
additive subgroup, for a root vector whose image is nilpotent.

For each commutative ring {lean}`R`, the parameter $`t : R` acts on $`R \otimes_{\mathbb{Z}} M`
through the integral divided-power polynomial of $`\rho(e_i)`. This is the ring-valued action that
underlies the root subgroup map attached to $`e_i` in the Chevalley--Demazure construction. -/
noncomputable def baseChangeKostantExpHom (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) (i : ι)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)))) :
    Multiplicative R →* (R ⊗[ℤ] M ≃ₗ[R] R ⊗[ℤ] M) :=
  baseChangeExpHom (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M
    (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hv) hnil

/-- The underlying linear map of the base-changed Kostant root subgroup is the integral
divided-power exponential. -/
@[simp]
theorem baseChangeKostantExpHom_toLinearMap (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) (i : ι)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (t : Multiplicative R) :
    (baseChangeKostantExpHom e h ρ M hM i hnil t).toLinearMap =
      baseChangeExp (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hv)
        (Multiplicative.toAdd t) :=
  baseChangeExpHom_toLinearMap _ _ _ _ _

/-- Coercing the base-changed Kostant root subgroup to a function yields the base-changed
exponential. -/
@[simp]
theorem coe_baseChangeKostantExpHom (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) (i : ι)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (t : Multiplicative R) :
    ⇑(baseChangeKostantExpHom e h ρ M hM i hnil t) =
      ⇑(baseChangeExp (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M
        (fun n _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hv)
        (Multiplicative.toAdd t)) :=
  coe_baseChangeExpHom _ _ _ _ _

end UniversalEnvelopingAlgebra

end TauCeti
