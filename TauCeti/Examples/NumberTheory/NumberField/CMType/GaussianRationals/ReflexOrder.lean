/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Order
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex order of $`\mathbb{Q}(i)` and the order of conductor three

This file checks the reflex-order API ({name}`TauCeti.CMType.reflexOrder`) on $`\mathbb{Q}(i)` with
the CM type $`\Phi = \{i \mapsto I\}` of
{module}`TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.ReflexOrder` (namespace
TauCeti.GaussianRationalsCMType), over its reflex field $`\mathbb{Q}(I)`.

For every order $`O` of $`\mathbb{Q}(i)` the reflex order $`R_{\Phi}` is the image of the ring of
integers of $`\mathbb{Q}(I)`
({forward (full := TauCeti.GaussianRationalsCMType.reflexOrder_Φ_eq_bot)}`reflexOrder_Φ_eq_bot`),
isomorphic to it by {name}`TauCeti.CMType.ringOfIntegersEquivReflexOrder`. The order
$`\mathbb{Z}[3i]` of conductor three
({forward (full := TauCeti.GaussianRationalsCMType.conductorThreeOrder)}`conductorThreeOrder`), made
of the $`m + 3 n i` with $`m, n \in \mathbb{Z}`
({forward (full := TauCeti.GaussianRationalsCMType.mem_conductorThreeOrder_iff)}`mem_conductorThreeOrder_iff`),
does not contain $`i`
({forward (full := TauCeti.GaussianRationalsCMType.ζ_notMem_conductorThreeOrder)}`ζ_notMem_conductorThreeOrder`),
so it is strictly smaller than the ring of integers $`\mathbb{Z}[i]`
({forward (full := TauCeti.GaussianRationalsCMType.conductorThreeOrder_lt_integralClosure)}`conductorThreeOrder_lt_integralClosure`);
its reflex order is nevertheless the same as that of $`\mathbb{Z}[i]`
({forward (full := TauCeti.GaussianRationalsCMType.reflexOrder_conductorThreeOrder)}`reflexOrder_conductorThreeOrder`).
The conductor of the input order is not visible in the reflex order of an imaginary quadratic field.
-/

public section

open NumberField

namespace TauCeti.GaussianRationalsCMType

/-- *The reflex order of $`\mathbb{Q}(i)` is the ring of integers of its reflex field.* For every
order {lean}`O` of $`\mathbb{Q}(i)`, the reflex order of $`\Phi = \{i \mapsto I\}` is the image of
$`\mathcal{O} \mathbb{Q}(I)`. -/
theorem reflexOrder_Φ_eq_bot {O : Subalgebra ℤ K} (hO : O ≤ integralClosure ℤ K) :
    Φ.reflexOrder Φ.reflexField O = ⊥ :=
  CMType.reflexOrder_eq_bot_of_coe_eq_singleton coe_Φ le_rfl hO

/-- The order $`\mathbb{Z}[3i]` of $`\mathbb{Q}(i)`, of conductor three. -/
noncomputable def conductorThreeOrder : Subalgebra ℤ K :=
  Algebra.adjoin ℤ {3 * ζ}

/-- *The elements of $`\mathbb{Z}[3i]`* are the $`m + 3 n i` with $`m, n \in \mathbb{Z}`. -/
theorem mem_conductorThreeOrder_iff {x : K} :
    x ∈ conductorThreeOrder ↔ ∃ m n : ℤ, x = m + 3 * n * ζ := by
  have hζ : ζ ^ 2 = -1 := φ.injective (by simp [φ_ζ])
  -- `(3i) ^ 2 = -9`, so `ℤ[3i]` is the `ℤ`-span of `1` and `3i`.
  have hu : (3 * ζ) ^ 2 ∈ Submodule.span ℤ {1, 3 * ζ} :=
    Submodule.mem_span_pair.2 ⟨-9, 0, by simp [Algebra.smul_def, mul_pow, hζ]; norm_num⟩
  rw [← Subalgebra.mem_toSubmodule, conductorThreeOrder,
    TauCeti.Algebra.toSubmodule_adjoin_singleton_eq_span_one_pair hu, Submodule.mem_span_pair]
  refine exists₂_congr fun m n ↦ ?_
  rw [eq_comm]
  simp only [Algebra.smul_def, eq_intCast, mul_one]
  ring_nf

/-- *$`i` does not lie in $`\mathbb{Z}[3i]`.* -/
theorem ζ_notMem_conductorThreeOrder : ζ ∉ conductorThreeOrder := by
  intro h
  obtain ⟨m, n, hmn⟩ := mem_conductorThreeOrder_iff.1 h
  -- Under `i ↦ I`, comparing imaginary parts gives `1 = 3 n`.
  have hI : Complex.I = m + 3 * n * Complex.I := by
    simpa only [map_add, map_mul, map_intCast, map_ofNat, φ_ζ] using congrArg φ hmn
  have him : (1 : ℝ) = 3 * n := by simpa using congrArg Complex.im hI
  have h3 : 1 = 3 * n := by exact_mod_cast him
  omega

/-- The order $`\mathbb{Z}[3i]` consists of algebraic integers. -/
theorem conductorThreeOrder_le_integralClosure : conductorThreeOrder ≤ integralClosure ℤ K :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2
    ((mem_integralClosure_iff ℤ K).2 (by
      -- `convert` matches the `ℤ`-algebra structure of `CyclotomicField` with the canonical one.
      convert (isIntegral_natCast 3).mul (isPrimitiveRoot_ζ.isIntegral (by norm_num)) using 2)))

/-- $`\mathbb{Z}[3i]` is strictly smaller than the ring of integers $`\mathbb{Z}[i]` of
$`\mathbb{Q}(i)`. -/
theorem conductorThreeOrder_lt_integralClosure : conductorThreeOrder < integralClosure ℤ K :=
  lt_of_le_of_ne conductorThreeOrder_le_integralClosure fun h ↦
    ζ_notMem_conductorThreeOrder (h ▸ isPrimitiveRoot_ζ.isIntegral (by norm_num))

/-- *The reflex order does not see the conductor.* The order $`\mathbb{Z}[3i]` of conductor three
and the ring of integers $`\mathbb{Z}[i]` of $`\mathbb{Q}(i)` have the same reflex order for
$`\Phi = \{i \mapsto I\}`. -/
theorem reflexOrder_conductorThreeOrder :
    Φ.reflexOrder Φ.reflexField conductorThreeOrder =
      Φ.reflexOrder Φ.reflexField (integralClosure ℤ K) := by
  rw [reflexOrder_Φ_eq_bot conductorThreeOrder_le_integralClosure, reflexOrder_Φ_eq_bot le_rfl]

end TauCeti.GaussianRationalsCMType
