/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.Units
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sections

set_option doc.verso true

/-!
# Cartier transition units for toric divisors

On a common face of two cones, the difference of the Cartier weights gives a monomial unit in
the face ring. Multiplication by this unit changes the local frame of the divisor section
module. These units are compatible with changes of coefficients and satisfy the cocycle law
on triple overlaps.

## References

* D. Cox, J. Little and H. Schenck, _Toric Varieties_, Proposition 4.2.6 and Theorem 4.2.8.
* W. Fulton, _Introduction to Toric Varieties_, §3.3.
-/

public section

open AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric.Fan

section TransitionUnits

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {N V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- The overlap transition unit $`\chi^{m - n}` in $`R[(\sigma \sqcap \tau)^v]^x` relating a Cartier
frame {lean}`m` on {lean}`σ` to a Cartier frame {lean}`n` on {lean}`τ`. -/
noncomputable def cartierTransitionUnit (R : Type*) [CommSemiring R] {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ :=
  let u : AddUnits (dualSemigroup Φ.lattice (σ ⊓ τ).val) :=
    AddUnits.mkOfAddEqZero ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩
      ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ (by ext x; simp)
  AddMonoidAlgebra.unitsSingle (1, Multiplicative.ofAdd u)

/-- The underlying monomial of {name}`cartierTransitionUnit`. -/
@[simp]
theorem val_cartierTransitionUnit {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    ((cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)) =
      single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1 := by
  simp [cartierTransitionUnit]

/-- The underlying monomial of the inverse of {name}`cartierTransitionUnit`. -/
@[simp]
theorem val_inv_cartierTransitionUnit {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (((cartierTransitionUnit R hm hn)⁻¹ : (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ) :
        affineChartRing R Φ.lattice (σ ⊓ τ).val) =
      single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1 := by
  simp [cartierTransitionUnit]
  rfl

/-- Comparing a Cartier frame with itself yields the identity transition unit. -/
@[simp]
theorem cartierTransitionUnit_self {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → m ρ.primitiveGenerator = -a ρ) :
    cartierTransitionUnit R hm hn = 1 := by
  ext1
  have h0 : (⟨m - m, sub_mem_dualSemigroup_inf hm hn⟩ :
      dualSemigroup Φ.lattice (σ ⊓ τ).val) = 0 := by ext x; simp
  simp only [Units.val_one, val_cartierTransitionUnit]
  rw [h0, ← AddMonoidAlgebra.one_def]

/-- Change of coefficient rings carries {lean}`cartierTransitionUnit R hm hn` to
{lean}`cartierTransitionUnit S hm hn`. -/
@[simp]
theorem unitsMap_mapRingHom_cartierTransitionUnit (φ : R →+* S) {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    Units.map (AddMonoidAlgebra.mapRingHom (dualSemigroup Φ.lattice (σ.val ⊓ τ.val)) φ :
        affineChartRing R Φ.lattice (σ.val ⊓ τ.val) →* affineChartRing S Φ.lattice (σ.val ⊓ τ.val))
        (cartierTransitionUnit R hm hn) =
      cartierTransitionUnit S hm hn := by
  ext1; simp [AddMonoidAlgebra.mapRingHom_single]

end TransitionUnits

section OverlapAlgebra

variable (R : Type*) [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- *Triple-overlap cocycle identity*: on any cone {lean}`δ` contained in the pairwise overlaps of
{lean}`σ`, {lean}`τ`, {lean}`υ`, the transition units satisfy
$`g_{\sigma\tau} \cdot g_{\tau\upsilon} = g_{\sigma\upsilon}`. -/
theorem cartierTransitionUnit_cocycle {σ τ υ δ : Φ.cones} {a : Φ.Ray → ℤ} {m n k : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hk : ∀ ρ : Φ.Ray, ρ.toCone ≤ υ → k ρ.primitiveGenerator = -a ρ)
    (hστ : δ ≤ σ ⊓ τ) (hτυ : δ ≤ τ ⊓ υ) :
    Units.map
        (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (σ ⊓ τ).property δ.property hστ)).toMonoidHom'
        (cartierTransitionUnit R hm hn) *
      Units.map
        (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (τ ⊓ υ).property δ.property hτυ)).toMonoidHom'
        (cartierTransitionUnit R hn hk) =
      Units.map (faceAffineChartRingMap R Φ.lattice
          (Φ.isFaceOf_of_le (σ ⊓ υ).property δ.property
            (le_inf (hστ.trans inf_le_left) (hτυ.trans inf_le_right)))).toMonoidHom'
        (cartierTransitionUnit R hm hk) := by
  ext1
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  simp [AlgHom.toMonoidHom']

/-- On an overlap cone $`\delta \le \sigma \sqcap \tau`, passing between restricted Cartier frames
multiplies by the transition unit $`\chi^{m - n}`. -/
theorem
  coneDivisorSectionsCartierEquiv_symm_coneDivisorSectionsRestrict_coneDivisorSectionsCartierEquiv
    {σ τ δ : Φ.cones}
    {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hδ : δ ≤ σ ⊓ τ) (x : affineChartRing R Φ.lattice σ.val) :
    (coneDivisorSectionsCartierEquiv (R := R)
        (fun ρ hρ ↦ hn ρ (hρ.trans (hδ.trans inf_le_right)))).symm
        (Φ.coneDivisorSectionsRestrict (hδ.trans inf_le_left) a
          (coneDivisorSectionsCartierEquiv (R := R) hm x)) =
      faceAffineChartRingMap R Φ.lattice (Φ.isFaceOf_of_le σ.property δ.property
        (hδ.trans inf_le_left)) x *
        faceAffineChartRingMap R Φ.lattice (Φ.isFaceOf_of_le (σ ⊓ τ).property δ.property hδ)
          (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val) := by
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hmul := AddMonoidAlgebra.mapDomain_mul (dualSemigroup Φ.lattice δ.val).subtype (R := R)
  simp only [AddSubmonoid.coe_subtype] at hmul
  simp [hmul, mul_assoc, sub_eq_add_neg]

end OverlapAlgebra

end TauCeti.Toric.Fan
