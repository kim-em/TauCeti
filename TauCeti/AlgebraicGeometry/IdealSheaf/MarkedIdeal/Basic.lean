/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.MarkedIdeal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalk-order threshold loci of ideal sheaves for marked ideals

{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.cosupport)}`IdealSheafData.cosupport`
extends the positive-mark threshold condition of the ring-level
{name}`TauCeti.MarkedIdeal.cosupport` to arbitrary schemes and also allows mark zero. On an affine
chart,
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mem_cosupport_iff_orderAt)}`IdealSheafData.mem_cosupport_iff_orderAt`
computes membership using the order of the ideal of sections at the corresponding prime, and
{forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mem_cosupport_iff_mem_cosupport_of_mem)}`IdealSheafData.mem_cosupport_iff_mem_cosupport_of_mem`
identifies it with ring-level cosupport membership for positive marks (cf. Bierstone–Milman,
_Canonical desingularization in characteristic zero_, §§4.1–4.2).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- The set of points of {lean}`X` where the stalk order of {lean}`I` is at least the mark
{lean}`d`. The zero mark imposes no order condition. -/
def cosupport (I : X.IdealSheafData) (d : ℕ) : Set X :=
  {x | (d : ℕ∞) ≤ I.stalkOrder x}

/-- The defining stalk-order threshold locus of {name}`IdealSheafData.cosupport`.
Use the membership and special-mark equations for simplification without unfolding. -/
theorem cosupport_def (I : X.IdealSheafData) (d : ℕ) :
    I.cosupport d = {x | (d : ℕ∞) ≤ I.stalkOrder x} := (rfl)

/-- Membership in {lean}`I.cosupport d` is the stalk order inequality with threshold {lean}`d`. -/
@[simp]
theorem mem_cosupport_iff (I : X.IdealSheafData) (d : ℕ) (x : X) :
    x ∈ I.cosupport d ↔ (d : ℕ∞) ≤ I.stalkOrder x := (Iff.rfl)

/-- On an affine chart {lean}`U`, membership in {lean}`I.cosupport d` is the order inequality
for the ideal of sections at the corresponding prime. This is not {attr}`@[simp]` because
the chart {lean}`U` cannot be inferred from the left-hand side. -/
theorem mem_cosupport_iff_orderAt (I : X.IdealSheafData) (d : ℕ) (U : X.affineOpens)
    {x : X} (hxU : x ∈ U.val) :
    x ∈ I.cosupport d ↔ (d : ℕ∞) ≤ (I.ideal U).orderAt (U.property.primeIdealOf ⟨x, hxU⟩) := by
  rw [mem_cosupport_iff, I.stalkOrder_eq_orderAt U x hxU]

/-- At a positive mark, cosupport membership on an affine chart agrees with membership in the
{name}`TauCeti.MarkedIdeal.cosupport` of the ideal of sections. This is not {attr}`@[simp]` because
the chart {lean}`U` cannot be inferred from the left-hand side. -/
theorem mem_cosupport_iff_mem_cosupport_of_mem (I : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (U : X.affineOpens) {x : X} (hxU : x ∈ U.val) :
    x ∈ I.cosupport d ↔
      U.property.primeIdealOf ⟨x, hxU⟩ ∈
        (⟨I.ideal U, d, hd⟩ : TauCeti.MarkedIdeal _).cosupport := by
  rw [I.mem_cosupport_iff_orderAt d U hxU, TauCeti.MarkedIdeal.mem_cosupport_iff]

/-- Increasing the mark can only shrink the cosupport of an ideal sheaf. -/
theorem cosupport_antitone (I : X.IdealSheafData) : Antitone I.cosupport := by
  intro d e hde x hx
  have hdeENat : (d : ℕ∞) ≤ e := by exact_mod_cast hde
  exact (I.mem_cosupport_iff d x).2 (hdeENat.trans ((I.mem_cosupport_iff e x).1 hx))

/-- Enlarging the ideal sheaf can only shrink its cosupport at a fixed mark. -/
theorem cosupport_anti {I J : X.IdealSheafData} (h : I ≤ J) (d : ℕ) :
    J.cosupport d ⊆ I.cosupport d := by
  intro x hx
  exact (I.mem_cosupport_iff d x).2 (((J.mem_cosupport_iff d x).1 hx).trans (stalkOrder_anti h x))

/-- The cosupport of the sum of two ideal sheaves at a fixed mark is the intersection
of their cosupports at that mark. -/
@[simp]
theorem cosupport_sup (I J : X.IdealSheafData) (d : ℕ) :
    (I ⊔ J).cosupport d = I.cosupport d ∩ J.cosupport d := by
  ext x
  simp only [Set.mem_inter_iff, mem_cosupport_iff, stalkOrder_sup, le_min_iff]

/-- If $`I \le P^d`, then the support of {lean}`P` lies in the cosupport of {lean}`I` at mark
{lean}`d`: the order of {lean}`I` is at least {lean}`d` at every point of $`V(P)`. -/
theorem support_subset_cosupport_of_le_pow {I P : X.IdealSheafData} {d : ℕ} (h : I ≤ P ^ d) :
    (P.support : Set X) ⊆ I.cosupport d := by
  intro x hx
  rw [mem_cosupport_iff]
  calc (d : ℕ∞) = d • 1 := by simp
    _ ≤ d • P.stalkOrder x := nsmul_le_nsmul_right ((P.one_le_stalkOrder_iff x).mpr hx) d
    _ ≤ (P ^ d).stalkOrder x := P.nsmul_stalkOrder_le_stalkOrder_pow d x
    _ ≤ I.stalkOrder x := stalkOrder_anti h x

/-- The zero ideal sheaf has full {name}`cosupport` at every mark. -/
@[simp]
theorem cosupport_bot (d : ℕ) : (⊥ : X.IdealSheafData).cosupport d = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, stalkOrder_bot, le_top, Set.mem_univ]

/-- Every ideal sheaf has full {name}`cosupport` at mark zero. -/
@[simp]
theorem cosupport_zero (I : X.IdealSheafData) : I.cosupport 0 = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_zero, zero_le, Set.mem_univ]

/-- At mark one, the cosupport of an ideal sheaf is its support. -/
@[simp]
theorem cosupport_one (I : X.IdealSheafData) : I.cosupport 1 = I.support := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_one, one_le_stalkOrder_iff, SetLike.mem_coe]

/-- The unit ideal sheaf has empty {name}`cosupport` at any positive mark {lean}`d`. -/
@[simp]
theorem cosupport_top {d : ℕ} (hd : 0 < d) : (⊤ : X.IdealSheafData).cosupport d = ∅ := by
  have hdENat : (0 : ℕ∞) < d := by exact_mod_cast hd
  ext x
  simp only [mem_cosupport_iff, stalkOrder_top, not_le.mpr hdENat, Set.mem_empty_iff_false]

end AlgebraicGeometry.Scheme.IdealSheafData
