/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.SemiDirect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semidirect sums over an abelian ideal

Let $`K \rtimes_{\psi} L` be the semidirect sum of Lie algebras twisted by $`\psi`, a Lie algebra
morphism over $`R` from $`L` to the Lie algebra {name}`LieDerivation` of $`R`-derivations of $`K`
(Mathlib's {name}`LieAlgebra.SemiDirectSum`). When $`K` is abelian, the kernel of the projection
$`K \rtimes_{\psi} L \to L` is an abelian, hence solvable, ideal, so it lies in the radical. If
moreover some $`x : L` acts nontrivially on $`K`, that ideal is not central, so the semidirect sum
does not have central radical: over a field of characteristic zero, it is not reductive. This is the
Lie-algebra reason why groups such as the Euclidean motion groups $`\mathbb{R}^n \rtimes O(n)`,
$`n \ge 2`, are not reductive.

## Main declarations

* {forward}`LieAlgebra.SemiDirectSum.isLieAbelian_ker_projr`: for abelian $`K`, the kernel of
  $`\operatorname{projr} : K \rtimes_{\psi} L \to L` is abelian.
* {forward}`LieAlgebra.SemiDirectSum.ker_projr_le_radical`: that kernel lies in the radical.
* {forward}`LieAlgebra.SemiDirectSum.not_hasCentralRadical`: if $`\psi x y \ne 0` for some $`x` and
  $`y`, the semidirect sum does not have central radical.
-/

public section

namespace LieAlgebra.SemiDirectSum

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
  (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

variable [IsLieAbelian K]

/-- If {lean}`K` is abelian, the kernel of the projection {lean}`K ⋊⁅ψ⁆ L → L` is an abelian ideal.
-/
instance isLieAbelian_ker_projr : IsLieAbelian (projr ψ).ker :=
  -- Mathlib's `IsLieAbelian E.proj.ker` instance for a bundled extension `E`, applied to the
  -- extension built from the registered `IsExtension (inl ψ) (projr ψ)`. `IsExtension.extension`
  -- is a `@[simps]` structure whose `proj` field is the given `projr ψ`, so its kernel is
  -- definitionally `(projr ψ).ker`, which `inferInstanceAs` uses.
  inferInstanceAs (IsLieAbelian (IsExtension.extension (inferInstance :
    IsExtension (inl ψ) (projr ψ))).proj.ker)

/-- If {lean}`K` is abelian, the kernel of the projection {lean}`K ⋊⁅ψ⁆ L → L` is a solvable ideal,
so it lies in the radical. -/
theorem ker_projr_le_radical : (projr ψ).ker ≤ radical R (K ⋊⁅ψ⁆ L) :=
  -- `radical` is the `sSup` of `{I | IsSolvable I}`, so membership in that set is `IsSolvable`
  -- by definition (Mathlib's `center_le_radical` argues the same way; the named lemma
  -- `LieIdeal.solvable_iff_le_radical` needs `IsNoetherian`, which is not assumed here).
  le_sSup (show IsSolvable (projr ψ).ker from inferInstance)

/-- *A semidirect sum by a nontrivial action on an abelian Lie algebra does not have central
radical.* If {lean}`ψ x y ≠ 0`, the element $`(y, 0)` of the abelian ideal
$`\ker(\operatorname{projr})` does not commute with $`(0, x)`. -/
theorem not_hasCentralRadical {x : L} {y : K} (h : ψ x y ≠ 0) :
    ¬ HasCentralRadical R (K ⋊⁅ψ⁆ L) := by
  intro hc
  have hmem : (⟨y, 0⟩ : K ⋊⁅ψ⁆ L) ∈ center R (K ⋊⁅ψ⁆ L) := by
    rw [← hc.radical_eq_center]
    exact ker_projr_le_radical ψ ((mem_ker_projr ψ).mpr rfl)
  have hlie := (LieModule.mem_maxTrivSubmodule R (K ⋊⁅ψ⁆ L) (K ⋊⁅ψ⁆ L) _).mp hmem ⟨0, x⟩
  rw [lie_eq_mk, zero_eq_mk] at hlie
  apply h
  simpa only [trivial_lie_zero, map_zero, LieDerivation.zero_apply, zero_add, sub_zero] using
    congrArg SemiDirectSum.left hlie

end LieAlgebra.SemiDirectSum
