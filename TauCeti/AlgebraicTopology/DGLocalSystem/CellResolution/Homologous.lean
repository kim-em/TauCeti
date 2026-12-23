/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Brown's resolution criterion depends only on the class of the attaching cycle

Let $`x` be an $`n`-cycle of the chains $`C_*(\Omega_b B; R)` on the Moore loops, and
$`\operatorname{cycleCellCocycle}(R, n, x)` the cocycle of an $`(n + 1)`-cell attached along it,
with free module $`K = C_*(\Omega_b B; R) e_0 \oplus C_*(\Omega_b B; R) e_1` and $`D e_1 = x e_0`.
Its augmentation is a quasi-isomorphism onto $`R` as soon as right multiplication by $`x` is
injective on homology and every cycle of augmentation zero is a right multiple of $`x` up to a
boundary ({name}`TauCeti.exists_cycleCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`).

These two conditions only see the homology class of $`x` up to a unit: they hold for every cycle
$`x' = a x + d y` with $`a` a unit of $`R` as soon as they hold for $`x`. The product of a cycle
$`\beta` with the boundary $`d y` is a boundary
({name}`TauCeti.IsDGLeftModule.smul_mem_range_of_map_eq_zero`), so $`\beta x'` and $`a \beta x`
differ by a boundary. So the module of the cell attached along $`x'` is again a resolution of $`R`
({forward}`TauCeti.exists_cycleCellCocycle_differential_eq_of_eq_smul_add`).

This is how a twisting cocycle on two generators whose entry is only known up to homology is
compared with Brown's cocycle. For the height function on the sphere $`S^n` the entry of the
Barraud–Cornea cocycle from the north to the south pole is the evaluation into loops of a
fundamental cycle of the trajectory space $`S^{n-1}`, while Brown's cocycle of the sphere attaches
its top cell along the attaching cycle
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution")}`TauCeti.sphereAttachingChain`.

## Main results

* {forward}`TauCeti.exists_cycleCellCocycle_differential_eq_of_eq_smul_add`: if the module of the
  cell attached along $`x` satisfies the resolution criterion, every cycle of augmentation zero of
  the module of the cell attached along $`a x + d y`, for a unit $`a`, is a boundary.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4.
-/

public noncomputable section

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-- *Brown's resolution criterion depends only on the class of the attaching cycle up to a unit.*
Suppose that right multiplication by the cycle {lean}`x` of augmentation zero is injective on
homology and that every cycle of augmentation zero is a right multiple of {lean}`x` by a cycle up to
a boundary, as for the attaching cycle of a sphere. Let $`x' = a x + d y` be an {lean}`n`-cycle with
{lean}`a` a unit of {lean}`R`. Then every cycle of the free module of
{lean}`TauCeti.cycleCellCocycle R n x'` whose augmentation vanishes is a boundary: the cell attached
along {lean}`x'` also gives a resolution of {lean}`R`. -/
theorem exists_cycleCellCocycle_differential_eq_of_eq_smul_add {x : loopChainAlgebra B b R}
    (hεx : loopChainAugmentation B b R x = 0)
    (hinj : ∀ β w : loopChainAlgebra B b R,
      cubicalChainDifferential (MooreLoopSpace B b) R β = 0 →
      cubicalChainDifferential (MooreLoopSpace B b) R w = β * x →
      ∃ γ, cubicalChainDifferential (MooreLoopSpace B b) R γ = β)
    (hsurj : ∀ α : loopChainAlgebra B b R,
      cubicalChainDifferential (MooreLoopSpace B b) R α = 0 →
      loopChainAugmentation B b R α = 0 → ∃ β w : loopChainAlgebra B b R,
        cubicalChainDifferential (MooreLoopSpace B b) R β = 0 ∧
        β * x + cubicalChainDifferential (MooreLoopSpace B b) R w = α)
    {a : R} (ha : IsUnit a) {y : loopChainAlgebra B b R} {n : ℕ} {x' : loopChainAlgebra B b R}
    (hx' : x' ∈ cubicalChainGrading (MooreLoopSpace B b) R (-(n : ℤ)))
    (hdx' : cubicalChainDifferential (MooreLoopSpace B b) R x' = 0)
    (hxy : x' = a • x + cubicalChainDifferential (MooreLoopSpace B b) R y)
    {u : Unit ⊕ Unit →₀ loopChainAlgebra B b R}
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R)
      (cycleCellCocycle R n x' hx' hdx').m u = 0)
    (hε : loopCellAugmentation B b R u = 0) :
    ∃ v, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R)
      (cycleCellCocycle R n x' hx' hdx').m v = u := by
  set d := cubicalChainDifferential (MooreLoopSpace B b) R
  obtain ⟨a, rfl⟩ := ha
  -- A cycle `β` times the boundary `d y` is a boundary `d c`.
  have hcyc {β : loopChainAlgebra B b R} (hβ : d β = 0) : ∃ c, d c = β * d y :=
    (loopChain_isDGAlgebra B b R).isDGLeftModule.smul_mem_range_of_map_eq_zero hβ
      (LinearMap.mem_range_self d y)
  have hinv (p : loopChainAlgebra B b R) : a⁻¹.val • a.val • p = p := inv_smul_smul a p
  refine exists_cycleCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero hx' hdx'
    (by rw [hxy, map_add, map_smul, hεx, smul_zero, DGAlgAugmentation.map_d, add_zero])
    (fun β w hβ hw ↦ ?_) (fun α hα hεα ↦ ?_) hu hε
  · -- `β x' = a β x + d c`, so `β x` is the boundary of `a⁻¹ (w - c)`.
    obtain ⟨c, hc⟩ := hcyc hβ
    refine hinj β (a⁻¹.val • (w - c)) hβ ?_
    rw [map_smul, map_sub, hw, hc, ← mul_sub, hxy, add_sub_cancel_right, mul_smul_comm, hinv]
  · -- `α = β x + d w = (a⁻¹ β) x' + d (w - a⁻¹ c)`.
    obtain ⟨β, w, hβ, hβw⟩ := hsurj α hα hεα
    obtain ⟨c, hc⟩ := hcyc hβ
    refine ⟨a⁻¹.val • β, w - a⁻¹.val • c, by
      rw [map_smul, hβ]; exact smul_zero (M := R) (A := loopChainAlgebra B b R) _, ?_⟩
    rw [map_sub, map_smul, hc, hxy, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hinv,
      ← hβw]
    abel

end TauCeti
