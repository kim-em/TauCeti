/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms preserving a product form

On a product $`M \times N` of manifolds carrying two-forms $`\sigma` and $`\tau`, this file
describes the diffeomorphisms preserving the product form $`pr_1\cdot\sigma + pr_2\cdot\tau`
({name}`TauCeti.SmoothTwoForm.prod`).

* *Product maps.* The determination of the factors of a product form by the form
  ({name}`TauCeti.SmoothTwoForm.prod_inj`, for nonempty factors) shows that a product $`f \times g`
  of diffeomorphisms preserves $`pr_1\cdot\sigma + pr_2\cdot\tau` exactly when $`f` preserves
  $`\sigma` and $`g` preserves $`\tau`
  ({forward}`TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`): pulling back
  along $`f \times g` gives the product form of the pullbacks.
* *The factor swap.* Exchanging the factors pulls $`pr_1\cdot\tau + pr_2\cdot\sigma` on
  $`N \times M` back to $`pr_1\cdot\sigma + pr_2\cdot\tau` on $`M \times N`
  ({name}`TauCeti.SmoothTwoForm.mpullback_prodComm_prod`). So on $`M \times M` the swap
  $`(x, y) \mapsto (y, x)` preserves $`pr_1\cdot\sigma + pr_2\cdot\sigma`
  ({forward}`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`): when both factors
  carry the same area form (e.g. $`a \cdot \omega_{FS}` on each sphere of $`S^2 \times S^2`), the
  swap is a symplectomorphism exchanging the two rulings.
* *The homologically trivial part.* For a compact connected oriented manifold $`M` of positive
  dimension $`n`, the swap acts nontrivially on $`H_n(M \times M; \mathbb{Z})`, so the
  diffeomorphisms preserving $`pr_1\cdot\sigma + pr_2\cdot\sigma` and acting trivially on
  $`H_n(M \times M; \mathbb{Z})` form a proper subgroup of all diffeomorphisms preserving it
  ({forward (full := TauCeti.HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self)}`HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`).
  For an equal-area form on $`S^2 \times S^2` this is the proper inclusion of Gromov's group $`G_0`
  in the symplectomorphism group.

## Main results

* {forward}`TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`: a product of
  diffeomorphisms preserves the product form exactly when each factor preserves its form.
* {forward}`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`: the factor swap
  preserves the product of a form with itself.
* {forward (full := TauCeti.HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self)}`HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`:
  the diffeomorphisms preserving $`pr_1\cdot\sigma + pr_2\cdot\sigma` and acting trivially on
  $`H_n(M \times M; \mathbb{Z})` form a proper subgroup of the stabilizer.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52* (2012), §9.5 (the symplectomorphisms of $`S^2 \times S^2`).
* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §2.4 (the symplectomorphism group of $`S^2 \times S^2`).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- *Product maps preserving a product form.* On a product of nonempty manifolds, the product
$`f \times g` of diffeomorphisms preserves $`pr_1\cdot\sigma + pr_2\cdot\tau` exactly when {lean}`f`
preserves {lean}`σ` and {lean}`g` preserves {lean}`τ`. -/
theorem prodCongr_mem_diffeomorphStabilizer_prod_iff [Nonempty M] [Nonempty N]
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {f : M ≃ₘ⟮I, I⟯ M} {g : N ≃ₘ⟮J, J⟯ N} :
    f.prodCongr g ∈ SmoothForm.diffeomorphStabilizer (prod σ τ) ↔
      f ∈ SmoothForm.diffeomorphStabilizer σ ∧ g ∈ SmoothForm.diffeomorphStabilizer τ := by
  -- Pulling back along `f × g` gives the product form of the pullbacks.
  have h : SmoothForm.mpullback (f.prodCongr g) (f.prodCongr g).contMDiff (prod σ τ) =
      prod (SmoothForm.mpullback f f.contMDiff σ) (SmoothForm.mpullback g g.contMDiff τ) :=
    mpullback_prodMap_prod f.contMDiff g.contMDiff σ τ
  rw [SmoothForm.mem_diffeomorphStabilizer, h, prod_inj, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mem_diffeomorphStabilizer]

/-- *The factor swap preserves the square of a form.* On $`M \times M`, the swap
$`(x, y) \mapsto (y, x)` preserves the product form $`pr_1\cdot\sigma + pr_2\cdot\sigma`. -/
theorem prodComm_mem_diffeomorphStabilizer_prod_self (σ : SmoothTwoForm I M) :
    Diffeomorph.prodComm I I M M ∞ ∈ SmoothForm.diffeomorphStabilizer (prod σ σ) :=
  SmoothForm.mem_diffeomorphStabilizer.mpr (mpullback_prodComm_prod σ σ)

end TauCeti.SmoothTwoForm

namespace TauCeti.HomologicalOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {n : ℕ}

/-- *The homologically trivial stabilizer of $`pr_1\cdot\sigma + pr_2\cdot\sigma` is a proper
subgroup.* For a compact connected oriented manifold {lean}`M` of positive dimension {lean}`n` and
every two-form {lean}`σ` on {lean}`M`, the diffeomorphisms preserving
$`pr_1\cdot\sigma + pr_2\cdot\sigma` and acting trivially on $`H_n(M \times M; \mathbb{Z})` form a
proper subgroup of all diffeomorphisms preserving $`pr_1\cdot\sigma + pr_2\cdot\sigma`: the factor
swap preserves the form but acts nontrivially on homology. For an equal-area form on
$`S^2 \times S^2` and $`n = 2`, this says that Gromov's group $`G_0` is a proper subgroup of the
symplectomorphism group.
-/
theorem homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self
    (o : HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n) (hn0 : n ≠ 0)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    (σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) n <
      SmoothForm.diffeomorphStabilizer (σ.prod σ) :=
  lt_iff_le_and_exists_mem_notMem.2
    ⟨SmoothForm.homologicallyTrivialStabilizer_le_diffeomorphStabilizer, _,
      SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self σ,
      o.prodComm_notMem_homologicallyTrivialStabilizer hn hn0 _⟩

end TauCeti.HomologicalOrientation
