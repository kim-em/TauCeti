/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a pair of pants with continuation necks

Let $`F` be a finite-dimensional complex inner product space of complex dimension $`n`, with the
symplectic form $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`
({name}`TauCeti.imInnerSymplecticForm`). Far out on the ends the datum with continuation necks from
inner Hamiltonians $`G` to outer Hamiltonians $`H`
({name}`TauCeti.Floer.pairOfPantsContinuationPerturbation`) is the pair-of-pants datum of $`H`
({name}`TauCeti.Floer.pairOfPantsContinuationPerturbation_components_eq`), so the index formula for
pairs of pants
({name (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub)}`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`,
in the namespace {name}`TauCeti.SymplecticForm`) holds for it with the nondegenerate end orbits
$`y_q` of the end Hamiltonians $`H'_q` of $`H`:

$`\operatorname{ind} D_u = \operatorname{CZ}(H'_0, y_0) + \operatorname{CZ}(H'_1, y_1) + \operatorname{CZ}(H'_\infty, y_\infty) - n`.

The index of a pair of pants with continuation necks depends neither on the inner Hamiltonians nor
on the neck positions: it is the expected dimension of its moduli spaces, constant as the necks move
along the families comparing continuation maps with pair-of-pants products.

## Main results

* {forward (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_and_index_eq_sum)}`isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_and_index_eq_sum`,
  in the namespace {name}`TauCeti.SymplecticForm`: the index formula for a pair of pants with
  continuation necks.
-/

public section

noncomputable section

open Complex Real Function Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The index of a pair of pants with continuation necks.* Let {lean}`F` be a finite-dimensional
complex inner product space of complex dimension $`n`, with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`. Let $`G_q` be period-one, jointly $`C^2`
inner Hamiltonians and $`H_q` period-one, jointly $`C^3` outer Hamiltonians on the three ends $`q`
of $`S = \mathbb{C} \setminus \{0, 1\}`, with continuation necks at the positions $`L_q`
({name}`TauCeti.Floer.pairOfPantsContinuationPerturbation`), and suppose that the end Hamiltonians
$`H'_q` of the outer Hamiltonians have globally Lipschitz vector fields and nondegenerate
one-periodic orbits $`y_q`. Let {lean}`u`, $`C^1` on $`S`, have the ends $`u \circ \varphi'_q = y_q`
beyond the height {lean}`R` of every end, and let {lean}`J` be a $`C^1` family $`J_q(t)` of
structures of the end coordinate there, $`\omega`-tame everywhere, $`C^1` along {lean}`u` and
compatible with $`\omega` along {lean}`u`. Then the realization
$`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized Floer operator of the datum with
continuation necks is Fredholm, of index

$`\operatorname{ind} D_u = \operatorname{CZ}(H'_0, y_0) + \operatorname{CZ}(H'_1, y_1) + \operatorname{CZ}(H'_\infty, y_\infty) - n`.

The index depends only on the outer Hamiltonians and the end orbits: not on the inner Hamiltonians
{lean}`G`, on the neck positions {lean}`L`, on the structures on the ends or on the data over the
core. -/
theorem
    isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_and_index_eq_sum
    {G H : Puncture → ℝ → F → ℝ} (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q))) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    (L : Puncture → ℝ) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hur : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  -- Beyond the height `max R (2 + ∑_q |L_q|)` of every end the datum with continuation necks is
  -- the pair-of-pants datum of `H`, the structures are those of the ends and the ends of `u` are
  -- the orbits.
  exact isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub hH
    hHs hX hy hyp hnd (R := max R (2 + ∑ r, |L r|)) hJ hJt hJe
    (fun q ζ hζ ↦ hJr q ζ ((le_max_left _ _).trans hζ)) hJc hu
    (fun q ζ hζ ↦ hur q ζ ((le_max_left _ _).trans hζ))
    (fun z hz ↦
      contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs₂ L hz (u z) 1)
    (fun z hz ↦
      contDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs₂ L hz (u z) I)
    (fun q _ _ hz ↦ pairOfPantsContinuationPerturbation_components_eq (le_max_right _ _) q hz)

end TauCeti.SymplecticForm
