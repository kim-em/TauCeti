/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action

set_option doc.verso true

/-!
# Compactness of pairs of pants with bounded end actions

Let $`K` be the pair-of-pants perturbation {name}`TauCeti.Floer.pairOfPantsPerturbation` of
period-one $`C^3` Hamiltonians $`H_q` with $`|H_q| \le B_q` on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, with values in a symplectic vector space $`(V, \omega)`, and
let $`J(z, x)` be a $`C^2` family of $`\omega`-tame almost complex structures on $`S \times V`. A
Floer solution $`u` on $`S` whose end loops have limiting actions $`a_q` has energy at most
$`a_0 + a_1 - a_{\infty} + B_0 + B_1 + B_{\infty}`
({name}`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_le`). So a
sequence of such solutions whose action differences $`a_0 + a_1 - a_{\infty}` are bounded above has
uniformly bounded energy, and the compactness theorem for Floer solutions of bounded energy
({name}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`)
applies on every compact window of $`S`.

The main result fixes compact sets $`D \subseteq S` and $`K \subseteq V`, and gives a threshold
$`\delta > 0`. For every open $`\Omega \subseteq D` and every sequence of solutions with image of
$`\Omega` in $`K` and action differences at most $`A`, a subsequence converges locally uniformly on
$`\Omega` off a finite set $`Z` of bubbling points with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, and every disc about a point of $`Z` eventually
carries energy at least $`\delta`. This is the interior part of Gromov–Floer compactness for the
pair of pants: the regularity of the limit, the bubbles at the points of $`Z`, and breaking along
the three ends are not treated here.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- *Floer pairs of pants with bounded end actions converge off finitely many bubbling points.* Let
{lean}`K` be the pair-of-pants perturbation of period-one $`C^3` Hamiltonians $`H_q` with
$`|H_q| \le B_q`, and let $`J(z, x)` be a $`C^2` family of {lean}`ω`-tame structures on
$`S \times V`, where $`S = \mathbb{C} \setminus \{0, 1\}` is read in real coordinates. Fix compact
sets $`D \subseteq S` and $`K \subseteq V`. There is a threshold $`\delta > 0` with the following
property. Let $`u_k` be $`C^3` solutions of $`(du - X_K)^{0,1} = 0` on $`S` for $`J(z, u)`, with
limiting end actions $`a_k(q)` satisfying $`a_k(0) + a_k(1) - a_k(\infty) \le A`, and with
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there are a subsequence
$`\varphi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, and a continuous $`v : \Omega \setminus Z \to K`
such that along $`\varphi` every disc about a point of $`Z` eventually carries energy at least
$`\delta`, the differentials are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
and $`u_{\varphi n} \to v` locally uniformly on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J z x))
    {D : Set (ℝ × ℝ)} {K : Set V} (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal)
    (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → Puncture → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D →
      (∀ k, ContDiffOn ℝ 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * I))))) atTop (𝓝 (a k q))) →
      (∀ k, a k .zero + a k .one - a k .inf ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C, ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  have hS : IsOpen (thricePuncturedSphereReal ×ˢ (univ : Set V)) :=
    isOpen_thricePuncturedSphereReal.prod isOpen_univ
  have hK' {n : ℕ∞} (hn : (n : WithTop ℕ∞) ≤ 3) (v : ℂ) : ContDiffOn ℝ n
      (uncurry fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_pairOfPantsPerturbation hH (fun q ↦ (hHs q).of_le hn) v
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset hS
    (hK' (by norm_num) 1) (hK' (by norm_num) I) hJ hD hK (prod_mono hDS (subset_univ K))
    fun z hz x _ ↦ hJt z (hDS hz) x
  refine ⟨δ, hδ, fun Ω u a A hΩ hΩD hu hfl ha hA huK ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  -- The action bound `a_∞ ≤ a_0 + a_1 + B_0 + B_1 + B_∞` makes the energy bound nonnegative.
  have hE0 : 0 ≤ A + ∑ q, B q := by
    have h := le_add_add_sum_of_tendsto_hamiltonianAction ω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu 0).of_le (by norm_num))
      (fun z hz ↦ hJt z hz _) (hfl 0) (ha 0)
    linarith [hA 0]
  -- The energy over `Ω` is at most the energy over `S`, hence at most `A + B_0 + B_1 + B_∞`.
  have hE (k : ℕ) := ω.integrableOn_and_setIntegral_floerEnergyDensity_le
    isOpen_thricePuncturedSphereReal hΩS ((hu k).of_le (by norm_num))
    (hK' (by norm_num) 1) (hK' (by norm_num) I)
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJt z (hΩS hz) _) (hfl k z (hΩS hz))) hE0 <|
    (lintegral_floerEnergyDensity_pairOfPantsPerturbation_le ω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num))
      (fun z hz ↦ hJt z hz _) (hfl k) (ha k)).trans <| ENNReal.ofReal_le_ofReal <| by
        simp only [Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one,
          Puncture.endSign_inf]
        linarith [hA k]
  exact hconv hΩ hΩD (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz)) huK
    (fun k ↦ (hE k).1) fun k ↦ (hE k).2

end TauCeti.SymplecticForm
