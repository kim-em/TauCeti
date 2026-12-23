/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.PDE.HopfLax.Basic
import TauCeti.Analysis.Convex.Legendre.Strong
import TauCeti.Analysis.PDE.HopfLax.Lipschitz
import TauCeti.Analysis.Convex.Strong
import scripts.DocRoles

set_option doc.verso true

/-!
# Semiconcavity of the Hopf–Lax formula

For a Lagrangian $`L` and an initial datum $`g`, the Hopf–Lax value
$`u (t, x) = \inf_y (g y + t L (t^{-1} (x - y)))` is semiconcave in $`x` in two ways, which are
Lemmas 3 and 4 of Evans §3.3.3. Semiconcavity with constant $`C` is signed strong concavity
$`\operatorname{StrongConcaveOn}(\mathrm{univ}, -C)`, as explained in
{module -checked}`TauCeti.Analysis.Convex.Semiconcave.Basic`, and both statements hold for any
uniform concavity modulus $`\psi`.

* Semiconcavity of the datum passes to $`u (t, \cdot)`. Writing $`y = x - z`, the value is the
  infimum over $`z` of the translates $`x \mapsto g(x - z) + t L(t^{-1} z)` of $`g`, which keep its
  modulus.
* Semiconcavity of the Lagrangian with modulus $`\psi` passes to $`u (t, \cdot)` with modulus
  $`r \mapsto t \psi(t^{-1} r)`, for every datum: each penalty
  $`x \mapsto g y + t L (t^{-1} (x - y))` has it. For the Legendre transform $`L = H^*` of a
  $`\theta`-strongly convex Hamiltonian with $`\theta > 0`, the constant for $`L` is $`\theta^{-1}`.
  Thus $`u (t, \cdot)` has constant $`(\theta t)^{-1}` for every Lipschitz datum and $`t \ge 0`.

Both need the infimum to be finite. For a Lipschitz datum it is finite at every point or at none,
and in the second case {name}`TauCeti.hopfLax` takes the value $`0` everywhere, which is semiconcave
with every nonnegative constant. Thus neither Lipschitz-data result needs a separate finiteness
hypothesis. Lemma 3 assumes a modulus for the datum; Lemma 4 assumes a positive strong convexity
parameter on a real inner product space and nonnegative time.

## Main results

* {forward}`UniformConcaveOn.hopfLax`: a uniform concavity modulus of the datum is one of
  $`u (t, \cdot)`, whenever the infimum is finite.
* {forward}`UniformConcaveOn.hopfLax_of_lipschitzWith`: Lemma 3, a uniform concavity modulus of a
  Lipschitz datum is one of $`u (t, \cdot)`, for every Lagrangian and every $`t`.
* {forward}`UniformConcaveOn.hopfLax_of_lagrangian`: a modulus $`\psi` of the Lagrangian gives the
  modulus $`r \mapsto t \psi(t^{-1} r)` of $`u (t, \cdot)`, $`t \ge 0`, whenever the infimum is
  finite.
* {forward}`StrongConvexOn.strongConcaveOn_hopfLax_legendreTransformToReal`: Lemma 4, for a
  $`\theta`-strongly convex Hamiltonian with $`\theta > 0` and any Lipschitz datum, $`u (t, \cdot)`
  is semiconcave with constant $`(\theta t)^{-1}` for $`t \ge 0`.

## Provenance

Lemmas 3 and 4 are ported, with their authors' agreement, from PDEAtlas
(https://github.com/lean-dojo/PDEAtlas, Apache-2.0, commit 69b65dd,
[PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity.lean][Semiconcavity] and
[PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity/Hamiltonian.lean][Hamiltonian]), where they are
proved as bounds on second differences, Lemma 3 in a proper space and Lemma 4 in finite dimensions.
Here they are restated on {name}`TauCeti.hopfLax` and proved for every convex combination.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §3.3.3, Lemmas 3 and 4.

[Semiconcavity]: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity.lean
[Hamiltonian]: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity/Hamiltonian.lean
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L g : E → ℝ} {ψ : ℝ → ℝ} {t : ℝ}
  {K : ℝ≥0}

/-- A uniform concavity modulus of the datum {lean}`g` is one of the Hopf–Lax value $`u (t, \cdot)`,
whenever the infimum defining it is finite. Semiconcavity with constant $`C` is the modulus
$`r \mapsto -C / 2 \cdot r^2`. -/
theorem _root_.UniformConcaveOn.hopfLax (hg : UniformConcaveOn univ ψ g)
    (hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))) :
    UniformConcaveOn univ ψ (TauCeti.hopfLax L g t) := by
  -- With `y = x - z`, the value is an infimum of translates of `g` plus constants.
  have hre (x : E) : TauCeti.hopfLax L g t x = ⨅ z, g (x - z) + t * L (t⁻¹ • z) := by
    rw [hopfLax_def]
    exact ((Equiv.subLeft x).iInf_congr fun z ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel]).symm
  have hbz (x : E) : BddBelow (range fun z ↦ g (x - z) + t * L (t⁻¹ • z)) := by
    refine (hb x).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨x - z, by simp only [sub_sub_cancel]⟩
  have hf (z : E) : UniformConcaveOn univ ψ fun x ↦ g (x - z) + t * L (t⁻¹ • z) := by
    simpa only [add_comm (t * L (t⁻¹ • z))] using
      (hg.comp_sub convex_univ z fun _ _ ↦ mem_univ _).const_add
        (t * L (t⁻¹ • z))
  exact (uniformConcaveOn_ciInf hf fun x _ ↦ hbz x).congr fun x _ ↦ (hre x).symm

/-- *Lemma 3 of Evans §3.3.3.* A uniform concavity modulus of a Lipschitz datum {lean}`g` is one of
the Hopf–Lax value $`u (t, \cdot)`, for every Lagrangian and every {lean}`t`; in particular, if
{lean}`g` is semiconcave with constant $`C`, so is $`u (t, \cdot)`. -/
theorem _root_.UniformConcaveOn.hopfLax_of_lipschitzWith (hgc : UniformConcaveOn univ ψ g)
    (hg : LipschitzWith K g) : UniformConcaveOn univ ψ (TauCeti.hopfLax L g t) := by
  by_cases hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))
  · exact hgc.hopfLax hb
  obtain ⟨x₀, h₀⟩ := not_forall.1 hb
  rw [hg.hopfLax_eq_zero_of_not_bddBelow h₀]
  exact convex_univ.uniformConcaveOn_const_zero fun x _ y _ ↦
    hgc.apply_norm_sub_nonpos_of_lipschitzWith hg x y

/-- *Semiconcavity from the Lagrangian.* If the Lagrangian has a uniform concavity modulus
{lean}`ψ`, then for $`t \ge 0` the Hopf–Lax value $`u (t, \cdot)` of every datum has modulus
$`r \mapsto t \psi(t^{-1} r)`, whenever the infimum defining it is finite. -/
theorem _root_.UniformConcaveOn.hopfLax_of_lagrangian (hL : UniformConcaveOn univ ψ L)
    (ht : 0 ≤ t) (hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))) :
    UniformConcaveOn univ (fun r ↦ t * ψ (t⁻¹ * r)) (TauCeti.hopfLax L g t) :=
  (uniformConcaveOn_ciInf
    (fun y ↦ (hL.mul_comp_inv_smul_sub ht y).const_add (g y))
    fun x _ ↦ hb x).congr fun x _ ↦ (hopfLax_def L g t x).symm

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g H : E → ℝ} {K : ℝ≥0}
  {t θ : ℝ}

/-- *Lemma 4 of Evans §3.3.3.* Let {lean}`H` be a {lean}`θ`-strongly convex Hamiltonian on a real
inner product space, $`\theta > 0`, and {lean}`g` a Lipschitz datum. Then for every $`t \ge 0` the
Hopf–Lax value $`u (t, \cdot)` of {lean}`g` for the Lagrangian $`H^*` is semiconcave with constant
$`(\theta t)^{-1}`. -/
theorem _root_.StrongConvexOn.strongConcaveOn_hopfLax_legendreTransformToReal
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) (hg : LipschitzWith K g) (ht : 0 ≤ t) :
    StrongConcaveOn univ (-(θ * t)⁻¹) (hopfLax (legendreTransformToReal H) g t) := by
  by_cases hb : ∀ x, BddBelow (range fun y ↦ g y + t * legendreTransformToReal H (t⁻¹ • (x - y)))
  · have hψ : (fun r ↦ t * (-θ⁻¹ / 2 * (t⁻¹ * r) ^ 2)) = fun r ↦ -(θ * t)⁻¹ / 2 * r ^ 2 := by
      funext r
      rcases eq_or_ne t 0 with rfl | ht₀
      · simp
      have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht₀
      rw [mul_inv]
      linear_combination (-θ⁻¹ / 2 * t⁻¹ * r ^ 2) * htt
    rw [strongConcaveOn_iff_uniformConcaveOn, ← hψ]
    exact (hH.strongConcaveOn_legendreTransformToReal hθ).hopfLax_of_lagrangian ht hb
  obtain ⟨x₀, h₀⟩ := not_forall.1 hb
  rw [hg.hopfLax_eq_zero_of_not_bddBelow h₀]
  exact convex_univ.strongConcaveOn_const_zero (neg_nonpos.2 (inv_nonneg.2 (mul_nonneg hθ.le ht)))

end InnerProduct

end TauCeti
