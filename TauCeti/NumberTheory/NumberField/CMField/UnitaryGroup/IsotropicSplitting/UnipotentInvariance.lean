/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.CutLevi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance under adelic unipotent radicals from right invariance at a set of places

Let $`E` be a CM field, $`V` and $`V_0` hermitian spaces with adelic frames
({name}`TauCeti.FramedHermitianSpace`), $`D` a rational isotropic splitting of $`V` over $`V_0`, and
$`S` a nonempty set of finite places stable under conjugation. Let $`f` be a continuous function on
the adelic unitary group $`G(V)`, left invariant under the rational points $`\Gamma_V` and right
invariant under the finite points $`G_f^S` supported on $`S`. Then $`f` is also left invariant under
$`G_f^S` ({name}`TauCeti.adelicUnitaryGroup.apply_ofFinite_mul_eq`).

The parameters $`(x_0^{-1} \xi + u, \beta + a)` of the adelic unipotent elements $`n(c, b)` of $`D`,
with $`\xi` and $`\beta` rational and $`u` and $`a` supported on $`S`, are dense (additive strong
approximation, {name}`NumberField.AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported`). Such
an element is a rational unipotent element times an adelic unipotent element supported on $`S`, so
it fixes $`f`; by continuity every adelic unipotent element of $`D` fixes $`f`
({forward}`TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq`).

Applied to $`D` and the swap of $`D` along one hyperbolic plane, this gives the hypotheses of
{name}`TauCeti.IsotropicSplitting.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq`: left translation by every
  adelic unipotent element of $`D` fixes $`f`.
* {forward}`TauCeti.IsotropicSplitting.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq_of_supportedOn`:
  rational Levi lifts whose cuts fix $`f`.

## Attribution

Adapted from the steps for agreement and for invariance under the radical of the proof of
the source's theorem that an automorphic function's value equals its value at one in
[grh/src/Lib/SiegelWeil/Formula/StrongApproximation.lean][StrongApproximation] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). There the invariance is assumed under the radicals of all splittings; here it is proved for
one splitting $`D` at a time.

[StrongApproximation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Formula/StrongApproximation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {j : Eˣ} (hj : star (j : E) = -j)

/-- *Left invariance under an adelic unipotent radical.* Let {lean}`S` be a nonempty set of finite
places stable under conjugation, and {lean}`f` a continuous function on $`G(V)`, left invariant
under $`\Gamma_V` and right invariant under the finite points supported on {lean}`S`. Then left
translation by every adelic unipotent element $`n(c, b)` of a rational splitting {lean}`D` fixes
{lean}`f`. -/
theorem apply_adelicUnipotent_mul_eq (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hSne : S.Nonempty)
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : adelicUnitaryGroup E s → X}
    (hf : Continuous f) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hfS : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E n S, ∀ g,
      f (g * adelicUnitaryGroup.ofFinite E s h) = f g)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    f (D.adelicUnipotent hj c b * g) = f g := by
  refine congrFun (Continuous.ext_on
    ((AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported hSne V₀.frame).prod
      (AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported hSne 1))
    (f := fun q ↦ f (D.adelicUnipotent hj q.1 q.2 * g))
    (hf.comp ((D.continuous_adelicUnipotent hj).mul continuous_const)) continuous_const
    ?_) (c, b)
  rintro ⟨_, _⟩ ⟨⟨ξ, u, hu, rfl⟩, ⟨β, a, ha, rfl⟩⟩
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, inv_one, Matrix.one_mul]
  -- The rational part of the parameters, and the finite correction supported on `S`.
  set y := (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _)
  set a' := a - algebraMap E 𝔸ᶠ[E] j • (yᴴ * u)
  have hsplit : D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ * ξ.map (algebraMap E _), y + u)
        (β.map (algebraMap E _), β.map (algebraMap E _) + a) =
      D.adelicUnipotent hj ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ * ξ.map (algebraMap E _), y)
          (β.map (algebraMap E _), β.map (algebraMap E _)) *
        D.adelicUnipotent hj (0, u) (0, a') := by
    rw [adelicUnipotent_mul_adelicUnipotent]
    congr 1
    · simp
    · simp only [Matrix.mul_zero, smul_zero, add_zero, a']
      congr 1
      abel
  -- The correction is its own cut along `S`, so it is a finite point supported on `S`.
  have hcut : adelicUnitaryGroup.cut E s S hS (D.adelicUnipotent hj (0, u) (0, a')) =
      D.adelicUnipotent hj (0, u) (0, a') := by
    have ha' : FiniteAdeleRing.indicatorOne (K := E) S • a' = a' := by
      rw [smul_sub, ha, smul_comm (FiniteAdeleRing.indicatorOne (K := E) S), ← Matrix.mul_smul, hu]
    simp only [cut_adelicUnipotent, hu, ha']
  rw [hsplit, mul_assoc, hΓ _ (D.adelicUnipotent_mem_rationalPoints hj ξ β), ← hcut,
    adelicUnitaryGroup.cut_apply]
  exact adelicUnitaryGroup.apply_ofFinite_mul_eq hfS
    (finiteAdelicUnitaryGroup.cut_mem_supportedOn hS _) g

/-- *Rational Levi lifts whose cuts fix {lean}`f`.* Let {lean}`D` split a hyperbolic plane off
{lean}`V` with complement {lean}`V₀`, {lean}`S` a nonempty set of finite places stable under
conjugation, and {lean}`f` a continuous function on $`G(V)`, left invariant under $`\Gamma_V` and
right invariant under the finite points supported on {lean}`S`. Then every rational point {lean}`γ`
of $`U(V_0)` has a Levi lift $`m(t, \gamma)`, with $`t \in \operatorname{GL}_1(E)`, such that for
every conjugation-stable set $`R` of finite places left translation by the cut of $`m(t, \gamma)`
along $`R` fixes {lean}`f`. -/
theorem exists_forall_apply_cut_rationalEmbedding_levi_mul_eq_of_supportedOn
    (D : IsotropicSplitting V.gram V₀.gram Unit)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hSne : S.Nonempty)
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : adelicUnitaryGroup E s → X}
    (hf : Continuous f) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hfS : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E n S, ∀ g,
      f (g * adelicUnitaryGroup.ofFinite E s h) = f g)
    (γ : unitaryGroupOf V₀.gram) :
    ∃ t : GL Unit E, ∀ (R : Set (HeightOneSpectrum (𝓞 E))) (hR : conjPlace ⁻¹' R = R) g,
      f (adelicUnitaryGroup.cut E s R hR (V.rationalEmbedding (D.levi (t, γ))) * g) = f g := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  exact D.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq hj
    (fun c b ↦ D.apply_adelicUnipotent_mul_eq hj hS hSne hf hΓ hfS (0, c) (0, b))
    (fun c b ↦ D.swap.apply_adelicUnipotent_mul_eq hj hS hSne hf hΓ hfS (0, c) (0, b)) γ

end IsotropicSplitting

end TauCeti
