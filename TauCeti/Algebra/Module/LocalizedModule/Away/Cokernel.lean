/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.LinearAlgebra.Quotient.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel of a localization away from an irreducible element

Let $`R` be a principal ideal domain, $`p` an irreducible element of $`R`, and $`f : M \to L` a
localization of a finitely generated $`R`-module $`M` at the powers of $`p`, so that $`L` is
$`M[1/p]`. This file computes the cokernel $`L / f(M)`: it is a direct sum of $`r` copies of the
cokernel $`R[1/p] / R` of the localization of $`R` itself, where $`r` is the rank of $`M`
({forward}`IsLocalizedModule.nonempty_quotient_range_linearEquiv_pi`).

The torsion of $`M` contributes nothing. By the structure theorem, $`M` is a free module of rank
$`r` plus a finitely generated torsion module $`N`, and the localization map of $`N` is onto
({forward}`IsLocalizedModule.surjective_of_isTorsion`). Indeed, a nonzero element $`a` killing $`N`
factors as $`p^k b` with $`b` prime to $`p`. A class $`y / p^j` of $`N[1/p]` is then the image of
$`v y`, for $`u b + v p^j = 1`, because $`b y` dies in $`N[1/p]`, being killed by $`p^k`
({forward}`IsLocalizedModule.surjective_of_isTorsionBy_pow_mul`). The $`p`-primary part of $`N` dies
in $`N[1/p]`, and $`p` already acts invertibly on the rest.

The basic example is $`R = K[X]` and $`p = X`, for a field $`K`. The cokernel of
$`K[X] \to K[X, X^{-1}]` is the tower $`K[X, X^{-1}] / K[X]`, with basis the classes of
$`X^{-1}, X^{-2}, \ldots`; multiplication by $`X` sends the class of $`X^{-k-1}` to that of
$`X^{-k}` and kills the class of $`X^{-1}`. In Heegaard Floer theory, with $`X` acting as $`U`, the
image of $`HF^\infty = U^{-1} HF^-` in $`HF^+` is the cokernel of $`HF^- \to HF^\infty`, so by this
file it is a direct sum of such towers, one for each unit of rank of $`HF^-`.

## Main results

* {forward}`IsLocalizedModule.surjective_of_isTorsionBy_pow_mul`: a localization at the powers of
  $`p` is onto when $`M` is killed by $`p^k b` with $`b` prime to $`p`.
* {forward}`IsLocalizedModule.surjective_of_isTorsion`: over a principal ideal domain, a
  localization of a finitely generated torsion module at the powers of an irreducible element is
  onto.
* {forward}`IsLocalizedModule.nonempty_quotient_range_linearEquiv_pi`: over a principal ideal
  domain, the cokernel of a localization of a finitely generated module of rank $`r` at the powers
  of an irreducible element $`p` is isomorphic to the direct sum of $`r` copies of $`R[1/p] / R`.
* {forward}`IsLocalizedModule.nonempty_range_linearEquiv_pi_of_exact`,
  {forward}`IsLocalizedModule.range_eq_bot_iff_of_exact`: the same for the image of a map $`h` with
  $`f` and $`h` exact, which vanishes exactly when $`M` has rank zero.

## References

* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4 (the tower $`\mathcal{T}^+` in
  $`HF^+` as the image of $`HF^\infty`).
-/

public section

open Submodule

namespace IsLocalizedModule

variable {R : Type*} [CommRing R] {p : R}
  {M L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]

/-- A localization at the powers of {lean}`p` of a module killed by $`p^k b`, with {lean}`b` prime
to {lean}`p`, is onto. -/
theorem surjective_of_isTorsionBy_pow_mul (f : M →ₗ[R] L)
    [IsLocalizedModule (Submonoid.powers p) f] {k : ℕ} {b : R} (hb : IsCoprime b p)
    (hM : Module.IsTorsionBy R M (p ^ k * b)) : Function.Surjective f := by
  have hpow (n : ℕ) : p ^ n ∈ Submonoid.powers p := ⟨n, rfl⟩
  intro y
  obtain ⟨⟨x, ⟨_, j, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers p) f y
  simp only [Submonoid.smul_def] at hx
  obtain ⟨u, v, huv⟩ := hb.pow_right (n := j)
  -- `b • x` dies in the localization, since `pᵏ` kills it.
  have hbx : f (b • x) = 0 := by
    rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers p)]
    exact ⟨⟨p ^ k, hpow k⟩, by rw [Submonoid.smul_def, smul_smul]; exact @hM x⟩
  refine ⟨v • x, IsLocalizedModule.smul_injective f ⟨p ^ j, hpow j⟩ ?_⟩
  -- Here `pʲ v x = x - u b x`, and `f (u b x) = 0`.
  simp only [Submonoid.smul_def, hx, ← map_smul, smul_smul]
  rw [show p ^ j * v = 1 - u * b by rw [← huv]; ring]
  simp [sub_smul, mul_smul, hbx]

/-- Over a principal ideal domain, a localization of a finitely generated torsion module at the
powers of an irreducible element {lean}`p` is onto. -/
theorem surjective_of_isTorsion [IsDomain R] [IsPrincipalIdealRing R] (hp : Irreducible p)
    (f : M →ₗ[R] L) [IsLocalizedModule (Submonoid.powers p) f] [Module.Finite R M]
    (hM : Module.IsTorsion R M) : Function.Surjective f := by
  obtain ⟨a, ha, ha₀⟩ := annihilator_top_inter_nonZeroDivisors hM
  obtain ⟨k, b, hpb, rfl⟩ := WfDvdMonoid.max_power_factor (nonZeroDivisors.ne_zero ha₀) hp
  exact surjective_of_isTorsionBy_pow_mul f ((hp.coprime_iff_not_dvd.mpr hpb).symm)
    fun x ↦ mem_annihilator.mp ha x mem_top

/-- *The cokernel of a localization away from an irreducible element.* Over a principal ideal domain
{lean}`R`, let $`f : M \to L` be a localization at the powers of an irreducible element {lean}`p` of
a finitely generated module {lean}`M` of rank $`r`, and $`g : R \to B` a localization of {lean}`R`
itself at the powers of {lean}`p`. Then the cokernel $`L / f(M)` is isomorphic to the direct sum of
$`r` copies of the cokernel $`B / g(R)`, that is, of $`R[1/p] / R`. The torsion of {lean}`M` does
not contribute. -/
theorem nonempty_quotient_range_linearEquiv_pi [IsDomain R] [IsPrincipalIdealRing R]
    (hp : Irreducible p) (f : M →ₗ[R] L) [IsLocalizedModule (Submonoid.powers p) f]
    [Module.Finite R M] {B : Type*} [AddCommGroup B] [Module R B] (g : R →ₗ[R] B)
    [IsLocalizedModule (Submonoid.powers p) g] :
    Nonempty ((L ⧸ LinearMap.range f) ≃ₗ[R]
      (Fin (Module.finrank R M) → B ⧸ LinearMap.range g)) := by
  set S := Submonoid.powers p
  set N := torsion R M
  -- The torsion-free quotient `M ⧸ N` is free, of the same rank as `M`.
  have hrank : Module.finrank R M = Module.finrank R (M ⧸ N) :=
    (finrank_quotient_eq_of_le_torsion le_rfl).symm
  rw [hrank]
  set r := Module.finrank R (M ⧸ N)
  -- Split `M` as `N × Rʳ`, through a section of `M → M ⧸ N` and a basis of `M ⧸ N`, following
  -- the proof of `Module.equiv_free_prod_directSum`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  let e : M ≃ₗ[R] N × (Fin r → R) :=
    (lequivProdOfRightSplitExact N.injective_subtype (by rw [range_subtype, ker_mkQ]) hσ).symm.trans
      ((LinearEquiv.refl R N).prodCongr (Module.finBasis R (M ⧸ N)).equivFun)
  -- Compare `f` with the localization of `N × Rʳ` given by those of `N` and of `R`.
  let f₀ := (LocalizedModule.mkLinearMap S N).prodMap (LinearMap.piMap fun _ : Fin r ↦ g)
  have : IsLocalizedModule S (LinearMap.piMap fun _ : Fin r ↦ g) := pi S fun _ ↦ g
  have : IsLocalizedModule S f₀ := prodMap S _ _
  let φ := IsLocalizedModule.linearEquiv S f (f₀ ∘ₗ e.toLinearMap)
  have hφ : (LinearMap.range f).map φ.toLinearMap = LinearMap.range f₀ := by
    have hφf : φ.toLinearMap ∘ₗ f = f₀ ∘ₗ e.toLinearMap :=
      LinearMap.ext fun x ↦ IsLocalizedModule.linearEquiv_apply S f _ x
    rw [← LinearMap.range_comp, hφf, LinearMap.range_comp_of_range_eq_top _ e.range]
  -- The localization of the torsion `N` is onto, so its cokernel vanishes.
  have : Subsingleton (LocalizedModule S N ⧸ LinearMap.range (LocalizedModule.mkLinearMap S N)) :=
    Submodule.Quotient.subsingleton_iff.mpr <| LinearMap.range_eq_top.mpr <|
      surjective_of_isTorsion hp _ torsion_isTorsion
  let := uniqueOfSubsingleton
    (0 : LocalizedModule S N ⧸ LinearMap.range (LocalizedModule.mkLinearMap S N))
  exact ⟨(Quotient.equiv _ _ φ hφ).trans ((LinearMap.cokerProdMapEquiv _ _).trans
    (LinearEquiv.uniqueProd.trans (LinearMap.cokerPiMapEquiv _)))⟩

/-- *The image of a map whose kernel is the image of a localization away from an irreducible
element.* Over a principal ideal domain {lean}`R`, let $`f : M \to L` be a localization at the
powers of an irreducible element {lean}`p` of a finitely generated module {lean}`M` of rank $`r`,
$`g : R \to B` a localization of {lean}`R` itself at the powers of {lean}`p`, and $`h : L \to K` a
map with {lean}`f` and {lean}`h` exact. Then the image of {lean}`h` is isomorphic to the direct sum
of $`r` copies of $`B / g(R)`, that is, of $`R[1/p] / R`. -/
theorem nonempty_range_linearEquiv_pi_of_exact [IsDomain R] [IsPrincipalIdealRing R]
    (hp : Irreducible p) (f : M →ₗ[R] L) [IsLocalizedModule (Submonoid.powers p) f]
    [Module.Finite R M] {B : Type*} [AddCommGroup B] [Module R B] (g : R →ₗ[R] B)
    [IsLocalizedModule (Submonoid.powers p) g] {K : Type*} [AddCommGroup K] [Module R K]
    {h : L →ₗ[R] K} (hfh : Function.Exact f h) :
    Nonempty (LinearMap.range h ≃ₗ[R] (Fin (Module.finrank R M) → B ⧸ LinearMap.range g)) := by
  obtain ⟨e⟩ := nonempty_quotient_range_linearEquiv_pi hp f g
  rw [← hfh.linearMap_ker_eq] at e
  exact ⟨h.quotKerEquivRange.symm.trans e⟩

/-- In the situation of {name}`IsLocalizedModule.nonempty_range_linearEquiv_pi_of_exact`, when
$`B / g(R)` is nontrivial, the image of {lean}`h` vanishes exactly when {lean}`M` has rank zero. -/
theorem range_eq_bot_iff_of_exact [IsDomain R] [IsPrincipalIdealRing R]
    (hp : Irreducible p) (f : M →ₗ[R] L) [IsLocalizedModule (Submonoid.powers p) f]
    [Module.Finite R M] {B : Type*} [AddCommGroup B] [Module R B] (g : R →ₗ[R] B)
    [IsLocalizedModule (Submonoid.powers p) g] [Nontrivial (B ⧸ LinearMap.range g)]
    {K : Type*} [AddCommGroup K] [Module R K] {h : L →ₗ[R] K} (hfh : Function.Exact f h) :
    LinearMap.range h = ⊥ ↔ Module.finrank R M = 0 := by
  obtain ⟨e⟩ := nonempty_range_linearEquiv_pi_of_exact hp f g hfh
  rw [← not_iff_not, ← Ne, ← Submodule.nontrivial_iff_ne_bot, e.toEquiv.nontrivial_congr]
  refine ⟨fun hne hr => ?_, fun hr => Pi.nontrivial_at (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin _)⟩
  rw [hr] at hne
  exact not_nontrivial _ hne

end IsLocalizedModule
