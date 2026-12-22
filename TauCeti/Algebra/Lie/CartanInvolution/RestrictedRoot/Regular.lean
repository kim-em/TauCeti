/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import Mathlib.Algebra.Module.Submodule.Union
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular elements of a maximal abelian subspace of $`\mathfrak{p}`

Let $`\mathfrak{a}` be a submodule of a Lie algebra $`\mathfrak{g}_0`. An element
$`H \in \mathfrak{a}` is _regular_ when no restricted root vanishes on it: $`\lambda(H) \ne 0` for
every $`\lambda \in \Sigma`. There are finitely many restricted roots, so over an infinite field a
regular element exists: it avoids finitely many hyperplanes of $`\mathfrak{a}`.

If the restricted root spaces span $`\mathfrak{g}_0`, as they do for an abelian subspace of the
$`-1`-eigenspace $`\mathfrak{p}` of a Cartan involution $`\theta`, then the centralizer
$`\ker(\operatorname{ad}(H))` of a regular $`H` is the centralizer $`\mathfrak{g}_0` of all of
$`\mathfrak{a}`. For $`\mathfrak{a}` maximal abelian in $`\mathfrak{p}` this gives
$`Z_{\mathfrak{p}}(H) = \mathfrak{a}`: a regular element determines $`\mathfrak{a}` as its
centralizer in $`\mathfrak{p}`. Conversely, an abelian subspace of $`\mathfrak{p}` containing some
$`H` with $`Z_{\mathfrak{p}}(H)` inside it is maximal abelian.

So a maximal abelian subspace $`\mathfrak{a}'` of $`\mathfrak{p}` with
$`Z_{\mathfrak{p}}(H') \subseteq \mathfrak{a}'` is the only maximal abelian subspace of
$`\mathfrak{p}` containing $`H'`. This is the Lie algebra step of the conjugacy of maximal abelian
subspaces: if an isomorphism $`e` carries $`H'` into a maximal abelian subspace $`\mathfrak{a}` of
the $`\mathfrak{p}` of $`e \circ \theta \circ e^{-1}`, then $`e` carries $`\mathfrak{a}'` onto
$`\mathfrak{a}`. Applied to an automorphism commuting with $`\theta` (an element of $`K_{\theta}`)
that moves $`H'` into $`\mathfrak{a}`, it reduces the conjugacy of any two maximal abelian subspaces
of $`\mathfrak{p}` to the statement that every element of $`\mathfrak{p}` is $`K_{\theta}`-conjugate
into $`\mathfrak{a}`.

## Main results

* {forward}`Submodule.exists_forall_restrictedRoots_apply_ne_zero`: a finite-dimensional Lie algebra
  over an infinite field has a regular element in each submodule $`\mathfrak{a}`.
* {forward}`Submodule.ker_ad_eq_restrictedRootSpace_zero`: if the restricted root spaces span
  $`\mathfrak{g}_0`, the centralizer of a regular $`H` is $`\mathfrak{g}_0`.
* {forward}`LieEquiv.IsCartanInvolution.ker_ad_eq_restrictedRootSpace_zero`: the same for an abelian
  subspace of $`\mathfrak{p}` of a Cartan involution.
* {forward}`LieEquiv.IsMaximalAbelianInP.ker_ad_inf_cartanP_eq`: for $`\mathfrak{a}` maximal abelian
  in $`\mathfrak{p}` and $`H` regular, $`Z_{\mathfrak{p}}(H) = \mathfrak{a}`;
  {forward}`LieEquiv.IsMaximalAbelianInP.exists_ker_ad_inf_cartanP_eq` gives such an $`H`.
* {forward}`LieEquiv.IsCartanInvolution.isMaximalAbelianInP_iff_exists_ker_ad_inf_cartanP_eq`: an
  abelian subspace of $`\mathfrak{p}` is maximal exactly when it is the centralizer in
  $`\mathfrak{p}` of one of its elements.

The ring-generic steps, {name}`LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le`,
{name}`LieEquiv.IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le` and
{name}`LieEquiv.IsMaximalAbelianInP.map_eq_of_apply_mem`, are in
{module}`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4 and Theorem 6.51.
* J.-H. Eschenburg, _Lecture Notes on Symmetric Spaces_, §9, Theorem 9 and the Lemma after it.
-/

public section

open LieAlgebra Module

namespace Submodule

/-- *Regular elements exist.* For a submodule {lean}`𝔞` of a finite-dimensional Lie algebra over an
infinite field, some $`H \in \mathfrak{a}` lies on none of the root hyperplanes $`\ker \lambda`,
$`\lambda \in \Sigma`. -/
theorem exists_forall_restrictedRoots_apply_ne_zero {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] (𝔞 : Submodule K L) :
    ∃ H : 𝔞, ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0 := by
  have : Finite 𝔞.restrictedRoots := finite_restrictedRoots.to_subtype
  obtain ⟨H, hH⟩ := Dual.exists_forall_ne_zero_of_forall_exists
    (fun μ : 𝔞.restrictedRoots ↦ (μ : Dual K 𝔞)) fun μ ↦ by
      by_contra! h
      exact (mem_restrictedRoots.mp μ.property).1 (LinearMap.ext h)
  exact ⟨H, fun μ hμ ↦ hH ⟨μ, hμ⟩⟩

variable {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [IsTorsionFree R L]
  {𝔞 : Submodule R L}

/-- *The centralizer of a regular element.* If the restricted root spaces of {lean}`𝔞` span
$`\mathfrak{g}_0` and no restricted root vanishes on $`H \in \mathfrak{a}`, then the centralizer
$`\ker(\operatorname{ad}(H))` of {lean}`H` is the centralizer $`\mathfrak{g}_0` of {lean}`𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad R L (H : L)) = 𝔞.restrictedRootSpace 0 := by
  set f : End R L := ad R L H
  set E := ⨆ c ∈ ({0}ᶜ : Set R), f.eigenspace c
  have h0 : 𝔞.restrictedRootSpace 0 ≤ LinearMap.ker f :=
    fun x hx ↦ LinearMap.mem_ker.mpr (mem_restrictedRootSpace_zero.mp hx H)
  -- Every restricted root space other than `𝔤_0` lies in an eigenspace of `ad H` with nonzero
  -- eigenvalue, so `𝔤₀ = 𝔤_0 ⊔ E`, and `E` meets the kernel of `ad H` trivially.
  have htop : 𝔞.restrictedRootSpace 0 ⊔ E = ⊤ := by
    refine eq_top_iff.mpr (hspan.symm.le.trans (iSup_le fun μ ↦ ?_))
    by_cases hμ0 : μ = 0
    · exact hμ0 ▸ le_sup_left
    by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
    · exact hbot.le.trans bot_le
    refine le_sup_of_le_right
      (le_iSup₂_of_le (μ H) (hH μ (mem_restrictedRoots.mpr ⟨hμ0, hbot⟩)) ?_)
    rw [restrictedRootSpace_eq_iInf]
    exact iInf_le _ H
  have hdisj : Disjoint (LinearMap.ker f) E := by
    have := (End.eigenspaces_iSupIndep f).disjoint_biSup (y := {0}ᶜ) (x := 0) (by simp)
    rwa [End.eigenspace_zero] at this
  refine le_antisymm ?_ h0
  rw [← inf_top_eq (LinearMap.ker f), ← htop, inf_comm, sup_inf_assoc_of_le _ h0,
    hdisj.symm.eq_bot, sup_bot_eq]

end Submodule

namespace LieEquiv

open Submodule

namespace IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- *The centralizer of a regular element.* For a Cartan involution {lean}`θ`, an abelian subspace
{lean}`𝔞` of $`\mathfrak{p}` and $`H \in \mathfrak{a}` on which no restricted root vanishes, the
centralizer $`\ker(\operatorname{ad}(H))` of {lean}`H` is the centralizer $`\mathfrak{g}_0` of
{lean}`𝔞`. -/
theorem ker_ad_eq_restrictedRootSpace_zero (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {H : 𝔞} (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) = 𝔞.restrictedRootSpace 0 :=
  Submodule.ker_ad_eq_restrictedRootSpace_zero (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab) hH

end IsCartanInvolution

namespace IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- *A regular element determines {lean}`𝔞`.* For a Cartan involution {lean}`θ`, a maximal abelian
subspace {lean}`𝔞` of $`\mathfrak{p}` and $`H \in \mathfrak{a}` on which no restricted root
vanishes, the centralizer of {lean}`H` in $`\mathfrak{p}` is {lean}`𝔞`. -/
theorem ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) :
    LinearMap.ker (ad ℝ L (H : L)) ⊓ θ.cartanP = 𝔞 := by
  rw [hθ.ker_ad_eq_restrictedRootSpace_zero h𝔞.le_cartanP
    (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) hH, h𝔞.restrictedRootSpace_zero_inf_cartanP]

/-- For a Cartan involution {lean}`θ`, a maximal abelian subspace {lean}`𝔞` of $`\mathfrak{p}` is
the centralizer in $`\mathfrak{p}` of one of its elements, any element on which no restricted root
vanishes. -/
theorem exists_ker_ad_inf_cartanP_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 := by
  have := hθ.finiteDimensional
  obtain ⟨H, hH⟩ := 𝔞.exists_forall_restrictedRoots_apply_ne_zero
  exact ⟨H, H.property, h𝔞.ker_ad_inf_cartanP_eq hθ hH⟩

end IsMaximalAbelianInP

/-- *Maximal abelian subspaces of $`\mathfrak{p}` are centralizers.* For a Cartan involution
{lean}`θ`, a submodule {lean}`𝔞` is maximal abelian in $`\mathfrak{p}` exactly when it is an abelian
subspace of $`\mathfrak{p}` equal to the centralizer in $`\mathfrak{p}` of one of its elements. -/
theorem IsCartanInvolution.isMaximalAbelianInP_iff_exists_ker_ad_inf_cartanP_eq {L : Type*}
    [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution)
    {𝔞 : Submodule ℝ L} :
    θ.IsMaximalAbelianInP 𝔞 ↔ (𝔞 ≤ θ.cartanP ∧ ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) ∧
      ∃ H ∈ 𝔞, LinearMap.ker (ad ℝ L H) ⊓ θ.cartanP = 𝔞 :=
  ⟨fun h𝔞 ↦ ⟨⟨h𝔞.le_cartanP, fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy⟩,
    h𝔞.exists_ker_ad_inf_cartanP_eq hθ⟩,
    fun ⟨⟨h𝔞, hab⟩, _, hH𝔞, hH⟩ ↦ isMaximalAbelianInP_of_ker_ad_inf_cartanP_le h𝔞 hab hH𝔞 hH.le⟩

end LieEquiv
