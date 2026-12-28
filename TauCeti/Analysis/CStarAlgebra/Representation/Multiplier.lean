/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.EssentialSubspace

set_option doc.verso true

/-!
# Multiplier extensions of possibly degenerate representations

Extending the nondegenerate compression
{name}`NonUnitalStarAlgHom.restrictEssentialSubspace` of a Hilbert-space representation $`\pi`
of $`A` on $`H` (a nonunital star-algebra homomorphism from $`A` to the continuous
$`\mathbb{C}`-linear operators on $`H`) to $`\mathcal{M}(\mathbb{C}, A)` via
{name}`NonUnitalStarAlgHom.multiplierExtension` and composing with {name}`Submodule.extendByZero`
of the essential subspace {name}`NonUnitalStarAlgHom.essentialSubspace` of $`\pi` produces a
canonical nonunital star-algebra homomorphism
{forward}`NonUnitalStarAlgHom.nonUnitalMultiplierExtension` of $`\pi`, from
$`\mathcal{M}(\mathbb{C}, A)` to the continuous $`\mathbb{C}`-linear operators on the _same_
Hilbert space $`H`. It sends $`1 \in \mathcal{M}(\mathbb{C}, A)` to the
{name}`Submodule.starProjection` onto the essential subspace of $`\pi`, converges strongly along
any eventually norm-bounded left approximate unit of $`A`, and agrees with
{name}`NonUnitalStarAlgHom.multiplierExtension` (applied to a nondegeneracy proof $`h_\pi`)
whenever $`\pi` is nondegenerate.

## Main definitions and results

* {forward}`NonUnitalStarAlgHom.nonUnitalMultiplierExtension`: the canonical extension from
  $`\mathcal{M}(\mathbb{C}, A)` to the continuous $`\mathbb{C}`-linear operators on $`H` of a
  possibly degenerate representation $`\pi`, uniquely characterized by
  {forward}`NonUnitalStarAlgHom.eq_nonUnitalMultiplierExtension_iff`, sending $`1` to the
  {name}`Submodule.starProjection` onto the essential subspace of $`\pi`, converging strongly
  along eventually norm-bounded left approximate units
  ({forward}`NonUnitalStarAlgHom.tendsto_nonUnitalMultiplierExtension_apply`), and agreeing with
  {name}`NonUnitalStarAlgHom.multiplierExtension` when $`\pi` satisfies
  {name}`NonUnitalStarAlgHom.IsNondegenerate`.

## References

* Iain Raeburn and Dana Williams, _Morita Equivalence and Continuous-Trace C\*-Algebras_,
  Proposition 2.50.
* Dana Williams, _Crossed Products of C\*-Algebras_, Section 1.1.
-/

public section

noncomputable section

open Filter Topology
open scoped MultiplierAlgebra InnerProductSpace

namespace NonUnitalStarAlgHom

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

variable (π) in
/-- Canonical extension of a (possibly degenerate) representation {lean}`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`
to the multiplier algebra $`\mathcal{M}(\mathbb{C}, A)` on the _same_ Hilbert space {lean}`H`,
obtained by extending the nondegenerate compression {lean}`π.restrictEssentialSubspace` to
$`\mathcal{M}(\mathbb{C}, A)` and extending by zero on {lean}`π.essentialSubspaceᗮ`. -/
def nonUnitalMultiplierExtension : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  π.essentialSubspace.extendByZero.comp
    (π.restrictEssentialSubspace.multiplierExtension
      π.isNondegenerate_restrictEssentialSubspace).toNonUnitalStarAlgHom

/-- Explicit formula for {lean}`π.nonUnitalMultiplierExtension` as extension by zero of the
multiplier extension on {lean}`π.essentialSubspace`. -/
theorem nonUnitalMultiplierExtension_eq_extendByZero (m : 𝓜(ℂ, A)) :
    π.nonUnitalMultiplierExtension m =
      π.essentialSubspace.extendByZero
        (π.restrictEssentialSubspace.multiplierExtension
          π.isNondegenerate_restrictEssentialSubspace m) :=
  (rfl)

/-- Defining left-multiplication identity for {lean}`π.nonUnitalMultiplierExtension`. -/
@[simp]
theorem nonUnitalMultiplierExtension_mul_eq_fst (m : 𝓜(ℂ, A)) (a : A) :
    π.nonUnitalMultiplierExtension m * π a = π (m.fst a) := by
  rw [nonUnitalMultiplierExtension_eq_extendByZero, ← π.extendByZero_restrictEssentialSubspace a,
    ← map_mul, multiplierExtension_mul_eq_fst, π.extendByZero_restrictEssentialSubspace]

/-- Right-multiplication identity for {lean}`π.nonUnitalMultiplierExtension`. -/
@[simp]
theorem mul_nonUnitalMultiplierExtension_eq_snd (m : 𝓜(ℂ, A)) (a : A) :
    π a * π.nonUnitalMultiplierExtension m = π (m.snd a) := by
  rw [nonUnitalMultiplierExtension_eq_extendByZero, ← π.extendByZero_restrictEssentialSubspace a,
    ← map_mul, mul_multiplierExtension_eq_snd, π.extendByZero_restrictEssentialSubspace]

/-- {lean}`π.nonUnitalMultiplierExtension m` sends {lean}`π a ξ` to {lean}`π (m.fst a) ξ`. -/
@[simp]
theorem nonUnitalMultiplierExtension_apply_apply (m : 𝓜(ℂ, A)) (a : A) (ξ : H) :
    π.nonUnitalMultiplierExtension m (π a ξ) = π (m.fst a) ξ :=
  congr($(π.nonUnitalMultiplierExtension_mul_eq_fst m a) ξ)

/-- {lean}`π.nonUnitalMultiplierExtension m` vanishes on {lean}`π.essentialSubspaceᗮ`. -/
theorem nonUnitalMultiplierExtension_apply_eq_zero (m : 𝓜(ℂ, A)) {ξ : H}
    (hξ : ξ ∈ π.essentialSubspaceᗮ) : π.nonUnitalMultiplierExtension m ξ = 0 :=
  π.essentialSubspace.extendByZero_apply_of_mem_orthogonal _ hξ

/-- Every operator {lean}`π.nonUnitalMultiplierExtension m` maps {lean}`H` into
{lean}`π.essentialSubspace`. -/
theorem nonUnitalMultiplierExtension_apply_mem_essentialSubspace (m : 𝓜(ℂ, A)) (ξ : H) :
    π.nonUnitalMultiplierExtension m ξ ∈ π.essentialSubspace :=
  π.essentialSubspace.extendByZero_apply_mem _ ξ

/-- Uniqueness characterization of {lean}`π.nonUnitalMultiplierExtension m`. -/
theorem eq_nonUnitalMultiplierExtension_iff {m : 𝓜(ℂ, A)} {T : H →L[ℂ] H} :
    T = π.nonUnitalMultiplierExtension m ↔
      (∀ a, T * π a = π (m.fst a)) ∧ (∀ ξ ∈ π.essentialSubspaceᗮ, T ξ = 0) :=
  ⟨fun h => h ▸ ⟨π.nonUnitalMultiplierExtension_mul_eq_fst m,
      fun _ hξ => π.nonUnitalMultiplierExtension_apply_eq_zero m hξ⟩,
    fun ⟨hmul, horth⟩ => π.ext_of_orthogonal_essentialSubspace
      (fun a => by rw [hmul, π.nonUnitalMultiplierExtension_mul_eq_fst])
      (fun ξ hξ => by rw [horth ξ hξ, π.nonUnitalMultiplierExtension_apply_eq_zero m hξ])⟩

/-- {lean}`π.nonUnitalMultiplierExtension` restricts to {lean}`π` on {lean}`A`. -/
@[simp]
theorem nonUnitalMultiplierExtension_coe (a : A) :
    π.nonUnitalMultiplierExtension (a : 𝓜(ℂ, A)) = π a := by
  simp [nonUnitalMultiplierExtension]

/-- {lean}`π.nonUnitalMultiplierExtension` sends $`1 : \mathcal{M}(\mathbb{C}, A)` to the orthogonal
projection onto {lean}`π.essentialSubspace`. -/
@[simp]
theorem nonUnitalMultiplierExtension_one :
    π.nonUnitalMultiplierExtension 1 = π.essentialSubspace.starProjection := by
  simp [nonUnitalMultiplierExtension]

/-- Along any eventually norm-bounded net $`e` with $`e \cdot a \to a` for all $`a : A`,
{lean}`fun e : A => π (m.fst e)` converges strongly on all of {lean}`H` to
{lean}`π.nonUnitalMultiplierExtension m`. -/
theorem tendsto_nonUnitalMultiplierExtension_apply {l : Filter A} [l.NeBot] {C : ℝ}
    (hC : ∀ᶠ e in l, ‖e‖ ≤ C) (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) (m : 𝓜(ℂ, A)) (ξ : H) :
    Tendsto (fun e => π (m.fst e) ξ) l (𝓝 (π.nonUnitalMultiplierExtension m ξ)) := by
  rw [π.nonUnitalMultiplierExtension_eq_extendByZero, Submodule.extendByZero_apply]
  have hlim := (π.essentialSubspace.subtypeL.continuous.tendsto _).comp
    (tendsto_multiplierExtension_apply π.isNondegenerate_restrictEssentialSubspace
      hC hl m (π.essentialSubspace.orthogonalProjectionOnto ξ))
  refine hlim.congr fun e => ?_
  rw [Function.comp_apply, Submodule.subtypeL_apply, π.coe_restrictEssentialSubspace_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, π.apply_starProjection_essentialSubspace]

/-- Strict left continuity of a norm-bounded family of multipliers implies strong continuity under
{lean}`π.nonUnitalMultiplierExtension`. -/
theorem continuous_nonUnitalMultiplierExtension_apply {X : Type*} [TopologicalSpace X]
    {u : X → 𝓜(ℂ, A)} (hu : ∀ a, Continuous fun x => (u x).fst a) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (ξ : H) :
    Continuous fun x => π.nonUnitalMultiplierExtension (u x) ξ := by
  simp_rw [π.nonUnitalMultiplierExtension_eq_extendByZero, Submodule.extendByZero_apply]
  exact π.essentialSubspace.subtypeL.continuous.comp <|
    continuous_multiplierExtension_apply π.isNondegenerate_restrictEssentialSubspace
      hu hC (π.essentialSubspace.orthogonalProjectionOnto ξ)

/-- When {lean}`π` is nondegenerate, {lean}`π.nonUnitalMultiplierExtension` agrees with the unital
extension {lean}`π.multiplierExtension hπ`. -/
theorem nonUnitalMultiplierExtension_eq_multiplierExtension (hπ : π.IsNondegenerate)
    (m : 𝓜(ℂ, A)) : π.nonUnitalMultiplierExtension m = π.multiplierExtension hπ m :=
  (eq_multiplierExtension_iff hπ).2 (π.nonUnitalMultiplierExtension_mul_eq_fst m)

end NonUnitalStarAlgHom
