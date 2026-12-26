/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Matrix.Spanning
import TauCeti.RepresentationTheory.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute irreducibility of matrix representations

For a matrix representation $`\rho`, a monoid homomorphism from $`G` to $`\mathrm{GL}(n, k)` over a
field, {name}`Representation.IsAbsolutelyIrreducible` asks, in Burnside's formulation, that the
matrices $`\rho g` span $`M_n(k)`. This file compares that condition with irreducibility after
extension of scalars, which is how absolute irreducibility of a residual Galois representation is
usually stated.

* The span criterion is unchanged by any field extension $`K / k`: the matrices $`\rho g` span
  $`M_n(k)` exactly when they span $`M_n(K)`.
* Over an algebraically closed field $`K`, Burnside's theorem identifies spanning with
  irreducibility. Hence $`\rho` is absolutely irreducible exactly when its extension of scalars to
  $`K` is irreducible, for any algebraically closed extension $`K`, such as an algebraic closure of
  $`k`.
* In dimension two a proper nonzero subrepresentation is a line, so $`\rho` fails to be absolutely
  irreducible exactly when its extension of scalars to an algebraically closed field has an
  invariant line ({name}`MonoidHom.HasInvariantLine`). This is the absolute reducibility of a
  two-dimensional residual representation, tested on any subgroup by restricting $`\rho` to it.

As a consequence, two values of a two-dimensional $`\rho` that anticommute make $`\rho` absolutely
irreducible away from characteristic $`2`.

## Main results

* {forward}`Representation.isAbsolutelyIrreducible_ofGL_iff`: the span criterion for
  $`\operatorname{ofGL}(\rho)`, in terms of the matrices $`\rho g`.
* {forward}`Representation.isAbsolutelyIrreducible_ofGL_map_iff`: absolute irreducibility is
  preserved and reflected by every field extension.
* {forward}`Representation.isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map`: $`\rho` is
  absolutely irreducible exactly when its extension of scalars to an algebraically closed field is
  irreducible.
* {forward}`MonoidHom.HasInvariantLine.not_isIrreducible_ofGL`: an invariant line rules out
  irreducibility in dimension at least two.
* {forward}`MonoidHom.hasInvariantLine_iff_not_isIrreducible_ofGL`: in dimension two, an invariant
  line is the same as reducibility.
* {forward}`MonoidHom.hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL`: in dimension two,
  $`\rho` has an invariant line over an algebraically closed extension exactly when it is not
  absolutely irreducible.
* {forward}`MonoidHom.HasInvariantLine.not_isAbsolutelyIrreducible_ofGL`: an invariant line over
  $`k` rules out absolute irreducibility in dimension at least two.
* {forward}`MonoidHom.isAbsolutelyIrreducible_ofGL_of_mul_eq_neg_mul`: anticommuting values give
  absolute irreducibility in dimension two, away from characteristic $`2`.

## References

* J.-P. Serre, _Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)_,
  Duke Math. J. 54 (1987), 179–230, §1.1, p. 180.
* F. Calegari, D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), 297–433, §3.1.
-/

public section

open Matrix Module

namespace Representation

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- *The span criterion for a matrix representation.* {lean}`ofGL ρ` is absolutely irreducible
exactly when {lean}`n` is nonempty and the matrices $`\rho g` span $`M_n(k)`. -/
theorem isAbsolutelyIrreducible_ofGL_iff {ρ : G →* GL n k} :
    (ofGL ρ).IsAbsolutelyIrreducible ↔
      Nonempty n ∧ Submodule.span k (Set.range fun g ↦ (ρ g : Matrix n n k)) = ⊤ := by
  rw [isAbsolutelyIrreducible_iff, finrank_fintype_fun_eq_card, Fintype.card_pos_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrange : Set.range (ofGL ρ) =
      (toLin' : Matrix n n k ≃ₗ[k] (n → k) →ₗ[k] n → k).toLinearMap ''
        Set.range fun g ↦ (ρ g : Matrix n n k) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun g ↦ ofGL_apply ρ g)
  rw [hrange, Submodule.span_image, Submodule.map_eq_top_iff]

/-- *Absolute irreducibility is invariant under field extension.* For a field extension $`K / k`,
the extension of scalars of {lean}`ρ` to {lean}`K` is absolutely irreducible exactly when {lean}`ρ`
is. -/
@[simp]
theorem isAbsolutelyIrreducible_ofGL_map_iff {K : Type*} [Field K] [Algebra k K]
    {ρ : G →* GL n k} :
    (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)).IsAbsolutelyIrreducible ↔
      (ofGL ρ).IsAbsolutelyIrreducible := by
  simp only [isAbsolutelyIrreducible_ofGL_iff, MonoidHom.comp_apply,
    GeneralLinearGroup.val_map_apply]
  exact and_congr_right fun _ ↦ span_range_map_algebraMap_eq_top_iff

/-- *Absolute irreducibility is irreducibility over an algebraic closure.* For an algebraically
closed extension {lean}`K` of {lean}`k`, the representation {lean}`ofGL ρ` is absolutely irreducible
exactly when its extension of scalars to {lean}`K` is irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra k K] {ρ : G →* GL n k} :
    (ofGL ρ).IsAbsolutelyIrreducible ↔
      (ofGL ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)).IsIrreducible := by
  rw [← isAbsolutelyIrreducible_ofGL_map_iff (K := K)]
  exact ⟨IsAbsolutelyIrreducible.isIrreducible, IsIrreducible.isAbsolutelyIrreducible⟩

end Representation

namespace MonoidHom

section Field

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
  {ρ : G →* GL n K}

/-- An invariant line of {lean}`ρ` as a subrepresentation of $`\operatorname{ofGL}(\rho)`. -/
private theorem hasInvariantLine_iff_exists_subrepresentation :
    ρ.HasInvariantLine ↔
      ∃ W : Subrepresentation (Representation.ofGL ρ), finrank K W.toSubmodule = 1 := by
  rw [hasInvariantLine_iff]
  constructor
  · rintro ⟨W, hW, hρ⟩
    exact ⟨⟨W, fun g v hv ↦ by simpa using hρ g v hv⟩, hW⟩
  · rintro ⟨W, hW⟩
    exact ⟨W.toSubmodule, hW, fun g v hv ↦ by simpa using W.apply_mem_toSubmodule g hv⟩

/-- *An invariant line obstructs irreducibility.* In dimension at least two, a line invariant
under every $`\rho g` is a proper nonzero subrepresentation of $`\operatorname{ofGL}(\rho)`. -/
theorem HasInvariantLine.not_isIrreducible_ofGL (h : ρ.HasInvariantLine)
    (hn : 1 < Fintype.card n) : ¬ (Representation.ofGL ρ).IsIrreducible := by
  intro hirr
  obtain ⟨W, hW⟩ := hasInvariantLine_iff_exists_subrepresentation.1 h
  rcases hirr.eq_bot_or_eq_top W with rfl | rfl
  · simp [Subrepresentation.toSubmodule_bot] at hW
  · rw [Subrepresentation.toSubmodule_top, finrank_top, finrank_fintype_fun_eq_card] at hW
    omega

/-- *Reducibility in dimension two.* A two-dimensional matrix representation over a field has an
invariant line exactly when it is not irreducible. -/
theorem hasInvariantLine_iff_not_isIrreducible_ofGL (hn : Fintype.card n = 2) :
    ρ.HasInvariantLine ↔ ¬ (Representation.ofGL ρ).IsIrreducible := by
  refine ⟨fun h ↦ h.not_isIrreducible_ofGL (by omega), fun h ↦ ?_⟩
  have hfin : finrank K (n → K) = 2 := by rw [finrank_fintype_fun_eq_card, hn]
  have : Nontrivial (Subrepresentation (Representation.ofGL ρ)) := by
    refine ⟨⊥, ⊤, fun hbt ↦ ?_⟩
    have := congrArg (fun W : Subrepresentation (Representation.ofGL ρ) ↦
      finrank K W.toSubmodule) hbt
    simp [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top, hfin] at this
  -- A subrepresentation other than `⊥` and `⊤` has dimension strictly between `0` and `2`.
  obtain ⟨W, hbot, htop⟩ : ∃ W : Subrepresentation (Representation.ofGL ρ), W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! hW
    exact h ⟨fun W ↦ (eq_or_ne W ⊥).imp_right (hW W)⟩
  refine hasInvariantLine_iff_exists_subrepresentation.2 ⟨W, ?_⟩
  have hpos : finrank K W.toSubmodule ≠ 0 := fun h0 ↦
    hbot (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h0))
  have hlt : finrank K W.toSubmodule < 2 := hfin ▸ Submodule.finrank_lt
    fun htop' ↦ htop (Subrepresentation.toSubmodule_injective htop')
  omega

end Field

section AlgClosed

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {ρ : G →* GL n k}

/-- *Absolute reducibility in dimension two.* For a two-dimensional matrix representation {lean}`ρ`
over a field {lean}`k` and an algebraically closed extension {lean}`K` of {lean}`k`, the extension
of scalars of {lean}`ρ` to {lean}`K` has an invariant line exactly when {lean}`ρ` is not absolutely
irreducible. Restricting {lean}`ρ` to a subgroup $`H` along {name}`Subgroup.subtype` of $`H` gives
the same test for absolute reducibility on $`H`. -/
theorem hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL (hn : Fintype.card n = 2)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp ρ).HasInvariantLine ↔
      ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  rw [hasInvariantLine_iff_not_isIrreducible_ofGL hn,
    Representation.isAbsolutelyIrreducible_ofGL_iff_isIrreducible_map (K := K)]

/-- *An invariant line obstructs absolute irreducibility.* In dimension at least two, a matrix
representation with an invariant line over {lean}`k` is not absolutely irreducible. -/
theorem HasInvariantLine.not_isAbsolutelyIrreducible_ofGL (h : ρ.HasInvariantLine)
    (hn : 1 < Fintype.card n) : ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible :=
  fun habs ↦ h.not_isIrreducible_ofGL hn habs.isIrreducible

/-- *Anticommuting values give absolute irreducibility.* If two values of a two-dimensional
matrix representation {lean}`ρ` over a field of characteristic other than $`2` anticommute,
{lean}`ρ g * ρ h = -(ρ h * ρ g)`, then {lean}`ρ` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_of_mul_eq_neg_mul (hn : Fintype.card n = 2)
    (h2 : (2 : k) ≠ 0) {g h : G}
    (hgh : (ρ g : Matrix n n k) * ρ h = -((ρ h : Matrix n n k) * ρ g)) :
    (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  by_contra habs
  refine not_hasInvariantLine_of_mul_eq_neg_mul (g := g) (h := h) ?_ ?_
    ((hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn
      (K := AlgebraicClosure k)).2 habs)
  · rwa [← map_ofNat (algebraMap k (AlgebraicClosure k)), ne_eq,
      FaithfulSMul.algebraMap_eq_zero_iff]
  · simp only [comp_apply, GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, hgh, map_neg]

end AlgClosed

end MonoidHom
