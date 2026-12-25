/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Extension

import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Parametric
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Reduction
import TauCeti.NumberTheory.NumberField.PlacesOver.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Subspace Theorem

Let $`K` be a number field, $`\mathrm{Sinf}` and $`\mathrm{Sfin}` finite sets of infinite and finite
places of $`K`, and at each of these places $`v` let $`L(v, i)`, $`i : \iota`, be linearly
independent linear forms on $`\iota \to F` for a finite extension $`F` of $`K`, measured by an
absolute value $`w(v)` of $`F` lying over $`v`. For $`\varepsilon > 0`, the *Subspace Theorem*
(Schmidt 1972, Schlickewei 1977) says that the nonzero points $`x : \iota \to K` with

$`\operatorname{approxProd}(\mathrm{Sinf}, \mathrm{Sfin}, w, L, x) \le \operatorname{mulHeight}(x)^{-\operatorname{card}(\iota) - \varepsilon}`

lie in finitely many proper subspaces of $`\iota \to K`, provided $`\iota` has at least two
elements. This hypothesis cannot be dropped: over $`\mathbb{Q}`, for a one-element $`\iota` with the
coordinate form at the real place and no finite places, every nonzero point is a solution, while the
only proper subspace is $`0`.

With coefficients in $`K` and each place measuring the forms itself
({forward}`TauCeti.NumberField.exists_finset_submodule_of_approxProd_le`) the theorem follows from
the parametric Subspace Theorem. The reduction
{name}`TauCeti.NumberField.exists_finset_submodule_forall_mem_or_smul_mem_approxDomain` covers, for
any level, the solutions of small height and those at which a form vanishes by finitely many proper
subspaces, and puts a nonzero multiple of every other solution $`x` into the approximation domain at
the level $`\operatorname{mulHeight}(x)` of one of finitely many exponent systems of negative
weight. Above a common level, the parametric theorem
{name}`TauCeti.NumberField.exists_finset_submodule_forall_approxDomain_subset` puts the domains of
each of these systems into finitely many proper subspaces, and a subspace containing a nonzero
multiple of $`x` contains $`x`.

With algebraic coefficients
({forward}`TauCeti.NumberField.exists_finset_submodule_of_approxProd_le_extension`) one passes to
the normal closure $`E` of $`F / K`, extends each $`w(v)` to $`E`, and applies the theorem over $`E`
to the conjugate system {name}`TauCeti.NumberField.conjSystem`. Its approximation product at the
points of $`K` is the $`[E : K]`-th power of the original one, and so is the height, so the
solutions over $`K` are solutions over $`E`. The proper subspaces of $`\iota \to E` containing them
restrict to proper subspaces of $`\iota \to K`.

## Main results

* {forward}`TauCeti.NumberField.exists_finset_submodule_of_approxProd_le`: the Subspace Theorem with
  coefficients in $`K`.
* {forward}`TauCeti.NumberField.exists_finset_submodule_of_approxProd_le_extension`: the Subspace
  Theorem with coefficients in a finite extension $`F` of $`K`.
* {forward}`TauCeti.NumberField.exists_finset_submodule_setOf_approxProd_le_subset_extension`: its
  form as an inclusion of the set of solutions in a finite union of proper subspaces.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press (2006),
  Theorem 7.2.2 and Remark 7.2.3.
* W. M. Schmidt, _Norm form equations_, Ann. of Math. 96 (1972), 526–551.
* H. P. Schlickewei, _The 𝔭-adic Thue–Siegel–Roth–Schmidt theorem_, Arch. Math. 29 (1977),
  267–270.
-/

public section

open Finset Height Module _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- *The Subspace Theorem with coefficients in {lean}`K`* (Schmidt 1972; Schlickewei 1977;
Bombieri–Gubler, Theorem 7.2.2 with $`F = K`). Let {lean}`ι` have at least two elements, let the
forms $`L(v)` be linearly independent at every place of {lean}`Sinf` and {lean}`Sfin`, and let
$`\varepsilon > 0`. Then finitely many proper subspaces of $`\iota \to K` contain every nonzero $`x`
with
{lean}`fun x : ι → K => approxProd Sinf Sfin id L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`. -/
theorem exists_finset_submodule_of_approxProd_le [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin id L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  obtain ⟨S₀, L', C, hL'Inf, hL'Fin, hC, hcov⟩ :=
    exists_finset_submodule_forall_mem_or_smul_mem_approxDomain Sinf Sfin L hLInf hLFin hε
  -- The parametric theorem for each of the finitely many exponent systems, and a level above
  -- all the levels it gives.
  have hpar (c : AbsoluteValue K ℝ → ι → ℝ) (hc : c ∈ C) :=
    exists_finset_submodule_forall_approxDomain_subset hL'Inf hL'Fin
      ((hC c hc).trans_lt (by linarith))
  choose! U hU Q hQ using hpar
  obtain ⟨Q₀, hQ₀⟩ := (C.image Q).exists_le
  obtain ⟨U₀, hU₀, hcov₀⟩ := hcov Q₀
  refine ⟨U₀ ∪ C.biUnion U, ?_, fun x hx happrox ↦ ?_⟩
  · simp only [forall_mem_union, mem_biUnion, forall_exists_index, and_imp]
    exact ⟨hU₀, fun W c hc hW ↦ hU c hc W hW⟩
  obtain ⟨W, hW, hxW⟩ | ⟨hQx, a, ha, c, hc, hax⟩ := hcov₀ x hx happrox
  · exact ⟨W, mem_union_left _ hW, hxW⟩
  -- A nonzero multiple of `x` lies in a domain above the level of its system, and so in one of
  -- the subspaces the parametric theorem gives for that system; then so does `x`.
  obtain ⟨W, hW, hsub⟩ := hQ c hc (mulHeight x) ((hQ₀ _ (mem_image_of_mem Q hc)).trans hQx)
  refine ⟨W, mem_union_right _ (mem_biUnion.2 ⟨c, hc, hW⟩), ?_⟩
  simpa [ha] using W.smul_mem a⁻¹ (hsub hax)

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]

/-- *The Subspace Theorem with algebraic coefficients* (Schmidt 1972; Schlickewei 1977;
Bombieri–Gubler, Theorem 7.2.2 and Remark 7.2.3). Let {lean}`F` be a finite extension of {lean}`K`,
at every place $`v` of {lean}`Sinf` and {lean}`Sfin` let $`w(v)` be an absolute value of {lean}`F`
lying over $`v` and the forms $`L(v)` on $`\iota \to F` be linearly independent over {lean}`F`, let
{lean}`ι` have at least two elements, and let $`\varepsilon > 0`. Then finitely many proper
subspaces of $`\iota \to K` contain every nonzero $`x : \iota \to K` with
{lean}`fun x : ι → K => approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`. -/
theorem exists_finset_submodule_of_approxProd_le_extension [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  -- A finite Galois extension `E` of `K` containing `F`.
  let E := IntermediateField.normalClosure K F (AlgebraicClosure F)
  have : NumberField E := .of_module_finite K E
  -- Extend `w v` to an absolute value `w' v` of `E` at every place of `Sinf` and `Sfin`.
  have hext (v : AbsoluteValue K ℝ) : ∃ u : AbsoluteValue E ℝ,
      ((∃ v' ∈ Sinf, v'.val = v) ∨ ∃ v' ∈ Sfin, v'.val = v) → u.LiesOver (w v) := by
    by_cases hv : (∃ v' ∈ Sinf, v'.val = v) ∨ ∃ v' ∈ Sfin, v'.val = v
    · rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
      · have := hwInf v' hv'
        obtain ⟨u, hu⟩ := exists_liesOver_of_liesOver (E := E) (.inl v'.isInfinitePlace) (w v'.val)
        exact ⟨u, fun _ ↦ hu⟩
      · have := hwFin v' hv'
        obtain ⟨u, hu⟩ := exists_liesOver_of_liesOver (E := E) (.inr v'.isFinitePlace) (w v'.val)
        exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨(Classical.arbitrary (InfinitePlace E)).val, fun h ↦ (hv h).elim⟩
  choose w' hw' using hext
  have hw'Inf (v : InfinitePlace K) (hv : v ∈ Sinf) : (w' v.val).LiesOver (w v.val) :=
    hw' _ (.inl ⟨v, hv, rfl⟩)
  have hw'Fin (v : FinitePlace K) (hv : v ∈ Sfin) : (w' v.val).LiesOver (w v.val) :=
    hw' _ (.inr ⟨v, hv, rfl⟩)
  -- The theorem over `E` for the conjugate system, which is linearly independent at every place
  -- of `E` above `Sinf` and `Sfin`.
  obtain ⟨T, hT, hTx⟩ := exists_finset_submodule_of_approxProd_le
    (InfinitePlace.placesAbove E Sinf) (FinitePlace.placesAbove E Sfin) (conjSystem w' L)
    (fun W hW ↦ by
      obtain ⟨v, hv, _⟩ := InfinitePlace.mem_placesAbove.1 hW
      exact (W.linearIndependent_conjSystem_iff v).2 (hLInf v hv))
    (fun W hW ↦ by
      obtain ⟨v, hv, _⟩ := FinitePlace.mem_placesAbove.1 hW
      exact (W.linearIndependent_conjSystem_iff v).2 (hLFin v hv)) hε
  -- Its approximation product at the points of `K` is the `[E : K]`-th power of the original one,
  -- so its subspaces restrict to a cover over `K`.
  obtain ⟨T₀, -, hT₀, hmem⟩ := exists_finset_submodule_of_approxProd_le_of_cover_placesAbove
    (fun x _ ↦ (approxProd_conjSystem hwInf hwFin hw'Inf hw'Fin x).le) T hT
    fun x hx ↦ hTx _ fun h ↦ hx <| funext fun j ↦ by
      simpa using congrFun h j
  exact ⟨T₀, hT₀, hmem⟩

/-- *The Subspace Theorem with algebraic coefficients, inclusion form*: under the hypotheses of
{name}`TauCeti.NumberField.exists_finset_submodule_of_approxProd_le_extension`, the set of nonzero
$`x : \iota \to K` with
{lean}`fun x : ι → K => approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)` lies
in the union of finitely many proper subspaces of $`\iota \to K`. -/
theorem exists_finset_submodule_setOf_approxProd_le_subset_extension [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)}
        ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hTx⟩ :=
    exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwInf hwFin L hLInf hLFin hε
  refine ⟨T, hT, fun x ⟨hx, hle⟩ ↦ ?_⟩
  obtain ⟨W, hW, hxW⟩ := hTx x hx hle
  exact Set.mem_biUnion hW hxW

end TauCeti.NumberField
