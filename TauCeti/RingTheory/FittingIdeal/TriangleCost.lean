/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Algebra.Module.FunctionModule
public import TauCeti.RingTheory.FittingIdeal.Length
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Fitting ideals of modules with a triangle cost

Let $`O` be a discrete valuation ring with valuation $`v`, $`R = O[X_j : j \in J]` for a linear
order $`J`, and $`N \subseteq R^{\iota}` a module of relations, $`\iota` finite. Fix an $`O`-linear
map $`\Phi : V \to R^{\iota}`, a map $`z : G \to V` from a set $`G`, and $`p \in O`. The _module of
functions_ of $`N` ({name}`Submodule.functionModule`) is the $`O`-module of the functions
$`g \mapsto \Psi(z(g))` on $`G`, for the $`O`-linear $`\Psi : V \to O / (p)` vanishing on
$`\Phi^{-1}(N)`; it stands in for a module of cocycles with values in $`O / (p)`.

The relations $`\Phi(z(\tau(j))) \equiv X_j \Phi(z(\varphi(j)))` and
$`\Phi (z (\tau' j)) \equiv X_j \Phi (z (\varphi' j))` tie the variable $`X_j` to elements of $`G`.
A module $`Z` of functions has _triangle cost_ $`(I, C, b)`, for a finite $`I \subseteq J`, if for
some $`A \subseteq G`, with $`Z_0` the members of $`Z` vanishing on $`A`, the equality in $`Z_0` of
the values at $`\tau j` and $`\tau' j` is forced, up to $`C` and for each $`j \in I` in turn, by the
equalities at the earlier variables, and the length of $`Z / Z_0` plus the length modulo
$`C`-torsion of any submodule of $`Z_0` whose members vanish at all $`\tau j`, $`\tau' j` and agree
at $`\varphi j`, $`\varphi' j` for $`j \in I` is at most $`b`. The main theorem
({forward}`Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost`) produces from a triangle
cost an element of the Fitting ideal of $`R^{\iota} / N` divisible by $`\prod_{j \in I} X_j`: some
$`F \in R` with $`F \prod_{j \in I} X_j` in the Fitting ideal has
$`v(F(0)) \le b + (\#I + \#\iota) v(C)`. In Ribet's method to first order, this bounds the
contribution of the characters without counting their cocycles.

The proof enlarges $`N` in three stages. First by the relations $`\Phi(z(a))`, $`a \in A`, which
costs the length of their image in $`R^{\iota} / N`
({name}`Submodule.pow_mul_mem_minorsIdeal_of_length_map_mkQ_le`), at most the length of $`Z / Z_0`
by duality with values in $`O / (p)` ({name}`Submodule.length_map_mkQ_span_image_le`). Then by the
relations $`\Phi(z(\varphi(j))) - \Phi(z(\varphi'(j)))`, $`j \in I`, in increasing order of $`j`:
the triangle condition makes $`C X_j` multiply each into the module reached before it
({name}`Submodule.prod_colon_mul_minorsIdeal_sup_span_image_le`). Finally the Fitting ideal is read
at $`X = 0` ({name}`Submodule.exists_mem_minorsIdeal_addVal_eq_length`), where the colength of the
relations is the length of their module of functions ({name}`Submodule.length_functionModule`),
bounded by a length modulo $`C`-torsion because that module is detected by finitely many points
({name}`Submodule.functionModule_isDetectedBy_range`, {name}`Submodule.IsDetectedBy.length_le`).

## Main definitions

* {forward}`Submodule.HasTriangleCost`: $`Z` has triangle cost $`(I, C, b)` along
  $`\tau, \tau', \varphi, \varphi'`.

## Main results

* {forward}`Submodule.hasTriangleCost_iff`, {forward}`Submodule.HasTriangleCost.mono`: unfolding a
  triangle cost, and raising its bound.
* {forward}`Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost`: the Fitting ideal of a
  module of relations whose module of functions has a triangle cost.

## References

* [Stacks Project, Tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6), for Fitting ideals.

## Provenance

The three-stage proof follows the method of
[New.Selmer.exists\_mul\_prod\_X\_mem\_fittingIdeal](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean#L137)
in
grh-lean (https://github.com/lsernau/grh-lean, file
[src/New/Congruences/FirstOrder/FittingBlock.lean](https://github.com/lsernau/grh-lean/blob/main/src/New/Congruences/FirstOrder/FittingBlock.lean),
Apache 2.0, Copyright 2026 Anthropic, PBC); no grh-lean code was read or copied.
-/

public section

noncomputable section

open IsDiscreteValuationRing Module MvPolynomial

namespace Submodule

section TriangleCost

variable {O G B J : Type*} [CommRing O] [AddCommGroup B] [Module O B] [LinearOrder J]

/-- A module {lean}`Z` of functions $`G \to B` has _triangle cost_ $`(I, C, b)`, for
$`\tau, \tau', \varphi, \varphi' : J \to G` with {lean}`J` linearly ordered, $`I \subseteq J`,
$`C \in O` and {lean}`(b : ℕ∞)`, if for some $`A \subseteq G`, with $`Z_0` the members of {lean}`Z`
vanishing on $`A`:
* for $`j \in I` and $`c \in Z_0` with $`c(\tau(i)) = c(\tau'(i))` for all $`i < j` and
  $`c(\varphi(i)) = c(\varphi'(i))` for the $`i < j` in {lean}`I`,
  $`C \cdot c(\tau(j)) = C \cdot c(\tau'(j))`;
* for every submodule $`Z_1 \subseteq Z_0` whose members vanish at all $`\tau j`, $`\tau' j` and
  have $`c(\varphi(j)) = c(\varphi'(j))` for $`j \in I`, the length of $`Z / Z_0` plus the length of
  $`Z_1` modulo its {name}`C`-torsion is at most {lean}`b`. -/
def HasTriangleCost (Z : Submodule O (G → B)) (τ τ' φ φ' : J → G) (I : Finset J) (C : O)
    (b : ℕ∞) : Prop :=
  ∃ A : Set G,
    (∀ j ∈ I, ∀ c ∈ Z ⊓ pi A (fun _ ↦ ⊥), (∀ i < j, c (τ i) = c (τ' i)) →
      (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) → C • c (τ j) = C • c (τ' j)) ∧
    ∀ Z₁ : Submodule O (G → B), Z₁ ≤ Z ⊓ pi A (fun _ ↦ ⊥) →
      (∀ c ∈ Z₁, ∀ j, c (τ j) = 0 ∧ c (τ' j) = 0) → (∀ c ∈ Z₁, ∀ j ∈ I, c (φ j) = c (φ' j)) →
      length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype) + length O (Z₁ ⧸ torsionBy O Z₁ C) ≤ b

variable {Z : Submodule O (G → B)} {τ τ' φ φ' : J → G} {I : Finset J} {C : O} {b : ℕ∞}

/-- Unfolding {name}`Submodule.HasTriangleCost`. -/
theorem hasTriangleCost_iff : Z.HasTriangleCost τ τ' φ φ' I C b ↔ ∃ A : Set G,
    (∀ j ∈ I, ∀ c ∈ Z ⊓ pi A (fun _ ↦ ⊥), (∀ i < j, c (τ i) = c (τ' i)) →
      (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) → C • c (τ j) = C • c (τ' j)) ∧
    ∀ Z₁ : Submodule O (G → B), Z₁ ≤ Z ⊓ pi A (fun _ ↦ ⊥) →
      (∀ c ∈ Z₁, ∀ j, c (τ j) = 0 ∧ c (τ' j) = 0) → (∀ c ∈ Z₁, ∀ j ∈ I, c (φ j) = c (φ' j)) →
      length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype) + length O (Z₁ ⧸ torsionBy O Z₁ C) ≤ b :=
  Iff.rfl

/-- A triangle cost $`(I, C, b)` is a triangle cost $`(I, C, b')` for every $`b' \ge b`. -/
theorem HasTriangleCost.mono (h : Z.HasTriangleCost τ τ' φ φ' I C b) {b' : ℕ∞} (hb : b ≤ b') :
    Z.HasTriangleCost τ τ' φ φ' I C b' :=
  let ⟨A, ha, hb'⟩ := h
  ⟨A, ha, fun Z₁ h₁ h₂ h₃ ↦ (hb' Z₁ h₁ h₂ h₃).trans hb⟩

end TriangleCost

section Main

variable {O J G V ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [LinearOrder J] [AddCommGroup V] [Module O V]
  {N : Submodule (MvPolynomial J O) (ι → MvPolynomial J O)} {Φ : V →ₗ[O] ι → MvPolynomial J O}
  {z : G → V} {p : O} {τ τ' φ φ' : J → G} {I : Finset J} {C : O}

/-- *One step of the triangle.* Let $`N_j` be {lean}`N` enlarged by the relations $`\Phi(z(a))`,
$`a \in A`, and $`\Phi(z(\varphi(i))) - \Phi(z(\varphi'(i)))`, $`i \in I`, $`i < j`. If the members
of the module of functions of {lean}`N` vanishing on {lean}`A` satisfy the triangle condition at
$`j \in I`, then $`C X_j` multiplies {lean}`Φ (z (φ j)) - Φ (z (φ' j))` into $`N_j`. -/
private theorem C_mul_X_mem_colon (hp : p ≠ 0) {A : Set G}
    (hA : ∀ j ∈ I, ∀ c ∈ N.functionModule Φ z p ⊓ pi A (fun _ ↦ ⊥),
      (∀ i < j, c (τ i) = c (τ' i)) → (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) →
        C • c (τ j) = C • c (τ' j))
    (hpN : ∀ v, Φ (p • v) ∈ N)
    (hτ : ∀ j, Φ (z (τ j)) - (X j : MvPolynomial J O) • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j, Φ (z (τ' j)) - (X j : MvPolynomial J O) • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∉ I → ∀ v, (X i : MvPolynomial J O) • v ∈ N) {j : J} (hj : j ∈ I) :
    MvPolynomial.C C * X j ∈ (N ⊔ span (MvPolynomial J O) (span O (Φ '' (z '' A)) : Set _) ⊔
      span (MvPolynomial J O) ((fun i ↦ Φ (z (φ i)) - Φ (z (φ' i))) '' {i | i ∈ I ∧ i < j})).colon
        {Φ (z (φ j)) - Φ (z (φ' j))} := by
  set w := fun i ↦ Φ (z (φ i)) - Φ (z (φ' i))
  set Nj := N ⊔ span (MvPolynomial J O) (span O (Φ '' (z '' A)) : Set _) ⊔
    span (MvPolynomial J O) (w '' {i | i ∈ I ∧ i < j})
  have hN : N ≤ Nj := le_sup_left.trans le_sup_left
  have hw (i : J) (hi : i ∈ I) (hij : i < j) : w i ∈ Nj :=
    mem_sup_right (subset_span ⟨i, ⟨hi, hij⟩, rfl⟩)
  have hτw (i : J) : Φ (z (τ i)) - Φ (z (τ' i)) - (X i : MvPolynomial J O) • w i ∈ N := by
    convert sub_mem (hτ i) (hτ' i) using 1
    simp only [w, smul_sub]
    abel
  -- The triangle condition at `j`, dualized: `C (z (τ j) - z (τ' j))` lies in `Φ⁻¹(N_j)`.
  have key : Φ (C • (z (τ j) - z (τ' j))) ∈ Nj := by
    by_contra hx
    set Wj := (Nj.restrictScalars O).comap Φ
    obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_linearMap_quotient_span_singleton_apply_ne_zero hp
      (smul_quotient_comap_eq_zero fun v ↦ hN (hpN v)) (x := Wj.mkQ (C • (z (τ j) - z (τ' j)))) (by
        rw [ne_eq, mkQ_apply, Quotient.mk_eq_zero]
        simpa [Wj] using hx)
    have hvan (v : V) (hv : Φ v ∈ Nj) : Ψ (Wj.mkQ v) = 0 := by
      rw [mkQ_apply, (Quotient.mk_eq_zero _).2 (by simpa [Wj] using hv), map_zero]
    have heq (g g' : G) (h : Φ (z g) - Φ (z g') ∈ Nj) :
        Ψ (Wj.mkQ (z g)) = Ψ (Wj.mkQ (z g')) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact hvan _ (by rwa [map_sub])
    have hc : (fun g ↦ Ψ (Wj.mkQ (z g))) ∈ N.functionModule Φ z p ⊓ pi A (fun _ ↦ ⊥) := by
      refine ⟨functionModule_le_functionModule (fun v hv ↦ hN hv) (apply_mkQ_mem_functionModule Ψ),
        mem_pi.2 fun a ha ↦ (mem_bot O).2 (hvan _ ?_)⟩
      exact mem_sup_left (mem_sup_right (subset_span (subset_span ⟨z a, ⟨a, ha, rfl⟩, rfl⟩)))
    refine hΨ ?_
    have := hA j hj _ hc (fun i hij ↦ heq _ _ ?_) fun i hi hij ↦ heq _ _ (hw i hi hij)
    · rw [map_smul, map_smul, map_sub, map_sub, smul_sub, sub_eq_zero]
      exact this
    · by_cases hi : i ∈ I
      · simpa using add_mem (hN (hτw i)) (smul_mem _ (X i) (hw i hi hij))
      · exact hN (by simpa using add_mem (hτw i) (hI j hj i hij hi (w i)))
  -- `C X_j w_j = C (Φ (z (τ j)) - Φ (z (τ' j))) - C (Φ (z (τ j)) - Φ (z (τ' j)) - X_j w_j)`.
  rw [mem_colon_singleton, MvPolynomial.C_mul', smul_assoc]
  have h := sub_mem (by simpa [map_smul, map_sub] using key) (smul_of_tower_mem _ C (hN (hτw j)))
  rwa [← smul_sub, sub_sub_cancel] at h

/-- *The first two stages.* If the relations $`\Phi(z(a))`, $`a \in A`, have image of length at most
{lean}`n` in $`R^{\iota} / N` and the triangle condition holds for {lean}`A`, then
$`\varpi^n C^{\#I} \prod_{j \in I} X_j` multiplies the minors of {lean}`N` enlarged by these
relations and by the $`\Phi(z(\varphi(j))) - \Phi(z(\varphi'(j)))`, $`j \in I`, into those of
{lean}`N`. -/
private theorem C_mul_prod_X_mem_minorsIdeal (hp : p ≠ 0) {A : Set G}
    (hA : ∀ j ∈ I, ∀ c ∈ N.functionModule Φ z p ⊓ pi A (fun _ ↦ ⊥),
      (∀ i < j, c (τ i) = c (τ' i)) → (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) →
        C • c (τ j) = C • c (τ' j))
    (hpN : ∀ v, Φ (p • v) ∈ N)
    (hτ : ∀ j, Φ (z (τ j)) - (X j : MvPolynomial J O) • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j, Φ (z (τ' j)) - (X j : MvPolynomial J O) • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∉ I → ∀ v, (X i : MvPolynomial J O) • v ∈ N) {ϖ : O}
    (hϖ : Irreducible ϖ) {n : ℕ}
    (hn : length O ((span O (Φ '' (z '' A))).map (N.restrictScalars O).mkQ) ≤ n) {k : ℕ}
    {F : MvPolynomial J O}
    (hF : F ∈ (N ⊔ span (MvPolynomial J O) (span O (Φ '' (z '' A)) : Set _) ⊔
      span (MvPolynomial J O) ((fun i ↦ Φ (z (φ i)) - Φ (z (φ' i))) '' I)).minorsIdeal k) :
    MvPolynomial.C (ϖ ^ n * C ^ I.card) * F * ∏ j ∈ I, X j ∈ N.minorsIdeal k := by
  have hprod : ∏ j ∈ I, (MvPolynomial.C C * X j) ∈ ∏ j ∈ I,
      (N ⊔ span (MvPolynomial J O) (span O (Φ '' (z '' A)) : Set _) ⊔
        span (MvPolynomial J O) ((fun i ↦ Φ (z (φ i)) - Φ (z (φ' i))) '' {i | i ∈ I ∧ i < j})).colon
          {Φ (z (φ j)) - Φ (z (φ' j))} :=
    Ideal.prod_mem_prod fun j hj ↦ C_mul_X_mem_colon hp hA hpN hτ hτ' hI hj
  have h := pow_mul_mem_minorsIdeal_of_length_map_mkQ_le hϖ hn
    (prod_colon_mul_minorsIdeal_sup_span_image_le _ _ I k (Ideal.mul_mem_mul hprod hF))
  convert h using 1
  simp only [Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_pow,
    MvPolynomial.algebraMap_eq]
  ring

omit [LinearOrder J] in
/-- *Reading at $`X = 0`.* Let {lean}`N''` contain {lean}`N`, the relations $`\Phi(z(a))` for
$`a \in A` and the relations $`\Phi(z(\varphi(j))) - \Phi(z(\varphi'(j)))` for $`j \in I`, and let
$`U \subseteq O^{\iota}` be its image at $`X = 0`. The module of functions of $`U` is a submodule
$`Z_1` of the second triangle cost condition for {lean}`A`, so the colength of $`U` plus the length
of $`Z / Z_0` is at most $`b + \#\iota \, v(C)`. -/
private theorem length_quotient_map_add_le [Fintype ι] [DecidableEq ι] {gen : ι → G} {A : Set G}
    {b : ℕ∞} (hp : p ≠ 0) (hpN : ∀ v, Φ (p • v) ∈ N)
    (hgen : ∀ i, Φ (z (gen i)) - Pi.single i 1 ∈ N)
    (hτ : ∀ j, Φ (z (τ j)) - (X j : MvPolynomial J O) • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j, Φ (z (τ' j)) - (X j : MvPolynomial J O) • Φ (z (φ' j)) ∈ N)
    (hAb : ∀ Z₁ : Submodule O (G → O ⧸ Ideal.span {p}),
      Z₁ ≤ N.functionModule Φ z p ⊓ pi A (fun _ ↦ ⊥) →
      (∀ c ∈ Z₁, ∀ j, c (τ j) = 0 ∧ c (τ' j) = 0) → (∀ c ∈ Z₁, ∀ j ∈ I, c (φ j) = c (φ' j)) →
      length O (N.functionModule Φ z p ⧸ (pi A fun _ ↦ ⊥).comap (N.functionModule Φ z p).subtype) +
        length O (Z₁ ⧸ torsionBy O Z₁ C) ≤ b)
    {N'' : Submodule (MvPolynomial J O) (ι → MvPolynomial J O)} (hN : N ≤ N'')
    (hA : ∀ a ∈ A, Φ (z a) ∈ N'') (hw : ∀ j ∈ I, Φ (z (φ j)) - Φ (z (φ' j)) ∈ N'') :
    length O ((ι → O) ⧸ (N''.restrictScalars O).map
        ((aeval (R := O) (0 : J → O)).toLinearMap.compLeft ι)) +
      length O (N.functionModule Φ z p ⧸ (pi A fun _ ↦ ⊥).comap (N.functionModule Φ z p).subtype)
      ≤ b + Fintype.card ι • addVal O C := by
  classical
  set ev := (aeval (R := O) (0 : J → O)).toLinearMap.compLeft ι
  set U := (N''.restrictScalars O).map ev
  have hev (v) (hv : v ∈ N'') : ev v ∈ U := mem_map_of_mem hv
  have hevX (i : J) (v : ι → MvPolynomial J O) : ev ((X i : MvPolynomial J O) • v) = 0 := by
    ext k
    simp [ev]
  set Z'' := U.functionModule (ev ∘ₗ Φ) z p
  have heq (c) (hc : c ∈ Z'') (g g' : G) (h : ev (Φ (z g)) - ev (Φ (z g')) ∈ U) : c g = c g' := by
    obtain ⟨Ψ, hΨ, hc⟩ := mem_functionModule.1 hc
    rw [← hc, ← hc, ← sub_eq_zero, ← map_sub]
    exact hΨ _ (by simpa using h)
  have hzero (c) (hc : c ∈ Z'') (g : G) (h : ev (Φ (z g)) ∈ U) : c g = 0 := by
    obtain ⟨Ψ, hΨ, hc⟩ := mem_functionModule.1 hc
    rw [← hc]
    exact hΨ _ h
  have hτU (j : J) : ev (Φ (z (τ j))) ∈ U := by
    have h := hev _ (hN (hτ j))
    rwa [map_sub, hevX, sub_zero] at h
  have hτ'U (j : J) : ev (Φ (z (τ' j))) ∈ U := by
    have h := hev _ (hN (hτ' j))
    rwa [map_sub, hevX, sub_zero] at h
  have hb := hAb Z''
    (le_inf (functionModule_le_functionModule fun v hv ↦ hev _ (hN hv)) fun c hc ↦
      mem_pi.2 fun a ha ↦ (mem_bot O).2 (hzero c hc a (hev _ (hA a ha))))
    (fun c hc j ↦ ⟨hzero c hc _ (hτU j), hzero c hc _ (hτ'U j)⟩)
    fun c hc j hj ↦ heq c hc _ _ (by simpa using hev _ (hw j hj))
  have hsingle (i : ι) : ev (Pi.single i 1) = Pi.single i 1 := by
    ext k
    by_cases h : k = i <;> simp [ev, h]
  have hU := length_quotient_le_length_functionModule_quotient_add (N := U) (Φ := ev ∘ₗ Φ) (z := z)
    (gen := gen) hp (fun v ↦ hev _ (hN (hpN v)))
    (fun i ↦ by simpa [hsingle] using hev _ (hN (hgen i))) C
  calc _ ≤ length O (Z'' ⧸ torsionBy O Z'' C) + Fintype.card ι • addVal O C +
        length O (N.functionModule Φ z p ⧸
          (pi A fun _ ↦ ⊥).comap (N.functionModule Φ z p).subtype) := by gcongr
    _ ≤ b + Fintype.card ι • addVal O C := by
      rw [add_right_comm, add_comm (length O (Z'' ⧸ _))]
      gcongr

variable (N) in
/-- *Fitting ideals of modules with a triangle cost.* Let {lean}`O` be a discrete valuation ring,
{lean}`J` a linear order, $`R = O[X_j : j \in J]`, $`N \subseteq R^{\iota}` a submodule for a finite
{lean}`ι`, and $`\Phi : V \to R^{\iota}`, $`z : G \to V`, $`p \ne 0`, {lean}`gen : ι → G`,
$`\tau, \tau', \varphi, \varphi' : J \to G`, $`I \subseteq J` finite and $`C \in O`. Suppose that
the module of functions of {lean}`N` has triangle cost $`(I, C, b)`, that $`\Phi (p \cdot v) \in N`
for all $`v`, that $`\Phi(z(\operatorname{gen}(i))) - e_i \in N` for all $`i`, that
$`\Phi(z(\tau(j))) - X_j \Phi(z(\varphi(j)))` and $`\Phi (z (\tau' j)) - X_j \Phi (z (\varphi' j))`
lie in {lean}`N`, and that for $`j \in I` and $`i < j` either $`i \in I` or
$`X_i R^{\iota} \subseteq N`. Then some $`F \in R` has $`v(F(0)) \le b + (\#I + \#\iota) v(C)` and
$`F \prod_{j \in I} X_j` in the Fitting ideal {lean}`N.minorsIdeal (Fintype.card ι)` of
$`R^{\iota} / N`. For a finite $`s \subseteq G`, the case $`\iota = s`,
$`\operatorname{gen} = (\uparrow)` reads $`R^s`, $`e_g` and $`\#s`. -/
theorem exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost [Fintype ι] [DecidableEq ι]
    {gen : ι → G} {b : ℕ∞} (hp : p ≠ 0)
    (hZ : (N.functionModule Φ z p).HasTriangleCost τ τ' φ φ' I C b)
    (hpN : ∀ v, Φ (p • v) ∈ N) (hgen : ∀ i, Φ (z (gen i)) - Pi.single i 1 ∈ N)
    (hτ : ∀ j, Φ (z (τ j)) - (X j : MvPolynomial J O) • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j, Φ (z (τ' j)) - (X j : MvPolynomial J O) • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∉ I → ∀ v, (X i : MvPolynomial J O) • v ∈ N) :
    ∃ F : MvPolynomial J O,
      addVal O (constantCoeff F) ≤ b + (I.card + Fintype.card ι) • addVal O C ∧
        F * ∏ j ∈ I, X j ∈ N.minorsIdeal (Fintype.card ι) := by
  obtain ⟨A, hAa, hAb⟩ := hZ
  set Z := N.functionModule Φ z p
  have hZ₀ : length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype) ≤ b :=
    le_self_add.trans (hAb ⊥ bot_le (by simp) (by simp))
  set w := fun i ↦ Φ (z (φ i)) - Φ (z (φ' i))
  set NA := N ⊔ span (MvPolynomial J O) (span O (Φ '' (z '' A)) : Set (ι → MvPolynomial J O))
  set N'' := NA ⊔ span (MvPolynomial J O) (w '' I)
  set π := aeval (R := O) (0 : J → O)
  have hlen := length_quotient_map_add_le hp hpN hgen hτ hτ' hAb (N'' := N'')
    (le_sup_left.trans le_sup_left)
    (fun a ha ↦ mem_sup_left (mem_sup_right (subset_span (subset_span ⟨z a, ⟨a, ha, rfl⟩, rfl⟩))))
    fun j hj ↦ mem_sup_right (subset_span ⟨j, hj, rfl⟩)
  have hcost := length_map_mkQ_span_image_le (N := N) (z := z) hp hpN A
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨F'', hF'', hval⟩ := exists_mem_minorsIdeal_addVal_eq_length π N''
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hb (hcost.trans hZ₀))
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  refine ⟨MvPolynomial.C (ϖ ^ n * C ^ I.card) * F'', ?_, ?_⟩
  · have hcc : constantCoeff F'' = π F'' := by simp [π]
    rw [map_mul, constantCoeff_C, addVal_mul, addVal_mul, addVal_pow, addVal_pow,
      addVal_uniformizer hϖ, hcc, hval]
    calc n • (1 : ℕ∞) + I.card • addVal O C +
          length O ((ι → O) ⧸ (N''.restrictScalars O).map (π.toLinearMap.compLeft ι))
        ≤ length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype) + I.card • addVal O C +
          length O ((ι → O) ⧸ (N''.restrictScalars O).map (π.toLinearMap.compLeft ι)) := by
          gcongr
          simpa [hn] using hcost
      _ = (length O ((ι → O) ⧸ (N''.restrictScalars O).map (π.toLinearMap.compLeft ι)) +
          length O (Z ⧸ (pi A fun _ ↦ ⊥).comap Z.subtype)) + I.card • addVal O C := by ring
      _ ≤ b + Fintype.card ι • addVal O C + I.card • addVal O C := by gcongr
      _ = b + (I.card + Fintype.card ι) • addVal O C := by rw [add_smul]; ring
  · exact C_mul_prod_X_mem_minorsIdeal hp hAa hpN hτ hτ' hI hϖ hn.ge hF''

end Main

end Submodule
