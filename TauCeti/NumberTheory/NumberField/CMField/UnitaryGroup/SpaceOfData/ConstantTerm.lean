/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant terms along the coordinates of positive degree

Let $`V = (J, x)` be a hermitian space over a CM field $`E` with an adelic frame of signs $`s` on
$`\iota`, and $`\deg : \iota \to \mathbb{Z}` a degree with $`J(r, r') = 0` when
$`\deg r + \deg r' > 0`. Then the subspace $`Z_+` of vectors supported in positive degree is
isotropic. For a bounded form $`\theta` on $`\mathcal{S}(V)` invariant under $`x^{-1} E^{\iota}` and
a finite measure $`\nu` on $`Z_+(\mathbb{A}) / Z_+(E)`, the _constant term_ at an adelic vector $`w`
is the continuous linear form
$`f \mapsto \int \theta(\varrho(x^{-1} v)\,\varrho(x^{-1} w)\, f)\, d\nu(v)`.

## Main definitions

* {forward}`TauCeti.posDegreeSubspace`: the vectors of $`E^{\iota}` vanishing on the coordinates of
  degree $`\le 0`.
* {forward}`TauCeti.FramedHermitianSpace.constantTerm`: the constant term at $`w`, a form on
  $`\mathcal{S}(V)`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_mem_posDegreeSubspace`: $`Z_+` is
  isotropic.
* {forward}`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one`:
  the adelic datum pairs $`Z_+(\mathbb{A})` trivially with the rational vectors of degree $`\ge 0`.
* {forward}`TauCeti.FramedHermitianSpace.constantTerm_eq_integral`: the constant term as a mean.
* {forward}`TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_congr`: rational shift
  invariance.
* {forward}`TauCeti.FramedHermitianSpace.constantTerm_eq_adelicHeisenbergDatum_mul`: the shift law.

## References

Adapted from the source's constant-term definition, its lemma on the congruence of the constant term
under rational vectors and its lemma writing the constant term as a homomorphism bicharacter times a
constant term in [grh/src/Lib/Weil/Periods/ConstantTerm.lean][ConstantTerm] of grh-lean
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). There $`\theta` is evaluation at $`0` on a space of
graded homomorphisms; here the space, the degree and $`\theta` are arbitrary.

[ConstantTerm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} {deg : ι → ℤ}

variable (E) in
/-- The subspace $`Z_+` of $`E^{\iota}` of the vectors vanishing on the coordinates of degree
$`\le 0`. -/
def posDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r ≤ 0} fun _ ↦ ⊥

omit [NumberField E] in
/-- A vector lies in $`Z_+` iff it vanishes on the coordinates of degree $`\le 0`. -/
@[simp] theorem mem_posDegreeSubspace {γ : ι → E} :
    γ ∈ posDegreeSubspace E deg ↔ ∀ r, deg r ≤ 0 → γ r = 0 := by
  simp [posDegreeSubspace, Submodule.mem_pi]

/-- An adelic vector lies in $`Z_+(\mathbb{A})` iff it vanishes on the coordinates of degree
$`\le 0`. -/
@[simp] theorem mem_adelicPoints_posDegreeSubspace [Finite ι] {a : ι → 𝔸[E]} :
    a ∈ (posDegreeSubspace E deg).adelicPoints ↔ ∀ r, deg r ≤ 0 → a r = 0 :=
  Submodule.mem_adelicPoints_pi_bot_iff

namespace FramedHermitianSpace
variable [IsCMField E] [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- If $`J(r, r') = 0` whenever $`\deg r + \deg r' > 0`, then $`Z_+` is isotropic for {name}`J`. -/
theorem gramForm_eq_zero_of_mem_posDegreeSubspace
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) {γ η : ι → E}
    (hγ : γ ∈ posDegreeSubspace E deg) (hη : η ∈ posDegreeSubspace E deg) :
    V.gramForm γ η = 0 := by
  simp only [gramForm_apply, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun r _ ↦ (le_or_gt (deg r) 0).elim
    (fun hr ↦ by simp [mem_posDegreeSubspace.1 hγ r hr]) fun hr ↦ mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun r' _ ↦ (le_or_gt (deg r') 0).elim
    (fun hr' ↦ by simp [mem_posDegreeSubspace.1 hη r' hr']) fun hr' ↦ by simp [hdeg r r' (by omega)]

/-- If $`J(r, r') = 0` whenever $`\deg r + \deg r' > 0`, the adelic datum pairs an adelic point
{lean}`a` of $`Z_+` trivially with a rational vector {lean}`δ` vanishing on the coordinates of
negative degree. -/
theorem adelicHeisenbergDatum_posDegree_rationalVectors_eq_one
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) (t : E) (ht : t ∈ skewAdjoint E)
    {a : ι → 𝔸[E]} (ha : a ∈ (posDegreeSubspace E deg).adelicPoints) {δ : ι → E}
    (hδ : ∀ r, deg r < 0 → δ r = 0) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.rationalVectors δ) = 1 := by
  rw [adelicHeisenbergDatum_rationalVectors, ContinuousAddEquiv.apply_symm_apply,
    Finset.sum_eq_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  refine fun i _ ↦ (le_or_gt (deg i) 0).elim
    (fun hi ↦ by simp [mem_adelicPoints_posDegreeSubspace.1 ha i hi]) fun hi ↦ ?_
  have h : (star δ ᵥ* V.gram) i = 0 := Finset.sum_eq_zero fun k _ ↦ (lt_or_ge (deg k) 0).elim
    (fun hk ↦ by simp [hδ k hk]) fun hk ↦ by simp [hdeg k i (by omega)]
  simp [h]

variable {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [OpensMeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsFiniteMeasure ν]

/-- The *constant term* at an adelic vector {lean}`w` in frame coordinates, along positive degree:
the continuous linear form sending $`f` to the {lean}`ν`-mean of
$`\theta(\varrho(x^{-1} v)\,\varrho(x^{-1} w)\, f)` over $`v`. -/
def constantTerm (w : ι → 𝔸[E]) : W.spaceOfData s →L[ℂ] ℂ :=
  (V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη)
    (fun γ _ ↦ hθ γ) ν).comp (W.dataHeisenbergRep s (V.frameCoords.symm w))

/-- The constant term at {lean}`w` is the subspace mean of $`\varrho(x^{-1} w)\, f`. -/
theorem constantTerm_eq_subspaceMean (w : ι → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w f = V.subspaceMean W
      (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη) (fun γ _ ↦ hθ γ)
      ν (W.dataHeisenbergRep s (V.frameCoords.symm w) f) := by
  rw [constantTerm, ContinuousLinearMap.comp_apply]

/-- The constant term at {lean}`w` has norm at most $`\nu(Z_+(\mathbb{A}) / Z_+(E)) \|\theta\|`. -/
theorem norm_constantTerm_le (w : ι → 𝔸[E]) :
    ‖V.constantTerm W hdeg hθ ν w‖ ≤ ν.real Set.univ * ‖θ‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp))).trans (norm_subspaceMean_le ..)

/-- The constant term is the {lean}`ν`-integral of
$`\theta(\varrho(x^{-1} v)\,\varrho(x^{-1} w)\, f)`, $`v` a representative. -/
theorem constantTerm_eq_integral (w : ι → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w f =
      ∫ q, θ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints))
        (W.dataHeisenbergRep s (V.frameCoords.symm w) f)) ∂ν :=
  (constantTerm_eq_subspaceMean ..).trans (subspaceMean_apply ..)

/-- *The constant terms at rational vectors agreeing in negative degree agree.* -/
theorem constantTerm_algebraMap_comp_congr {γ γ' : ι → E} (h : ∀ r, deg r < 0 → γ r = γ' r)
    (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ) f =
      V.constantTerm W hdeg hθ ν (algebraMap E 𝔸[E] ∘ γ') f := by
  simp only [constantTerm_eq_integral, ← rationalVectors_eq_frameCoords_symm]
  congr 1 with q
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set ϱ := W.dataHeisenbergRep s
  set a := V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints)
  set d := V.rationalVectors (γ - γ')
  have h₁ : β a d = 1 := V.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one hdeg _ _
    (Quotient.out q).property fun r hr ↦ sub_eq_zero.2 (h r hr)
  have h₂ : β d a = 1 := by simpa [h₁] using β.apply_mul_apply_swap a d
  have h₃ : β d (V.rationalVectors γ') = 1 :=
    (W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _
  have hγ : V.rationalVectors γ = d + V.rationalVectors γ' := by rw [← map_add, sub_add_cancel]
  have hc (g) : ϱ a (ϱ d g) = ϱ d (ϱ a g) := by
    rw [← ϱ.apply_add_of_apply_eq_one h₁, add_comm, ϱ.apply_add_of_apply_eq_one h₂]
  rw [hγ, ϱ.apply_add_of_apply_eq_one h₃, hc, hθ]

/-- *The constant term under a change of degree $`\ge 1`*: if {lean}`w` and {lean}`w'` agree in
degree $`\le 0`, the constant term at {lean}`w'` is $`\beta_s(x^{-1} w, x^{-1} w')` times that at
{lean}`w`, for {lean}`ν` right-invariant. -/
theorem constantTerm_eq_adelicHeisenbergDatum_mul
    [MeasurableAdd ((posDegreeSubspace E deg).adelicPoints ⧸
      (posDegreeSubspace E deg).rationalPoints)] [ν.IsAddRightInvariant]
    {w w' : ι → 𝔸[E]} (h : ∀ r, deg r ≤ 0 → w r = w' r) (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w' f =
      adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm w') * V.constantTerm W hdeg hθ ν w f := by
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set x := V.frameCoords.symm
  have hc : W.dataHeisenbergRep s (x (w - w')) (W.dataHeisenbergRep s (x w') f) =
      β (x (w - w')) (x w') • W.dataHeisenbergRep s (x w) f := by
    rw [HeisenbergDatum.Representation.apply_apply, ← map_add, sub_add_cancel]
  have hβ : β (x (w - w')) (x w') = β (x w) (x w') := by simp [HeisenbergDatum.map_sub_left]
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    ← V.subspaceMean_apply_dataHeisenbergRep W _ _ ν (a := w - w') (by simpa [sub_eq_zero]),
    hc, hβ, map_smul, smul_eq_mul]

end FramedHermitianSpace

end TauCeti
