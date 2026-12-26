/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Kaehler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations dual to a basis of Kähler differentials

Let $`A` be a commutative $`R`-algebra. A derivation of $`A` into an $`A`-module is determined by
its values on any family $`s` whose differentials $`ds_i` span $`\Omega[A/R]`
({forward}`Derivation.ext_of_span_kaehlerD_eq_top`), just as it is determined by its values on
generators of $`A` as an algebra ({name}`Derivation.ext_of_adjoin_eq_top`). The second criterion
does not apply to étale coordinates: for the coordinate $`x` on $`\mathbb{F}_p(x)` over
$`\mathbb{F}_p`, the differential $`dx` spans $`\Omega`, but $`x` does not generate
$`\mathbb{F}_p(x)` as an algebra.

For a basis $`b` of $`\Omega[A/R]`, the derivation dual to $`b_i` is the $`i`-th coordinate of the
universal differential, $`\partial_i` = {forward}`Module.Basis.dualDerivation` of $`b` at $`i`. When
the basis consists of exact differentials $`b i = ds_i`, the $`\partial_i` are the partial
derivatives in the coordinates $`s_i`: $`\partial_i s_j = \delta_{ij}`, they commute pairwise, and
every derivation $`D` of $`A` is the finite combination $`D = \sum_i D(s_i) \cdot \partial_i` when
the coordinates are finite in number.

## Main declarations

* {forward}`Derivation.ext_of_span_kaehlerD_eq_top`: derivations agreeing on a family whose
  differentials span $`\Omega[A/R]` are equal.
* {forward}`Module.Basis.dualDerivation`: the derivation dual to an element of a basis of
  $`\Omega[A/R]`.
* {forward}`Module.Basis.lie_dualDerivation_eq_zero`: the derivations dual to a basis of exact
  differentials commute.
* {forward}`Module.Basis.sum_dualDerivation_smul`, {forward}`Module.Basis.sum_smul_dualDerivation`:
  a derivation is the combination of the dual derivations with coefficients its values on the
  coordinates; conversely a combination $`\sum_i c_i \cdot \partial_i` takes the value $`c_j` at
  $`s_j` ({forward}`Module.Basis.sum_smul_dualDerivation_apply_of_kaehlerD_eq`).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS *39* (1970), 175--232, (5.4.3)--(5.4.4).
-/

public section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace Derivation

/-- A derivation is determined by its values on a set whose differentials span {lean}`Ω[A⁄R]`. -/
theorem ext_of_span_kaehlerD_eq_top {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] {D₁ D₂ : Derivation R A M} (s : Set A)
    (hs : Submodule.span A (KaehlerDifferential.D R A '' s) = ⊤) (h : Set.EqOn D₁ D₂ s) :
    D₁ = D₂ := by
  have hlift : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [liftKaehlerDifferential_comp_D, liftKaehlerDifferential_comp_D, h ha]
  rw [← D₁.liftKaehlerDifferential_comp, ← D₂.liftKaehlerDifferential_comp, hlift]

end Derivation

namespace Module.Basis

variable {ι : Type*}

/-- The derivation dual to the {lean}`i`-th element of a basis {lean}`b` of {lean}`Ω[A⁄R]`: the
{lean}`i`-th coordinate, with respect to {lean}`b`, of the universal differential. -/
noncomputable def dualDerivation (b : Basis ι A Ω[A⁄R]) (i : ι) : Derivation R A A :=
  (b.coord i).compDer (KaehlerDifferential.D R A)

/-- The derivation dual to {lean}`b i` sends {lean}`a` to the {lean}`i`-th coordinate of $`da`. -/
@[simp]
theorem dualDerivation_apply (b : Basis ι A Ω[A⁄R]) (i : ι) (a : A) :
    b.dualDerivation i a = b.repr (KaehlerDifferential.D R A a) i := by
  simp [dualDerivation]

variable {b : Basis ι A Ω[A⁄R]} {s : ι → A}

/-- If {lean}`b` is the basis $`ds_i` of exact differentials, $`\partial_i s_j = \delta_{ij}`. -/
theorem dualDerivation_apply_of_kaehlerD_eq [DecidableEq ι]
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j : ι) :
    b.dualDerivation i (s j) = if j = i then 1 else 0 := by
  simp [hs, Finsupp.single_apply, eq_comm]

/-- If {lean}`b` is the basis $`ds_i` of exact differentials, a derivation $`\partial_i` dual to
{lean}`b` kills the value at $`s_k` of any derivation $`\partial_j` dual to {lean}`b`, which is $`0`
or $`1`. -/
theorem dualDerivation_apply_dualDerivation_apply_of_kaehlerD_eq
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j k : ι) :
    b.dualDerivation i (b.dualDerivation j (s k)) = 0 := by
  classical
  rw [dualDerivation_apply_of_kaehlerD_eq hs]
  split_ifs <;> simp

/-- If {lean}`b` is the basis $`ds_i` of exact differentials, a derivation into an {lean}`A`-module
is determined by its values on the $`s_i`. -/
theorem _root_.Derivation.ext_of_kaehlerD_eq_basis {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    {D₁ D₂ : Derivation R A M} (h : ∀ i, D₁ (s i) = D₂ (s i)) : D₁ = D₂ := by
  refine Derivation.ext_of_span_kaehlerD_eq_top (Set.range s) ?_ ?_
  · rw [← Set.range_comp, Function.comp_def]
    simp only [hs]
    exact b.span_eq
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- *Coordinate derivations commute.* If {lean}`b` is the basis $`ds_i` of exact differentials, the
dual derivations $`\partial_i` commute pairwise: $`[\partial_i, \partial_j] = 0`. -/
theorem lie_dualDerivation_eq_zero (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j : ι) :
    ⁅b.dualDerivation i, b.dualDerivation j⁆ = 0 :=
  Derivation.ext_of_kaehlerD_eq_basis hs fun k ↦ by
    simp only [Derivation.commutator_apply,
      dualDerivation_apply_dualDerivation_apply_of_kaehlerD_eq hs, sub_self,
      zero_apply]

/-- *A derivation in coordinates.* If {lean}`b` is a finite basis $`ds_i` of exact differentials,
every derivation {lean}`D` of {lean}`A` into an {lean}`A`-module satisfies
$`D(a) = \sum_i \partial_i(a) \cdot D(s_i)`. -/
theorem sum_dualDerivation_smul [Fintype ι] {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (D : Derivation R A M) (a : A) : ∑ i, b.dualDerivation i a • D (s i) = D a := by
  have h := congrArg D.liftKaehlerDifferential (b.sum_repr (KaehlerDifferential.D R A a))
  simpa [map_sum, ← hs] using h

/-- If {lean}`b` is a finite basis $`ds_i` of exact differentials, the combination
$`\sum_i c_i \cdot \partial_i` of the dual derivations takes the value {lean}`c j` at $`s_j`. -/
theorem sum_smul_dualDerivation_apply_of_kaehlerD_eq [Fintype ι]
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (c : ι → A) (j : ι) :
    (∑ i, c i • b.dualDerivation i) (s j) = c j := by
  classical
  simp [dualDerivation_apply_of_kaehlerD_eq hs]

/-- *A derivation in coordinates.* If {lean}`b` is a finite basis $`ds_i` of exact differentials,
every derivation {lean}`D` of {lean}`A` is the combination $`\sum_i D(s_i) \cdot \partial_i` of the
dual derivations. -/
theorem sum_smul_dualDerivation [Fintype ι] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (D : Derivation R A A) : ∑ i, D (s i) • b.dualDerivation i = D := by
  ext a
  simp [← sum_dualDerivation_smul hs D a, mul_comm]

end Module.Basis
