/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# The scaled Hecke operators of a marked set

Let $`D` be admissible data, $`p` a prime, $`\iota` a $`p`-adic embedding of $`\mathbb{C}` and
$`\Lambda` a marked set of primes of the host $`E`
({name}`TauCeti.OneSidedBound.AdmissibleData.IsMarked`). Every $`\mathfrak{l} \in \Lambda` is split,
since $`\Lambda` contains no conjugate of its members. Let $`\rho` be a representation of the finite
adelic unitary group $`G_f` of rank $`n` over $`E`, and $`K` a level that contains the subgroup
$`K_{\mathfrak{l}} = \iota_{\mathfrak{l}}(\operatorname{GL}_n(\mathcal{O}_{\mathfrak{l}}))` and is
integral at $`\mathfrak{l}` and $`\operatorname{conj}(\mathfrak{l})` for every
$`\mathfrak{l} \in \Lambda`. Then the vectors of level $`K` are spherical at every
$`\mathfrak{l} \in \Lambda`, and the split Hecke operator $`T_{\mathfrak{l},\mathfrak{r}(p)}`
({name}`Representation.splitHeckeOperator`, with $`\mathfrak{r}(p)` given by
{name}`TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts` of $`D` at $`p`) preserves them.

Given exponents $`A_{\mathfrak{l}}`, the _scaled Hecke operator_ is
$`Y_{\mathfrak{l}} = p^A_{\mathfrak{l}} \cdot T_{\mathfrak{l},\mathfrak{r}(p)}` on the vectors of
level $`K`. The operators $`Y_{\mathfrak{l}}` commute with each other, so their product
$`Y_{\Lambda} = \prod_{\mathfrak{l} \in \Lambda} Y_{\mathfrak{l}}` is well defined; it agrees with
the product of the list of the $`Y_{\mathfrak{l}}` in any order. In the application,
$`A_{\mathfrak{l}} = a \cdot \#\{\tau \in \Phi_a : w_\tau = \mathfrak{l}\}` and $`K` is the level of
the source forms.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.heckeOperator`:
  $`T_{\mathfrak{l},\mathfrak{r}(p)}` on vectors of level $`K`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeOperator`:
  $`Y_{\mathfrak{l}} = p^A_{\mathfrak{l}} \cdot T_{\mathfrak{l},\mathfrak{r}(p)}`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeProduct`:
  $`Y_{\Lambda} = \prod_{\mathfrak{l} \in \Lambda} Y_{\mathfrak{l}}`.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.commute_scaledHeckeOperator`: the
  $`Y_{\mathfrak{l}}` commute.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeProduct_eq_list_prod`:
  $`Y_{\Lambda}` is the product of the list of the $`Y_{\mathfrak{l}}` along any enumeration of
  $`\Lambda`.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes], declarations
New.Data.IsMarked.isSplit and New.Data.IsMarked.scaledHeckeOperator (here
{forward}`TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeOperator`). There the operator
acts on the source forms and the product is the list product along the list of the elements of
$`\Lambda` obtained with {name}`Finset.attach` and {name}`Finset.toList`; here the level $`K` is a
hypothesis and the product is an unordered {name}`Finset.noncommProd`.

[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti.finiteAdelicUnitaryGroup Representation
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

variable {n : ℕ} {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
  {ρ : Representation R (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)) W}
  {K : Subgroup (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))}

variable (ρ)

/-- The Hecke operator $`T_{l,\mathfrak{r}(p)}` at a member {lean}`l` of a marked set, on the
vectors of a level {lean}`K` that contains $`K_l` and is integral at {lean}`l` and
$`\operatorname{conj}(l)` for every $`l \in \Lambda`. -/
def IsMarked.heckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l : Λ) :
    Module.End R (weightSpace (ρ.comp K.subtype) 1) :=
  ρ.splitHeckeOperatorRestrict _ (hK l l.property) (hK' l l.property) (D.ceilLogLifts p)

/-- The scaled Hecke operator $`Y_l = p^A_l \cdot T_{l,\mathfrak{r}(p)}` at a member {lean}`l` of a
marked set, on the vectors of level {lean}`K`. -/
def IsMarked.scaledHeckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    Module.End R (weightSpace (ρ.comp K.subtype) 1) :=
  (p : R) ^ A l • h.heckeOperator ρ hK hK' l

variable {ρ}

/-- $`Y_l` is $`p^A_l` times $`T_{l,\mathfrak{r}(p)}` on the vectors of level {lean}`K`. -/
theorem IsMarked.scaledHeckeOperator_eq (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    h.scaledHeckeOperator ρ hK hK' A l = (p : R) ^ A l • h.heckeOperator ρ hK hK' l :=
  (rfl)

/-- $`T_{l,\mathfrak{r}(p)}` on a vector of level {lean}`K` is the split Hecke operator
{name}`Representation.splitHeckeOperator`. -/
@[simp]
theorem IsMarked.coe_heckeOperator_apply (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l : Λ)
    (v : weightSpace (ρ.comp K.subtype) 1) :
    (h.heckeOperator ρ hK hK' l v : W) =
      ρ.splitHeckeOperator l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) v :=
  coe_splitHeckeOperatorRestrict_apply _ _ _ _ v

/-- $`Y_l` on a vector of level {lean}`K` is $`p^A_l` times the split Hecke operator
{name}`Representation.splitHeckeOperator`. -/
@[simp]
theorem IsMarked.coe_scaledHeckeOperator_apply (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ)
    (v : weightSpace (ρ.comp K.subtype) 1) :
    (h.scaledHeckeOperator ρ hK hK' A l v : W) =
      (p : R) ^ A l •
        ρ.splitHeckeOperator l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) v := by
  simp [scaledHeckeOperator_eq]

/-- The Hecke operators at the members of a marked set commute on the vectors of level {lean}`K`. -/
theorem IsMarked.commute_heckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l u : Λ) :
    Commute (h.heckeOperator ρ hK hK' l) (h.heckeOperator ρ hK hK' u) :=
  commute_splitHeckeOperatorRestrict _ _ _ _ _ _ _ _

/-- The scaled Hecke operators at the members of a marked set commute. -/
theorem IsMarked.commute_scaledHeckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l u : Λ) :
    Commute (h.scaledHeckeOperator ρ hK hK' A l) (h.scaledHeckeOperator ρ hK hK' A u) :=
  ((h.commute_heckeOperator hK hK' l u).smul_left _).smul_right _

variable (ρ) in
/-- The product $`Y_{\Lambda} = \prod_{l \in \Lambda} p^A_l \cdot T_{l,\mathfrak{r}(p)}` of the
scaled Hecke operators of a marked set, on the vectors of level {lean}`K`. The factors commute
({name}`IsMarked.commute_scaledHeckeOperator`), so the product does not depend on an order of
{lean}`Λ`. -/
def IsMarked.scaledHeckeProduct (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) :
    Module.End R (weightSpace (ρ.comp K.subtype) 1) :=
  Λ.attach.noncommProd (h.scaledHeckeOperator ρ hK hK' A)
    fun l _ u _ _ ↦ h.commute_scaledHeckeOperator hK hK' A l u

/-- $`Y_{\Lambda}` is the product of the list of the scaled Hecke operators along any enumeration
{lean}`L` of {lean}`Λ` without repetitions. -/
theorem IsMarked.scaledHeckeProduct_eq_list_prod (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) {L : List Λ} (hL : L.Nodup)
    (hmem : ∀ l, l ∈ L) :
    h.scaledHeckeProduct ρ hK hK' A = (L.map (h.scaledHeckeOperator ρ hK hK' A)).prod := by
  classical
  have hLΛ : L.toFinset = Λ.attach := Finset.ext fun l ↦ by simp [hmem]
  exact (Finset.noncommProd_congr hLΛ.symm (fun _ _ ↦ rfl) _).trans
    (Finset.noncommProd_toFinset _ _ _ hL)

/-- The scaled Hecke operator at each member of a marked set commutes with $`Y_{\Lambda}`. -/
theorem IsMarked.commute_scaledHeckeProduct (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    Commute (h.scaledHeckeOperator ρ hK hK' A l) (h.scaledHeckeProduct ρ hK hK' A) :=
  Finset.noncommProd_commute _ _ _ _ fun u _ ↦ h.commute_scaledHeckeOperator hK hK' A l u

end TauCeti.OneSidedBound.AdmissibleData
