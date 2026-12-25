/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.NumberTheory.NumberField.CMField.SUnits.MinusPart
public import TauCeti.NumberTheory.RamificationInertia.PrimesAboveOrbits
public import TauCeti.RepresentationTheory.OfMulAction.CharEigenspace
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Character components of the S-units of a CM field

Let $`L/K` be an extension of number fields with $`L` a CM field, $`S` a finite set of primes of
$`K`, $`U` the $`S`-units of $`L` and $`X` the free abelian group on the primes of $`L` above $`S`,
both representations of $`G = \operatorname{Aut}(L/K)`. Suppose that some $`c \in G` acts on $`L` as
its complex conjugation, and let $`\chi`, a monoid homomorphism from $`G` to $`R^\times`, be a
linear character with $`\chi(c) = -1`, with values in a $`\mathbb{Q}`-algebra $`R`. The
$`\chi`-components of $`U` and $`X` are the eigensubmodules

$`(R \otimes U)^{\chi} = \{u \mid \sigma u = \chi(\sigma) u \text{ for all } \sigma \in G\}` and
$`(R \otimes X)^{\chi}`,

{name}`Representation.charEigenspace`. Since $`\chi(c) = -1`, they lie in the minus parts, the
$`-1`-eigenspaces of $`c`, on which the valuation map $`o : U \to X` becomes an isomorphism after
tensoring with $`R` ({name}`TauCeti.ClassFieldTheory.sUnitsValuationMinusEquiv`).

The main result is that $`R \otimes o` restricts to an isomorphism of $`\chi`-components,

$`(R \otimes U)^{\chi} \simeq (R \otimes X)^{\chi}`.

Injectivity is the minus-part argument: the kernel of $`R \otimes o` is fixed by $`c`, and a vector
fixed by $`c` on which $`c` acts by $`-1` vanishes because $`2` is invertible. Surjectivity holds
because $`R \otimes o` is surjective and $`|G|` is invertible in $`R`, so taking $`\chi`-components
preserves surjections ({name}`Representation.IntertwiningMap.charEigenspaceMap_surjective`).

The rank of $`(R \otimes X)^{\chi}` is computed from the permutation structure of $`X`
({name}`TauCeti.finrank_charEigenspace_baseChange_ofMulAction`): over a domain it is the number of
orbits of $`G` on the primes of $`L` above $`S` all of whose stabilizers, the decomposition groups,
lie in $`\ker \chi`. Hence the $`\chi`-component of the $`S`-units has the same rank. For a Galois
extension $`L/K` the orbits are the primes of $`S`
({name}`TauCeti.orbitRelQuotientPrimesAboveEquiv`); for a faithful character $`\chi` the condition
is that the decomposition groups be trivial, so the rank is the number of primes of $`S` that split
completely in $`L`, those with $`[L : K]` primes above them. With $`S` the primes above $`p` and
$`\chi` replaced by $`\chi^{-1}`, this is the statement $`\dim U_{\chi} = \dim X_{\chi} = r` behind
Gross's $`p`-adic regulator, and the valuation matrix
$`O = (\operatorname{ord}_{\mathfrak{P}_i}(u_j))` indexed by the completely split primes
$`\mathfrak{q}_i` and a chosen prime $`\mathfrak{P}_i` above each has unit determinant.

## Main definitions and results

* {forward}`TauCeti.ClassFieldTheory.sUnitsValuationCharEquiv`: the isomorphism
  $`(R \otimes U)^{\chi} \simeq (R \otimes X)^{\chi}` induced by $`R \otimes o`, for a character
  with $`\chi(c) = -1`.
* {forward}`TauCeti.ClassFieldTheory.finrank_charEigenspace_sUnits`: over a domain,
  $`(R \otimes U)^{\chi}` has rank the number of orbits of primes above $`S` whose decomposition
  groups lie in $`\ker \chi`.
* {forward}`TauCeti.ClassFieldTheory.isUnit_det_coeff_sUnitsValuation`: the valuation matrix of a
  basis of $`(R \otimes U)^{\chi}`, at one chosen prime in each of those orbits, has unit
  determinant.
* {forward}`TauCeti.ClassFieldTheory.finrank_charEigenspace_sUnits_eq_card`: for a Galois extension
  and a faithful $`\chi` over a domain, $`(R \otimes U)^{\chi}` has rank the number of primes of
  $`S` that split completely in $`L`.
* {forward}`TauCeti.ClassFieldTheory.isUnit_det_coeff_sUnitsValuation_of_injective`: the valuation
  matrix of a basis of $`(R \otimes U)^{\chi}`, indexed by those primes and evaluated at a chosen
  prime of $`L` above each, has unit determinant.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, _On the Gross–Stark conjecture_, Ann. of Math. 188
  (2018), 833–870, §1, (5)–(6).
* B. H. Gross, _p-adic L-series at s = 0_, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField LinearMap Representation
  MulAction Module
open scoped NumberField TensorProduct Finset

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

variable (R : Type*) [CommRing R] [Algebra ℚ R] [IsCMField L] {c : L ≃ₐ[K] L}

/-- *The valuation isomorphism on {lean}`χ`-components.* Let {lean}`L` be a CM field,
$`c \in \operatorname{Aut}(L/K)` its complex conjugation and $`\chi`, a monoid homomorphism from
$`\operatorname{Aut}(L/K)` to $`R^\times`, a linear character with $`\chi(c) = -1`, with values in a
$`\mathbb{Q}`-algebra {lean}`R`. Then the valuation of {lean}`S`-units, tensored with {lean}`R`,
restricts to an isomorphism from the {lean}`χ`-component of $`R \otimes U` onto the
{lean}`χ`-component of the free {lean}`R`-module $`R \otimes X` on the primes of {lean}`L` above
{lean}`S`. It is the restriction of the $`\operatorname{Aut}(L/K)`-equivariant map $`R \otimes o`
({forward}`TauCeti.ClassFieldTheory.coe_sUnitsValuationCharEquiv_apply`). -/
def sUnitsValuationCharEquiv (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1) :
    ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ ≃ₗ[R]
      ((Representation.ofMulAction ℤ (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S)).baseChange
        R).charEigenspace χ :=
  LinearEquiv.ofBijective (((sUnitsValuation S).hom.baseChange R).charEigenspaceMap χ)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext <| by
      have hv : (sUnitsValuation S).hom.toLinearMap.baseChange R v.val = 0 := by
        rw [← IntertwiningMap.coe_baseChange, ← IntertwiningMap.coe_charEigenspaceMap_apply, hv,
          Submodule.coe_zero]
      have hker := ker_baseChange_sUnitsValuation_le S R hc hv
      rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hker
      -- Multiplication by `χ(c) - 1 = -2` is injective, as `2` is a unit of `R`.
      have h2 : IsUnit ((χ c : R) - 1) := by
        have : (χ c : R) - 1 = -((2 : ℕ) : R) := by rw [hχ]; norm_num
        exact this ▸ (isUnit_natCast_of_ne_zero ℚ (A := R) two_ne_zero).neg
      exact eq_zero_of_mem_charEigenspace_of_apply_eq_self _ χ
        (fun _ _ h ↦ h2.smul_left_cancel.1 h) v.property
        (by rw [baseChange_apply]; exact hker.symm),
    IntertwiningMap.charEigenspaceMap_surjective χ
      (isUnit_natCast_of_ne_zero ℚ Nat.card_pos.ne') <| by
      rw [IntertwiningMap.coe_baseChange]
      exact baseChange_sUnitsValuation_surjective S R⟩

/-- The isomorphism of {lean}`χ`-components is the restriction of the rationalized valuation map. -/
@[simp]
theorem coe_sUnitsValuationCharEquiv_apply (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1)
    (u : ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) :
    (sUnitsValuationCharEquiv S R hc χ hχ u :
        R ⊗[ℤ] MonoidAlgebra ℤ (primesAbove (𝓞 K) (𝓞 L) ↑S)) =
      (sUnitsValuation S).hom.toLinearMap.baseChange R u := by
  -- `LinearEquiv.ofBijective` applies its underlying map definitionally.
  rw [← IntertwiningMap.coe_baseChange]
  exact IntertwiningMap.coe_charEigenspaceMap_apply χ _ u

/-- *The rank of a {lean}`χ`-component of the {lean}`S`-units.* Let {lean}`L` be a CM field,
$`c \in \operatorname{Aut}(L/K)` its complex conjugation and $`\chi`, a monoid homomorphism from
$`\operatorname{Aut}(L/K)` to $`R^\times`, a linear character with $`\chi(c) = -1`, with values in a
$`\mathbb{Q}`-algebra {lean}`R` which is a domain. Then the {lean}`χ`-component of $`R \otimes U`
has rank the number of orbits of $`\operatorname{Aut}(L/K)` on the primes of {lean}`L` above
{lean}`S` all of whose stabilizers lie in $`\ker \chi`, the rank of the {lean}`χ`-component of
$`R \otimes X`. -/
theorem finrank_charEigenspace_sUnits [IsDomain R] (hc : ∀ x, c x = IsCMField.complexConj L x)
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1) :
    Module.finrank R (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) =
      Nat.card (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  rw [(sUnitsValuationCharEquiv S R hc χ hχ).finrank_eq,
    TauCeti.finrank_charEigenspace_baseChange_ofMulAction]

/-- *The valuation matrix of a basis of a {lean}`χ`-component is invertible.* Let {lean}`L` be a CM
field, $`c \in \operatorname{Aut}(L/K)` its complex conjugation and $`\chi`, a monoid homomorphism
from $`\operatorname{Aut}(L/K)` to $`R^\times`, a linear character with $`\chi(c) = -1`, with values
in a $`\mathbb{Q}`-algebra {lean}`R` without zero divisors. Index by the orbits $`\omega` of primes
of {lean}`L` above {lean}`S` all of whose stabilizers lie in $`\ker \chi`, choose a prime
$`\mathfrak{P} \omega` in each such orbit, and let {lean}`b` be a basis of the {lean}`χ`-component
of $`R \otimes U` with the same index. Then the matrix whose $`(\omega, j)` entry is the
$`\mathfrak{P} \omega`-coordinate of the valuation vector $`(R \otimes o)(b j)`, the matrix
$`O = (\operatorname{ord}_{\mathfrak{P}_i}(u_j))` of Gross's regulator, has unit determinant. -/
theorem isUnit_det_coeff_sUnitsValuation [NoZeroDivisors R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ c = -1)
    [Fintype (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ)]
    [DecidableEq (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ)]
    (b : Module.Basis (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) R
        (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ))
    (𝔓 : (charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) → primesAbove (𝓞 K) (𝓞 L) ↑S)
    (h𝔓 : ∀ ω, 𝔓 ω ∈ ω.val.orbit) :
    IsUnit (Matrix.of fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)).det := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  -- The coordinates at the representatives `ω.out` form an isomorphism `f`; the coordinates at
  -- the chosen primes `𝔓 ω = g ω • ω.out` differ from them by the units `χ(g ω)⁻¹`.
  let e := (sUnitsValuationCharEquiv S R hc χ hχ).trans
    ((TauCeti.baseChangeOfMulActionEquiv ℤ R _ _).charEigenspaceEquiv χ)
  let f := e.trans (TauCeti.charEigenspaceOfMulActionBasis R _ _ χ).equivFun
  have he (u : ((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) :
      (e u : MonoidAlgebra R _) = TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
        ((sUnitsValuation S).hom.toLinearMap.baseChange R u.val) := by
    simp [e]
  choose g hg using fun ω : charTrivialOrbits _ χ ↦
    TauCeti.MulAction.exists_smul_out_eq (orbitRel.Quotient.mem_orbit.1 (h𝔓 ω))
  have hM : Matrix.of (fun ω j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 ω)) =
      Matrix.diagonal (fun ω ↦ (χ (g ω)⁻¹ : R)) * LinearMap.toMatrix b (Pi.basisFun R _) f := by
    ext ω j
    rw [Matrix.of_apply, ← hg ω, ← he, TauCeti.coeff_smul_out_eq_mul_repr]
    simp [Matrix.diagonal_mul, LinearMap.toMatrix_apply, f]
  have hf : IsUnit (LinearMap.toMatrix b (Pi.basisFun R _) f).det :=
    Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix (Pi.basisFun R _) b f.symm) <| by
      rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, ← Units.coe_prod]
  exact (Units.isUnit _).mul hf

/-! ### Faithful characters of Galois extensions -/

section Galois

variable [IsGalois K L]

/-- *The rank of a {lean}`χ`-component of the {lean}`S`-units is the number of completely split
primes.* Let $`L/K` be a Galois extension with {lean}`L` a CM field,
$`c \in \operatorname{Gal}(L/K)` its complex conjugation and {lean}`χ : Gal(L/K) →* Rˣ` a faithful
character, with values in a $`\mathbb{Q}`-algebra {lean}`R` which is a domain (so that
$`\chi(c) = -1`). Then the {lean}`χ`-component of $`R \otimes U` has rank the number of primes of
{lean}`S` that split completely in {lean}`L`. -/
theorem finrank_charEigenspace_sUnits_eq_card [IsDomain R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ)
    (hχi : Function.Injective χ) :
    Module.finrank R (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ) =
      #{v ∈ S | (v.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} := by
  rw [finrank_charEigenspace_sUnits S R hc χ
      (IsCMField.apply_complexConj_eq_neg_one_of_injective hc χ hχi),
    Nat.card_congr (charTrivialOrbitsPrimesAboveEquiv K L (↑S) χ hχi), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
    fun v ↦ (v.asIdeal.primesOver (𝓞 L)).ncard = finrank K L).trans
    (Equiv.subtypeEquivRight fun v ↦ by simp))

/-- *The valuation matrix at the completely split primes is invertible.* Let $`L/K` be a Galois
extension with {lean}`L` a CM field, $`c \in \operatorname{Gal}(L/K)` its complex conjugation and
{lean}`χ : Gal(L/K) →* Rˣ` a faithful character, with values in a $`\mathbb{Q}`-algebra {lean}`R`
without zero divisors (so that $`\chi(c) = -1`). Index by the primes $`v \in S` that split
completely in {lean}`L`, choose a prime $`\mathfrak{P} v` of {lean}`L` above each, and let {lean}`b`
be a basis of the {lean}`χ`-component of $`R \otimes U` with the same index. Then the matrix whose
$`(v, j)` entry is the $`\mathfrak{P} v`-coordinate of the valuation vector $`(R \otimes o)(b j)`,
the matrix $`O = (\operatorname{ord}_{\mathfrak{P}_i}(u_j))` of Gross's regulator, has unit
determinant. -/
theorem isUnit_det_coeff_sUnitsValuation_of_injective [NoZeroDivisors R]
    (hc : ∀ x, c x = IsCMField.complexConj L x) (χ : (L ≃ₐ[K] L) →* Rˣ)
    (hχi : Function.Injective χ)
    [Fintype {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L}]
    [DecidableEq {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L}]
    (b : Module.Basis {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} R
      (((sUnitsRep (K := K) L ↑S).ρ.baseChange R).charEigenspace χ))
    (𝔓 : {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} →
      primesAbove (𝓞 K) (𝓞 L) ↑S)
    (h𝔓 : ∀ v, (𝔓 v).val.under (𝓞 K) = v.val.val) :
    IsUnit (Matrix.of fun v j ↦ (TauCeti.baseChangeOfMulActionEquiv ℤ R (L ≃ₐ[K] L) _
      ((sUnitsValuation S).hom.toLinearMap.baseChange R (b j : R ⊗[ℤ] _))).coeff (𝔓 v)).det := by
  let e := charTrivialOrbitsPrimesAboveEquiv K L (↑S) χ hχi
  let := Fintype.ofEquiv _ e.symm
  let := e.decidableEq
  -- The chosen prime above `e ω` lies in the orbit `ω`, since both lie over the same prime.
  have h𝔓' (ω : charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) ↑S) χ) : 𝔓 (e ω) ∈ ω.val.orbit := by
    rw [← (orbitRelQuotientPrimesAboveEquiv K L ↑S).symm_apply_apply ω.val,
      mem_orbit_orbitRelQuotientPrimesAboveEquiv_symm_iff, h𝔓,
      coe_charTrivialOrbitsPrimesAboveEquiv_apply]
  -- Reindexed along `e`, the matrix is the one of `isUnit_det_coeff_sUnitsValuation`.
  rw [← Matrix.det_submatrix_equiv_self e]
  convert isUnit_det_coeff_sUnitsValuation S R hc χ
    (IsCMField.apply_complexConj_eq_neg_one_of_injective hc χ hχi) (b.reindex e.symm) (𝔓 ∘ e) h𝔓'
    using 3
  ext ω j
  simp [Module.Basis.reindex_apply]

end Galois

end TauCeti.ClassFieldTheory
