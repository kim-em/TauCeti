/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.RingTheory.Norm.Units
import TauCeti.RingTheory.Norm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification of Lubin–Tate division fields

Let $`O` be a discrete valuation ring with fraction field $`K` and uniformizer $`\pi`, and let $`f`
be a Lubin–Tate polynomial for $`\pi`. Let $`t` be a primitive root of the $`m`-th iterate
$`f^{\circ m}`: a root that is not a root of $`f^{\circ(m-1)}`. Then $`t` is a root of a monic
Eisenstein polynomial over $`O` of degree $`(q - 1) q^{m - 1}` with constant coefficient $`\pi`
({name}`TauCeti.IsLubinTatePolynomial.exists_isEisensteinAt_aeval_eq_zero`), which is its minimal
polynomial. This file draws the two consequences of that Eisenstein equation.

* *$`\pi` is a norm from $`K(t)`.* If $`L = K(t)`, the norm of $`-t` from $`L` to $`K` is $`\pi`: up
  to the sign $`(-1)^{[L : K]}`, the norm of $`t` is the constant coefficient of its minimal
  polynomial. So $`\pi` lies in the norm group $`N_{L/K}(L^x)`. By local class field theory this
  says that the Artin symbol of $`\pi` is trivial on $`K(t)`.
* *Total ramification.* If $`K` is a nonarchimedean local field and $`L = K(t)` is a nonarchimedean
  local field over it, then $`L/K` is totally ramified of degree $`(q - 1) q^{m - 1}`, the root $`t`
  is a uniformizer of $`L`, and it generates $`\mathcal{O}[L]` as an $`\mathcal{O}[K]`-algebra. When
  $`K` is complete and $`q` is the cardinality of the residue field, $`L` contains every root of
  $`f^{\circ m}` ({name}`TauCeti.IsLubinTatePolynomial.mem_adjoin_simple_of_aeval_iterate_eq_zero`),
  so this describes the division field $`K(F_f[\pi^m])`.

## Main results

* {forward}`TauCeti.IsLubinTatePolynomial.coeff_zero_minpoly`: the constant coefficient of the
  minimal polynomial of a primitive root over $`K` is $`\pi`.
* {forward}`TauCeti.IsLubinTatePolynomial.norm_neg_eq_of_adjoin_eq_top`: the norm of $`-t` from
  $`K(t)` to $`K` is $`\pi`.
* {forward}`TauCeti.IsLubinTatePolynomial.mem_normGroup_of_adjoin_eq_top`: $`\pi` is a norm from
  $`K(t)`.
* {forward}`TauCeti.IsLubinTatePolynomial.isTotallyRamified_of_adjoin_eq_top`,
  {forward}`TauCeti.IsLubinTatePolynomial.ramificationIndex_eq_of_adjoin_eq_top`: over a
  nonarchimedean local field, $`K(t)` is totally ramified with ramification index
  $`(q - 1) q^{m - 1}`.
* {forward}`TauCeti.IsLubinTatePolynomial.irreducible_of_adjoin_eq_top`: a primitive root is a
  uniformizer of $`K(t)`.
* {forward}`TauCeti.IsLubinTatePolynomial.algebra_adjoin_eq_top_of_adjoin_eq_top`: a primitive root
  generates the integers of $`K(t)` over $`\mathcal{O}[K]`.

## References

* J. Lubin and J. Tate, _Formal complex multiplication in local fields_, Ann. of Math. 81
  (1965), 380–387, Theorem 2 and its proof, and the proof of Theorem 3.
* J.-P. Serre, _Local class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Academic Press (1967), Chapter VI, §3.4.
-/

public section

open Polynomial IsLocalRing ValuativeRel IsNonarchimedeanLocalField
open scoped IntermediateField

namespace TauCeti

namespace IsLubinTatePolynomial

/-! ### The norm of a primitive root -/

section Norm

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]} {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra O L]
  [Algebra K L] [IsScalarTower O K L] {m : ℕ} {t : L}

/-- The constant coefficient of the minimal polynomial over {lean}`K` of a primitive root of the
{lean}`m`-th iterate of a Lubin–Tate polynomial for {lean}`π` is {lean}`π`. -/
theorem coeff_zero_minpoly (hπ : Irreducible π) (hf : IsLubinTatePolynomial π q f)
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    (minpoly K t).coeff 0 = algebraMap O K π := by
  obtain ⟨g, -, -, hg₀, hmin⟩ := exists_minpoly_eq_map (K := K) hπ hf ht ht'
  rw [hmin, coeff_map, hg₀]

/-- *{lean}`π` is the norm of a primitive root.* If {lean}`t` is a root of the {lean}`m`-th iterate
of a Lubin–Tate polynomial for a uniformizer {lean}`π`, but not of the $`(m - 1)`-st, and {lean}`t`
generates {lean}`L` over {lean}`K`, then the norm of $`-t` from {lean}`L` to {lean}`K` is {lean}`π`.
-/
theorem norm_neg_eq_of_adjoin_eq_top (hπ : Irreducible π) (hf : IsLubinTatePolynomial π q f)
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0)
    (hgen : K⟮t⟯ = ⊤) : Algebra.norm K (-t) = algebraMap O K π := by
  have hint : IsIntegral K t := IsIntegral.tower_top (R := O)
    ⟨_, (hf.isMonicOfDegree_iterate m).monic, by rwa [← aeval_def]⟩
  let pb : PowerBasis K L := .ofAdjoinSimpleEqTop hint hgen
  have hgen' : pb.gen = t := PowerBasis.ofAdjoinSimpleEqTop_gen hint hgen
  -- The norm of `0 - t` is the value at `0` of the minimal polynomial of `t`.
  rw [← zero_sub, ← map_zero (algebraMap K L), ← hgen', pb.norm_algebraMap_sub_gen, hgen',
    ← coeff_zero_eq_eval_zero, coeff_zero_minpoly hπ hf ht ht']

/-- *{lean}`π` is a norm from $`K(t)`.* If {lean}`t` is a root of the {lean}`m`-th iterate of a
Lubin–Tate polynomial for a uniformizer {lean}`π`, but not of the $`(m - 1)`-st, and {lean}`t`
generates {lean}`L` over {lean}`K`, then every $`\varpi \in K^x` equal to {lean}`π` lies in the norm
group $`N_{L/K}(L^x)`. -/
theorem mem_normGroup_of_adjoin_eq_top [Module.Finite K L] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮t⟯ = ⊤) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = algebraMap O K π) : ϖ ∈ normGroup K L := by
  have ht₀ : t ≠ 0 := by
    rintro rfl
    exact ht' (hf.aeval_zero_iterate _)
  exact mem_normGroup_iff.mpr
    ⟨Units.mk0 (-t) (neg_ne_zero.mpr ht₀), by
      rw [Units.val_mk0, hϖ, norm_neg_eq_of_adjoin_eq_top hπ hf ht ht' hgen]⟩

end Norm

/-! ### Total ramification over a nonarchimedean local field -/

section LocalField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] {π : 𝒪[K]} {q : ℕ}
  {f : 𝒪[K][X]} {m : ℕ} {t : 𝒪[L]}

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The Eisenstein equation of a primitive root, in the form the local-field API consumes. -/
private theorem exists_isEisensteinAt_isRoot (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ∃ g : 𝒪[K][X], g.natDegree = (q - 1) * q ^ (m - 1) ∧ g.IsEisensteinAt 𝓂[K] ∧
      (g.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot t := by
  obtain ⟨g, hg, hgE, -, hgt⟩ := exists_isEisensteinAt_aeval_eq_zero hπ hf ht ht'
  exact ⟨g, hg.natDegree_eq, hgE, by rwa [IsRoot, eval_map, ← aeval_def]⟩

/-- *Lubin–Tate division fields are totally ramified.* Let {lean}`K` be a nonarchimedean local
field, {lean}`π` a uniformizer and {lean}`f` a Lubin–Tate polynomial for {lean}`π`. If
$`t \in \mathcal{O}[L]` is a root of the {lean}`m`-th iterate of {lean}`f` but not of the
$`(m - 1)`-st, and {lean}`t` generates {lean}`L` over {lean}`K`, then $`L/K` is totally ramified. -/
theorem isTotallyRamified_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    IsTotallyRamified K L := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact isTotallyRamified_of_eisenstein_adjoin_eq_top hgE hroot hgen

/-- The ramification index of the extension generated by a primitive root of the {lean}`m`-th
iterate of a Lubin–Tate polynomial for {lean}`π` is $`(q - 1) q^{m - 1}`. -/
theorem ramificationIndex_eq_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    ramificationIndex K L = (q - 1) * q ^ (m - 1) := by
  obtain ⟨g, hdeg, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  rw [ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top g hgE t hroot hgen, hdeg]

/-- *A primitive Lubin–Tate root is a uniformizer.* If $`t \in \mathcal{O}[L]` is a root of the
{lean}`m`-th iterate of a Lubin–Tate polynomial for a uniformizer {lean}`π`, but not of the
$`(m - 1)`-st, and {lean}`t` generates {lean}`L` over {lean}`K`, then {lean}`t` is a uniformizer of
{lean}`L`. -/
theorem irreducible_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    Irreducible t := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact irreducible_of_eisenstein_adjoin_eq_top g hgE t hroot hgen

/-- A primitive root $`t \in \mathcal{O}[L]` of the {lean}`m`-th iterate of a Lubin–Tate polynomial
for a uniformizer {lean}`π` that generates {lean}`L` over {lean}`K` also generates $`\mathcal{O}[L]`
as an $`\mathcal{O}[K]`-algebra. -/
theorem algebra_adjoin_eq_top_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    Algebra.adjoin 𝒪[K] {t} = ⊤ := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hgE hroot hgen

end LocalField

end IsLubinTatePolynomial

end TauCeti
