/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor.Basic
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of the even-weight divisor of a modular curve

Let $`H \le \operatorname{SL}(2, \mathbb{Z})` have finite index and let $`X(H)` be its compactified
modular curve, of genus $`g`, with $`\varepsilon_2` and $`\varepsilon_3` elliptic points of orders
$`2` and $`3` and $`\varepsilon_\infty` cusps. For even $`k = 2 n` and a nonzero meromorphic
$`1`-form $`\omega` on $`X(H)`, the weight-$`k` automorphy sections of $`H` are the global sections
of $`\mathcal{O}(D_k)` for
$`D_k = n \cdot \operatorname{div} \omega + \sum_x \lfloor n \delta(x) \rfloor [x]`
({name}`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`). Every elliptic point
of $`H` has order $`2` or $`3`, where the floor corrections are
$`\lfloor n / 2\rfloor = \lfloor k / 4\rfloor` and $`\lfloor2 n / 3\rfloor = \lfloor k / 3\rfloor`,
so

$`\deg D_k = k (g - 1) + \lfloor k / 4\rfloor \varepsilon_2 + \lfloor k / 3\rfloor \varepsilon_3 + (k / 2) \varepsilon_\infty`

({forward}`Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`), the degree entering the dimension
formula for modular forms of even weight.

## Main results

* {forward}`Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`: the degree of $`D_k`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §§3.1
  and 3.5.
-/

public noncomputable section

open MulAction UpperHalfPlane TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- *The degree of the weight-$`k` divisor of a modular curve*, for even $`k = 2 n`:
$`\deg D_k = k (g - 1) + \lfloor k / 4\rfloor \varepsilon_2 + \lfloor k / 3\rfloor \varepsilon_3 + (k / 2) \varepsilon_\infty`,
where $`g` is the genus of $`X(H)`, $`\varepsilon_2` and $`\varepsilon_3` count its elliptic points
of orders $`2` and $`3`, and $`\varepsilon_\infty` counts its cusps. -/
theorem degree_automorphyDivisor_map_sl2zToPSL2R
    {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient} (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    WeilDivisor.degree (automorphyDivisor ω n) =
      2 * n * ((genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 1) +
        (2 * n / 4 : ℕ) *
          Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} +
        (2 * n / 3 : ℕ) *
          Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} +
        n * Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
  rw [degree_automorphyDivisor ω hω hω₀, analyticGenus_eq_genus,
    H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp
      (fun e ↦ ((n * (e - 1) : ℕ) : ℤ) / e)]
  have h2 : ((n * (2 - 1) : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = ((2 * n / 4 : ℕ) : ℤ) := by omega
  have h3 : ((n * (3 - 1) : ℕ) : ℤ) / ((3 : ℕ) : ℤ) = ((2 * n / 3 : ℕ) : ℤ) := by omega
  rw [h2, h3, nsmul_eq_mul, nsmul_eq_mul]
  ring

end Subgroup
