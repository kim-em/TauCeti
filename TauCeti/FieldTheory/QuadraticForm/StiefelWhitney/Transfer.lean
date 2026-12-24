/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Transfer
public import TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Class
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Stiefel–Whitney class of a transferred line

Let $`L/K` be a finite extension of fields in which $`2` is invertible, $`s : L \to K` a nonzero
$`K`-linear functional, and $`a \in L^x` with Kummer class $`x = (a) \in H^1(G_L, \mathbb{F}_2)`.
The first Stiefel–Whitney class of the Scharlau transfer of the line $`\langle a\rangle` is

```
w₁(s_*⟨a⟩) = w₁(s_*⟨1⟩) + cor(x),
```

where $`\operatorname{cor} : H^1(G_L, \mathbb{F}_2) \to H^1(G_K, \mathbb{F}_2)` is corestriction
along any $`K`-embedding of $`L` into a separable closure of $`K`. For the trace of a finite
separable extension this is the degree-one part of Kahn's relative Stiefel–Whitney formula for
$`\operatorname{Tr}_*\langle a\rangle`.

Since $`w_1` is the Kummer class of the discriminant, the formula is the discriminant identity
$`d(s_*\langle a\rangle) = d(s_*\langle 1\rangle) \cdot N_{L/K}(a)`
({name}`TauCeti.discr_formClass_scharlauTransfer_smul_sq`) read through the Kummer isomorphism,
together with the law $`\operatorname{cor}(a) = (N_{L/K}(a))`
({name}`TauCeti.galoisCor_kummerClass`).

## Main results

* {forward}`TauCeti.sw1Class_scharlauTransfer_mk_rankOne`:
  $`w_1(s_*\langle a\rangle) = w_1(s_*\langle 1\rangle) + \operatorname{cor}(a)` for the class-level
  transfer along a nonzero functional.
* {forward}`TauCeti.sw1Class_traceTransfer_mk_rankOne`:
  $`w_1(\operatorname{Tr}_*\langle a\rangle) = w_1(\operatorname{Tr}_*\langle 1\rangle) + \operatorname{cor}(a)`
  for a finite separable extension.
* {forward}`TauCeti.sw1Class_formClass_scharlauTransfer_smul_sq` and
  {forward}`TauCeti.sw1Class_formClass_traceTransfer_smul_sq`: the same identity for the transferred
  forms $`x \mapsto s(a x^2)` and $`x \mapsto s(x^2)` on $`L` themselves, in particular for the
  twisted trace forms.
* {forward}`TauCeti.sw1_eq_add_galoisCor_of_equivalent_scharlauTransfer` and
  {forward}`TauCeti.sw1_eq_add_galoisCor_of_equivalent_traceTransfer`: the identity read on diagonal
  presentations: if $`s_*\langle 1\rangle \cong \langle t_1, \ldots, t_m\rangle` and
  $`s_*\langle a\rangle \cong \langle b_1, \ldots, b_n\rangle`, then
  $`\sum_j (b_j) = \sum_i (t_i) + \operatorname{cor}(a)`. This is the form in which the formula is
  applied to an explicit diagonalization of the two transferred forms over a fixed base field.

## References

* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. 78 (1984), 223–256, Théorème 2.
-/

public section

noncomputable section

namespace TauCeti

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Invertible (2 : K)] [Invertible (2 : L)] (σ : L →ₐ[K] SeparableClosure K)

/-- *The first Stiefel–Whitney class of a transferred line*: for a nonzero functional $`s : L \to K`
and $`a \in L^x`, $`w_1(s_*\langle a\rangle) = w_1(s_*\langle 1\rangle) + \operatorname{cor}(a)`,
with corestriction taken along any {lean}`K`-embedding {lean}`σ` of {lean}`L` into a separable
closure of {lean}`K`. -/
theorem sw1Class_scharlauTransfer_mk_rankOne (s : L →ₗ[K] K) (hs : s ≠ 0) (a : Lˣ) :
    sw1Class (RegularFormClass.scharlauTransfer s hs
        (Quotient.mk (regularFormSetoid L) ⟨1, fun _ => a⟩)) =
      sw1Class (RegularFormClass.scharlauTransfer s hs 1) + galoisCor K L σ 1 (kummerClass a) := by
  rw [sw1Class_eq_kummerSquareClassEquiv_discr, sw1Class_eq_kummerSquareClassEquiv_discr,
    RegularFormClass.discr_scharlauTransfer_mk_rankOne, map_add,
    kummerSquareClassEquiv_squareClass, galoisCor_kummerClass]

/-- *The first Stiefel–Whitney class of a transferred line, on the forms themselves*: for a
{lean}`K`-linear functional $`s : L \to K` and $`a \in L^x`, the first Stiefel–Whitney classes of
the regular forms $`x \mapsto s(a x^2)` and $`x \mapsto s(x^2)` on {lean}`L` differ by
$`\operatorname{cor}(a)`. Regularity of the two forms is a hypothesis. -/
theorem sw1Class_formClass_scharlauTransfer_smul_sq (s : L →ₗ[K] K) (a : Lˣ)
    (ha : (((a : L) • QuadraticMap.sq (R := L) (A := L)).scharlauTransfer s).Nondegenerate)
    (h1 : ((QuadraticMap.sq (R := L) (A := L)).scharlauTransfer s).Nondegenerate) :
    sw1Class (formClass _ ha) = sw1Class (formClass _ h1) + galoisCor K L σ 1 (kummerClass a) := by
  rw [sw1Class_eq_kummerSquareClassEquiv_discr, sw1Class_eq_kummerSquareClassEquiv_discr,
    discr_formClass_scharlauTransfer_smul_sq s a ha h1, map_add,
    kummerSquareClassEquiv_squareClass, galoisCor_kummerClass]

/-- *The relative Stiefel–Whitney formula in degree one, on the trace forms themselves*: for a
finite extension $`L/K` and $`a \in L^x`, the first Stiefel–Whitney classes of the regular forms
$`x \mapsto \operatorname{Tr}_{L/K}(a x^2)` and $`x \mapsto \operatorname{Tr}_{L/K}(x^2)` on
{lean}`L` differ by $`\operatorname{cor}(a)`. Regularity of the two forms is a hypothesis; it forces
$`L/K` to be separable. -/
theorem sw1Class_formClass_traceTransfer_smul_sq (a : Lˣ)
    (ha : (((a : L) • QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Nondegenerate)
    (h1 : ((QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Nondegenerate) :
    sw1Class (formClass _ ha) = sw1Class (formClass _ h1) + galoisCor K L σ 1 (kummerClass a) := by
  simp only [QuadraticMap.traceTransfer_eq_scharlauTransfer] at ha h1 ⊢
  exact sw1Class_formClass_scharlauTransfer_smul_sq σ _ a ha h1

/-- *The relative Stiefel–Whitney formula in degree one, on diagonal presentations*: for a
{lean}`K`-linear functional $`s : L \to K` and $`a \in L^x`, if the transferred forms
$`x \mapsto s(x^2)` and $`x \mapsto s(a x^2)` on {lean}`L` are isometric to
$`\langle t_1, \ldots, t_m\rangle` and $`\langle b_1, \ldots, b_n\rangle`, then
$`\sum_j (b_j) = \sum_i (t_i) + \operatorname{cor}(a)`. No regularity hypothesis is needed: isometry
with a diagonal form with unit coefficients already makes both transferred forms regular. -/
theorem sw1_eq_add_galoisCor_of_equivalent_scharlauTransfer (s : L →ₗ[K] K) (a : Lˣ) {m n : ℕ}
    {t : Fin m → Kˣ} {b : Fin n → Kˣ}
    (ht : ((QuadraticMap.sq (R := L) (A := L)).scharlauTransfer s).Equivalent
      (QuadraticMap.weightedSumSquares K fun i => (t i : K)))
    (hb : (((a : L) • QuadraticMap.sq (R := L) (A := L)).scharlauTransfer s).Equivalent
      (QuadraticMap.weightedSumSquares K fun i => (b i : K))) :
    sw1 b = sw1 t + galoisCor K L σ 1 (kummerClass a) := by
  obtain ⟨et⟩ := ht
  obtain ⟨eb⟩ := hb
  have h1 := et.nondegenerate_iff.2 <|
    QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun i => (t i).isUnit.isRegular
  have ha := eb.nondegenerate_iff.2 <|
    QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun i => (b i).isUnit.isRegular
  rw [← sw1Class_formClass _ h1 t ⟨et⟩, ← sw1Class_formClass _ ha b ⟨eb⟩,
    sw1Class_formClass_scharlauTransfer_smul_sq σ s a ha h1]

/-- *The relative Stiefel–Whitney formula in degree one, on diagonal presentations of the trace
forms*: for a finite extension $`L/K` and $`a \in L^x`, if
$`\operatorname{Tr}_*\langle 1\rangle \cong \langle t_1, \ldots, t_m\rangle` and
$`\operatorname{Tr}_*\langle a\rangle \cong \langle b_1, \ldots, b_n\rangle`, then
$`\sum_j (b_j) = \sum_i (t_i) + \operatorname{cor}(a)`. -/
theorem sw1_eq_add_galoisCor_of_equivalent_traceTransfer (a : Lˣ) {m n : ℕ}
    {t : Fin m → Kˣ} {b : Fin n → Kˣ}
    (ht : ((QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Equivalent
      (QuadraticMap.weightedSumSquares K fun i => (t i : K)))
    (hb : (((a : L) • QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Equivalent
      (QuadraticMap.weightedSumSquares K fun i => (b i : K))) :
    sw1 b = sw1 t + galoisCor K L σ 1 (kummerClass a) := by
  simp only [QuadraticMap.traceTransfer_eq_scharlauTransfer] at ht hb
  exact sw1_eq_add_galoisCor_of_equivalent_scharlauTransfer σ _ a ht hb

variable [Algebra.IsSeparable K L]

/-- *The relative Stiefel–Whitney formula in degree one*: for a finite separable extension $`L/K`
and $`a \in L^x`,
$`w_1(\operatorname{Tr}_*\langle a\rangle) = w_1(\operatorname{Tr}_*\langle 1\rangle) + \operatorname{cor}(a)`,
with corestriction taken along any {lean}`K`-embedding {lean}`σ` of {lean}`L` into a separable
closure of {lean}`K`. -/
theorem sw1Class_traceTransfer_mk_rankOne (a : Lˣ) :
    sw1Class (RegularFormClass.traceTransfer K
        (Quotient.mk (regularFormSetoid L) ⟨1, fun _ => a⟩)) =
      sw1Class (RegularFormClass.traceTransfer K (1 : RegularFormClass L)) +
        galoisCor K L σ 1 (kummerClass a) := by
  simp only [RegularFormClass.traceTransfer_eq_scharlauTransfer]
  exact sw1Class_scharlauTransfer_mk_rankOne σ _ _ a

end TauCeti
