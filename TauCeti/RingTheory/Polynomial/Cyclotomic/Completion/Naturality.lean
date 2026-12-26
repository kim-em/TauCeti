/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of root evaluation and Taylor expansion

Root evaluation {name}`TauCeti.CycloCompletion.evalRoot` and the additive Taylor expansion
{name}`TauCeti.CycloCompletion.taylorAt` of Habiro's cyclotomic completion $`R[q]^S` are natural in
each of their inputs. The equations below hold for all completed elements, not only for polynomials:

* *Root algebras.* An $`R`-algebra map $`g` from $`B` to $`B'` carries evaluation at a root $`\zeta`
  of $`\Phi_n` to evaluation at $`g \zeta`, and the Taylor expansion at $`\zeta` to the expansion at
  $`g \zeta` after $`g` is applied to the coefficients. So an automorphism of $`B` fixing $`\zeta`
  fixes every value and every Taylor coefficient at $`\zeta`, and an automorphism permuting the
  roots of $`\Phi_n` permutes the corresponding expansions. Every Taylor expansion is the image of
  the expansion at the universal root of $`R[X]/(\Phi_n)`.
* *Coefficients.* For an $`R`-algebra $`R'` and an $`R'`-algebra $`B` over $`R`, evaluating or
  expanding at $`\zeta` over $`R'` the coefficient change of $`x` along {name}`algebraMap`, by
  {name}`TauCeti.CycloCompletion.map`, is evaluating or expanding $`x` at $`\zeta` over $`R`.
* *Orders.* For $`T \subseteq S` and $`n \in T`, the restriction $`R[q]^S \to R[q]^T` changes
  neither the value nor the Taylor expansion at a root of $`\Phi_n`.

## Main results

* {forward}`TauCeti.CycloCompletion.evalRoot_algHom_apply`,
  {forward}`TauCeti.CycloCompletion.taylorAt_algHom_apply`: naturality in the root algebra.
* {forward}`TauCeti.CycloCompletion.taylorAt_eq_map_taylorAt_root`: every Taylor expansion at a root
  of $`\Phi_n` is the image of the expansion at the universal root.
* {forward}`TauCeti.CycloCompletion.evalRoot_map_algebraMap`,
  {forward}`TauCeti.CycloCompletion.taylorAt_map_algebraMap`: naturality in the coefficient ring.
* {forward}`TauCeti.CycloCompletion.evalRoot_restrict`,
  {forward}`TauCeti.CycloCompletion.taylorAt_restrict`: naturality in the set of orders.

## References

* K. Habiro, _Cyclotomic completions of polynomial rings_, Publ. Res. Inst. Math. Sci. *40*
  (2004), 1127–1146, §1 and §3.1.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B B' : Type*}

section RootAlgebra

section Eval

variable [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0) (g : B →ₐ[R] B')

/-- An {lean}`R`-algebra map {lean}`g` of root algebras carries evaluation at {lean}`ζ` to
evaluation at {lean}`g ζ`. -/
theorem evalRoot_algHom_apply (x : CycloCompletion R S) :
    evalRoot hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x = g (evalRoot hn ζ hζ x) := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn _ _ dvd_rfl hp.symm,
    evalRoot_eq_aeval_of_proj_eq_mk hn _ _ dvd_rfl hp.symm, aeval_algHom_apply]

end Eval

section Taylor

variable [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (hn : n ∈ S) {ζ : B}
  (hζ : aeval ζ (cyclotomic n R) = 0)

/-- An {lean}`R`-algebra map {lean}`g` of root algebras carries the Taylor expansion at {lean}`ζ` to
the expansion at {lean}`g ζ`, applying {lean}`g` to every coefficient. -/
theorem taylorAt_algHom_apply (g : B →ₐ[R] B') (x : CycloCompletion R S) :
    taylorAt hn (g ζ) (by rw [aeval_algHom_apply, hζ, map_zero]) x =
      PowerSeries.map (g : B →+* B') (taylorAt hn ζ hζ x) := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x)
  rw [PowerSeries.coeff_map, coeff_taylorAt_of_proj_eq_mk hn _ _ dvd_rfl hp.symm,
    coeff_taylorAt_of_proj_eq_mk hn _ _ dvd_rfl hp.symm, AlgHom.coe_toRingHom, aeval_algHom_apply]

/-- The Taylor expansion at a root {lean}`ζ` of $`\Phi_n` is the image of the Taylor expansion at
the universal root of {lean}`AdjoinRoot (cyclotomic n R)` under the evaluation of that quotient at
{lean}`ζ`. -/
theorem taylorAt_eq_map_taylorAt_root (x : CycloCompletion R S) :
    taylorAt hn ζ hζ x =
      PowerSeries.map ((AdjoinRoot.algHomEquiv B (cyclotomic n R)).symm ⟨ζ, hζ⟩ :
          AdjoinRoot (cyclotomic n R) →+* B)
        (taylorAt hn (AdjoinRoot.root (cyclotomic n R))
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) x) := by
  rw [← taylorAt_algHom_apply]
  simp only [AdjoinRoot.algHomEquiv_symm_apply_root]

end Taylor

end RootAlgebra

section Coefficients

variable {R' : Type*} [CommRing R'] [Algebra R R'] (hn : n ∈ S)

/-- The residue modulo $`\Phi_n^k` of the coefficient change of {lean}`x` is the image of a residue
of {lean}`x`. -/
private theorem proj_cyclotomic_pow_map_algebraMap {k : ℕ} {x : CycloCompletion R S} {p : R[X]}
    (hp : proj (⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R S) x =
      AdjoinRoot.mk (cyclotomic n R ^ k) p) :
    proj (⟨cyclotomic n R' ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩ : cycloIndex R' S)
        (map (algebraMap R R') S x) =
      AdjoinRoot.mk (cyclotomic n R' ^ k) (p.map (algebraMap R R')) := by
  rw [proj_map (algebraMap R R') (f := ⟨cyclotomic n R ^ k, cyclotomic_pow_mem_cycloIndex hn k⟩)
    (by rw [Polynomial.map_pow, map_cyclotomic]), hp, AdjoinRoot.map_mk]

variable [Semiring B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] {ζ : B}
  (hζ : aeval ζ (cyclotomic n R') = 0)

/-- Evaluation commutes with coefficient change: evaluating the image of {lean}`x` in $`R'[q]^S` at
{lean}`ζ` is evaluating {lean}`x` at {lean}`ζ`. -/
@[simp]
theorem evalRoot_map_algebraMap (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (map (algebraMap R R') S x) =
      evalRoot hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ 1, cyclotomic_pow_mem_cycloIndex hn 1⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ _ (dvd_pow_self _ one_ne_zero)
      (proj_cyclotomic_pow_map_algebraMap hn hp.symm),
    evalRoot_eq_aeval_of_proj_eq_mk hn ζ _ (dvd_pow_self _ one_ne_zero) hp.symm,
    aeval_map_algebraMap]

end Coefficients

section CoefficientsTaylor

variable {R' : Type*} [CommRing R'] [Algebra R R'] [CommRing B] [Algebra R' B] [Algebra R B]
  [IsScalarTower R R' B] (hn : n ∈ S) {ζ : B} (hζ : aeval ζ (cyclotomic n R') = 0)

/-- The Taylor expansion commutes with coefficient change: expanding the image of {lean}`x` in
$`R'[q]^S` at {lean}`ζ` is expanding {lean}`x` at {lean}`ζ`. -/
@[simp]
theorem taylorAt_map_algebraMap (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (map (algebraMap R R') S x) =
      taylorAt hn ζ (by rwa [← map_cyclotomic n (algebraMap R R'), aeval_map_algebraMap] at hζ)
        x := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x)
  rw [coeff_taylorAt_of_proj_eq_mk hn ζ hζ dvd_rfl (proj_cyclotomic_pow_map_algebraMap hn hp.symm),
    coeff_taylorAt_of_proj_eq_mk hn ζ _ dvd_rfl hp.symm, hasseDeriv_map, aeval_map_algebraMap]

end CoefficientsTaylor

section Orders

variable {T : Set ℕ} (hTS : T ⊆ S) (hn : n ∈ T)

section Eval

variable [Semiring B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing {lean}`n` does not change the value at a root
of $`\Phi_n`. -/
@[simp]
theorem evalRoot_restrict (x : CycloCompletion R S) :
    evalRoot hn ζ hζ (restrict R hTS x) = evalRoot (hTS hn) ζ hζ x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex (hTS hn)⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk (hTS hn) ζ hζ dvd_rfl hp.symm,
    evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ (f := ⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩)
      dvd_rfl (by rw [proj_restrict]; exact hp.symm)]

end Eval

variable [CommRing B] [Algebra R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0)

/-- Restriction to a smaller set of orders containing {lean}`n` does not change the Taylor expansion
at a root of $`\Phi_n`. -/
@[simp]
theorem taylorAt_restrict (x : CycloCompletion R S) :
    taylorAt hn ζ hζ (restrict R hTS x) = taylorAt (hTS hn) ζ hζ x := by
  ext k
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj
    (⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex (hTS hn) (k + 1)⟩ : cycloIndex R S) x)
  rw [coeff_taylorAt_of_proj_eq_mk (hTS hn) ζ hζ dvd_rfl hp.symm,
    coeff_taylorAt_of_proj_eq_mk hn ζ hζ
      (f := ⟨cyclotomic n R ^ (k + 1), cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩) dvd_rfl
      (by rw [proj_restrict]; exact hp.symm)]

end Orders

end TauCeti.CycloCompletion
