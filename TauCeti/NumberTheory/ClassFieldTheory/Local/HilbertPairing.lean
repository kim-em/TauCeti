/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegeneracy of the local Hilbert pairing

Let $`K` be a nonarchimedean local field containing a primitive $`n`-th root of unity $`\zeta`, with
$`n` invertible in $`K`. The local symbol $`(a, b)`, the cup product of the Kummer classes of $`a`
and $`b` along the Kummer cup pairing kummerCupPairing attached to $`\zeta` and its primitivity
hypothesis hζ followed by an identification $`H^2(G_K, \mu_n) \simeq_{+} \operatorname{ZMod}(n)`, is
a {forward_lean}`ZMod n`-bilinear pairing on $`H^1(G_K, \mu_n) \simeq K^x / (K^x)^n`. This file
proves that it is separating in the second variable: $`b` pairs to zero with every $`a` exactly when
$`b` is an $`n`-th power.

The argument is Serre's. Let $`L = K(\sqrt[n]{b})`. By the symbol–norm criterion
({name (full := TauCeti.ClassFieldTheory.localSymbol_eq_zero_iff_mem_normGroup)}`localSymbol_eq_zero_iff_mem_normGroup`)
every $`a` pairs to zero with $`b` exactly when every $`a \in K^x` is a norm from $`L`. The
extension $`L/K` is cyclic, so by the cyclic norm index $`[K^x : N_{L/K}(L^x)] = [L : K]`
({name}`TauCeti.index_normGroup_of_isCyclic`) this forces $`L = K`, that is, $`b` is an $`n`-th
power in $`K` ({name}`IsPrimitiveRoot.mem_powerSubgroup_of_normGroup_eq_top`). No reciprocity is
used, and the identification $`H^2(G_K, \mu_n) \simeq_{+} \operatorname{ZMod}(n)` is arbitrary.

## Main results

* {forward}`TauCeti.ClassFieldTheory.forall_localSymbol_kummerClass_eq_zero_iff`: $`(a, b) = 0` for
  every $`a \in K^x` exactly when $`b \in (K^x)^n`.
* {forward}`TauCeti.ClassFieldTheory.separatingRight_localSymbol`: the local symbol along the Kummer
  cup pairing kummerCupPairing attached to $`\zeta` and its primitivity hypothesis hζ is separating
  in its second variable on $`H^1(G_K, \mu_n)`.

## References

* J.-P. Serre, _Local Fields_, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.IntermediateField

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  (tr : continuousCohomology 2 (muNRep n K) ≃+ ZMod n)

/-- *Nondegeneracy of the Hilbert pairing in the second variable.* Let {lean}`K` be a nonarchimedean
local field containing a primitive {lean}`n`-th root of unity {lean}`ζ`. Then $`b \in K^x` pairs to
zero under the local symbol along {lean}`kummerCupPairing ζ hζ` with every $`a \in K^x` exactly when
{lean}`b` is an {lean}`n`-th power. The identification
$`\operatorname{tr} : H^2(G_K, \mu_n) \simeq_{+} \operatorname{ZMod}(n)` is arbitrary, and the
Kummer classes use the invertibility of {lean}`n` in {lean}`K` supplied by {lean}`ζ`. -/
theorem forall_localSymbol_kummerClass_eq_zero_iff (b : Kˣ) :
    (∀ a : Kˣ, localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b) = 0) ↔
      b ∈ powerSubgroup Kˣ n := by
  have hn : IsUnit (n : K) := hζ.neZero'.out.isUnit
  refine ⟨fun h ↦ ?_, fun h a ↦ by rw [(kummerClass_eq_zero_iff K hn).2 h, map_zero]⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b)
    (Nat.pos_of_neZero n)
  have : FiniteDimensional K K⟮s⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have ht : AdjoinSimple.gen K s ^ n = algebraMap K K⟮s⟯ b := Subtype.ext (by simpa using hs)
  have htop := adjoin_adjoinSimple_gen_eq_top (F := K) s
  exact hζ.mem_powerSubgroup_of_normGroup_eq_top ht
    (eq_top_iff.2 fun a _ ↦ (localSymbol_eq_zero_iff_mem_normGroup hζ tr hn a b ht htop).1 (h a))

/-- *The Hilbert pairing is separating in the second variable.* For a nonarchimedean local field
{lean}`K` containing a primitive {lean}`n`-th root of unity {lean}`ζ`, with {lean}`n` invertible in
{lean}`K`, the only class $`y \in H^1(G_K, \mu_n)` with $`(x, y) = 0` for every $`x` under the local
symbol along {lean}`kummerCupPairing ζ hζ` is $`y = 0`. The identification
$`\operatorname{tr} : H^2(G_K, \mu_n) \simeq_{+} \operatorname{ZMod}(n)` is arbitrary, and {lean}`n`
is invertible in {lean}`K` because {lean}`K` contains a primitive {lean}`n`-th root of unity. -/
theorem separatingRight_localSymbol :
    (localSymbol (kummerCupPairing ζ hζ) tr).SeparatingRight := by
  have hn : IsUnit (n : K) := hζ.neZero'.out.isUnit
  intro y hy
  obtain ⟨b, rfl⟩ := kummerClass_surjective K hn y
  exact (kummerClass_eq_zero_iff K hn).2
    ((forall_localSymbol_kummerClass_eq_zero_iff hζ tr b).1 fun a ↦ hy _)

end TauCeti.ClassFieldTheory
