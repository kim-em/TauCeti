/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic completion of the $`S`-units

Let $`R` be a Dedekind domain with fraction field $`K` and $`S` any set of height-one primes of
$`R`. Regard the $`S`-units ({name}`Set.unit` of $`S` and $`K`) and $`K^x` as abelian groups and
complete them at an ideal $`I` of $`\mathbb{Z}`; for $`I = (p)` this is the $`p`-adic completion
$`\lim K^x / (K^x)^{p^m}` of the multiplicative group. The completion of the $`S`-units injects into
that of $`K^x` ({forward}`Set.adicCompletion_map_unit_injective`).

The reason is that an element of $`K^x` with a nonzero power in the $`S`-units has valuation zero
outside $`S`, so it is itself an $`S`-unit ({name}`Set.zpow_mem_unit_iff`). Hence the $`S`-units
meet $`(K^x)^{p^m}` in their own $`p^m`-th powers, and
{name}`AdicCompletion.map_injective_of_smul_mem_range` applies. Neither $`S` nor $`K^x` need be
finite or finitely generated. When $`S` is finite and $`R^x` is finitely generated, as for the ring
of integers of a number field, the $`S`-units are a finitely generated $`\mathbb{Z}`-module
({name}`AddMonoid.FG.to_moduleFinite_int`), so their $`p`-adic completion is $`\mathbb{Z}_p \otimes`
{name}`Set.unit` of $`S` and $`K`
({name (scope := "TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion")}`PadicInt.tensorAdicCompletionEquiv`).

## Main results

* {forward}`Set.adicCompletion_map_unit_injective`: completion at any ideal of $`\mathbb{Z}` carries
  the inclusion of the $`S`-units into $`K^x` to an injective map.

## References

* K. Rubin, _Euler Systems_ (1999 draft), Chapter I, §6.2, Definition 6.2 (the completion of the
  $`S`-units).
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- *The completion of the {lean}`S`-units injects into the completion of $`K^x`.* For every ideal
{lean}`I` of $`\mathbb{Z}`, the inclusion of the {lean}`S`-units into $`K^x`, regarded as a map of
abelian groups, stays injective after {lean}`I`-adic completion. For $`I = (p)`, this embeds the
$`p`-adic completion of the {lean}`S`-units in that of $`K^x`. -/
theorem adicCompletion_map_unit_injective (I : Ideal ℤ) :
    Function.Injective (AdicCompletion.map I
      (MonoidHom.toAdditive (S.unit K).subtype).toIntLinearMap) :=
  AdicCompletion.map_injective_of_smul_mem_range I
    (fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (by simpa using congr(($h).toMul))))
    fun a ha y ⟨x, hx⟩ ↦ by
      have hy : Additive.toMul y ^ a = x.toMul := by
        rw [← toMul_zsmul, ← hx]
        simp
      exact ⟨Additive.ofMul ⟨y.toMul, (zpow_mem_unit_iff S K ha).mp (hy ▸ x.toMul.property)⟩,
        by simp⟩

end Set
