/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion of a number field at a finite place is a finite extension of $`\mathbb{Q}_p`

Let $`K` be a number field and $`v` a finite place of $`K`, lying over the prime $`p` of
$`\mathbb{Q}` ({name}`Rat.HeightOneSpectrum.primesEquiv` applied to the prime of
$`\mathcal{O}_{\mathbb{Q}}` under $`v`). The completion $`K_v` contains a copy of $`\mathbb{Q}_p`:
Mathlib identifies the completion $`\mathbb{Q}_{(p)}` of $`\mathbb{Q}` at the prime below $`v` with
$`\mathbb{Q}_p` ({name}`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`),
and the inclusion $`\mathbb{Q} \to K` extends to the canonical continuous map
$`\mathbb{Q}_{(p)} \to K_v` ({name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`).
The composite $`\mathbb{Q}_p \to K_v` is the unique continuous ring homomorphism, since
$`\mathbb{Q}` is dense in $`\mathbb{Q}_p` ({name}`RingHom.ext_padic_of_continuous`).

Through this map $`K_v` is a finite extension of $`\mathbb{Q}_p` compatible with the valuative
relations, that is, a {name}`TauCeti.FinitePadicExtension`. Results proved over a finite extension
of $`\mathbb{Q}_p` — finite generation of the absolute Galois group, Tate's local Euler
characteristic formula, and the local duality statements built on them — therefore apply at every
finite place of a number field. The structure is a definition, not a global instance: it carries the
$`\mathbb{Q}_p`-algebra structure of $`K_v` as data, which a consumer activates locally.

## Main definitions

* {forward}`IsDedekindDomain.HeightOneSpectrum.padicRingHom`: the ring homomorphism
  $`\mathbb{Q}_p \to K_v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finitePadicExtension`: $`K_v` as a finite extension
  of $`\mathbb{Q}_p`, with structure map
  {forward (full := IsDedekindDomain.HeightOneSpectrum.padicRingHom)}`padicRingHom`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`: the same structure
  for a specified prime $`p` below $`v`.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.continuous_padicRingHom`:
  {forward (full := IsDedekindDomain.HeightOneSpectrum.padicRingHom)}`padicRingHom` is continuous.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finite_padicRingHom`: $`K_v` is finite-dimensional
  over $`\mathbb{Q}_p`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finrank_padic_eq_finrank_adicCompletion`: the
  degree over $`\mathbb{Q}_p` agrees with the local degree computed using completions on both sides.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter II, §§4–6.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti Rat.HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- *The embedding $`\mathbb{Q}_p \to K_v`* of the $`p`-adic numbers into the completion of a number
field at a finite place {lean}`v` above $`p`: the inverse of Mathlib's identification of the
completion of $`\mathbb{Q}` at $`p` with $`\mathbb{Q}_p`, followed by the canonical map of
completions $`\mathbb{Q}_{(p)} \to K_v`. -/
def padicRingHom : ℚ_[primesEquiv (v.under (𝓞 ℚ))] →+* v.adicCompletion K :=
  have : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  (adicCompletionExtension ℚ K (v.under (𝓞 ℚ)) v).comp
    (RingEquiv.ofClass (adicCompletion.padicEquiv (v.under (𝓞 ℚ)))).symm.toRingHom

/-- The embedding $`\mathbb{Q}_p \to K_v` is continuous. -/
theorem continuous_padicRingHom : Continuous v.padicRingHom :=
  have : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  (continuous_adicCompletionExtension ℚ K (v.under (𝓞 ℚ)) v).comp
    (Homeomorph.ofClass (adicCompletion.padicEquiv (v.under (𝓞 ℚ)))).symm.continuous

/-- The embedding $`\mathbb{Q}_p \to K_v` is finite: $`K_v` is a finite-dimensional
$`\mathbb{Q}_p`-vector space. -/
theorem finite_padicRingHom : v.padicRingHom.Finite := by
  have : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  have h : (adicCompletionExtension ℚ K (v.under (𝓞 ℚ)) v).Finite := by
    rw [← algebraMap_adicCompletionExtensionAlgebra]
    exact RingHom.finite_algebraMap.mpr inferInstance
  exact h.comp (RingHom.Finite.of_surjective _
    (RingEquiv.ofClass (adicCompletion.padicEquiv (v.under (𝓞 ℚ)))).symm.surjective)

/-- *The completion of a number field at a finite place {lean}`v` is a finite extension of
$`\mathbb{Q}_p`*, $`p` being the prime below {lean}`v`, with structure map {name}`padicRingHom`
({forward}`algebraMap_finitePadicExtension`). -/
@[instance_reducible]
def finitePadicExtension :
    FinitePadicExtension (v.adicCompletion K) (primesEquiv (v.under (𝓞 ℚ))) :=
  letI := v.padicRingHom.toAlgebra
  { algebra := v.padicRingHom.toAlgebra
    toModuleFinite := v.finite_padicRingHom
    toValuativeExtension :=
      ValuativeExtension.of_continuous_algebraMap v.continuous_padicRingHom }

/-- The $`\mathbb{Q}_p`-algebra structure of {lean}`finitePadicExtension v` is given by
{name}`padicRingHom`. -/
theorem algebraMap_finitePadicExtension :
    letI := v.finitePadicExtension
    algebraMap ℚ_[primesEquiv (v.under (𝓞 ℚ))] (v.adicCompletion K) = v.padicRingHom :=
  (rfl)

variable (p : ℕ) [Fact p.Prime] [h :
  v.asIdeal.LiesOver ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]

local notation "vₚ" => Equiv.symm (primesEquiv (R := 𝓞 ℚ)) (Subtype.mk p Fact.out)

/-- The finite extension structure on $`K_v` for a specified prime {lean}`p` below {lean}`v`.
Use {tactic}`letI := v.finitePadicExtensionOfLiesOver p` to activate it locally. -/
@[instance_reducible]
def finitePadicExtensionOfLiesOver : FinitePadicExtension (v.adicCompletion K) p := by
  have he : (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩ =
      v.under (𝓞 ℚ) := HeightOneSpectrum.ext h.over
  have hq : (primesEquiv (v.under (𝓞 ℚ)) : ℕ) = p := by
    rw [← he]
    exact congrArg Subtype.val
      ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, Fact.out⟩)
  subst p
  exact v.finitePadicExtension

attribute [local instance] finitePadicExtensionOfLiesOver

/-- The embedding of $`\mathbb{Q}_p` in $`K_v` is induced by extension of completions. -/
theorem algebraMap_finitePadicExtensionOfLiesOver :
    algebraMap ℚ_[p] (v.adicCompletion K) = ((vₚ).adicCompletionExtension ℚ K v).comp
      (RingEquiv.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩)).toRingHom := by
  apply RingHom.ext_padic_of_continuous
  · exact continuous_algebraMap ℚ_[p] _
  · exact (continuous_adicCompletionExtension ℚ K _ v).comp
      (map_continuous (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩))

/-- The dimension of $`K_v` over $`\mathbb{Q}_p` agrees with its dimension over the completion
of $`\mathbb{Q}` at $`(p)`. -/
theorem finrank_padic_eq_finrank_adicCompletion :
    Module.finrank ℚ_[p] (v.adicCompletion K) =
      Module.finrank ((vₚ).adicCompletion ℚ) (v.adicCompletion K) := by
  let e := RingEquiv.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩)
  refine Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) ?_
  rw [algebraMap_adicCompletionExtensionAlgebra]
  exact (v.algebraMap_finitePadicExtensionOfLiesOver p).symm

end IsDedekindDomain.HeightOneSpectrum
