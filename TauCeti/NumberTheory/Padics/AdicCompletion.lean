/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Completions of a number field of local degree one over $`\mathbb{Q}_p`

Let $`L` be a number field and $`w` a finite place of $`L` over the prime $`p`. If the local degree
$`[L_w : \mathbb{Q}_p]` is $`1`, then $`L_w` is isomorphic to $`\mathbb{Q}_p` as a topological
$`\mathbb{Q}`-algebra.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionEquivPadic`: when
  $`[L_w : \mathbb{Q}_p] = 1`, the continuous $`\mathbb{Q}`-algebra isomorphism from $`L_w` to
  $`\mathbb{Q}_p`. It inverts the completion map from the $`p`-adic completion of $`\mathbb{Q}` to
  $`L_w` and then applies the inverse of Mathlib's {name}`Padic.adicCompletionEquiv`.
* {forward}`Padic.adicCompletionEquiv_mem_adicCompletionIntegers_iff`: Mathlib's
  {name}`Padic.adicCompletionEquiv` sends $`x \in \mathbb{Q}_p` into the integers of the completion
  of $`\mathbb{Q}` at $`p` exactly when $`\|x\| \le 1`.
-/

public section

noncomputable section

open NumberField
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {L : Type*} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

/-- *Completions of local degree one over $`\mathbb{Q}_p` are $`\mathbb{Q}_p`.* If {lean}`w` is a
finite place of the number field {lean}`L` over the prime {lean}`p` and the local degree
$`[L_w : \mathbb{Q}_p]` is $`1`, then $`L_w` is isomorphic to $`\mathbb{Q}_p` as a topological
$`\mathbb{Q}`-algebra. The isomorphism inverts the completion map from the {lean}`p`-adic completion
of $`\mathbb{Q}` to $`L_w` ({name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtensionEquiv`)
and then applies the inverse of Mathlib's {name}`Padic.adicCompletionEquiv`;
{forward}`adicCompletionEquivPadic_symm_apply` and
{forward}`adicCompletionEquivPadic_adicCompletionExtension` record how it acts. -/
noncomputable def adicCompletionEquivPadic (p : ℕ) [Fact p.Prime]
    [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (h : Module.finrank
      (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ)
      (w.adicCompletion L) = 1) :
    w.adicCompletion L ≃A[ℚ] ℚ_[p] :=
  -- `adicCompletionExtensionEquiv` is linear over the `p`-adic completion of `ℚ`, and the
  -- `ℚ`-algebra structure on that completion in `Padic.adicCompletionEquiv` is not reducibly
  -- `DivisionRing.toRatAlgebra`, so the two are composed as ring isomorphisms.
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩
  let f := adicCompletionExtensionEquiv v w h
  let φ := Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩
  { (f.symm.toAlgEquiv.toRingEquiv.trans
      (φ : ℚ_[p] ≃+* v.adicCompletion ℚ).symm).toRatAlgEquiv with
    continuous_toFun := (HomeomorphClass.inv_continuous φ).comp f.symm.continuous
    continuous_invFun := f.continuous.comp (map_continuous φ) }

/-- The inverse of {name}`adicCompletionEquivPadic` is Mathlib's {name}`Padic.adicCompletionEquiv`
followed by the completion map from the {lean}`p`-adic completion of $`\mathbb{Q}` to $`L_w`. -/
@[simp]
theorem adicCompletionEquivPadic_symm_apply (p : ℕ) [Fact p.Prime]
    [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (h : Module.finrank
      (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ)
      (w.adicCompletion L) = 1) (x : ℚ_[p]) :
    (adicCompletionEquivPadic w p h).symm x = adicCompletionExtension ℚ L
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩) w
      (Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩ x) := by
  let f := adicCompletionExtensionEquiv _ w h
  let φ : ℚ_[p] ≃+*
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ :=
    Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩
  rw [ContinuousAlgEquiv.symm_apply_eq, ← coe_adicCompletionExtensionEquiv _ w h]
  -- By definition, `adicCompletionEquivPadic` applies `f.symm` and then `φ.symm`, which cancel
  -- `φ` and `f`.
  exact (φ.symm_apply_apply x).symm.trans (congr_arg φ.symm (f.symm_apply_apply (φ x)).symm)

/-- {name}`adicCompletionEquivPadic` sends the image in $`L_w` of $`x \in \mathbb{Q}_p` under the
completion map back to {lean}`x`. -/
@[simp]
theorem adicCompletionEquivPadic_adicCompletionExtension (p : ℕ) [Fact p.Prime]
    [w.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]
    (h : Module.finrank
      (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).adicCompletion ℚ)
      (w.adicCompletion L) = 1) (x : ℚ_[p]) :
    adicCompletionEquivPadic w p h (adicCompletionExtension ℚ L
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩) w
      (Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩ x)) = x := by
  rw [← adicCompletionEquivPadic_symm_apply w p h, ContinuousAlgEquiv.apply_symm_apply]

end IsDedekindDomain.HeightOneSpectrum

namespace Padic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ]

/-- Mathlib's {name}`Padic.adicCompletionEquiv` matches the integers: it sends $`x \in \mathbb{Q}_p`
into the integers of the completion of $`\mathbb{Q}` at {lean}`p` exactly when
$`x \in \mathbb{Z}_p`, that is, $`\|x\| \le 1`. -/
theorem adicCompletionEquiv_mem_adicCompletionIntegers_iff {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} :
    adicCompletionEquiv R ⟨p, Fact.out⟩ x ∈
        ((Rat.HeightOneSpectrum.primesEquiv (R := R)).symm ⟨p, Fact.out⟩).adicCompletionIntegers ℚ ↔
      ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ((PadicInt.adicCompletionIntegersEquiv R ⟨p, Fact.out⟩).symm ⟨_, h⟩).norm_le_one
    rw [PadicInt.norm_def] at this
    simpa [PadicInt.coe_adicCompletionIntegersEquiv_symm_apply R ⟨p, Fact.out⟩ ⟨_, h⟩] using this
  · exact PadicInt.coe_adicCompletionIntegersEquiv_apply R ⟨p, Fact.out⟩ ⟨x, h⟩ ▸
      ((PadicInt.adicCompletionIntegersEquiv R ⟨p, Fact.out⟩) ⟨x, h⟩).property

end Padic
