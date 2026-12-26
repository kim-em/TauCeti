/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Smooth.AdicCompletion
public import TauCeti.RingTheory.Unramified.AdicCompletion
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps from the adic completion of a formally étale algebra

Let $`I` be a finitely generated ideal of $`R`, let $`A` be a formally étale $`R`-algebra and
{forward_lean}`Â` its completion at $`I A`. For an $`R`-algebra $`S` complete and separated for
$`I S`, reduction modulo $`I S` identifies $`R`-algebra maps {forward_lean}`Â → S` with $`R`-algebra
maps $`A \to S / I S` ({forward}`Algebra.FormallyEtale.adicCompletionHomEquiv`). Such maps exist by
formal smoothness ({name}`Algebra.FormallySmooth.exists_adicCompletion_lift`) and are unique by
formal unramifiedness ({name}`Algebra.FormallyUnramified.adicCompletion_algHom_ext`).

Unlike $`A`, the completion {forward_lean}`Â` is therefore determined by the reduction of $`A`
modulo $`I`. For instance, the étale $`\mathbb{Z}[t]`-algebras $`\mathbb{Z}[t]` and
$`\mathbb{Z}[t, 1 / (1 - t)]` have isomorphic reductions modulo $`t` but are not isomorphic as
$`\mathbb{Z}[t]`-algebras, while both of their $`t`-adic completions are $`\mathbb{Z}[[t]]`.

## Main definitions

* {forward}`Algebra.FormallyEtale.adicCompletionHomEquiv`: maps from the completion of a formally
  étale algebra into a complete algebra are its maps into the reduction of that algebra.

## References

* F. Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782, Theorem 2.9 and its
  proof, for completed étale lifts along a principal ideal.
-/

public section

namespace Algebra.FormallyEtale

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]
  [FormallyEtale R A] (I : Ideal R)

/-- For a finitely generated ideal {lean}`I` of {lean}`R`, a formally étale {lean}`R`-algebra
{lean}`A` and an {lean}`R`-algebra {lean}`S` complete and separated for $`I S`, reduction modulo
$`I S` identifies {lean}`R`-algebra maps from the {lean}`I`-adic completion of {lean}`A` to
{lean}`S` with {lean}`R`-algebra maps $`A \to S / I S`. -/
noncomputable def adicCompletionHomEquiv (hI : I.FG) [IsAdicComplete (I.map (algebraMap R S)) S] :
    (AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S) ≃
      (A →ₐ[R] S ⧸ I.map (algebraMap R S)) :=
  Equiv.ofBijective (fun h ↦ (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)))
    ⟨fun _ _ h ↦ FormallyUnramified.adicCompletion_algHom_ext I hI fun x ↦ congr($h x),
      FormallySmooth.exists_adicCompletion_lift I⟩

/-- The bijection {name}`adicCompletionHomEquiv` restricts a map to {lean}`A` and reduces it modulo
$`I S`. -/
@[simp]
theorem adicCompletionHomEquiv_apply (hI : I.FG) [IsAdicComplete (I.map (algebraMap R S)) S]
    (h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S) :
    adicCompletionHomEquiv I hI h =
      (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)) :=
  (rfl)

/-- The map out of the completion corresponding to {lean}`(g : A →ₐ[R] S ⧸ I.map (algebraMap R S))`
reduces to {lean}`g` on {lean}`A`. -/
@[simp]
theorem mk_adicCompletionHomEquiv_symm_apply (hI : I.FG)
    [IsAdicComplete (I.map (algebraMap R S)) S] (g : A →ₐ[R] S ⧸ I.map (algebraMap R S)) (x : A) :
    Ideal.Quotient.mk _ ((adicCompletionHomEquiv I hI).symm g
      (algebraMap A (AdicCompletion (I.map (algebraMap R A)) A) x)) = g x :=
  congr($((adicCompletionHomEquiv I hI).apply_symm_apply g) x)

end Algebra.FormallyEtale
