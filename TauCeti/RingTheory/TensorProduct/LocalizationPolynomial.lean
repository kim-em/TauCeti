/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option doc.verso true

/-!
# Unique factorization after localizing a polynomial base change

Localizing the coefficients of a base change of a principal open of the affine line gives a UFD
if the localized coefficient ring is a UFD and the localizing polynomial stays nonzero there.
-/

public section

open Polynomial TensorProduct

namespace Algebra.TensorProduct

/-- Let {lean}`Aₘ` be a UFD localization of {lean}`A` at {lean}`M` and {lean}`B` a model of
$`A \otimes_{k} k[X][1/f]`. If {lean}`f` stays nonzero over {lean}`Aₘ`, then inverting the image of
{lean}`M` in {lean}`B` gives a UFD. This localization is isomorphic to $`A_m \otimes_{k} k[X][1/f]`.
-/
theorem isDomain_and_uniqueFactorizationMonoid_localization
    {k A Aₘ B P : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing Aₘ] [Algebra A Aₘ] [Algebra k Aₘ] [IsScalarTower k A Aₘ]
    (M : Submonoid A) [IsLocalization M Aₘ] [IsDomain Aₘ] [UniqueFactorizationMonoid Aₘ]
    [CommRing B] [Algebra A B] {f : k[X]}
    [CommRing P] [Algebra k P] [Algebra k[X] P] [IsScalarTower k k[X] P]
    [IsLocalization.Away f P] (hf : f.map (algebraMap k Aₘ) ≠ 0) (e : A ⊗[k] P ≃ₐ[A] B) :
    IsDomain (Localization (algebraMapSubmonoid B M)) ∧
      UniqueFactorizationMonoid (Localization (algebraMapSubmonoid B M)) := by
  let coeffChange : Localization (algebraMapSubmonoid B M) ≃+* Aₘ ⊗[k] P :=
    (IsLocalization.algEquiv (algebraMapSubmonoid B M) _ (B ⊗[A] Aₘ)).toRingEquiv.trans
      ((Algebra.TensorProduct.comm A B Aₘ).toRingEquiv.trans
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : Aₘ ≃ₐ[A] Aₘ) e.symm).toRingEquiv.trans
          (Algebra.TensorProduct.cancelBaseChange k A Aₘ Aₘ P).toRingEquiv))
  let p := polyEquivTensor k Aₘ
  have : IsDomain (Aₘ ⊗[k] k[X]) := p.toMulEquiv.symm.isDomain _
  have : UniqueFactorizationMonoid (Aₘ ⊗[k] k[X]) :=
    p.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hd : (1 : Aₘ) ⊗ₜ[k] f ≠ 0 := by
    intro h
    apply hf
    simpa [p] using congrArg p.symm h
  have : IsDomain (Localization.Away ((1 : Aₘ) ⊗ₜ[k] f)) :=
    IsLocalization.Away.isDomain _ hd
  let away := IsLocalization.Away.tensorProductEquivTMulRight k Aₘ f P
  let localization := coeffChange.trans away.toRingEquiv
  exact ⟨localization.toMulEquiv.isDomain _,
    localization.toMulEquiv.symm.uniqueFactorizationMonoid inferInstance⟩

end Algebra.TensorProduct
