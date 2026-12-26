/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TotallySplit
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Etale.Torsor.Descent
public import TauCeti.RingTheory.Unramified.Frame
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# The frame algebra of a finite étale algebra is a splitting torsor

Let $`S` be an $`R`-algebra which becomes split of rank $`|\iota|` after a faithfully flat extension
$`R \to T`, that is a $`T`-algebra isomorphism from $`T \otimes_R S` to $`\iota \to T`. Then the
frame algebra $`F` ({name}`TauCeti.Algebra.FrameAlgebra` of $`R`, $`S` and $`\iota`) of
$`\iota`-tuples of pairwise distinct points of $`\operatorname{Spec} S` is a finite étale
{forward_lean}`Equiv.Perm ι`-torsor over $`R`
({forward}`TauCeti.Algebra.FrameAlgebra.isFiniteEtaleTorsor_of_algEquiv_pi`), and the universal
frame, an $`F`-algebra homomorphism $`F \otimes_R S \to (\iota \to F)`, is an isomorphism
({name}`TauCeti.Algebra.FrameAlgebra.universalFrameEquivOfAlgEquivPi`), so $`S` becomes finite split
after base change to $`F`
({forward}`TauCeti.Algebra.FrameAlgebra.isFiniteSplit_tensorProduct_of_algEquiv_pi`).

Indeed, forming frame algebras commutes with base change
({name}`TauCeti.Algebra.FrameAlgebra.baseChangeEquiv`), so $`T \otimes_R F`, with $`F` the frame
algebra {name}`TauCeti.Algebra.FrameAlgebra` of $`R`, $`S` and $`\iota` is the frame algebra of the
split algebra $`\iota \to T`, which is the trivial torsor {forward_lean}`Equiv.Perm ι → T`
({name}`TauCeti.Algebra.FrameAlgebra.permEquiv`) and has a bijective universal frame
({name}`TauCeti.Algebra.FrameAlgebra.bijective_universalFrame_pi`); both being a torsor
({name}`TauCeti.Algebra.IsFiniteEtaleTorsor.of_baseChange_algEquiv_pi`) and bijectivity of the
universal frame ({name}`TauCeti.Algebra.FrameAlgebra.bijective_universalFrame_baseChange_iff`)
descend along faithfully flat extensions.

Every finite étale algebra $`S` (in any universe) of constant rank $`\operatorname{card}(\iota)` is
split as a $`T`-algebra isomorphism from $`T \otimes_R S` to $`\iota \to T` by a faithfully flat
finite étale extension ({name}`TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi`, built from
Mathlib's {name}`Algebra.IsFiniteSplit.exists_tensorProduct_of_etale`), so its frame algebra is a
finite étale {forward_lean}`Equiv.Perm ι`-torsor of constant rank $`(|\iota|)!`
({forward}`TauCeti.Algebra.FrameAlgebra.isFiniteEtaleTorsor`,
{forward}`TauCeti.Algebra.FrameAlgebra.rankAtStalk_eq_factorial`) that splits $`S` via its universal
frame ({forward}`TauCeti.Algebra.FrameAlgebra.universalFrameEquiv`,
{forward}`TauCeti.Algebra.FrameAlgebra.isFiniteSplit_tensorProduct`). It is the ring-theoretic
Galois closure of $`S`: for a finite separable field extension $`L / K` of degree $`n` with Galois
closure $`M`, it is a product of copies of $`M` of total $`K`-dimension $`n!`.

## Main definitions

* {forward}`TauCeti.Algebra.FrameAlgebra.universalFrameEquiv`: the universal frame, an
  $`F`-algebra isomorphism $`F \otimes_R S \simeq_{F\text{-alg}} (\iota \to F)` with $`F` the
  frame algebra {name}`TauCeti.Algebra.FrameAlgebra` of $`R`, $`S` and $`\iota`, for a finite étale
  $`R`-algebra $`S` of constant rank $`\operatorname{card}(\iota)`.

## Main results

* {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteEtaleTorsor_of_algEquiv_pi`: the frame algebra of
  an algebra split by a faithfully flat extension is a finite étale
  {forward_lean}`Equiv.Perm ι`-torsor.
* {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteSplit_tensorProduct_of_algEquiv_pi`: an algebra
  split by a faithfully flat extension becomes finite split over its frame algebra.
* {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteEtaleTorsor`: the frame algebra of a finite étale
  algebra of constant rank $`\operatorname{card}(\iota)` is a finite étale
  {forward_lean}`Equiv.Perm ι`-torsor.
* {forward}`TauCeti.Algebra.FrameAlgebra.bijective_universalFrame`: the universal frame of a finite
  étale algebra of constant rank $`\operatorname{card}(\iota)` is bijective.
* {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteSplit_tensorProduct`,
  {forward}`TauCeti.Algebra.FrameAlgebra.isTotallySplit_tensorProduct`: a finite étale algebra of
  constant rank $`\operatorname{card}(\iota)` becomes split after base change to its frame algebra.
* {forward}`TauCeti.Algebra.FrameAlgebra.singleAlgHom_injective_of_etale`: over a nonzero ring, the
  $`|\iota|` canonical sections $`R`-algebra homomorphisms from $`S` to the frame algebra
  {name}`TauCeti.Algebra.FrameAlgebra` of $`R`, $`S` and $`\iota` are pairwise distinct.
* {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteEtaleTorsor_of_finrank_eq`,
  {forward}`TauCeti.Algebra.FrameAlgebra.isFiniteSplit_tensorProduct_of_finrank_eq`,
  {forward}`TauCeti.Algebra.FrameAlgebra.finrank_eq_factorial`: specializations over a field.

## References

* [Stacks Project, Tag 0BN2](https://stacks.math.columbia.edu/tag/0BN2), for the Galois closure
  of a connected object of a Galois category.
* H. W. Lenstra, _Galois theory for schemes_, Proposition 5.10, for the splitting cover.
* P. Scholze, _Étale cohomology of diamonds_, proof of Lemma 15.3.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti.Algebra

namespace FrameAlgebra

section LocallySplit

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  [Algebra.FormallyUnramified R S] {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction in
/-- *The frame algebra of a locally split algebra is a torsor.* If {lean}`S` becomes isomorphic to
the split algebra $`\iota \to T` after a faithfully flat extension $`R \to T`, then the frame
algebra of {lean}`ι`-tuples of pairwise distinct points of $`\operatorname{Spec} S` is a finite
étale {lean}`Equiv.Perm ι`-torsor over {lean}`R`. -/
theorem isFiniteEtaleTorsor_of_algEquiv_pi (T : Type*) [CommRing T] [Algebra R T]
    [Module.FaithfullyFlat R T] (e : T ⊗[R] S ≃ₐ[T] (ι → T)) :
    IsFiniteEtaleTorsor (Equiv.Perm ι) R (FrameAlgebra R S ι) :=
  IsFiniteEtaleTorsor.of_baseChange_algEquiv_pi T
    (((baseChangeEquiv R S T ι).trans (congr ι e)).trans (permEquiv T ι)) fun σ x τ ↦ by
      have hσ : MulSemiringAction.toAlgHom R (FrameAlgebra R S ι) σ =
          (permAlgEquiv R S ι σ).toAlgHom :=
        AlgHom.ext (smul_def σ)
      simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.rightMulSemiringAction_smul_def, hσ,
        baseChangeEquiv_map_permAlgEquiv, congr_smul, permEquiv_smul]

/-- *A locally split algebra is finite split over its frame algebra.* If {lean}`S` becomes
isomorphic to $`\iota \to T` after a faithfully flat extension $`R \to T`, then
{lean}`FrameAlgebra R S ι ⊗[R] S` is finite split over {lean}`FrameAlgebra R S ι` via the universal
frame. -/
theorem isFiniteSplit_tensorProduct_of_algEquiv_pi (T : Type*) [CommRing T] [Algebra R T]
    [Module.FaithfullyFlat R T] (e : T ⊗[R] S ≃ₐ[T] (ι → T)) :
    Algebra.IsFiniteSplit (FrameAlgebra R S ι) (FrameAlgebra R S ι ⊗[R] S) :=
  .of_algEquiv (universalFrameEquivOfAlgEquivPi T e).symm

end LocallySplit

section ConstantRank

/-- *The frame algebra is a torsor.* For a finite étale {lean}`R`-algebra {lean}`S` of constant rank
{lean}`Fintype.card ι`, the frame algebra of {lean}`ι`-tuples of pairwise distinct points of
{lean}`S` is a finite étale {forward_lean}`Equiv.Perm ι`-torsor over {lean}`R`. -/
theorem isFiniteEtaleTorsor {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    IsFiniteEtaleTorsor (Equiv.Perm ι) R (FrameAlgebra R S ι) := by
  obtain ⟨T, _, _, _, _, _, ⟨f⟩⟩ :=
    exists_faithfullyFlat_etale_algEquiv_pi (ι := ι) (by rwa [Nat.card_eq_fintype_card])
  exact isFiniteEtaleTorsor_of_algEquiv_pi T f

/-- The frame algebra of a finite étale {lean}`R`-algebra {lean}`S` of constant rank
{lean}`Fintype.card ι` has stalk rank {lean}`(Fintype.card ι).factorial` at every prime of
{lean}`R`. -/
theorem rankAtStalk_eq_factorial {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (FrameAlgebra R S ι) p = (Fintype.card ι).factorial := by
  have := isFiniteEtaleTorsor h
  rw [IsFiniteEtaleTorsor.rankAtStalk_eq_card (G := Equiv.Perm ι), Nat.card_eq_fintype_card,
    Fintype.card_perm]

/-- *The universal frame of a finite étale algebra of constant rank is bijective.* For a finite
étale {lean}`R`-algebra {lean}`S` of constant rank {lean}`Fintype.card ι`, the universal frame
{lean}`FrameAlgebra R S ι ⊗[R] S →ₐ[FrameAlgebra R S ι] (ι → FrameAlgebra R S ι)` is bijective. -/
theorem bijective_universalFrame {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    Function.Bijective (universalFrame R S ι) := by
  obtain ⟨T, _, _, _, _, _, ⟨f⟩⟩ :=
    exists_faithfullyFlat_etale_algEquiv_pi (ι := ι) (by rwa [Nat.card_eq_fintype_card])
  exact bijective_universalFrame_of_algEquiv_pi T f

/-- *The universal frame isomorphism.* For a finite étale {lean}`R`-algebra {lean}`S` of constant
rank {lean}`Fintype.card ι`, the universal frame gives a canonical
{lean}`FrameAlgebra R S ι`-algebra isomorphism
{lean}`FrameAlgebra R S ι ⊗[R] S ≃ₐ[FrameAlgebra R S ι] (ι → FrameAlgebra R S ι)`. -/
noncomputable def universalFrameEquiv {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    FrameAlgebra R S ι ⊗[R] S ≃ₐ[FrameAlgebra R S ι] (ι → FrameAlgebra R S ι) :=
  AlgEquiv.ofBijective _ (bijective_universalFrame h)

/-- The underlying map of {name}`TauCeti.Algebra.FrameAlgebra.universalFrameEquiv` is
{name}`TauCeti.Algebra.FrameAlgebra.universalFrame`. -/
theorem coe_universalFrameEquiv {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    ⇑(universalFrameEquiv h) = universalFrame R S ι := (rfl)

/-- {name}`TauCeti.Algebra.FrameAlgebra.universalFrameEquiv` sends $`p \otimes s` to
{lean}`fun i ↦ p * singleAlgHom R S i s`. -/
@[simp]
theorem universalFrameEquiv_tmul {R : Type u} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) (p : FrameAlgebra R S ι) (s : S)
    (i : ι) :
    universalFrameEquiv h (p ⊗ₜ s) i = p * singleAlgHom R S i s :=
  universalFrame_tmul p s i

/-- *A finite étale algebra of constant rank splits over its frame algebra.* For a finite étale
{lean}`R`-algebra {lean}`S` of constant rank {lean}`Fintype.card ι`, the base change
{lean}`FrameAlgebra R S ι ⊗[R] S` is finite split over {lean}`FrameAlgebra R S ι`. -/
theorem isFiniteSplit_tensorProduct {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    Algebra.IsFiniteSplit (FrameAlgebra R S ι) (FrameAlgebra R S ι ⊗[R] S) :=
  .of_algEquiv (universalFrameEquiv h).symm

/-- A finite étale {lean}`R`-algebra {lean}`S` of constant rank {lean}`Fintype.card ι` becomes
totally split ({name}`TauCeti.Algebra.IsTotallySplit`) after base change to
{lean}`FrameAlgebra R S ι`. -/
theorem isTotallySplit_tensorProduct {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    IsTotallySplit (FrameAlgebra R S ι) (FrameAlgebra R S ι ⊗[R] S) :=
  have := isFiniteSplit_tensorProduct h
  .of_isFiniteSplit

/-- Over a nontrivial ring {lean}`R`, the $`|\iota|` canonical sections
{lean}`S →ₐ[R] FrameAlgebra R S ι` of a finite étale algebra {lean}`S` of constant rank
{lean}`Fintype.card ι` are pairwise distinct. -/
theorem singleAlgHom_injective_of_etale {R : Type u} {S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : Module.rankAtStalk (R := R) S = Fintype.card ι) :
    Function.Injective (singleAlgHom R S : ι → (S →ₐ[R] FrameAlgebra R S ι)) := by
  have := (isFiniteEtaleTorsor h).faithfullyFlat
  have : Nontrivial (FrameAlgebra R S ι) :=
    (FaithfulSMul.algebraMap_injective R (FrameAlgebra R S ι)).nontrivial
  exact singleAlgHom_injective

end ConstantRank

section Field

variable {K : Type u} {S : Type*} [Field K] [CommRing S] [Algebra K S] [Algebra.Etale K S]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a field {lean}`K`, the frame algebra of an étale {lean}`K`-algebra {lean}`S` of
{lean}`K`-dimension {lean}`Fintype.card ι` is a finite étale {lean}`Equiv.Perm ι`-torsor over
{lean}`K`. -/
theorem isFiniteEtaleTorsor_of_finrank_eq (h : Module.finrank K S = Fintype.card ι) :
    IsFiniteEtaleTorsor (Equiv.Perm ι) K (FrameAlgebra K S ι) := by
  have := Algebra.FormallyUnramified.finite_of_free (R := K) (S := S)
  exact isFiniteEtaleTorsor (by rw [Module.rankAtStalk_eq_finrank_of_free, h])

/-- Over a field {lean}`K`, the universal frame of an étale {lean}`K`-algebra {lean}`S` of
{lean}`K`-dimension {lean}`Fintype.card ι` is a {lean}`FrameAlgebra K S ι`-algebra isomorphism. -/
noncomputable def universalFrameEquivOfFinrankEq (h : Module.finrank K S = Fintype.card ι) :
    FrameAlgebra K S ι ⊗[K] S ≃ₐ[FrameAlgebra K S ι] (ι → FrameAlgebra K S ι) :=
  haveI := Algebra.FormallyUnramified.finite_of_free (R := K) (S := S)
  universalFrameEquiv (by rw [Module.rankAtStalk_eq_finrank_of_free, h])

/-- The underlying map of {name}`TauCeti.Algebra.FrameAlgebra.universalFrameEquivOfFinrankEq` is
{name}`TauCeti.Algebra.FrameAlgebra.universalFrame`. -/
theorem coe_universalFrameEquivOfFinrankEq (h : Module.finrank K S = Fintype.card ι) :
    ⇑(universalFrameEquivOfFinrankEq h) = universalFrame K S ι := (rfl)

/-- {name}`TauCeti.Algebra.FrameAlgebra.universalFrameEquivOfFinrankEq` sends $`p \otimes s` to
{lean}`fun i ↦ p * singleAlgHom K S i s`. -/
@[simp]
theorem universalFrameEquivOfFinrankEq_tmul (h : Module.finrank K S = Fintype.card ι)
    (p : FrameAlgebra K S ι) (s : S) (i : ι) :
    universalFrameEquivOfFinrankEq h (p ⊗ₜ s) i = p * singleAlgHom K S i s :=
  universalFrame_tmul p s i

/-- Over a field {lean}`K`, an étale {lean}`K`-algebra {lean}`S` of {lean}`K`-dimension
{lean}`Fintype.card ι` becomes finite split after base change to {lean}`FrameAlgebra K S ι`. -/
theorem isFiniteSplit_tensorProduct_of_finrank_eq (h : Module.finrank K S = Fintype.card ι) :
    Algebra.IsFiniteSplit (FrameAlgebra K S ι) (FrameAlgebra K S ι ⊗[K] S) :=
  .of_algEquiv (universalFrameEquivOfFinrankEq h).symm

/-- Over a field {lean}`K`, the frame algebra of an étale {lean}`K`-algebra {lean}`S` of
{lean}`K`-dimension {lean}`Fintype.card ι` has {lean}`K`-dimension
{lean}`(Fintype.card ι).factorial`. -/
theorem finrank_eq_factorial (h : Module.finrank K S = Fintype.card ι) :
    Module.finrank K (FrameAlgebra K S ι) = (Fintype.card ι).factorial := by
  have := Algebra.FormallyUnramified.finite_of_free (R := K) (S := S)
  exact TauCeti.Module.finrank_eq_of_rankAtStalk_eq (funext (rankAtStalk_eq_factorial
    (by rw [Module.rankAtStalk_eq_finrank_of_free, h])))

end Field

end FrameAlgebra

end TauCeti.Algebra
