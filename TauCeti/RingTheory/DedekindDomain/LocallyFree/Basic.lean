/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally free lattices over an order

Let $`A` be a Dedekind domain with fraction field $`K`, and for a height-one prime $`v` of $`A` let
$`\mathcal{O}_v` equal to {name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers` of $`K`
and $`v` be the ring of integers of the completion $`K_v`. Let $`\Lambda` be an $`A`-algebra,
possibly noncommutative, for instance an $`A`-order in a finite-dimensional $`K`-algebra. A left
$`\Lambda`-module $`M` is a _locally free $`\Lambda`-lattice of rank $`n`_ if it is finitely
generated over $`A` and, for every $`v`, the completion $`\mathcal{O}_v \otimes_{A} M` is isomorphic
to $`\mathcal{O}_v \otimes_{A} \Lambda^n` as a module over $`\mathcal{O}_v \otimes_{A} \Lambda`.
Here $`\mathcal{O}_v \otimes_{A} M` carries the module structure
{name}`TauCeti.CentralBaseChange.module`,
$`(s \otimes l) \cdot (s' \otimes m) = (s \cdot s') \otimes (l \cdot m)`; an
$`\mathcal{O}_v \otimes_{A} \Lambda`-linear map between such modules is the same as an
$`\mathcal{O}_v`-linear map commuting with the action of every element of $`\Lambda`.

Locally free lattices are the objects whose classes make up the locally free class group of an
order. Free lattices are locally free, and the notion is invariant under isomorphism and additive in
direct sums. If $`A` is not a field, the rank satisfies
$`\dim_K (K \otimes_{A} M) = n \cdot \dim_K (K \otimes_{A} \Lambda)`, so it is determined by $`M`
when $`K \otimes_{A} \Lambda \ne 0`, and a locally free lattice of rank zero vanishes. If moreover
$`\Lambda` is finite over $`A`, a locally free lattice is a finitely generated projective
$`\Lambda`-module: its completions are free, and projectivity of a finitely presented module
descends from the completions. Over a field there are no height-one primes, so the completion
condition is vacuous there.

For the monoid algebra $`\Lambda = A[G]`, local freeness of rank one says that every completion has
a normal basis: an $`\mathcal{O}_v`-basis indexed by $`G` whose elements are the translates
$`g \cdot b_1` of one element. Over $`\Lambda = A`, a nonzero ideal of $`A` is locally free of rank
one, since its completions are nonzero ideals of the discrete valuation rings $`\mathcal{O}_v`; a
nonprincipal ideal is not free
({name (scope := "TauCeti.RingTheory.Ideal.IsPrincipal")}`Ideal.isPrincipal_of_free`), so local
freeness does not imply freeness.

## Main definitions

* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank` applied to A, K, Λ, M and n: $`M` is a locally
  free $`\Lambda`-lattice of rank $`n`.

## Main results

* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.of_free`: $`\Lambda^n` is locally free of rank
  $`n`.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.self`: $`\Lambda` is locally free of rank one
  over itself.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.of_linearEquiv`: local freeness is invariant
  under $`\Lambda`-linear isomorphisms.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.prod`: ranks add in binary products.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.finrank`: if $`A` is not a field,
  $`\dim_K (K \otimes_{A} M) = n \cdot \dim_K (K \otimes_{A} \Lambda)`.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.subsingleton`: if $`A` is not a field, a locally
  free lattice of rank zero is zero.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.finitePresentation`: if $`\Lambda` is finite
  over $`A`, a locally free lattice is finitely presented over $`\Lambda`.
* {forward}`TauCeti.LocallyFree.IsLocallyFreeOfRank.projective`: if $`A` is not a field and
  $`\Lambda` is finite over $`A`, a locally free lattice is projective over $`\Lambda`.
* {forward}`TauCeti.LocallyFree.isLocallyFreeOfRank_one_groupRing_iff`: over $`A[G]`, local freeness
  of rank one is the existence of a normal basis of every completion.
* {forward}`TauCeti.LocallyFree.isLocallyFreeOfRank_one_of_ne_bot`: a nonzero ideal of $`A` is
  locally free of rank one over $`A`.

## References

* H. Johnston, _Notes on Galois modules_, Definition 10.2 and Example 10.6.
* J. Voight, _Quaternion algebras_, Graduate Texts in Mathematics 288, Springer, 2021, 20.2.8,
  where local freeness is defined with the localizations instead of the completions, and 20.2.6,
  where locally free lattices are shown to be projective.
-/

public section

open IsDedekindDomain Module TensorProduct

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace TauCeti.LocallyFree

variable (A : Type*) [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K] (Λ : Type*) [Ring Λ] [Algebra A Λ]
  (M : Type*) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

/-- A left {lean}`Λ`-module {lean}`M` is a _locally free {lean}`Λ`-lattice of rank {lean}`n`_ if it
is finitely generated over {lean}`A` and, for every height-one prime $`v` of {lean}`A`, the
completion $`\mathcal{O}_v \otimes_{A} M` is isomorphic to $`\mathcal{O}_v \otimes_{A} \Lambda^n` as
a module over $`\mathcal{O}_v \otimes_{A} \Lambda`, where $`\mathcal{O}_v` equal to
{name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers` of $`K` and $`v`. The
$`\mathcal{O}_v \otimes_{A} \Lambda`-module structures are {name}`TauCeti.CentralBaseChange.module`.
-/
structure IsLocallyFreeOfRank (n : ℕ) : Prop where
  /-- A locally free lattice is finitely generated over {lean}`A`. -/
  finite : Module.Finite A M
  /-- Every completion $`\mathcal{O}_v \otimes_{A} M` is isomorphic to
  $`\mathcal{O}_v \otimes_{A} \Lambda^n` as an $`\mathcal{O}_v \otimes_{A} \Lambda`-module. -/
  nonempty_linearEquiv (v : HeightOneSpectrum A) :
    Nonempty (v.adicCompletionIntegers K ⊗[A] M ≃ₗ[v.adicCompletionIntegers K ⊗[A] Λ]
      v.adicCompletionIntegers K ⊗[A] (Fin n → Λ))

variable {A K Λ M}

namespace IsLocallyFreeOfRank

variable (A K) in
/-- The free module $`\Lambda^n` is locally free of rank {lean}`n`. -/
theorem of_free [Module.Finite A Λ] (n : ℕ) : IsLocallyFreeOfRank A K Λ (Fin n → Λ) n :=
  ⟨inferInstance, fun _ ↦ ⟨.refl _ _⟩⟩

variable {N : Type*} [AddCommGroup N] [Module A N] [Module Λ N] [IsScalarTower A Λ N] {n m : ℕ}

/-- Local freeness is invariant under {lean}`Λ`-linear isomorphisms. -/
theorem of_linearEquiv (h : IsLocallyFreeOfRank A K Λ M n) (φ : M ≃ₗ[Λ] N) :
    IsLocallyFreeOfRank A K Λ N n where
  finite := have := h.finite; .equiv (φ.restrictScalars A)
  nonempty_linearEquiv v :=
    ⟨(CentralBaseChange.congr _ φ).symm.trans (h.nonempty_linearEquiv v).some⟩

variable (A K Λ) in
/-- {lean}`Λ` is locally free of rank one over itself. -/
theorem self [Module.Finite A Λ] : IsLocallyFreeOfRank A K Λ Λ 1 :=
  (of_free A K 1).of_linearEquiv (LinearEquiv.funUnique (Fin 1) Λ Λ)

/-- The product of locally free lattices of ranks {lean}`n` and {lean}`m` is locally free of rank
$`n + m`. -/
theorem prod (hM : IsLocallyFreeOfRank A K Λ M n) (hN : IsLocallyFreeOfRank A K Λ N m) :
    IsLocallyFreeOfRank A K Λ (M × N) (n + m) where
  finite := have := hM.finite; have := hN.finite; inferInstance
  nonempty_linearEquiv v :=
    -- `Λⁿ × Λᵐ ≃ Λⁿ⁺ᵐ`, splitting `Fin (n + m)` as `Fin n ⊕ Fin m`.
    let φ : ((Fin n → Λ) × (Fin m → Λ)) ≃ₗ[Λ] (Fin (n + m) → Λ) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) Λ Λ).symm.trans
        (LinearEquiv.funCongrLeft Λ Λ finSumFinEquiv.symm)
    ⟨(CentralBaseChange.prodRight A _ Λ M N).trans <|
      ((hM.nonempty_linearEquiv v).some.prodCongr (hN.nonempty_linearEquiv v).some).trans <|
        (CentralBaseChange.prodRight A _ Λ _ _).symm.trans (CentralBaseChange.congr _ φ)⟩

/-- The {lean}`K`-dimension of $`K \otimes_{A} X` is the $`K_v`-dimension of
$`K_v \otimes_{\mathcal{O}_v} (\mathcal{O}_v \otimes_{A} X)`, via
$`K_v \otimes_{\mathcal{O}_v} (\mathcal{O}_v \otimes_{A} X) \simeq K_v \otimes_{A} X \simeq K_v \otimes_{K} (K \otimes_{A} X)`.
-/
private theorem finrank_eq_finrank_adicCompletion (v : HeightOneSpectrum A) (X : Type*)
    [AddCommGroup X] [Module A X] :
    finrank K (K ⊗[A] X) = finrank (v.adicCompletion K)
      (v.adicCompletion K ⊗[v.adicCompletionIntegers K] (v.adicCompletionIntegers K ⊗[A] X)) := by
  rw [← Module.finrank_baseChange (R := v.adicCompletion K) (M' := K ⊗[A] X),
    (AlgebraTensorModule.cancelBaseChange A K (v.adicCompletion K) (v.adicCompletion K)
      X).finrank_eq,
    ← (AlgebraTensorModule.cancelBaseChange A (v.adicCompletionIntegers K) (v.adicCompletion K)
      (v.adicCompletion K) X).finrank_eq]

omit [IsDedekindDomain A] [IsFractionRing A K] in
variable (K Λ) in
/-- $`\dim_K (K \otimes_{A} \Lambda^n) = n \cdot \dim_K (K \otimes_{A} \Lambda)`. The dimensions are
compared as cardinals, since $`K \otimes_{A} \Lambda` need not be finite-dimensional. -/
private theorem finrank_tensor_fun (n : ℕ) :
    finrank K (K ⊗[A] (Fin n → Λ)) = n * finrank K (K ⊗[A] Λ) := by
  rw [(TensorProduct.piRight A K K fun _ : Fin n ↦ Λ).finrank_eq, Module.finrank,
    rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_lift, Cardinal.toNat_natCast,
    Fintype.card_fin, Module.finrank]

/-- If {lean}`A` is not a field, the dimension over the fraction field of a locally free lattice of
rank {lean}`n` is $`\dim_K (K \otimes_{A} M) = n \cdot \dim_K (K \otimes_{A} \Lambda)`, so {lean}`n`
is determined by {lean}`M` when $`K \otimes_{A} \Lambda \ne 0`. -/
theorem finrank (hA : ¬IsField A) (h : IsLocallyFreeOfRank A K Λ M n) :
    finrank K (K ⊗[A] M) = n * finrank K (K ⊗[A] Λ) := by
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal A
  let v : HeightOneSpectrum A := ⟨J, hJ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hJ hA⟩
  let S := v.adicCompletionIntegers K
  -- Compare both sides over `K_v` at one height-one prime `v`.
  let e := ((h.nonempty_linearEquiv v).some.restrictScalars S).baseChange S (v.adicCompletion K) _ _
  rw [finrank_eq_finrank_adicCompletion v, e.finrank_eq, ← finrank_eq_finrank_adicCompletion v,
    finrank_tensor_fun]

/-- If {lean}`A` is not a field, a locally free lattice of rank zero is zero. -/
theorem subsingleton (hA : ¬IsField A) (h : IsLocallyFreeOfRank A K Λ M 0) : Subsingleton M :=
  (subsingleton_iff_forall_subsingleton_adicCompletionIntegers_tensor K M hA).mpr fun v ↦
    (h.nonempty_linearEquiv v).some.toEquiv.subsingleton

/-- If {lean}`Λ` is finite over {lean}`A`, a locally free lattice is finitely presented over
{lean}`Λ`: {lean}`Λ` is left noetherian, being finite over the noetherian ring {lean}`A`, and
{lean}`M` is finitely generated over {lean}`Λ` since it is so over {lean}`A`. -/
theorem finitePresentation [Module.Finite A Λ] (h : IsLocallyFreeOfRank A K Λ M n) :
    Module.FinitePresentation Λ M :=
  have := h.finite
  have := IsNoetherianRing.of_finite A Λ
  have := Module.Finite.of_restrictScalars_finite A Λ M
  Module.finitePresentation_of_finite Λ M

/-- *Locally free lattices are projective.* If {lean}`A` is not a field and {lean}`Λ` is finite over
{lean}`A`, a locally free {lean}`Λ`-lattice is a finitely generated projective {lean}`Λ`-module:
every completion $`\mathcal{O}_v \otimes_{A} M \simeq \mathcal{O}_v \otimes_{A} \Lambda^n` is free
over $`\mathcal{O}_v \otimes_{A} \Lambda`, and projectivity of the finitely presented module
{lean}`M` descends from the completions. Finite generation over {lean}`Λ` is
{name}`finitePresentation`. -/
theorem projective [Module.Finite A Λ] (hA : ¬IsField A) (h : IsLocallyFreeOfRank A K Λ M n) :
    Module.Projective Λ M :=
  have := h.finitePresentation
  have (v : HeightOneSpectrum A) : Module.Projective (v.adicCompletionIntegers K ⊗[A] Λ)
      (v.adicCompletionIntegers K ⊗[A] M) :=
    .of_equiv (h.nonempty_linearEquiv v).some.symm
  projective_of_forall_projective_adicCompletionIntegers K hA

end IsLocallyFreeOfRank

section GroupRing

variable {G : Type*} [Monoid G] [Module (MonoidAlgebra A G) M]
  [IsScalarTower A (MonoidAlgebra A G) M]

variable (A G) in
/-- The basis $`1 \otimes (g)` of $`S \otimes_{A} A[G]^1` over {lean}`S`, indexed by {lean}`G`. -/
private noncomputable def tensorBasis (S : Type*) [CommRing S] [Algebra A S] :
    Basis G S (S ⊗[A] (Fin 1 → MonoidAlgebra A G)) :=
  Algebra.TensorProduct.basis S
    ((MonoidAlgebra.basis G A).map (LinearEquiv.funUnique (Fin 1) A (MonoidAlgebra A G)).symm)

omit [IsDedekindDomain A] in
/-- The basis vector $`1 \otimes (g)` is the translate of $`1 \otimes (1)` by {lean}`g`. -/
private theorem tensorBasis_apply (S : Type*) [CommRing S] [Algebra A S] (g : G) :
    tensorBasis A G S g =
      ((1 : S) ⊗ₜ[A] MonoidAlgebra.single g (1 : A)) • ((1 : S) ⊗ₜ[A] Pi.single 0 1) := by
  rw [CentralBaseChange.tmul_smul_tmul, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [tensorBasis, Algebra.TensorProduct.basis_apply, Basis.map_apply,
    MonoidAlgebra.basis_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i 0]

/-- *Locally free lattices of rank one over a monoid algebra.* A module {lean}`M` over $`A[G]` is
locally free of rank one if and only if it is finitely generated over {lean}`A` and every completion
$`\mathcal{O}_v \otimes_{A} M` has a normal basis: an $`\mathcal{O}_v`-basis $`b` indexed by
{lean}`G` with $`b g = g \cdot b 1`. -/
theorem isLocallyFreeOfRank_one_groupRing_iff :
    IsLocallyFreeOfRank A K (MonoidAlgebra A G) M 1 ↔ Module.Finite A M ∧
      ∀ v : HeightOneSpectrum A, ∃ b : Basis G (v.adicCompletionIntegers K)
        (v.adicCompletionIntegers K ⊗[A] M), ∀ g : G,
          b g = ((1 : v.adicCompletionIntegers K) ⊗ₜ[A] MonoidAlgebra.single g (1 : A)) • b 1 := by
  refine ⟨fun h ↦ ⟨h.finite, fun v ↦ ?_⟩, fun ⟨hfin, h⟩ ↦ ⟨hfin, fun v ↦ ?_⟩⟩
  · -- Transport the basis `1 ⊗ (g)` of `𝒪_v ⊗[A] A[G]¹` along the local isomorphism.
    let e := (h.nonempty_linearEquiv v).some
    refine ⟨(tensorBasis A G _).map (e.symm.restrictScalars _), fun g ↦ ?_⟩
    simp only [Basis.map_apply, LinearEquiv.restrictScalars_apply, tensorBasis_apply, map_smul,
      ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, one_smul]
  · -- The `𝒪_v ⊗[A] A[G]`-linear map `𝒪_v ⊗[A] A[G]¹ → 𝒪_v ⊗[A] M` sending `1 ⊗ (1)` to `b 1`
    -- carries the basis `1 ⊗ (g)` to `b`, so it is an isomorphism.
    obtain ⟨b, hb⟩ := h v
    let ψ := (CentralBaseChange.freeHomEquiv A (v.adicCompletionIntegers K) (MonoidAlgebra A G) M
      (Fin 1)).symm fun _ ↦ b 1
    have hψ : ψ.restrictScalars (v.adicCompletionIntegers K) =
        ((tensorBasis A G _).equiv b (.refl G)).toLinearMap :=
      (tensorBasis A G _).ext fun g ↦ by
        rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Basis.equiv_apply,
          Equiv.refl_apply, hb, tensorBasis_apply, map_smul,
          CentralBaseChange.freeHomEquiv_symm_apply_tmul_single]
    have hbij : Function.Bijective ψ := by
      rw [← LinearMap.coe_restrictScalars (v.adicCompletionIntegers K) ψ, hψ]
      exact LinearEquiv.bijective _
    exact ⟨(LinearEquiv.ofBijective ψ hbij).symm⟩

end GroupRing

section Ideal

/-- A nonzero ideal {lean}`I` of {lean}`A` is locally free of rank one over {lean}`A`. -/
theorem isLocallyFreeOfRank_one_of_ne_bot {I : Ideal A} (hI : I ≠ ⊥) :
    IsLocallyFreeOfRank A K A I 1 where
  finite := inferInstance
  nonempty_linearEquiv v := by
    -- The completion of the inclusion `I → A` is injective since `𝒪_v` is flat over `A`, and its
    -- image is a nonzero ideal of the discrete valuation ring `𝒪_v`.
    let f : v.adicCompletionIntegers K ⊗[A] I →ₗ[v.adicCompletionIntegers K]
        v.adicCompletionIntegers K :=
      (AlgebraTensorModule.rid A _ _).toLinearMap ∘ₗ I.subtype.baseChange _
    have hf : Function.Injective f :=
      (AlgebraTensorModule.rid A _ _).injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)
    obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal (LinearMap.range f)).principal
    have hx0 : x ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have : f (1 ⊗ₜ ⟨a, ha⟩) ∈ LinearMap.range f := LinearMap.mem_range_self f _
      rw [hx, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, AlgebraTensorModule.rid_tmul,
        Algebra.smul_def, mul_one] at this
      exact ha0 (FaithfulSMul.algebraMap_injective A _ (this.trans (map_zero _).symm))
    -- `𝒪_v ⊗[A] I ≃ range f = (x) ≃ 𝒪_v ≃ 𝒪_v ⊗[A] A¹`, and `𝒪_v`-linear maps are
    -- `𝒪_v ⊗[A] A`-linear since `𝒪_v → 𝒪_v ⊗[A] A` is surjective.
    have hsurj : Function.Surjective (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletionIntegers K ⊗[A] A)) := fun t ↦
      let r := Algebra.TensorProduct.rid A (v.adicCompletionIntegers K) (v.adicCompletionIntegers K)
      ⟨r t, r.injective (by simp [r])⟩
    exact ⟨LinearEquiv.extendScalarsOfSurjective hsurj <| (LinearEquiv.ofInjective f hf).trans <|
      (LinearEquiv.ofEq _ _ hx).trans <|
        (LinearEquiv.toSpanNonzeroSingleton _ _ x hx0).symm.trans <|
          (AlgebraTensorModule.rid A _ _).symm.trans
            ((LinearEquiv.funUnique (Fin 1) A A).symm.baseChange A _ _ _)⟩

end Ideal

end TauCeti.LocallyFree
