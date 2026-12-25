/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Module.LocalizedModule.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank of a module tensored with a localization

Localizing a module at a submonoid of non-zero-divisors does not change its rank over the base ring
({name}`IsLocalizedModule.finrank_eq`), and tensoring with the localization $`A` of $`R` is such a
localization ({name}`IsLocalization.tensorProduct_isLocalizedModule`). Mathlib states this for
$`A \otimes_{R} M`; this file records the same formula for $`M \otimes_{R} A`, the form in which a
rationalization $`M \otimes_{\mathbb{Z}_p} \mathbb{Q}_p` of a $`\mathbb{Z}_p`-module is written.
Since $`M \otimes_{R} A` is an $`A`-module on which $`R` acts through $`A`, its $`R`-rank is also
its $`A`-rank; for $`A` a field this is the dimension of the vector space $`M \otimes_{R} A`.

Conversely, over a domain the rank detects isomorphisms after passing to the field of fractions:
an injective linear map between finite modules of the same rank becomes an injective map between
vector spaces of the same finite dimension after tensoring with the field of fractions, hence an
isomorphism. This is how an integral lattice of full rank in a module computes its
rationalization. The map may be linear over any $`R`-algebra $`A`, and its rationalization
{name}`TensorProduct.AlgebraTensorModule.rTensor` is then $`A`-linear for the module structure
{name}`TensorProduct.leftModule` on the left factor.

In the other direction, an $`A`-linear map of rationalizations $`M \otimes Q \to N \otimes Q`
becomes integral after multiplying by a non-zero-divisor of $`R`, provided $`M` is finitely
generated over $`A` and $`N` is torsion-free. So a rational embedding of lattices restricts, after
scaling, to an integral embedding.

A finitely generated module over a domain contains a free submodule of full rank whose quotient is
torsion. This repackages Mathlib's {name}`exists_linearIndepOn_smul_mem_span`, which selects a
linearly independent subfamily of a generating family, with {forward_lean}`Fin n`-indexing and the
rank equality, the latter read off {name}`rank_quotient_add_rank_of_isDomain`.

## Main results

* {forward}`TauCeti.IsLocalization.finrank_tensorProduct`:
  $`\operatorname{finrank}(R, M \otimes_{R} A) = \operatorname{finrank}(R, M)` for a localization
  $`A` of $`R` at a submonoid of non-zero-divisors.
* {forward}`TauCeti.IsFractionRing.rTensor_bijective_of_injective_of_finrank_eq`: an injective
  linear map $`f : M \to N` with $`N` finite and
  $`\operatorname{finrank}(R, M) = \operatorname{finrank}(R, N)` over a domain $`R` becomes
  bijective after tensoring with the field of fractions of $`R`.
* {forward}`TauCeti.IsFractionRing.tmul_one_injective`: a torsion-free module embeds in its
  rationalization.
* {forward}`TauCeti.IsFractionRing.exists_linearMap_tmul_one_eq_smul`: a multiple of an $`A`-linear
  map of rationalizations by a non-zero-divisor is the rationalization of an $`A`-linear map.
* {forward}`TauCeti.IsFractionRing.exists_injective_linearMap_of_injective`: an injective
  $`A`-linear map of rationalizations of torsion-free modules gives an injective $`A`-linear map of
  the modules.
* {forward}`Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree`: a finite torsion-free
  module over a domain embeds into a finite free module by clearing denominators in a rational
  basis.
* {forward}`TauCeti.exists_linearIndependent_smul_mem_span`: a finitely generated module over a
  domain contains a free submodule of full rank with torsion quotient.
-/

public section

namespace TauCeti.IsLocalization

open scoped TensorProduct

variable {R : Type*} [CommRing R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
  [IsLocalization S A] (hS : S ≤ nonZeroDivisors R) (M : Type*) [AddCommGroup M] [Module R M]

include hS in
/-- Tensoring with a localization at a submonoid of non-zero-divisors does not change the rank
over the base ring. -/
theorem finrank_tensorProduct : Module.finrank R (M ⊗[R] A) = Module.finrank R M :=
  (TensorProduct.comm R M A).finrank_eq.trans
    (IsLocalizedModule.finrank_eq S (TensorProduct.mk R A M 1) hS)

end TauCeti.IsLocalization

namespace TauCeti.IsFractionRing

open scoped TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] (Q : Type*) [CommRing Q] [Algebra R Q]
  [IsFractionRing R Q] {A : Type*} [Ring A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Module.Finite R N]

/-- *Full-rank injections become isomorphisms over the field of fractions.* Let {lean}`R` be a
domain with field of fractions {lean}`Q`, and $`f : M \to N` an injective {lean}`A`-linear map, for
an {lean}`R`-algebra {lean}`A`, where {lean}`N` is finite over {lean}`R` and {lean}`M` has the same
rank as {lean}`N`. Then $`f \otimes 𝟙 Q` is bijective: it is injective because {lean}`Q` is flat
over {lean}`R`, and it is an injective map between {lean}`Q`-vector spaces of the same finite
dimension. -/
theorem rTensor_bijective_of_injective_of_finrank_eq (f : M →ₗ[A] N)
    (hf : Function.Injective f) (h : Module.finrank R M = Module.finrank R N) :
    Function.Bijective (TensorProduct.AlgebraTensorModule.rTensor R Q f) := by
  have := _root_.IsLocalization.flat Q (nonZeroDivisors R)
  let := IsFractionRing.toField R (K := Q)
  -- The base change `g` of `f` to `Q` is an injective `Q`-linear map between `Q`-vector spaces
  -- of the same finite dimension, hence bijective.
  set g := (f.restrictScalars R).baseChange Q
  have hg : Function.Injective g := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have := FiniteDimensional.of_injective g hg
  have hg' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(TensorProduct.isBaseChange R M Q).finrank_eq,
      (TensorProduct.isBaseChange R N Q).finrank_eq, h])).mp hg
  -- `f ⊗ 𝟙 Q` is `g` up to the commutativity of the tensor product.
  have : ⇑(TensorProduct.AlgebraTensorModule.rTensor R Q f) =
      TensorProduct.comm R Q N ∘ g ∘ TensorProduct.comm R M Q := by
    ext x
    simp [g, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm]
  rw [this]
  exact ((TensorProduct.comm R Q N).bijective.comp ⟨hg, hg'⟩).comp
    (TensorProduct.comm R M Q).bijective

end TauCeti.IsFractionRing

namespace TauCeti.IsFractionRing

open scoped TensorProduct nonZeroDivisors

variable {R : Type*} [CommRing R] (Q : Type*) [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
  {A : Type*} [Ring A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- A torsion-free module embeds in its rationalization: $`m \mapsto m \otimes 1` is injective,
since it is the localization of {lean}`M` at the non-zero-divisors of {lean}`R`. -/
theorem tmul_one_injective [Module.IsTorsionFree R M] :
    Function.Injective fun m : M ↦ m ⊗ₜ[R] (1 : Q) := by
  have h := (IsLocalizedModule.injective_iff_isRegular R⁰
    ((TensorProduct.comm R Q M).toLinearMap ∘ₗ TensorProduct.mk R Q M 1)).mpr
      fun c ↦ IsRegular.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr c.property)
  simpa [Function.comp_def] using h

/-- *Clearing denominators of a rational map.* Let {lean}`R` have field of fractions {lean}`Q`, let
{lean}`A` be an {lean}`R`-algebra, and let $`\varphi : M \otimes Q \to N \otimes Q` be
{lean}`A`-linear, where {lean}`M` is finitely generated over {lean}`A` and {lean}`N` is torsion-free
over {lean}`R`. Then some multiple $`s \cdot \varphi` by a non-zero-divisor $`s` of {lean}`R` is the
rationalization of an {lean}`A`-linear map $`f : M \to N`, in the sense that
$`f m \otimes 1 = s \cdot \varphi (m \otimes 1)`. -/
theorem exists_linearMap_tmul_one_eq_smul [Module.Finite A M] [Module.IsTorsionFree R N]
    (φ : M ⊗[R] Q →ₗ[A] N ⊗[R] Q) :
    ∃ s ∈ R⁰, ∃ f : M →ₗ[A] N, ∀ m, f m ⊗ₜ[R] (1 : Q) = s • φ (m ⊗ₜ 1) := by
  -- `n ↦ n ⊗ 1` is the localization of `N` at the non-zero-divisors, and it is injective because
  -- `N` is torsion-free, so the values of `φ` on `M` lift to `N` after clearing denominators.
  let ι : N →ₗ[A] N ⊗[R] Q := (TensorProduct.AlgebraTensorModule.mk R A N Q).flip 1
  have : IsLocalizedModule R⁰ (ι.restrictScalars R) := by
    have : ι.restrictScalars R =
        (TensorProduct.comm R Q N).toLinearMap ∘ₗ TensorProduct.mk R Q N 1 := by
      ext n
      simp [ι]
    rw [this]
    infer_instance
  obtain ⟨f, s, hf⟩ := Module.Finite.exists_lift_of_isLocalizedModule_of_injective R⁰
    (g := ι) (tmul_one_injective Q) (φ ∘ₗ (TensorProduct.AlgebraTensorModule.mk R A M Q).flip 1)
  exact ⟨s, s.property, f, fun m ↦ by simpa [ι, Submonoid.smul_def] using congr($hf m)⟩

/-- *Rational embeddings of lattices come from integral ones.* If {lean}`M` is finitely generated
over the {lean}`R`-algebra {lean}`A`, both {lean}`M` and {lean}`N` are torsion-free over {lean}`R`,
and some {lean}`A`-linear map of rationalizations $`M \otimes Q \to N \otimes Q` is injective, then
so is some {lean}`A`-linear map $`M \to N`. -/
theorem exists_injective_linearMap_of_injective [Module.Finite A M] [Module.IsTorsionFree R M]
    [Module.IsTorsionFree R N] (φ : M ⊗[R] Q →ₗ[A] N ⊗[R] Q) (hφ : Function.Injective φ) :
    ∃ f : M →ₗ[A] N, Function.Injective f := by
  obtain ⟨s, hs, f, hf⟩ := exists_linearMap_tmul_one_eq_smul Q φ
  have key (m : M) : φ ((s • m) ⊗ₜ 1) = f m ⊗ₜ 1 := by
    rw [← TensorProduct.smul_tmul', LinearMap.map_smul_of_tower, hf]
  refine ⟨f, fun m m' hmm' ↦ IsRegular.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr hs)
    (tmul_one_injective Q (hφ ?_))⟩
  simp only [key, hmm']

end TauCeti.IsFractionRing

open scoped TensorProduct in
/-- A finite torsion-free module over a domain embeds linearly into a finite power of the
base ring. This follows by clearing denominators in coordinates over the fraction field. -/
theorem Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree
    (R M : Type*) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] :
    ∃ r : ℕ, ∃ f : M →ₗ[R] (Fin r → R), Function.Injective f := by
  classical
  let K := FractionRing R
  let V := K ⊗[R] M
  let r := Module.finrank K V
  let e : V ≃ₗ[K] (Fin r → K) := (Module.finBasis K V).equivFun
  let φ : M ⊗[R] K ≃ₗ[R] (Fin r → R) ⊗[R] K :=
    TensorProduct.comm R M K ≪≫ₗ e.restrictScalars R ≪≫ₗ
      (Algebra.TensorProduct.piScalarRight R R K (Fin r)).symm.toLinearEquiv ≪≫ₗ
      TensorProduct.comm R K (Fin r → R)
  obtain ⟨f, hf⟩ :=
    TauCeti.IsFractionRing.exists_injective_linearMap_of_injective K φ.toLinearMap φ.injective
  exact ⟨r, f, hf⟩

namespace TauCeti

variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

/-- A finitely generated module {lean}`M` over a domain contains a free submodule $`F` of
the rank of {lean}`M` with $`M / F` torsion: some nonzero $`c` multiplies {lean}`M` into $`F`.

This repackages Mathlib's {name}`exists_linearIndepOn_smul_mem_span` with
{forward_lean}`Fin n`-indexing and the rank equality. -/
theorem exists_linearIndependent_smul_mem_span [Module.Finite A M] :
    ∃ (n : ℕ) (v : Fin n → M) (c : A), LinearIndependent A v ∧ c ≠ 0 ∧
      (∀ m : M, c • m ∈ Submodule.span A (Set.range v)) ∧ Module.finrank A M = n := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  obtain ⟨s, hs, c, hc, hcM⟩ := exists_linearIndepOn_smul_mem_span hv
  rw [Set.image_eq_range] at hcM
  set F := Submodule.span A (Set.range fun i : s ↦ v i)
  -- `F` is free on `s`, of the rank of `M`, since `M ⧸ F` is torsion.
  have hrank : Module.finrank A M = Fintype.card s := by
    have htors : Module.rank A (M ⧸ F) = 0 := by
      rw [rank_eq_zero_iff]
      rintro ⟨m⟩
      exact ⟨c, hc, (Submodule.Quotient.mk_eq_zero F).2 (hcM m)⟩
    have h := rank_quotient_add_rank_of_isDomain F
    rw [htors, zero_add] at h
    rw [← Module.finrank_eq_card_basis (Module.Basis.span hs), Module.finrank, Module.finrank, h]
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i ↦ v (e i), c, hs.comp e e.injective, hc, fun m ↦ ?_, hrank⟩
  have hrange : Set.range (fun i ↦ v (e i)) = Set.range fun i : s ↦ v i :=
    e.surjective.range_comp fun i : s ↦ v i
  exact hrange ▸ hcM m

end TauCeti
