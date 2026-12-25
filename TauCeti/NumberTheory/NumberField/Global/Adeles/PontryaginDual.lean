/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.Topology.Algebra.PontryaginDual.MulShift

import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.PontryaginDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Pontryagin self-duality of the adeles

Let $`K` be a number field with adele ring $`\mathbb{A} = K_{\infty} \times \mathbb{A}^f` and
standard additive character $`\psi = \operatorname{adeleAddChar}(K)`,
$`\psi (x) = \psi_{\infty} (x_{\infty}) \cdot \psi_f (x_f)`. This file proves that
$`y \mapsto \psi (\cdot y)` is an isomorphism of topological groups from $`\mathbb{A}` onto its
Pontryagin dual, and likewise for the infinite adeles with $`\psi_{\infty}` and the finite adeles
with $`\psi_f`. Together with $`K^{\perp} = K`
({name (full := TauCeti.GlobalNumberFields.forall_adeleAddChar_algebraMap_mul_eq_one_iff)}`forall_adeleAddChar_algebraMap_mul_eq_one_iff`)
this gives the self-duality of $`\mathbb{A}` for every nontrivial continuous character trivial on
$`K` in place of $`\psi`, since such a character is $`\psi (a \cdot)` for some $`a \in K^x`.

* *Infinite adeles.* Read in the mixed space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, the trace
  pairing $`(x, y) \mapsto -\operatorname{Tr}_{\infty} (x y)` is the Euclidean pairing
  {name (full := TauCeti.NumberField.mixedEmbedding.mixedInnerBilin)}`mixedInnerBilin` with its
  second argument changed by $`-\operatorname{traceToEuclidean}(K)`
  ({name (full := TauCeti.GlobalNumberFields.infiniteAdeleTrace_mul)}`infiniteAdeleTrace_mul`),
  hence a nondegenerate real bilinear form, so every continuous character of the finite-dimensional
  real vector space is $`\mathbf{e} (-\operatorname{Tr}_{\infty} (\cdot y))`
  ({name}`AddChar.pairingDual_surjective`).
* *Finite adeles.* A continuous character $`\chi` of the restricted product
  $`\mathbb{A}^f = \Pi^r_v [K_v, \mathcal{O}_v]` is the finite product of its restrictions $`\chi_v`
  to the factors, and $`\chi_v` is trivial on $`\mathcal{O}_v` for all but finitely many $`v`
  ({name}`PontryaginDual.restrictedProductMulEquiv`). By the local self-duality,
  $`\chi_v = \psi_v (a_v \cdot)`, and $`a_v \in \mathcal{O}_v` whenever $`\chi_v` is trivial on
  $`\mathcal{O}_v` and $`v` does not divide the different, since the annihilator of $`\mathcal{O}_v`
  is the local inverse different. So $`a = (a_v)` is a finite adele and $`\chi = \psi_f (a \cdot)`,
  as $`\psi_f = \prod_v \psi_v`.
* *Topology.* The map $`y \mapsto \psi (\cdot y)` is continuous, injective because $`\psi` is
  primitive, and surjective by the two previous steps; it is open by the open mapping theorem, the
  adeles being locally compact and σ-compact ({name}`AddChar.mulShiftContinuousMulEquiv`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.exists_eq_infiniteAdeleAddChar_mulShift`,
  {forward}`TauCeti.GlobalNumberFields.exists_eq_finiteAdeleAddChar_mulShift`,
  {forward}`TauCeti.GlobalNumberFields.existsUnique_eq_adeleAddChar_mulShift`: every continuous
  additive character is $`\psi (a \cdot)`, for exactly one $`a` in the case of the adeles.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleContinuousMulEquiv`,
  {forward}`TauCeti.GlobalNumberFields.finiteAdeleContinuousMulEquiv`,
  {forward}`TauCeti.GlobalNumberFields.adeleContinuousMulEquiv`: Pontryagin self-duality of the
  infinite adeles, the finite adeles and the adeles.
* {forward}`TauCeti.GlobalNumberFields.exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap`: a
  nontrivial continuous character of $`\mathbb{A}` trivial on $`K` is $`\psi (a \cdot)` for some
  $`a \in K^x`.
* {forward}`TauCeti.GlobalNumberFields.isPrimitive_of_forall_algebraMap_eq_one`,
  {forward}`TauCeti.GlobalNumberFields.exists_eq_mulShift_of_forall_algebraMap_eq_one`: such a
  character $`\psi'` is primitive, and every continuous character of $`\mathbb{A}` is
  $`\psi' (a \cdot)`.
* {forward}`TauCeti.GlobalNumberFields.adeleRing_selfDual`: the self-duality of $`\mathbb{A}` and
  $`K^{\perp} = K` for every nontrivial continuous character of $`\mathbb{A}` trivial on $`K`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§3.2, 4.1.
* A. Weil, _Basic Number Theory_, Chapter IV, §2.

The Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo, commit 6dfe34ef2e)
proves the Plancherel self-duality of the adelic Tamagawa measure (the source's additive Tamagawa
self-duality theorem) and the annihilator statement $`K^{\perp} = K` (the source's diagonal
annihilator theorem) in [RiemannMasullo/AppA\_AlgebraicNT/Sec3.lean][Sec3], through rational
coordinates and the local self-dualities of $`\mathbb{R}`, $`\mathbb{C}` and $`\mathbb{Q}_p` (the
source's $`p`-adic Pontryagin dual equivalence lemma there). The topological self-duality of the
adeles is not stated there; here it is assembled from the local self-duality at every place and the
duality of restricted products.

[Sec3]: https://github.com/mccorvie/riemann-masullo/blob/6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c/RiemannMasullo/AppA_AlgebraicNT/Sec3.lean
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField NumberField.mixedEmbedding AddChar TauCeti TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors RestrictedProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Primitivity of the infinite and finite characters -/

/-- The standard character of the finite adeles is primitive: if $`\psi_f(x z) = 1` for every finite
adele $`x`, then $`z = 0`. -/
theorem isPrimitive_finiteAdeleAddChar : (finiteAdeleAddChar K).IsPrimitive := fun z hz h ↦
  hz (eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
    rw [mul_comm, ← mulShift_apply, h, _root_.one_apply])

/-- The standard character of the infinite adeles is primitive: if $`\psi_{\infty} (x y) = 1` for
every infinite adele $`x`, then $`y = 0`. -/
theorem isPrimitive_infiniteAdeleAddChar : (infiniteAdeleAddChar K).IsPrimitive := by
  intro y hy h
  refine isPrimitive_adeleAddChar (a := ((y, 0) : 𝔸[K])) (fun h0 ↦ hy (congrArg Prod.fst h0))
    (DFunLike.ext _ _ fun u ↦ ?_)
  rw [mulShift_apply, adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul, zero_mul, map_zero_eq_one,
    mul_one, ← mulShift_apply, h, _root_.one_apply, _root_.one_apply]

/-! ### The infinite adeles -/

/-- *Every continuous additive character of the infinite adeles is $`\psi_{\infty} (a \cdot)`.* -/
theorem exists_eq_infiniteAdeleAddChar_mulShift {χ : AddChar (InfiniteAdeleRing K) Circle}
    (hχ : Continuous χ) : ∃ a, χ = (infiniteAdeleAddChar K).mulShift a := by
  set Φ := InfiniteAdeleRing.continuousAddEquivMixedSpace K
  -- The pairing `(x, y) ↦ -Tr_∞ (x y)` read on the mixed space.
  set B := (mixedInnerBilin K).compl₂ (-(traceToEuclidean K).toLinearMap)
  have hB_apply (x y : mixedSpace K) : B x y = -infiniteAdeleTrace K (Φ.symm x * Φ.symm y) := by
    rw [infiniteAdeleTrace_mul, ContinuousAddEquiv.apply_symm_apply,
      ContinuousAddEquiv.apply_symm_apply]
    simp [B]
  have hB : Continuous fun p : mixedSpace K × mixedSpace K ↦ B p.1 p.2 := by
    simp_rw [hB_apply]
    exact (continuous_infiniteAdeleTrace.comp
      ((Φ.symm.continuous.comp continuous_fst).mul (Φ.symm.continuous.comp continuous_snd))).neg
  have hinj : Injective B.flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have hz (u : mixedSpace K) : mixedInner K u 0 = 0 := by rw [← mixedInnerBilin_apply, map_zero]
    have h0 : -traceToEuclidean K y = 0 := eq_of_forall_mixedInner_eq K (Module.finBasis ℝ _)
      fun i ↦ by simpa [B, hz] using LinearMap.congr_fun hy (Module.finBasis ℝ _ i)
    simpa using h0
  obtain ⟨y, hy⟩ := pairingDual_surjective (ψ := Real.fourierChar) Real.continuous_fourierChar hB
    (fun _ ↦ Real.exists_eq_mulShift_fourierChar)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj)
    ((χ.compAddMonoidHom Φ.symm.toAddMonoidHom).toPontryaginDual (hχ.comp Φ.symm.continuous))
  refine ⟨Φ.symm y.toAdd, DFunLike.ext _ _ fun x ↦ ?_⟩
  have := DFunLike.congr_fun hy (.ofAdd (Φ x))
  rw [← ofAdd_toAdd y, pairingDual_apply_apply, hB_apply, ContinuousAddEquiv.symm_apply_apply]
    at this
  rw [mulShift_apply, infiniteAdeleAddChar_apply, mul_comm, this]
  simp

/-! ### The finite adeles -/

variable (K) in
/-- The local integers $`\mathcal{O}_v`, as a subgroup of {name}`Multiplicative` $`K_v`. -/
private abbrev integersSubgroup (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (Multiplicative (v.adicCompletion K)) :=
  AddSubgroup.toSubgroup (v.adicCompletionIntegers K).toSubring.toAddSubgroup

variable (K) in
/-- The finite adeles as the restricted product of the groups {name}`Multiplicative` $`K_v`. -/
private def ofMulRestrictedProduct :
    (Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v]) →ₜ*
      Multiplicative (FiniteAdeleRing (𝓞 K) K) where
  toFun x := .ofAdd (RestrictedProduct.mapAlong _ (fun v : HeightOneSpectrum (𝓞 K) ↦
    v.adicCompletion K) id Filter.tendsto_id (fun _ ↦ Multiplicative.toAdd)
    (.of_forall fun _ _ h ↦ h) x)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_ofAdd.comp (RestrictedProduct.mapAlong_continuous
    (fun v : HeightOneSpectrum (𝓞 K) ↦ Multiplicative (v.adicCompletion K))
    (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) id Filter.tendsto_id _ _
    fun _ ↦ continuous_toAdd)

variable (K) in
/-- A finite adele, as an element of the restricted product of the groups {name}`Multiplicative`
$`K_v`. -/
private def toMulRestrictedProduct (y : FiniteAdeleRing (𝓞 K) K) :
    Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v] :=
  RestrictedProduct.mapAlong (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) _ id
    Filter.tendsto_id
    (fun _ ↦ Multiplicative.ofAdd) (.of_forall fun _ _ h ↦ h) y

/-- {name}`ofMulRestrictedProduct` undoes {name}`toMulRestrictedProduct`. -/
private theorem ofMulRestrictedProduct_toMulRestrictedProduct (y : FiniteAdeleRing (𝓞 K) K) :
    ofMulRestrictedProduct K (toMulRestrictedProduct K y) = .ofAdd y :=
  (rfl)

/-- The {lean}`v`-component of {lean}`toMulRestrictedProduct K y` is {lean}`y v`. -/
private theorem toMulRestrictedProduct_apply (y : FiniteAdeleRing (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) : toMulRestrictedProduct K y v = .ofAdd (y v) :=
  (rfl)

/-- *Every continuous additive character of the finite adeles is $`\psi_f (a \cdot)`.* -/
theorem exists_eq_finiteAdeleAddChar_mulShift {χ : AddChar (FiniteAdeleRing (𝓞 K) K) Circle}
    (hχ : Continuous χ) : ∃ a, χ = (finiteAdeleAddChar K).mulShift a := by
  classical
  set χ' : PontryaginDual (Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v]) :=
    (χ.toPontryaginDual hχ).comp (ofMulRestrictedProduct K)
  -- The restriction of `χ` to `K_v` is `ψ_v (a_v ·)`.
  have hloc (v : HeightOneSpectrum (𝓞 K)) : ∃ a : v.adicCompletion K, ∀ x,
      PontryaginDual.restrictMulSingle (integersSubgroup K) v χ' (.ofAdd x) =
        adicCompletionAddChar K v (x * a) := by
    obtain ⟨a, ha⟩ := (adicCompletionContinuousMulEquiv (K := K) (v := v)).surjective
      (PontryaginDual.restrictMulSingle (integersSubgroup K) v χ')
    exact ⟨a.toAdd, fun x ↦ by rw [← ha, ← adicCompletionContinuousMulEquiv_apply_apply,
      ofAdd_toAdd]⟩
  choose a ha using hloc
  -- `a_v ∈ 𝒪_v` wherever `χ_v` is trivial on `𝒪_v` and `v` does not divide the different.
  have hint : ∀ᶠ v in Filter.cofinite, a v ∈ v.adicCompletionIntegers K := by
    filter_upwards [PontryaginDual.eventually_restrictMulSingle_mem_pontryaginAnnihilator
      (integersSubgroup K) χ', FractionalIdeal.finite_factors
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)] with v hv hd
    rw [mem_adicCompletionIntegers, ← WithZero.exp_zero, ← hd,
      ← forall_adicCompletionAddChar_mul_eq_one_iff]
    intro x hx
    rw [← ha]
    exact Subgroup.mem_pontryaginAnnihilator.mp hv _ hx
  -- The finite adele with components `a v`.
  obtain ⟨a', ha'⟩ : ∃ a' : FiniteAdeleRing (𝓞 K) K, ∀ v, a' v = a v := ⟨⟨a, hint⟩, fun _ ↦ rfl⟩
  refine ⟨a', DFunLike.ext _ _ fun y ↦ ?_⟩
  have hfin : {v | (a' * y) v ∉ v.adicCompletionIntegers K}.Finite :=
    Filter.eventually_cofinite.mp (a' * y).property
  rw [mulShift_apply, finiteAdeleAddChar_eq_prod _ hfin.toFinset fun w hw ↦ by simpa using hw,
    ← finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ hfin.mem_toFinset.2 fun h ↦
      hv (adicCompletionAddChar_apply_of_mem h)]
  have hy : χ y = χ' (toMulRestrictedProduct K y) := by
    rw [← toPontryaginDual_apply χ hχ, ← ofMulRestrictedProduct_toMulRestrictedProduct]
    exact (ContinuousMonoidHom.comp_toFun _ _ _).symm
  rw [hy, ← (PontryaginDual.restrictedProductMulEquiv (integersSubgroup K)).symm_apply_apply χ',
    PontryaginDual.restrictedProductMulEquiv_symm_apply_apply]
  refine finprod_congr fun v ↦ ?_
  rw [PontryaginDual.restrictedProductMulEquiv_apply, toMulRestrictedProduct_apply, ha,
    FiniteAdeleRing.mul_apply, mul_comm]
  rw [ha']

/-! ### The adeles -/

/-- *Every continuous additive character of the adeles is $`\psi (a \cdot)`.* -/
theorem exists_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) :
    ∃ a, χ = (adeleAddChar K).mulShift a := by
  -- `𝔸[K]` is by definition the product `K∞ × 𝔸ᶠ`; `χ'` is `χ` seen on that product, so that
  -- `AddChar.coprodEquiv` applies.
  let χ' : AddChar (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) Circle := χ
  have h1 : ⇑(coprodEquiv.symm χ').1 = fun x ↦ χ (x, 0) := funext (coprodEquiv_symm_apply_fst χ')
  have h2 : ⇑(coprodEquiv.symm χ').2 = fun x ↦ χ (0, x) := funext (coprodEquiv_symm_apply_snd χ')
  obtain ⟨b, hb⟩ := exists_eq_infiniteAdeleAddChar_mulShift (χ := (coprodEquiv.symm χ').1)
    (h1 ▸ hχ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨c, hc⟩ := exists_eq_finiteAdeleAddChar_mulShift (χ := (coprodEquiv.symm χ').2)
    (h2 ▸ hχ.comp (continuous_const.prodMk continuous_id))
  refine ⟨(b, c), DFunLike.ext _ _ fun x ↦ ?_⟩
  change χ' x = _
  rw [← coprodEquiv.apply_symm_apply χ', coprodEquiv_apply, hb, hc, mulShift_apply,
    mulShift_apply, mulShift_apply, adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul]

/-- *Pontryagin duality of the adeles, as a statement about characters*: every continuous
additive character of $`\mathbb{A}` is $`\psi (a \cdot)` for exactly one adele $`a`. -/
theorem existsUnique_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) :
    ∃! a, χ = (adeleAddChar K).mulShift a := by
  obtain ⟨a, rfl⟩ := exists_eq_adeleAddChar_mulShift hχ
  exact ⟨a, rfl, fun b hb ↦ (to_mulShift_inj_of_isPrimitive isPrimitive_adeleAddChar hb).symm⟩

/-! ### Self-duality as topological groups -/

variable (K)

/-- *Pontryagin self-duality of the infinite adeles*: $`a \mapsto \psi_{\infty} (\cdot a)` is an
isomorphism of topological groups from {lean}`K∞` onto its Pontryagin dual. -/
def infiniteAdeleContinuousMulEquiv :
    Multiplicative (InfiniteAdeleRing K) ≃ₜ*
      PontryaginDual (Multiplicative (InfiniteAdeleRing K)) :=
  mulShiftContinuousMulEquiv (infiniteAdeleAddChar K) continuous_infiniteAdeleAddChar
    isPrimitive_infiniteAdeleAddChar fun _ ↦ exists_eq_infiniteAdeleAddChar_mulShift

/-- *Pontryagin self-duality of the finite adeles*: $`a \mapsto \psi_f (\cdot a)` is an isomorphism
of topological groups from $`\mathbb{A}^f` onto its Pontryagin dual. -/
def finiteAdeleContinuousMulEquiv :
    Multiplicative (FiniteAdeleRing (𝓞 K) K) ≃ₜ*
      PontryaginDual (Multiplicative (FiniteAdeleRing (𝓞 K) K)) :=
  mulShiftContinuousMulEquiv (finiteAdeleAddChar K) continuous_finiteAdeleAddChar
    isPrimitive_finiteAdeleAddChar fun _ ↦ exists_eq_finiteAdeleAddChar_mulShift

/-- *Pontryagin self-duality of the adeles*: $`a \mapsto \psi (\cdot a)` is an isomorphism of
topological groups from $`\mathbb{A}` onto its Pontryagin dual. -/
def adeleContinuousMulEquiv : Multiplicative 𝔸[K] ≃ₜ* PontryaginDual (Multiplicative 𝔸[K]) :=
  mulShiftContinuousMulEquiv (adeleAddChar K) continuous_adeleAddChar isPrimitive_adeleAddChar
    fun _ ↦ exists_eq_adeleAddChar_mulShift

variable {K}

/-- {name}`infiniteAdeleContinuousMulEquiv` sends {lean}`a` to the character
$`x \mapsto \psi_{\infty} (x a)`. -/
@[simp]
theorem infiniteAdeleContinuousMulEquiv_apply_apply (a x : InfiniteAdeleRing K) :
    infiniteAdeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = infiniteAdeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-- {name}`finiteAdeleContinuousMulEquiv` sends {lean}`a` to the character $`x \mapsto \psi_f(x a)`.
-/
@[simp]
theorem finiteAdeleContinuousMulEquiv_apply_apply (a x : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = finiteAdeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-- {name}`adeleContinuousMulEquiv` sends {lean}`a` to the character $`x \mapsto \psi(x a)`. -/
@[simp]
theorem adeleContinuousMulEquiv_apply_apply (a x : 𝔸[K]) :
    adeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = adeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-! ### Other characters trivial on $`K` -/

/-- *A nontrivial continuous character of $`\mathbb{A}` trivial on {lean}`K` is $`\psi (a \cdot)`
for some $`a \in K^x`.* -/
theorem exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    ∃ a : K, a ≠ 0 ∧ ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a) := by
  obtain ⟨b, rfl⟩ := exists_eq_adeleAddChar_mulShift hψ
  obtain ⟨a, rfl⟩ := (forall_adeleAddChar_algebraMap_mul_eq_one_iff b).1 fun ξ ↦ by
    simpa [mul_comm] using hK ξ
  refine ⟨a, fun ha ↦ h1 ?_, rfl⟩
  rw [ha, map_zero, mulShift_zero]

/-- *{lean}`K` is its own annihilator for every nontrivial continuous character trivial on
{lean}`K`*: for such a character $`\psi'` of $`\mathbb{A}`, an adele {lean}`y` satisfies
$`\psi'(\xi y) = 1` for every $`\xi \in K` exactly when $`y \in K`. -/
theorem forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (y : 𝔸[K]) :
    (∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ * y) = 1) ↔ y ∈ Set.range (algebraMap K 𝔸[K]) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  simp only [mulShift_apply, mul_left_comm (algebraMap K 𝔸[K] a)]
  rw [forall_adeleAddChar_algebraMap_mul_eq_one_iff, ← Algebra.smul_def]
  simpa using ((Algebra.linearMap K 𝔸[K]).range).smul_mem_iff (x := y) ha

/-- *A nontrivial continuous character of $`\mathbb{A}` trivial on {lean}`K` is primitive*:
$`\psi' (a \cdot)` is nontrivial for every nonzero adele {lean}`a`. -/
theorem isPrimitive_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle} (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) : ψ.IsPrimitive := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  intro c hc
  rw [mulShift_mulShift]
  refine isPrimitive_adeleAddChar fun h ↦ hc ?_
  exact (((isUnit_iff_ne_zero.2 ha).map (algebraMap K 𝔸[K])).mul_right_eq_zero).1 h

/-- *Every continuous character of $`\mathbb{A}` is $`\psi' (a \cdot)`* for a nontrivial continuous
character $`\psi'` trivial on {lean}`K` in place of the standard character. -/
theorem exists_eq_mulShift_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) : ∃ a, χ = ψ.mulShift a := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  obtain ⟨b, rfl⟩ := exists_eq_adeleAddChar_mulShift hχ
  refine ⟨algebraMap K 𝔸[K] a⁻¹ * b, ?_⟩
  rw [mulShift_mulShift, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

variable (K) in
/-- *Self-duality of the adeles*: $`\mathbb{A}_K` has a nontrivial continuous character trivial on
{lean}`K`, namely the standard character $`\psi`, and for every such character $`\psi'` the map
$`y \mapsto \psi' (\cdot y)` is a homeomorphism of $`\mathbb{A}_K` onto its Pontryagin dual under
which the annihilator of {lean}`K` is {lean}`K`. -/
theorem adeleRing_selfDual :
    (∃ ψ : PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)), ψ ≠ 1 ∧
      ∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ)) = 1) ∧
    ∀ ψ : PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)), ψ ≠ 1 →
      (∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ)) = 1) →
      ∃ e : AdeleRing (𝓞 K) K ≃ₜ PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)),
        (∀ x y, e y (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd (x * y))) ∧
        ∀ y, (∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ * y)) = 1) ↔
          y ∈ Set.range (algebraMap K (AdeleRing (𝓞 K) K)) := by
  refine ⟨⟨(adeleAddChar K).toPontryaginDual continuous_adeleAddChar, fun h ↦ ?_,
    fun ξ ↦ by simp⟩, fun ψ h1 hK ↦ ?_⟩
  · exact (isPrimitive_adeleAddChar (K := K)).ne_one ((toPontryaginDual_eq_one_iff _).1 h)
  have h1' : ψ.toAddChar ≠ 1 := by rwa [Ne, PontryaginDual.toAddChar_eq_one_iff]
  have hK' (ξ : K) : ψ.toAddChar (algebraMap K 𝔸[K] ξ) = 1 := by
    rw [PontryaginDual.toAddChar_apply, hK]
  obtain ⟨a, ha, hψa⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap
    ψ.continuous_toAddChar h1' hK'
  refine ⟨((Homeomorph.smulOfNeZero a ha).trans (Homeomorph.ofAdd)).trans
    (adeleContinuousMulEquiv K).toHomeomorph, fun x y ↦ ?_, fun y ↦ ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.ofAdd_apply,
      ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass]
    rw [adeleContinuousMulEquiv_apply_apply, ← PontryaginDual.toAddChar_apply, hψa,
      mulShift_apply, Algebra.smul_def, mul_left_comm]
  · simpa only [PontryaginDual.toAddChar_apply] using
      forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one ψ.continuous_toAddChar h1' hK' y

end TauCeti.GlobalNumberFields
