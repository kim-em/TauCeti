/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of a purely inseparable extension and its units

Let $`K / k` be a purely inseparable extension and $`L` a field over $`k`. Since
$`\operatorname{Spec} K \to \operatorname{Spec} k` is a universal homeomorphism, $`L \otimes_{k} K`
has exactly one prime ideal: it is a local ring whose maximal ideal $`\mathfrak{m}` is its
nilradical. When $`K / k` is finite, $`L \otimes_{k} K` is finite-dimensional over $`L`, so
$`\mathfrak{m}` is nilpotent.

Given a $`k`-embedding $`\iota : K \to L`, which exists for instance when $`L` is algebraically
closed and is then unique, multiplication $`a \otimes x \mapsto a \iota(x)` is a surjection
$`L \otimes_{k} K \to L` of $`L`-algebras. Its kernel is $`\mathfrak{m}`, so the residue field of
$`L \otimes_{k} K` is $`L` and $`L \otimes_{k} K = L \oplus \mathfrak{m}`; hence, when $`K / k` is
finite, $`\dim_L \mathfrak{m} = [K : k] - 1`. On units, the multiplication map is surjective with
kernel the principal unit group $`1 + \mathfrak{m}`:

```
1 → 1 + 𝔪 → (L ⊗[k] K)ˣ → Lˣ → 1.
```

The subgroup $`1 + \mathfrak{m}` is filtered by the principal unit groups $`1 + \mathfrak{m}^n`,
whose successive quotients are the additive groups $`\mathfrak{m}^n / \mathfrak{m}^{n + 1}`
({name}`Ideal.principalUnitGroupPowQuotientEquiv`). When $`K / k` is finite, $`\mathfrak{m}` is
nilpotent, so this filtration reaches the trivial group. For finite $`K / k` and $`L` an algebraic
closure of $`k`, $`(L \otimes_{k} K)^x` is the group of $`L`-points of the Weil restriction
$`R_{K/k} \mathbb{G}_m`, and the exact sequence above is the rational-point form of its extension of
$`\mathbb{G}_m` by a unipotent group of dimension $`[K : k] - 1`, the reason $`R_{K/k} \mathbb{G}_m`
is not reductive when $`K \ne k`. This file treats only the ring and its units, not the group
scheme.

## Main results

* {forward}`TauCeti.IsPurelyInseparable.subsingleton_primeSpectrum_tensorProduct` and
  {forward}`TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct`: $`L \otimes_{k} K` has a unique
  prime ideal, and is a local ring.
* {forward}`TauCeti.IsPurelyInseparable.nilradical_tensorProduct`: its maximal ideal is its
  nilradical.
* {forward}`TauCeti.IsPurelyInseparable.isNilpotent_maximalIdeal_tensorProduct`: for finite $`K / k`
  the maximal ideal is nilpotent.
* {forward}`TauCeti.IsPurelyInseparable.ker_productLeftAlgHom`: the kernel of multiplication
  $`L \otimes_{k} K \to L` along a $`k`-embedding $`K \to L` is the maximal ideal.
* {forward}`TauCeti.IsPurelyInseparable.finrank_maximalIdeal_tensorProduct_add_one`: for finite
  $`K / k` admitting a $`k`-embedding $`K \to L`, the maximal ideal has dimension $`[K : k] - 1`
  over $`L`.
* {forward}`TauCeti.IsPurelyInseparable.not_isReduced_tensorProduct`: hence, when moreover
  $`K \ne k`, the ring $`L \otimes_{k} K` is not reduced.
* {forward}`TauCeti.IsPurelyInseparable.ker_unitsMap_productLeftAlgHom`: on units, multiplication
  along a $`k`-embedding $`K \to L` has kernel $`1 + \mathfrak{m}`.
* {forward}`TauCeti.IsPurelyInseparable.unitsTensorProductQuotientEquiv`: for a $`k`-embedding
  $`K \to L`, $`(L \otimes_{k} K)^{\times} / (1 + \mathfrak{m}) \simeq_{*} L^{\times}`.
* {forward}`TauCeti.IsPurelyInseparable.exists_principalUnitGroup_pow_maximalIdeal_tensorProduct_eq_bot`:
  for finite $`K / k`, the filtration of $`1 + \mathfrak{m}` by the subgroups $`1 + \mathfrak{m}^n`
  reaches the trivial group.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, 2nd ed. (2015), §1.1.
* J. S. Milne, _Algebraic Groups_ (2017), §2.i, for Weil restriction.
-/

public section

open TensorProduct IsLocalRing

namespace TauCeti.IsPurelyInseparable

variable (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- The base change of a purely inseparable extension to a field has exactly one prime ideal. -/
instance subsingleton_primeSpectrum_tensorProduct [IsPurelyInseparable k K] :
    Subsingleton (PrimeSpectrum (L ⊗[k] K)) :=
  (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k K L).injective.subsingleton

/-- The base change of a purely inseparable extension to a field is a local ring. -/
instance isLocalRing_tensorProduct [IsPurelyInseparable k K] : IsLocalRing (L ⊗[k] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[k] K)
  refine .of_unique_max_ideal ⟨m, hm, fun I hI ↦ ?_⟩
  exact congrArg PrimeSpectrum.asIdeal
    (Subsingleton.elim (⟨I, hI.isPrime⟩ : PrimeSpectrum _) ⟨m, hm.isPrime⟩)

/-- The maximal ideal of the base change of a purely inseparable extension to a field is its
nilradical. -/
theorem nilradical_tensorProduct [IsPurelyInseparable k K] :
    nilradical (L ⊗[k] K) = maximalIdeal (L ⊗[k] K) :=
  Ring.KrullDimLE.nilradical_eq_maximalIdeal _

/-- The maximal ideal of the base change of a finite purely inseparable extension to a field is
nilpotent. -/
theorem isNilpotent_maximalIdeal_tensorProduct [IsPurelyInseparable k K] [FiniteDimensional k K] :
    IsNilpotent (maximalIdeal (L ⊗[k] K)) := by
  have : IsArtinianRing (L ⊗[k] K) := IsArtinianRing.of_finite L (L ⊗[k] K)
  rw [← nilradical_tensorProduct]
  exact IsArtinianRing.isNilpotent_nilradical (L ⊗[k] K)

/-- The filtration of $`1 + \mathfrak{m}` by the principal unit groups of the powers of the maximal
ideal $`\mathfrak{m}` of $`L \otimes_{k} K` reaches the trivial group, for a finite purely
inseparable extension $`K / k`. -/
theorem exists_principalUnitGroup_pow_maximalIdeal_tensorProduct_eq_bot [IsPurelyInseparable k K]
    [FiniteDimensional k K] :
    ∃ n : ℕ, (maximalIdeal (L ⊗[k] K) ^ n).principalUnitGroup = ⊥ := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal_tensorProduct k K L
  exact ⟨n, by rw [hn, Ideal.zero_eq_bot, Ideal.principalUnitGroup_bot]⟩

variable {k K L}

/-- For a purely inseparable extension $`K / k` and a {lean}`k`-embedding $`\iota : K \to L`, the
kernel of multiplication $`L \otimes_{k} K \to L`, $`a \otimes x \mapsto a \iota(x)`, is the maximal
ideal. In particular the residue field of $`L \otimes_{k} K` is {lean}`L`. -/
theorem ker_productLeftAlgHom [IsPurelyInseparable k K] (ι : K →ₐ[k] L) :
    RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L L) ι : L ⊗[k] K →+* L) =
      maximalIdeal (L ⊗[k] K) :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨a ⊗ₜ 1, by simp⟩)

variable (k K L) in
/-- The maximal ideal of $`L \otimes_{k} K` has dimension $`[K : k] - 1` over {lean}`L`, for a
finite purely inseparable extension $`K / k` that embeds into {lean}`L`. -/
theorem finrank_maximalIdeal_tensorProduct_add_one [IsPurelyInseparable k K]
    [FiniteDimensional k K] [Nonempty (K →ₐ[k] L)] :
    Module.finrank L ((maximalIdeal (L ⊗[k] K)).restrictScalars L) + 1 = Module.finrank k K := by
  let ι : K →ₐ[k] L := Classical.arbitrary _
  let φ := (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L L) ι).toLinearMap
  have hker : LinearMap.ker φ = (maximalIdeal (L ⊗[k] K)).restrictScalars L := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, ← ker_productLeftAlgHom ι,
      RingHom.mem_ker]
    rfl
  have hrange : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr fun a ↦ ⟨a ⊗ₜ 1, by simp [φ]⟩
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hrange, finrank_top, Module.finrank_self, Module.finrank_baseChange] at h
  omega

variable (k K L) in
/-- For a nontrivial finite purely inseparable extension $`K / k` that embeds into a field
{lean}`L`, the ring $`L \otimes_{k} K` is not reduced: its maximal ideal is nonzero, and consists of
nilpotents. -/
theorem not_isReduced_tensorProduct [IsPurelyInseparable k K] [FiniteDimensional k K]
    [Nonempty (K →ₐ[k] L)] (hK : 1 < Module.finrank k K) : ¬ IsReduced (L ⊗[k] K) := by
  have hfin := finrank_maximalIdeal_tensorProduct_add_one k K L
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p :=
    (maximalIdeal (L ⊗[k] K)).restrictScalars L) fun h ↦ by
      rw [h, finrank_bot] at hfin
      omega
  rw [Submodule.restrictScalars_mem, ← nilradical_tensorProduct, mem_nilradical] at hx
  exact fun h ↦ hx0 (h.eq_zero x hx)

/-- For a purely inseparable extension $`K / k` and a {lean}`k`-embedding $`\iota : K \to L`, the
kernel of multiplication $`(L \otimes_{k} K)^x \to L^x` on units is the principal unit group
$`1 + \mathfrak{m}` of the maximal ideal. -/
theorem ker_unitsMap_productLeftAlgHom [IsPurelyInseparable k K] (ι : K →ₐ[k] L) :
    (Units.map ((Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L L) ι :
        L ⊗[k] K →+* L)).toMonoidHom).ker =
      (maximalIdeal (L ⊗[k] K)).principalUnitGroup := by
  rw [← ker_productLeftAlgHom ι]
  exact (Ideal.principalUnitGroup_ker _).symm

/-- For a purely inseparable extension $`K / k` and a {lean}`k`-embedding $`\iota : K \to L`, the
units of $`L \otimes_{k} K` modulo the principal unit group $`1 + \mathfrak{m}` of the maximal ideal
are $`L^x`, through multiplication $`a \otimes x \mapsto a \iota(x)`, which on units is split by the
inclusion of {lean}`L`. -/
noncomputable def unitsTensorProductQuotientEquiv [IsPurelyInseparable k K] (ι : K →ₐ[k] L) :
    (L ⊗[k] K)ˣ ⧸ (maximalIdeal (L ⊗[k] K)).principalUnitGroup ≃* Lˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_unitsMap_productLeftAlgHom ι).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun v ↦
      ⟨Units.map (algebraMap L (L ⊗[k] K)).toMonoidHom v, Units.ext <| by simp⟩)

@[simp]
theorem unitsTensorProductQuotientEquiv_mk [IsPurelyInseparable k K] (ι : K →ₐ[k] L)
    (u : (L ⊗[k] K)ˣ) :
    unitsTensorProductQuotientEquiv ι u =
      Units.map ((Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L L) ι :
        L ⊗[k] K →+* L)).toMonoidHom u := by
  rw [unitsTensorProductQuotientEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ u

end TauCeti.IsPurelyInseparable
