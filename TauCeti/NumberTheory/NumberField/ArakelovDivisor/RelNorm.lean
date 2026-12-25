/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of Arakelov divisors along an extension of number fields

Let $`L / K` be an extension of number fields. The *norm* (or push-forward along
$`\operatorname{Spec} \mathcal{O} L \to \operatorname{Spec} \mathcal{O} K`) of an Arakelov divisor
$`D = (\mathfrak{a}, \lambda)` of $`L` is the Arakelov divisor
$`N_{L/K} D = (N_{L/K} \mathfrak{a}, v \mapsto \sum_{w \mid v} \lambda_w)` of $`K`: its finite part
is the relative norm of the fractional ideal $`\mathfrak{a}` ({name}`FractionalIdeal.relNorm`), and
its archimedean coefficient at an infinite place $`v` of $`K` is the sum of the coefficients of $`D`
at the infinite places $`w` of $`L` above $`v`. On the hermitian line $`O(D)`, whose metric at $`w`
is $`e^{-\lambda_w / \operatorname{mult}(w)} |\cdot|_w`, this is the norm of hermitian lines, whose
metric at an embedding $`\sigma` of $`K` is the product of the metrics at the embeddings of $`L`
above $`\sigma`: a place $`w \mid v` contributes $`\operatorname{mult}(w) / \operatorname{mult}(v)`
such embeddings.

The norm sends the principal divisor $`(f)` of $`f \in L^x` to the principal divisor $`(N_{L/K} f)`.
At the finite places this is $`N_{L/K}((f)) = (N_{L/K} f)`, and at an infinite place $`v` it is the
local norm formula
$`\prod_{w \mid v} |f|_w^{\operatorname{mult}(w)} = |N_{L/K} f|_v^{\operatorname{mult}(v)}`
({name}`NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`). So the norm descends to
a homomorphism of compactified Picard groups
$`\operatorname{Pic}^{\mathcal{O} L} \to \operatorname{Pic}^{\mathcal{O} K}`, Gillet–Soulé's proper
push-forward on $`\widehat{CH}^1`. It preserves the Arakelov degree, because the relative ideal norm
preserves the absolute norm and every infinite place of $`L` lies over exactly one place of $`K`,
and it is compatible with the relative norm of ideal classes.

## Main definitions

* {forward}`TauCeti.ArakelovDivisor.relNorm` $`K`: the norm
  $`\operatorname{Div}^{\mathcal{O} L} \to \operatorname{Div}^{\mathcal{O} K}`.
* {forward}`TauCeti.ArakelovPicardGroup.relNorm` $`K`: the norm
  $`\operatorname{Pic}^{\mathcal{O} L} \to \operatorname{Pic}^{\mathcal{O} K}`.

## Main results

* {forward}`TauCeti.ArakelovDivisor.relNorm_principal`: $`N_{L/K} (f) = (N_{L/K} f)`.
* {forward}`TauCeti.ArakelovDivisor.degree_relNorm`,
  {forward}`TauCeti.ArakelovPicardGroup.degree_relNorm`: $`\deg^{N_{L/K} D} = \deg^D`.
* {forward}`TauCeti.ArakelovPicardGroup.toClassGroup_relNorm`: the norm on
  $`\operatorname{Pic}^{\mathcal{O} L}` lies over the relative norm {name}`ClassGroup.relNorm` of
  ideal classes.
* {forward}`TauCeti.ArakelovDivisor.relNorm_relNorm`,
  {forward}`TauCeti.ArakelovPicardGroup.relNorm_relNorm`: transitivity
  $`N_{L/K} \circ N_{M/L} = N_{M/K}` in a tower of number fields $`M / L / K`.

## References

* H. Gillet, C. Soulé, _Arithmetic intersection theory_, Publ. Math. IHÉS 72 (1990), §3.6,
  Theorem 3.6.1.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

namespace ArakelovDivisor

variable (K) in
open Classical in
/-- The *norm*
$`N_{L/K} (\mathfrak{a}, \lambda) = (N_{L/K} \mathfrak{a}, v \mapsto \sum_{w \mid v} \lambda_w)` of
an Arakelov divisor of {lean}`L` along the extension of number fields $`L / K`: the relative norm of
the finite part, and at each infinite place $`v` of {lean}`K` the sum of the archimedean
coefficients at the places of {lean}`L` above $`v`. It is the push-forward of Arakelov divisors
along $`\operatorname{Spec} \mathcal{O} L \to \operatorname{Spec} \mathcal{O} K`. -/
def relNorm : ArakelovDivisor L →+ ArakelovDivisor K where
  toFun D := ⟨FractionalIdeal.relNorm (𝓞 K) K D.finitePart,
    fun v ↦ ∑ w with w.comap (algebraMap K L) = v, D.infinitePart w⟩
  map_zero' := by
    ext1
    · simp
    · ext v
      simp
  map_add' D D' := by
    ext1
    · simp
    · ext v
      simp [Finset.sum_add_distrib]

@[simp] theorem finitePart_relNorm (D : ArakelovDivisor L) :
    (relNorm K D).finitePart =
      FractionalIdeal.relNorm (𝓞 K) K D.finitePart :=
  (rfl)

@[simp] theorem infinitePart_relNorm [DecidableEq (InfinitePlace K)] (D : ArakelovDivisor L)
    (v : InfinitePlace K) :
    (relNorm K D).infinitePart v = ∑ w with w.comap (algebraMap K L) = v, D.infinitePart w := by
  simp only [relNorm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  -- The two sides differ only in the decidability instance of the filter.
  convert rfl

/-- The norm of a divisor $`(\mathfrak{a}, 0)` with no archimedean part is
$`(N_{L/K} \mathfrak{a}, 0)`. -/
@[simp] theorem relNorm_ofFinitePart (𝔞 : Additive (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    relNorm K (ofFinitePart L 𝔞) = ofFinitePart K
      (Additive.ofMul (FractionalIdeal.relNorm (𝓞 K) K 𝔞.toMul)) := by
  classical
  ext1
  · simp
  · ext v
    simp

/-- The norm of a divisor $`(\mathcal{O} L, \lambda)` supported at infinity is
$`(\mathcal{O} K, v \mapsto \sum_{w \mid v} \lambda_w)`. -/
@[simp] theorem relNorm_ofInfinitePart [DecidableEq (InfinitePlace K)]
    (l : InfinitePlace L → ℝ) :
    relNorm K (ofInfinitePart L l) =
      ofInfinitePart K fun v ↦ ∑ w with w.comap (algebraMap K L) = v, l w := by
  ext1
  · simp
  · ext v
    simp

/-- *The norm preserves the Arakelov degree*: $`\deg^{N_{L/K} D} = \deg^D`. The relative norm of a
fractional ideal has the same absolute norm, and grouping the infinite places of {lean}`L` by the
place of {lean}`K` below them leaves the sum of the archimedean coefficients unchanged. -/
@[simp] theorem degree_relNorm (D : ArakelovDivisor L) :
    degree K (relNorm K D) = degree L D := by
  classical
  rw [degree_apply, degree_apply, finitePart_relNorm, absNorm_relNorm]
  simp only [infinitePart_relNorm]
  exact congrArg _ (Finset.sum_fiberwise _ _ _)

/-- *The norm of a principal divisor is principal*: $`N_{L/K} (f) = (N_{L/K} f)` for $`f \in L^x`.
At the finite places this is the relative norm of a principal fractional ideal, and at an infinite
place $`v` of {lean}`K` it is the local norm formula
$`\prod_{w \mid v} |f|_w^{\operatorname{mult}(w)} = |N_{L/K} f|_v^{\operatorname{mult}(v)}`.
-/
@[simp] theorem relNorm_principal (f : Additive Lˣ) :
    relNorm K (principal L f) =
      principal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) f.toMul)) := by
  classical
  ext1
  · simp
  · ext v
    have hf : (f.toMul : L) ≠ 0 := f.toMul.ne_zero
    have hplaces : (v.placesOver L).toFinset =
        Finset.univ.filter fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v := by
      ext w
      simp [liesOver_iff_comap_eq]
    -- Take logarithms in the local norm formula `∏_{w ∣ v} |f|_w ^ mult(w) = |N f|_v ^ mult(v)`.
    have h := congrArg Real.log (prod_placesOver_pow_mult_eq_apply_norm v (f.toMul : L))
    rw [Real.log_prod fun w _ ↦ pow_ne_zero _ (pos_iff.mpr hf).ne', Real.log_pow, hplaces] at h
    simp only [Real.log_pow] at h
    simp [infinitePart_relNorm, Finset.sum_neg_distrib, h]

/-- *Transitivity of the norm* in a tower of number fields $`M / L / K`:
$`N_{L/K} (N_{M/L} D) = N_{M/K} D`. On finite parts this is the transitivity of the relative norm of
fractional ideals, and at an infinite place $`v` of {lean}`K` both sides sum the coefficients of
{lean}`D` over the places of {lean}`M` above $`v`, grouped on the left by the place of {lean}`L`
below them. -/
@[simp] theorem relNorm_relNorm {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (D : ArakelovDivisor M) :
    relNorm K (relNorm L D) = relNorm K D := by
  classical
  ext1
  · simp only [finitePart_relNorm]
    exact FractionalIdeal.relNorm_relNorm _
  · ext v
    simp only [infinitePart_relNorm]
    -- Group the places `w` of `M` over `v` by the place `w|_L` of `L` below them.
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace M ↦ w.comap (algebraMap L M))
      (t := Finset.univ.filter fun u : InfinitePlace L ↦ u.comap (algebraMap K L) = v)]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      rw [Finset.mem_filter] at hu
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      rw [IsScalarTower.algebraMap_eq K L M, comap_comp, h, hu.2]
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, by rw [← comap_comp, ← IsScalarTower.algebraMap_eq K L M, hw.2]⟩

end ArakelovDivisor

namespace ArakelovPicardGroup

open ArakelovDivisor

variable (K) in
/-- The *norm* $`\operatorname{Pic}^{\mathcal{O} L} \to \operatorname{Pic}^{\mathcal{O} K}` of
classes of Arakelov divisors along the extension of number fields $`L / K`, induced by
{name}`TauCeti.ArakelovDivisor.relNorm`, which sends principal divisors to principal divisors
({name}`TauCeti.ArakelovDivisor.relNorm_principal`). In Gillet–Soulé's language it is the proper
push-forward
$`\widehat{CH}^1(\operatorname{Spec} \mathcal{O} L) \to \widehat{CH}^1(\operatorname{Spec} \mathcal{O} K)`.
-/
def relNorm : ArakelovPicardGroup L →+ ArakelovPicardGroup K :=
  QuotientAddGroup.map _ _ (ArakelovDivisor.relNorm K) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (relNorm_principal f).symm⟩

@[simp] theorem relNorm_mk (D : ArakelovDivisor L) :
    relNorm K (mk L D) = mk K (ArakelovDivisor.relNorm K D) := by
  rw [← coe_eq_mk, ← coe_eq_mk]
  exact QuotientAddGroup.map_mk _ _ (ArakelovDivisor.relNorm K) _ D

/-- *The norm preserves the Arakelov degree* of classes of Arakelov divisors. -/
@[simp] theorem degree_relNorm (P : ArakelovPicardGroup L) :
    degree K (relNorm K P) = degree L P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, degree_mk, degree_mk, ArakelovDivisor.degree_relNorm]

/-- *Transitivity of the norm* of classes of Arakelov divisors in a tower of number fields
$`M / L / K`. -/
@[simp] theorem relNorm_relNorm {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (P : ArakelovPicardGroup M) :
    relNorm K (relNorm L P) = relNorm K P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, relNorm_mk, relNorm_mk, ArakelovDivisor.relNorm_relNorm]

/-- The norm of a class of Arakelov divisors lies over the relative norm of ideal classes: the
ideal class of $`N_{L/K} D` is the relative norm of the ideal class of $`D`. -/
@[simp] theorem toClassGroup_relNorm (P : ArakelovPicardGroup L) :
    toClassGroup K (relNorm K P) =
      Additive.ofMul (ClassGroup.relNorm (𝓞 K) (toClassGroup L P).toMul) := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, toClassGroup_mk, toClassGroup_mk, toMul_ofMul, ClassGroup.relNorm_mk (K := K),
    finitePart_relNorm]

end ArakelovPicardGroup

end TauCeti
