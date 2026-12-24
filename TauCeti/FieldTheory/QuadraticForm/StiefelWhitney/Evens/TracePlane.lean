/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# The transferred plane inside the separable closure

Let $`L/K` be a separable quadratic extension, let $`\sigma : L \to K^s` be a $`K`-embedding, and
choose $`s \in G_K` outside the subgroup fixing $`\sigma(L)`. For $`a \in L` and a square root
$`r^2 = \sigma(a)`, the map

```
φ(y) = (σ(y) r, s(σ(y) r))
```

realizes the transferred quadratic plane $`y \mapsto \operatorname{Tr}_{L/K}(a y^2)` inside
$`(K^s)^2`: its standard dot product satisfies

```
φ(y) · φ(y') = Tr_{L/K}(a y y').
```

The two coordinates correspond to the two embeddings of the quadratic extension into $`K^s`, namely
$`\sigma` and $`s \circ \sigma`. This realization is the plane on which the induced Kummer
representation acts in the computation of the Evens norm of a Kummer class.

## Main definitions

* {forward}`TauCeti.kummerPoint`: the $`K`-linear map
  $`y \mapsto \varphi(y) = (\sigma(y) r, s(\sigma(y) r))` from $`L` to $`(K^s)^2`.

## Main results

* {forward}`TauCeti.kummerPoint_dotProduct`: the standard dot product on the image of $`\varphi` is
  the twisted trace pairing $`(y, y') \mapsto \operatorname{Tr}_{L/K}(a y y')`.

## References

* J.-P. Serre, _L'invariant de Witt de la forme Tr(x²)_, Comment. Math. Helv. *59* (1984),
  651–676, second proof of Théorème 1′.
* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. *78* (1984), 223–256, Lemme II.2.1.
-/

public section

noncomputable section

namespace TauCeti

universe u v

variable {K : Type u} [Field K]

/-- *The point of the transferred plane associated to $`y \in L`:*
$`\varphi(y) = (\sigma(y) r, s(\sigma(y) r)) \in (K^s)^2`, bundled as a {lean}`K`-linear map in
$`y`. When $`r^2 = \sigma(a)` and {lean}`s` represents the nontrivial coset of $`G_L` in $`G_K`, the
image of $`\varphi` carries the transferred form $`\operatorname{Tr}_*\langle a \rangle`. -/
def kummerPoint {L : Type v} [Field L] [Algebra K L]
    (σ : L →ₐ[K] SeparableClosure K) (r : SeparableClosure K) (s : AbsoluteGaloisGroup K) :
    L →ₗ[K] Fin 2 → SeparableClosure K where
  toFun y := ![σ y * r, s (σ y * r)]
  map_add' y y' := by
    ext i
    fin_cases i <;> simp [add_mul]
  map_smul' c y := by
    ext i
    fin_cases i <;> simp

section kummerPoint

variable {L : Type v} [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) (r : SeparableClosure K) (s : AbsoluteGaloisGroup K)

/-- {lean}`kummerPoint σ r s y` is the vector {lean}`![σ y * r, s (σ y * r)]`. -/
theorem kummerPoint_def (y : L) : kummerPoint σ r s y = ![σ y * r, s (σ y * r)] := by
  unfold kummerPoint
  rfl

/-- The first coordinate of {lean}`kummerPoint σ r s y` is $`\sigma(y) r`. -/
@[simp]
theorem kummerPoint_apply_zero (y : L) : kummerPoint σ r s y 0 = σ y * r := by
  simp [kummerPoint_def]

/-- The second coordinate of {lean}`kummerPoint σ r s y` is $`s(\sigma(y) r)`. -/
@[simp]
theorem kummerPoint_apply_one (y : L) : kummerPoint σ r s y 1 = s (σ y * r) := by
  simp [kummerPoint_def]

end kummerPoint

/-- *The transferred-plane identity:* if $`L/K` is separable quadratic, $`r^2 = \sigma(a)`, and
$`s \in G_K` does not fix $`\sigma(L)`, then
$`\varphi(y) \cdot \varphi(y') = \operatorname{Tr}_{L/K}(a y y')` after embedding into $`K^s`.

Thus the standard quadratic form on $`(K^s)^2`, restricted along $`y \mapsto \varphi(y)`, is the
scalar extension of the trace transfer of the line $`\langle a\rangle`. -/
theorem kummerPoint_dotProduct {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2)
    (a : L) (r : SeparableClosure K) (hr : r ^ 2 = σ a) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) (y y' : L) :
    kummerPoint σ r s y ⬝ᵥ kummerPoint σ r s y' =
      algebraMap K (SeparableClosure K) (Algebra.trace K L (a * y * y')) := by
  classical
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  let τ : L →ₐ[K] SeparableClosure K := s.toAlgHom.comp σ
  have hτσ : τ ≠ σ := by
    intro h
    apply hs
    rw [mem_galoisSubgroup_iff]
    intro z
    simpa only [τ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using DFunLike.congr_fun h z
  let ι : SeparableClosure K →ₐ[K] AlgebraicClosure K :=
    IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)
  let σ' : L →ₐ[K] AlgebraicClosure K := ι.comp σ
  let τ' : L →ₐ[K] AlgebraicClosure K := ι.comp τ
  have hστ : σ' ≠ τ' := by
    intro h
    apply hτσ
    apply DFunLike.ext _ _
    intro z
    apply ι.injective
    exact (DFunLike.congr_fun h z).symm
  have hcard : Fintype.card (L →ₐ[K] AlgebraicClosure K) = 2 := by
    simpa only [hdeg] using AlgHom.card K L (AlgebraicClosure K)
  have huniv : (Finset.univ : Finset (L →ₐ[K] AlgebraicClosure K)) = {σ', τ'} := by
    symm
    apply Finset.eq_univ_of_card
    simp [hστ, hcard]
  have htrace (z : L) :
      algebraMap K (SeparableClosure K) (Algebra.trace K L z) = σ z + τ z := by
    apply ι.injective
    calc
      ι (algebraMap K (SeparableClosure K) (Algebra.trace K L z)) =
          algebraMap K (AlgebraicClosure K) (Algebra.trace K L z) := by simp [ι]
      _ = ∑ ψ : L →ₐ[K] AlgebraicClosure K, ψ z :=
        trace_eq_sum_embeddings (AlgebraicClosure K)
      _ = σ' z + τ' z := by rw [huniv, Finset.sum_pair hστ]
      _ = ι (σ z + τ z) := by simp [σ', τ']
  rw [htrace]
  simp only [dotProduct, Fin.sum_univ_two, kummerPoint_apply_zero, kummerPoint_apply_one,
    map_mul, τ]
  have hr' : r * r = σ a := by simpa only [pow_two] using hr
  have hsr' : s r * s r = s (σ a) := by rw [← map_mul, hr']
  ring_nf at hr' hsr' ⊢
  rw [hr', hsr']
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  ring

end TauCeti
