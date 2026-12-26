/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.LocallyConstant.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally constant families of finitely supported functions as linear maps

Let $`\iota` be a finite discrete space and $`X` a topological space. A locally constant function
from $`X` to the finitely supported functions from $`\iota` to $`R` is the same as an $`R`-linear
map from the locally constant functions $`\iota \to R` to the locally constant functions $`X \to R`:
a family $`\varphi` sends $`f` to $`x \mapsto \sum_i \varphi(x)(i) \cdot f(i)`, and a linear map
$`L` is recovered from its values on the indicator functions of the points of $`\iota`
({forward}`TauCeti.locallyConstantFinsuppLinearEquiv`). The index type of the finitely supported
functions is allowed to differ from $`\iota` by an equivalence, so that it can be a universe lift of
$`\iota`. The equivalence is natural in $`X`
({forward}`TauCeti.locallyConstantFinsuppLinearEquiv_comap`) and in $`\iota`
({forward}`TauCeti.locallyConstantFinsuppLinearEquiv_map_mapDomain`).

When $`X` is compact Hausdorff and $`T` is a finite set, the left-hand side is the module of
sections over $`X` of the discrete condensed module $`R[T]`. The equivalence thus identifies $`R[T]`
with the dual of the locally constant functions on $`T`, which is the finite case of the description
of {name (scope := "Mathlib.Condensed.Solid")}`Condensed.profiniteSolid` applied to $`R` (informally
$`R[S]^{\mathrm{solid}}`) on profinite sets $`S`.
-/

public section

namespace TauCeti

open LocallyConstant

variable (R : Type*) [CommSemiring R] (X : Type*) [TopologicalSpace X]
  {ι κ : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [Finite κ] (e : κ ≃ ι)

/-- For a finite discrete space {lean}`ι` and an equivalence $`e : \kappa \simeq \iota`, locally
constant maps {lean}`X → (κ →₀ R)` are the same as {lean}`R`-linear maps
{lean}`LocallyConstant ι R →ₗ[R] LocallyConstant X R`. A family $`\varphi` sends $`f` to
$`x \mapsto \sum_k \varphi(x)(k) \cdot f(e(k))`; the inverse records the values of a linear map on
the indicator functions of the points of {lean}`ι`. -/
noncomputable def locallyConstantFinsuppLinearEquiv :
    LocallyConstant X (κ →₀ R) ≃ₗ[R] (LocallyConstant ι R →ₗ[R] LocallyConstant X R) where
  toFun φ :=
    { toFun f := φ.map (Finsupp.linearCombination R (f ∘ e))
      map_add' f g := by
        ext x
        simp [Finsupp.linearCombination_apply, mul_add, Finsupp.sum_add]
      map_smul' r f := by
        ext x
        simp [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm] }
  map_add' φ ψ := by ext f x; simp
  map_smul' r φ := by ext f x; simp
  invFun L := (unflip fun k ↦ L (charFn R (isClopen_discrete {e k}))).map
    (Finsupp.linearEquivFunOnFinite R R κ).symm
  left_inv φ := by
    classical
    let := Fintype.ofFinite κ
    ext x k
    simp [unflip, Finsupp.linearCombination_apply, Finsupp.sum_fintype, coe_charFn,
      Pi.single_apply]
  right_inv L := by
    classical
    let := Fintype.ofFinite κ
    ext f x
    -- Expand `f` in the basis of indicator functions of the points of `ι`.
    have hf : f = ∑ k, f (e k) • charFn R (isClopen_discrete {e k}) := by
      ext i
      obtain ⟨j, rfl⟩ := e.surjective i
      simp [coe_charFn, Pi.single_apply]
    conv_rhs => rw [hf]
    simp [unflip, Finsupp.linearCombination_apply, Finsupp.sum_fintype, mul_comm]

@[simp]
lemma locallyConstantFinsuppLinearEquiv_apply_apply (φ : LocallyConstant X (κ →₀ R))
    (f : LocallyConstant ι R) :
    locallyConstantFinsuppLinearEquiv R X e φ f = φ.map (Finsupp.linearCombination R (f ∘ e)) :=
  (rfl)

/-- The {lean}`k`-th coefficient at {lean}`x` of the family corresponding to a linear map {lean}`L`
is the value at {lean}`x` of {lean}`L` on the indicator function of the point {lean}`e k`. -/
@[simp]
lemma locallyConstantFinsuppLinearEquiv_symm_apply_apply_apply
    (L : LocallyConstant ι R →ₗ[R] LocallyConstant X R) (x : X) (k : κ) :
    (locallyConstantFinsuppLinearEquiv R X e).symm L x k =
      L (charFn R (isClopen_discrete {e k})) x :=
  (rfl)

/-- {name}`locallyConstantFinsuppLinearEquiv` is natural in {lean}`X`: pulling a family back along
$`g : X \to Y` postcomposes the corresponding linear map with the pullback along {lean}`g`. -/
lemma locallyConstantFinsuppLinearEquiv_comap {Y : Type*} [TopologicalSpace Y] (g : C(X, Y))
    (φ : LocallyConstant Y (κ →₀ R)) (f : LocallyConstant ι R) :
    locallyConstantFinsuppLinearEquiv R X e (φ.comap g) f =
      (locallyConstantFinsuppLinearEquiv R Y e φ f).comap g := by
  ext x
  simp

/-- {name}`locallyConstantFinsuppLinearEquiv` is natural in {lean}`ι`: if $`h : \kappa \to \kappa'`
covers a continuous map $`g : \iota \to \iota'`, pushing the coefficients of a family forward along
{lean}`h` precomposes the corresponding linear map with the pullback along {lean}`g`. -/
lemma locallyConstantFinsuppLinearEquiv_map_mapDomain {ι' κ' : Type*} [TopologicalSpace ι']
    [DiscreteTopology ι'] [Finite κ'] (e' : κ' ≃ ι') (h : κ → κ') (g : C(ι, ι'))
    (hg : ∀ k, e' (h k) = g (e k)) (φ : LocallyConstant X (κ →₀ R)) (f : LocallyConstant ι' R) :
    locallyConstantFinsuppLinearEquiv R X e' (φ.map (Finsupp.mapDomain h)) f =
      locallyConstantFinsuppLinearEquiv R X e φ (f.comap g) := by
  ext x
  simp only [locallyConstantFinsuppLinearEquiv_apply_apply, map_apply, Function.comp_apply]
  rw [Finsupp.linearCombination_mapDomain]
  congr 2
  ext k
  simp [hg]

end TauCeti
