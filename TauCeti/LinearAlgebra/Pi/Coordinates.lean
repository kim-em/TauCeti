/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Dimension.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear maps on a product along one coordinate

A nonzero $`\sigma`-semilinear map $`f` from a finite product $`\iota \to R` to $`M` is nonzero at
some coordinate vector. Setting one coordinate of its argument to $`t` adds $`\sigma t` times its
value at that coordinate vector to its value with the coordinate zeroed. Hence, over a semiring with
left-cancellative addition, replacing the coordinate $`i` of $`v` by the value $`f(v)` of a
semilinear functional $`f`, a $`\tau`-semilinear map from $`\iota \to R` to $`R` is injective if
$`t \mapsto \tau(t) \cdot f(\operatorname{Pi.single}(i, 1))` is injective, for a linear functional
if its coefficient $`f(\operatorname{Pi.single}(i, 1))` is right-regular. Forgetting the first
coordinate of {forward_lean}`Fin (n + 1) → R` has kernel the first coordinate axis. A tuple lies
in the kernel of the restriction $`v \mapsto v \circ f` exactly when it vanishes on the image of
$`f`, and over a division ring the tuples vanishing on the image of an injective map
$`f : \kappa \to \iota` of finite types form a subspace of codimension
$`\operatorname{card} \kappa`.

## Main results

* {forward}`LinearMap.exists_apply_single_ne_zero`: a nonzero semilinear map on a finite product
  $`\iota \to R` is nonzero at some coordinate vector.
* {forward}`LinearMap.apply_update_eq_add_smul`: for a $`\sigma`-semilinear map $`f` from
  $`\iota \to R` to $`M`, setting the coordinate $`i` of $`x` to $`t` adds to the value at $`x` with
  that coordinate zeroed $`\sigma t` times the value at the coordinate vector {name}`Pi.single`
  applied to $`i` and $`1`.
* {forward}`LinearMap.update_with_apply_injective`: over a semiring with left-cancellative addition,
  replacing one coordinate $`i` of $`v` by the value of a semilinear functional $`f`, a
  $`\tau`-semilinear map from $`\iota \to R` to $`R` is injective if
  $`t \mapsto \tau(t) \cdot f(\operatorname{Pi.single}(i, 1))` is injective; for a linear
  functional, if the coefficient $`f(\operatorname{Pi.single}(i, 1))` is right-regular.
* {forward}`LinearMap.ker_funLeft_succ`: forgetting the first coordinate of
  {forward_lean}`Fin (n + 1) → R` has kernel the first coordinate axis $`R`-span of
  {name}`Pi.single` applied to $`0` and $`1`.
* {forward}`LinearMap.mem_ker_funLeft`: a tuple lies in the kernel of $`v \mapsto v \circ f` exactly
  when it vanishes on the image of $`f`.
* {forward}`LinearMap.finrank_ker_funLeft_of_injective`: over a division ring, the kernel of the
  restriction $`v \mapsto v \circ f` along an injective map $`f : \kappa \to \iota` of finite types
  has dimension $`\operatorname{card} \iota - \operatorname{card} \kappa`.

These coordinate arguments are adapted from [KLS](https://github.com/human-ai-mathematics/kls-lean),
commit [65810c73f9dd7945fc646ab484cb19d673f5291d][klslean-65810c7],
formalization/FunctionalInequalities/Analysis/, files PiCoordinates.lean and
[Sard/CoordinateChange.lean][CoordinateChange].

[klslean-65810c7]: https://github.com/human-ai-mathematics/kls-lean/tree/65810c73f9dd7945fc646ab484cb19d673f5291d
[CoordinateChange]: https://github.com/human-ai-mathematics/kls-lean/blob/65810c73f9dd7945fc646ab484cb19d673f5291d/formalization/FunctionalInequalities/Analysis/Sard/CoordinateChange.lean
-/

public section

namespace LinearMap

variable {ι R S M : Type*} [DecidableEq ι] [Semiring R] [Semiring S] [AddCommMonoid M] [Module S M]
  {σ : R →+* S}

/-- A nonzero semilinear map on a finite product $`\iota \to R` is nonzero on some coordinate
vector. -/
theorem exists_apply_single_ne_zero [Finite ι] (f : (ι → R) →ₛₗ[σ] M) (hf : f ≠ 0) :
    ∃ i : ι, f (Pi.single i 1) ≠ 0 := by
  by_contra! h
  exact hf <| (Pi.basisFun R ι).ext fun i ↦ by simpa using h i

/-- The value of a semilinear map {lean}`f : (ι → R) →ₛₗ[σ] M` after setting the coordinate
{lean}`i` of {lean}`x` to {lean}`t` is its value with that coordinate set to zero, plus {lean}`σ t`
times its value at the coordinate vector {name}`Pi.single` applied to $`i` and $`1`. -/
theorem apply_update_eq_add_smul (f : (ι → R) →ₛₗ[σ] M) (x : ι → R) (i : ι) (t : R) :
    f (Function.update x i t) = f (Function.update x i 0) + σ t • f (Pi.single i 1) := by
  -- `Function.update_add` splits the update as `update x i 0 + update 0 i t`, and
  -- `update 0 i t` is `Pi.single i t = t • Pi.single i 1` by the definition of `Pi.single`.
  have hsplit : Function.update x i t = Function.update x i 0 + t • Pi.single i 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one, Pi.single]
    simpa using Function.update_add x 0 i 0 t
  simp [hsplit]

/-- Over a semiring with left-cancellative addition, replacing the coordinate {lean}`i` of $`v` by
the value $`f(v)` of a semilinear functional {lean}`f : (ι → R) →ₛₗ[τ] R` is injective when
$`t \mapsto \tau(t) \cdot c` is injective, where $`c` is {lean}`f (Pi.single i 1)`. For a
linear functional this says that $`c` is right-regular. -/
theorem update_with_apply_injective [IsLeftCancelAdd R] {τ : R →+* R} (f : (ι → R) →ₛₗ[τ] R)
    (i : ι) (hf : Function.Injective fun t ↦ τ t * f (Pi.single i 1)) :
    Function.Injective fun v ↦ Function.update v i (f v) := by
  intro v w h
  have hrest : Function.update v i 0 = Function.update w i 0 := by
    simpa only [Function.update_idem] using congrArg (fun x : ι → R ↦ Function.update x i 0) h
  -- Split off the coordinate `i` on both sides of `f v = f w` and cancel the common summand.
  have hsplit (x : ι → R) : f x = f (Function.update x i 0) + τ (x i) * f (Pi.single i 1) := by
    simpa only [Function.update_eq_self, smul_eq_mul] using apply_update_eq_add_smul f x i (x i)
  have hfvw : f v = f w := by simpa using congrFun h i
  rw [hsplit v, hsplit w, hrest] at hfvw
  have hvw : v i = w i := hf (add_left_cancel hfvw)
  calc v = Function.update (Function.update v i 0) i (v i) := by simp
    _ = w := by simp [hrest, hvw]

/-- *Forgetting the first coordinate has kernel the first coordinate axis.* The restriction
{lean}`fun v : Fin (n + 1) → R ↦ v ∘ Fin.succ` of {lean}`Fin (n + 1) → R` to the last {lean}`n`
coordinates has kernel {lean}`R ∙ (Pi.single 0 1 : Fin (n + 1) → R)`. -/
theorem ker_funLeft_succ {n : ℕ} :
    ker (funLeft R R (Fin.succ : Fin n → Fin (n + 1))) = R ∙ (Pi.single 0 1 : Fin (n + 1) → R) := by
  ext x
  rw [mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, funext fun i ↦ ?_⟩, ?_⟩
  · cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Fin.succ_ne_zero] using (congrFun hx j).symm
  · rintro ⟨a, rfl⟩
    funext j
    simp [funLeft_apply, Fin.succ_ne_zero]

omit [DecidableEq ι] in
/-- A tuple lies in the kernel of the restriction $`v \mapsto v \circ f` exactly when it vanishes on
the image of {lean}`f`. -/
theorem mem_ker_funLeft {κ : Type*} {f : κ → ι} {v : ι → M} :
    v ∈ ker (funLeft S M f) ↔ ∀ a, v (f a) = 0 := by
  simp [funext_iff, funLeft_apply]

omit [DecidableEq ι] in
/-- *Tuples vanishing on the image of an injective map.* Over a division ring, for an injective map
$`f : \kappa \to \iota` of finite types, the tuples $`v : \iota \to K` with $`v \circ f = 0` form a
subspace of dimension $`\operatorname{card} \iota - \operatorname{card} \kappa`. -/
theorem finrank_ker_funLeft_of_injective {K κ : Type*} [DivisionRing K] [Fintype ι] [Fintype κ]
    {f : κ → ι} (hf : Function.Injective f) :
    Module.finrank K (ker (funLeft K K f)) = Fintype.card ι - Fintype.card κ := by
  simpa only [Module.finrank_fintype_fun_eq_card] using
    finrank_ker_eq_sub_of_surjective (funLeft K K f) (funLeft_surjective_of_injective K K f hf)

end LinearMap
