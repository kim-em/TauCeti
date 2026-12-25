/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.StdBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely supported functions and all functions

A function $`\alpha \to M` lies in the range of the $`R`-linear coercion
{name}`Finsupp.lcoeFun` from $`\alpha \to_0 M` to $`\alpha \to M` exactly when its support is finite
({forward}`Finsupp.mem_range_lcoeFun_iff`). On a finite type, the linear combination of the standard
basis {name}`Pi.basisFun` with coefficients $`c` is $`c` itself
({forward}`Finsupp.linearCombination_basisFun`).

A linear map $`\psi : X^F \to X` on the functions on a finite set $`F \subseteq \Gamma`, written as
the $`\operatorname{End}_R X`-valued finitely supported function
$`\sum_{j \in F} \delta_j \cdot (\psi \circ \iota_j)` on $`\Gamma`, sends a function
$`c : \Gamma \to X` to $`\psi (c|_F)` under {name}`Finsupp.linearCombination`
({forward}`Finsupp.linearCombination_sum_single_comp_single`).
-/

public section

namespace Finsupp

variable {α M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A function lies in the range of {name}`Finsupp.lcoeFun` exactly when its support is finite. -/
theorem mem_range_lcoeFun_iff {x : α → M} :
    x ∈ LinearMap.range (lcoeFun (R := R)) ↔ x.support.Finite := by
  refine ⟨?_, fun h ↦ ⟨ofSupportFinite x h, rfl⟩⟩
  rintro ⟨f, rfl⟩
  simp [fun_support_eq]

/-- On a finite type, the linear combination of the standard basis vectors {name}`Pi.single` applied
to $`i` and $`1` with coefficients {lean}`c` is the function {lean}`c`. -/
@[simp]
theorem linearCombination_basisFun [Finite α] (c : α →₀ R) :
    linearCombination R (Pi.basisFun R α) c = c := by
  conv_lhs => rw [show c = (Pi.basisFun R α).repr c from
    Finsupp.ext fun x ↦ (Pi.basisFun_repr R α c x).symm]
  exact (Pi.basisFun R α).linearCombination_repr _

/-- A linear map $`\psi : X^F \to X` on the functions on a finite set $`F \subseteq \Gamma`, written
as the $`\operatorname{End}_R X`-valued finitely supported function
$`\sum_{j \in F} \delta_j \cdot (\psi \circ \iota_j)` on {lean}`Γ`, sends a function
$`c : \Gamma \to X` to $`\psi (c|_F)` under {name}`Finsupp.linearCombination`. -/
theorem linearCombination_sum_single_comp_single {Γ X : Type*} [AddCommMonoid X] [Module R X]
    [DecidableEq Γ] (F : Finset Γ) (ψ : (F → X) →ₗ[R] X) (c : Γ → X) :
    linearCombination (Module.End R X) c
      (∑ j : F, single (j : Γ) (ψ ∘ₗ LinearMap.single R (fun _ ↦ X) j)) =
        ψ (LinearMap.funLeft R X (↑) c) := by
  calc _ = ∑ j : F, ψ (Pi.single j (c j)) := by simp [linearCombination_single]
    _ = ψ (LinearMap.funLeft R X (↑) c) := by
      rw [← map_sum]
      congr 1
      ext j
      simp [LinearMap.funLeft_apply]

end Finsupp
