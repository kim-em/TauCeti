/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Eigenspace.Involution
public import TauCeti.RepresentationTheory.OfGL

import TauCeti.LinearAlgebra.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint invariants of an involution

Let $`\rho`, a group homomorphism from $`G` to $`GL_n(K)`, be a representation over a field in which
$`2` is invertible and let $`c \in G` act by an involution, $`\rho(c)^2 = 1`, with
$`\pm1`-eigenspaces of dimensions $`a` and $`b`. The invariants of the cyclic group
$`\langle c\rangle` in the adjoint representation $`ad \rho` on $`n \times n` matrices are the
matrices commuting with $`\rho(c)`, so

* $`h^0(\langle c\rangle, ad \rho) = a^2 + b^2`, and
* $`h^0(\langle c\rangle, ad^0 \rho) = a^2 + b^2 - 1`, where $`ad^0 \rho` is the subspace of
  trace-zero matrices.

When $`\rho` is a Galois representation of a number field and $`c` is a complex conjugation, these
are the local terms $`h^0(G_v, ad \rho)` and $`h^0(G_v, ad^0 \rho)` at the real place $`v`, which
enter the Greenberg–Wiles formula and the numerical coincidence of Taylor–Wiles patching. No
hypothesis on the characteristic beyond $`2 \ne 0` is needed: in particular the trace-zero count
does not divide by $`n`.

## Main results

* {forward}`TauCeti.involutive_ofGL`: $`c` acts on $`n \to K` by an involution when
  $`\rho(c)^2 = 1`.
* {forward}`TauCeti.mem_invariants_adRepresentation_zpowers_iff`: a matrix is invariant under
  $`\langle c\rangle` in $`ad \rho` exactly when it commutes with $`\rho(c)`.
* {forward}`TauCeti.finrank_invariants_adRepresentation_zpowers`:
  $`h^0(\langle c\rangle, ad \rho) = a^2 + b^2`.
* {forward}`TauCeti.finrank_invariants_adRepresentation_zpowers_inf_ker_trace`:
  $`h^0(\langle c\rangle, ad^0 \rho) = a^2 + b^2 - 1`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), §8.4.
-/

public section

open Matrix Module Representation

namespace TauCeti

variable {K G n : Type*} [Group G] [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing K]

/-- A matrix is fixed by the cyclic group $`\langle c\rangle` in the adjoint representation exactly
when it commutes with $`\rho(c)`. -/
theorem mem_invariants_adRepresentation_zpowers_iff (ρ : G →* GL n K) (c : G)
    (X : Matrix n n K) :
    X ∈ invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) ↔
      Commute (ρ c : Matrix n n K) X := by
  rw [mem_invariants]
  constructor
  · intro h
    have hc := h ⟨c, Subgroup.mem_zpowers c⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, adRepresentation_apply] at hc
    rw [Commute, SemiconjBy]
    nth_rw 2 [← hc]
    rw [Matrix.mul_assoc _ _ (ρ c : Matrix n n K), Units.inv_mul, Matrix.mul_one]
  · rintro h ⟨g, k, rfl⟩
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, adRepresentation_apply, map_zpow,
      ((Commute.units_zpow_right h.symm k).symm).eq, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]

/-- {lean}`c` acts on $`n \to K` by an involution when $`\rho(c)` squares to $`1`. -/
theorem involutive_ofGL {ρ : G →* GL n K} {c : G} (hc : ρ c * ρ c = 1) :
    Function.Involutive (ofGL ρ c) := fun y ↦ by
  simp [ofGL_apply, Matrix.mulVec_mulVec, ← Units.val_mul, hc]

end CommRing

variable [Field K]

/-- The $`\langle c\rangle`-invariants of $`ad \rho` correspond, under
{name}`Matrix.toLinAlgEquiv'`, to the centralizer of the endomorphism {lean}`ofGL ρ c` by which
{lean}`c` acts on $`n \to K`. -/
private theorem invariants_adRepresentation_zpowers_eq_comap (ρ : G →* GL n K) (c : G) :
    invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) =
      (Subalgebra.toSubmodule (Subalgebra.centralizer K {ofGL ρ c})).comap
        (toLinAlgEquiv' (R := K) (n := n)).toLinearMap := by
  have hc : toLinAlgEquiv' (ρ c : Matrix n n K) = ofGL ρ c :=
    LinearMap.ext fun v ↦ by simp [toLinAlgEquiv'_apply, ofGL_apply]
  ext X
  rw [mem_invariants_adRepresentation_zpowers_iff, Submodule.mem_comap,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, AlgEquiv.toLinearMap_apply,
    ← commute_map_iff (toLinAlgEquiv' (R := K) (n := n)).injective, hc]
  simp only [Set.mem_singleton_iff, forall_eq, commute_iff_eq]

variable [Invertible (2 : K)]

/-- *$`h^0(\langle c\rangle, ad \rho)` for an involution.* If {lean}`c` acts on $`n \to K` by an
involution whose $`\pm1`-eigenspaces have dimensions $`a` and $`b`, the
$`\langle c\rangle`-invariants of the adjoint representation form a space of dimension $`a^2 + b^2`.
-/
theorem finrank_invariants_adRepresentation_zpowers (ρ : G →* GL n K) {c : G}
    (hc : ρ c * ρ c = 1) :
    finrank K ↥(invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype)) =
      finrank K (Module.End.eigenspace (ofGL ρ c) 1) ^ 2 +
        finrank K (Module.End.eigenspace (ofGL ρ c) (-1)) ^ 2 := by
  have hg := involutive_ofGL hc
  rw [invariants_adRepresentation_zpowers_eq_comap, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, Subalgebra.finrank_toSubmodule,
    Module.End.finrank_centralizer_of_involutive hg]

/-- *$`h^0(\langle c\rangle, ad^0 \rho)` for an involution.* If {lean}`c` acts on $`n \to K` by an
involution whose $`\pm1`-eigenspaces have dimensions $`a` and $`b`, the trace-zero
$`\langle c\rangle`-invariants of the adjoint representation form a space of dimension
$`a^2 + b^2 - 1`. At a real place of a number field, with {lean}`c` a complex conjugation, this is
the archimedean term $`h^0(G_v, ad^0 \rho)`. -/
theorem finrank_invariants_adRepresentation_zpowers_inf_ker_trace (ρ : G →* GL n K) {c : G}
    (hc : ρ c * ρ c = 1) :
    finrank K ↥(invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) ⊓
        LinearMap.ker (traceLinearMap n K K)) =
      finrank K (Module.End.eigenspace (ofGL ρ c) 1) ^ 2 +
        finrank K (Module.End.eigenspace (ofGL ρ c) (-1)) ^ 2 - 1 := by
  have hg := involutive_ofGL hc
  rw [invariants_adRepresentation_zpowers_eq_comap, ker_traceLinearMap_eq_comap_toLinAlgEquiv',
    ← Submodule.comap_inf, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    ← Module.End.finrank_centralizer_inf_ker_trace_of_involutive hg]

end TauCeti
