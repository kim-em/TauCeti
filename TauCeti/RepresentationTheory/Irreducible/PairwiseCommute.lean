/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import scripts.DocRoles

set_option doc.verso true

/-!
# Irreducible representations with commuting operators

A finite-dimensional irreducible representation whose operators $`\rho g` commute pairwise and have
all their eigenvalues in the base field is a line: the operators have a common eigenvector
({name}`TauCeti.exists_jointEigenvector_of_pairwise_commute`), whose line is a nonzero
subrepresentation ({name}`Representation.isAtom_lineSubrepresentation`), hence everything. For a
commutative monoid over an algebraically closed field this is Mathlib's
{name}`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`; here the field is arbitrary
and only the operators are required to commute.

The result cannot sit next to {name}`Representation.lineSubrepresentation` in
{module}`TauCeti.RepresentationTheory.Subrepresentation.Eigenvector`, because
{module}`TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists` imports that file transitively.

## Main results

* {forward}`Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute`: a finite-dimensional
  irreducible representation whose operators commute and have all their eigenvalues in $`k` is a
  line.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V}

/-- *An irreducible representation with commuting triangularizable operators is a line.* If the
operators $`\rho g` of a finite-dimensional irreducible representation commute pairwise and all
their eigenvalues lie in {lean}`k`, the representation is one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute (h : ρ.IsIrreducible)
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g'))
    (htri : ∀ g, ⨆ μ, Module.End.maxGenEigenspace (ρ g) μ = ⊤) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨χ, v, hv, hχ⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute (fun g ↦ ρ g) hc htri
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦
    ⟨χ g, Module.End.mem_eigenspace_iff.1 (hχ g)⟩

end Representation
