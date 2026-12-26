/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.Compact.Semisimple
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Rational.Analytic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weyl's unitarian trick for the rational representations of $`\operatorname{GL} n \mathbb{C}`

A rational representation $`\rho` of $`\operatorname{GL} n \mathbb{C}` restricts, along the
inclusion the monoid homomorphism {name}`Unitary.toUnits` from $`U(n)` to
$`\operatorname{GL} n \mathbb{C}` of the unitary group, to a representation of the compact group
$`U(n)`. *Weyl's unitarian trick* is that nothing is lost in this restriction: a subspace is
$`\operatorname{GL} n \mathbb{C}`-invariant exactly when it is $`U(n)`-invariant, and a linear map
between two rational representations intertwines the $`\operatorname{GL} n \mathbb{C}`-actions
exactly when it intertwines the $`U(n)`-actions. Consequently a rational representation is
irreducible exactly when its restriction to $`U(n)` is, and, since every finite-dimensional
continuous representation of a compact group is completely reducible, every rational representation
of $`\operatorname{GL} n \mathbb{C}` is completely reducible.

The bridge between the two groups is that $`U(n)` is Zariski dense in
$`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.Matrix.GeneralLinearGroup.eq_of_mem_rationalFunctions_of_forall_unitary`), together
with the fact that every matrix coefficient $`g \mapsto f(\rho(g, w))` of a rational representation
is a rational function on $`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.IsRationalRep.dual_apply_mem_rationalFunctions`). If $`p` is $`U(n)`-invariant,
$`w \in p`, and $`f` is a linear functional vanishing on $`p`, the rational function
$`g \mapsto f(\rho(g, w))` vanishes on $`U(n)`, hence everywhere, so $`\rho g w \in p` for every
$`g`.

These are the inputs that let the compact-group theory of $`U(n)` (Haar averaging, Schur
orthogonality, the Weyl integration formula) be applied to the rational representations of
$`\operatorname{GL} n \mathbb{C}`. Complete reducibility in particular means that a rational
representation is a direct sum of irreducible ones, so that it is described by the multiplicities of
its irreducible constituents rather than by a composition series alone.

## Main results

* {forward}`TauCeti.IsRationalRep.apply_mem_of_forall_unitary`: a subspace invariant under the
  unitary group is invariant under $`\operatorname{GL} n \mathbb{C}`.
* {forward}`TauCeti.IsRationalRep.subrepresentationOrderIso`: the subrepresentations of $`\rho` are
  those of its restriction to $`U(n)`.
* {forward}`TauCeti.IsRationalRep.isIrreducible_comp_toUnits_iff`: $`\rho` is irreducible exactly
  when its restriction to $`U(n)` is.
* {forward}`TauCeti.IsRationalRep.isIntertwiningMap_of_comp_toUnits` and
  {forward}`TauCeti.IsRationalRep.intertwiningMapEquiv`: the intertwining maps between two rational
  representations are those between their restrictions to $`U(n)`.
* {forward}`TauCeti.IsRationalRep.nonempty_equiv_comp_toUnits_iff`: two rational representations are
  equivalent exactly when their restrictions to $`U(n)` are.
* {forward}`TauCeti.IsRationalRep.continuous_dual_apply_toUnits`: the restriction of a rational
  representation to $`U(n)` has continuous matrix coefficients.
* {forward}`TauCeti.IsRationalRep.isSemisimpleRepresentation`: *every rational representation of
  $`\operatorname{GL} n \mathbb{C}` is completely reducible.*
* {forward}`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`: rational
  representations whose characters agree on the diagonal torus are equivalent.

## References

* H. Weyl, _The Classical Groups_, Princeton University Press (1939), Chapter VIII, §11.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_ (2009), Section 2.4.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 9.3.
-/

public section

open TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

namespace IsRationalRep

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- *A subspace invariant under the unitary group is invariant under
$`\operatorname{GL} n \mathbb{C}`.* If {lean}`ρ` is rational and {lean}`p` is preserved by every
unitary matrix, then it is preserved by every invertible matrix: for $`w \in p` and a linear
functional $`f` vanishing on {lean}`p`, the rational function $`g \mapsto f(\rho(g, w))` vanishes on
the unitary group, hence everywhere. -/
theorem apply_mem_of_forall_unitary (h : IsRationalRep ρ) {p : Submodule ℂ W}
    (hp : ∀ u : Matrix.unitaryGroup (Fin n) ℂ, ∀ v ∈ p, ρ (Unitary.toUnits u) v ∈ p)
    (g : GL (Fin n) ℂ) {v : W} (hv : v ∈ p) : ρ g v ∈ p := by
  by_contra hgv
  obtain ⟨f, hf, hpf⟩ := p.exists_le_ker_of_notMem hgv
  refine hf (congrFun (eq_of_mem_rationalFunctions_of_forall_unitary
    (h.dual_apply_mem_rationalFunctions f v) (zero_mem _) fun u => ?_) g)
  exact hpf (hp u v hv)

/-- *The subrepresentations of a rational representation are those of its restriction to the unitary
group.* Restriction along {name}`Unitary.toUnits` keeps the underlying submodule, and every subspace
invariant under the unitary group is already invariant under $`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.IsRationalRep.apply_mem_of_forall_unitary`). -/
def subrepresentationOrderIso (h : IsRationalRep ρ) :
    Subrepresentation (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
      ≃o Subrepresentation ρ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g _ hv :=
        h.apply_mem_of_forall_unitary (fun u _ hw => S.apply_mem_toSubmodule u hw) g hv }
  invFun S := S.res Unitary.toUnits
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := by rfl

/-- The correspondence {name}`TauCeti.IsRationalRep.subrepresentationOrderIso` keeps the underlying
submodule. -/
@[simp]
theorem subrepresentationOrderIso_apply_toSubmodule (h : IsRationalRep ρ)
    (S : Subrepresentation
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))) :
    (h.subrepresentationOrderIso S).toSubmodule = S.toSubmodule :=
  (rfl)

/-- The inverse correspondence {name}`TauCeti.IsRationalRep.subrepresentationOrderIso` keeps the
underlying submodule. -/
@[simp]
theorem subrepresentationOrderIso_symm_apply_toSubmodule (h : IsRationalRep ρ)
    (S : Subrepresentation ρ) :
    (h.subrepresentationOrderIso.symm S).toSubmodule = S.toSubmodule :=
  (rfl)

/-- *A rational representation is irreducible exactly when its restriction to the unitary group
is.* -/
theorem isIrreducible_comp_toUnits_iff (h : IsRationalRep ρ) :
    Representation.IsIrreducible
        (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)) ↔
      ρ.IsIrreducible :=
  h.subrepresentationOrderIso.isSimpleOrder_iff

section Intertwining

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {σ : Representation ℂ (GL (Fin n) ℂ) W'}

/-- *A linear map between rational representations intertwining the unitary group intertwines
$`\operatorname{GL} n \mathbb{C}`.* For $`w` and a linear functional $`f`, the two rational
functions $`g \mapsto f(\varphi(\rho(g, w)))` and $`g \mapsto f(\sigma(g, \varphi(w)))` agree on the
unitary group, hence everywhere.
-/
theorem isIntertwiningMap_of_comp_toUnits (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    {φ : W →ₗ[ℂ] W'}
    (hφ : Representation.IsIntertwiningMap
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
      (σ.comp Unitary.toUnits) φ) :
    ρ.IsIntertwiningMap σ φ := by
  refine ⟨fun g w => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub, sub_eq_zero]
  refine congrFun (eq_of_mem_rationalFunctions_of_forall_unitary
    (hρ.dual_apply_mem_rationalFunctions (f ∘ₗ φ) w)
    (hσ.dual_apply_mem_rationalFunctions f (φ w)) fun u => ?_) g
  simpa using congrArg f (hφ.isIntertwining u w)

/-- *The intertwining maps between two rational representations are those between their
restrictions to the unitary group*, as a linear equivalence keeping the underlying linear map
({name}`TauCeti.IsRationalRep.isIntertwiningMap_of_comp_toUnits`). -/
noncomputable def intertwiningMapEquiv (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    Representation.IntertwiningMap
        (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
        (σ.comp Unitary.toUnits) ≃ₗ[ℂ] Representation.IntertwiningMap ρ σ where
  toFun φ := φ.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ σ
    (hρ.isIntertwiningMap_of_comp_toUnits hσ
      ⟨fun u w => by simpa using Representation.IntertwiningMap.isIntertwining _ _ φ u w⟩
      ).isIntertwining
  invFun φ := φ.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun u w => by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ φ (Unitary.toUnits u) w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence {name}`TauCeti.IsRationalRep.intertwiningMapEquiv` keeps the underlying
function. -/
@[simp]
theorem coe_intertwiningMapEquiv_apply (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (φ : Representation.IntertwiningMap
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
      (σ.comp Unitary.toUnits)) :
    ⇑(hρ.intertwiningMapEquiv hσ φ) = ⇑φ :=
  (rfl)

/-- The inverse of {name}`TauCeti.IsRationalRep.intertwiningMapEquiv` keeps the underlying function.
-/
@[simp]
theorem coe_intertwiningMapEquiv_symm_apply (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ)
    (φ : Representation.IntertwiningMap ρ σ) :
    ⇑((hρ.intertwiningMapEquiv hσ).symm φ) = ⇑φ :=
  (rfl)

/-- *Two rational representations are equivalent exactly when their restrictions to the unitary
group are.* An equivalence of the restrictions intertwines $`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.IsRationalRep.intertwiningMapEquiv`). -/
theorem nonempty_equiv_comp_toUnits_iff (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    Nonempty (Representation.Equiv
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
      (σ.comp Unitary.toUnits)) ↔ Nonempty (ρ.Equiv σ) :=
  ⟨fun ⟨e⟩ ↦ ⟨.mk e.toLinearEquiv (hρ.intertwiningMapEquiv hσ e.toIntertwiningMap).isIntertwining'⟩,
    fun ⟨e⟩ ↦ ⟨.mk e.toLinearEquiv fun u ↦ e.isIntertwining' (Unitary.toUnits u)⟩⟩

end Intertwining

section Continuity

open scoped Matrix.Norms.Operator

/-- The restriction of a rational representation to the unitary group has continuous matrix
coefficients. -/
theorem continuous_dual_apply_toUnits (h : IsRationalRep ρ) (f : Module.Dual ℂ W) (w : W) :
    Continuous fun u : Matrix.unitaryGroup (Fin n) ℂ => f (ρ (Unitary.toUnits u) w) := by
  let _ := Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℂ
  let _ := Matrix.linftyOpContinuousStar (Fin n) ℂ
  exact (h.contMDiff_dual_apply f w).continuous.comp Unitary.continuous_toUnits

end Continuity

/-- *Every rational representation of $`\operatorname{GL} n \mathbb{C}` is completely reducible.*
Its restriction to the compact group $`U(n)` is continuous, hence completely reducible by Haar
averaging ({name}`Representation.isSemisimpleRepresentation_of_continuous`), and it has the same
subrepresentations ({name}`TauCeti.IsRationalRep.subrepresentationOrderIso`). -/
theorem isSemisimpleRepresentation (h : IsRationalRep ρ) : ρ.IsSemisimpleRepresentation := by
  have := h.finite
  exact h.subrepresentationOrderIso.complementedLattice_iff.mp
    (Representation.isSemisimpleRepresentation_of_continuous _ h.continuous_dual_apply_toUnits)

section Character

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {σ : Representation ℂ (GL (Fin n) ℂ) W'}

/-- *Rational representations are determined by their characters on the diagonal torus.* Two
rational representations of $`\operatorname{GL} n \mathbb{C}` whose characters agree at every
invertible diagonal matrix are equivalent.

Every unitary matrix is unitarily conjugate to a diagonal one
({name}`TauCeti.exists_isConj_unitaryTorusHom`), so the restrictions to $`U(n)` have the same
character. They are semisimple, hence equivalent
({name}`Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation`), and an
equivalence of the restrictions intertwines $`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.IsRationalRep.intertwiningMapEquiv`). -/
theorem nonempty_equiv_of_forall_character_diagGL_eq (hρ : IsRationalRep ρ)
    (hσ : IsRationalRep σ)
    (h : ∀ t : Fin n → ℂˣ, ρ.character (Matrix.GeneralLinearGroup.diagonal t) =
        σ.character (Matrix.GeneralLinearGroup.diagonal t)) :
    Nonempty (ρ.Equiv σ) := by
  have := hρ.finite
  have := hσ.finite
  let ρu : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) W := ρ.comp Unitary.toUnits
  let σu : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) W' := σ.comp Unitary.toUnits
  have : ρu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous _ hρ.continuous_dual_apply_toUnits
  have : σu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous _ hσ.continuous_dual_apply_toUnits
  have hchar : ρu.character = σu.character := funext fun u => by
    obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom u
    obtain ⟨c, hc⟩ := isConj_iff.mp hz
    rw [← Representation.char_conj ρu u c, hc, ← Representation.char_conj σu u c, hc]
    simpa [ρu, σu, Representation.character, toUnits_unitaryTorusHom] using h _
  obtain ⟨e⟩ :=
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρu σu hchar
  exact ⟨.mk e.toLinearEquiv (hρ.intertwiningMapEquiv hσ e.toIntertwiningMap).isIntertwining'⟩

end Character

end IsRationalRep

end TauCeti
