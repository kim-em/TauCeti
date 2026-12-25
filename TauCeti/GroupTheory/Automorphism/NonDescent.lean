/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.Outer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-descent of the based action of automorphisms on homomorphisms

Source automorphisms act on homomorphisms $`\rho : G \to K` on the left by precomposition with the
inverse, $`\varphi \cdot \rho = \rho \circ \varphi^{-1}` ({name}`MonoidHom.instMulActionMulAut`). An
inner automorphism {name}`MulAut.conj` $`g` fixes $`\rho` exactly when $`\rho g` commutes with every
value of $`\rho` ({name}`MonoidHom.conj_smul_eq_self_iff`).

This gives the *non-descent theorem*: the action of $`\operatorname{MulAut}(G)` on the monoid
homomorphisms $`G \to K` factors through the outer automorphism group $`\operatorname{OuterAut}(G)`
exactly when the values of every homomorphism $`G \to K` commute pairwise; when $`K` is a group,
this says that every such homomorphism has commutative image
({name (scope := "TauCeti.Algebra.Group.Subgroup.Ker")}`MonoidHom.forall_commute_iff_isMulCommutative_range`).
In particular, for commutative $`K` the outer automorphism group acts on the monoid
homomorphisms $`G \to K`
({name}`MonoidHom.outerAutMulActionOfCommMonoid` in
{module}`TauCeti.GroupTheory.Automorphism.Outer.Basic`); for a commutative group $`K` this is the
action on $`H^1` with constant coefficients. The check that the based action of
$`\operatorname{MulAut}(F_2)` on the monoid homomorphisms $`F_2 \to S_3` does not descend is in
{module -checked}`TauCeti.GroupTheory.Automorphism.NonDescent.Examples`.

## Main results

* {forward}`TauCeti.exists_outerAut_hom_perm_iff_commute`: *non-descent*; the action descends to
  $`\operatorname{OuterAut}(G)` exactly when the values of every homomorphism $`G \to K` commute
  pairwise.
* {forward}`TauCeti.not_exists_outerAut_hom_perm_of_not_commute`: a single homomorphism with
  noncommuting values obstructs descent.

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), §1.1, Definition 1.1.1 and the paragraph after it.
-/

public section

namespace TauCeti

variable {G K : Type*} [Group G] [Monoid K]

/-- *Non-descent.* The based action $`\varphi \cdot \rho = \rho \circ \varphi^{-1}` of
{lean}`MulAut G` on {lean}`G →* K` factors through the outer automorphism group exactly when the
values of every homomorphism $`G \to K` commute pairwise. -/
theorem exists_outerAut_hom_perm_iff_commute :
    (∃ a : OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (ρ : G →* K),
        a (OuterAut.mk φ) ρ = ρ.comp φ⁻¹.toMonoidHom) ↔
      ∀ (ρ : G →* K) (a b : G), Commute (ρ a) (ρ b) := by
  constructor
  · rintro ⟨a, ha⟩ ρ
    rw [← MonoidHom.forall_conj_smul_eq_self_iff]
    intro g
    simpa [OuterAut.mk_conj, MonoidHom.mulAut_smul_eq_comp_inv] using (ha (MulAut.conj g) ρ).symm
  · intro h
    refine ⟨QuotientGroup.lift _ (MulAction.toPermHom (MulAut G) (G →* K)) ?_, fun φ ρ ↦ ?_⟩
    · rintro _ ⟨g, rfl⟩
      ext ρ : 1
      exact (MonoidHom.forall_conj_smul_eq_self_iff ρ).mpr (h ρ) g
    · simp [MonoidHom.mulAut_smul_eq_comp_inv]

/-- If some homomorphism $`G \to K` has noncommuting values, the based action of {lean}`MulAut G` on
{lean}`G →* K` does not factor through the outer automorphism group. -/
theorem not_exists_outerAut_hom_perm_of_not_commute {ρ : G →* K} {a b : G}
    (hab : ¬Commute (ρ a) (ρ b)) :
    ¬∃ f : OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (σ : G →* K),
        f (OuterAut.mk φ) σ = σ.comp φ⁻¹.toMonoidHom :=
  fun h ↦ hab (exists_outerAut_hom_perm_iff_commute.mp h ρ a b)

end TauCeti
