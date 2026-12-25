/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.GroupTheory.GroupAction.FibreLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting the outer action on classes of homomorphisms, as an action on sets

The outer automorphism group of $`G` acts on the set $`\operatorname{Rep}(G, K)` of conjugacy
classes of homomorphisms $`G \to K`. The based action
$`\varphi \cdot \rho = \rho \circ \varphi^{-1}` of {name}`MulAut` $`G` on the monoid homomorphisms
({name}`MonoidHom`) from $`G` to $`K` descends to {name}`TauCeti.OuterAut` $`G` only when every
homomorphism $`G \to K` has commuting values
({name (scope := "TauCeti.GroupTheory.Automorphism.NonDescent")}`TauCeti.exists_outerAut_hom_perm_iff_commute`).
As an action on sets, however, the action on $`\operatorname{Rep}(G, K)` always lifts along the
quotient map $`(G \to^{*} K) \to \operatorname{Rep}(G, K)`: the fibre over a class $`c` is the
conjugation orbit of a representative, and $`\rho \mapsto \varphi \cdot \rho` carries it
bijectively onto the fibre over $`\varphi \cdot c`, so
{name}`TauCeti.exists_hom_perm_apply_eq_smul_of_nonempty_equiv` applies. The
lift is obtained by choice; unless every homomorphism $`G \to K` has commuting values, it cannot be
the based action.

The same holds for any group acting on $`\operatorname{Rep}(G, K)` through a homomorphism to
{name}`TauCeti.OuterAut` $`G`, for instance mapping class groups acting through their outer action
on the fundamental group.

## Main results

* {forward}`MonoidHom.ConjugacyClass.nonempty_preimage_equiv_preimage_outerAut_smul`: the fibres of
  the quotient map over $`c` and over $`\varphi \cdot c` are equivalent.
* {forward}`MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut`: an action through a
  homomorphism from $`Q` to {name}`TauCeti.OuterAut` $`G` lifts to an action of $`Q` on the monoid
  homomorphisms ({name}`MonoidHom`) from $`G` to $`K` along the quotient map.
-/

public section

namespace MonoidHom.ConjugacyClass

variable {G K : Type*} [Group G] [Group K]

/-- The fibres of the quotient map from the monoid homomorphisms from $`G` to $`K` onto
$`\operatorname{Rep}(G, K)` over {lean}`c` and over $`\varphi \cdot c` are equivalent. -/
theorem nonempty_preimage_equiv_preimage_outerAut_smul (φ : TauCeti.OuterAut G)
    (c : ConjugacyClass G K) :
    Nonempty ((conjugacyClass : (G →* K) → ConjugacyClass G K) ⁻¹' {c} ≃
      (conjugacyClass : (G →* K) → ConjugacyClass G K) ⁻¹' {φ • c}) := by
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [outerAut_coe_smul]
  exact TauCeti.nonempty_preimage_equiv_preimage_smul
    (fun ψ ρ ↦ (smul_conjugacyClass ψ ρ).symm) ψ c

/-- *The action on classes of homomorphisms lifts to homomorphisms, as an action on sets.* If a
group {lean}`Q` acts on $`\operatorname{Rep}(G, K)` through a homomorphism
{lean}`χ : Q →* TauCeti.OuterAut G`, there is an action of {lean}`Q` on {lean}`G →* K` for which the
quotient map to $`\operatorname{Rep}(G, K)` is equivariant. -/
theorem exists_hom_perm_lift_of_hom_outerAut {Q : Type*} [Group Q]
    (χ : Q →* TauCeti.OuterAut G) :
    ∃ a : Q →* Equiv.Perm (G →* K), ∀ (q : Q) (ρ : G →* K),
      (a q ρ).conjugacyClass = χ q • ρ.conjugacyClass := by
  let _ : MulAction Q (ConjugacyClass G K) := MulAction.compHom _ χ
  obtain ⟨a, ha⟩ := TauCeti.exists_hom_perm_apply_eq_smul_of_nonempty_equiv
      (Q := Q) (f := (conjugacyClass : (G →* K) → ConjugacyClass G K)) fun q c ↦ by
    rw [MulAction.compHom_smul_def]
    exact nonempty_preimage_equiv_preimage_outerAut_smul (χ q) c
  exact ⟨a, fun q ρ ↦ (ha q ρ).trans (MulAction.compHom_smul_def χ q _)⟩

end MonoidHom.ConjugacyClass
