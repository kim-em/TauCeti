/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# A group acting on a cover acts on étale cohomology on the left

Let $`p : Y \longrightarrow X` be a morphism of schemes, $`F` an abelian sheaf on the small étale
site of $`X`, and $`G` a group acting on $`Y` by automorphisms over $`X`, through a monoid
homomorphism $`\rho : G \to \operatorname{Aut}(\operatorname{Over.mk}(p))`. The action
$`a^\natural` of an automorphism on $`H^n(Y, p^{-1} F)`
reverses composition ({name}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_comp`), so
$`g \mapsto (g^{-1})^\natural` is a left action: the $`\mathbb{Z}`-linear representation
{forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverRepresentation` (applied to $`p`, $`F`,
$`\rho` and $`n`) of $`G` on $`H^n(Y, p^{-1} F)`.
For a finite étale Galois cover with group $`G` this is the left action whose group cohomology
enters the Hochschild–Serre spectral sequence.

Each $`g` acts compatibly with maps of coefficient sheaves on $`X`
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverRepresentation_naturality`) and with the
connecting homomorphisms of short exact sequences of sheaves on $`X`
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverRepresentation_δ`).

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {G : Type*} [Group G]
  (ρ : G →* Aut (Over.mk p))

noncomputable section

/-- *A group acting on a cover acts on its étale cohomology.* For a group {lean}`G` acting on
{lean}`Y` by automorphisms over {lean}`X`, through {lean}`ρ : G →* Aut (Over.mk p)`, the
representation of {lean}`G` on $`H^n(Y, p^{-1} F)` in which $`g` acts by $`(\rho(g^{-1}))^\natural`
(de Jong–van der Put, §3.6). Since $`a^\natural` reverses composition, this is a left action. -/
def smallEtaleCoverRepresentation (ρ : G →* Aut (Over.mk p)) (n : ℕ) :
    Representation ℤ G (Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :=
  (addMonoidEndRingEquivInt _).toRingHom.toMonoidHom.comp
    ((p.smallEtaleCoverActionHom F n).comp ((MulEquiv.inv' _).toMonoidHom.comp ρ))

/-- The element {lean}`g` acts by $`a^\natural` for the inverse $`a` of the automorphism {lean}`ρ g`
of {lean}`Y` over {lean}`X`. -/
@[simp]
theorem smallEtaleCoverRepresentation_apply (n : ℕ) (g : G)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    p.smallEtaleCoverRepresentation F ρ n g x =
      p.smallEtaleCoverAction (ρ g).asIso.inv.left (Over.w (ρ g).asIso.inv) F n x :=
  -- By definition `g` acts through `op (ρ g)⁻¹`; `addMonoidEndRingEquivInt` is the identity on
  -- underlying maps, and the `hom` of `(ρ g)⁻¹` in `Aut` is `(ρ g).asIso.inv`.
  smallEtaleCoverActionHom_apply p F n (MulOpposite.op (ρ g)⁻¹) x

/-- The action of each element of {lean}`G` is natural in the coefficient sheaf on {lean}`X`. -/
theorem smallEtaleCoverRepresentation_naturality
    {F₁ F₂ : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ} (g : G)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    p.smallEtaleCoverRepresentation F₂ ρ n g
        (Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n
        (p.smallEtaleCoverRepresentation F₁ ρ n g x) := by
  rw [smallEtaleCoverRepresentation_apply, smallEtaleCoverRepresentation_apply,
    smallEtaleCoverAction_naturality]

/-- The action of each element of {lean}`G` commutes with the connecting homomorphisms of a short
exact sequence of abelian sheaves on {lean}`X`, pulled back to {lean}`Y`. -/
theorem smallEtaleCoverRepresentation_δ
    {S : ShortComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (g : G)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj S.X₃) n₀) :
    p.smallEtaleCoverRepresentation S.X₁ ρ n₁ g
        (Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ h x) =
      Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ h
        (p.smallEtaleCoverRepresentation S.X₃ ρ n₀ g x) := by
  rw [smallEtaleCoverRepresentation_apply, smallEtaleCoverRepresentation_apply,
    smallEtaleCoverAction_δ (hS := hS)]

end

end AlgebraicGeometry.Scheme.Hom
