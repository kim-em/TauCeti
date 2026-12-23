/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the canonical map to the spectrum of global sections

Let a group $`G` act on a scheme $`X` by automorphisms, a monoid homomorphism $`\sigma` from $`G` to
$`\operatorname{Aut}(X)`. Then $`G` acts on the ring of global sections $`\Gamma(X, \top)` by
pullback along inverses ({name}`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`), and
therefore by automorphisms on $`\operatorname{Spec} \Gamma(X, \top)`
({name}`TauCeti.AffineInvariantQuotient.specAction`). This file proves that the canonical morphism
$`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` is $`G`-equivariant for these two actions
({forward}`AlgebraicGeometry.Scheme.toSpecΓ_equivariant`).
-/

public section

open CategoryTheory TauCeti.AffineInvariantQuotient

namespace AlgebraicGeometry

universe u v

/-- For a group acting on a scheme {lean}`X`, the canonical morphism {lean}`X ⟶ Spec Γ(X, ⊤)` is
{lean}`G`-equivariant for {lean}`σ` and the induced action
{name}`TauCeti.AffineInvariantQuotient.specAction` on {lean}`Spec Γ(X, ⊤)`. -/
@[reassoc]
theorem Scheme.toSpecΓ_equivariant {X : Scheme.{u}} {G : Type v} [Group G]
    (σ : G →* Aut X) (g : G) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (σ g).asIso.hom ≫ X.toSpecΓ =
      X.toSpecΓ ≫ (specAction Γ(X, ⊤) G g).asIso.hom := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  rw [Scheme.toSpecΓ_naturality, specAction_asIso_hom, specComap_def]
  congr 2
  ext a
  simp only [CommRingCat.hom_ofHom, MulSemiringAction.toRingHom_apply,
    Scheme.globalSectionsMulSemiringAction_smul_def, inv_inv]

end AlgebraicGeometry
