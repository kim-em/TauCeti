/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Translation automorphisms of symmetric-algebra invariants

For a representation $`\rho` of a monoid $`G` on an $`R`-module $`M`, translating
$`\operatorname{SymmetricAlgebra}(R, M)` along $`f`, an $`R`-linear map from $`M` to $`R`
({name}`SymmetricAlgebra.translation` $`f`) intertwines the action of $`g` on the symmetric algebra
induced by $`\rho` with translation by $`f \circ \rho(g)`. When $`f` is $`G`-invariant,
{name}`SymmetricAlgebra.translation` $`f` restricts to
{forward}`Representation.translationSymmetricAlgebraInvariantsEquiv` on $`\operatorname{Sym}(M)^G`,
carrying $`\ker(\operatorname{lift}(f)) \cap \operatorname{Sym}(M)^G` onto the contraction of the
homogeneous irrelevant ideal.

## Main definitions and results

* {forward}`Representation.translation_symmetricAlgebra`: equivariance of
  {name}`SymmetricAlgebra.translation`.
* {forward}`Representation.translationSymmetricAlgebraInvariantsEquiv`: $`R`-algebra automorphism of
  $`\operatorname{Sym}(M)^G` induced by a $`G`-invariant linear form $`f`.
* {forward}`Representation.map_translationSymmetricAlgebraInvariantsEquiv_under_ker_lift`: image of
  $`\ker(\operatorname{lift}(f)) \cap \operatorname{Sym}(M)^G` under translation by $`f`.

## References

* L. Smith, _Polynomial Invariants of Finite Groups_, A K Peters (1995), § 7.5.
* R. Kane, _Reflection Groups and Invariant Theory_, CMS Books in Mathematics, Springer (2001),
  § 22.
-/

public section

open TauCeti.SymmetricAlgebra

namespace Representation

variable {R G M : Type*} [CommRing R] [Monoid G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M)

/-- Translating {lean}`SymmetricAlgebra R M` by {lean}`f` after {lean}`ρ.symmetricAlgebra g` equals
applying {lean}`ρ.symmetricAlgebra g` after translating by {lean}`f ∘ₗ ρ g`. -/
theorem translation_symmetricAlgebra (f : M →ₗ[R] R) (g : G) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.translation f (ρ.symmetricAlgebra g p) =
      ρ.symmetricAlgebra g (SymmetricAlgebra.translation (f ∘ₗ ρ g) p) := by
  have h : (SymmetricAlgebra.translation f).toAlgHom.comp (SymmetricAlgebra.map R (ρ g)) =
      (SymmetricAlgebra.map R (ρ g)).comp (SymmetricAlgebra.translation (f ∘ₗ ρ g)).toAlgHom :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun _ ↦ by simp
  simpa only [symmetricAlgebra_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using
    DFunLike.congr_fun h p

private noncomputable def translationInvariantsAlgHom (f : M →ₗ[R] R)
    (hf : ∀ g : G, f ∘ₗ ρ g = f) :
    ρ.symmetricAlgebraInvariants →ₐ[R] ρ.symmetricAlgebraInvariants :=
  ((SymmetricAlgebra.translation f).toAlgHom.comp ρ.symmetricAlgebraInvariants.val).codRestrict
    ρ.symmetricAlgebraInvariants fun x ↦ (ρ.mem_symmetricAlgebraInvariants _).mpr fun g ↦ by
      simpa [hf g, (ρ.mem_symmetricAlgebraInvariants x.val).mp x.property g] using
        (ρ.translation_symmetricAlgebra f g x.val).symm

/-- When {lean}`f : M →ₗ[R] R` is {lean}`G`-invariant ({lean}`∀ g, f ∘ₗ ρ g = f`), translation by
{lean}`f` restricts to an {lean}`R`-algebra automorphism of {lean}`ρ.symmetricAlgebraInvariants`. -/
noncomputable def translationSymmetricAlgebraInvariantsEquiv (f : M →ₗ[R] R)
    (hf : ∀ g : G, f ∘ₗ ρ g = f) :
    ρ.symmetricAlgebraInvariants ≃ₐ[R] ρ.symmetricAlgebraInvariants :=
  AlgEquiv.ofAlgHom (ρ.translationInvariantsAlgHom f hf)
    (ρ.translationInvariantsAlgHom (-f) fun g ↦ by rw [LinearMap.neg_comp, hf g])
    (by ext; simp [translationInvariantsAlgHom]) (by ext; simp [translationInvariantsAlgHom])

/-- Within {lean}`SymmetricAlgebra R M`, {lean}`ρ.translationSymmetricAlgebraInvariantsEquiv f hf`
acts as {lean}`SymmetricAlgebra.translation f`. -/
@[simp] theorem coe_translationSymmetricAlgebraInvariantsEquiv_apply (f : M →ₗ[R] R)
    (hf : ∀ g : G, f ∘ₗ ρ g = f) (x : ρ.symmetricAlgebraInvariants) :
    (ρ.translationSymmetricAlgebraInvariantsEquiv f hf x : SymmetricAlgebra R M) =
      SymmetricAlgebra.translation f x := by
  rw [translationSymmetricAlgebraInvariantsEquiv, AlgEquiv.ofAlgHom_apply,
    translationInvariantsAlgHom]; rfl

/-- Within {lean}`SymmetricAlgebra R M`,
{lean}`(ρ.translationSymmetricAlgebraInvariantsEquiv f hf).symm` acts as
{lean}`SymmetricAlgebra.translation (-f)`. -/
@[simp] theorem coe_translationSymmetricAlgebraInvariantsEquiv_symm_apply (f : M →ₗ[R] R)
    (hf : ∀ g : G, f ∘ₗ ρ g = f) (x : ρ.symmetricAlgebraInvariants) :
    ((ρ.translationSymmetricAlgebraInvariantsEquiv f hf).symm x : SymmetricAlgebra R M) =
      SymmetricAlgebra.translation (-f) x := by
  rw [translationSymmetricAlgebraInvariantsEquiv, AlgEquiv.ofAlgHom_symm_apply,
    translationInvariantsAlgHom]; rfl

/-- Translation by a {lean}`G`-invariant linear form {lean}`f` carries the contraction of
{lean}`RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra R M →+* R)` to
{lean}`ρ.symmetricAlgebraInvariants` onto the contraction of the homogeneous irrelevant ideal. -/
theorem map_translationSymmetricAlgebraInvariantsEquiv_under_ker_lift
    (f : M →ₗ[R] R) (hf : ∀ g : G, f ∘ₗ ρ g = f) :
    Ideal.map (ρ.translationSymmetricAlgebraInvariantsEquiv f hf :
        ρ.symmetricAlgebraInvariants →+* ρ.symmetricAlgebraInvariants)
      ((RingHom.ker (SymmetricAlgebra.lift f : SymmetricAlgebra R M →+* R)).under
        ρ.symmetricAlgebraInvariants) =
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).toIdeal.under
        ρ.symmetricAlgebraInvariants := by
  let e := ρ.translationSymmetricAlgebraInvariantsEquiv f hf
  have hf0 : (0 : M →ₗ[R] R) + Algebra.linearMap R R ∘ₗ f = f := by ext; simp
  have hfn : f + Algebra.linearMap R R ∘ₗ (-f) = 0 := by ext; simp
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv]; unfold SymmetricAlgebra.algebraMapInv
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ ?_) fun y hy ↦ ?_
  · simpa [Ideal.mem_under, SymmetricAlgebra.lift_translation, hf0] using hx
  · exact e.apply_symm_apply y ▸ Ideal.mem_map_of_mem
      (e : ρ.symmetricAlgebraInvariants →+* ρ.symmetricAlgebraInvariants)
      (by simpa [e, Ideal.mem_under, SymmetricAlgebra.lift_translation, hfn] using hy)

end Representation
