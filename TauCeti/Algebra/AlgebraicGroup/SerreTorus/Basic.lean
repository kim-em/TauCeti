/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Equivalence
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.EssentialImage
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre torus of a CM field

For a CM field $`L`, the *Serre torus* $`S^L` is the $`\mathbb{Q}`-torus whose character lattice is
the Galois lattice {name}`TauCeti.SerreTorus.characterLattice` of $`L`, the lattice of characters
$`\chi \in \mathbb{Z}[\operatorname{Hom}(L, \mathbb{Q}^{al})]` with constant sums
$`\chi(\varphi) + \chi(\varphi \circ c)` over conjugate pairs of embeddings. Since tori over
$`\mathbb{Q}` are classified by their character lattices, $`S^L` is constructed as the torus with
this character lattice, which determines it up to isomorphism.

Morphisms of tori $`S^L \to T`, which are morphisms $`O(T) \to O(S^L)` of coordinate Hopf algebras,
correspond to equivariant maps $`X^*(T) \to X^*(S^L)`. Combined with the universal property of the
universal cocharacter on the lattice side this gives the universal property of $`(S^L, \mu^L)`: for
an embedding $`\iota_0 : L \to \mathbb{Q}^{al}` and a lift
$`\tau \in \operatorname{Gal}(\mathbb{Q}^{al}/\mathbb{Q})` of complex conjugation, every cocharacter
$`\mu` of a $`\mathbb{Q}`-torus $`T`, read as a functional on $`X^*(T)`, which is defined over
$`\iota_0(L)` and satisfies $`(\sigma - 1)(\tau + 1) \mu = 0` for all $`\sigma`, is the image of
$`\mu^L` under a unique morphism $`S^L \to T`.

## Main definitions

* {forward}`TauCeti.SerreTorus.torus` of $`L`: the coordinate Hopf algebra of the Serre torus
  $`S^L`.
* {forward}`TauCeti.SerreTorus.characterLatticeIso` of $`L`: its character lattice is
  $`\operatorname{characterLattice}(L)`.
* {forward}`TauCeti.SerreTorus.homEquiv` of $`L` and $`T`: morphisms $`S^L \to T` are equivariant
  maps $`X^*(T) \to X^*(S^L)`; {forward}`TauCeti.SerreTorus.homEquiv_comp` computes it on
  composites.

## Main results

* {forward}`TauCeti.SerreTorus.existsUnique_universalCocharacter_comp_homEquiv`: the universal
  property of $`(S^L, \mu^L)`.

## References

* J. S. Milne and K.-y. Shih, _Langlands's construction of the Taniyama group_, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
-/

public section

open CategoryTheory NumberField

namespace TauCeti.SerreTorus

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- *The Serre torus* $`S^L` of a CM field {lean}`L`, as the coordinate Hopf algebra of the
$`\mathbb{Q}`-torus whose character lattice is {lean}`characterLattice L`. -/
noncomputable def torus : TorusCommHopfAlgCat ℚ :=
  TorusCommHopfAlgCat.characterLatticeFunctor.objPreimage (characterLattice L)

/-- The character lattice of the Serre torus is {lean}`characterLattice L`. -/
noncomputable def characterLatticeIso :
    TorusCommHopfAlgCat.characterLatticeFunctor.obj (torus L) ≅ characterLattice L :=
  TorusCommHopfAlgCat.characterLatticeFunctor.objObjPreimageIso (characterLattice L)

/-- Morphisms of tori $`S^L \to T`, that is morphisms $`O(T) \to O(S^L)` of coordinate Hopf
algebras, are the equivariant maps from the character lattice of {lean}`T` to that of $`S^L`. -/
noncomputable def homEquiv (T : TorusCommHopfAlgCat ℚ) :
    (T ⟶ torus L) ≃
      (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ.IntertwiningMap
        (characterSubrep L).toRepresentation :=
  (Functor.FullyFaithful.ofFullyFaithful TorusCommHopfAlgCat.characterLatticeFunctor).homEquiv.trans
    <| ((Iso.refl _).homCongr (characterLatticeIso L)).trans
      <| (galoisLatticeProperty ℚ).fullyFaithfulι.homEquiv.trans Rep.homEquiv

/-- The equivariant map attached to a morphism $`f : S^L \to T` is the map $`f^*` on character
lattices followed by the identification of the character lattice of $`S^L`. -/
theorem homEquiv_apply (T : TorusCommHopfAlgCat ℚ) (f : T ⟶ torus L) :
    homEquiv L T f =
      (TorusCommHopfAlgCat.characterLatticeFunctor.map f ≫
        (characterLatticeIso L).hom).hom.hom := by
  simp only [homEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  -- What remains is the inclusion of the full subcategory followed by `Rep.homEquiv`, which are
  -- the projections `.hom` and `.hom` of a morphism by definition.
  rfl

/-- The equivariant map attached to a composite $`f \gg g`, that is to $`S^L \to S \to T`, is the
map attached to {lean}`g` composed with the map $`f^*` on character lattices. -/
theorem homEquiv_comp {S T : TorusCommHopfAlgCat ℚ} (f : T ⟶ S) (g : S ⟶ torus L) :
    homEquiv L T (f ≫ g) =
      (homEquiv L S g).comp (TorusCommHopfAlgCat.characterLatticeFunctor.map f).hom.hom := by
  rw [homEquiv_apply, homEquiv_apply, Functor.map_comp, Category.assoc]
  -- Composition in the full subcategory of Galois lattices and in `Rep` is composition of the
  -- underlying intertwining maps by definition.
  rfl

variable {L}

/-- *The universal property of the Serre torus.* Let $`\iota_0 : L \to \mathbb{Q}^{al}` be an
embedding and $`\tau \in \operatorname{Gal}(\mathbb{Q}^{al}/\mathbb{Q})` a lift of complex
conjugation along it. A cocharacter {lean}`μ` of a $`\mathbb{Q}`-torus {lean}`T`, read as a
functional on the character lattice of {lean}`T`, which is defined over $`\iota_0(L)` and satisfies
the Serre relation $`(\sigma - 1)(\tau + 1) \mu = 0`, is the image of the universal cocharacter
under a unique morphism $`S^L \to T`. -/
theorem existsUnique_universalCocharacter_comp_homEquiv (T : TorusCommHopfAlgCat ℚ)
    {ι₀ : L →ₐ[ℚ] AlgebraicClosure ℚ} {τ : Field.absoluteGaloisGroup ℚ}
    (hτ : τ • ι₀ = conjEmbedding L ι₀)
    {μ : Module.Dual ℤ (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj}
    (hstab : ∀ σ, σ • ι₀ = ι₀ →
      (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ.dual σ μ = μ)
    (hrel : ∀ σ, (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ.dual σ
      (μ + (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ.dual τ μ) =
        μ + (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ.dual τ μ) :
    ∃! f : T ⟶ torus L, universalCocharacter L ι₀ ∘ₗ (homEquiv L T f).toLinearMap = μ := by
  rw [(homEquiv L T).existsUnique_congr_right
    (q := fun g ↦ universalCocharacter L ι₀ ∘ₗ g.toLinearMap = μ)]
  exact ExistsUnique.intro (lift _ ι₀ τ μ hτ hstab hrel)
    (universalCocharacter_comp_lift (TorusCommHopfAlgCat.characterLatticeFunctor.obj T).obj.ρ
      hτ hstab hrel)
    fun g hg ↦ eq_lift _ hτ hstab hrel g hg

end TauCeti.SerreTorus
