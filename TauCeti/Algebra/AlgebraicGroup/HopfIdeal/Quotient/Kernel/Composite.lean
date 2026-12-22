/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import TauCeti.Algebra.TensorProduct.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of composite affine group morphisms

For affine group morphisms $`G \to H \to Q`, restriction gives $`\ker(G \to Q) \to \ker(H \to Q)`.
Its scheme-theoretic kernel is $`\ker(G \to H)`. If $`G \to H` is faithfully flat and finitely
presented, so is this restriction, giving the short exact sequence of kernels in the fppf
topology. We construct the restriction in Hopf coordinates and identify its kernel ideal.

All statements hold over an arbitrary commutative base ring, including for nonreduced groups.
The coordinates of the restriction are obtained by base change along the quotient defining
$`\ker(H \to Q)`.

The restriction is also a base change of $`G \to H` in a second way. In coordinates, let
$`f : H \longrightarrow K` and $`g : K \longrightarrow L`. The kernel-pair equivalence
{name}`TauCeti.CommHopfAlgCat.kernelPairTensorEquiv` of $`f` base changes along $`g` to an
equivalence of $`L`-algebras
$`L \otimes_{H} K \simeq L \otimes_{R} (K / \operatorname{kernelHopfIdeal}(f))`
({forward}`TauCeti.CommHopfAlgCat.kernelPairMixedEquiv`). Together with the kernel-pair equivalence
of $`f \gg g` it identifies the base change $`L \otimes_{H} g` of $`g` with the base change to $`L`
of $`\operatorname{kernelCompositeMap}(f, g)`
({forward}`TauCeti.CommHopfAlgCat.kernelPairTensorEquiv_comp_lTensor`). Hence a property of $`g`
that descends along $`H \to L` can be tested on the restriction to kernels. As a first consequence,
the restriction is injective on coordinate algebras when $`g` is and $`L` is flat over $`H`
({forward}`CommHopfAlgCat.Hom.kernelCompositeMap_injective`).

## References

* J. S. Milne, _Algebraic Groups_ (2017), §5, exact sequences of affine groups.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K L : _root_.CommHopfAlgCat.{v} R}

/-- The coordinate morphism of the restriction
$`\ker(\operatorname{Spec} L \to \operatorname{Spec} H) \to \ker(\operatorname{Spec} K \to \operatorname{Spec} H)`
of the group morphism represented by {lean}`g`. -/
noncomputable def kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    quotient K (kernelHopfIdeal f) ⟶ quotient L (kernelHopfIdeal (f ≫ g)) :=
  quotientMap (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g (kernelHopfIdeal_comp f g).ge

/-- The restriction on kernels sends a quotient representative to the class of its image. -/
@[simp]
theorem kernelCompositeMap_mk (f : H ⟶ K) (g : K ⟶ L) (x : K) :
    (kernelCompositeMap f g).hom (Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal x) =
      Ideal.Quotient.mk (kernelHopfIdeal (f ≫ g)).toIdeal (g.hom x) :=
  quotientMap_mk _ _ g _ x

/-- Restriction to kernels commutes with their inclusions into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient K (kernelHopfIdeal f) ≫ kernelCompositeMap f g =
      g ≫ mkQuotient L (kernelHopfIdeal (f ≫ g)) :=
  mkQuotient_comp_quotientMap _ _ g _

/-- Restriction along the identity is the identity after identifying its target quotient. -/
@[simp]
theorem kernelCompositeMap_id (f : H ⟶ K) :
    kernelCompositeMap f (𝟙 K) =
      eqToHom (congrArg (quotient K)
        (congrArg kernelHopfIdeal (Category.comp_id f)).symm) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_kernelCompositeMap, Category.id_comp]
  exact (mkQuotient_comp_eqToHom (congrArg kernelHopfIdeal (Category.comp_id f))).symm

/-- Successive restrictions agree with restriction along the composite, after identifying
the target quotients by associativity. -/
@[simp]
theorem kernelCompositeMap_comp {M : _root_.CommHopfAlgCat.{v} R}
    (f : H ⟶ K) (g : K ⟶ L) (h : L ⟶ M) :
    kernelCompositeMap f g ≫ kernelCompositeMap (f ≫ g) h =
      kernelCompositeMap f (g ≫ h) ≫ eqToHom (congrArg (quotient M)
        (congrArg kernelHopfIdeal (Category.assoc f g h)).symm) := by
  apply mkQuotient_hom_ext
  simp only [← Category.assoc, mkQuotient_comp_kernelCompositeMap]
  simp only [Category.assoc, mkQuotient_comp_kernelCompositeMap, mkQuotient_comp_eqToHom]

/-- The kernel of the restriction on composite kernels is the original kernel, viewed as a
closed subgroup of the composite kernel. -/
@[simp]
theorem kernelHopfIdeal_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    kernelHopfIdeal (kernelCompositeMap f g) =
      (kernelHopfIdeal g).map (mkQuotient L (kernelHopfIdeal (f ≫ g))).hom := by
  rw [← kernelHopfIdeal_comp_of_surjective (mkQuotient K (kernelHopfIdeal f))
    (mkQuotient_surjective K (kernelHopfIdeal f)), mkQuotient_comp_kernelCompositeMap]
  exact kernelHopfIdeal_comp g _

/-- The scheme-theoretic kernel of the restriction on composite kernels is isomorphic to
the original kernel, including its possibly nonreduced scheme structure. -/
noncomputable def kernelCompositeKernelIso (f : H ⟶ K) (g : K ⟶ L) :
    quotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≅ quotient L (kernelHopfIdeal g) :=
  quotientIsoOfKerOfSurjectiveEq (quotientMapOfLe L (kernelHopfIdeal_comp_le f g))
    (quotientMapOfLe_surjective L (kernelHopfIdeal_comp_le f g)) (by
      rw [kernelHopfIdeal_kernelCompositeMap]
      exact kerOfSurjective_quotientMapOfLe L (kernelHopfIdeal_comp_le f g))

/-- The kernel identification respects the inclusion into the composite kernel. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeKernelIso_hom (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≫ (kernelCompositeKernelIso f g).hom =
      quotientMapOfLe L (kernelHopfIdeal_comp_le f g) :=
  mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

/-- A faithfully flat affine group morphism remains faithfully flat on composite kernels. -/
theorem faithfullyFlat_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  quotientMap_property_of_eq_map RingHom.FaithfullyFlat.isStableUnderBaseChange
    _ _ g (kernelHopfIdeal_comp f g) hg

/-- A finitely presented affine group morphism remains finitely presented on composite kernels. -/
theorem finitePresentation_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FinitePresentation) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FinitePresentation :=
  quotientMap_property_of_eq_map RingHom.finitePresentation_isStableUnderBaseChange
    _ _ g (kernelHopfIdeal_comp f g) hg

section KernelPair

variable (f : H ⟶ K) (g : K ⟶ L)

/-- The coordinate algebra of
$`\operatorname{Spec} L \times_{\operatorname{Spec} H} \operatorname{Spec} K` is the tensor product
of {lean}`L` with the coordinate algebra of the kernel of
$`\operatorname{Spec} K \to \operatorname{Spec} H`: the base change along {lean}`g` of the
kernel-pair equivalence of {lean}`f`. On points it sends $`(x, n)` to $`(x, g(x) n)`. -/
noncomputable def kernelPairMixedEquiv :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    L ⊗[H] K ≃ₐ[L] L ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  letI := f.hom.toAlgHom.toAlgebra
  letI := g.hom.toAlgHom.toAlgebra
  letI := (f ≫ g).hom.toAlgHom.toAlgebra
  haveI : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  exact ((Algebra.TensorProduct.baseChangeTowerAlgEquiv H K K L).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (kernelPairTensorEquiv f))).trans
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L)

/-- On pure tensors, the base-changed kernel-pair equivalence multiplies the first factor by the
image of the comultiplication of the second under $`g \otimes \pi`, where $`\pi` is the quotient map
onto the coordinate algebra of the kernel of {lean}`f`. -/
@[simp]
theorem kernelPairMixedEquiv_tmul (x : L) (y : K) :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    kernelPairMixedEquiv f g (x ⊗ₜ[H] y) =
      (x ⊗ₜ[R] (1 : K ⧸ (kernelHopfIdeal f).toIdeal)) *
        Algebra.TensorProduct.map g.hom.toAlgHom
          (Ideal.Quotient.mkₐ R (kernelHopfIdeal f).toIdeal) (Coalgebra.comul (R := R) y) := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  have hg : IsScalarTower.toAlgHom R K L = g.hom.toAlgHom :=
    AlgHom.ext fun z ↦ by simp [RingHom.algebraMap_toAlgebra]
  -- The second tower comparison sends `1 ⊗ t` to the image of `t` under `g ⊗ id`. The last goal
  -- closes by reflexivity because `Algebra.TensorProduct.rTensor _ g` is an abbreviation of
  -- `Algebra.TensorProduct.map g (AlgHom.id R _)`.
  have hone (t : K ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal)) :
      Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L
        ((1 : L) ⊗ₜ[K] t) =
      Algebra.TensorProduct.map g.hom.toAlgHom (AlgHom.id R _) t := by
    rw [← Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor R K
      (K ⧸ (kernelHopfIdeal f).toIdeal) L t, AlgEquiv.apply_symm_apply, hg]
  -- Hence it sends `x ⊗ t = x • (1 ⊗ t)` to `(x ⊗ 1)` times that image, by linearity over `L`.
  have htower (t : K ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal)) :
      Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L
        (x ⊗ₜ[K] t) =
      (x ⊗ₜ[R] 1) * Algebra.TensorProduct.map g.hom.toAlgHom (AlgHom.id R _) t := by
    have hx : x ⊗ₜ[K] t = x • ((1 : L) ⊗ₜ[K] t) := by simp [TensorProduct.smul_tmul']
    rw [hx, map_smul, hone]
    simp [Algebra.smul_def]
  rw [kernelPairMixedEquiv]
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, kernelPairTensorEquiv_tmul, ← Algebra.TensorProduct.one_def,
    one_mul, htower]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The kernel-pair equivalences intertwine the base change $`L \otimes g` of {lean}`g` along
$`f \gg g` with the base change to {lean}`L` of the restriction of {lean}`g` to kernels. -/
theorem kernelPairTensorEquiv_comp_lTensor :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    haveI : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
    (kernelPairTensorEquiv (f ≫ g)).toAlgHom.comp
        (Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) =
      (Algebra.TensorProduct.map (AlgHom.id L L) (kernelCompositeMap f g).hom.toAlgHom).comp
        (kernelPairMixedEquiv f g).toAlgHom := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · ext y
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgEquiv.coe_toAlgHom,
      kernelPairMixedEquiv_tmul, Algebra.TensorProduct.map_tmul]
    have hy : IsScalarTower.toAlgHom H K L y = g.hom y := by
      simp [RingHom.algebraMap_toAlgebra]
    simp only [AlgHom.id_apply, hy, kernelPairTensorEquiv_tmul, ← Algebra.TensorProduct.one_def,
      one_mul]
    rw [← CoalgHomClass.map_comp_comul_apply g.hom y]
    generalize Coalgebra.comul (R := R) y = t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simpa using congrArg (fun z ↦ g.hom a ⊗ₜ[R] z) (kernelCompositeMap_mk f g b).symm
    | add s t hs ht => simp only [map_add, hs, ht]

end KernelPair

/-- If {lean}`L` is flat over {lean}`H` and $`g : K \longrightarrow L` is injective, then the
restriction of {lean}`g` to the kernels of the morphisms to $`\operatorname{Spec} H` is injective on
coordinate algebras. -/
theorem _root_.CommHopfAlgCat.Hom.kernelCompositeMap_injective (f : H ⟶ K) (g : K ⟶ L)
    (hfg : (f ≫ g).hom.toAlgHom.toRingHom.Flat) (hg : Function.Injective g.hom) :
    Function.Injective (kernelCompositeMap f g).hom := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  have : Module.Flat H L := hfg
  have hl : Function.Injective
      (Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom H K L).toLinearMap hg
  have hmap : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
      (kernelCompositeMap f g).hom.toAlgHom) := by
    have hcomp : Function.Injective
        (⇑(Algebra.TensorProduct.map (AlgHom.id L L) (kernelCompositeMap f g).hom.toAlgHom) ∘
          ⇑(kernelPairMixedEquiv f g)) := by
      have hfun : ⇑(Algebra.TensorProduct.map (AlgHom.id L L)
          (kernelCompositeMap f g).hom.toAlgHom) ∘ ⇑(kernelPairMixedEquiv f g) =
          ⇑(kernelPairTensorEquiv (f ≫ g)) ∘
            ⇑(Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) :=
        funext fun t ↦ (AlgHom.congr_fun (kernelPairTensorEquiv_comp_lTensor f g) t).symm
      rw [hfun]
      exact (kernelPairTensorEquiv (f ≫ g)).injective.comp hl
    exact hcomp.of_comp_right (kernelPairMixedEquiv f g).surjective
  intro x x' hxx'
  have h1 : (1 : L) ⊗ₜ[R] x = (1 : L) ⊗ₜ[R] x' := hmap (by simp [hxx'])
  simpa using congrArg (fun t ↦ Algebra.TensorProduct.lid R _
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R L) (AlgHom.id R _) t)) h1

end TauCeti.CommHopfAlgCat
