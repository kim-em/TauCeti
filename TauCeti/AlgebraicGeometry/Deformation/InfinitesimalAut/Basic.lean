/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.Algebra.DualNumber.TensorProduct
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.RingTheory.Derivation.DualNumber

set_option doc.verso true

/-!
# Infinitesimal automorphisms of a scheme over the dual numbers

Let $`X` be a scheme with a morphism $`f : X \longrightarrow \operatorname{Spec} R`. Its trivial
first-order deformation is the base change
$`X[\varepsilon] = X \times_{\operatorname{Spec} R} \operatorname{Spec} R[\varepsilon]`, a scheme
over $`\operatorname{Spec} R[\varepsilon]`, and $`X` sits inside it over the section
$`\varepsilon \mapsto 0`. The *infinitesimal automorphisms* of $`X` are the automorphisms of
$`X[\varepsilon]` over $`\operatorname{Spec} R[\varepsilon]` that restrict to the identity of $`X`.

For an affine scheme $`X = \operatorname{Spec} A` over $`\operatorname{Spec} R`, these are the
$`R`-derivations of $`A`: the derivation $`d` gives the spectrum of the automorphism
$`a + b \varepsilon \mapsto a + (b + d a) \varepsilon` of
$`A[\varepsilon] \cong A \otimes_{R} R[\varepsilon]`, and addition of derivations corresponds to
composition. This is the affine case of the identification of infinitesimal automorphisms with
global derivations of the structure sheaf; the algebra is
{name}`TauCeti.derivationEquivInfinitesimalDualNumberAut`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.dualNumberDeformation` of $`f`: the base change of
  $`f : X \longrightarrow \operatorname{Spec} R` to $`\operatorname{Spec} R[\varepsilon]`, as a
  scheme over $`\operatorname{Spec} R[\varepsilon]`.
* {forward}`TauCeti.AlgebraicGeometry.dualNumberDeformationι` of $`f`: the inclusion of $`X` over
  $`\varepsilon \mapsto 0`.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAut` of $`f`: the automorphisms of the base
  change over $`\operatorname{Spec} R[\varepsilon]` that restrict to the identity of $`X`.
* {forward}`TauCeti.AlgebraicGeometry.derivationMulEquivInfinitesimalAut` of $`R` and $`A`:
  for $`X = \operatorname{Spec} A`, the derivations $`\operatorname{Der}_R(A, A)`, with addition
  written multiplicatively, are the infinitesimal automorphisms.

## References

* R. Hartshorne, _Deformation Theory_, Graduate Texts in Mathematics 257, Springer, 2010,
  Chapter 1, for infinitesimal automorphisms as derivations.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct DualNumber TrivSqZeroExt

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R]

/-! ### The trivial first-order deformation -/

section Deformation

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- The *trivial first-order deformation*
$`X[\varepsilon] = X \times_{\operatorname{Spec} R} \operatorname{Spec} R[\varepsilon]` of a scheme
{lean}`X` over $`\operatorname{Spec} R`, as a scheme over $`\operatorname{Spec} R[\varepsilon]`
through the second projection. -/
abbrev dualNumberDeformation : Over (Spec (.of R[ε])) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R[ε])))).obj (Over.mk f)

/-- The inclusion $`X \longrightarrow X[\varepsilon]` over the section
$`\operatorname{Spec} R \longrightarrow \operatorname{Spec} R[\varepsilon]`,
$`\varepsilon \mapsto 0`. -/
def dualNumberDeformationι : X ⟶ (dualNumberDeformation f).left :=
  pullback.lift (𝟙 X) (f ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R : R[ε] →+* R)))
    (by simp [← AlgHom.specSplitEpi_section])

@[reassoc (attr := simp)]
theorem dualNumberDeformationι_fst :
    dualNumberDeformationι f ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dualNumberDeformationι_snd :
    dualNumberDeformationι f ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) =
      f ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R : R[ε] →+* R)) :=
  pullback.lift_snd _ _ _

/-- The *infinitesimal automorphisms* of a scheme {lean}`X` over $`\operatorname{Spec} R`: the
automorphisms of its trivial first-order deformation $`X[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]` that restrict to the identity of {lean}`X` along the inclusion
over $`\varepsilon \mapsto 0`. -/
def infinitesimalAut : Subgroup (Aut (dualNumberDeformation f)) where
  carrier := {e | dualNumberDeformationι f ≫ e.asIso.hom.left = dualNumberDeformationι f}
  one_mem' := by simp
  mul_mem' {e e'} he he' := by
    simp only [Set.mem_ofPred_eq, Aut.mul_asIso, Iso.trans_hom, Over.comp_left] at he he' ⊢
    rw [reassoc_of% he', he]
  inv_mem' {e} he := by
    simp only [Set.mem_ofPred_eq, Aut.inv_asIso, Iso.symm_hom] at he ⊢
    conv_lhs => rw [← he]
    rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]

theorem mem_infinitesimalAut_iff (e : Aut (dualNumberDeformation f)) :
    e ∈ infinitesimalAut f ↔
      dualNumberDeformationι f ≫ e.asIso.hom.left = dualNumberDeformationι f :=
  Iff.rfl

end Deformation

/-! ### The affine case -/

section Affine

variable (R) (A : Type u) [CommRing A] [Algebra R A]

/-- The base change {lean}`A ⊗[R] R[ε] ≃ₐ[R] A[ε]`, specialized to the base ring. -/
private abbrev tensorEquiv : A ⊗[R] R[ε] ≃ₐ[R] A[ε] :=
  dualNumberAlgebraTensorAlgEquiv R R A

/-- The reduction $`A \otimes_{R} R[\varepsilon] \to A`, $`a \otimes x \mapsto a x_0`, along
$`\varepsilon \mapsto 0`. -/
private abbrev reduction : A ⊗[R] R[ε] →+* A :=
  (TrivSqZeroExt.fstHom R A A : A[ε] →+* A).comp (tensorEquiv R A : A ⊗[R] R[ε] →+* A[ε])

/-- The ring automorphism of $`A \otimes_{R} R[\varepsilon]` corresponding to an automorphism of
$`A[\varepsilon]`. -/
private abbrev tensorConj (τ : A[ε] ≃ₐ[R] A[ε]) : A ⊗[R] R[ε] ≃ₐ[R] A ⊗[R] R[ε] :=
  ((tensorEquiv R A).trans τ).trans (tensorEquiv R A).symm

/-- The trivial first-order deformation $`(\operatorname{Spec} A)[\varepsilon]` of
$`\operatorname{Spec} A` over $`\operatorname{Spec} R`. -/
abbrev affineDualNumberDeformation : Over (Spec (.of R[ε])) :=
  dualNumberDeformation (Spec.map (CommRingCat.ofHom (algebraMap R A)))

variable {A}

/-- The inclusion over $`\varepsilon \mapsto 0`, read in
$`\operatorname{Spec} (A \otimes_{R} R[\varepsilon])`, is the spectrum of the reduction
$`a \otimes x \mapsto a x_0`. -/
private theorem dualNumberDeformationι_pullbackSpecIso_hom :
    dualNumberDeformationι (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫
        (pullbackSpecIso R A R[ε]).hom =
      Spec.map (CommRingCat.ofHom (reduction R A)) := by
  rw [← Iso.eq_comp_inv]
  refine pullback.hom_ext (f := Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) ?_ ?_
  · simp only [dualNumberDeformationι_fst, Category.assoc, pullbackSpecIso_inv_fst,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
    ext a
    simp
  · simp only [dualNumberDeformationι_snd, Category.assoc, pullbackSpecIso_inv_snd,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x <;> simp

variable (A) in
/-- An automorphism of $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]`, read through {name}`pullbackSpecIso`, as an automorphism of
$`A \otimes_{R} R[\varepsilon]` in {lean}`CommRingCatᵒᵖ`, using that {name}`Spec` is fully faithful.
-/
private def tensorAut :
    Aut (affineDualNumberDeformation R A) →* Aut (Opposite.op (CommRingCat.of (A ⊗[R] R[ε]))) :=
  (Spec.fullyFaithful.autMulEquivOfFullyFaithful _).symm.toMonoidHom.comp <|
    (Aut.autMulEquivOfIso (pullbackSpecIso R A R[ε])).toMonoidHom.comp
      ((Over.forget _).mapAut _)

/-- The ring endomorphism of $`A \otimes_{R} R[\varepsilon]` whose spectrum is an endomorphism of
$`(\operatorname{Spec} A)[\varepsilon]`, read through {name}`pullbackSpecIso`. -/
private def tensorHom (e : Aut (affineDualNumberDeformation R A)) :
    CommRingCat.of (A ⊗[R] R[ε]) ⟶ CommRingCat.of (A ⊗[R] R[ε]) :=
  (tensorAut R A e).asIso.hom.unop

private theorem spec_map_tensorHom (e : Aut (affineDualNumberDeformation R A)) :
    Spec.map (tensorHom R e) = (pullbackSpecIso R A R[ε]).inv ≫ e.asIso.hom.left ≫
      (pullbackSpecIso R A R[ε]).hom :=
  Spec.map_preimage_unop _

private theorem tensorHom_mul (e e' : Aut (affineDualNumberDeformation R A)) :
    tensorHom R (e * e') = tensorHom R e ≫ tensorHom R e' := by
  simp [tensorHom]

private theorem tensorHom_one :
    tensorHom R (1 : Aut (affineDualNumberDeformation R A)) = 𝟙 _ := by
  simp [tensorHom]

/-- An automorphism of $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]` fixes the coefficients $`1 \otimes x`. -/
private theorem tensorHom_tmul (e : Aut (affineDualNumberDeformation R A)) (x : R[ε]) :
    (tensorHom R e).hom (1 ⊗ₜ x) = 1 ⊗ₜ x := by
  have h : Spec.map (tensorHom R e) ≫ Spec.map (CommRingCat.ofHom (R := R[ε])
      (S := A ⊗[R] R[ε]) (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) =
      Spec.map (CommRingCat.ofHom (R := R[ε]) (S := A ⊗[R] R[ε])
        (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) := by
    rw [spec_map_tensorHom, Category.assoc, Category.assoc, pullbackSpecIso_hom_snd,
      ← pullbackSpecIso_inv_snd]
    exact (pullbackSpecIso R A R[ε]).inv ≫= Over.w e.asIso.hom
  rw [← Spec.map_comp] at h
  exact congr($(Spec.map_injective h).hom x)

/-- The ring automorphism of $`A \otimes_{R} R[\varepsilon]` underlying an automorphism of
$`(\operatorname{Spec} A)[\varepsilon]`. -/
private def tensorAlgEquiv (e : Aut (affineDualNumberDeformation R A)) :
    A ⊗[R] R[ε] ≃ₐ[R] A ⊗[R] R[ε] :=
  AlgEquiv.ofCommutes (e := (tensorAut R A e).asIso.unop.commRingCatIsoToRingEquiv) fun r ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply']
    exact tensorHom_tmul R e _

@[simp]
private theorem tensorAlgEquiv_apply (e : Aut (affineDualNumberDeformation R A))
    (x : A ⊗[R] R[ε]) : tensorAlgEquiv R e x = (tensorHom R e).hom x :=
  rfl

/-- The automorphism of $`A[\varepsilon]` underlying an automorphism of
$`(\operatorname{Spec} A)[\varepsilon]` over $`\operatorname{Spec} R[\varepsilon]`. -/
def toDualNumberAlgEquiv (e : Aut (affineDualNumberDeformation R A)) :
    A[ε] ≃ₐ[R] A[ε] :=
  ((tensorEquiv R A).symm.trans (tensorAlgEquiv R e)).trans (tensorEquiv R A)

private theorem toDualNumberAlgEquiv_apply (e : Aut (affineDualNumberDeformation R A))
    (z : A[ε]) :
    toDualNumberAlgEquiv R e z = tensorEquiv R A ((tensorHom R e).hom ((tensorEquiv R A).symm z)) :=
  rfl

/-- Read back through $`A \otimes_{R} R[\varepsilon] \simeq A[\varepsilon]`,
{lean}`toDualNumberAlgEquiv R e` is the ring endomorphism of $`A \otimes_{R} R[\varepsilon]`
underlying {lean}`e`. -/
private theorem ofHom_tensorConj_toDualNumberAlgEquiv
    (e : Aut (affineDualNumberDeformation R A)) :
    CommRingCat.ofHom (tensorConj R A (toDualNumberAlgEquiv R e) :
      A ⊗[R] R[ε] →+* A ⊗[R] R[ε]) = tensorHom R e := by
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  simp [toDualNumberAlgEquiv_apply]

/-- The automorphism of $`A[\varepsilon]` underlying an automorphism of
$`(\operatorname{Spec} A)[\varepsilon]` fixes $`\varepsilon`. -/
@[simp]
theorem toDualNumberAlgEquiv_eps (e : Aut (affineDualNumberDeformation R A)) :
    toDualNumberAlgEquiv R e ε = ε := by
  have h := tensorHom_tmul R e ε
  simp [toDualNumberAlgEquiv_apply, h]

/-- The automorphism of $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]` given by an automorphism of $`A[\varepsilon]` fixing
$`\varepsilon`: its spectrum, read through $`A \otimes_{R} R[\varepsilon] \cong A[\varepsilon]` and
{name}`pullbackSpecIso`. -/
def ofDualNumberAlgEquiv (τ : A[ε] ≃ₐ[R] A[ε]) (hτ : τ ε = ε) :
    Aut (affineDualNumberDeformation R A) :=
  .of <| Over.isoMk (pullbackSpecIso R A R[ε] ≪≫
      Scheme.Spec.mapIso (tensorConj R A τ).toRingEquiv.toCommRingCatIso.op ≪≫
        (pullbackSpecIso R A R[ε]).symm) <| by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, Category.assoc,
      Over.pullback_obj_hom, Over.mk_hom, pullbackSpecIso_inv_snd]
    rw [← pullbackSpecIso_hom_snd]
    congr 1
    simp only [Scheme.Spec_map, Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x <;> simp [hτ, ← algebraMap_eq_inl',
      fun r : R ↦ ((tensorEquiv R A).symm.commutes r).trans
        (Algebra.TensorProduct.algebraMap_apply r)]

/-- On the underlying scheme, {lean}`ofDualNumberAlgEquiv R τ hτ` is the spectrum of {lean}`τ`, read
through $`A \otimes_{R} R[\varepsilon] \simeq A[\varepsilon]` and {name}`pullbackSpecIso`. -/
theorem ofDualNumberAlgEquiv_asIso_hom_left (τ : A[ε] ≃ₐ[R] A[ε]) (hτ : τ ε = ε) :
    (ofDualNumberAlgEquiv R τ hτ).asIso.hom.left =
      (pullbackSpecIso R A R[ε]).hom ≫ Spec.map (CommRingCat.ofHom
        ((((dualNumberAlgebraTensorAlgEquiv R R A).trans τ).trans
          (dualNumberAlgebraTensorAlgEquiv R R A).symm : A ⊗[R] R[ε] ≃ₐ[R] A ⊗[R] R[ε]) :
            A ⊗[R] R[ε] →+* A ⊗[R] R[ε])) ≫ (pullbackSpecIso R A R[ε]).inv := by
  simp [ofDualNumberAlgEquiv]

private theorem tensorHom_ofDualNumberAlgEquiv (τ : A[ε] ≃ₐ[R] A[ε]) (hτ : τ ε = ε) :
    tensorHom R (ofDualNumberAlgEquiv R τ hτ) =
      CommRingCat.ofHom (tensorConj R A τ : A ⊗[R] R[ε] →+* A ⊗[R] R[ε]) := by
  refine Spec.map_injective ?_
  rw [spec_map_tensorHom]
  simp [ofDualNumberAlgEquiv]

@[simp]
theorem toDualNumberAlgEquiv_ofDualNumberAlgEquiv (τ : A[ε] ≃ₐ[R] A[ε]) (hτ : τ ε = ε) :
    toDualNumberAlgEquiv R (ofDualNumberAlgEquiv R τ hτ) = τ := by
  ext z <;> simp [toDualNumberAlgEquiv_apply, tensorHom_ofDualNumberAlgEquiv]

@[simp]
theorem ofDualNumberAlgEquiv_toDualNumberAlgEquiv
    (e : Aut (affineDualNumberDeformation R A)) :
    ofDualNumberAlgEquiv R (toDualNumberAlgEquiv R e) (toDualNumberAlgEquiv_eps R e) = e := by
  have h := ofHom_tensorConj_toDualNumberAlgEquiv R e
  rw [← tensorHom_ofDualNumberAlgEquiv R _ (toDualNumberAlgEquiv_eps R e)] at h
  ext1
  refine Iso.ext (Over.OverMorphism.ext ?_)
  have h' := congrArg Spec.map h
  rw [spec_map_tensorHom, spec_map_tensorHom] at h'
  simpa using h'

private theorem hom_left_comp_pullbackSpecIso_hom (e : Aut (affineDualNumberDeformation R A)) :
    e.asIso.hom.left ≫ (pullbackSpecIso R A R[ε]).hom =
      (pullbackSpecIso R A R[ε]).hom ≫ Spec.map (tensorHom R e) := by
  rw [spec_map_tensorHom, Iso.hom_inv_id_assoc]

/-- The restriction of an automorphism {lean}`e` of $`(\operatorname{Spec} A)[\varepsilon]` to
$`\operatorname{Spec} A`, read in $`\operatorname{Spec} (A \otimes_{R} R[\varepsilon])`, is the
spectrum of the reduction precomposed with {lean}`tensorHom R e`. -/
private theorem dualNumberDeformationι_hom_left_pullbackSpecIso_hom
    (e : Aut (affineDualNumberDeformation R A)) :
    dualNumberDeformationι (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫
        e.asIso.hom.left ≫ (pullbackSpecIso R A R[ε]).hom =
      Spec.map (tensorHom R e ≫ CommRingCat.ofHom (reduction R A)) := by
  rw [hom_left_comp_pullbackSpecIso_hom, reassoc_of% dualNumberDeformationι_pullbackSpecIso_hom,
    Spec.map_comp]

/-- An automorphism {lean}`e` of $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]`, read through {name}`pullbackSpecIso`, is the spectrum of
{lean}`toDualNumberAlgEquiv R e`, read through
$`A \otimes_{R} R[\varepsilon] \simeq A[\varepsilon]`. -/
theorem spec_map_toDualNumberAlgEquiv (e : Aut (affineDualNumberDeformation R A)) :
    Spec.map (CommRingCat.ofHom
        ((((dualNumberAlgebraTensorAlgEquiv R R A).trans (toDualNumberAlgEquiv R e)).trans
          (dualNumberAlgebraTensorAlgEquiv R R A).symm : A ⊗[R] R[ε] ≃ₐ[R] A ⊗[R] R[ε]) :
            A ⊗[R] R[ε] →+* A ⊗[R] R[ε])) =
      (pullbackSpecIso R A R[ε]).inv ≫ e.asIso.hom.left ≫ (pullbackSpecIso R A R[ε]).hom := by
  rw [← spec_map_tensorHom, ← ofHom_tensorConj_toDualNumberAlgEquiv]

/-- An automorphism of $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]` restricts to the identity of $`\operatorname{Spec} A` exactly
when the corresponding automorphism of $`A[\varepsilon]` reduces to the identity modulo
$`\varepsilon`. -/
theorem mem_infinitesimalAut_iff_fst (e : Aut (affineDualNumberDeformation R A)) :
    e ∈ infinitesimalAut (Spec.map (CommRingCat.ofHom (algebraMap R A))) ↔
      ∀ z, (toDualNumberAlgEquiv R e z).fst = z.fst := by
  rw [mem_infinitesimalAut_iff, ← cancel_mono (pullbackSpecIso R A R[ε]).hom, Category.assoc,
    dualNumberDeformationι_hom_left_pullbackSpecIso_hom,
    dualNumberDeformationι_pullbackSpecIso_hom, Spec.map_injective.eq_iff]
  constructor
  · intro h z
    simpa [toDualNumberAlgEquiv_apply] using congr($(h).hom ((tensorEquiv R A).symm z))
  · intro h
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    simpa [toDualNumberAlgEquiv_apply] using h (tensorEquiv R A x)

/-- Composition of automorphisms of $`(\operatorname{Spec} A)[\varepsilon]` corresponds to
composition of the automorphisms of $`A[\varepsilon]` in the opposite order. -/
@[simp]
theorem toDualNumberAlgEquiv_mul (e e' : Aut (affineDualNumberDeformation R A)) :
    toDualNumberAlgEquiv R (e * e') = toDualNumberAlgEquiv R e' * toDualNumberAlgEquiv R e := by
  ext z <;> simp [toDualNumberAlgEquiv_apply, tensorHom_mul]

@[simp]
theorem toDualNumberAlgEquiv_one :
    toDualNumberAlgEquiv R (1 : Aut (affineDualNumberDeformation R A)) = 1 := by
  ext z <;> simp [toDualNumberAlgEquiv_apply, tensorHom_one]

@[simp]
theorem toDualNumberAlgEquiv_inv (e : Aut (affineDualNumberDeformation R A)) :
    toDualNumberAlgEquiv R e⁻¹ = (toDualNumberAlgEquiv R e)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← toDualNumberAlgEquiv_mul, inv_mul_cancel, toDualNumberAlgEquiv_one]

theorem toDualNumberAlgEquiv_injective :
    Function.Injective (toDualNumberAlgEquiv R (A := A)) := by
  intro e e' h
  rw [← ofDualNumberAlgEquiv_toDualNumberAlgEquiv R e,
    ← ofDualNumberAlgEquiv_toDualNumberAlgEquiv R e']
  congr 1

/-- The infinitesimal automorphism of $`(\operatorname{Spec} A)[\varepsilon]` attached to a
derivation {lean}`d` of {lean}`A`: the spectrum of
$`a + b \varepsilon \mapsto a + (b + d a) \varepsilon`. -/
def infinitesimalAutOfDerivation (d : Derivation R A A) :
    infinitesimalAut (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  ⟨ofDualNumberAlgEquiv R d.toDualNumberAut (by simp),
    (mem_infinitesimalAut_iff_fst R _).2 fun z ↦ by
      rw [toDualNumberAlgEquiv_ofDualNumberAlgEquiv, Derivation.toDualNumberAut_fst]⟩

/-- The automorphism of $`A[\varepsilon]` underlying the infinitesimal automorphism attached to
{lean}`d` is $`a + b \varepsilon \mapsto a + (b + d a) \varepsilon`. -/
@[simp]
theorem toDualNumberAlgEquiv_infinitesimalAutOfDerivation (d : Derivation R A A) :
    toDualNumberAlgEquiv R (infinitesimalAutOfDerivation R d).val = d.toDualNumberAut := by
  unfold infinitesimalAutOfDerivation
  exact toDualNumberAlgEquiv_ofDualNumberAlgEquiv R _ (by simp)

variable (A) in
/-- The infinitesimal automorphisms attached to derivations, as a homomorphism from the
derivations with addition written multiplicatively. -/
private def infinitesimalAutOfDerivationHom :
    Multiplicative (Derivation R A A) →*
      infinitesimalAut (Spec.map (CommRingCat.ofHom (algebraMap R A))) where
  toFun d := infinitesimalAutOfDerivation R d.toAdd
  map_one' := by
    refine Subtype.ext (toDualNumberAlgEquiv_injective R ?_)
    simp
  map_mul' d d' := by
    refine Subtype.ext (toDualNumberAlgEquiv_injective R ?_)
    simp only [toDualNumberAlgEquiv_infinitesimalAutOfDerivation, toAdd_mul,
      Subgroup.coe_mul, toDualNumberAlgEquiv_mul]
    rw [add_comm, Derivation.toDualNumberAut_add]

variable (A) in
/-- *Infinitesimal automorphisms of an affine scheme are derivations.* For an {lean}`R`-algebra
{lean}`A`, the {lean}`R`-derivations of {lean}`A`, with addition written multiplicatively, are the
automorphisms of the trivial first-order deformation $`(\operatorname{Spec} A)[\varepsilon]` over
$`\operatorname{Spec} R[\varepsilon]` that restrict to the identity of $`\operatorname{Spec} A`: a
derivation $`d` gives the spectrum of $`a + b \varepsilon \mapsto a + (b + d a) \varepsilon`. -/
def derivationMulEquivInfinitesimalAut :
    Multiplicative (Derivation R A A) ≃*
      infinitesimalAut (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  MulEquiv.ofBijective (infinitesimalAutOfDerivationHom R A)
    ⟨fun d d' h ↦ by
      have h' := congrArg (fun e ↦ toDualNumberAlgEquiv R (Subtype.val e)) h
      simp only [infinitesimalAutOfDerivationHom, MonoidHom.coe_mk, OneHom.coe_mk,
        toDualNumberAlgEquiv_infinitesimalAutOfDerivation] at h'
      refine (derivationEquivInfinitesimalDualNumberAut (R := R) (A := A)).injective
        (Subtype.ext ?_)
      simpa using h',
    fun e ↦ by
      obtain ⟨d, hd⟩ := (derivationEquivInfinitesimalDualNumberAut (R := R) (A := A)).surjective
        ⟨toDualNumberAlgEquiv R e.val, by
          simpa using (mem_infinitesimalAut_iff_fst R e.val).1 e.property⟩
      refine ⟨d, Subtype.ext (toDualNumberAlgEquiv_injective R ?_)⟩
      have := congrArg Subtype.val hd
      simpa [infinitesimalAutOfDerivationHom] using this⟩

@[simp]
theorem derivationMulEquivInfinitesimalAut_apply (d : Multiplicative (Derivation R A A)) :
    derivationMulEquivInfinitesimalAut R A d = infinitesimalAutOfDerivation R d.toAdd := by
  simp [derivationMulEquivInfinitesimalAut, infinitesimalAutOfDerivationHom]

/-- The derivation of an infinitesimal automorphism {lean}`e` of
$`(\operatorname{Spec} A)[\varepsilon]` sends {lean}`a` to the $`\varepsilon`-coefficient of the
image of {lean}`a` under the corresponding automorphism of $`A[\varepsilon]`. -/
@[simp]
theorem derivationMulEquivInfinitesimalAut_symm_apply
    (e : infinitesimalAut (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A) :
    ((derivationMulEquivInfinitesimalAut R A).symm e).toAdd a =
      (toDualNumberAlgEquiv R e.val (inl a)).snd := by
  obtain ⟨d, rfl⟩ := (derivationMulEquivInfinitesimalAut R A).surjective e
  rw [MulEquiv.symm_apply_apply]
  simp

end Affine

end TauCeti.AlgebraicGeometry
