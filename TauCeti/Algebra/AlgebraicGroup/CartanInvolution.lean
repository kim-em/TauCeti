/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan involutions of real affine algebraic groups

Let $`H` be an affine group scheme over $`\mathbb{R}`, given by its commutative coordinate Hopf
algebra, so that its complex points are the $`\mathbb{R}`-algebra homomorphisms from $`H` to
$`\mathbb{C}`. Complex conjugation acts on them by $`g \mapsto \operatorname{conj}(g)`,
postcomposition with {name}`star`. An involution $`\theta` of $`H`, that is a coordinate
Hopf-algebra automorphism with $`\theta \circ \theta = 1`, twists this action to
$`g \mapsto \theta(\operatorname{conj}(g))`. Its fixed points

```
H^(θ)(ℝ) = {g ∈ H(ℂ) : g = θ(conj g)}
```

are the real points of the real form $`H^{\theta}` of $`H` defined by $`\theta`. The involution
$`\theta` is a *Cartan involution* when $`H^{\theta}(\mathbb{R})` is compact, in the topology of the
complex points. That topology is the point topology, induced from the product topology on
$`H \to \mathbb{C}`; when $`H` is of finite type it is the usual topology on the complex points of
an affine variety.

For the identity involution the twisted real form is $`H` itself, so the identity is a Cartan
involution exactly when the real points of $`H` are compact
({forward}`TauCeti.isCartanInvolution_refl_iff`). For $`\operatorname{GL}_n` the standard example is
inverse transpose, whose twisted real form is the unitary group
({name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution")}`TauCeti.GeneralLinear.isCartanInvolution_inverseTransposeCoordinateIso`).

For real affine group schemes $`G_1 = \operatorname{Spec} H_1` and $`G_2 = \operatorname{Spec} H_2`,
the coordinate Hopf algebra of $`G_1 \times G_2` is $`H_1 \otimes_{\mathbb{R}} H_2`, and
automorphisms $`\theta_1`, $`\theta_2` of the factors give the product automorphism
$`\theta_1 \times \theta_2`, represented by {name}`CommHopfAlgCat.tensorProductCongr` applied to
$`\theta_1` and $`\theta_2`. Its twisted real points are the products of the twisted real
points of $`\theta_1` and $`\theta_2`
({forward}`TauCeti.twistedRealPoints_tensorProductCongr`), and these always contain the identity
point. Hence $`\theta_1 \times \theta_2` is a Cartan involution exactly when $`\theta_1` and
$`\theta_2` are ({forward}`TauCeti.isCartanInvolution_tensorProductCongr_iff`).

## Main definitions

* {forward}`TauCeti.twistedRealPoints`: the complex points $`g` of $`H` with
  $`g = \theta(\operatorname{conj}(g))`.
* {forward}`TauCeti.IsCartanInvolution`: $`\theta` is an involution whose twisted real points are
  compact.

## Main results

* {forward}`TauCeti.mem_twistedRealPoints_iff_comp_eq`: a complex point is twisted-real exactly when
  precomposing it with $`\theta` is the same as postcomposing it with complex conjugation.
* {forward}`TauCeti.isCartanInvolution_iff_isCompact`: the compactness condition, read in the point
  topology on the complex points.
* {forward}`TauCeti.twistedRealPoints_conj`: precomposition identifies the twisted real points of
  conjugate automorphisms.
* {forward}`TauCeti.isCartanInvolution_conj_iff`: Cartan involutions transport across coordinate
  isomorphisms using {name}`AlgEquiv.pointComapHomeomorph`.
* {forward}`TauCeti.isCartanInvolution_refl_iff`: the identity is a Cartan involution exactly when
  the real points are compact.
* {forward}`TauCeti.one_mem_twistedRealPoints`: the identity point is twisted-real for every
  automorphism.
* {forward}`TauCeti.twistedRealPoints_tensorProductCongr`: the twisted real points of a product
  automorphism are the pairs of twisted real points of the factors.
* {forward}`TauCeti.isCartanInvolution_tensorProductCongr_iff`: a product automorphism
  $`\theta_1 \times \theta_2` is a Cartan involution exactly when $`\theta_1` and $`\theta_2` are.

## References

* J. S. Milne, _Introduction to Shimura varieties_, notes, version of 16 September 2017, §1,
  definition (9) and Example 1.17(a), p. 15.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe v

variable {H K : CommHopfAlgCat.{v} ℝ}

/-- *The twisted real points of an automorphism {lean}`θ` of a real affine group scheme*: the
complex points $`p` with $`p = \theta(\operatorname{conj}(p))`, where $`\operatorname{conj}(p)` is
the complex conjugate of $`p`. The point $`\theta(\operatorname{conj}(p))` is
$`h \mapsto \operatorname{star}(p(\theta(h)))`, so $`p = \theta(\operatorname{conj}(p))` is the
condition $`p(h) = \operatorname{star}(p(\theta(h)))` for all $`h`. When {lean}`θ` is an involution
these are the real points of the real form of {lean}`H` twisted by {lean}`θ`. -/
def twistedRealPoints (θ : H ≅ H) : Set (H →ₐ[ℝ] ℂ) :=
  {p | ∀ h : H, p h = star (p (θ.hom.hom h))}

/-- A complex point {lean}`p` is twisted-real exactly when
$`p(h) = \operatorname{star}(p(\theta(h)))` for every $`h`. -/
@[simp]
theorem mem_twistedRealPoints_iff {θ : H ≅ H} {p : H →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints θ ↔ ∀ h : H, p h = star (p (θ.hom.hom h)) :=
  Iff.rfl

/-- A complex point is twisted-real exactly when precomposing it with {lean}`θ` is the same as
postcomposing it with complex conjugation: this is $`p = \theta(\operatorname{conj}(p))` with
complex conjugation applied to both sides. -/
theorem mem_twistedRealPoints_iff_comp_eq {θ : H ≅ H} {p : H →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints θ ↔
      p.comp (θ.hom.hom : H →ₐ[ℝ] H) = (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp p := by
  simp only [mem_twistedRealPoints_iff, AlgHom.ext_iff, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Complex.conjAe_coe, starRingEnd_apply]
  exact forall_congr' fun _ ↦ eq_star_iff_eq_star

/-- Precomposing with a surjective algebra map that intertwines two automorphisms preserves
and reflects twisted-real membership. This is not a simp lemma because the original automorphism
and the precomposition map are not determined by the left-hand side. -/
theorem mem_twistedRealPoints_iff_comp_of_surjective {θ : H ≅ H} {ψ : K ≅ K}
    {f : H →ₐ[ℝ] K} (hf : Function.Surjective f)
    (hcomm : ∀ x : H, ψ.hom.hom (f x) = f (θ.hom.hom x)) {p : K →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints ψ ↔ p.comp f ∈ twistedRealPoints θ := by
  simp only [mem_twistedRealPoints_iff, AlgHom.comp_apply, ← hcomm]
  exact hf.forall

/-- A complex point is twisted-real for the conjugate automorphism exactly when its
precomposition with the coordinate isomorphism is twisted-real for the original one. -/
@[simp high]
theorem mem_twistedRealPoints_conj_iff {e : H ≅ K} {θ : H ≅ H} {p : K →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints (e.symm ≪≫ θ ≪≫ e) ↔
      p.comp e.hom.hom.toAlgHom ∈ twistedRealPoints θ := by
  have hcomm : e.hom ≫ (e.symm ≪≫ θ ≪≫ e).hom = θ.hom ≫ e.hom := by simp
  have hsurj : Function.Surjective e.hom.hom := (CommHopfAlgCat.ofIso e).surjective
  refine mem_twistedRealPoints_iff_comp_of_surjective hsurj fun x ↦ ?_
  simpa only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.coe_toAlgHom] using
    DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom hcomm) x

/-- The twisted real points of a conjugate automorphism correspond under precomposition
with the coordinate Hopf-algebra isomorphism. -/
theorem twistedRealPoints_conj (e : H ≅ K) (θ : H ≅ H) :
    twistedRealPoints (e.symm ≪≫ θ ≪≫ e) =
      (fun p : K →ₐ[ℝ] ℂ ↦ p.comp e.hom.hom.toAlgHom) ⁻¹' twistedRealPoints θ :=
  Set.ext fun _ ↦ mem_twistedRealPoints_conj_iff

/-- *Cartan involutions of a real affine algebraic group* (Milne, *Introduction to Shimura
varieties*, §1, definition (9)). An automorphism {lean}`θ` of the coordinate Hopf algebra is a
Cartan involution when it is an involution and its twisted real points
$`\{g : g = \theta(\operatorname{conj}(g))\}` form a compact subset of the complex points, with the
topology induced from the product topology on $`H \to \mathbb{C}`. -/
structure IsCartanInvolution (θ : H ≅ H) : Prop where
  /-- A Cartan involution is an involution. -/
  hom_comp_self : θ.hom ≫ θ.hom = 𝟙 H
  /-- The twisted real points of a Cartan involution are compact. -/
  isCompact : IsCompact ((fun p : H →ₐ[ℝ] ℂ ↦ (p : H → ℂ)) '' twistedRealPoints θ)

open scoped PointTopology in
/-- The compactness condition of a Cartan involution, read in the point topology on the complex
points. -/
theorem isCartanInvolution_iff_isCompact {θ : H ≅ H} :
    IsCartanInvolution θ ↔ θ.hom ≫ θ.hom = 𝟙 H ∧ IsCompact (twistedRealPoints θ) := by
  rw [PointTopology.isEmbedding_coeFn.isCompact_iff]
  exact ⟨fun h ↦ ⟨h.hom_comp_self, h.isCompact⟩, fun h ↦ ⟨h.1, h.2⟩⟩

open scoped PointTopology in
/-- Conjugation by a real coordinate Hopf-algebra isomorphism preserves and reflects the
Cartan involution condition. -/
@[simp]
theorem isCartanInvolution_conj_iff (e : H ≅ K) {θ : H ≅ H} :
    IsCartanInvolution (e.symm ≪≫ θ ≪≫ e) ↔ IsCartanInvolution θ := by
  rw [isCartanInvolution_iff_isCompact, isCartanInvolution_iff_isCompact, twistedRealPoints_conj]
  have hsquare :
      (e.symm ≪≫ θ ≪≫ e).hom ≫ (e.symm ≪≫ θ ≪≫ e).hom = 𝟙 K ↔
        θ.hom ≫ θ.hom = 𝟙 H := by grind
  have hf : (CommHopfAlgCat.ofIso e).toAlgEquiv.toAlgHom = e.hom.hom.toAlgHom :=
    AlgHom.ext (CommHopfAlgCat.ofIso_apply e)
  rw [hsquare, ← hf]
  refine and_congr_right fun _ ↦ ?_
  simpa only [AlgEquiv.coe_pointComapHomeomorph] using
    ((CommHopfAlgCat.ofIso e).toAlgEquiv.pointComapHomeomorph (R := ℂ)).isCompact_preimage
      (s := twistedRealPoints θ)

/-- *The twisted real points of the identity are the real points*, embedded in the complex
points. -/
theorem twistedRealPoints_refl :
    twistedRealPoints (Iso.refl H) = Set.range fun q : H →ₐ[ℝ] ℝ ↦ (Algebra.ofId ℝ ℂ).comp q := by
  ext p
  simp only [mem_twistedRealPoints_iff, Iso.refl_hom, Set.mem_range]
  constructor
  · intro hp
    -- A complex point with real values is the real point `h ↦ (p h).re`.
    have hre (h : H) : ((p h).re : ℂ) = p h := Complex.conj_eq_iff_re.mp (hp h).symm
    refine ⟨{ toFun h := (p h).re
              map_one' := by simp
              map_mul' x y := by
                rw [← Complex.ofReal_inj, Complex.ofReal_mul, hre, hre, hre, map_mul]
              map_zero' := by simp
              map_add' x y := by simp
              commutes' r := by simp }, ?_⟩
    ext h
    exact hre h
  · rintro ⟨q, rfl⟩ h
    simp

/-- *The identity is a Cartan involution exactly when the real points are compact*, in the
topology induced from the product topology on $`H \to \mathbb{R}`. -/
theorem isCartanInvolution_refl_iff :
    IsCartanInvolution (Iso.refl H) ↔
      IsCompact (Set.range fun q : H →ₐ[ℝ] ℝ ↦ (q : H → ℝ)) := by
  have hemb : IsEmbedding fun f : H → ℝ ↦ fun h ↦ (f h : ℂ) :=
    IsEmbedding.piMap fun _ ↦ Complex.isometry_ofReal.isEmbedding
  have himage : ((fun p : H →ₐ[ℝ] ℂ ↦ (p : H → ℂ)) '' twistedRealPoints (Iso.refl H)) =
      (fun f : H → ℝ ↦ fun h ↦ (f h : ℂ)) '' Set.range fun q : H →ₐ[ℝ] ℝ ↦ (q : H → ℝ) := by
    rw [twistedRealPoints_refl, ← Set.range_comp, ← Set.range_comp]
    simp only [Function.comp_def, AlgHom.coe_comp, Algebra.ofId_apply, Complex.coe_algebraMap]
  rw [hemb.isCompact_iff, ← himage]
  exact ⟨IsCartanInvolution.isCompact, fun h ↦ ⟨by simp, h⟩⟩

section Product

open TensorProduct

/-- *The identity point is twisted-real for every automorphism*: an automorphism {lean}`θ` of the
coordinate Hopf algebra preserves the counit, and the identity point $`h \mapsto \varepsilon(h)`
takes real values, so it satisfies $`1 = \theta(\operatorname{conj}(1))`. -/
@[simp high]
theorem one_mem_twistedRealPoints (θ : H ≅ H) :
    (1 : WithConv (H →ₐ[ℝ] ℂ)).ofConv ∈ twistedRealPoints θ := by
  intro h
  simp [AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply]

/-- The twisted real points of an automorphism are nonempty: they contain the identity point. -/
theorem twistedRealPoints_nonempty (θ : H ≅ H) : (twistedRealPoints θ).Nonempty :=
  ⟨_, one_mem_twistedRealPoints θ⟩

variable {H₁ H₂ : CommHopfAlgCat.{v} ℝ}

/-- *Twisted real points of a product.* A complex point of $`H_1 \otimes_{\mathbb{R}} H_2`, that is
a complex point of the product group, is twisted-real for the product automorphism
$`\theta_1 \otimes \theta_2` exactly when its restrictions to the two factors are twisted-real for
{lean}`θ₁` and for {lean}`θ₂`. -/
@[simp high]
theorem mem_twistedRealPoints_tensorProductCongr_iff {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂}
    {p : H₁ ⊗[ℝ] H₂ →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) ↔
      p.comp Algebra.TensorProduct.includeLeft ∈ twistedRealPoints θ₁ ∧
        p.comp Algebra.TensorProduct.includeRight ∈ twistedRealPoints θ₂ := by
  rw [mem_twistedRealPoints_iff_comp_eq, mem_twistedRealPoints_iff_comp_eq,
    mem_twistedRealPoints_iff_comp_eq, CommHopfAlgCat.tensorProductCongr_hom_hom,
    Bialgebra.TensorProduct.map_toAlgHom, Algebra.TensorProduct.ext_iff]
  -- `Algebra.TensorProduct.ext_iff` splits `p ∘ (θ₁ ⊗ θ₂) = conj ∘ p` along the two inclusions;
  -- evaluating, both sides compare the same values at `x ⊗ₜ 1` and at `1 ⊗ₜ y`.
  simp only [AlgHom.ext_iff, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, map_one]

open scoped PointTopology in
/-- Under the identification of the complex points of $`H_1 \otimes_{\mathbb{R}} H_2` with pairs of
complex points ({name}`TauCeti.PointTopology.tensorProductHomeomorph`), the twisted real points of
$`\theta_1 \otimes \theta_2` are the pairs of twisted real points of {lean}`θ₁` and {lean}`θ₂`. -/
theorem twistedRealPoints_tensorProductCongr (θ₁ : H₁ ≅ H₁) (θ₂ : H₂ ≅ H₂) :
    twistedRealPoints (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) =
      PointTopology.tensorProductHomeomorph ℝ H₁ H₂ ℂ ⁻¹'
        (twistedRealPoints θ₁ ×ˢ twistedRealPoints θ₂) := by
  ext p
  rw [Set.mem_preimage, Set.mem_prod, PointTopology.tensorProductHomeomorph_apply_fst,
    PointTopology.tensorProductHomeomorph_apply_snd, mem_twistedRealPoints_tensorProductCongr_iff]

open scoped PointTopology in
/-- *Cartan involutions of a product*: for real affine group schemes
$`G_1 = \operatorname{Spec} H_1` and $`G_2 = \operatorname{Spec} H_2`, the product automorphism
$`\theta_1 \times \theta_2` of $`G_1 \times G_2` is a Cartan involution exactly when {lean}`θ₁` and
{lean}`θ₂` are. The twisted real points of $`\theta_1 \times \theta_2` are the product of the
twisted real points of the factors, which is compact exactly when both factors are, since neither
factor is empty. -/
@[simp]
theorem isCartanInvolution_tensorProductCongr_iff {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂} :
    IsCartanInvolution (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) ↔
      IsCartanInvolution θ₁ ∧ IsCartanInvolution θ₂ := by
  simp only [isCartanInvolution_iff_isCompact, twistedRealPoints_tensorProductCongr,
    Homeomorph.isCompact_preimage, CommHopfAlgCat.tensorProductCongr_hom_comp_self_eq_id_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hc⟩ ↦ ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩, fun ⟨⟨h₁, hc₁⟩, ⟨h₂, hc₂⟩⟩ ↦
    ⟨⟨h₁, h₂⟩, hc₁.prod hc₂⟩⟩
  · simpa only [Set.fst_image_prod _ (twistedRealPoints_nonempty θ₂)] using
      hc.image continuous_fst
  · simpa only [Set.snd_image_prod (twistedRealPoints_nonempty θ₁)] using
      hc.image continuous_snd

/-- The product of two Cartan involutions is a Cartan involution of the product. -/
theorem IsCartanInvolution.tensorProductCongr {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂}
    (h₁ : IsCartanInvolution θ₁) (h₂ : IsCartanInvolution θ₂) :
    IsCartanInvolution (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) :=
  isCartanInvolution_tensorProductCongr_iff.2 ⟨h₁, h₂⟩

end Product

end TauCeti
