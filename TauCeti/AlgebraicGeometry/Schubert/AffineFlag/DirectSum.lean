/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.RingTheory.Grassmannian.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The direct-sum embedding of a finite product of Grassmannians

Let $`M` be a module over a commutative ring $`R` and
$`q \colon \operatorname{Fin}(n) \to \mathbb{N}` a list of quotient ranks. A point of the product
$`\prod_i G(q(i), M)` of Grassmannian schemes over $`\operatorname{Spec} R`
({name}`TauCeti.AlgebraicGeometry.flagGrassmannianProduct`) over an $`R`-algebra $`A` is a family of
submodules $`N i \subseteq A \otimes_{R} M` whose quotients are finite projective of ranks $`q(i)`.
Their direct sum $`\prod_i N(i) \subseteq A \otimes_{R} (\operatorname{Fin}(n) \to M)` has quotient
of rank $`\sum_i q(i)` ({name}`Module.Grassmannian.piBaseChange`). This file constructs the morphism
of schemes

```
∏ i, G(q i, M) ⟶ G(∑ i, q i, Fin n → M)
```

which does this on points ({forward}`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom`). It is
a monomorphism, and when $`M` is finite over $`R` it is proper, hence a closed immersion: a proper
monomorphism of schemes is a closed immersion
({name}`AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`).

When $`M = O^h` and the lattices $`\Lambda_0 \supsetneq \cdots \supsetneq \Lambda_{n-1}` of a
segment of a periodic lattice chain are identified with $`M` by bases, this is the direct-sum
embedding of the product of the Grassmannians of the lattices $`\Lambda_i` into the Grassmannian of
their direct sum $`\oplus \Lambda_i`. Composed with the closed immersion of a lattice-chain
incidence scheme into the product ({name}`TauCeti.AlgebraicGeometry.transitionSchemeι`), it embeds
the chain model into a single Grassmannian of the total lattice. In particular, for finite $`M`, a
morphism $`f` to the product is a closed immersion as soon as
$`f \gg \operatorname{flagGrassmannianProductPiHom}(R, M, q)` is one
({name}`AlgebraicGeometry.IsClosedImmersion.of_comp_isClosedImmersion`), so that closedness of a
morphism into the chain model can be tested in the Grassmannian of the total lattice. For two
factors and two modules this is
{name (scope := "TauCeti.AlgebraicGeometry.Grassmannian.Prod")}`Module.Grassmannian.schemeProdHom`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom` applied to $`R`, $`M` and $`q`:
  the direct-sum morphism
  $`\prod_i G(q(i), M) \longrightarrow G(\sum_i q(i), \operatorname{Fin}(n) \to M)`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom)}`flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom`:
  on points it sends $`(N i)_i` to $`\prod_i N(i)`.
* {forward}`TauCeti.AlgebraicGeometry.eq_flagGrassmannianProductPiHom`: it is the unique morphism
  doing so.
* {forward}`TauCeti.AlgebraicGeometry.flagGrassmannianProductPiHom_toSpec`: it is a morphism over
  $`\operatorname{Spec} R`.
* {forward}`TauCeti.AlgebraicGeometry.mono_flagGrassmannianProductPiHom`: it is a monomorphism.
* {forward}`TauCeti.AlgebraicGeometry.isClosedImmersion_flagGrassmannianProductPiHom`: for finite
  $`M` it is a closed immersion.

## References

* M. Kisin and G. Pappas, _Integral models of Shimura varieties with parahoric level structure_,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
* [The Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV), for proper
  monomorphisms.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
  {q : Fin n → ℕ}

variable (R M q) in
/-- *The direct-sum morphism of a finite product of Grassmannian schemes.* The morphism
$`\prod_i G(q(i), M) \longrightarrow G(\sum_i q(i), \operatorname{Fin}(n) \to M)` sending a family
of points $`(N i)_i` over an {lean}`R`-algebra $`A` to their direct sum
$`\prod_i N(i) \subseteq A \otimes_{R} (\operatorname{Fin}(n) \to M)`
({forward}`flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom`). -/
noncomputable def flagGrassmannianProductPiHom :
    (flagGrassmannianProduct R M q).left ⟶ scheme R (Fin n → M) (∑ i, q i) :=
  Scheme.homOfAffinePointsOver (flagGrassmannianProduct R M q).hom
    (fun _ _ _ a ha ↦
      toSchemeHom (piBaseChange (flagGrassmannianProductHomEquiv (Over.homMk a ha))))
    fun _ _ _ _ _ _ f _ _ _ ↦ by
      rw [← toSchemeHom_map, map_piBaseChange]
      exact congrArg _ (congrArg _ (funext (flagGrassmannianProductHomEquiv_apply_of_comp f rfl)))

/-- *The direct-sum morphism on affine points.* A morphism
$`a : \operatorname{Spec} A \longrightarrow \prod_i G(q(i), M)` over $`\operatorname{Spec} R`,
followed by {name}`flagGrassmannianProductPiHom`, classifies the direct sum of the family of points
classified by {lean}`a`. -/
theorem comp_flagGrassmannianProductPiHom {A : Type u} [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ (flagGrassmannianProduct R M q).left)
    (ha : a ≫ (flagGrassmannianProduct R M q).hom = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    a ≫ flagGrassmannianProductPiHom R M q =
      toSchemeHom (piBaseChange (flagGrassmannianProductHomEquiv (Over.homMk a ha))) :=
  Scheme.comp_homOfAffinePointsOver _ _ _ a ha

/-- *The direct-sum morphism on points.* The morphism classifying a family of points $`(N i)_i` over
an {lean}`R`-algebra {lean}`A`, followed by {name}`flagGrassmannianProductPiHom`, classifies their
direct sum. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductHomEquiv_symm_comp_flagGrassmannianProductPiHom {A : Type u}
    [CommRing A] [Algebra R A] (N : ∀ i, G(q i, A ⊗[R] M; A)) :
    (flagGrassmannianProductHomEquiv.symm N).left ≫ flagGrassmannianProductPiHom R M q =
      toSchemeHom (piBaseChange N) := by
  rw [comp_flagGrassmannianProductPiHom _ (Over.w _), Over.homMk_eta, Equiv.apply_symm_apply]

/-- *Uniqueness of the direct-sum morphism.* A morphism
$`\prod_i G(q(i), M) \longrightarrow G(\sum_i q(i), \operatorname{Fin}(n) \to M)` sending every
family of points over every {lean}`R`-algebra to its direct sum is
{name}`flagGrassmannianProductPiHom`. -/
theorem eq_flagGrassmannianProductPiHom
    {g : (flagGrassmannianProduct R M q).left ⟶ scheme R (Fin n → M) (∑ i, q i)}
    (hg : ∀ (A : Type u) [CommRing A] [Algebra R A] (N : ∀ i, G(q i, A ⊗[R] M; A)),
      (flagGrassmannianProductHomEquiv.symm N).left ≫ g = toSchemeHom (piBaseChange N)) :
    g = flagGrassmannianProductPiHom R M q :=
  Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R M q).hom fun A _ _ a ha ↦ by
    -- `a` is the morphism classifying the family of points it determines
    have h := hg A (flagGrassmannianProductHomEquiv (Over.homMk a ha))
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (comp_flagGrassmannianProductPiHom a ha).symm

/-- The direct-sum morphism is a morphism over $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductPiHom_toSpec :
    flagGrassmannianProductPiHom R M q ≫ toSpec R (Fin n → M) (∑ i, q i) =
      (flagGrassmannianProduct R M q).hom :=
  Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R M q).hom fun A _ _ a ha ↦ by
    rw [reassoc_of% comp_flagGrassmannianProductPiHom a ha, toSchemeHom_toSpec, ha]

/-- *The direct-sum morphism is a monomorphism*: a family of points is determined by its direct
sum. -/
instance mono_flagGrassmannianProductPiHom : Mono (flagGrassmannianProductPiHom R M q) := by
  refine ⟨fun {T} g h hgh ↦ Scheme.hom_ext_of_forall_spec fun B b ↦ ?_⟩
  have hb : (b ≫ h) ≫ flagGrassmannianProductPiHom R M q =
      (b ≫ g) ≫ flagGrassmannianProductPiHom R M q := by
    simp [hgh]
  generalize b ≫ g = a at hb ⊢
  generalize b ≫ h = a' at hb ⊢
  induction a using Scheme.affinePointOver_induction (flagGrassmannianProduct R M q).hom with
  | over A a ha =>
    -- `a'` lies over `Spec R` through the same algebra structure, so it is a family of points too
    have ha' : a' ≫ (flagGrassmannianProduct R M q).hom =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      simpa [ha] using congrArg (· ≫ toSpec R (Fin n → M) (∑ i, q i)) hb
    rw [comp_flagGrassmannianProductPiHom a ha, comp_flagGrassmannianProductPiHom a' ha'] at hb
    exact (congrArg CommaMorphism.left (flagGrassmannianProductHomEquiv.injective
      (piBaseChange_inj.1 (toSchemeHom_injective hb)))).symm

/-- For finite {lean}`M`, the direct-sum morphism is proper. -/
instance isProper_flagGrassmannianProductPiHom [Module.Finite R M] :
    IsProper (flagGrassmannianProductPiHom R M q) := by
  have : IsProper (flagGrassmannianProductPiHom R M q ≫ toSpec R (Fin n → M) (∑ i, q i)) := by
    rw [flagGrassmannianProductPiHom_toSpec]
    infer_instance
  exact IsProper.of_comp _ (toSpec R (Fin n → M) (∑ i, q i))

/-- *The direct-sum embedding of a finite product of Grassmannians.* For finite {lean}`M`, the
direct-sum morphism
$`\prod_i G(q(i), M) \longrightarrow G(\sum_i q(i), \operatorname{Fin}(n) \to M)` is a closed
immersion. -/
instance isClosedImmersion_flagGrassmannianProductPiHom [Module.Finite R M] :
    IsClosedImmersion (flagGrassmannianProductPiHom R M q) :=
  (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩

end TauCeti.AlgebraicGeometry
