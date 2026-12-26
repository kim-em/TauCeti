/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Determinant.Conjugate
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Conjugate
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a conjugate bundle

For a complex vector bundle $`E \to B` of any rank, the first Chern class of the conjugate bundle is
the negative, $`c_1(\operatorname{conj}(E)) = -c_1(E)`
({forward}`TauCeti.firstChernClass_conjugateBundle`). The determinant line of
$`\operatorname{conj}(E)` is the conjugate of the determinant line of $`E`
({name}`TauCeti.DetBundle.conjugateHomeomorph`), and conjugating a line negates its Euler class
({name}`TauCeti.complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one`). A bundle carried to
another by fibrewise conjugate-linear isomorphisms over a continuous map $`g` therefore has the
negative of the pulled-back class, $`c_1(E') = -g^* c_1(E)`
({forward}`TauCeti.firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise`).

*Universal lines.* For a complex line $`U` over $`X` times a parameter space $`Y`, the slant
products $`c_1(U) / x`, by the class $`[x_0]` of a point of $`X` and by loops in $`X`, are the point
class and the loop classes of $`Y`. Suppose a map of parameter spaces $`g : Y \to Y'` is covered by
a conjugate-linear isomorphism from $`U` to the universal line $`U'` over $`X \times Y'`. Then $`g`
pulls the slant products of $`U'` back to the negatives of those of $`U`,
$`g^* (c_1(U') / x) = -(c_1(U) / x)`
({forward}`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise`).
This is the situation of charge conjugation in Seiberg–Witten theory: the map from the
configurations of a $`\mathrm{Spin}^c` structure to those of its conjugate,
$`(A, \psi) \mapsto (\bar{A}, j \psi)`, acts on the universal charge-one line by the
conjugate-linear map $`j`, so it pulls the point class $`\mu` back to $`-\mu`, and each loop class
to its negative.

## Main results

* {forward}`TauCeti.firstChernClass_conjugateBundle`: $`c_1(\operatorname{conj}(E)) = -c_1(E)`.
* {forward}`TauCeti.firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise`:
  $`c_1(E') = -g^* c_1(E)` for a fibrewise conjugate-linear isomorphism $`E'_{b'} \simeq E_{g b'}`.
* {forward}`TauCeti.firstChernClass_eq_neg_of_conjugateFiberwise`: the same over a common base.
* {forward}`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise`:
  $`g^* (c_1(U') / x) = -(c_1(U) / x)` for a conjugate-linear isomorphism
  $`U_{x, y} \simeq U'_{x, g y}`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14, Lemma 14.9 (the conjugate bundle).
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609 (charge conjugation and the universal line bundles of Seiberg–Witten moduli spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

section Base

variable {B : Type} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- *The first Chern class of the conjugate bundle is the negative*: for a complex vector
bundle {lean}`E` of any rank, $`c_1(\operatorname{conj}(E)) = -c_1(E)`. -/
@[simp]
theorem firstChernClass_conjugateBundle :
    firstChernClass (Conjugate F) (ConjugateBundle E) = -firstChernClass F E := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  -- `det (conj E)` is isomorphic to `conj (det E)`, whose Euler class is that of `det E` negated.
  have h : finrank ℂ (Conjugate ℂ) = 0 + 1 := Conjugate.finrank_complex (V := ℂ) ▸ finrank_self ℂ
  rw [complexEulerClass_eq_of_fiberwise (F := Conjugate ℂ)
    (E := ConjugateBundle (DetBundle ℂ F E)) h (finrank_self ℂ)
    (DetBundle.continuous_conjugateEquiv (F := F) (E := E)),
    complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one]

section BaseMap

variable {B' : Type} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {E' : B' → Type} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℂ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']

/-- *Conjugate-linear bundle maps negate the first Chern class.* For a fibrewise conjugate-linear
isomorphism $`\varphi b' : E'_{b'} \simeq E_{g b'}` over a continuous map $`g : B' \to B`,
continuous on total spaces, $`c_1(E') = -g^* c_1(E)`. -/
theorem firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise {g : C(B', B)}
    {φ : ∀ b', E' b' ≃L⋆[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    firstChernClass F' E' =
      -TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (firstChernClass F E) := by
  -- Followed by the identity `E ≃ conj E`, which is conjugate linear, `φ` is complex linear.
  let ψ : ∀ b', E' b' ≃L[ℂ] ConjugateBundle E (g b') := fun b' ↦ (φ b').trans Conjugate.toConjL
  have hψ : Continuous fun v : TotalSpace F' E' ↦
      TotalSpace.mk' (Conjugate F) (g v.proj) (ψ v.proj v.snd) :=
    ((ConjugateBundle.toConjHomeomorph F E).continuous.comp hφ).congr fun v ↦
      ConjugateBundle.toConjHomeomorph_mk _ _
  rw [firstChernClass_eq_singularCohomologyMap_of_fiberwise hψ, firstChernClass_conjugateBundle,
    map_neg]

end BaseMap

/-- *Conjugate-linear isomorphisms negate the first Chern class.* For a fibrewise conjugate-linear
isomorphism $`\varphi b : E'_b \simeq E_b`, continuous on total spaces, between complex vector
bundles with model fibres {lean}`F'` and {lean}`F`, $`c_1(E') = -c_1(E)`. -/
theorem firstChernClass_eq_neg_of_conjugateFiberwise
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : B → Type} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
    [∀ b, Module ℂ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
    [VectorBundle ℂ F' E'] {φ : ∀ b, E' b ≃L⋆[ℂ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) :
    firstChernClass F' E' = -firstChernClass F E := by
  rw [firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise (g := ContinuousMap.id B)
    hφ]
  exact congrArg _ (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) _)

end Base

/-! ### Slant products of conjugate universal lines -/

section Slant

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {X Y Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {D' : X × Y' → Type} [∀ p, AddCommGroup (D' p)] [∀ p, Module ℂ (D' p)]
  [∀ p, TopologicalSpace (D' p)] [TopologicalSpace (TotalSpace F' D')] [FiberBundle F' D']
  [VectorBundle ℂ F' D']
  {R S : ModuleCat.{0} ℤ}

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules, as in
`TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant`. -/
attribute [local instance 1100] ModuleCat.instLinear

/-- *A conjugate-linear map of universal lines pulls their slant products back to the negatives.*
Let {lean}`D` and {lean}`D'` be complex vector bundles over $`X \times Y` and $`X \times Y'`, and
$`g : Y \to Y'` a continuous map covered by fibrewise conjugate-linear isomorphisms
$`\varphi p : D_{x, y} \simeq D'_{x, g y}`, continuous on total spaces. Then for every homology
class $`x \in H_p(X; R)` and $`p + q = 2`, $`g^* (c_1(D') / x) = -(c_1(D) / x)`. For universal lines
over a moduli space, with {lean}`x` the class of a point or of a loop of {lean}`X`, this says that
{lean}`g` pulls the point class and the loop classes of the target back to the negatives of those of
the source. -/
theorem singularCohomologyMap_singularSlant_firstChernClass_eq_neg_of_conjugateFiberwise
    {g : C(Y, Y')} {φ : ∀ p : X × Y, D p ≃L⋆[ℂ] D' (p.1, g p.2)}
    (hφ : Continuous fun v : TotalSpace F D ↦
      TotalSpace.mk' F' (v.proj.1, g v.proj.2) (φ v.proj v.snd))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y') u p q
          2 h x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y') 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F' D'))) =
      -TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h
        x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) := by
  -- `c₁(D)` is the negative of `c₁` of the pullback of `D'` along `id × g`, whose slant products
  -- are the pullbacks along `g` of those of `D'`.
  have hD : firstChernClass F D =
      -firstChernClass F' ((⇑((ContinuousMap.id X).prodMap g)) *ᵖ D') := by
    rw [firstChernClass_pullback]
    exact firstChernClass_eq_neg_singularCohomologyMap_of_conjugateFiberwise hφ
  rw [hD]
  symm
  -- The negation lives on `TopCat.of (X × Y)` and the `eqToHom` on `TopCat.of X ⊗ TopCat.of Y`, so
  -- `rw [map_neg]` does not see it.
  refine ((congrArg _ ((congrArg _ (map_neg _ _)).trans (map_neg _ _))).trans
    (neg_neg _)).trans ?_
  rw [singularSlant_firstChernClass_pullback_prodMap, TopCat.ofHom_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end Slant

end TauCeti
