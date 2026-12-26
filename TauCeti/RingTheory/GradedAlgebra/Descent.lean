/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.Flat.EffectiveDescent
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Effective descent for graded algebras

Let $`S` be an $`R`-algebra and let $`D` be a descent datum, in the sense of
{name}`TauCeti.Algebra.DescentDatum` with parameters $`R`, $`S`, $`B`, on an $`S`-algebra $`B`
graded by $`\mathcal{B} : \iota \to \operatorname{Submodule}(S, B)`. The datum is _graded_
({forward}`TauCeti.Algebra.DescentDatum.IsGraded`) when its coaction
$`\theta : B \to S \otimes_{R} B` maps each piece $`\mathcal{B} i` into
$`S \otimes_{R} \mathcal{B} i`; in terms of the gluing isomorphism
$`B \otimes_{R} S \cong S \otimes_{R} B`, the isomorphism preserves degrees.

For a graded datum the homogeneous components of an invariant element are invariant, so the
descended $`R`-algebra $`\operatorname{descended}(D) = \{ b \mid \theta(b) = 1 \otimes b \}` is
graded by its intersections with the pieces of $`\mathcal{B}`. When $`S` is flat over $`R`, the
effectivity isomorphism {name}`TauCeti.Algebra.DescentDatum.baseChangeEquiv` of $`D`, an
$`S`-algebra isomorphism $`S \otimes_{R} \operatorname{descended}(D) \simeq_{S} B`, is then an
isomorphism of graded algebras: it identifies
$`S \otimes_{R} (\operatorname{descended}(D) \cap \mathcal{B}(i))` with $`\mathcal{B} i` for
every $`i`. Thus graded descent data are effective in the category of graded algebras.

Graded descent data arise on homogeneous coordinate rings: over an affine base, a descent datum on a
projective scheme $`X` together with a compatible descent datum on a relatively ample line bundle
$`L` induces a graded descent datum on the section ring $`\bigoplus_{n} \Gamma(X, L^{n})`. The
projective spectrum of $`B` is then the base change of the projective spectrum of the descended
graded algebra ({module -checked}`TauCeti.AlgebraicGeometry.Descent.Proj`).

## Main definitions

* {forward}`TauCeti.Algebra.DescentDatum.IsGraded` of $`D` and $`\mathcal{B}`: the coaction of
  $`D` preserves the grading $`\mathcal{B}`.
* {forward}`TauCeti.Algebra.DescentDatum.gradedCoaction` of $`D` and $`\mathcal{B}`: the coaction
  as a homomorphism of graded algebras $`B \to S \otimes_{R} B`.
* {forward}`TauCeti.Algebra.DescentDatum.descendedGrading` of $`D` and $`\mathcal{B}`: the
  grading of the descended algebra, a graded algebra when $`D` is graded.

## Main results

* {forward}`TauCeti.Algebra.DescentDatum.isHomogeneous_descended`: the descended algebra of a graded
  descent datum is a homogeneous subalgebra.
* {forward}`TauCeti.Algebra.DescentDatum.baseChangeEquiv_mem_iff`: *effectivity of graded descent.*
  If $`S` is flat over $`R`, the effectivity isomorphism
  $`S \otimes_{R} \operatorname{descended}(D) \simeq B` carries the degree-$`i` piece
  $`S \otimes_{R} (\operatorname{descended}(D) \cap \mathcal{B}(i))` exactly onto $`\mathcal{B} i`.
* {forward}`TauCeti.Algebra.DescentDatum.isGraded_baseChange`: the canonical descent datum on the
  base change $`S \otimes_{R} A` of a graded $`R`-algebra is graded.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII, §7
  (effectivity of descent data in the presence of an ample invertible sheaf).
* The Stacks Project, Chapter _Descent_, Section _Descent data for schemes over schemes_.
-/

public section

open TensorProduct DirectSum

namespace TauCeti

namespace Algebra

namespace DescentDatum

section Semiring

variable {ι R S B : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [CommSemiring S]
  [Algebra R S] [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- A descent datum on a graded algebra {lean}`B` is _graded_ when its coaction
$`B \to S \otimes_{R} B` maps each homogeneous piece $`\mathcal{B} i` into
$`S \otimes_{R} \mathcal{B} i`. -/
class IsGraded (D : DescentDatum R S B) (ℬ : ι → Submodule S B) : Prop where
  /-- The coaction maps the degree-{lean}`i` piece into its base change. -/
  coaction_mem {i : ι} {b : B} : b ∈ ℬ i → D.coaction b ∈ ((ℬ i).restrictScalars R).baseChange S

variable (D : DescentDatum R S B) (ℬ : ι → Submodule S B)

/-- The grading of the descended algebra: its degree-{lean}`i` piece consists of the invariant
elements which lie in {lean}`ℬ i`. -/
abbrev descendedGrading (i : ι) : Submodule R D.descended :=
  D.descended.grading (ℬ · |>.restrictScalars R) i

omit [DecidableEq ι] [AddMonoid ι] in
theorem mem_descendedGrading_iff {i : ι} {a : D.descended} :
    a ∈ D.descendedGrading ℬ i ↔ (a : B) ∈ ℬ i :=
  Subalgebra.mem_grading_iff _ _

/-- The inclusion of the descended algebra into {lean}`B`, as a homomorphism of graded rings. -/
def descendedGradedVal : D.descendedGrading ℬ →+*ᵍ ℬ where
  __ := (D.descended.val : D.descended →+* B)
  map_mem := D.mem_descendedGrading_iff ℬ |>.mp

omit [DecidableEq ι] [AddMonoid ι] in
@[simp]
theorem coe_descendedGradedVal : ⇑(D.descendedGradedVal ℬ) = Subtype.val :=
  (rfl)

omit [DecidableEq ι] [AddMonoid ι] in
/-- The inclusion of the descended graded algebra commutes with the structure maps from {lean}`R`.
-/
theorem descendedGradedVal_algebraMap (r : R) :
    D.descendedGradedVal ℬ (algebraMap R D.descended r) = algebraMap R B r :=
  D.descended.val.commutes r

variable [GradedAlgebra ℬ] [D.IsGraded ℬ]

/-- The coaction of a graded descent datum, as a homomorphism of graded {lean}`S`-algebras from
{lean}`B` to $`S \otimes_{R} B` with the base-changed grading. -/
def gradedCoaction : ℬ →ₐᵍ[S] fun i ↦ ((ℬ i).restrictScalars R).baseChange S where
  __ := D.coaction
  map_mem := IsGraded.coaction_mem

@[simp]
theorem coe_gradedCoaction : ⇑(D.gradedCoaction ℬ) = D.coaction :=
  (rfl)

/-- The coaction of a graded descent datum commutes with taking homogeneous components. -/
theorem coaction_decompose (b : B) (i : ι) :
    D.coaction (decompose ℬ b i) =
      decompose (fun i ↦ ((ℬ i).restrictScalars R).baseChange S) (D.coaction b) i :=
  (D.gradedCoaction ℬ).map_directSumDecompose

/-- The descended algebra of a graded descent datum is homogeneous: every homogeneous component
of an invariant element is invariant. -/
theorem isHomogeneous_descended :
    SetLike.IsHomogeneous (ℬ · |>.restrictScalars R) D.descended := by
  intro i b hb
  rw [mem_descended_iff] at hb ⊢
  -- The right tensor inclusion is graded, so it also commutes with homogeneous components.
  have h1 : (1 : S) ⊗ₜ[R] (decompose ℬ b i : B) =
      decompose (fun i ↦ ((ℬ i).restrictScalars R).baseChange S) ((1 : S) ⊗ₜ[R] b) i :=
    (GradedAlgHom.includeRight S (ℬ · |>.restrictScalars R)).map_directSumDecompose
  exact (D.coaction_decompose ℬ b i).trans (hb ▸ h1.symm)

/-- The descended algebra of a graded descent datum is graded by its intersections with the
pieces of {lean}`ℬ`. -/
noncomputable instance instGradedAlgebraDescendedGrading : GradedAlgebra (D.descendedGrading ℬ) :=
  Subalgebra.gradedAlgebra (D.isHomogeneous_descended ℬ)

omit [DecidableEq ι] [AddMonoid ι] in
/-- The canonical descent datum $`s \otimes a \mapsto s \otimes (1 \otimes a)` on the base change
$`S \otimes_{R} A` of an {lean}`R`-algebra graded by {lean}`𝒜` is graded for the base-changed
grading $`S \otimes_{R} \mathcal{A} i`. -/
instance isGraded_baseChange {A : Type*} [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) :
    (baseChange R S A).IsGraded fun i ↦ (𝒜 i).baseChange S where
  coaction_mem {i x} hx := by
    obtain ⟨x, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simpa using Submodule.tmul_mem_baseChange_of_mem (R := R)
        (p := ((𝒜 i).baseChange S).restrictScalars R) s
        (Submodule.tmul_mem_baseChange_of_mem (R := R) (1 : S) a.property)
    | add x y hx hy => simpa using add_mem hx hy

end Semiring

section Ring

variable {ι R S B : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing R] [CommRing S]
  [Algebra R S] [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  (D : DescentDatum R S B) (ℬ : ι → Submodule S B) [GradedAlgebra ℬ] [D.IsGraded ℬ]

/-- The comparison $`s \otimes a \mapsto s \cdot a` from the base change of the descended graded
algebra, as a homomorphism of graded {lean}`S`-algebras. -/
private noncomputable def gradedBaseChangeHom :
    (fun i ↦ (D.descendedGrading ℬ i).baseChange S) →ₐᵍ[S] ℬ :=
  GradedAlgHom.liftEquiv _ _ (Subalgebra.gradedVal D.descended (ℬ · |>.restrictScalars R))

private theorem coe_gradedBaseChangeHom [Module.Flat R S] :
    ⇑(D.gradedBaseChangeHom ℬ) = D.baseChangeEquiv := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp [gradedBaseChangeHom]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- *Effectivity of graded descent.* If {lean}`S` is flat over {lean}`R`, the effectivity
isomorphism {lean}`S ⊗[R] D.descended ≃ₐ[S] B` of a graded descent datum is an isomorphism of graded
algebras: it carries $`S \otimes_{R} (\operatorname{descended}(D) \cap \mathcal{B}(i))` exactly onto
{lean}`ℬ i`. -/
@[simp]
theorem baseChangeEquiv_mem_iff [Module.Flat R S] {x : S ⊗[R] D.descended} {i : ι} :
    D.baseChangeEquiv x ∈ ℬ i ↔ x ∈ (D.descendedGrading ℬ i).baseChange S := by
  rw [← D.coe_gradedBaseChangeHom ℬ]
  exact Graded.map_mem_iff_of_injective _
    (D.coe_gradedBaseChangeHom ℬ ▸ D.baseChangeEquiv.injective)

end Ring

end DescentDatum

end Algebra

end TauCeti
