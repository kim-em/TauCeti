/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.RingTheory.TensorProduct.Maps

import TauCeti.RingTheory.Flat.Amitsur.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Effective faithfully flat descent for algebras

Let $`S` be an $`R`-algebra. A descent datum on an $`S`-algebra $`B` relative to $`R \to S` is
recorded as an $`S`-algebra map $`\theta : B \to S \otimes_{R} B` (the _coaction_) which is a
section of the multiplication map $`S \otimes_{R} B \to B` and satisfies the coassociativity
condition $`(id \otimes \theta) \circ \theta = (id \otimes (1 \otimes \cdot)) \circ \theta` in
$`S \otimes_{R} (S \otimes_{R} B)`.

The definitions of descent data and their morphisms, and the equivalence with classical gluing
data below, allow commutative semirings $`R` and $`S` and a possibly noncommutative semiring $`B`.
The flatness and effectivity results assume rings.

The coaction formulation is equivalent to the classical isomorphism-plus-cocycle formulation
{forward}`TauCeti.Algebra.IsoDescentDatum`: an isomorphism of $`S \otimes_{R} S`-algebras
$`\varphi : B \otimes_{R} S \cong S \otimes_{R} B` with
$`\varphi_{13} = \varphi_{23} \circ \varphi_{12}` on $`B \otimes_{R} S \otimes_{R} S`. The
equivalence {forward}`TauCeti.Algebra.DescentDatum.equivIsoDescentDatum` is given by
$`\theta b = \varphi (b \otimes 1)` and $`\varphi(b \otimes t) = \theta(b) \cdot (1 \otimes t)`. The
cocycle condition corresponds to coassociativity, while the counit equation (the normalisation of
$`\varphi` along the diagonal) is not imposed on $`\varphi`: it follows from the cocycle condition
and the invertibility of $`\varphi`. For commutative $`B`, $`B \otimes_{R} S` and $`S \otimes_{R} B`
are the coordinate rings of the two pullbacks of $`\operatorname{Spec} B` along the projections
$`\operatorname{Spec} (S \otimes_{R} S) \to \operatorname{Spec} S`, so
{forward (full := TauCeti.Algebra.IsoDescentDatum)}`IsoDescentDatum` is the usual scheme-theoretic
descent datum on an affine scheme over $`\operatorname{Spec} S`, and the equivalence makes the
results below available for it.

Forgetting the multiplication, a descent datum is in particular a coalgebra for the comonad
$`S \otimes_{R} -` on $`S`-modules (the module form of descent, behind Mathlib's comonadicity result
for extension of scalars); the algebra structure adds the requirement that the coaction be an
$`S`-algebra map.

Since $`\operatorname{Spec}` is an anti-equivalence between commutative $`R`-algebras and affine
schemes over $`\operatorname{Spec} R`, the results below are effective descent for affine schemes
along a faithfully flat morphism $`\operatorname{Spec} S \to \operatorname{Spec} R` of affine
schemes (the scheme-theoretic statements are in
{module -checked}`TauCeti.AlgebraicGeometry.Descent.Affine`):

* {forward}`TauCeti.Algebra.DescentDatum.baseChangeEquiv` (effectivity): if $`S` is flat over $`R`,
  the descended algebra $`\operatorname{descended}(D) = \{b \mid \theta(b) = 1 \otimes b\}`
  satisfies $`S \otimes_{R} \operatorname{descended}(D) \simeq B`, and
  {forward (full := TauCeti.Algebra.DescentDatum.coaction_baseChangeEquiv)}`coaction_baseChangeEquiv`
  identifies $`\theta` with the canonical datum on $`S \otimes_{R} \operatorname{descended}(D)`.
* {forward}`TauCeti.Algebra.DescentDatum.toBaseChangeDescended`: the inverse of
  {forward (full := TauCeti.Algebra.DescentDatum.baseChangeEquiv)}`baseChangeEquiv` as a morphism
  from $`D` to the canonical descent datum on $`S \otimes_{R} \operatorname{descended}(D)`.
* {forward}`TauCeti.Algebra.DescentDatum.descended_baseChange`: if $`S` is faithfully flat over
  $`R`, the canonical datum on $`S \otimes_{R} A` descends to (the image of) $`A`.
* {forward}`TauCeti.Algebra.DescentDatum.equivDescended` (uniqueness): if $`S` is faithfully flat
  over $`R`, every $`R`-algebra $`A` with $`S \otimes_{R} A \simeq B` compatibly with the descent
  data is isomorphic to {forward}`TauCeti.Algebra.DescentDatum.descended` of $`D`.

Morphisms of descent data ({forward}`TauCeti.Algebra.DescentDatum.Hom`, $`S`-algebra maps
intertwining the coactions) descend as well. Together with effectivity, this says that
$`A \mapsto \operatorname{baseChange}(R, S, A)` from $`R`-algebras to algebras with descent data is
fully faithful and essentially surjective when $`S` is faithfully flat over $`R`:

* {forward}`TauCeti.Algebra.DescentDatum.homEquiv` (descent of morphisms): if $`S` is flat over
  $`R`, morphisms of descent data $`D \to D'` correspond to $`R`-algebra maps
  $`\operatorname{descended}(D) \to \operatorname{descended}(D')`, compatibly with identities and
  composition ({forward (full := TauCeti.Algebra.DescentDatum.Hom.descend_id)}`Hom.descend_id`,
  {forward (full := TauCeti.Algebra.DescentDatum.Hom.descend_comp)}`Hom.descend_comp`) and with
  {forward (full := TauCeti.Algebra.DescentDatum.baseChangeEquiv)}`baseChangeEquiv`
  ({forward (full := TauCeti.Algebra.DescentDatum.Hom.toAlgHom_baseChangeEquiv)}`Hom.toAlgHom_baseChangeEquiv`).
* {forward}`TauCeti.Algebra.DescentDatum.baseChangeHomEquiv` (full faithfulness): if $`S` is
  faithfully flat over $`R`, the $`R`-algebra maps $`A \to A'` are exactly the morphisms between the
  canonical descent data on $`S \otimes_{R} A` and $`S \otimes_{R} A'`.

Forming the descended algebra commutes with arbitrary base change $`R \to R'`:

* {forward}`TauCeti.Algebra.DescentDatum.exact_lTensor_descended_val` and
  {forward (full := TauCeti.Algebra.DescentDatum.lTensor_descended_val_injective)}`lTensor_descended_val_injective`:
  if $`S` is faithfully flat over $`R`, then
  $`M \otimes_{R} \operatorname{descended}(D) \to M \otimes_{R} B \rightrightarrows M \otimes_{R} (S \otimes_{R} B)`
  is an equalizer for every $`R`-module $`M`.
* {forward}`TauCeti.Algebra.DescentDatum.tensorDescendedEquiv`: if $`S` is faithfully flat over $`R`
  and a descent datum $`D'` on $`B'` relative to $`R' \to S'` is the base change of $`D` along
  $`R \to R'` (that is, $`S' = R' \otimes_{R} S` and $`B' = R' \otimes_{R} B` compatibly with the
  coactions), then
  $`R' \otimes_{R} \operatorname{descended}(D) \simeq \operatorname{descended}(D')`. This is the
  compatibility on overlaps needed to glue the descents over the affine opens of a non-affine base.

The faithfully flat input is the exactness of the Amitsur sequence
$`M \to S \otimes_{R} M \rightrightarrows S \otimes_{R} (S \otimes_{R} M)` for an arbitrary
$`R`-module $`M` ({name}`Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`), which generalises
Mathlib's {name}`Algebra.IsEffective.of_faithfullyFlat` (the case $`M = R`, after identifying
$`S \otimes_{R} R` with $`S`).

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII,
  Théorème 2.1 (effective descent for affine morphisms along faithfully flat quasi-compact
  morphisms).
* The Stacks Project, Chapter _Descent_, Section _Descent for modules_ (the Amitsur complex
  argument used here, and the isomorphism-plus-cocycle definition of a descent datum).
-/

public section

open TensorProduct

namespace TauCeti

namespace Algebra

section Semiring

variable (R S B : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- A descent datum on the {lean}`S`-algebra {lean}`B` relative to $`R \to S`, in coalgebra form: an
{lean}`S`-algebra map {forward (full := TauCeti.Algebra.DescentDatum.coaction)}`coaction`
$`: B \to S \otimes_{R} B` (where {lean}`S` acts on the left factor) which is a section of the
multiplication map $`s \otimes b \mapsto s \cdot b` and is coassociative. In terms of the classical
gluing isomorphism $`\varphi : B \otimes_{R} S \cong S \otimes_{R} B` one has
$`\operatorname{coaction}(b) = \varphi(b \otimes 1)`;
{forward (full := TauCeti.Algebra.DescentDatum.counit_coaction)}`counit_coaction` is the
normalisation of $`\varphi` and {forward (full := TauCeti.Algebra.DescentDatum.coassoc)}`coassoc` is
the cocycle condition. -/
@[ext]
structure DescentDatum where
  /-- The coaction $`B \to S \otimes_{R} B`, linear over {lean}`S` acting on the left factor. -/
  coaction : B →ₐ[S] S ⊗[R] B
  /-- The coaction is a section of the multiplication map $`S \otimes_{R} B \to B`. -/
  counit_coaction (b : B) : Algebra.TensorProduct.mulLeft (coaction b) = b
  /-- The cocycle condition:
  $`(id \otimes \theta) \circ \theta = (id \otimes (1 \otimes \cdot)) \circ \theta`. -/
  coassoc (b : B) :
    Algebra.TensorProduct.map (AlgHom.id R S) (coaction.restrictScalars R) (coaction b) =
      Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeRight (coaction b)

namespace DescentDatum

attribute [simp] counit_coaction

variable {R S B} (D : DescentDatum R S B)

/-- The coaction of a descent datum is injective, being a section of the multiplication map. -/
theorem coaction_injective : Function.Injective D.coaction :=
  Function.LeftInverse.injective D.counit_coaction

/-- The algebra descended from a descent datum: the {lean}`R`-subalgebra of elements $`b` with
$`\operatorname{coaction}(b) = 1 \otimes b`. -/
def descended : Subalgebra R B :=
  AlgHom.equalizer (D.coaction.restrictScalars R) Algebra.TensorProduct.includeRight

@[simp]
theorem mem_descended_iff {b : B} : b ∈ D.descended ↔ D.coaction b = 1 ⊗ₜ b :=
  Iff.rfl

/-- The comparison map {lean}`S ⊗[R] D.descended → B`, $`s \otimes a \mapsto s \cdot a`. -/
private noncomputable def baseChangeHom : S ⊗[R] D.descended →ₐ[S] B :=
  AlgHom.liftEquiv R S D.descended B D.descended.val

private theorem coaction_baseChangeHom (x : S ⊗[R] D.descended) :
    D.coaction (D.baseChangeHom x) =
      Algebra.TensorProduct.map (AlgHom.id R S) D.descended.val x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    have ha : D.coaction a = 1 ⊗ₜ (a : B) := a.property
    rw [baseChangeHom, AlgHom.liftEquiv_tmul]
    simp [ha, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [hx, hy]

variable (R S) in
/-- The canonical descent datum on $`S \otimes_{R} A`, with coaction
$`s \otimes a \mapsto s \otimes (1 \otimes a)`. -/
noncomputable def baseChange (A : Type*) [Semiring A] [Algebra R A] :
    DescentDatum R S (S ⊗[R] A) where
  coaction := Algebra.TensorProduct.map (AlgHom.id S S) Algebra.TensorProduct.includeRight
  counit_coaction x := by
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  coassoc x := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem baseChange_coaction_tmul {A : Type*} [Semiring A] [Algebra R A] (s : S) (a : A) :
    (baseChange R S A).coaction (s ⊗ₜ a) = s ⊗ₜ (1 ⊗ₜ a) :=
  (rfl)

end DescentDatum

end Semiring

section Ring

variable (R S B : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

namespace DescentDatum

variable {R S B} (D : DescentDatum R S B)

private theorem baseChangeHom_bijective [Module.Flat R S] :
    Function.Bijective D.baseChangeHom := by
  have hθ : ∀ x : S ⊗[R] D.descended,
      D.coaction (D.baseChangeHom x) = (D.descended.val.toLinearMap).lTensor S x :=
    fun x ↦ by rw [coaction_baseChangeHom, AlgHom.lTensor_toLinearMap_apply]
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap D.descended.val.toLinearMap
      (fun _ _ h ↦ Subtype.ext h) ?_
    rw [← hθ, ← hθ, hxy]
  -- The coaction of `b` is killed by the base change of the equalizer pair, by coassociativity.
  have hexact : Function.Exact D.descended.val.toLinearMap
      ((D.coaction.restrictScalars R).toLinearMap -
        (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toLinearMap) := fun b ↦
    ⟨fun h ↦ ⟨⟨b, sub_eq_zero.mp h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact sub_eq_zero.mpr a.property⟩
  obtain ⟨x, hx⟩ := ((Module.Flat.lTensor_exact S hexact) (D.coaction b)).mp <| by
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, AlgHom.lTensor_toLinearMap_apply,
      AlgHom.lTensor_toLinearMap_apply, D.coassoc, sub_self]
  exact ⟨x, D.coaction_injective (by rw [hθ, hx])⟩

/-- *Effectivity of flat descent for algebras.* If {lean}`S` is flat over {lean}`R`, every descent
datum on {lean}`B` is effective: the descended algebra base changes back to {lean}`B`, via
$`s \otimes a \mapsto s \cdot a`. -/
noncomputable def baseChangeEquiv [Module.Flat R S] : S ⊗[R] D.descended ≃ₐ[S] B :=
  AlgEquiv.ofBijective D.baseChangeHom D.baseChangeHom_bijective

@[simp]
theorem baseChangeEquiv_tmul [Module.Flat R S] (s : S) (a : D.descended) :
    D.baseChangeEquiv (s ⊗ₜ a) = s • (a : B) := by
  simp [baseChangeEquiv, baseChangeHom, Algebra.smul_def]

/-- {name}`baseChangeEquiv` is compatible with the descent data: the coaction of {lean}`D` sends
$`s \cdot a`, for $`a` in the descended algebra, to $`s \otimes a`. Equivalently,
{name}`baseChangeEquiv` carries the canonical descent datum
$`s \otimes a \mapsto s \otimes (1 \otimes a)` on {lean}`S ⊗[R] D.descended` to {lean}`D`. -/
theorem coaction_baseChangeEquiv [Module.Flat R S] (x : S ⊗[R] D.descended) :
    D.coaction (D.baseChangeEquiv x) =
      Algebra.TensorProduct.map (AlgHom.id R S) D.descended.val x :=
  D.coaction_baseChangeHom x

/-- If {lean}`S` is faithfully flat over {lean}`R`, the canonical descent datum on
$`S \otimes_{R} A` descends to the image of {lean}`A`, i.e. the elements of the form $`1 \otimes a`.
-/
theorem descended_baseChange [Module.FaithfullyFlat R S] (A : Type*) [Ring A] [Algebra R A] :
    (baseChange R S A).descended = (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).range
    := by
  ext x
  have hθ : (baseChange R S A).coaction x = (TensorProduct.mk R S A 1).lTensor S x := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_descended_iff, hθ, ← sub_eq_zero, AlgHom.mem_range]
  simpa [Amitsur.d₀_def, eq_comm] using
    Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S A x

/-- *Uniqueness of descent.* If {lean}`S` is faithfully flat over {lean}`R`, {lean}`A` is an
{lean}`R`-algebra and $`e : S \otimes_{R} A \simeq B` is an {lean}`S`-algebra isomorphism carrying
$`1 \otimes A` into the descended algebra (equivalently, carrying the canonical descent datum on
$`S \otimes_{R} A` to {lean}`D`), then $`a \mapsto e (1 \otimes a)` is an isomorphism of {lean}`A`
onto {lean}`D.descended`. -/
noncomputable def equivDescended [Module.FaithfullyFlat R S] {A : Type*} [Ring A] [Algebra R A]
    (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a : A, e (1 ⊗ₜ a) ∈ D.descended) : A ≃ₐ[R] D.descended :=
  AlgEquiv.ofBijective
    (((e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight).codRestrict _
      fun a ↦ by simpa using he a)
    (by
      refine ⟨fun a a' h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
      · refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) A ?_
        simpa using e.injective congr(($h).val)
      -- The coaction of `D` is the transport of the canonical coaction along `e`.
      have hcompat : ∀ x, D.coaction (e x) =
          Algebra.TensorProduct.map (AlgHom.id R S) (e.toAlgHom.restrictScalars R)
            ((baseChange R S A).coaction x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul s a =>
          have h1 : e (s ⊗ₜ a) = s • e (1 ⊗ₜ a) := by
            rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
          simp [h1, (mem_descended_iff _).mp (he a), smul_tmul']
        | add x y hx hy => simp only [map_add, hx, hy]
      have hmem : e.symm b ∈ (baseChange R S A).descended := by
        refine (mem_descended_iff _).mpr ?_
        have hinj := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
          (e.restrictScalars R)).injective
        apply hinj
        have := hcompat (e.symm b)
        simp only [AlgEquiv.apply_symm_apply] at this
        simpa [← this] using hb
      rw [descended_baseChange] at hmem
      obtain ⟨a, ha⟩ := hmem
      have ha' : (1 : S) ⊗ₜ[R] a = e.symm b := by simpa using ha
      exact ⟨a, Subtype.ext <| by simp [ha']⟩)

@[simp]
theorem coe_equivDescended_apply [Module.FaithfullyFlat R S] {A : Type*} [Ring A] [Algebra R A]
    (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a : A, e (1 ⊗ₜ a) ∈ D.descended) (a : A) :
    (D.equivDescended e he a : B) = e (1 ⊗ₜ a) :=
  (rfl)

@[simp]
theorem baseChangeEquiv_symm_coe [Module.Flat R S] (a : D.descended) :
    D.baseChangeEquiv.symm a = 1 ⊗ₜ a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

/-- The effectivity comparison carries the right tensor inclusion to the inclusion of the
descended subalgebra. -/
theorem baseChangeEquiv_comp_includeRight [Module.Flat R S] :
    D.baseChangeEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : D.descended →ₐ[R] S ⊗[R] D.descended).toRingHom =
      (D.descended.val : D.descended →+* B) := by
  ext a
  -- Evaluate the bundled composite at the right inclusion to use the inverse comparison lemma.
  change D.baseChangeEquiv (1 ⊗ₜ a) = (a : B)
  rw [← D.baseChangeEquiv_symm_coe, AlgEquiv.apply_symm_apply]

/-- If {lean}`S` is flat over {lean}`R`, the inclusion of the descended algebra exhibits {lean}`B`
as its base change along $`R \to S`. -/
theorem isBaseChange_descended_val [Module.Flat R S] :
    IsBaseChange S (D.descended.val.toLinearMap : D.descended →ₗ[R] B) :=
  IsBaseChange.of_equiv D.baseChangeEquiv.toLinearEquiv fun a ↦ by simp

end DescentDatum

end Ring

section Semiring

variable (R S B : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

namespace DescentDatum

variable {R S B}

/-! ### Morphisms of descent data -/

section Hom

variable {B' B'' : Type*} [Semiring B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']
  [Semiring B''] [Algebra R B''] [Algebra S B''] [IsScalarTower R S B'']

/-- A morphism of descent data from {lean}`D` on {lean}`B` to {lean}`D'` on {lean}`B'`: an
{lean}`S`-algebra map $`f : B \to B'` intertwining the coactions,
$`\theta' \circ f = (id \otimes f) \circ \theta`. -/
@[ext]
structure Hom (D : DescentDatum R S B) (D' : DescentDatum R S B') where
  /-- The underlying {lean}`S`-algebra map. -/
  toAlgHom : B →ₐ[S] B'
  /-- The map intertwines the coactions. -/
  coaction_toAlgHom (b : B) : D'.coaction (toAlgHom b) =
    Algebra.TensorProduct.map (AlgHom.id R S) (toAlgHom.restrictScalars R) (D.coaction b)

namespace Hom

variable {D : DescentDatum R S B} {D' : DescentDatum R S B'} {D'' : DescentDatum R S B''}

variable (D) in
/-- The identity morphism of a descent datum. -/
def id : Hom D D where
  toAlgHom := AlgHom.id S B
  -- `(AlgHom.id S B).restrictScalars R` is definitionally `AlgHom.id R B`; Mathlib has no
  -- `AlgHom.restrictScalars_id` simp lemma, so `simp` cannot see this and we unify directly.
  coaction_toAlgHom b := (DFunLike.congr_fun Algebra.TensorProduct.map_id (D.coaction b)).symm

variable (D) in
@[simp]
theorem id_toAlgHom : (Hom.id D).toAlgHom = AlgHom.id S B :=
  (rfl)

/-- The composition of morphisms of descent data. -/
def comp (g : Hom D' D'') (f : Hom D D') : Hom D D'' where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  coaction_toAlgHom b := by
    have hc : (g.toAlgHom.comp f.toAlgHom).restrictScalars R =
        (g.toAlgHom.restrictScalars R).comp (f.toAlgHom.restrictScalars R) :=
      AlgHom.ext fun _ ↦ rfl
    rw [AlgHom.comp_apply, g.coaction_toAlgHom, f.coaction_toAlgHom, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, hc, AlgHom.comp_id]

@[simp]
theorem comp_toAlgHom (g : Hom D' D'') (f : Hom D D') :
    (g.comp f).toAlgHom = g.toAlgHom.comp f.toAlgHom :=
  (rfl)

/-- A morphism of descent data maps the descended algebra into the descended algebra. -/
theorem mem_descended (f : Hom D D') {b : B} (hb : b ∈ D.descended) :
    f.toAlgHom b ∈ D'.descended := by
  rw [mem_descended_iff] at hb ⊢
  rw [f.coaction_toAlgHom, hb]
  simp

/-- The morphism of descended algebras induced by a morphism of descent data. -/
def descend (f : Hom D D') : D.descended →ₐ[R] D'.descended :=
  ((f.toAlgHom.restrictScalars R).comp D.descended.val).codRestrict _
    fun a ↦ f.mem_descended a.property

@[simp]
theorem coe_descend_apply (f : Hom D D') (a : D.descended) :
    (f.descend a : B') = f.toAlgHom a :=
  (rfl)

@[simp]
theorem descend_id : (Hom.id D).descend = AlgHom.id R D.descended :=
  (rfl)

@[simp]
theorem descend_comp (g : Hom D' D'') (f : Hom D D') :
    (g.comp f).descend = g.descend.comp f.descend :=
  (rfl)

end Hom

end Hom

section BaseChange

variable {A A' : Type*} [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A']

/-- The morphism of canonical descent data $`S \otimes_{R} A \to S \otimes_{R} A'` induced by an
{lean}`R`-algebra map $`A \to A'`. -/
noncomputable def Hom.baseChange (f : A →ₐ[R] A') :
    Hom (DescentDatum.baseChange R S A) (DescentDatum.baseChange R S A') where
  toAlgHom := Algebra.TensorProduct.map (AlgHom.id S S) f
  coaction_toAlgHom x := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem Hom.baseChange_toAlgHom (f : A →ₐ[R] A') :
    (Hom.baseChange (S := S) f).toAlgHom = Algebra.TensorProduct.map (AlgHom.id S S) f :=
  (rfl)

end BaseChange

end DescentDatum

end Semiring

section Ring

variable (R S B : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

namespace DescentDatum

variable {R S B}

section Hom

variable {B' B'' : Type*} [Ring B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']
  [Ring B''] [Algebra R B''] [Algebra S B''] [IsScalarTower R S B'']

namespace Hom

variable {D : DescentDatum R S B} {D' : DescentDatum R S B'} {D'' : DescentDatum R S B''}

/-- Under the effectivity isomorphisms {name}`baseChangeEquiv`, a morphism of descent data is the
base change of the induced morphism of descended algebras. -/
theorem toAlgHom_baseChangeEquiv [Module.Flat R S] (f : Hom D D') (x : S ⊗[R] D.descended) :
    f.toAlgHom (D.baseChangeEquiv x) =
      D'.baseChangeEquiv (Algebra.TensorProduct.map (AlgHom.id R S) f.descend x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem descend_injective [Module.Flat R S] :
    Function.Injective (descend : Hom D D' → D.descended →ₐ[R] D'.descended) := by
  intro f g h
  ext b
  obtain ⟨x, rfl⟩ := D.baseChangeEquiv.surjective b
  rw [toAlgHom_baseChangeEquiv, toAlgHom_baseChangeEquiv, h]

/-- The base change of a morphism of descended algebras, transported along {name}`baseChangeEquiv`.
-/
private noncomputable def ofDescend [Module.Flat R S] (φ : D.descended →ₐ[R] D'.descended) :
    Hom D D' where
  toAlgHom := (D'.baseChangeEquiv.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id S S) φ)).comp
    D.baseChangeEquiv.symm.toAlgHom
  coaction_toAlgHom b := by
    obtain ⟨x, rfl⟩ := D.baseChangeEquiv.surjective b
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      have ha : D.coaction a = 1 ⊗ₜ (a : B) := a.property
      have hφa : D'.coaction (φ a) = 1 ⊗ₜ ((φ a : D'.descended) : B') := (φ a).property
      simp [ha, hφa, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

private theorem descend_ofDescend [Module.Flat R S] (φ : D.descended →ₐ[R] D'.descended) :
    (ofDescend φ).descend = φ := by
  ext a
  simp [ofDescend]

end Hom

/-- *Descent of morphisms.* If {lean}`S` is flat over {lean}`R`, morphisms of descent data
correspond to morphisms of the descended algebras. -/
noncomputable def homEquiv [Module.Flat R S] (D : DescentDatum R S B) (D' : DescentDatum R S B') :
    Hom D D' ≃ (D.descended →ₐ[R] D'.descended) where
  toFun := Hom.descend
  invFun := Hom.ofDescend
  left_inv f := Hom.descend_injective (Hom.descend_ofDescend f.descend)
  right_inv := Hom.descend_ofDescend

@[simp]
theorem homEquiv_apply [Module.Flat R S] (D : DescentDatum R S B) (D' : DescentDatum R S B')
    (f : Hom D D') : homEquiv D D' f = f.descend :=
  (rfl)

end Hom

section BaseChange

variable {A A' : Type*} [Ring A] [Algebra R A] [Ring A'] [Algebra R A']

/-- The isomorphism of {lean}`A` with the algebra descended from the canonical descent datum on
$`S \otimes_{R} A`, for {lean}`S` faithfully flat over {lean}`R`. -/
private noncomputable def equivDescendedBaseChange [Module.FaithfullyFlat R S] :
    A ≃ₐ[R] (DescentDatum.baseChange R S A).descended :=
  (DescentDatum.baseChange R S A).equivDescended AlgEquiv.refl fun a ↦ by simp

private theorem coe_equivDescendedBaseChange_apply [Module.FaithfullyFlat R S] (a : A) :
    (equivDescendedBaseChange (R := R) (S := S) a : S ⊗[R] A) = 1 ⊗ₜ a :=
  (rfl)

/-- *Full faithfulness of base change.* If {lean}`S` is faithfully flat over {lean}`R`, the
{lean}`R`-algebra maps $`A \to A'` are exactly the morphisms between the canonical descent data on
$`S \otimes_{R} A` and $`S \otimes_{R} A'`, via $`f \mapsto id \otimes f`. -/
noncomputable def baseChangeHomEquiv [Module.FaithfullyFlat R S] :
    (A →ₐ[R] A') ≃ Hom (DescentDatum.baseChange R S A) (DescentDatum.baseChange R S A') :=
  Equiv.ofBijective Hom.baseChange <| by
    refine ⟨fun f g h ↦ AlgHom.ext fun a ↦ ?_, fun h ↦ ?_⟩
    · refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) A' ?_
      simpa using congr($(congrArg Hom.toAlgHom h) (1 ⊗ₜ a))
    refine ⟨(equivDescendedBaseChange.symm.toAlgHom.comp h.descend).comp
      equivDescendedBaseChange.toAlgHom, Hom.ext ?_⟩
    refine Algebra.TensorProduct.ext' fun s a ↦ ?_
    have h1 : h.toAlgHom (s ⊗ₜ a) = s • h.toAlgHom (1 ⊗ₜ a) := by
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
    have h2 : (1 : S) ⊗ₜ[R] equivDescendedBaseChange.symm (h.descend (equivDescendedBaseChange a)) =
        h.toAlgHom (1 ⊗ₜ a) := by
      rw [← coe_equivDescendedBaseChange_apply, AlgEquiv.apply_symm_apply, Hom.coe_descend_apply,
        coe_equivDescendedBaseChange_apply]
    simp [h1, ← h2, smul_tmul']

@[simp]
theorem baseChangeHomEquiv_apply [Module.FaithfullyFlat R S] (f : A →ₐ[R] A') :
    baseChangeHomEquiv (S := S) f = Hom.baseChange f :=
  (rfl)

/-- The {lean}`R`-algebra map descended from a morphism {lean}`h` of canonical descent data is
characterised by {lean}`(1 : S) ⊗ₜ[R] (baseChangeHomEquiv.symm h a) = h.toAlgHom (1 ⊗ₜ a)`. -/
theorem tmul_baseChangeHomEquiv_symm_apply [Module.FaithfullyFlat R S]
    (h : Hom (DescentDatum.baseChange R S A) (DescentDatum.baseChange R S A')) (a : A) :
    (1 : S) ⊗ₜ[R] baseChangeHomEquiv.symm h a = h.toAlgHom (1 ⊗ₜ a) := by
  obtain ⟨f, rfl⟩ := baseChangeHomEquiv.surjective h
  rw [Equiv.symm_apply_apply]
  simp

end BaseChange

/-- The effectivity isomorphism {name}`baseChangeEquiv`, inverted, as a morphism of descent data
from {lean}`D` to the canonical descent datum on {lean}`S ⊗[R] D.descended`. -/
noncomputable def toBaseChangeDescended [Module.Flat R S] (D : DescentDatum R S B) :
    Hom D (baseChange R S D.descended) where
  toAlgHom := D.baseChangeEquiv.symm
  coaction_toAlgHom b := by
    obtain ⟨x, rfl⟩ := D.baseChangeEquiv.surjective b
    rw [coaction_baseChangeEquiv]
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem toBaseChangeDescended_toAlgHom [Module.Flat R S] (D : DescentDatum R S B) :
    D.toBaseChangeDescended.toAlgHom = D.baseChangeEquiv.symm :=
  (rfl)

variable (D : DescentDatum R S B)

/-! ### Change of the base ring

If $`S` is faithfully flat over $`R`, the equalizer
$`\operatorname{descended}(D) \to B \rightrightarrows S \otimes_{R} B` stays an equalizer after
tensoring with any $`R`-module. Hence forming the descended algebra commutes with arbitrary base
change $`R \to R'`. -/

section ChangeOfBase

/-- The isomorphism {lean}`S ⊗[R] (M ⊗[R] D.descended) ≃ M ⊗[R] B`,
$`s \otimes m \otimes a \mapsto m \otimes s \cdot a`. -/
private noncomputable def leftCommBaseChangeEquiv [Module.Flat R S] (M : Type*) [AddCommGroup M]
    [Module R M] :
    S ⊗[R] (M ⊗[R] D.descended) ≃ₗ[R] M ⊗[R] B :=
  TensorProduct.leftComm R S M D.descended ≪≫ₗ
    (D.baseChangeEquiv.toLinearEquiv.restrictScalars R).lTensor M

/-- The isomorphism {lean}`S ⊗[R] (S ⊗[R] (M ⊗[R] D.descended)) ≃ M ⊗[R] (S ⊗[R] B)`,
$`s \otimes t \otimes m \otimes a \mapsto m \otimes s \otimes t \cdot a`. -/
private noncomputable def leftCommBaseChangeEquiv₂ [Module.Flat R S] (M : Type*) [AddCommGroup M]
    [Module R M] :
    S ⊗[R] (S ⊗[R] (M ⊗[R] D.descended)) ≃ₗ[R] M ⊗[R] (S ⊗[R] B) :=
  (TensorProduct.leftComm R S M D.descended).lTensor S ≪≫ₗ TensorProduct.leftComm R S M _ ≪≫ₗ
    ((D.baseChangeEquiv.toLinearEquiv.restrictScalars R).lTensor S).lTensor M

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Under {name}`leftCommBaseChangeEquiv`, the inclusion {lean}`M ⊗[R] D.descended →ₗ[R] M ⊗[R] B`
is the first map $`x \mapsto 1 \otimes x` of the Amitsur complex of {lean}`M ⊗[R] D.descended`. -/
private theorem lTensor_descended_val_eq [Module.Flat R S] :
    D.descended.val.toLinearMap.lTensor M =
      (D.leftCommBaseChangeEquiv M).toLinearMap ∘ₗ
        TensorProduct.mk R S (M ⊗[R] D.descended) 1 := by
  ext m a
  simp [leftCommBaseChangeEquiv]

/-- If {lean}`S` is faithfully flat over {lean}`R`, the inclusion {lean}`D.descended → B` is
universally injective: it stays injective after tensoring with any {lean}`R`-module {lean}`M`. -/
theorem lTensor_descended_val_injective [Module.FaithfullyFlat R S] :
    Function.Injective (D.descended.val.toLinearMap.lTensor M) := by
  rw [lTensor_descended_val_eq, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective]
  exact Module.FaithfullyFlat.tensorProduct_mk_injective _

/-- *The descended algebra is a universal equalizer.* If {lean}`S` is faithfully flat over
{lean}`R`, then for every {lean}`R`-module {lean}`M` the sequence
$`M \otimes \operatorname{descended}(D) \to M \otimes B \to M \otimes (S \otimes B)`, whose second
map is $`m \otimes b \mapsto m \otimes (\theta b - 1 \otimes b)`, is exact. -/
theorem exact_lTensor_descended_val [Module.FaithfullyFlat R S] :
    Function.Exact (D.descended.val.toLinearMap.lTensor M)
      (((D.coaction.restrictScalars R).toLinearMap -
        (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toLinearMap).lTensor M) := by
  -- Transport the Amitsur complex of `M ⊗ D.descended` along the effectivity isomorphism.
  refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl R _)
    (e₂ := D.leftCommBaseChangeEquiv M) (e₃ := D.leftCommBaseChangeEquiv₂ M)
    (by rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, lTensor_descended_val_eq]) ?_
    (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S _)
  ext s m a
  have ha : D.coaction a = 1 ⊗ₜ (a : B) := a.property
  simp [Amitsur.d₀_def, leftCommBaseChangeEquiv, leftCommBaseChangeEquiv₂, ha, Algebra.smul_def,
    Algebra.TensorProduct.algebraMap_apply]

end ChangeOfBase

/-! ### Comparison along a base change of descent data -/

section Comparison

variable {R' S' B' : Type*} [CommRing R'] [CommRing S'] [Ring B'] [Algebra R R'] [Algebra R' S']
  [Algebra R S'] [IsScalarTower R R' S'] [Algebra R' B'] [Algebra R B'] [IsScalarTower R R' B']
  [Algebra S' B'] [IsScalarTower R' S' B'] {D' : DescentDatum R' S' B'}
  {φ : S →ₐ[R] S'} {ψ : B →ₐ[R] B'}
  (hθ : ∀ b, D'.coaction (ψ b) = (TensorProduct.mapOfCompatibleSMul R' R R S' B' ∘ₗ
    TensorProduct.map φ.toLinearMap ψ.toLinearMap) (D.coaction b))

include hθ in
private theorem mem_descended_of_coaction_comp (a : D.descended) : ψ a ∈ D'.descended := by
  have ha : D.coaction a = 1 ⊗ₜ (a : B) := a.property
  simp [hθ, ha]

/-- The comparison map {lean}`R' ⊗[R] D.descended → D'.descended`,
$`r \otimes a \mapsto r \cdot \psi a`. -/
private noncomputable def tensorDescendedHom : R' ⊗[R] D.descended →ₐ[R'] D'.descended :=
  (AlgHom.liftEquiv R R' D.descended B' (ψ.comp D.descended.val)).codRestrict
    D'.descended fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [AlgHom.liftEquiv_tmul]
      exact Subalgebra.smul_mem _ (D.mem_descended_of_coaction_comp hθ a) r
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

private theorem coe_tensorDescendedHom (hψ : IsBaseChange R' (ψ.toLinearMap : B →ₗ[R] B'))
    (x : R' ⊗[R] D.descended) :
    (D.tensorDescendedHom hθ x : B') = hψ.equiv (D.descended.val.toLinearMap.lTensor R' x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp [tensorDescendedHom, IsBaseChange.equiv_tmul, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]

include hθ in
/-- Under the identification $`R' \otimes_{R} (S \otimes_{R} B) \simeq S' \otimes_{R'} B'`, the base
change of the equalizer pair of {lean}`D` becomes the equalizer pair of {lean}`D'`. -/
private theorem equiv_lTensor_coaction_sub (hφ : IsBaseChange R' φ.toLinearMap)
    (hψ : IsBaseChange R' (ψ.toLinearMap : B →ₗ[R] B')) (y : R' ⊗[R] B) :
    (hφ.tensorProduct hψ).equiv (((D.coaction.restrictScalars R).toLinearMap -
        (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toLinearMap).lTensor R' y) =
      D'.coaction (hψ.equiv y) - 1 ⊗ₜ hψ.equiv y := by
  induction y using TensorProduct.inductionOn with
  | tmul r b =>
    rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul,
      LinearMap.sub_apply, map_sub, smul_sub]
    simp only [AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars']
    rw [← hθ, ← algebraMap_smul S' r (ψ b), map_smul, algebraMap_smul]
    simp [tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, tmul_add]; abel

include hθ in
private theorem tensorDescendedHom_bijective [Module.FaithfullyFlat R S]
    (hφ : IsBaseChange R' φ.toLinearMap) (hψ : IsBaseChange R' (ψ.toLinearMap : B →ₗ[R] B')) :
    Function.Bijective (D.tensorDescendedHom hθ) := by
  refine ⟨fun x y h ↦ D.lTensor_descended_val_injective R' (hψ.equiv.injective ?_),
    fun x' ↦ ?_⟩
  · rw [← D.coe_tensorDescendedHom hθ hψ, ← D.coe_tensorDescendedHom hθ hψ, h]
  obtain ⟨y, hy'⟩ := hψ.equiv.surjective x'
  -- `y` satisfies the base-changed descent condition, so it comes from `R' ⊗ D.descended`.
  obtain ⟨z, rfl⟩ := (D.exact_lTensor_descended_val R' y).mp <|
    (hφ.tensorProduct hψ).equiv.injective <| by
      rw [D.equiv_lTensor_coaction_sub hθ hφ hψ, hy', map_zero, sub_eq_zero]
      exact x'.property
  exact ⟨z, Subtype.ext ((D.coe_tensorDescendedHom hθ hψ z).trans hy')⟩

/-- *Descent commutes with base change.* Let {lean}`S` be faithfully flat over {lean}`R`, let
$`R \to R'` be any ring map, and let {lean}`D'` be a descent datum on {lean}`B'` relative to
$`R' \to S'`. Suppose that $`\varphi : S \to S'` and $`\psi : B \to B'` exhibit {lean}`S'` and
{lean}`B'` as the base changes $`R' \otimes_{R} S` and $`R' \otimes_{R} B`, and that {lean}`ψ`
intertwines the coactions, $`\theta' \circ \psi = (\varphi \otimes \psi) \circ \theta`. Then
$`r \otimes a \mapsto r \cdot \psi a` is an isomorphism {lean}`R' ⊗[R] D.descended ≃ D'.descended`.
-/
noncomputable def tensorDescendedEquiv [Module.FaithfullyFlat R S]
    (hφ : IsBaseChange R' φ.toLinearMap) (hψ : IsBaseChange R' (ψ.toLinearMap : B →ₗ[R] B')) :
    R' ⊗[R] D.descended ≃ₐ[R'] D'.descended :=
  AlgEquiv.ofBijective (D.tensorDescendedHom hθ) (D.tensorDescendedHom_bijective hθ hφ hψ)

@[simp]
theorem coe_tensorDescendedEquiv_tmul [Module.FaithfullyFlat R S]
    (hφ : IsBaseChange R' φ.toLinearMap) (hψ : IsBaseChange R' (ψ.toLinearMap : B →ₗ[R] B'))
    (r : R') (a : D.descended) :
    (D.tensorDescendedEquiv hθ hφ hψ (r ⊗ₜ a) : B') = r • ψ a := by
  simp [tensorDescendedEquiv, tensorDescendedHom, Algebra.smul_def]

end Comparison

end DescentDatum

end Ring

section Semiring

variable (R S B : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-! ### The classical form of a descent datum -/

/-- A descent datum on the {lean}`S`-algebra {lean}`B` relative to $`R \to S`, in the classical form
of a gluing isomorphism between the two pullbacks of {lean}`B` to $`S \otimes_{R} S`: an isomorphism
{forward (full := TauCeti.Algebra.IsoDescentDatum.iso)}`iso`
$`: B \otimes_{R} S \simeq S \otimes_{R} B` of $`S \otimes_{R} S`-algebras satisfying the cocycle
condition $`\varphi_{13} = \varphi_{23} \circ \varphi_{12}` of
$`S \otimes_{R} S \otimes_{R} S`-algebra maps
$`B \otimes_{R} S \otimes_{R} S \to S \otimes_{R} S \otimes_{R} B`. Linearity over
$`S \otimes_{R} S` is recorded as linearity over the left copy of {lean}`S` (acting on {lean}`B`,
respectively on the left factor) together with
{forward (full := TauCeti.Algebra.IsoDescentDatum.iso_one_tmul)}`iso_one_tmul` for the right copy.
No normalisation of {forward (full := TauCeti.Algebra.IsoDescentDatum.iso)}`iso` along the diagonal
is imposed: it follows from the cocycle condition (see
{forward (full := TauCeti.Algebra.IsoDescentDatum.toDescentDatum)}`toDescentDatum`). -/
@[ext]
structure IsoDescentDatum where
  /-- The gluing isomorphism $`B \otimes_{R} S \simeq S \otimes_{R} B`. -/
  iso : B ⊗[R] S ≃ₐ[S] S ⊗[R] B
  /-- {name (full := TauCeti.Algebra.IsoDescentDatum.iso)}`iso` is linear for the right copy of
  {lean}`S`, which acts on the right factor of $`B \otimes_{R} S` and through {lean}`algebraMap S B`
  on the right factor of $`S \otimes_{R} B`. -/
  iso_one_tmul (t : S) : iso (1 ⊗ₜ t) = 1 ⊗ₜ algebraMap S B t
  /-- The cocycle condition $`\varphi_{23} \circ \varphi_{12} = \varphi_{13}`, where
  $`\varphi_{12} = \operatorname{iso} \otimes \operatorname{id}`,
  $`\varphi_{23} = \operatorname{id} \otimes \operatorname{iso}` and $`\varphi_{13}` applies
  {name (full := TauCeti.Algebra.IsoDescentDatum.iso)}`iso` to the first and third factors, leaving
  the middle one in place. -/
  cocycle (x : B ⊗[R] S ⊗[R] S) :
    Algebra.TensorProduct.map (AlgHom.id R S) ((iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).restrictScalars R)
        (Algebra.TensorProduct.assoc R R R S B S
          (Algebra.TensorProduct.map ((iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).restrictScalars R)
            (AlgHom.id R S) x)) =
      Algebra.TensorProduct.map (AlgHom.id R S)
        (Algebra.TensorProduct.comm R B S : B ⊗[R] S →ₐ[R] S ⊗[R] B)
        (Algebra.TensorProduct.assoc R R R S B S
          (Algebra.TensorProduct.map ((iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).restrictScalars R)
            (AlgHom.id R S) (TensorProduct.rightComm R B S S x)))

namespace IsoDescentDatum

variable {R S B}

attribute [simp] iso_one_tmul

/-- The gluing isomorphism is determined by its values on $`B \otimes 1`: by linearity for the right
copy of {lean}`S`,
$`\operatorname{iso}(b \otimes t) = \operatorname{iso}(b \otimes 1) \cdot (1 \otimes t)`. -/
theorem iso_tmul (E : IsoDescentDatum R S B) (b : B) (t : S) :
    E.iso (b ⊗ₜ t) = E.iso (b ⊗ₜ 1) * 1 ⊗ₜ algebraMap S B t := by
  rw [← E.iso_one_tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end IsoDescentDatum

namespace DescentDatum

variable {R S B}

open _root_.Algebra.TensorProduct

variable (D : DescentDatum R S B)

/-- The gluing map $`B \otimes_{R} S \to S \otimes_{R} B`,
$`b \otimes t \mapsto \operatorname{coaction}(b) \cdot (1 \otimes t)`. -/
private noncomputable def isoHom : B ⊗[R] S →ₐ[S] S ⊗[R] B :=
  Algebra.TensorProduct.lift D.coaction
    (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom R S B))
    (fun _ t ↦ by rw [AlgHom.comp_apply]; exact commute_one_tmul_algebraMap _ t)

private theorem isoHom_tmul (b : B) (t : S) :
    D.isoHom (b ⊗ₜ t) = D.coaction b * 1 ⊗ₜ algebraMap S B t := by
  rw [isoHom, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The inverse gluing map $`S \otimes_{R} B \to B \otimes_{R} S`,
$`s \otimes b \mapsto (s \otimes 1) \cdot \tau(\operatorname{coaction}(b))`, where $`\tau` swaps the
two factors. -/
private noncomputable def isoInv : S ⊗[R] B →ₐ[S] B ⊗[R] S :=
  AlgHom.liftEquiv R S B (B ⊗[R] S)
    ((Algebra.TensorProduct.comm R S B).toAlgHom.comp (D.coaction.restrictScalars R))

private theorem isoInv_tmul (s : S) (b : B) :
    D.isoInv (s ⊗ₜ b) =
      algebraMap S B s ⊗ₜ 1 * Algebra.TensorProduct.comm R S B (D.coaction b) := by
  simp [isoInv, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]

private theorem isoHom_comm (x : S ⊗[R] B) :
    D.isoHom (Algebra.TensorProduct.comm R S B x) =
      Algebra.TensorProduct.map (AlgHom.id R S) (mulLeft.restrictScalars R)
        (Algebra.TensorProduct.leftComm R S S B
          (Algebra.TensorProduct.map (AlgHom.id R S) (D.coaction.restrictScalars R) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    have key (y : S ⊗[R] B) :
        Algebra.TensorProduct.map (AlgHom.id R S) (mulLeft.restrictScalars R)
          (Algebra.TensorProduct.leftComm R S S B (s ⊗ₜ y)) = 1 ⊗ₜ algebraMap S B s * y := by
      induction y using TensorProduct.inductionOn with
      | tmul t b => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy', mul_add]
    simp [isoHom_tmul, key, (commute_one_tmul_algebraMap (D.coaction b) s).eq]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem isoHom_isoInv (x : S ⊗[R] B) : D.isoHom (D.isoInv x) = x := by
  suffices h : D.isoHom.comp D.isoInv = AlgHom.id S _ from congr($h x)
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b ↦ ?_)
  have hR (y : S ⊗[R] B) :
      Algebra.TensorProduct.map (AlgHom.id R S) (mulLeft.restrictScalars R)
        (Algebra.TensorProduct.leftComm R S S B
          (Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeRight y)) =
        (1 : S) ⊗ₜ[R] mulLeft y := by
    induction y using TensorProduct.inductionOn with
    | tmul s b => simp
    | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
  have h1 := congr(Algebra.TensorProduct.map (AlgHom.id R S) (mulLeft.restrictScalars R)
    (Algebra.TensorProduct.leftComm R S S B $(D.coassoc b)))
  simp only [← isoHom_comm, hR, D.counit_coaction] at h1
  simpa [isoInv_tmul, ← Algebra.TensorProduct.one_def] using h1

private theorem isoInv_eq (x : S ⊗[R] B) :
    D.isoInv x = mulLeft (Algebra.TensorProduct.map (AlgHom.id R S)
      (Algebra.TensorProduct.comm R S B : S ⊗[R] B →ₐ[R] B ⊗[R] S)
      (Algebra.TensorProduct.map (AlgHom.id R S) (D.coaction.restrictScalars R) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp [isoInv_tmul, Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem isoInv_isoHom (x : B ⊗[R] S) : D.isoInv (D.isoHom x) = x := by
  suffices h : D.isoInv.comp D.isoHom = AlgHom.id S _ from congr($h x)
  refine Algebra.TensorProduct.ext (AlgHom.ext fun b ↦ ?_) (AlgHom.ext fun t ↦ ?_)
  · have hR (y : S ⊗[R] B) :
        mulLeft (Algebra.TensorProduct.map (AlgHom.id R S)
          (Algebra.TensorProduct.comm R S B : S ⊗[R] B →ₐ[R] B ⊗[R] S)
          (Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeRight y)) =
          mulLeft y ⊗ₜ[R] (1 : S) := by
      induction y using TensorProduct.inductionOn with
      | tmul s b =>
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
    have h1 := congr(mulLeft (Algebra.TensorProduct.map (AlgHom.id R S)
      (Algebra.TensorProduct.comm R S B : S ⊗[R] B →ₐ[R] B ⊗[R] S) $(D.coassoc b)))
    simp only [← isoInv_eq, hR, D.counit_coaction] at h1
    simpa [isoHom_tmul, ← Algebra.TensorProduct.one_def] using h1
  · simp [isoHom_tmul, isoInv_tmul, Algebra.TensorProduct.algebraMap_apply]

/-- The gluing isomorphism $`B \otimes_{R} S \simeq S \otimes_{R} B` of a descent datum. -/
private noncomputable def isoEquiv : B ⊗[R] S ≃ₐ[S] S ⊗[R] B :=
  AlgEquiv.ofAlgHom D.isoHom D.isoInv (AlgHom.ext D.isoHom_isoInv) (AlgHom.ext D.isoInv_isoHom)

private theorem isoEquiv_tmul (b : B) (t : S) :
    D.isoEquiv (b ⊗ₜ t) = D.coaction b * 1 ⊗ₜ algebraMap S B t :=
  D.isoHom_tmul b t

/-- The classical form of a descent datum: the gluing isomorphism
$`b \otimes t \mapsto \operatorname{coaction}(b) \cdot (1 \otimes t)`. -/
noncomputable def toIsoDescentDatum : IsoDescentDatum R S B where
  iso := D.isoEquiv
  iso_one_tmul t := by simp [isoEquiv_tmul]
  cocycle x := by
    induction x using TensorProduct.inductionOn with
    | tmul y u =>
      induction y using TensorProduct.inductionOn with
      | tmul b t =>
        have split (t u : S) : (D.coaction b * 1 ⊗ₜ algebraMap S B t) ⊗ₜ[R] u =
            (D.coaction b ⊗ₜ 1) * ((1 ⊗ₜ algebraMap S B t) ⊗ₜ u) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        simp only [Algebra.TensorProduct.map_tmul, TensorProduct.rightComm_tmul,
          AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply, isoEquiv_tmul,
          split, map_mul, map_assoc_tmul_one, Algebra.TensorProduct.comm_comp_includeLeft]
        have hθ : ((D.isoEquiv : B ⊗[R] S →ₐ[S] S ⊗[R] B).restrictScalars R).comp
            Algebra.TensorProduct.includeLeft = D.coaction.restrictScalars R :=
          AlgHom.ext fun b ↦ by simp [isoEquiv_tmul, ← Algebra.TensorProduct.one_def]
        rw [hθ, D.coassoc]
        congr 1
        simp [isoEquiv_tmul, Algebra.TensorProduct.algebraMap_apply]
      | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem toIsoDescentDatum_iso_tmul (b : B) (t : S) :
    D.toIsoDescentDatum.iso (b ⊗ₜ t) = D.coaction b * 1 ⊗ₜ algebraMap S B t :=
  D.isoHom_tmul b t

@[simp]
theorem toIsoDescentDatum_iso_symm_tmul (s : S) (b : B) :
    D.toIsoDescentDatum.iso.symm (s ⊗ₜ b) =
      algebraMap S B s ⊗ₜ 1 * Algebra.TensorProduct.comm R S B (D.coaction b) :=
  D.isoInv_tmul s b

end DescentDatum

namespace IsoDescentDatum

variable {R S B}

open _root_.Algebra.TensorProduct

variable (E : IsoDescentDatum R S B)

private theorem coassoc (b : B) :
    Algebra.TensorProduct.map (AlgHom.id R S)
        (((E.iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).comp
          Algebra.TensorProduct.includeLeft).restrictScalars R) (E.iso (b ⊗ₜ 1)) =
      Algebra.TensorProduct.map (AlgHom.id R S) Algebra.TensorProduct.includeRight
        (E.iso (b ⊗ₜ 1)) := by
  have h := E.cocycle ((b ⊗ₜ 1) ⊗ₜ 1)
  simp only [Algebra.TensorProduct.map_tmul, TensorProduct.rightComm_tmul,
    AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply] at h
  rwa [map_assoc_tmul_one, map_assoc_tmul_one, Algebra.TensorProduct.comm_comp_includeLeft] at h

/-- *Normalisation of a descent datum along the diagonal.* The composite
$`B \to B \otimes_{R} S \to S \otimes_{R} B \to B`,
$`b \mapsto \mu(\operatorname{iso}(b \otimes 1))` with $`\mu` the multiplication map, is the
identity. This is a consequence of the cocycle condition and the invertibility of {name}`iso`. -/
private theorem mulLeft_iso_tmul_one (b : B) : mulLeft (E.iso (b ⊗ₜ 1)) = b := by
  set c : B →ₐ[S] B := mulLeft.comp
    ((E.iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).comp Algebra.TensorProduct.includeLeft) with hc
  -- `c` intertwines the two multiplication maps along `iso`, hence is surjective.
  have hmul : mulLeft.comp (E.iso : B ⊗[R] S →ₐ[S] S ⊗[R] B) = c.comp mulRight := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun b ↦ ?_) (AlgHom.ext fun t ↦ ?_)
    · simp [hc]
    · simp
  have hsurj : Function.Surjective c := fun b ↦
    ⟨mulRight (E.iso.symm (1 ⊗ₜ b)), by
      simpa using congr($hmul.symm (E.iso.symm (1 ⊗ₜ b)))⟩
  -- `c` is idempotent, by the cocycle condition.
  have hidem : ∀ a, c (c a) = c a := fun a ↦ by
    have h := congr(mulLeft (Algebra.TensorProduct.map (AlgHom.id R S)
      (mulLeft.restrictScalars R) $(E.coassoc a)))
    simpa [hc] using h
  obtain ⟨a, rfl⟩ := hsurj b
  simpa [hc] using hidem a

/-- The coaction form of a classical descent datum:
$`\operatorname{coaction}(b) = \operatorname{iso}(b \otimes 1)`. -/
noncomputable def toDescentDatum : DescentDatum R S B where
  coaction := (E.iso : B ⊗[R] S →ₐ[S] S ⊗[R] B).comp Algebra.TensorProduct.includeLeft
  counit_coaction := E.mulLeft_iso_tmul_one
  coassoc := E.coassoc

@[simp]
theorem toDescentDatum_coaction (b : B) : E.toDescentDatum.coaction b = E.iso (b ⊗ₜ 1) :=
  (rfl)

end IsoDescentDatum

namespace DescentDatum

variable {R S B}

variable (R S B) in
/-- Descent data in coalgebra form and in the classical form of a gluing isomorphism with the
cocycle condition are equivalent: $`\operatorname{coaction}(b) = \operatorname{iso}(b \otimes 1)`
and $`\operatorname{iso}(b \otimes t) = \operatorname{coaction}(b) \cdot (1 \otimes t)`. -/
noncomputable def equivIsoDescentDatum : DescentDatum R S B ≃ IsoDescentDatum R S B where
  toFun := toIsoDescentDatum
  invFun := IsoDescentDatum.toDescentDatum
  left_inv D := DescentDatum.ext <| AlgHom.ext fun b ↦ by
    simp [← Algebra.TensorProduct.one_def]
  right_inv E := IsoDescentDatum.ext <| AlgEquiv.coe_toAlgHom_injective <|
    Algebra.TensorProduct.ext' fun b t ↦ by
      simp only [AlgEquiv.coe_toAlgHom, toIsoDescentDatum_iso_tmul,
        IsoDescentDatum.toDescentDatum_coaction, E.iso_tmul b t]

@[simp]
theorem equivIsoDescentDatum_apply (D : DescentDatum R S B) :
    equivIsoDescentDatum R S B D = D.toIsoDescentDatum :=
  (rfl)

@[simp]
theorem equivIsoDescentDatum_symm_apply (E : IsoDescentDatum R S B) :
    (equivIsoDescentDatum R S B).symm E = E.toDescentDatum :=
  (rfl)

@[simp]
theorem toIsoDescentDatum_toDescentDatum (D : DescentDatum R S B) :
    D.toIsoDescentDatum.toDescentDatum = D :=
  (equivIsoDescentDatum R S B).left_inv D

end DescentDatum

namespace IsoDescentDatum

variable {R S B}

@[simp]
theorem toDescentDatum_toIsoDescentDatum (E : IsoDescentDatum R S B) :
    E.toDescentDatum.toIsoDescentDatum = E :=
  (DescentDatum.equivIsoDescentDatum R S B).right_inv E

end IsoDescentDatum

end Semiring

end Algebra

end TauCeti
