/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.Contraction
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain
public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG.Cohomology
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Augmented
public import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar.Augmentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The enveloping differential graded algebra of an augmented $`A_\infty` algebra

For an augmented $`A_\infty` algebra $`(A, \varepsilon)`, whereas the unreduced cobar construction
$`\Omega T^c(sA)` classifies nonunital $`A_\infty` morphisms out of $`A`, forming the cobar
construction $`U(A, \varepsilon) = \Omega B_{\infty} A = T(s^{-1} T^c(s(\ker \varepsilon)))` on the
reduced bar coalgebra of $`\ker \varepsilon` eliminates unit-containing bar words and carries the
canonical augmentation $`U(A, \varepsilon) \longrightarrow R`, namely
{forward}`TauCeti.AInfinityAlgebra.Augmentation.envelopingAugmentation` of $`\varepsilon`.

Together with the universal strictly unital $`A_\infty` morphism
$`A \longrightarrow U(A, \varepsilon)`, namely
{name}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping` of $`\varepsilon`,, $`U(A, \varepsilon)`
represents strictly unital $`A_\infty` morphisms $`(A, \varepsilon) \longrightarrow B` into any
unital DG algebra $`B`
({forward (full := TauCeti.AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv)}`AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv`,
{forward (full := TauCeti.AInfinityAlgebra.Augmentation.bijective_comp_toEnveloping)}`bijective_comp_toEnveloping`).
Restricting to augmentation-preserving morphisms yields
{forward (full := TauCeti.AInfinityAlgebra.Augmentation.augmentedEnvelopingDGAlgHomEquiv)}`augmentedEnvelopingDGAlgHomEquiv`
and
{forward (full := TauCeti.AInfinityAlgebra.Augmentation.bijective_augmented_comp_toEnveloping)}`bijective_augmented_comp_toEnveloping`.
Applying {name (full := TauCeti.AInfinityHom.cobarBarMap)}`cobarBarMap` to the induced morphism on
reduced augmentation ideals makes $`U(A, \varepsilon)` functorial
({forward (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`AInfinityHom.IsAugmented.envelopingMap`).

Transporting the contraction
{name (full := TauCeti.AInfinityAlgebra.cobarAugmentationIdealContraction)}`cobarAugmentationIdealContraction`
of the cobar augmentation ideal along the splitting
$`U(A, \varepsilon) = R \oplus U^+(A, \varepsilon)` gives an explicit homogeneous special
contraction
{forward (full := TauCeti.AInfinityAlgebra.Augmentation.envelopingContraction)}`envelopingContraction`
of $`U(A, \varepsilon)` onto $`(A, m_1)` whose inclusion is the linear part of
{forward (full := TauCeti.AInfinityAlgebra.Augmentation.toEnveloping)}`toEnveloping` of
$`\varepsilon`, so the morphism
{forward}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping` of $`\varepsilon` is a
quasi-isomorphism over any commutative ring. For an augmented DG algebra $`(B, e)`, the bar--cobar
counit
{forward (full := TauCeti.DGAlgAugmentation.fromEnveloping)}`DGAlgAugmentation.fromEnveloping`
$`: U(B) \longrightarrow B` is then a quasi-isomorphism.

## Main definitions

* {forward}`TauCeti.AInfinityAlgebra.Augmentation.envelopingAugmentation`: the canonical
  augmentation $`U(A, \varepsilon) \longrightarrow R`.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv`: the universal-property
  bijection between DG algebra maps $`U(A, \varepsilon) \longrightarrow B` and strictly unital
  $`A_\infty` morphisms $`(A, \varepsilon) \longrightarrow B`.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.augmentedEnvelopingDGAlgHomEquiv`: the augmented
  universal-property bijection between augmented DG algebra maps
  $`U(A, \varepsilon) \longrightarrow B` and strictly unital augmented $`A_\infty` morphisms
  $`(A, \varepsilon) \longrightarrow (B, \varepsilon_B)`.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping`: the canonical strictly unital
  augmented $`A_\infty` morphism $`A \longrightarrow U(A, \varepsilon)`.
* {forward}`TauCeti.AInfinityHom.IsAugmented.envelopingMap`: functoriality
  $`U(A, \varepsilon) \longrightarrow U(A', \varepsilon')` along augmented $`A_\infty` morphisms.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.envelopingContraction`: the explicit homogeneous
  special contraction of $`U(A, \varepsilon)` onto $`(A, m_1)`.
* {forward}`TauCeti.DGAlgAugmentation.fromEnveloping`: the bar--cobar counit
  $`U(B) \longrightarrow B` of an augmented DG algebra.

## Main results

* {forward}`TauCeti.AInfinityAlgebra.Augmentation.taylor_toEnveloping`: Taylor formula for
  the morphism {forward}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping` of $`\varepsilon`.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv_eq_comp_toEnveloping` and
  {forward}`TauCeti.AInfinityAlgebra.Augmentation.bijective_comp_toEnveloping`: *the universal
  property of $`U(A, \varepsilon)`* among strictly unital $`A_\infty` morphisms into unital DG
  algebras.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.augmentedEnvelopingDGAlgHomEquiv_eq_comp_toEnveloping`
  and {forward}`TauCeti.AInfinityAlgebra.Augmentation.bijective_augmented_comp_toEnveloping`: the
  augmented universal property of $`U(A, \varepsilon)` with its augmentation
  {forward (full := TauCeti.AInfinityAlgebra.Augmentation.envelopingAugmentation)}`envelopingAugmentation`
  of $`\varepsilon`.
* {forward}`TauCeti.AInfinityHom.IsAugmented.envelopingMap_comp_toEnveloping`: naturality of
  {forward (full := TauCeti.AInfinityAlgebra.Augmentation.toEnveloping)}`toEnveloping`.
* {forward}`TauCeti.AInfinityAlgebra.Augmentation.isQuasiIso_toEnveloping`:
  $`A \longrightarrow U(A, \varepsilon)` is a quasi-isomorphism.
* {forward}`TauCeti.AInfinityHom.IsAugmented.bijective_cohomologyMap_envelopingMap_iff`: $`U(f)` is
  a quasi-isomorphism if and only if $`f` is.
* {forward}`TauCeti.DGAlgAugmentation.bijective_cohomologyMap_fromEnveloping`: the bar--cobar counit
  is a quasi-isomorphism, natural in the augmented DG algebra
  ({forward (full := TauCeti.DGAlgAugmentation.fromEnveloping_naturality)}`fromEnveloping_naturality`).

## References

* J.-L. Loday and B. Vallette, _Algebraic Operads_, Section 2.2.
* B. Keller, _A-infinity algebras, modules and functor categories_, Section 4.
* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.4 and 3.6.
* J.-L. Loday and B. Vallette, _Algebraic Operads_, Chapter 11.
-/

public section

namespace TauCeti

open TensorAlgebra ReducedTensorWords

universe uR uA uA' uA'' uB uC

variable {R : Type uR} {A : Type uA} {A' : Type uA'} {A'' : Type uA''} {B : Type uB} {C : Type uC}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup A''] [Module R A''] [Ring B] [Algebra R B] [Ring C] [Algebra R C]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
  {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞] {dC : C →ₗ[R] C}

namespace AInfinityAlgebra.Augmentation

variable {𝒜 : AInfinityAlgebra R A}

/-! ### The canonical augmentation of $`U(A, \varepsilon)` -/

/-- The canonical DG algebra augmentation
$`U(A, \varepsilon) = \Omega T^c(s(\ker \varepsilon)) \longrightarrow R` of the enveloping DG
algebra of an augmented $`A_\infty` algebra. -/
noncomputable abbrev envelopingAugmentation (ε : 𝒜.Augmentation) :
    DGAlgAugmentation ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential :=
  ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.cobarAugmentation

/-! ### Universal property of $`U(A, \varepsilon)` for strictly unital $`A_\infty` morphisms -/

/-- *Universal property of the enveloping DG algebra $`U(A, \varepsilon) = \Omega B_{\infty} A`*: DG
algebra morphisms $`U(A, \varepsilon) \longrightarrow B` into any unital DG algebra {lean}`B`
correspond bijectively to strictly unital $`A_\infty` morphisms
$`(A, \varepsilon) \longrightarrow B`. -/
noncomputable def envelopingDGAlgHomEquiv (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB) :
    DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB ≃
      {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
        f.IsStrictlyUnital ε.isStrictUnit hB.strictUnit_one} :=
  (ε.reducedAlgebra.cobarBarHomEquiv hB).symm.trans
    (ε.strictlyUnitalHomEquiv hB.strictUnit_one).symm

/-- Restricting {lean}`ε.envelopingDGAlgHomEquiv hB φ` to $`\ker \varepsilon` gives the nonunital
bar--cobar morphism ({name}`cobarBarHomEquiv`) of {lean}`φ` on $`\ker \varepsilon`. -/
@[simp] theorem envelopingDGAlgHomEquiv_comp_inclusion (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB)
    (φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB) :
    (ε.envelopingDGAlgHomEquiv hB φ).val.comp ε.inclusion.toAInfinityHom =
      (ε.reducedAlgebra.cobarBarHomEquiv hB).symm φ := by simp [envelopingDGAlgHomEquiv]

/-- The DG algebra morphism {lean}`(ε.envelopingDGAlgHomEquiv hB).symm f` is the nonunital cobar
lift ({name}`cobarBarHomEquiv`) of {lean}`f` restricted to $`\ker \varepsilon`. -/
@[simp] theorem envelopingDGAlgHomEquiv_symm_apply (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB)
    (f : {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      f.IsStrictlyUnital ε.isStrictUnit hB.strictUnit_one}) :
    (ε.envelopingDGAlgHomEquiv hB).symm f =
      ε.reducedAlgebra.cobarBarHomEquiv hB (f.val.comp ε.inclusion.toAInfinityHom) := by
  simp [envelopingDGAlgHomEquiv]

/-- The *universal strictly unital augmented $`A_\infty` morphism*
$`A \longrightarrow U(A, \varepsilon)` into the enveloping differential graded algebra
$`U(A, \varepsilon) = \Omega T^c(s(\ker \varepsilon))`. -/
noncomputable def toEnveloping (ε : 𝒜.Augmentation) :
    AInfinityHom 𝒜 (IsNonUnitalDGAlgebra.toAInfinityAlgebra (IsDGAlgebra.toIsNonUnitalDGAlgebra
      ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential)) :=
  (ε.envelopingDGAlgHomEquiv _ (DGAlgHom.id _)).val

/-- The universal morphism $`A \longrightarrow U(A, \varepsilon)`, namely
{name}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping` of $`\varepsilon`, is strictly unital. -/
@[simp] theorem isStrictlyUnital_toEnveloping (ε : 𝒜.Augmentation) :
    ε.toEnveloping.IsStrictlyUnital ε.isStrictUnit (IsDGAlgebra.strictUnit_one
      ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential) :=
  (ε.envelopingDGAlgHomEquiv _ (DGAlgHom.id _)).property

/-- Under {name}`envelopingDGAlgHomEquiv`, the identity morphism of $`U(A, \varepsilon)` maps to
{lean}`ε.toEnveloping`. -/
@[simp] theorem envelopingDGAlgHomEquiv_id (ε : 𝒜.Augmentation) :
    ε.envelopingDGAlgHomEquiv _ (DGAlgHom.id _) =
      ⟨ε.toEnveloping, ε.isStrictlyUnital_toEnveloping⟩ := (rfl)

/-- Restricting {lean}`ε.toEnveloping` to $`\ker \varepsilon` recovers
{lean}`ε.reducedAlgebra.toCobarBar`. -/
@[simp] theorem toEnveloping_comp_inclusion (ε : 𝒜.Augmentation) :
    ε.toEnveloping.comp ε.inclusion.toAInfinityHom = ε.reducedAlgebra.toCobarBar := by
  rw [toEnveloping, envelopingDGAlgHomEquiv_comp_inclusion, cobarBarHomEquiv_symm_id]

/-- On any bar word, {lean}`ε.toEnveloping.taylor` splits into the scalar augmentation of its single
letter plus the Koszul-twisted generator on its reduced bar word. -/
@[simp] theorem taylor_toEnveloping (ε : 𝒜.Augmentation) (z : ReducedTensorWords R A) :
    ε.toEnveloping.taylor z = algebraMap R _ (ε (letter R A z)) +
      ι R ((ReducedTensorWords.grading (ε.reducedAlgebra.grading.shift 1)).koszulTwist 1
        (ReducedTensorWords.map (R := R) ε.reducedPart z)) := by
  have hcomp := congrArg (fun f ↦ f.taylor (ReducedTensorWords.map (R := R) ε.reducedPart z))
    ε.toEnveloping_comp_inclusion
  simp only [AInfinityHom.taylor_comp, AInfinityStrictHom.barMap_toAInfinityHom,
    LinearMap.comp_apply, taylor_toCobarBar] at hcomp
  rw [ε.isStrictlyUnital_toEnveloping.taylor_apply z, hcomp, ← Algebra.algebraMap_eq_smul_one]

/-- The linear part of {lean}`ε.toEnveloping` subtracts the Koszul-twisted single-letter generator
of {lean}`ε.reducedPart` from the scalar augmentation. -/
@[simp] theorem linearPart_toEnveloping (ε : 𝒜.Augmentation) :
    ε.toEnveloping.linearPart = Algebra.linearMap R _ ∘ₗ ε.toLinearMap -
      ι R ∘ₗ ofLetter R _ ∘ₗ ε.reducedAlgebra.grading.koszulTwist 1 ∘ₗ ε.reducedPart :=
  LinearMap.ext fun _ ↦ by
    simp [koszulTwist_grading, InternalGrading.koszulTwist_one_shift_one, sub_eq_add_neg]

/-- Every strictly unital $`A_\infty` morphism corresponding to
$`\varphi : U(A, \varepsilon) \longrightarrow B` factors as {lean}`φ` after the universal morphism
{lean}`ε.toEnveloping`. -/
theorem envelopingDGAlgHomEquiv_eq_comp_toEnveloping (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB)
    (φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB) :
    (ε.envelopingDGAlgHomEquiv hB φ).val =
      φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping := by
  refine (ε.envelopingDGAlgHomEquiv hB φ).property.ext_comp_inclusion
    (AInfinityHom.IsStrictlyUnital.comp
      φ.isStrictlyUnital_toAInfinityHom
      ε.isStrictlyUnital_toEnveloping) ?_
  rw [envelopingDGAlgHomEquiv_comp_inclusion, AInfinityHom.comp_assoc, toEnveloping_comp_inclusion,
    cobarBarHomEquiv_symm_apply]

/-- Universal factorization characterization of $`U(A, \varepsilon)`: a DG algebra morphism
$`\varphi : U(A, \varepsilon) \longrightarrow B` is the lift of a strictly unital $`A_\infty`
morphism $`f : A \longrightarrow B` if and only if $`\varphi` composed with {lean}`ε.toEnveloping`
equals $`f`. -/
theorem eq_envelopingDGAlgHomEquiv_symm_iff (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB)
    (φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB)
    (f : {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      f.IsStrictlyUnital ε.isStrictUnit hB.strictUnit_one}) :
    φ = (ε.envelopingDGAlgHomEquiv hB).symm f ↔
      φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping = f.val := by
  rw [Equiv.eq_symm_apply, Subtype.ext_iff, envelopingDGAlgHomEquiv_eq_comp_toEnveloping]

/-- *Universal property of $`U(A, \varepsilon)`*: every strictly unital $`A_\infty` morphism from
$`(A, \varepsilon)` to a unital DG algebra {lean}`B` factors through {lean}`ε.toEnveloping` by a
unique DG algebra morphism $`U(A, \varepsilon) \longrightarrow B`. -/
theorem bijective_comp_toEnveloping (ε : 𝒜.Augmentation) (hB : IsDGAlgebra ℬ dB) :
    Function.Bijective fun φ :
        DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB ↦
      (⟨φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping,
        AInfinityHom.IsStrictlyUnital.comp
          φ.isStrictlyUnital_toAInfinityHom
          ε.isStrictlyUnital_toEnveloping⟩ :
        {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
          f.IsStrictlyUnital ε.isStrictUnit hB.strictUnit_one}) := by
  convert (ε.envelopingDGAlgHomEquiv hB).bijective using 1
  exact funext fun φ ↦ Subtype.ext (ε.envelopingDGAlgHomEquiv_eq_comp_toEnveloping hB φ).symm

/-- {name}`envelopingDGAlgHomEquiv` is natural with respect to DG algebra morphisms in the target.
-/
@[simp] theorem envelopingDGAlgHomEquiv_comp_left (ε : 𝒜.Augmentation) {hB : IsDGAlgebra ℬ dB}
    {hC : IsDGAlgebra 𝒞 dC} (ψ : DGAlgHom hB hC)
    (φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB) :
    (ε.envelopingDGAlgHomEquiv hC (ψ.comp φ)).val =
      ψ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp
        (ε.envelopingDGAlgHomEquiv hB φ).val := by
  rw [envelopingDGAlgHomEquiv_eq_comp_toEnveloping, envelopingDGAlgHomEquiv_eq_comp_toEnveloping,
    DGAlgHom.toNonUnitalDGAlgHom_comp, NonUnitalDGAlgHom.toAInfinityStrictHom_comp,
    AInfinityStrictHom.toAInfinityHom_comp, AInfinityHom.comp_assoc]

/-- The inverse enveloping-algebra correspondence is natural with respect to DG algebra morphisms
in the target. -/
theorem envelopingDGAlgHomEquiv_symm_comp (ε : 𝒜.Augmentation) {hB : IsDGAlgebra ℬ dB}
    {hC : IsDGAlgebra 𝒞 dC} (ψ : DGAlgHom hB hC)
    (f : {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      f.IsStrictlyUnital ε.isStrictUnit hB.strictUnit_one}) :
    (ε.envelopingDGAlgHomEquiv hC).symm
        ⟨ψ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp f.val,
          AInfinityHom.IsStrictlyUnital.comp
            ψ.isStrictlyUnital_toAInfinityHom
            f.property⟩ =
      ψ.comp ((ε.envelopingDGAlgHomEquiv hB).symm f) := by simp

/-! ### Specialization to augmented DG algebras -/

/-- A DG algebra morphism $`\varphi : U(A, \varepsilon) \longrightarrow B` preserves augmentations
if and only if its corresponding strictly unital $`A_\infty` morphism
$`(A, \varepsilon) \longrightarrow B` is augmented. -/
theorem comp_eq_envelopingAugmentation_iff (ε : 𝒜.Augmentation) {hB : IsDGAlgebra ℬ dB}
    (eB : DGAlgAugmentation hB)
    (φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB) :
    eB.comp φ = ε.envelopingAugmentation ↔
      (ε.envelopingDGAlgHomEquiv hB φ).val.IsAugmented ε eB.toAInfinityAugmentation := by
  have hsu : (ε.envelopingDGAlgHomEquiv hB φ).val.IsStrictlyUnital ε.isStrictUnit
      eB.toAInfinityAugmentation.isStrictUnit := by simpa using (ε.envelopingDGAlgHomEquiv hB
          φ).property
  rw [hsu.isAugmented_iff_taylor_comp_inclusion_mem, envelopingDGAlgHomEquiv_comp_inclusion]
  refine ⟨fun h w ↦ ?_, fun h ↦
    ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.cobarHom_ext _ fun w ↦ by simpa using h w⟩
  have heB : eB (φ (ι R w)) = 0 := by simpa using congrArg (· (ι R w)) h
  simp [heB]

/-- *Augmented universal property of $`U(A, \varepsilon) = \Omega B_{\infty} A`*:
augmentation-preserving DG algebra morphisms $`U(A, \varepsilon) \longrightarrow B` correspond
bijectively to strictly unital augmented $`A_\infty` morphisms
$`(A, \varepsilon) \longrightarrow (B, \varepsilon_B)`. -/
noncomputable def augmentedEnvelopingDGAlgHomEquiv (ε : 𝒜.Augmentation) {hB : IsDGAlgebra ℬ dB}
    (eB : DGAlgAugmentation hB) :
    {φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential hB //
      eB.comp φ = ε.envelopingAugmentation} ≃
    {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      f.IsAugmented ε eB.toAInfinityAugmentation} :=
  ((ε.envelopingDGAlgHomEquiv hB).subtypeEquiv (ε.comp_eq_envelopingAugmentation_iff eB)).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa using h.isStrictlyUnital, h⟩⟩))

/-- The underlying $`A_\infty` morphism of {lean}`ε.augmentedEnvelopingDGAlgHomEquiv eB φ` agrees
with the unaugmented correspondence {lean}`ε.envelopingDGAlgHomEquiv hB φ.val`. -/
@[simp] theorem augmentedEnvelopingDGAlgHomEquiv_apply_val (ε : 𝒜.Augmentation)
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB) (φ) :
    (ε.augmentedEnvelopingDGAlgHomEquiv eB φ).val = (ε.envelopingDGAlgHomEquiv hB φ.val).val :=
  (rfl)

/-- The underlying DG algebra morphism of {lean}`(ε.augmentedEnvelopingDGAlgHomEquiv eB).symm f` is
the nonunital cobar lift ({name}`cobarBarHomEquiv`) of {lean}`f` restricted to $`\ker \varepsilon`.
-/
@[simp] theorem augmentedEnvelopingDGAlgHomEquiv_symm_apply_val (ε : 𝒜.Augmentation)
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB) (f) :
    ((ε.augmentedEnvelopingDGAlgHomEquiv eB).symm f).val =
      ε.reducedAlgebra.cobarBarHomEquiv hB (f.val.comp ε.inclusion.toAInfinityHom) := by
  simp [augmentedEnvelopingDGAlgHomEquiv]

/-- The universal morphism $`A \longrightarrow U(A, \varepsilon)`, namely
{name}`TauCeti.AInfinityAlgebra.Augmentation.toEnveloping` of $`\varepsilon`, is augmented. -/
@[simp] theorem isAugmented_toEnveloping (ε : 𝒜.Augmentation) :
    ε.toEnveloping.IsAugmented ε ε.envelopingAugmentation.toAInfinityAugmentation :=
  (ε.comp_eq_envelopingAugmentation_iff ε.envelopingAugmentation (DGAlgHom.id _)).1
    (DGAlgHom.comp_id _)

/-- Every augmented $`A_\infty` morphism corresponding to
$`\varphi : U(A, \varepsilon) \longrightarrow B` factors as {lean}`φ` after the universal morphism
{lean}`ε.toEnveloping`. -/
theorem augmentedEnvelopingDGAlgHomEquiv_eq_comp_toEnveloping (ε : 𝒜.Augmentation)
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB) (φ) :
    (ε.augmentedEnvelopingDGAlgHomEquiv eB φ).val =
      φ.val.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping :=
  ε.envelopingDGAlgHomEquiv_eq_comp_toEnveloping hB φ.val

/-- Augmented universal factorization characterization of $`U(A, \varepsilon)`: an
augmentation-preserving DG algebra morphism $`\varphi : U(A, \varepsilon) \longrightarrow B` is the
lift of $`f : A \longrightarrow B` if and only if $`\varphi` composed with {lean}`ε.toEnveloping`
equals $`f`. -/
theorem eq_augmentedEnvelopingDGAlgHomEquiv_symm_iff (ε : 𝒜.Augmentation)
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB) (φ) (f) :
    φ = (ε.augmentedEnvelopingDGAlgHomEquiv eB).symm f ↔
      φ.val.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping =
        f.val := by
  rw [Equiv.eq_symm_apply, Subtype.ext_iff, augmentedEnvelopingDGAlgHomEquiv_eq_comp_toEnveloping]

/-- *Augmented universal property of $`U(A, \varepsilon)`*: every strictly unital augmented
$`A_\infty` morphism from $`(A, \varepsilon)` to an augmented DG algebra $`(B, \varepsilon_B)`
factors through {lean}`ε.toEnveloping` by a unique augmentation-preserving DG algebra morphism
$`U(A, \varepsilon) \longrightarrow B`. -/
theorem bijective_augmented_comp_toEnveloping (ε : 𝒜.Augmentation) {hB : IsDGAlgebra ℬ dB}
    (eB : DGAlgAugmentation hB) :
    Function.Bijective fun φ :
        {φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
          hB // eB.comp φ = ε.envelopingAugmentation} ↦
      (⟨φ.val.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping,
        ((DGAlgHom.isAugmented_toAInfinityHom_iff φ.val _ eB).2 φ.property).comp
          ε.isAugmented_toEnveloping⟩ :
        {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
          f.IsAugmented ε eB.toAInfinityAugmentation}) := by
  convert (ε.augmentedEnvelopingDGAlgHomEquiv eB).bijective using 1
  exact funext fun φ ↦ Subtype.ext
    (ε.augmentedEnvelopingDGAlgHomEquiv_eq_comp_toEnveloping eB φ).symm

/-! ### The enveloping contraction and the quasi-isomorphism $`A \longrightarrow U(A, \varepsilon)`
-/

section Contraction

variable (ε : 𝒜.Augmentation)

/-- The internal $`\mathbb{Z}`-grading of the enveloping DG algebra
$`U(A, \varepsilon) = \Omega T^c(s(\ker \varepsilon))`. -/
noncomputable abbrev envelopingGrading :
    ℤ → Submodule R (TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)) :=
  tensorAlgebraPiece ((ReducedTensorWords.grading (ε.reducedAlgebra.grading.shift 1)).shift (-1))

/-- The differential of the enveloping DG algebra
$`U(A, \varepsilon) = \Omega T^c(s(\ker \varepsilon))`. -/
noncomputable abbrev envelopingDifferential :
    Module.End R (TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)) :=
  cobarDifferential (ReducedTensorWords.grading (ε.reducedAlgebra.grading.shift 1))
    (ReducedTensorWords.deconcatenation R ε.augmentationIdeal) ε.reducedAlgebra.barDifferential

private abbrev barCoalg := ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar

private noncomputable abbrev redContr := ε.reducedAlgebra.cobarAugmentationIdealContraction

private theorem linearPart_toEnveloping_unit : ε.toEnveloping.linearPart ε.unit = 1 :=
  ε.isStrictlyUnital_toEnveloping.map_unit

private theorem linearPart_toEnveloping_coe (x : ε.augmentationIdeal) :
    ε.toEnveloping.linearPart x = ε.reducedAlgebra.toCobarBar.linearPart x := by
  simp [ε.mem_augmentationIdeal.mp x.property, ε.reducedPart_coe]

private theorem reducedPart_envelopingDifferential
    (z : TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)) :
    ε.envelopingAugmentation.reducedPart (ε.envelopingDifferential z) =
      ε.barCoalg.cobarReducedDifferential (ε.envelopingAugmentation.reducedPart z) :=
  Subtype.ext <| by
    rw [DGAlgAugmentation.coe_reducedPart, ε.envelopingAugmentation.map_d]
    simp [DGAlgAugmentation.coe_reducedPart, envelopingDifferential]

private theorem reducedPart_linearPart_toEnveloping (a : A) :
    ε.envelopingAugmentation.reducedPart (ε.toEnveloping.linearPart a) =
      ε.redContr.incl (ε.reducedPart a) := Subtype.ext <| by
  simp [DGAlgAugmentation.coe_reducedPart,
    AInfinityAlgebra.coe_cobarAugmentationIdealContraction_incl]

/-- *The explicit special contraction of $`U(A, \varepsilon) = \Omega T^c(s(\ker \varepsilon))` onto
$`(A, m_1)`*, whose inclusion is the linear part of {lean}`ε.toEnveloping`. -/
noncomputable def envelopingContraction :
    LinearSpecialContraction ε.envelopingDifferential 𝒜.differential where
  incl := ε.toEnveloping.linearPart
  proj := ε.unitHom ∘ₗ ε.envelopingAugmentation.toGradedAlgHom.toAlgHom.toLinearMap +
    ε.augmentationIdeal.subtype ∘ₗ ε.redContr.proj ∘ₗ ε.envelopingAugmentation.reducedPart
  homotopy := ε.envelopingAugmentation.augmentationIdeal.toSubmodule.subtype ∘ₗ
    ε.redContr.homotopy ∘ₗ ε.envelopingAugmentation.reducedPart
  dM_comp_incl := LinearMap.ext fun a ↦ by
    simpa [AInfinityAlgebra.differential_apply] using (ε.toEnveloping.linearPart_m_one a).symm
  proj_comp_dM := LinearMap.ext fun z ↦ by
    simp [-AInfinityAlgebra.differential_apply, unitHom_apply, ε.envelopingAugmentation.map_d,
      ε.reducedPart_envelopingDifferential, LinearContraction.proj_dM_apply]
    simpa only [AInfinityAlgebra.differential_apply, ε.isStrictUnit.unary_eq_zero, smul_zero,
      zero_add, inclusion_apply] using ε.inclusion.map_m_one _
  proj_comp_incl := LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      Submodule.subtype_apply, ε.reducedPart_linearPart_toEnveloping]
    simp [unitHom_apply, ε.coe_reducedPart]
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun z ↦ by
    simpa [-AInfinityHom.linearPart_apply, -reducedAlgebra_grading, -linearPart_toEnveloping,
      DGAlgAugmentation.coe_reducedPart, ε.reducedPart_envelopingDifferential,
      ε.linearPart_toEnveloping_unit, ε.linearPart_toEnveloping_coe,
      Algebra.algebraMap_eq_smul_one, sub_add_eq_sub_sub] using
      congrArg Subtype.val <| LinearMap.congr_fun
        ε.redContr.dM_comp_homotopy_add_homotopy_comp_dM (ε.envelopingAugmentation.reducedPart z)
  homotopy_comp_incl := LinearMap.ext fun _ ↦ by
    simp [-AInfinityHom.linearPart_apply, -linearPart_toEnveloping,
      ε.reducedPart_linearPart_toEnveloping]
  proj_comp_homotopy := LinearMap.ext fun _ ↦ by
    simp [ε.envelopingAugmentation.mem_augmentationIdeal.mp (ε.redContr.homotopy _).property]
  homotopy_comp_homotopy := LinearMap.ext fun _ ↦ by simp

@[simp] theorem envelopingContraction_incl :
    ε.envelopingContraction.incl = ε.toEnveloping.linearPart := (rfl)

/-- The projection of {name}`envelopingContraction` splits into scalar and reduced parts. -/
@[simp] theorem envelopingContraction_proj_apply
    (z : TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)) :
    ε.envelopingContraction.proj z =
      ε.envelopingAugmentation z • ε.unit +
        (ε.reducedAlgebra.cobarAugmentationIdealContraction.proj
          (ε.envelopingAugmentation.reducedPart z) : A) := by simp [envelopingContraction]

/-- The homotopy of {name}`envelopingContraction` acts via the reduced homotopy on the reduced part.
-/
@[simp] theorem envelopingContraction_homotopy_apply
    (z : TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)) :
    ε.envelopingContraction.homotopy z =
      (ε.reducedAlgebra.cobarAugmentationIdealContraction.homotopy
        (ε.envelopingAugmentation.reducedPart z) : TensorAlgebra R _) := (rfl)

private theorem reducedPart_mem_cobarReducedGrading {p : ℤ}
    {z : TensorAlgebra R (ReducedTensorWords R ε.augmentationIdeal)}
    (hz : z ∈ ε.envelopingGrading p) :
    ε.envelopingAugmentation.reducedPart z ∈ ε.barCoalg.cobarReducedGrading.piece p :=
  ε.barCoalg.mem_cobarReducedGrading_piece.2 <| by
    simpa [-reducedAlgebra_grading] using
      ε.envelopingAugmentation.isHomogeneous_reducedPart.map_mem hz

theorem isHomogeneous_envelopingContraction_incl :
    LinearMap.IsHomogeneous ε.envelopingContraction.incl 𝒜.grading.piece ε.envelopingGrading 0 := by
  simpa [-linearPart_toEnveloping, -reducedAlgebra_grading,
    IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading] using ε.toEnveloping.isHomogeneous_linearPart

theorem isHomogeneous_envelopingContraction_proj :
    LinearMap.IsHomogeneous ε.envelopingContraction.proj ε.envelopingGrading 𝒜.grading.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun p _ hz ↦ by
    rw [add_zero, envelopingContraction_proj_apply]
    refine Submodule.add_mem _ (by
      rcases eq_or_ne p 0 with rfl | hp
      exacts [Submodule.smul_mem _ _ ε.isStrictUnit.degree_zero,
        by simp [ε.envelopingAugmentation.map_eq_zero_of_mem_ne_zero hz hp]]) <| by
      simpa [ε.reducedAlgebra_grading, ε.reducedGrading_piece] using
        ε.reducedAlgebra.isHomogeneous_cobarAugmentationIdealContraction_proj.map_mem
          (ε.reducedPart_mem_cobarReducedGrading hz)

theorem isHomogeneous_envelopingContraction_homotopy :
    LinearMap.IsHomogeneous ε.envelopingContraction.homotopy
      ε.envelopingGrading ε.envelopingGrading (-1) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ ε.barCoalg.mem_cobarReducedGrading_piece.1 <|
    ε.reducedAlgebra.isHomogeneous_cobarAugmentationIdealContraction_homotopy.map_mem
      (ε.reducedPart_mem_cobarReducedGrading hz)

/-- *The canonical $`A_\infty` morphism $`A \longrightarrow U(A, \varepsilon)` is a
quasi-isomorphism* over any commutative ring. -/
theorem isQuasiIso_toEnveloping : ε.toEnveloping.IsQuasiIso := by
  let c := ε.envelopingContraction
  refine (AInfinityHom.isQuasiIso_iff_forall_cycles _).2 ⟨fun y hy ↦ ?_, fun x _ hfx ↦ ?_⟩
  · have hy' : ε.envelopingDifferential y = 0 := by
      simpa [-reducedAlgebra_grading, AInfinityAlgebra.mem_cycles] using hy
    refine ⟨c.proj y, by
      rw [AInfinityAlgebra.mem_cycles, ← AInfinityAlgebra.differential_apply, ← c.proj_dM_apply,
        hy', map_zero],
      (AInfinityAlgebra.mem_boundaries _).2 ⟨-c.homotopy y, by
        rw [IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply, Matrix.cons_val_zero, map_neg,
          ← envelopingContraction_incl, c.toLinearContraction.incl_proj_apply, hy', map_zero,
          sub_zero]; abel⟩⟩
  · obtain ⟨w, hw⟩ := (AInfinityAlgebra.mem_boundaries _).1 hfx
    have hw' : ε.envelopingDifferential w = c.incl x := by
      simpa [-reducedAlgebra_grading, -linearPart_toEnveloping, c,
        IsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply] using hw
    exact (AInfinityAlgebra.mem_boundaries _).2 ⟨c.proj w, by
      rw [← AInfinityAlgebra.differential_apply, ← c.proj_dM_apply, hw', c.proj_incl_apply]⟩

end Contraction

/-- A DG algebra morphism $`\varphi : U(A, \varepsilon) \longrightarrow U(A', \varepsilon')` lying
over an $`A_\infty` morphism $`f : A \longrightarrow A'` (that is,
{lean}`φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping = ε'.toEnveloping.comp f`)
is a quasi-isomorphism if and only if {lean}`f` is. -/
theorem bijective_cohomologyMap_iff_isQuasiIso_of_comp_toEnveloping {𝒜' : AInfinityAlgebra R A'}
    (ε : 𝒜.Augmentation) (ε' : 𝒜'.Augmentation) {f : AInfinityHom 𝒜 𝒜'}
    {φ : DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
      ε'.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential}
    (h : φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping =
      ε'.toEnveloping.comp f) :
    Function.Bijective φ.cohomologyMap ↔ f.IsQuasiIso := by
  rw [DGAlgHom.bijective_cohomologyMap_iff_isQuasiIso]
  exact ⟨fun hU ↦ ε'.isQuasiIso_toEnveloping.of_postcomp (h ▸ hU.comp ε.isQuasiIso_toEnveloping),
    fun hq ↦ ε.isQuasiIso_toEnveloping.of_precomp (h.symm ▸ ε'.isQuasiIso_toEnveloping.comp hq)⟩

end AInfinityAlgebra.Augmentation

/-! ### Functoriality and source naturality -/

namespace AInfinityHom.IsAugmented

variable {𝒜 : AInfinityAlgebra R A} {𝒜' : AInfinityAlgebra R A'} {𝒜'' : AInfinityAlgebra R A''}
  {ε : 𝒜.Augmentation} {ε' : 𝒜'.Augmentation} {ε'' : 𝒜''.Augmentation}
  {f : AInfinityHom 𝒜 𝒜'} {g : AInfinityHom 𝒜' 𝒜''}

/-- A strictly unital augmented $`A_\infty` morphism
$`f : (A, \varepsilon) \longrightarrow (A', \varepsilon')` induces an augmentation-preserving DG
algebra morphism $`U(A, \varepsilon) \longrightarrow U(A', \varepsilon')` on enveloping DG algebras.
-/
noncomputable abbrev envelopingMap (hf : f.IsAugmented ε ε') :
    DGAlgHom ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
      ε'.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential :=
  hf.reducedHom.cobarBarMap

/-- The induced enveloping DG algebra morphism intertwines canonical augmentations. -/
@[simp] theorem envelopingAugmentation_comp_envelopingMap (hf : f.IsAugmented ε ε') :
    ε'.envelopingAugmentation.comp hf.envelopingMap = ε.envelopingAugmentation :=
  ε.reducedAlgebra.isNonCounitalDGCoalgebra_bar.cobarHom_ext _ fun _ ↦ by simp

/-- {name}`envelopingMap` preserves composition of augmented $`A_\infty` morphisms. -/
theorem envelopingMap_comp (hg : g.IsAugmented ε' ε'') (hf : f.IsAugmented ε ε') :
    (hg.comp hf).envelopingMap = hg.envelopingMap.comp hf.envelopingMap := by
  rw [envelopingMap, hg.reducedHom_comp hf, AInfinityHom.cobarBarMap_comp]

/-- The universal morphism
{name (full := TauCeti.AInfinityAlgebra.Augmentation.toEnveloping)}`toEnveloping` is natural with
respect to {name}`envelopingMap`. -/
theorem envelopingMap_comp_toEnveloping (hf : f.IsAugmented ε ε') :
    hf.envelopingMap.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp ε.toEnveloping =
      ε'.toEnveloping.comp f := by
  refine ext_comp_inclusion (((DGAlgHom.isAugmented_toAInfinityHom_iff hf.envelopingMap _ _).2
    hf.envelopingAugmentation_comp_envelopingMap).comp ε.isAugmented_toEnveloping)
    (ε'.isAugmented_toEnveloping.comp hf) ?_
  rw [AInfinityHom.comp_assoc, ε.toEnveloping_comp_inclusion,
    AInfinityHom.cobarBarMap_comp_toCobarBar, AInfinityHom.comp_assoc,
    ← hf.inclusion_comp_reducedHom, ← AInfinityHom.comp_assoc, ε'.toEnveloping_comp_inclusion]

/-- $`U(f) : U(A, \varepsilon) \longrightarrow U(A', \varepsilon')` is a DG algebra
quasi-isomorphism if and only if {lean}`f` is an $`A_\infty` quasi-isomorphism. -/
theorem bijective_cohomologyMap_envelopingMap_iff (hf : f.IsAugmented ε ε') :
    Function.Bijective hf.envelopingMap.cohomologyMap ↔ f.IsQuasiIso :=
  AInfinityAlgebra.Augmentation.bijective_cohomologyMap_iff_isQuasiIso_of_comp_toEnveloping ε ε'
    hf.envelopingMap_comp_toEnveloping

end AInfinityHom.IsAugmented

namespace AInfinityAlgebra.Augmentation

variable {𝒜 : AInfinityAlgebra R A} {𝒜' : AInfinityAlgebra R A'}

/-- {name}`envelopingDGAlgHomEquiv` is natural in its source augmented $`A_\infty` algebra along
{name (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`envelopingMap`. -/
theorem envelopingDGAlgHomEquiv_comp_envelopingMap (ε : 𝒜.Augmentation)
    {ε' : 𝒜'.Augmentation} {f : AInfinityHom 𝒜 𝒜'} (hf : f.IsAugmented ε ε')
    (hB : IsDGAlgebra ℬ dB)
    (φ : DGAlgHom ε'.reducedAlgebra.isNonCounitalDGCoalgebra_bar.isDGAlgebra_cobarDifferential
      hB) :
    (ε.envelopingDGAlgHomEquiv hB (φ.comp hf.envelopingMap)).val =
      (ε'.envelopingDGAlgHomEquiv hB φ).val.comp f := by
  rw [envelopingDGAlgHomEquiv_eq_comp_toEnveloping, envelopingDGAlgHomEquiv_eq_comp_toEnveloping,
    DGAlgHom.toNonUnitalDGAlgHom_comp, NonUnitalDGAlgHom.toAInfinityStrictHom_comp,
    AInfinityStrictHom.toAInfinityHom_comp, AInfinityHom.comp_assoc,
    hf.envelopingMap_comp_toEnveloping, ← AInfinityHom.comp_assoc]

/-- The inverse enveloping-algebra correspondence is natural in its source augmented $`A_\infty`
algebra along {name (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`envelopingMap`. -/
theorem envelopingDGAlgHomEquiv_symm_comp_right (ε : 𝒜.Augmentation)
    {ε' : 𝒜'.Augmentation} {f : AInfinityHom 𝒜 𝒜'} (hf : f.IsAugmented ε ε')
    (hB : IsDGAlgebra ℬ dB)
    (g : {g : AInfinityHom 𝒜' hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      g.IsStrictlyUnital ε'.isStrictUnit hB.strictUnit_one}) :
    (ε.envelopingDGAlgHomEquiv hB).symm ⟨g.val.comp f, g.property.comp hf.isStrictlyUnital⟩ =
      ((ε'.envelopingDGAlgHomEquiv hB).symm g).comp hf.envelopingMap := by
  rw [envelopingDGAlgHomEquiv_symm_apply, envelopingDGAlgHomEquiv_symm_apply,
    AInfinityHom.comp_assoc, ← hf.inclusion_comp_reducedHom, ← AInfinityHom.comp_assoc,
    cobarBarHomEquiv_comp_right]

/-- {name}`augmentedEnvelopingDGAlgHomEquiv` is natural in its source augmented $`A_\infty` algebra
along {name (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`envelopingMap`. -/
theorem augmentedEnvelopingDGAlgHomEquiv_comp_envelopingMap (ε : 𝒜.Augmentation)
    {ε' : 𝒜'.Augmentation} {f : AInfinityHom 𝒜 𝒜'} (hf : f.IsAugmented ε ε')
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB) (φ) :
    (ε.augmentedEnvelopingDGAlgHomEquiv eB ⟨φ.val.comp hf.envelopingMap, by
      rw [← DGAlgHom.comp_assoc, φ.property, hf.envelopingAugmentation_comp_envelopingMap]⟩).val =
      (ε'.augmentedEnvelopingDGAlgHomEquiv eB φ).val.comp f :=
  ε.envelopingDGAlgHomEquiv_comp_envelopingMap hf hB φ.val

/-- The inverse augmented enveloping-algebra correspondence is natural in its source augmented
$`A_\infty` algebra along
{name (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`envelopingMap`. -/
theorem augmentedEnvelopingDGAlgHomEquiv_symm_comp_right (ε : 𝒜.Augmentation)
    {ε' : 𝒜'.Augmentation} {f : AInfinityHom 𝒜 𝒜'} (hf : f.IsAugmented ε ε')
    {hB : IsDGAlgebra ℬ dB} (eB : DGAlgAugmentation hB)
    (g : {g : AInfinityHom 𝒜' hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra //
      g.IsAugmented ε' eB.toAInfinityAugmentation}) :
    ((ε.augmentedEnvelopingDGAlgHomEquiv eB).symm ⟨g.val.comp f, g.property.comp hf⟩).val =
      ((ε'.augmentedEnvelopingDGAlgHomEquiv eB).symm g).val.comp hf.envelopingMap :=
  ε.envelopingDGAlgHomEquiv_symm_comp_right hf hB
    ⟨g.val, by simpa using g.property.isStrictlyUnital⟩

end AInfinityAlgebra.Augmentation

/-! ### The bar--cobar counit of an augmented DG algebra -/

namespace DGAlgAugmentation

variable {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

section SingleDGAugmentation

variable (e : DGAlgAugmentation hB)

/-- The canonical *bar--cobar counit* $`U(B) \longrightarrow B` of an augmented DG algebra
$`(B, e)`: the DG algebra morphism corresponding to the identity of {lean}`B` under the universal
property of $`U(B)`. -/
noncomputable def fromEnveloping :
    DGAlgHom (IsNonCounitalDGCoalgebra.isDGAlgebra_cobarDifferential
      e.toAInfinityAugmentation.reducedAlgebra.isNonCounitalDGCoalgebra_bar) hB :=
  (e.toAInfinityAugmentation.envelopingDGAlgHomEquiv hB).symm
    ⟨AInfinityHom.id _, AInfinityHom.isStrictlyUnital_iff_of_strictUnit.2
      (AInfinityHom.isStrictlyUnital_id hB.strictUnit_one)⟩

/-- The bar--cobar counit sends a generator $`\iota z` to the Koszul-twisted single letter of
{lean}`z`. -/
@[simp] theorem fromEnveloping_ι
    (z : ReducedTensorWords R e.toAInfinityAugmentation.augmentationIdeal) :
    e.fromEnveloping (ι R z) = -(InternalGrading.ofDecomposition ℬ).koszulTwist 1
      (letter R e.toAInfinityAugmentation.augmentationIdeal z : B) := by
  simp [fromEnveloping, AInfinityStrictHom.taylor_toAInfinityHom]

theorem fromEnveloping_ι_ofLetter (x : e.toAInfinityAugmentation.augmentationIdeal) :
    e.fromEnveloping (ι R (ofLetter R _ x)) =
      -(InternalGrading.ofDecomposition ℬ).koszulTwist 1 (x : B) := by simp

/-- The bar--cobar counit composed with the universal morphism $`B \longrightarrow U(B)` is the
identity. -/
@[simp] theorem fromEnveloping_comp_toEnveloping :
    e.fromEnveloping.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp
        e.toAInfinityAugmentation.toEnveloping = AInfinityHom.id _ := by
  rw [← AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv_eq_comp_toEnveloping, fromEnveloping,
    Equiv.apply_symm_apply]

/-- The bar--cobar counit preserves augmentations. -/
@[simp] theorem comp_fromEnveloping :
    e.comp e.fromEnveloping = e.toAInfinityAugmentation.envelopingAugmentation := by
  rw [AInfinityAlgebra.Augmentation.comp_eq_envelopingAugmentation_iff, fromEnveloping,
    Equiv.apply_symm_apply]
  exact AInfinityHom.isAugmented_id _

/-- The bar--cobar counit $`U(B) \longrightarrow B` is an $`A_\infty` quasi-isomorphism. -/
theorem isQuasiIso_fromEnveloping :
    e.fromEnveloping.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.IsQuasiIso :=
  e.toAInfinityAugmentation.isQuasiIso_toEnveloping.of_precomp
    (by simp [AInfinityHom.isQuasiIso_id])

/-- *The bar--cobar counit $`U(B) \longrightarrow B` of an augmented DG algebra is a
quasi-isomorphism.* -/
theorem bijective_cohomologyMap_fromEnveloping :
    Function.Bijective e.fromEnveloping.cohomologyMap :=
  (DGAlgHom.bijective_cohomologyMap_iff_isQuasiIso e.fromEnveloping).2 e.isQuasiIso_fromEnveloping

end SingleDGAugmentation

/-- *Naturality of the bar--cobar counit*: for a DG algebra morphism $`g : B \longrightarrow C` and
any DG algebra morphism $`\varphi : U(B) \longrightarrow U(C)` lying over {lean}`g` (for instance
the functoriality {name}`AInfinityHom.IsAugmented.envelopingMap` when {lean}`g` preserves
augmentations), the counits intertwine {lean}`φ` and {lean}`g`. -/
theorem fromEnveloping_naturality (eB : DGAlgAugmentation hB) (eC : DGAlgAugmentation hC)
    (g : DGAlgHom hB hC)
    {φ : DGAlgHom
      (IsNonCounitalDGCoalgebra.isDGAlgebra_cobarDifferential
        eB.toAInfinityAugmentation.reducedAlgebra.isNonCounitalDGCoalgebra_bar)
      (IsNonCounitalDGCoalgebra.isDGAlgebra_cobarDifferential
        eC.toAInfinityAugmentation.reducedAlgebra.isNonCounitalDGCoalgebra_bar)}
    (hφ : φ.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom.comp
        eB.toAInfinityAugmentation.toEnveloping =
      eC.toAInfinityAugmentation.toEnveloping.comp
        g.toNonUnitalDGAlgHom.toAInfinityStrictHom.toAInfinityHom) :
    g.comp eB.fromEnveloping = eC.fromEnveloping.comp φ :=
  (eB.toAInfinityAugmentation.bijective_comp_toEnveloping hC).1 <| Subtype.ext <| by
    simp only [DGAlgHom.toNonUnitalDGAlgHom_comp, NonUnitalDGAlgHom.toAInfinityStrictHom_comp,
      AInfinityStrictHom.toAInfinityHom_comp, AInfinityHom.comp_assoc,
      fromEnveloping_comp_toEnveloping, AInfinityHom.comp_id, hφ]
    rw [← AInfinityHom.comp_assoc, fromEnveloping_comp_toEnveloping, AInfinityHom.id_comp]

/-- Factoring {lean}`(ε.augmentedEnvelopingDGAlgHomEquiv e).symm` through
{name (full := TauCeti.AInfinityHom.IsAugmented.envelopingMap)}`envelopingMap` and
{name}`fromEnveloping`. -/
theorem fromEnveloping_comp_envelopingMap {A : Type uA} [AddCommGroup A] [Module R A]
    {𝒜 : AInfinityAlgebra R A} {ε : 𝒜.Augmentation}
    (e : DGAlgAugmentation hB)
    {f : AInfinityHom 𝒜 hB.toIsNonUnitalDGAlgebra.toAInfinityAlgebra}
    (hf : f.IsAugmented ε e.toAInfinityAugmentation) :
    e.fromEnveloping.comp hf.envelopingMap =
      ((ε.augmentedEnvelopingDGAlgHomEquiv e).symm ⟨f, hf⟩).val := by
  have h := ε.augmentedEnvelopingDGAlgHomEquiv_symm_comp_right hf e
    ⟨AInfinityHom.id _, AInfinityHom.isAugmented_id e.toAInfinityAugmentation⟩
  simpa only [fromEnveloping, AInfinityAlgebra.Augmentation.envelopingDGAlgHomEquiv_symm_apply,
    AInfinityAlgebra.Augmentation.augmentedEnvelopingDGAlgHomEquiv_symm_apply_val,
    AInfinityHom.id_comp] using h.symm

end DGAlgAugmentation

namespace AInfinityAlgebra.Augmentation

/-- Second triangle identity of the augmented enveloping bar–cobar adjunction for
$`(A, \varepsilon)`. -/
@[simp] theorem fromEnveloping_comp_envelopingMap_toEnveloping
    {𝒜 : AInfinityAlgebra R A} (ε : 𝒜.Augmentation) :
    ε.envelopingAugmentation.fromEnveloping.comp ε.isAugmented_toEnveloping.envelopingMap =
      DGAlgHom.id _ := by
  have hid :
      ε.augmentedEnvelopingDGAlgHomEquiv ε.envelopingAugmentation
          ⟨DGAlgHom.id _, DGAlgHom.comp_id _⟩ =
        ⟨ε.toEnveloping, ε.isAugmented_toEnveloping⟩ :=
    Subtype.ext <| by
      rw [augmentedEnvelopingDGAlgHomEquiv_apply_val, envelopingDGAlgHomEquiv_id]
  rw [ε.envelopingAugmentation.fromEnveloping_comp_envelopingMap ε.isAugmented_toEnveloping, ← hid,
    Equiv.symm_apply_apply]

end AInfinityAlgebra.Augmentation

end TauCeti
