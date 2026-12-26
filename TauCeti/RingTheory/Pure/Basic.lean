/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.Flat.Extensions
import scripts.DocRoles

set_option doc.verso true

/-!
# Pure (universally injective) linear maps

A linear map $`f : M \to N` of modules over a commutative ring $`R` is _pure_, or *universally
injective*, if $`P \otimes_{R} M \to P \otimes_{R} N` is injective for every $`R`-module $`P`. Pure
maps are injective, and they are the maps along which injectivity survives every base change; for
instance the unit $`R \to S` of an algebra is pure when $`S` is faithfully flat over $`R`, or when
it has an $`R`-linear retraction. Purity is a module-theoretic notion, distinct from the spectral
universal injectivity of a morphism of schemes.

The definition quantifies over test modules $`P` in the universe of $`R`. The first main result
shows that finitely presented test modules already suffice, and consequently that the
definition does not depend on this choice of universe: a pure map stays injective after
tensoring with a module in any universe ({forward}`LinearMap.IsPure.lTensor_injective`).

## Main definitions

* {forward}`LinearMap.IsPure`: an $`R`-linear map $`f : M \to N` is pure if
  {name}`LinearMap.lTensor` of $`f` and $`P` is injective for every $`P`.

## Main results

* {forward}`LinearMap.isPure_iff_forall_finitePresentation`: purity can be tested on finitely
  presented modules.
* {forward}`LinearMap.IsPure.lTensor_injective`, {forward}`LinearMap.IsPure.rTensor_injective`: a
  pure map stays injective after tensoring, on either side, with a module in any universe.
* {forward}`LinearMap.IsPure.injective`: pure maps are injective.
* {forward}`LinearMap.IsPure.comp`, {forward}`LinearMap.IsPure.of_comp`: pure maps are closed under
  composition, and if $`g \circ f` is pure then so is $`f`.
* {forward}`LinearMap.isPure_of_comp_eq_id`: split injections are pure.
* {forward}`LinearMap.IsPure.lTensor`, {forward}`LinearMap.IsPure.rTensor`,
  {forward}`LinearMap.IsPure.baseChange`, {forward}`LinearMap.IsPure.restrictScalars`: purity is
  stable under tensoring with a module, under base change and under restriction of scalars.
* {forward}`LinearMap.isPure_of_exact_of_flat`, {forward}`LinearMap.IsPure.flat_of_exact`: an
  injective map with flat cokernel is pure, and the cokernel of a pure map into a flat module is
  flat; so an injective map into a flat module is pure exactly when its cokernel is flat
  ({forward}`LinearMap.isPure_iff_flat_of_exact`, {forward}`Submodule.isPure_subtype_iff_flat`).
* {forward}`LinearMap.IsPure.flat_of_flat`: flatness descends along pure maps; the source of a pure
  map into a flat module is flat.
* {forward}`Ideal.pure_iff_isPure_subtype`: an ideal is pure in Mathlib's sense ($`R / I` flat)
  exactly when its inclusion into $`R` is a pure map.
* {forward}`Ideal.subtype_rTensor_injective_of_pure`: consequently, for a pure ideal $`I` the map
  $`I \otimes_{R} M \to R \otimes_{R} M` is injective for every module $`M`.

## References

* Y. André, _La conjecture du facteur direct_, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemmes A.1.1 and A.2.1.
* H. Matsumura, _Commutative ring theory_, Appendix to §7 (pure submodules).
* The Stacks Project, Section _Universally injective module maps_.
-/

public section

open TensorProduct

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A linear map {lean}`f : M →ₗ[R] N` is _pure_ (or _universally injective_) if
$`\operatorname{id}_P \otimes f : P \otimes_R M \to P \otimes_R N` is injective for every
{lean}`R`-module $`P` in the universe of {lean}`R`. By {forward}`LinearMap.IsPure.lTensor_injective`
the same then holds for modules in every universe. -/
def IsPure (f : M →ₗ[R] N) : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P], Function.Injective (f.lTensor P)

/-- Unfolding {name}`LinearMap.IsPure`: injectivity of $`\operatorname{id}_P \otimes f` for every
$`P` in the universe of {lean}`R`. -/
theorem isPure_iff {f : M →ₗ[R] N} :
    f.IsPure ↔ ∀ (P : Type u) [AddCommGroup P] [Module R P], Function.Injective (f.lTensor P) :=
  Iff.rfl

/-- If {name}`LinearMap.lTensor` of $`f` and $`Q` is injective for every finitely presented module
$`Q` in the universe of {lean}`R`, then {lean}`f.lTensor P` is injective for every finite module
{lean}`P`, in any universe. Writing {lean}`P` as a quotient of $`R^n` by $`K`, an element of the
kernel lifts to $`R^n \otimes M`, and its image in $`R^n \otimes N` comes from a finitely generated
submodule $`L` of $`K`; it already vanishes in $`(R^n / L) \otimes N`. -/
private theorem lTensor_injective_of_finite {f : M →ₗ[R] N}
    (H : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
      Function.Injective (f.lTensor Q))
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P] :
    Function.Injective (f.lTensor P) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R P
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := rTensor_surjective M hπ x
  rw [lTensor_rTensor_comm] at hx
  -- The image of `y` in `Rⁿ ⊗ N` comes from `ker π ⊗ N`, and in fact from `L ⊗ N` for a finitely
  -- generated submodule `L` of `ker π`.
  obtain ⟨z, hz⟩ := (rTensor_exact N (exact_subtype_ker_map π) hπ _).mp hx
  obtain ⟨L, hL, z, rfl⟩ := TensorProduct.exists_of_fg z
  let L' : Submodule R (Fin n → R) := L.map (ker π).subtype
  have hL' : L' ≤ ker π := Submodule.map_subtype_le _ _
  have : Module.FinitePresentation R ((Fin n → R) ⧸ L') :=
    Module.finitePresentation_of_free_of_surjective L'.mkQ L'.mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact hL.map _)
  -- The image of `y` in `(Rⁿ ⧸ L) ⊗ M` lies in the kernel of `f.lTensor`, so it vanishes.
  have hzero : L'.mkQ ∘ₗ (ker π).subtype ∘ₗ L.subtype = 0 := by
    ext x
    simp [L']
  have hy : L'.mkQ.rTensor M y = 0 := H _ <| by
    rw [lTensor_rTensor_comm, ← hz]
    simp [← rTensor_comp_apply, hzero]
  rw [← L'.liftQ_mkQ π hL', rTensor_comp_apply, hy, map_zero]

/-- If {name}`LinearMap.lTensor` of $`f` and $`Q` is injective for every finitely presented module
$`Q` in the universe of {lean}`R`, then {lean}`f.lTensor P` is injective for every module {lean}`P`,
in any universe. An element of the kernel comes from a finitely generated submodule of {lean}`P`,
and its image already vanishes after enlarging that submodule to another finitely generated one. -/
theorem lTensor_injective_of_forall_finitePresentation {f : M →ₗ[R] N}
    (H : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
      Function.Injective (f.lTensor Q))
    (P : Type*) [AddCommGroup P] [Module R P] : Function.Injective (f.lTensor P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P₀, hP₀, x₀, rfl⟩ := TensorProduct.exists_of_fg x
  rw [lTensor_rTensor_comm] at hx
  obtain ⟨P₁, hP₀₁, hP₁, h⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hP₀ hx
  have : Module.Finite R P₁ := Module.Finite.iff_fg.mpr hP₁
  have hx₁ : (Submodule.inclusion hP₀₁).rTensor M x₀ = 0 :=
    lTensor_injective_of_finite H P₁ <| by rw [lTensor_rTensor_comm, h, map_zero]
  rw [← Submodule.subtype_comp_inclusion _ _ hP₀₁, rTensor_comp_apply, hx₁, map_zero]

/-- *Purity can be tested on finitely presented modules.* -/
theorem isPure_iff_forall_finitePresentation {f : M →ₗ[R] N} :
    f.IsPure ↔ ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
      Function.Injective (f.lTensor Q) :=
  ⟨fun hf Q _ _ _ ↦ hf Q, fun H P _ _ ↦ lTensor_injective_of_forall_finitePresentation H P⟩

namespace IsPure

variable {f : M →ₗ[R] N}

/-- A pure map stays injective after tensoring on the left with a module in any universe. -/
theorem lTensor_injective (hf : f.IsPure) (P : Type*) [AddCommGroup P] [Module R P] :
    Function.Injective (f.lTensor P) :=
  lTensor_injective_of_forall_finitePresentation (fun Q _ _ _ ↦ hf Q) P

/-- A pure map stays injective after tensoring on the right with a module in any universe. -/
theorem rTensor_injective (hf : f.IsPure) (P : Type*) [AddCommGroup P] [Module R P] :
    Function.Injective (f.rTensor P) :=
  (lTensor_inj_iff_rTensor_inj P f).mp (hf.lTensor_injective P)

/-- A pure map is injective. -/
theorem injective (hf : f.IsPure) : Function.Injective f := by
  intro a b h
  apply (TensorProduct.lid R M).symm.injective
  apply hf.lTensor_injective R
  simp [h]

end IsPure

variable (R M) in
/-- The identity map is pure. -/
@[simp]
theorem isPure_id : (LinearMap.id : M →ₗ[R] M).IsPure := fun P _ _ ↦ by
  rw [lTensor_id]
  exact Function.injective_id

/-- A linear equivalence is pure. -/
@[simp]
theorem _root_.LinearEquiv.isPure (e : M ≃ₗ[R] N) : e.toLinearMap.IsPure := fun P _ _ ↦ by
  rw [← LinearEquiv.coe_lTensor]
  exact (e.lTensor P).injective

/-- A linear map out of a trivial module is pure. -/
theorem isPure_of_subsingleton [Subsingleton M] (f : M →ₗ[R] N) : f.IsPure := fun _ _ _ ↦
  Function.injective_of_subsingleton _

variable {Q : Type*} [AddCommGroup Q] [Module R Q] {f : M →ₗ[R] N} {g : N →ₗ[R] Q}

/-- The composite of pure maps is pure. -/
theorem IsPure.comp (hg : g.IsPure) (hf : f.IsPure) : (g ∘ₗ f).IsPure := fun P _ _ ↦ by
  rw [lTensor_comp, coe_comp]
  exact (hg P).comp (hf P)

/-- If $`g \circ f` is pure, then {lean}`f` is pure. -/
theorem IsPure.of_comp (h : (g ∘ₗ f).IsPure) : f.IsPure := fun P _ _ ↦ by
  have := h P
  rw [lTensor_comp, coe_comp] at this
  exact this.of_comp

/-- *Split injections are pure*: a linear map with a linear left inverse is pure. -/
theorem isPure_of_comp_eq_id {g : N →ₗ[R] M} (h : g ∘ₗ f = LinearMap.id) : f.IsPure :=
  IsPure.of_comp (g := g) (h ▸ isPure_id R M)

/-- Tensoring a pure map on the left with a module gives a pure map. -/
theorem IsPure.lTensor (hf : f.IsPure) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    (f.lTensor Q).IsPure := fun P _ _ ↦ by
  -- `P ⊗ (Q ⊗ -)` is identified with `(P ⊗ Q) ⊗ -` by the associator.
  have : (f.lTensor Q).lTensor P =
      (TensorProduct.assoc R P Q N) ∘ₗ f.lTensor (P ⊗[R] Q) ∘ₗ
        (TensorProduct.assoc R P Q M).symm := by
    rw [lTensor_tensor]
    ext
    simp
  simp only [this, coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp,
    EquivLike.comp_injective]
  exact hf.lTensor_injective _

/-- Tensoring a pure map on the right with a module gives a pure map. -/
theorem IsPure.rTensor (hf : f.IsPure) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    (f.rTensor Q).IsPure := by
  rw [← comm_comp_lTensor_comp_comm_eq]
  exact ((TensorProduct.comm R Q N).isPure.comp (hf.lTensor Q)).comp
    (TensorProduct.comm R M Q).isPure

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A]

/-- *Purity is stable under base change*: if {lean}`f` is pure, then so is the {lean}`A`-linear map
$`A \otimes_{R} M \to A \otimes_{R} N`. -/
theorem IsPure.baseChange (hf : f.IsPure) : (f.baseChange A).IsPure := fun P _ _ ↦ by
  let _ : Module R P := Module.compHom P (algebraMap R A)
  have : IsScalarTower R A P := .of_algebraMap_smul fun _ _ ↦ rfl
  -- `P ⊗[A] (A ⊗[R] -)` is identified with `P ⊗[R] -` by `cancelBaseChange`.
  have key : (AlgebraTensorModule.cancelBaseChange R A A P N).toLinearMap ∘ₗ
      (f.baseChange A).lTensor P =
      AlgebraTensorModule.lTensor A P f ∘ₗ
        (AlgebraTensorModule.cancelBaseChange R A A P M).toLinearMap := by
    ext
    simp
  have h := LinearMap.congr_fun key
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, AlgebraTensorModule.coe_lTensor] at h
  intro x y hxy
  apply (AlgebraTensorModule.cancelBaseChange R A A P M).injective
  apply hf.lTensor_injective P
  rw [← h, ← h, hxy]

end BaseChange

section RestrictScalars

variable {S : Type*} [CommRing S] [Algebra R S] {M' N' : Type*} [AddCommGroup M'] [Module R M']
  [Module S M'] [IsScalarTower R S M'] [AddCommGroup N'] [Module R N'] [Module S N']
  [IsScalarTower R S N']

/-- *Purity is stable under restriction of scalars*: an {lean}`S`-linear map that is pure over
{lean}`S` is pure over {lean}`R`. -/
theorem IsPure.restrictScalars {f : M' →ₗ[S] N'} (hf : f.IsPure) :
    (f.restrictScalars R).IsPure := fun P _ _ ↦ by
  rw [lTensor_inj_iff_rTensor_inj]
  -- `- ⊗[S] (S ⊗[R] P)` is identified with `- ⊗[R] P` by `cancelBaseChange`.
  have key : ∀ x, (f.restrictScalars R).rTensor P
      (AlgebraTensorModule.cancelBaseChange R S S M' P x) =
      AlgebraTensorModule.cancelBaseChange R S S N' P (f.rTensor (S ⊗[R] P) x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m y =>
      induction y using TensorProduct.inductionOn with
      | tmul s p => simp
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | add x x' hx hx' => simp only [map_add, hx, hx']
  intro x y hxy
  apply (AlgebraTensorModule.cancelBaseChange R S S M' P).symm.injective
  apply hf.rTensor_injective (S ⊗[R] P)
  apply (AlgebraTensorModule.cancelBaseChange R S S N' P).injective
  rw [← key, ← key]
  simpa using hxy

end RestrictScalars

section Flat

variable {P : Type*} [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- *An injective map with flat cokernel is pure.* If $`0 \to M \to N \to P \to 0` is exact and
{lean}`P` is flat, then $`M \to N` is pure. -/
theorem isPure_of_exact_of_flat [Module.Flat R P] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) : f.IsPure := fun _ _ _ ↦
  lTensor_injective_of_exact_of_flat g hg f hf hfg _

/-- *The cokernel of a pure map into a flat module is flat.* If $`M \to N \to P \to 0` is exact,
$`M \to N` is pure and {lean}`N` is flat, then {lean}`P` is flat. -/
theorem IsPure.flat_of_exact [Module.Flat R N] (hf : f.IsPure) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : Module.Flat R P :=
  Module.Flat.of_exact_of_lTensor_quotient_injective f g hfg hg fun _ _ ↦
    hf.lTensor_injective _

/-- An injective map into a flat module is pure if and only if its cokernel is flat. -/
theorem isPure_iff_flat_of_exact [Module.Flat R N] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) : f.IsPure ↔ Module.Flat R P :=
  ⟨fun h ↦ h.flat_of_exact hfg hg, fun _ ↦ isPure_of_exact_of_flat hf hfg hg⟩

/-- *Flatness descends along pure maps.* If $`M \to N` is pure and {lean}`N` is flat, then {lean}`M`
is flat: for an ideal $`I`, the map $`M \otimes I \to M \otimes R` followed by the injection
$`M \otimes R \to N \otimes R` agrees with the injection
$`M \otimes I \to N \otimes I \to N \otimes R`. -/
theorem IsPure.flat_of_flat [Module.Flat R N] (hf : f.IsPure) : Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  refine Function.Injective.of_comp (f := f.rTensor R) ?_
  rw [← coe_comp, rTensor_comp_lTensor, ← lTensor_comp_rTensor, coe_comp]
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype).comp
    (hf.rTensor_injective I)

end Flat

end LinearMap

/-- A submodule of a flat module is pure, in the sense that its inclusion is a pure map, if and
only if the quotient is flat. -/
theorem Submodule.isPure_subtype_iff_flat {R N : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [Module.Flat R N] (M : Submodule R N) :
    M.subtype.IsPure ↔ Module.Flat R (N ⧸ M) :=
  LinearMap.isPure_iff_flat_of_exact M.injective_subtype (LinearMap.exact_subtype_mkQ M)
    M.mkQ_surjective

/-- An ideal {lean}`I` is pure in Mathlib's sense, that is $`R / I` is flat, if and only if the
inclusion $`I \to R` is a pure map. -/
theorem Ideal.pure_iff_isPure_subtype {R : Type*} [CommRing R] (I : Ideal R) :
    I.Pure ↔ (Submodule.subtype I).IsPure :=
  (Submodule.isPure_subtype_iff_flat I).symm

/-- For a pure ideal {lean}`I`, the map $`I \otimes_{R} M \to R \otimes_{R} M` is injective for
every module {lean}`M`: that is, $`\operatorname{Tor}_1(R / I, M) = 0`. -/
theorem Ideal.subtype_rTensor_injective_of_pure {R : Type*} [CommRing R] (I : Ideal R) [I.Pure]
    (M : Type*) [AddCommGroup M] [Module R M] : Function.Injective (I.subtype.rTensor M) :=
  ((Ideal.pure_iff_isPure_subtype I).1 inferInstance).rTensor_injective M
