/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Complex
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of ordinary differential forms

For an $`A`-algebra homomorphism
{forward_lean}`∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] (f : B →ₐ[A] C), f = f`,
this file constructs the pullback of differential forms $`f^* : \Omega^n_{B/A} \to \Omega^n_{C/A}`,
where $`\Omega^n = \bigwedge^n_B \Omega_{B/A}`. It is $`f`-semilinear and $`A`-linear, and it sends
the elementary form $`c \cdot dv_0 \land \cdots \land dv_{n-1}` to
$`f c \cdot d(f v_0) \land \cdots \land d(f v_{n-1})`. In degree zero it is $`f`, and in degree one
it is the semilinear map of Kähler differentials {name}`KaehlerDifferential.mapSemilinear` applied
to $`f`.

Pullback commutes with the de Rham differential {name}`TauCeti.DeRham.d`, preserves the wedge
product of the graded exterior algebra, and is functorial. Hence it assembles into a morphism of
ordinary de Rham complexes {forward}`TauCeti.DeRham.complexMap` applied to $`f`, from
$`\operatorname{complex}(A, B)` to $`\operatorname{complex}(A, C)`, functorial in $`f`.

## Main definitions

* {forward}`TauCeti.DeRham.pullback` applied to $`f` and $`n`: the $`f`-semilinear pullback
  $`\Omega^n_{B/A} \to \Omega^n_{C/A}`.
* {forward}`TauCeti.DeRham.pullbackLinear` applied to $`f` and $`n`: the pullback as an $`A`-linear
  map.
* {forward}`TauCeti.DeRham.pullbackTowerLinear`: linear pullback over the source algebra in a scalar
  tower.
* {forward}`TauCeti.DeRham.complexMap` applied to $`f`: the induced morphism of de Rham complexes.

## Main results

* {forward}`TauCeti.DeRham.pullback_elementary`: the value of the pullback on elementary forms.
* {forward}`TauCeti.DeRham.pullback_unique`: an $`A`-linear map with this value on elementary forms
  is the pullback.
* {forward}`TauCeti.DeRham.zeroEquiv_pullback`, {forward}`TauCeti.DeRham.oneEquiv_pullback`: in
  degrees zero and one the pullback is $`f` and {name}`KaehlerDifferential.mapSemilinear` applied to
  $`f`.
* {forward}`TauCeti.DeRham.pullback_dlogForm`: pullback sends $`du / u` to $`d(f(u)) / f(u)`.
* {forward}`TauCeti.DeRham.pullback_d`: pullback commutes with the de Rham differential.
* {forward}`TauCeti.DeRham.pullback_toAlgHom_smul`: pullback along a scalar-tower map is
  $`B`-linear.
* {forward}`TauCeti.DeRham.pullback_wedge`, {forward}`TauCeti.DeRham.pullback_wedgeLeft`: pullback
  preserves wedge products and left wedging with a $`1`-form.
* {forward}`TauCeti.DeRham.pullback_id`, {forward}`TauCeti.DeRham.pullback_comp`,
  {forward}`TauCeti.DeRham.pullbackLinear_comp`: functoriality of pullback.
* {forward}`TauCeti.DeRham.complexMap_id`, {forward}`TauCeti.DeRham.complexMap_comp`: functoriality
  of the morphism of de Rham complexes.

## Implementation notes

The pullback is the restriction to $`\bigwedge^n_B \Omega_{B/A}` of the morphism of de Rham
differential graded algebras {name}`TauCeti.KaehlerDeRham.map` applied to $`f` on the whole exterior
algebra. That map is an algebra homomorphism preserving the grading, which gives semilinearity,
compatibility with wedge products and functoriality. Compatibility with {name}`TauCeti.DeRham.d` is
checked on elementary forms, which span the forms over $`A`.

The semilinearity homomorphism of {forward}`TauCeti.DeRham.pullback` applied to $`f` and $`n` is the
coercion of $`f` to a ring homomorphism from $`B` to $`C`, the simp-normal form of
{name}`AlgHom.toRingHom` of $`f`, so that its simp lemmas still apply once {tactic}`simp` has
normalised the type of the map. For the same reason functoriality cannot be stated as a composite
of semilinear maps: Mathlib's {name}`RingHomCompTriple` instance for algebra homomorphisms is
phrased with {name}`AlgHom.toRingHom`. It is stated instead for the underlying functions
({forward (full := TauCeti.DeRham.pullback_comp)}`pullback_comp`) and for the $`A`-linear pullbacks
({forward (full := TauCeti.DeRham.pullbackLinear_comp)}`pullbackLinear_comp`).

## References

* The Stacks Project, Section 10.132 (Tag 0FKF), the functoriality of the de Rham complex.
-/

universe u

namespace TauCeti.DeRham

open CategoryTheory _root_.KaehlerDifferential _root_.exteriorPower

section Pullback

variable {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
  [Algebra A B] [Algebra A C] [Algebra A E]

public section

/-- *Pullback of differential forms* along an {lean}`A`-algebra homomorphism {lean}`f : B →ₐ[A] C`:
the {lean}`f`-semilinear map $`\Omega^n_{B/A} \to \Omega^n_{C/A}` sending
$`c \cdot dv_0 \land \cdots \land dv_{n-1}` to $`f c \cdot d(f v_0) \land \cdots \land d(f v_{n-1})`
({forward}`pullback_elementary`). It is also {lean}`A`-linear ({forward}`pullback_base_smul`). -/
noncomputable def pullback (f : B →ₐ[A] C) (n : ℕ) :
    Forms A B n →ₛₗ[(f : B →+* C)] Forms A C n where
  toFun ω := ⟨KaehlerDeRham.map f ω.val,
    ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mp <|
      GradedFunLike.map_mem (KaehlerDeRham.map f)
        (ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mpr ω.property)⟩
  map_add' ω η := Subtype.ext (map_add (KaehlerDeRham.map f) ω.val η.val)
  map_smul' b ω := Subtype.ext (KaehlerDeRham.map_smul f b ω.val)

variable (f : B →ₐ[A] C) {n : ℕ}

/-- In the exterior algebra, the pullback of a form is its image under the morphism of de Rham
algebras {lean}`TauCeti.KaehlerDeRham.map f`. -/
@[simp]
theorem coe_pullback (ω : Forms A B n) :
    (pullback f n ω : ExteriorAlgebra C Ω[C⁄A]) = KaehlerDeRham.map f ω :=
  (rfl)

/-- Pullback is {lean}`A`-linear: $`f^* (a \cdot \omega) = a \cdot f^* \omega` for $`a : A`. -/
@[simp]
theorem pullback_base_smul (a : A) (ω : Forms A B n) :
    pullback f n (a • ω) = a • pullback f n ω := by
  rw [← algebraMap_smul B a ω, map_smulₛₗ, RingHom.coe_coe, AlgHom.commutes, algebraMap_smul]

/-- Pullback along a scalar-tower homomorphism {lean}`IsScalarTower.toAlgHom A B C` is
{lean}`B`-linear. -/
theorem pullback_toAlgHom_smul [Algebra B C] [IsScalarTower A B C] (b : B) (ω : Forms A B n) :
    pullback (IsScalarTower.toAlgHom A B C) n (b • ω) =
      b • pullback (IsScalarTower.toAlgHom A B C) n ω := by
  rw [map_smulₛₗ, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
    ← IsScalarTower.algebraMap_smul (R := B) (A := C)]

/-- Pullback along a scalar-tower homomorphism, as a linear map over the source algebra. -/
noncomputable def pullbackTowerLinear (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (n : ℕ) : Forms A B n →ₗ[B] Forms A C n where
  toFun := pullback (IsScalarTower.toAlgHom A B C) n
  map_add' := map_add _
  map_smul' b ω := pullback_toAlgHom_smul b ω

/-- The linear pullback in a scalar tower agrees with ordinary pullback pointwise. -/
@[simp]
theorem pullbackTowerLinear_apply [Algebra B C] [IsScalarTower A B C] (ω : Forms A B n) :
    pullbackTowerLinear A B C n ω = pullback (IsScalarTower.toAlgHom A B C) n ω := (rfl)

/-- Pullback of a wedge product of $`1`-forms: $`f^* (\omega_0 \land \cdots \land \omega_{n-1})` is
the wedge product of the images of the $`\omega_i` under
{lean}`KaehlerDifferential.mapSemilinear f`. -/
@[simp]
theorem pullback_ιMulti (v : Fin n → Ω[B⁄A]) :
    pullback f n (ιMulti B n v) = ιMulti C n (mapSemilinear f ∘ v) := by
  ext
  simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, Function.comp_def]

/-- *Pullback of elementary forms*:
$`f^* (c \cdot dv_0 \land \cdots \land dv_{n-1}) = f c \cdot d(f v_0) \land \cdots \land d(f v_{n-1})`.
-/
@[simp]
theorem pullback_elementary (c : B) (v : Fin n → B) :
    pullback f n (elementary A c v) = elementary A (f c) (f ∘ v) := by
  simp only [elementary_def, map_smulₛₗ, RingHom.coe_coe, pullback_ιMulti, Function.comp_def,
    mapSemilinear_D]

/-- Pullback as an {lean}`A`-linear map from $`\Omega^n_{B/A}` to $`\Omega^n_{C/A}`, the form in
which it enters the de Rham complexes ({forward}`complexMap_f_hom`). -/
noncomputable def pullbackLinear (n : ℕ) : Forms A B n →ₗ[A] Forms A C n where
  toFun := pullback f n
  map_add' := map_add (pullback f n)
  map_smul' := pullback_base_smul f

/-- The {lean}`A`-linear pullback agrees with {lean}`pullback f n` pointwise. -/
@[simp]
theorem pullbackLinear_apply (ω : Forms A B n) : pullbackLinear f n ω = pullback f n ω :=
  (rfl)

/-- *Uniqueness of pullback.* An {lean}`A`-linear map $`\Omega^n_{B/A} \to \Omega^n_{C/A}` sending
every elementary form $`c \cdot dv_0 \land \cdots \land dv_{n-1}` to
$`f c \cdot d(f v_0) \land \cdots \land d(f v_{n-1})` is the pullback along {lean}`f`. -/
theorem pullback_unique (g : Forms A B n →ₗ[A] Forms A C n)
    (hg : ∀ (c : B) (v : Fin n → B), g (elementary A c v) = elementary A (f c) (f ∘ v)) :
    ⇑g = pullback f n := by
  have h : g = pullbackLinear f n :=
    forms_hom_ext fun c v => by rw [hg, pullbackLinear_apply, pullback_elementary]
  exact funext fun ω => (LinearMap.congr_fun h ω).trans (pullbackLinear_apply f ω)

/-- In degree zero, pullback is {lean}`f`: under $`\Omega^0_{B/A} \simeq B` and
$`\Omega^0_{C/A} \simeq C`, it sends $`b` to $`f(b)`. -/
@[simp]
theorem zeroEquiv_pullback (ω : Forms A B 0) :
    zeroEquiv C Ω[C⁄A] (pullback f 0 ω) = f (zeroEquiv B Ω[B⁄A] ω) := by
  obtain ⟨b, rfl⟩ : ∃ b : B, b • ιMulti B 0 ![] = ω :=
    ⟨zeroEquiv B Ω[B⁄A] ω, (zeroEquiv B Ω[B⁄A]).injective <| by simp⟩
  simp

/-- In degree one, pullback is {lean}`KaehlerDifferential.mapSemilinear f` under
$`\Omega^1 \simeq \Omega_{B/A}` and $`\Omega^1 \simeq \Omega_{C/A}`. -/
@[simp]
theorem oneEquiv_pullback (ω : Forms A B 1) :
    oneEquiv C Ω[C⁄A] (pullback f 1 ω) = mapSemilinear f (oneEquiv B Ω[B⁄A] ω) := by
  obtain ⟨θ, rfl⟩ : ∃ θ : Ω[B⁄A], ιMulti B 1 (fun _ => θ) = ω :=
    ⟨oneEquiv B Ω[B⁄A] ω, (oneEquiv B Ω[B⁄A]).injective <| by simp⟩
  simp

/-- Pulling back the logarithmic differential of a unit gives that of its image. -/
@[simp]
theorem pullback_dlogForm (u : Bˣ) :
    pullback f 1 (dlogForm A B u) = dlogForm A C (Units.map f.toMonoidHom u) := by
  apply (oneEquiv C Ω[C⁄A]).injective
  rw [oneEquiv_pullback, oneEquiv_dlogForm, Derivation.logDeriv_apply, map_smulₛₗ, mapSemilinear_D]
  simp

/-- *Pullback commutes with the de Rham differential*: $`f^* (d \omega) = d (f^* \omega)`. -/
@[simp]
theorem pullback_d (ω : Forms A B n) :
    pullback f (n + 1) (d A B n ω) = d A C n (pullback f n ω) := by
  have h : pullbackLinear f (n + 1) ∘ₗ d A B n = d A C n ∘ₗ pullbackLinear f n :=
    forms_hom_ext fun c v => by
      simp only [LinearMap.comp_apply, pullbackLinear_apply, d_elementary, pullback_ιMulti,
        pullback_elementary, Fin.comp_cons]
      simp only [Function.comp_def, mapSemilinear_D]
  exact LinearMap.congr_fun h ω

/-- *Pullback preserves wedge products*: $`f^* (\alpha \land \beta) = f^* \alpha \land f^* \beta`,
for the graded multiplication of the exterior algebra. -/
@[simp]
theorem pullback_wedge {m : ℕ} (α : Forms A B m) (β : Forms A B n) :
    pullback f (m + n) (GradedMonoid.GMul.mul (A := fun i => Forms A B i) α β) =
      GradedMonoid.GMul.mul (A := fun i => Forms A C i) (pullback f m α) (pullback f n β) :=
  Subtype.ext (map_mul (KaehlerDeRham.map f) α.val β.val)

/-- Pullback commutes with left wedging by a Kähler differential. -/
@[simp]
theorem pullback_wedgeLeft (θ : Ω[B⁄A]) (ω : Forms A B n) :
    pullback f (n + 1) (TauCeti.ExteriorAlgebra.wedgeLeft θ n ω) =
      TauCeti.ExteriorAlgebra.wedgeLeft (mapSemilinear f θ) n (pullback f n ω) := by
  apply Subtype.ext
  simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, TauCeti.KaehlerDeRham.map_ι]

/-- Pullback along the identity fixes every form. -/
@[simp]
theorem pullback_id_apply (ω : Forms A B n) : pullback (AlgHom.id A B) n ω = ω :=
  Subtype.ext <| (coe_pullback _ ω).trans <| by simp

/-- Pullback along the identity is the identity. -/
theorem pullback_id : (pullback (AlgHom.id A B) n : Forms A B n →ₗ[B] Forms A B n) =
    LinearMap.id :=
  LinearMap.ext pullback_id_apply

/-- *Functoriality of pullback*: pullback along $`g \circ f` is pullback along {lean}`f`, then along
{lean}`g`.
-/
@[simp]
theorem pullback_comp_apply (g : C →ₐ[A] E) (ω : Forms A B n) :
    pullback (g.comp f) n ω = pullback g n (pullback f n ω) :=
  Subtype.ext <| (coe_pullback _ ω).trans <| by simp

/-- *Functoriality of pullback*: as functions, pullback along $`g \circ f` is $`g^* \circ f^*`. -/
theorem pullback_comp (g : C →ₐ[A] E) :
    ⇑(pullback (g.comp f) n) = pullback g n ∘ pullback f n :=
  funext (pullback_comp_apply f g)

/-- *Functoriality of the {lean}`A`-linear pullback*: pullback along $`g \circ f` is the composite
of the {lean}`A`-linear pullbacks along {lean}`f` and {lean}`g`. -/
theorem pullbackLinear_comp (g : C →ₐ[A] E) :
    pullbackLinear (g.comp f) n = pullbackLinear g n ∘ₗ pullbackLinear f n :=
  LinearMap.ext (pullback_comp_apply f g)

end

section TowerSquare

public section

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T]

/-- Scalar transport of a pullback equality across a commutative square of {lean}`A`-algebras. -/
theorem pullback_smul_of_comm {R' T' : Type*} [CommRing R'] [CommRing T']
    [Algebra A R'] [Algebra A T'] [Algebra R' T'] [IsScalarTower A R' T']
    (g : R →ₐ[A] R') (gT : T →ₐ[A] T')
    (hcomm : gT.comp (IsScalarTower.toAlgHom A R T) = (IsScalarTower.toAlgHom A R' T').comp g)
    {f : R} (c : R') {m : ℕ} (α : Forms A T m) (ω : Forms A R m)
    (hω : pullback (IsScalarTower.toAlgHom A R T) m ω = f • α) :
    pullback (IsScalarTower.toAlgHom A R' T') m (c • pullback g m ω) =
      (g f * c) • pullback gT m α := by
  have hgf : gT (algebraMap R T f) = algebraMap R' T' (g f) := AlgHom.congr_fun hcomm f
  rw [pullback_toAlgHom_smul, ← pullback_comp_apply, ← hcomm, pullback_comp_apply, hω,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smulₛₗ, RingHom.coe_coe, hgf,
    IsScalarTower.algebraMap_smul (R := R') (A := T'), smul_smul, mul_comm c (g f)]

end

end TowerSquare

end Pullback

section ComplexMap

variable {A B C E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
  [Algebra A B] [Algebra A C] [Algebra A E]

public section

/-- *The morphism of ordinary de Rham complexes*
$`\Omega^\bullet_{B/A} \longrightarrow \Omega^\bullet_{C/A}` induced by an {lean}`A`-algebra
homomorphism {lean}`f : B →ₐ[A] C`; its degree-$`n` component is {forward}`TauCeti.DeRham.pullback`
applied to $`f` and $`n` ({forward}`complexMap_f_apply`). -/
noncomputable def complexMap (f : B →ₐ[A] C) : complex A B ⟶ complex A C :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (pullbackLinear f n)) fun n => by
    rw [complex_d, complex_d]
    ext ω
    -- The composites typecheck only because `(complex A B).X n` unfolds to
    -- `ModuleCat.of A (Forms A B n)` (`complex_X`, by `rfl`), so `ModuleCat.hom_comp` and
    -- `ModuleCat.hom_ofHom` cannot rewrite them; pointwise they are the two sides of `pullback_d`.
    exact pullback_d f ω

/-- The degree-{lean}`n` component of {lean}`complexMap f` is {lean}`pullback f n`. The form
{lean}`ω` is typed in {lean}`(complex A B).X n`, as produced by {tactic}`ext`, so that this lemma
rewrites there; that type is {lean}`Forms A B n` by {name}`complex_X`. -/
@[simp]
theorem complexMap_f_apply (f : B →ₐ[A] C) (n : ℕ) (ω : (complex A B).X n) :
    ((complexMap f).f n).hom ω = pullback f n ω :=
  (rfl)

/-- The degree-{lean}`n` component of {lean}`complexMap f` is the {lean}`A`-linear pullback
{lean}`pullbackLinear f n`. -/
theorem complexMap_f_hom (f : B →ₐ[A] C) (n : ℕ) :
    ((complexMap f).f n).hom = pullbackLinear f n :=
  (rfl)

/-- The identity of {lean}`B` induces the identity of its de Rham complex. -/
@[simp]
theorem complexMap_id : complexMap (AlgHom.id A B) = 𝟙 (complex A B) := by
  ext n ω
  simp only [HomologicalComplex.id_f, ModuleCat.id_apply, complexMap_f_apply]
  -- `ω : (complex A B).X n` is `Forms A B n` only by `complex_X`, which `simp` cannot see through
  -- when matching `pullback_id_apply`; the two types agree definitionally.
  exact pullback_id_apply ω

/-- {name}`complexMap` is functorial: $`g \circ f` induces the composite of the morphisms of de Rham
complexes. -/
@[simp]
theorem complexMap_comp (f : B →ₐ[A] C) (g : C →ₐ[A] E) :
    complexMap (g.comp f) = complexMap f ≫ complexMap g := by
  ext n ω
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, complexMap_f_apply]
  -- As in `complexMap_id`, `pullback_comp_apply` matches `ω` only up to `complex_X`,
  -- definitionally.
  exact pullback_comp_apply f g ω

end

end ComplexMap

end TauCeti.DeRham
