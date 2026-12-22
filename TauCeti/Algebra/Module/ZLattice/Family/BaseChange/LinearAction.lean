/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Algebra.Module.ZLattice.Family.BaseChange.Basic
public import TauCeti.Algebra.Module.ZLattice.Family.LinearAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant base change of linear actions on families of tori

Let a monoid $`\Gamma` act on $`Y` and lift to the family of tori $`(Y \times E)/\Lambda` of a
period family $`P`, assigning to each point of $`Y` a $`\mathbb{Z}`-linear map from $`\Lambda` to
$`E` through an additive cocycle $`R : \Gamma \to Y \to (E \to_{+} E)` and a lattice
representation $`\rho : \operatorname{Representation}\ \mathbb{Z}\ \Gamma\ \Lambda`
({name}`TauCeti.torusFamilyLinearMulAction`). Given a monoid homomorphism $`\sigma` from
$`\Gamma'` to $`\Gamma`, an action of $`\Gamma'` on $`Z`, and a $`\sigma`-equivariant map
$`f : Z \to Y` ($`f (g \cdot z) = \sigma g \cdot f z`), pulling the cocycle back to
$`(g, z) \mapsto R(\sigma(g))(f(z))` and the representation back to $`\rho \circ \sigma` equips
the pulled-back period family $`P \circ f` with an equivariant linear action of $`\Gamma'`.

The canonical base-change map $`[z, v] \mapsto [f z, v]` ({name}`TauCeti.torusFamilyBaseChangeMap`)
is $`\sigma`-equivariant for these actions ({forward}`TauCeti.torusFamilyBaseChangeMap_linearSMul`),
packaged as {forward}`TauCeti.torusFamilyLinearBaseChangeHom`. This construction is functorial in
$`(\sigma, f)` and, for groups $`\Gamma` and $`\Gamma'`, induces a map of second quotients
$`((Z \times E)/\Lambda)/\Gamma' \to ((Y \times E)/\Lambda)/\Gamma` lying over
$`Z/\Gamma' \to Y/\Gamma`
({forward}`TauCeti.orbitRelQuotientMap_torusFamilyLinearProjection_comp_baseChange`).

## Main definitions

* {forward}`TauCeti.torusFamilyLinearBaseChangeHom`: the $`\sigma`-equivariant base-change map
  from $`(Z \times E)/\Lambda` to $`(Y \times E)/\Lambda` for linear actions on families of tori.

## Main results

* {forward}`TauCeti.linearCocycle_baseChange_one`, {forward}`TauCeti.linearCocycle_baseChange_mul`,
  {forward}`TauCeti.period_baseChange_equivariant`: the pulled-back cocycle and representation
  satisfy the cocycle and period-equivariance laws on $`Z`.
* {forward}`TauCeti.torusFamilyBaseChangeMap_linearSMul`:
  $`\operatorname{torusFamilyBaseChangeMap}(P, f)` is $`\sigma`-equivariant.
* {forward}`TauCeti.torusFamilyLinearBaseChangeHom_id`,
  {forward}`TauCeti.torusFamilyLinearBaseChangeHom_comp`: functoriality of equivariant base change.
* {forward}`TauCeti.continuousConstSMul_torusFamilyBaseChangeLinearMulAction`: continuity of the
  pulled-back linear action on $`(Z \times E)/\Lambda`.
* {forward}`TauCeti.orbitRelQuotientMap_torusFamilyLinearProjection_comp_baseChange`: the descended
  map of second quotients commutes with the descended family projections.

## References

* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 8 (families of
  complex tori given by period matrices, and the actions of discrete groups on them).
-/

public section

open Function

namespace TauCeti

variable {Y Z W Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E]

section Monoid

variable {Γ Γ' Γ'' : Type*} [Monoid Γ] [Monoid Γ'] [Monoid Γ'']

/-- Pulling a linear cocycle {lean}`R` back along a monoid homomorphism {lean}`σ : Γ' →* Γ` and a
map $`f : Z \to Y` preserves the identity cocycle law. -/
theorem linearCocycle_baseChange_one (R : Γ → Y → E →+ E)
    (hone : ∀ (y : Y) (v : E), R 1 y v = v) (σ : Γ' →* Γ) (f : Z → Y)
    (z : Z) (v : E) : R (σ 1) (f z) v = v := by
  rw [map_one, hone]

variable [MulAction Γ Y] [MulAction Γ' Z] [MulAction Γ'' W]

/-- Pulling a linear cocycle {lean}`R` back along {lean}`σ : Γ' →* Γ` and a {lean}`σ`-equivariant
map $`f : Z \to Y` preserves the multiplication cocycle law. -/
theorem linearCocycle_baseChange_mul (R : Γ → Y → E →+ E)
    (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
    (σ : Γ' →* Γ) {f : Z → Y} (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z)
    (g h : Γ') (z : Z) (v : E) :
    R (σ (g * h)) (f z) v = R (σ g) (f (h • z)) (R (σ h) (f z) v) := by
  rw [map_mul, hmul, hf]

/-- Pulling an equivariant period family {lean}`P` back along {lean}`σ : Γ' →* Γ` and a
{lean}`σ`-equivariant map $`f : Z \to Y` gives an equivariant period family $`P \circ f` for
{lean}`ρ.comp σ` and {lean}`fun (g : Γ') (z : Z) => R (σ g) (f z)`.
-/
theorem period_baseChange_equivariant (R : Γ → Y → E →+ E) (P : Y → Λ →ₗ[ℤ] E)
    (ρ : Representation ℤ Γ Λ)
    (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
    (σ : Γ' →* Γ) {f : Z → Y} (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z)
    (g : Γ') (z : Z) (l : Λ) :
    (P ∘ f) (g • z) ((ρ.comp σ) g l) = R (σ g) (f z) ((P ∘ f) z l) := by
  simp only [comp_apply, MonoidHom.comp_apply, hf, hP]

variable (R : Γ → Y → E →+ E)
  (hone : ∀ (y : Y) (v : E), R 1 y v = v)
  (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))

/-- On the covering product spaces, {lean}`Prod.map f id : Z × E → Y × E` is {lean}`σ`-equivariant
for the lifted linear cocycle actions. -/
theorem linearCocycleMulAction_prodMap_smul (σ : Γ' →* Γ) {f : Z → Y}
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) (g : Γ') (p : Z × E) :
    letI := linearCocycleMulAction R hone hmul
    letI := linearCocycleMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf)
    Prod.map f id (g • p) = σ g • Prod.map f id p := by
  simp [hf]

variable (P : Y → Λ →ₗ[ℤ] E) (ρ : Representation ℤ Γ Λ)
  (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))

/-- *Equivariance of base change for linear actions.* For a {lean}`σ`-equivariant map
$`f : Z \to Y`, {lean}`torusFamilyBaseChangeMap P f` intertwines the pulled-back linear action of
{lean}`Γ'` on $`(Z \times E)/\Lambda` with the linear action of {lean}`Γ` on
$`(Y \times E)/\Lambda`. -/
@[simp] theorem torusFamilyBaseChangeMap_linearSMul (σ : Γ' →* Γ) {f : Z → Y}
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) (g : Γ')
    (x : letI := periodAddAction (P ∘ f); AddAction.orbitRel.Quotient Λ (Z × E)) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    torusFamilyBaseChangeMap P f (g • x) = σ g • torusFamilyBaseChangeMap P f x := by
  let _ := periodAddAction P
  let _ := torusFamilyLinearMulAction R hone hmul P ρ hP
  induction x using Quotient.ind with | _ p => cases p; simp [hf]

/-- The {lean}`σ`-equivariant base-change map from $`(Z \times E)/\Lambda` to
$`(Y \times E)/\Lambda` between families of tori carrying linear actions. -/
def torusFamilyLinearBaseChangeHom (σ : Γ' →* Γ) (f : Z → Y)
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    AddAction.orbitRel.Quotient Λ (Z × E) →ₑ[σ] AddAction.orbitRel.Quotient Λ (Y × E) :=
  letI := periodAddAction P
  letI := periodAddAction (P ∘ f)
  letI := torusFamilyLinearMulAction R hone hmul P ρ hP
  letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
    (linearCocycle_baseChange_one R hone σ f)
    (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
    (period_baseChange_equivariant R P ρ hP σ hf)
  { toFun := torusFamilyBaseChangeMap P f
    map_smul' := torusFamilyBaseChangeMap_linearSMul R hone hmul P ρ hP σ hf }

/-- The underlying function of {name}`torusFamilyLinearBaseChangeHom` is
{name}`torusFamilyBaseChangeMap`. -/
@[simp] theorem coe_torusFamilyLinearBaseChangeHom (σ : Γ' →* Γ) (f : Z → Y)
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    ⇑(torusFamilyLinearBaseChangeHom R hone hmul P ρ hP σ f hf) =
      torusFamilyBaseChangeMap P f := (rfl)

/-- Applying {name}`torusFamilyLinearBaseChangeHom` applies {name}`torusFamilyBaseChangeMap`. -/
@[simp] theorem torusFamilyLinearBaseChangeHom_apply (σ : Γ' →* Γ) (f : Z → Y)
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z)
    (x : letI := periodAddAction (P ∘ f); AddAction.orbitRel.Quotient Λ (Z × E)) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    torusFamilyLinearBaseChangeHom R hone hmul P ρ hP σ f hf x =
      torusFamilyBaseChangeMap P f x := (rfl)

/-- Equivariant base change along the identity homomorphism and the identity map is the identity
{name}`MulActionHom`. -/
@[simp] theorem torusFamilyLinearBaseChangeHom_id :
    letI := periodAddAction P
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    (torusFamilyLinearBaseChangeHom R hone hmul P ρ hP (MonoidHom.id Γ) id
      fun _ _ ↦ rfl).ofEq MonoidHom.coe_id = MulActionHom.id Γ :=
  letI := periodAddAction P
  letI := torusFamilyLinearMulAction R hone hmul P ρ hP
  MulActionHom.ext fun x ↦ torusFamilyBaseChangeMap_id P x

/-- Equivariant linear base-change homomorphisms compose in the same order as the base maps and
monoid homomorphisms. -/
theorem torusFamilyLinearBaseChangeHom_comp (σ : Γ' →* Γ) (τ : Γ'' →* Γ') (f : Z → Y)
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) (f' : W → Z)
    (hf' : ∀ (g : Γ'') (w : W), f' (g • w) = τ g • f' w) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := periodAddAction (P ∘ (f ∘ f'))
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    letI := torusFamilyLinearMulAction (fun g w ↦ R ((σ.comp τ) g) ((f ∘ f') w))
      (linearCocycle_baseChange_one R hone (σ.comp τ) (f ∘ f'))
      (linearCocycle_baseChange_mul R hmul (σ.comp τ)
        fun g w ↦ by simp only [comp_apply, MonoidHom.comp_apply, hf', hf])
      (P ∘ (f ∘ f')) (ρ.comp (σ.comp τ))
      (period_baseChange_equivariant R P ρ hP (σ.comp τ)
        fun g w ↦ by simp only [comp_apply, MonoidHom.comp_apply, hf', hf])
    letI : CompTriple ⇑τ ⇑σ ⇑(σ.comp τ) := ⟨rfl⟩
    (torusFamilyLinearBaseChangeHom R hone hmul P ρ hP σ f hf).comp
      (torusFamilyLinearBaseChangeHom (fun g z ↦ R (σ g) (f z))
        (linearCocycle_baseChange_one R hone σ f)
        (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
        (period_baseChange_equivariant R P ρ hP σ hf) τ f' hf') =
      torusFamilyLinearBaseChangeHom R hone hmul P ρ hP (σ.comp τ) (f ∘ f')
        (fun g w ↦ by simp only [comp_apply, MonoidHom.comp_apply, hf', hf]) :=
  letI := periodAddAction P
  letI := periodAddAction (P ∘ f)
  letI := periodAddAction (P ∘ (f ∘ f'))
  letI := torusFamilyLinearMulAction R hone hmul P ρ hP
  letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z)) _ _ (P ∘ f) (ρ.comp σ) _
  letI := torusFamilyLinearMulAction (fun g w ↦ R ((σ.comp τ) g) ((f ∘ f') w)) _ _
    (P ∘ (f ∘ f')) (ρ.comp (σ.comp τ)) _
  letI : CompTriple ⇑τ ⇑σ ⇑(σ.comp τ) := ⟨rfl⟩
  MulActionHom.ext fun x ↦ torusFamilyBaseChangeMap_comp P f f' x

omit [Monoid Γ''] [MulAction Γ'' W] in
/-- If {lean}`Γ'` acts continuously on {lean}`Z`, $`f : Z \to Y` is continuous and
{lean}`σ`-equivariant, and each linear evaluation $`(y, v) \mapsto R g y v` is continuous, then the
pulled-back linear action of {lean}`Γ'` on $`(Z \times E)/\Lambda` acts by continuous maps. -/
theorem continuousConstSMul_torusFamilyBaseChangeLinearMulAction
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace E] [ContinuousConstSMul Γ' Z]
    (σ : Γ' →* Γ) {f : Z → Y} (hf_cont : Continuous f)
    (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z)
    (hR : ∀ g : Γ, Continuous fun p : Y × E ↦ R g p.1 p.2) :
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    ContinuousConstSMul Γ' (AddAction.orbitRel.Quotient Λ (Z × E)) :=
  continuousConstSMul_torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
    (linearCocycle_baseChange_one R hone σ f)
    (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
    (period_baseChange_equivariant R P ρ hP σ hf)
    fun g ↦ (hR (σ g)).comp (hf_cont.prodMap continuous_id)

end Monoid

section Group

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Z]
  (R : Γ → Y → E →+ E)
  (hone : ∀ (y : Y) (v : E), R 1 y v = v)
  (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
  (P : Y → Λ →ₗ[ℤ] E) (ρ : Representation ℤ Γ Λ)
  (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))

/-- *Naturality of the descended projection for linear actions.* For group actions and a
{lean}`σ`-equivariant base map $`f : Z \to Y`, the map of second quotients
$`((Z \times E)/\Lambda)/\Gamma' \to ((Y \times E)/\Lambda)/\Gamma` induced by
{name}`torusFamilyLinearBaseChangeHom` forms a commutative square with the descended family
projections to $`Z/\Gamma'` and $`Y/\Gamma`. -/
theorem orbitRelQuotientMap_torusFamilyLinearProjection_comp_baseChange
    (σ : Γ' →* Γ) (f : Z → Y) (hf : ∀ (g : Γ') (z : Z), f (g • z) = σ g • f z) :
    letI := periodAddAction P
    letI := periodAddAction (P ∘ f)
    letI := torusFamilyLinearMulAction R hone hmul P ρ hP
    letI := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
      (linearCocycle_baseChange_one R hone σ f)
      (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
      (period_baseChange_equivariant R P ρ hP σ hf)
    MulActionHom.orbitRelQuotientMap
        (⟨torusFamilyProjection P, torusFamilyProjection_smul R hone hmul P ρ hP⟩ :
          AddAction.orbitRel.Quotient Λ (Y × E) →[Γ] Y) ∘
      MulActionHom.orbitRelQuotientMap
        (torusFamilyLinearBaseChangeHom R hone hmul P ρ hP σ f hf) =
      MulActionHom.orbitRelQuotientMap (σ := σ) ⟨f, hf⟩ ∘
        MulActionHom.orbitRelQuotientMap
          (⟨torusFamilyProjection (P ∘ f),
            torusFamilyProjection_smul (fun g z ↦ R (σ g) (f z))
              (linearCocycle_baseChange_one R hone σ f)
              (linearCocycle_baseChange_mul R hmul σ hf) (P ∘ f) (ρ.comp σ)
              (period_baseChange_equivariant R P ρ hP σ hf)⟩ :
            AddAction.orbitRel.Quotient Λ (Z × E) →[Γ'] Z) := by
  let _ := periodAddAction P
  let _ := periodAddAction (P ∘ f)
  let _ := torusFamilyLinearMulAction R hone hmul P ρ hP
  let _ := torusFamilyLinearMulAction (fun g z ↦ R (σ g) (f z))
    (linearCocycle_baseChange_one R hone σ f) (linearCocycle_baseChange_mul R hmul σ hf)
    (P ∘ f) (ρ.comp σ) (period_baseChange_equivariant R P ρ hP σ hf)
  funext q
  induction q using Quotient.ind with | _ x =>
    simp only [comp_apply, MulActionHom.orbitRelQuotientMap_mk,
      torusFamilyLinearBaseChangeHom_apply]
    exact congrArg (Quotient.mk _) (torusFamilyProjection_baseChangeMap P f x)

end Group

end TauCeti
