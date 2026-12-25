/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary
import TauCeti.RepresentationTheory.Stabilizer
-- `OnePoint.mapGL_neg_one_smul` proves `coe_diamondBSymb_neg_one`.
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Diamond operators on modular symbols

Let $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` act on an $`R`-module $`V` through a
representation $`\rho`. The group $`\Gamma` acts on the additive maps $`\varphi : \Delta_0 \to V` on
the degree-zero divisors on the cusps by
$`(\gamma \cdot \varphi)(D) = \rho(\gamma) \varphi(\gamma^{-1} D)`, and on the functions
$`\psi : \mathbb{P}^1(\mathbb{Q}) \to V` on the cusps by
$`(\gamma \cdot \psi)(c) = \rho(\gamma) \psi(\gamma^{-1} c)`. The modular symbols
$`\operatorname{Symb}_\Gamma(V)` and the boundary symbols $`\operatorname{BSymb}_\Gamma(V)` are
exactly the fixed points of these actions, and restriction to $`\Delta_0` intertwines them. In the
right-action notation of Pollack–Stevens, $`\gamma^{-1} \cdot \varphi` is the slash
$`\varphi \mid \gamma`, with $`(\varphi \mid \gamma)(D) = \varphi(\gamma D) \mid \gamma`.

If $`\Gamma` normalises a subgroup $`\Gamma' \le \Gamma`, these actions preserve the symbols for
$`\Gamma'` (with the restriction of $`\rho` to $`\Gamma'`), on which $`\Gamma'` acts trivially. So
$`\Gamma / \Gamma'` acts on $`\operatorname{Symb}_{\Gamma'}(V)` and on
$`\operatorname{BSymb}_{\Gamma'}(V)`, the symbols for $`\Gamma` are the fixed points, the
restriction map $`\operatorname{BSymb}_{\Gamma'}(V) \to \operatorname{Symb}_{\Gamma'}(V)` is
equivariant, and the Eisenstein symbols $`\operatorname{Eis}_{\Gamma'}(V)` are stable.

For $`\Gamma_1(N) \trianglelefteq \Gamma_0(N)` the quotient is $`(\mathbb{Z}/N)^x` through the
lower-right entry ({name}`CongruenceSubgroup.Gamma0Map`), which gives the *diamond operators*: for a
representation $`\rho` of $`\Gamma_0(N)` and $`d \in (\mathbb{Z}/N)^x`,
$`\langle d\rangle \varphi = \varphi \mid \sigma_d`, that is
$`(\langle d\rangle \varphi)(D) = \rho(\sigma_d)^{-1} \varphi(\sigma_d D)`, for any
$`\sigma_d \in \Gamma_0(N)` with lower-right entry $`d` modulo $`N`. Two choices of $`\sigma_d`
differ by an element of $`\Gamma_1(N)`, which fixes every $`\Gamma_1(N)`-symbol. This is the
identification of $`\Gamma_0(N)/\Gamma_1(N)` by the lower-right entry used for the diamond operators
{name (scope := "TauCeti.NumberTheory.ModularForms.DiamondOperators")}`TauCeti.diamondOp` on modular
forms, and the descent is {name}`Representation.gamma0Diamond`. Only an action of $`\Gamma_0(N)` on
the coefficients is needed.

## Main definitions

* {forward}`TauCeti.ModularSymbol.homRep`: the action of $`\Gamma` on the additive maps from
  $`\Delta_0` to $`V`.
* {forward}`TauCeti.ModularSymbol.cuspFunRep`: the action of $`\Gamma` on the functions
  $`\mathbb{P}^1(\mathbb{Q}) \to V`.
* {forward}`TauCeti.ModularSymbol.symbNormalizerRep`,
  {forward}`TauCeti.ModularSymbol.bsymbNormalizerRep`: the action of $`\Gamma` on
  $`\operatorname{Symb}_{\Gamma'}(V)` and on $`\operatorname{BSymb}_{\Gamma'}(V)` when $`\Gamma`
  normalises $`\Gamma' \le \Gamma`.
* {forward}`TauCeti.ModularSymbol.diamondSymb`, {forward}`TauCeti.ModularSymbol.diamondBSymb`: the
  diamond operators on $`\operatorname{Symb}_{\Gamma_1(N)}(V)` and on
  $`\operatorname{BSymb}_{\Gamma_1(N)}(V)`, as monoid homomorphisms from $`(\mathbb{Z}/N)^x` to the
  endomorphisms.

## Main results

* {forward}`TauCeti.ModularSymbol.mem_symb_iff_forall_homRep_eq`,
  {forward}`TauCeti.ModularSymbol.mem_bsymb_iff_forall_cuspFunRep_eq`: symbols are the fixed points.
* {forward}`TauCeti.ModularSymbol.restrictDivisor_cuspFunRep`: restriction to $`\Delta_0` is
  equivariant.
* {forward}`TauCeti.ModularSymbol.coe_mem_symb_iff_forall_symbNormalizerRep_eq`: descent,
  $`\operatorname{Symb}_\Gamma(V) = \operatorname{Symb}_{\Gamma'}(V)^\Gamma`.
* {forward}`TauCeti.ModularSymbol.coe_diamondSymb_apply`:
  $`(\langle d\rangle \varphi)(D) = \rho(g)^{-1} \varphi(g D)` for every lift $`g` of $`d`.
* {forward}`TauCeti.ModularSymbol.coe_mem_symb_iff_forall_diamondSymb_eq`: the symbols fixed by
  every diamond operator are the $`\Gamma_0(N)`-symbols.
* {forward}`TauCeti.ModularSymbol.coe_diamondSymb_neg_one`,
  {forward}`TauCeti.ModularSymbol.coe_diamondBSymb_neg_one`:
  $`\langle-1\rangle \varphi = \rho(-1) \circ \varphi`, for symbols and for boundary symbols.
* {forward}`TauCeti.ModularSymbol.bsymbRes_comp_diamondBSymb`,
  {forward}`TauCeti.ModularSymbol.coe_diamondSymb_mem_eis`: the restriction map commutes with the
  diamond operators, which preserve $`\operatorname{Eis}_{\Gamma_1(N)}(V)`.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
* G. Wiese, _Computational arithmetic of modular forms_, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  §1.2 and Definition 7.23 (diamond operators).
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup OnePoint Representation CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

section Action

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- *The action of {lean}`Γ` on additive maps on $`\Delta_0`*:
$`(\gamma \cdot \varphi)(D) = \rho(\gamma) \varphi(\gamma^{-1} D)`. -/
noncomputable def homRep : Representation R Γ (degreeZero ℤ →+ V) where
  toFun γ :=
    { toFun φ := (ρ γ).toAddMonoidHom.comp
        (φ.comp (degreeZeroRep ℤ ((γ : SL(2, ℤ))⁻¹)).toAddMonoidHom)
      map_add' φ ψ := by ext; simp
      map_smul' a φ := by ext; simp }
  map_one' := by ext; simp
  map_mul' γ η := by ext; simp

@[simp]
theorem homRep_apply (γ : Γ) (φ : degreeZero ℤ →+ V) (D : degreeZero ℤ) :
    homRep ρ γ φ D = ρ γ (φ (degreeZeroRep ℤ ((γ : SL(2, ℤ))⁻¹) D)) :=
  (rfl)

variable {ρ} in
/-- *Modular symbols are the fixed points* of the action of {lean}`Γ` on additive maps on
$`\Delta_0`. -/
theorem mem_symb_iff_forall_homRep_eq {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ γ : Γ, homRep ρ γ φ = φ := by
  refine ⟨fun hφ γ ↦ ?_, fun h ↦ mem_symb_iff.2 fun γ D ↦ ?_⟩
  · ext D
    rw [homRep_apply, ← Subgroup.coe_inv, apply_degreeZeroRep hφ, self_inv_apply]
  · calc φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D)
        = homRep ρ γ φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) := by rw [h γ]
      _ = ρ γ (φ D) := by rw [homRep_apply, inv_self_apply]

/-- *The action of {lean}`Γ` on functions on the cusps*:
$`(\gamma \cdot \psi)(c) = \rho(\gamma) \psi(\gamma^{-1} c)`. -/
noncomputable def cuspFunRep : Representation R Γ (OnePoint ℚ → V) where
  toFun γ :=
    { toFun ψ c := ρ γ (ψ (mapGL ℚ ((γ : SL(2, ℤ))⁻¹) • c))
      map_add' ψ χ := by ext; simp
      map_smul' a ψ := by ext; simp }
  map_one' := by ext; simp
  map_mul' γ η := by ext; simp [mul_smul]

@[simp]
theorem cuspFunRep_apply (γ : Γ) (ψ : OnePoint ℚ → V) (c : OnePoint ℚ) :
    cuspFunRep ρ γ ψ c = ρ γ (ψ (mapGL ℚ ((γ : SL(2, ℤ))⁻¹) • c)) :=
  (rfl)

variable {ρ} in
/-- *Boundary symbols are the fixed points* of the action of {lean}`Γ` on functions on the cusps. -/
theorem mem_bsymb_iff_forall_cuspFunRep_eq {ψ : OnePoint ℚ → V} :
    ψ ∈ bsymb ρ ↔ ∀ γ : Γ, cuspFunRep ρ γ ψ = ψ := by
  refine ⟨fun hψ γ ↦ ?_, fun h ↦ mem_bsymb_iff.2 fun γ c ↦ ?_⟩
  · ext c
    rw [cuspFunRep_apply, ← Subgroup.coe_inv, apply_mapGL_smul hψ, self_inv_apply]
  · calc ψ (mapGL ℚ (γ : SL(2, ℤ)) • c)
        = cuspFunRep ρ γ ψ (mapGL ℚ (γ : SL(2, ℤ)) • c) := by rw [h γ]
      _ = ρ γ (ψ c) := by simp [← mul_smul]

/-- The action on additive maps on $`\Delta_0` of the restriction of {lean}`ρ` to
$`\Gamma' \le \Gamma` is the restriction of the action of {lean}`Γ`. -/
theorem homRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    homRep (ρ.comp (Subgroup.inclusion h)) = (homRep ρ).comp (Subgroup.inclusion h) :=
  (rfl)

/-- The action on functions on the cusps of the restriction of {lean}`ρ` to $`\Gamma' \le \Gamma` is
the restriction of the action of {lean}`Γ`. -/
theorem cuspFunRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    cuspFunRep (ρ.comp (Subgroup.inclusion h)) = (cuspFunRep ρ).comp (Subgroup.inclusion h) :=
  (rfl)

end Action

section Invariants

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- $`\operatorname{Symb}_\Gamma(V)` is the module of invariants of the action of {lean}`Γ` on
additive maps on $`\Delta_0`. -/
theorem symb_eq_invariants : symb ρ = invariants (homRep ρ) :=
  Submodule.ext fun _ ↦ mem_symb_iff_forall_homRep_eq

/-- $`\operatorname{BSymb}_\Gamma(V)` is the module of invariants of the action of {lean}`Γ` on
functions on the cusps.
-/
theorem bsymb_eq_invariants : bsymb ρ = invariants (cuspFunRep ρ) :=
  Submodule.ext fun _ ↦ mem_bsymb_iff_forall_cuspFunRep_eq

end Invariants

section Restriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- Restriction to $`\Delta_0` intertwines the actions of {lean}`Γ` on functions on the cusps and on
additive maps on $`\Delta_0`. -/
theorem restrictDivisor_cuspFunRep (γ : Γ) (ψ : OnePoint ℚ → V) :
    restrictDivisor R (cuspFunRep ρ γ ψ) = homRep ρ γ (restrictDivisor R ψ) :=
  addMonoidHom_ext_divisor fun a b ↦ by simp [degreeZeroGLRep_divisor, map_sub]

end Restriction

/-! ### The action of a normalising group on the symbols of a subgroup -/

section Normalizer

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {Γ Γ' : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V) (h : Γ' ≤ Γ) (hn : Γ ≤ Subgroup.normalizer (Γ' : Set SL(2, ℤ)))

include hn in
/-- If {lean}`Γ` normalises $`\Gamma' \le \Gamma`, the action of {lean}`Γ` on additive maps on
$`\Delta_0` preserves the modular symbols for {lean}`Γ'`. -/
theorem homRep_mem_symb_comp_inclusion (γ : Γ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion h))) :
    homRep ρ γ φ ∈ symb (ρ.comp (Subgroup.inclusion h)) := by
  rw [mem_symb_iff_forall_homRep_eq, homRep_comp_inclusion] at hφ ⊢
  exact (homRep ρ).apply_inclusion_apply_of_mem_normalizer h (hn γ.property) hφ

include hn in
/-- If {lean}`Γ` normalises $`\Gamma' \le \Gamma`, the action of {lean}`Γ` on functions on the cusps
preserves the boundary symbols for {lean}`Γ'`. -/
theorem cuspFunRep_mem_bsymb_comp_inclusion (γ : Γ) {ψ : OnePoint ℚ → V}
    (hψ : ψ ∈ bsymb (ρ.comp (Subgroup.inclusion h))) :
    cuspFunRep ρ γ ψ ∈ bsymb (ρ.comp (Subgroup.inclusion h)) := by
  rw [mem_bsymb_iff_forall_cuspFunRep_eq, cuspFunRep_comp_inclusion] at hψ ⊢
  exact (cuspFunRep ρ).apply_inclusion_apply_of_mem_normalizer h (hn γ.property) hψ

/-- *The action of a normalising group on modular symbols.* If {lean}`Γ` normalises
$`\Gamma' \le \Gamma`, then {lean}`Γ` acts on $`\operatorname{Symb}_{\Gamma'}(V)` by
$`(\gamma \cdot \varphi)(D) = \rho(\gamma) \varphi(\gamma^{-1} D)`. The subgroup {lean}`Γ'` acts
trivially ({forward}`TauCeti.ModularSymbol.symbNormalizerRep_inclusion`), and the fixed symbols are
the modular symbols for {lean}`Γ`
({forward}`TauCeti.ModularSymbol.coe_mem_symb_iff_forall_symbNormalizerRep_eq`). -/
noncomputable def symbNormalizerRep :
    Representation R Γ (symb (ρ.comp (Subgroup.inclusion h))) :=
  (homRep ρ).subrepresentation _ fun γ _ hφ ↦ homRep_mem_symb_comp_inclusion ρ h hn γ hφ

@[simp]
theorem coe_symbNormalizerRep_apply (γ : Γ) (φ : symb (ρ.comp (Subgroup.inclusion h))) :
    (symbNormalizerRep ρ h hn γ φ : degreeZero ℤ →+ V) = homRep ρ γ φ :=
  (rfl)

/-- The subgroup {lean}`Γ'` acts trivially on its own modular symbols. -/
@[simp]
theorem symbNormalizerRep_inclusion (η : Γ') :
    symbNormalizerRep ρ h hn (Subgroup.inclusion h η) = 1 := by
  ext φ : 2
  rw [coe_symbNormalizerRep_apply, ← MonoidHom.comp_apply (homRep ρ), ← homRep_comp_inclusion,
    mem_symb_iff_forall_homRep_eq.1 φ.property η, one_apply_eq_self]

/-- *Descent of modular symbols.* A modular symbol for {lean}`Γ'` is a modular symbol for the
normalising group {lean}`Γ` exactly when it is fixed by the action of {lean}`Γ`. -/
theorem coe_mem_symb_iff_forall_symbNormalizerRep_eq (φ : symb (ρ.comp (Subgroup.inclusion h))) :
    (φ : degreeZero ℤ →+ V) ∈ symb ρ ↔ ∀ γ : Γ, symbNormalizerRep ρ h hn γ φ = φ := by
  simp only [mem_symb_iff_forall_homRep_eq, Subtype.ext_iff, coe_symbNormalizerRep_apply]

/-- *The action of a normalising group on boundary symbols.* If {lean}`Γ` normalises
$`\Gamma' \le \Gamma`, then {lean}`Γ` acts on $`\operatorname{BSymb}_{\Gamma'}(V)` by
$`(\gamma \cdot \psi)(c) = \rho(\gamma) \psi(\gamma^{-1} c)`. -/
noncomputable def bsymbNormalizerRep :
    Representation R Γ (bsymb (ρ.comp (Subgroup.inclusion h))) :=
  (cuspFunRep ρ).subrepresentation _ fun γ _ hψ ↦ cuspFunRep_mem_bsymb_comp_inclusion ρ h hn γ hψ

@[simp]
theorem coe_bsymbNormalizerRep_apply (γ : Γ) (ψ : bsymb (ρ.comp (Subgroup.inclusion h))) :
    (bsymbNormalizerRep ρ h hn γ ψ : OnePoint ℚ → V) = cuspFunRep ρ γ ψ :=
  (rfl)

/-- The subgroup {lean}`Γ'` acts trivially on its own boundary symbols. -/
@[simp]
theorem bsymbNormalizerRep_inclusion (η : Γ') :
    bsymbNormalizerRep ρ h hn (Subgroup.inclusion h η) = 1 := by
  ext ψ : 2
  rw [coe_bsymbNormalizerRep_apply, ← MonoidHom.comp_apply (cuspFunRep ρ),
    ← cuspFunRep_comp_inclusion, mem_bsymb_iff_forall_cuspFunRep_eq.1 ψ.property η,
    one_apply_eq_self]

/-- A boundary symbol for {lean}`Γ'` is a boundary symbol for the normalising group {lean}`Γ`
exactly when it is fixed by the action of {lean}`Γ`. -/
theorem coe_mem_bsymb_iff_forall_bsymbNormalizerRep_eq
    (ψ : bsymb (ρ.comp (Subgroup.inclusion h))) :
    (ψ : OnePoint ℚ → V) ∈ bsymb ρ ↔ ∀ γ : Γ, bsymbNormalizerRep ρ h hn γ ψ = ψ := by
  simp only [mem_bsymb_iff_forall_cuspFunRep_eq, Subtype.ext_iff, coe_bsymbNormalizerRep_apply]

end Normalizer

section NormalizerRestriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {Γ Γ' : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V) (h : Γ' ≤ Γ) (hn : Γ ≤ Subgroup.normalizer (Γ' : Set SL(2, ℤ)))

/-- The restriction map $`\operatorname{BSymb}_{\Gamma'}(V) \to \operatorname{Symb}_{\Gamma'}(V)` is
equivariant for the actions of the normalising group {lean}`Γ`. -/
theorem bsymbRes_comp_bsymbNormalizerRep (γ : Γ) :
    bsymbRes (ρ.comp (Subgroup.inclusion h)) ∘ₗ bsymbNormalizerRep ρ h hn γ =
      symbNormalizerRep ρ h hn γ ∘ₗ bsymbRes (ρ.comp (Subgroup.inclusion h)) := by
  ext ψ : 2
  simp only [LinearMap.comp_apply, coe_bsymbRes, coe_bsymbNormalizerRep_apply,
    coe_symbNormalizerRep_apply, restrictDivisor_cuspFunRep]

include hn in
/-- If {lean}`Γ` normalises $`\Gamma' \le \Gamma`, the action of {lean}`Γ` on additive maps on
$`\Delta_0` preserves the Eisenstein symbols for {lean}`Γ'`. -/
theorem homRep_mem_eis_comp_inclusion (γ : Γ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ eis (ρ.comp (Subgroup.inclusion h))) :
    homRep ρ γ φ ∈ eis (ρ.comp (Subgroup.inclusion h)) := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.1 hφ
  rw [← restrictDivisor_cuspFunRep]
  exact restrictDivisor_mem_eis (cuspFunRep_mem_bsymb_comp_inclusion ρ h hn γ hψ)

end NormalizerRestriction

/-! ### Diamond operators -/

section Diamond

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {N : ℕ}

variable (ρ : Representation R (Gamma0 N) V)

/-- *The diamond operators on modular symbols.* For a representation {lean}`ρ` of $`\Gamma_0(N)` on
{lean}`V`, the unit $`d \in (\mathbb{Z}/N)^x` acts on the modular symbols
$`\operatorname{Symb}_{\Gamma_1(N)}(V)` for the restriction of {lean}`ρ` to $`\Gamma_1(N)` by
$`\langle d\rangle \varphi = \varphi \mid g`, that is
$`(\langle d\rangle \varphi)(D) = \rho(g)^{-1} \varphi(g D)`, for any $`g \in \Gamma_0(N)` whose
lower-right entry is $`d` modulo {lean}`N` ({forward}`TauCeti.ModularSymbol.coe_diamondSymb_apply`).
-/
noncomputable def diamondSymb :
    Representation R (ZMod N)ˣ (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (symbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N)).gamma0Diamond
    fun g hg ↦ symbNormalizerRep_inclusion ρ _ _ ⟨g, hg⟩

/-- $`\langle d\rangle` is the action of the inverse of any lift $`g \in \Gamma_0(N)` of {lean}`d`.
-/
theorem diamondSymb_eq_symbNormalizerRep {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondSymb ρ d =
      symbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N) g⁻¹ :=
  gamma0Diamond_apply _ _ g hg

/-- *Evaluation of the diamond operators*:
$`(\langle d\rangle \varphi)(D) = \rho(g)^{-1} \varphi(g D)` for any $`g \in \Gamma_0(N)` whose
lower-right entry is {lean}`d` modulo {lean}`N`. -/
theorem coe_diamondSymb_apply {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) (D : degreeZero ℤ) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) D =
      ρ g⁻¹ ((φ : degreeZero ℤ →+ V) (degreeZeroRep ℤ (g : SL(2, ℤ)) D)) := by
  rw [diamondSymb_eq_symbNormalizerRep ρ g hg, coe_symbNormalizerRep_apply, homRep_apply,
    Subgroup.coe_inv, inv_inv]

/-- *The diamond-fixed symbols are the $`\Gamma_0(N)`-symbols*: a modular symbol for $`\Gamma_1(N)`
is a modular symbol for $`\Gamma_0(N)` exactly when every diamond operator fixes it. -/
theorem coe_mem_symb_iff_forall_diamondSymb_eq
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (φ : degreeZero ℤ →+ V) ∈ symb ρ ↔ ∀ d : (ZMod N)ˣ, diamondSymb ρ d φ = φ := by
  rw [coe_mem_symb_iff_forall_symbNormalizerRep_eq _ _ (Gamma0_le_normalizer_Gamma1 N)]
  exact (forall_gamma0Diamond_apply_eq_self_iff _ _ φ).symm

/-- *$`\langle-1\rangle` acts through $`\rho(-1)`.* The central element $`-1 \in \Gamma_0(N)` fixes
every cusp, so the diamond operator $`\langle-1\rangle` is
$`\varphi \mapsto \rho(-1) \circ \varphi`. -/
theorem coe_diamondSymb_neg_one (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ (-1) φ : degreeZero ℤ →+ V) =
      (ρ (Gamma0.negOne N)).toAddMonoidHom.comp (φ : degreeZero ℤ →+ V) := by
  ext D
  rw [coe_diamondSymb_apply ρ (Gamma0.negOne N) Gamma0Map_toHomUnits_negOne, Gamma0.negOne_inv,
    Gamma0.coe_negOne, degreeZeroRep_neg_one]
  simp

/-- *The diamond operators on boundary symbols.* For a representation {lean}`ρ` of $`\Gamma_0(N)` on
{lean}`V`, the unit $`d \in (\mathbb{Z}/N)^x` acts on the boundary symbols
$`\operatorname{BSymb}_{\Gamma_1(N)}(V)` for the restriction of {lean}`ρ` to $`\Gamma_1(N)` by
$`(\langle d\rangle \psi)(c) = \rho(g)^{-1} \psi(g c)`, for any $`g \in \Gamma_0(N)` whose
lower-right entry is $`d` modulo {lean}`N`
({forward}`TauCeti.ModularSymbol.coe_diamondBSymb_apply`). -/
noncomputable def diamondBSymb :
    Representation R (ZMod N)ˣ (bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (bsymbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N)).gamma0Diamond
    fun g hg ↦ bsymbNormalizerRep_inclusion ρ _ _ ⟨g, hg⟩

/-- $`\langle d\rangle` on boundary symbols is the action of the inverse of any lift
$`g \in \Gamma_0(N)` of {lean}`d`. -/
theorem diamondBSymb_eq_bsymbNormalizerRep {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondBSymb ρ d =
      bsymbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N) g⁻¹ :=
  gamma0Diamond_apply _ _ g hg

/-- *Evaluation of the diamond operators on boundary symbols*:
$`(\langle d\rangle \psi)(c) = \rho(g)^{-1} \psi(g c)` for any $`g \in \Gamma_0(N)` whose
lower-right entry is {lean}`d` modulo {lean}`N`. -/
theorem coe_diamondBSymb_apply {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (ψ : bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) (c : OnePoint ℚ) :
    (diamondBSymb ρ d ψ : OnePoint ℚ → V) c =
      ρ g⁻¹ ((ψ : OnePoint ℚ → V) (mapGL ℚ (g : SL(2, ℤ)) • c)) := by
  rw [diamondBSymb_eq_bsymbNormalizerRep ρ g hg, coe_bsymbNormalizerRep_apply, cuspFunRep_apply,
    Subgroup.coe_inv, inv_inv]

/-- A boundary symbol for $`\Gamma_1(N)` is a boundary symbol for $`\Gamma_0(N)` exactly when every
diamond operator fixes it. -/
theorem coe_mem_bsymb_iff_forall_diamondBSymb_eq
    (ψ : bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (ψ : OnePoint ℚ → V) ∈ bsymb ρ ↔ ∀ d : (ZMod N)ˣ, diamondBSymb ρ d ψ = ψ := by
  rw [coe_mem_bsymb_iff_forall_bsymbNormalizerRep_eq _ _ (Gamma0_le_normalizer_Gamma1 N)]
  exact (forall_gamma0Diamond_apply_eq_self_iff _ _ ψ).symm

/-- *$`\langle-1\rangle` acts through $`\rho(-1)` on boundary symbols.* The central element
$`-1 \in \Gamma_0(N)` fixes every cusp, so the diamond operator $`\langle-1\rangle` is
$`\psi \mapsto \rho(-1) \circ \psi`. -/
theorem coe_diamondBSymb_neg_one
    (ψ : bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondBSymb ρ (-1) ψ : OnePoint ℚ → V) = ρ (Gamma0.negOne N) ∘ (ψ : OnePoint ℚ → V) := by
  ext c
  rw [coe_diamondBSymb_apply ρ (Gamma0.negOne N) Gamma0Map_toHomUnits_negOne, Gamma0.negOne_inv,
    Gamma0.coe_negOne, OnePoint.mapGL_neg_one_smul]
  rfl

end Diamond

section DiamondRestriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {N : ℕ}
  (ρ : Representation R (Gamma0 N) V)

/-- The restriction map
$`\operatorname{BSymb}_{\Gamma_1(N)}(V) \to \operatorname{Symb}_{\Gamma_1(N)}(V)` commutes with the
diamond operators. -/
theorem bsymbRes_comp_diamondBSymb (d : (ZMod N)ˣ) :
    bsymbRes (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) ∘ₗ diamondBSymb ρ d =
      diamondSymb ρ d ∘ₗ bsymbRes (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondBSymb_eq_bsymbNormalizerRep ρ g hg, diamondSymb_eq_symbNormalizerRep ρ g hg,
    bsymbRes_comp_bsymbNormalizerRep]

/-- *The diamond operators preserve the Eisenstein symbols* $`\operatorname{Eis}_{\Gamma_1(N)}(V)`.
-/
theorem coe_diamondSymb_mem_eis (d : (ZMod N)ˣ)
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))}
    (hφ : (φ : degreeZero ℤ →+ V) ∈ eis (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) ∈
      eis (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondSymb_eq_symbNormalizerRep ρ g hg, coe_symbNormalizerRep_apply]
  exact homRep_mem_eis_comp_inclusion ρ _ (Gamma0_le_normalizer_Gamma1 N) _ hφ

end DiamondRestriction

end TauCeti.ModularSymbol
