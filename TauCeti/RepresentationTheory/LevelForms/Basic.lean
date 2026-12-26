/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RepresentationTheory.RelativeNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Level forms

Let $`G` be a group, $`\Gamma` and $`J` subgroups of $`G`, and $`M` a module with a right action of
$`J`, written $`m \mid u`. Encode the right action as a representation $`\rho` of the opposite group
$`J^{mop}`, so that $`m \mid u = \rho(\operatorname{op}(u))(m)` and
$`(m \mid u) \mid v = m \mid (u \cdot v)`. The module of *level forms*

$`S_{\Gamma}(J, M) = \{f : G \to M \mid f(\gamma \cdot g \cdot u) = f(g) \mid u \text{ for all } \gamma \in \Gamma, g \in G, u \in J\}`

is {forward}`Representation.levelForms` of $`\rho` and $`\Gamma`. It is the common carrier of
algebraic modular forms on a reductive group which is compact at infinity ($`G` the finite-adelic
points, $`\Gamma` the rational points, $`J` a compact open level) and of quaternionic forms of any
weight on a definite quaternion algebra, with algebraic, analytic or integral coefficients.
Nothing here uses topology or finiteness of class sets or stabilizers: everything follows from
the covariance law alone.

## Main definitions and results

* {forward}`Representation.levelForms` of $`\rho` and $`\Gamma`: the submodule
  $`S_{\Gamma}(J, M)` of $`G \to M`.
* {forward}`Representation.levelAction` of $`\rho`: the left action
  $`(u \cdot f)(g) = f(g \cdot u) \mid u^{-1}` of $`J` on $`G \to M`; a level form is a
  $`\Gamma`-invariant function fixed by it
  ({forward}`Representation.mem_levelForms_iff_levelAction`).
* {forward}`Representation.levelFormsEquivPi`: *evaluation at representatives*. For representatives
  $`c(q)` of the double cosets $`q \in \Gamma \backslash G / J`, $`f \mapsto (f(c(q)))_q` is a
  linear equivalence from $`S_{\Gamma}(J, M)` onto the product of the invariants
  $`M^{J \cap (c q)^{-1} \Gamma (c q)}`, where the stabilizer $`J \cap (c q)^{-1} \Gamma (c q)` of
  the coset $`\Gamma \cdot c(q)` is the Mackey subgroup $`J \cap c(q)^{-1} \Gamma c(q)` read inside
  $`J`. Its inverse sends $`m` to the form with value $`m q \mid u` at $`\gamma \cdot c(q) \cdot u`,
  which is independent of the factorization because $`m(q)` is invariant under the stabilizer;
  membership in these invariants is unpacked by
  {forward}`Representation.mem_invariants_mackeySubgroup_iff`.
* {forward}`Representation.levelFormsMap`: the map on level forms induced by a $`J`-equivariant map
  of coefficients.
* {forward}`Representation.levelFormsRes`: for $`J' \le J`, restriction
  $`S_{\Gamma}(J, M) \to S_{\Gamma}(J', M)`, the identity on functions; restrictions compose
  ({forward}`Representation.levelFormsRes_comp`).
* {forward}`Representation.levelFormsTrace`: for $`J' \le J` of finite index, the trace
  $`(\operatorname{tr} f)(g) = \sum_{u J' \in J / J'} f(g \cdot u) \mid u^{-1}`, summed over the
  left cosets of $`J'` in $`J`: the relative norm {name}`Representation.relNorm` of
  {forward}`Representation.levelAction` of $`\rho`. It is independent of the
  representatives ({forward}`Representation.levelFormsTrace_apply`).
* {forward}`Representation.levelFormsTrace_levelFormsRes`:
  $`\operatorname{tr} \circ \operatorname{res} = [J : J'] \cdot \operatorname{id}`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_,
  §5.7.2, for the arithmetic carrier $`S(U, A)` with $`f(g \cdot u) = u^{-1}(f, g)`.
* D. Loeffler, _Overconvergent algebraic automorphic forms_, Proc. LMS 102 (2011),
  Definition 3.3.2 and Proposition 3.3.3, for module-valued forms and the evaluation
  isomorphism onto invariants of the arithmetic stabilizers.
* B. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), §§4–6.
-/

public section

open MulOpposite
open TauCeti (mackeySubgroup mem_mackeySubgroup_iff)

namespace Representation

/-- For a representation of an opposite group, read as a right action
$`m \mid u = \rho(\operatorname{op}(u))(m)`, the action composes as
$`(m \mid u) \mid v = m \mid (u \cdot v)`. -/
theorem apply_op_apply_op {R H M : Type*} [Semiring R] [Monoid H] [AddCommMonoid M] [Module R M]
    (ρ : Representation R Hᵐᵒᵖ M) (u v : H) (m : M) :
    ρ (op v) (ρ (op u) m) = ρ (op (u * v)) m := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

variable {G : Type*} [Group G] {J : Subgroup G}

section Carrier

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)

/-- *Level forms.* For a right action $`m \mid u = \rho(\operatorname{op}(u))(m)` of a subgroup
{lean}`J` of {lean}`G` on {lean}`M`, and a subgroup {lean}`Γ` of {lean}`G`, the submodule of
functions $`f : G \to M` that are invariant under left multiplication by {lean}`Γ` and satisfy
$`f(g \cdot u) = f(g) \mid u` for $`u \in J`. -/
def levelForms : Submodule R (G → M) where
  carrier := {f | (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ ∀ (u : J) g, f (g * u) = ρ (op u) (f g)}
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨fun γ hγ g ↦ by simp [h₁.1 γ hγ g, h₂.1 γ hγ g],
      fun u g ↦ by simp [h₁.2 u g, h₂.2 u g]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  smul_mem' r f hf :=
    ⟨fun γ hγ g ↦ by simp [hf.1 γ hγ g], fun u g ↦ by simp [hf.2 u g]⟩

variable {ρ Γ} in
@[simp]
theorem mem_levelForms_iff {f : G → M} :
    f ∈ ρ.levelForms Γ ↔
      (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ ∀ (u : J) g, f (g * u) = ρ (op u) (f g) :=
  Iff.rfl

/-- The left action of the level {lean}`J` on functions $`G \to M` that combines right translation
with the inverse coefficient action: $`(u \cdot f)(g) = f(g \cdot u) \mid u^{-1}`. The level forms
are the $`\Gamma`-invariant functions fixed by it ({forward}`mem_levelForms_iff_levelAction`). -/
def levelAction : Representation R J (G → M) where
  toFun u :=
    { toFun f g := ρ (op u⁻¹) (f (g * u))
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_one' := by ext; simp
  map_mul' u v := by
    ext f g
    simp [mul_assoc]

variable {ρ Γ}

@[simp]
theorem levelAction_apply (u : J) (f : G → M) (g : G) :
    levelAction ρ u f g = ρ (op u⁻¹) (f (g * u)) :=
  (rfl)

variable (ρ) in
/-- Weighted translation for restricted coefficients agrees with translation by the included
subgroup element for the original coefficients. -/
@[simp]
theorem levelAction_comp_inclusion_apply {J' : Subgroup G} (h : J' ≤ J) (u : J') (f : G → M) :
    levelAction (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) u f =
      levelAction ρ (Subgroup.inclusion h u) f := by
  funext g
  simp only [levelAction_apply, MonoidHom.comp_apply, MonoidHom.op_apply_apply,
    Function.comp_apply, unop_op, map_inv, Subgroup.coe_inclusion]

/-- A function is fixed by {lean}`u` under {lean}`levelAction ρ` exactly when
$`f(g \cdot u) = f(g) \mid u`. -/
theorem levelAction_apply_eq_self_iff {f : G → M} (u : J) :
    levelAction ρ u f = f ↔ ∀ g, f (g * u) = ρ (op u) (f g) := by
  refine ⟨fun h g ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · conv_rhs => rw [← h]
    simp
  · simp [h]

/-- The level forms are the {lean}`Γ`-invariant functions fixed by {lean}`levelAction ρ`. -/
theorem mem_levelForms_iff_levelAction {f : G → M} :
    f ∈ ρ.levelForms Γ ↔ (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ ∀ u : J, levelAction ρ u f = f := by
  simp only [mem_levelForms_iff, levelAction_apply_eq_self_iff]

/-- With coefficients in a subsingleton module, there are no nonzero level forms. -/
theorem levelForms_eq_bot [Subsingleton M] : ρ.levelForms Γ = ⊥ :=
  Submodule.eq_bot_of_subsingleton

/-- A level form is invariant under left multiplication by {lean}`Γ`. -/
theorem levelForms_apply_mul_left (f : ρ.levelForms Γ) {γ : G} (hγ : γ ∈ Γ) (g : G) :
    (f : G → M) (γ * g) = (f : G → M) g :=
  f.property.1 γ hγ g

/-- A level form transforms under right multiplication by the level through the coefficient
action: $`f(g \cdot u) = f(g) \mid u`. -/
theorem levelForms_apply_mul_right (f : ρ.levelForms Γ) (u : J) (g : G) :
    (f : G → M) (g * u) = ρ (op u) ((f : G → M) g) :=
  f.property.2 u g

/-- A level form is determined by its values at a set of representatives of
$`\Gamma \backslash G / J`. -/
theorem levelForms_ext {f f' : ρ.levelForms Γ}
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (h : ∀ q, (f : G → M) (c q) = (f' : G → M) (c q)) : f = f' := by
  ext g
  obtain ⟨⟨γ, u⟩, hg⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
  rw [hg, levelForms_apply_mul_right f u, levelForms_apply_mul_right f' u,
    levelForms_apply_mul_left f γ.property, levelForms_apply_mul_left f' γ.property, h]

end Carrier

/-! ### Evaluation at double coset representatives -/

section Evaluation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ρ : Representation R Jᵐᵒᵖ M} {Γ : Subgroup G}

/-- A vector is fixed by the Mackey subgroup $`J \cap s \Gamma s^{-1}`, read inside {lean}`J` and
acting through the level, exactly when $`m \mid u = m` for every $`u \in J` with
$`s^{-1} \cdot u \cdot s \in \Gamma`. At $`s = c^{-1}` this is the stabilizer
$`J \cap c^{-1} \Gamma c` of the coset $`\Gamma \cdot c`. -/
theorem mem_invariants_mackeySubgroup_iff {s : G} {m : M} :
    m ∈ invariants (ρ.comp (MonoidHom.op ((mackeySubgroup s Γ J).subgroupOf J).subtype)) ↔
      ∀ u : J, s⁻¹ * u * s ∈ Γ → ρ (op u) m = m := by
  rw [mem_invariants]
  exact ⟨fun h u hu ↦ h (op ⟨u, mem_mackeySubgroup_iff.mpr ⟨u.property, hu⟩⟩),
    fun h u ↦ h u.unop (mem_mackeySubgroup_iff.mp u.unop.property).2⟩

/-- If {lean}`m` is fixed by the stabilizer $`J \cap c^{-1} \Gamma c` of {lean}`c`, then $`m \mid u`
depends only on $`\gamma \cdot c \cdot u` for $`\gamma \in \Gamma` and $`u \in J`. -/
private theorem apply_eq_of_mul_mul_eq {c : G} {m : M}
    (hm : m ∈ invariants (ρ.comp (MonoidHom.op ((mackeySubgroup c⁻¹ Γ J).subgroupOf J).subtype)))
    {γ γ' : G} (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ) {u u' : J} (h : γ * c * u = γ' * c * u') :
    ρ (op u) m = ρ (op u') m := by
  have hs : c * ((u * u'⁻¹ : J) : G) * c⁻¹ = γ⁻¹ * γ' := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, show c * ((u : G) * (u' : G)⁻¹) * c⁻¹ =
      γ⁻¹ * (γ * c * u) * ((u' : G)⁻¹ * c⁻¹) by group, h]
    group
  calc ρ (op u) m = ρ (op u') (ρ (op (u * u'⁻¹)) m) := by
        rw [apply_op_apply_op, inv_mul_cancel_right]
    _ = ρ (op u') m := by
        rw [mem_invariants_mackeySubgroup_iff.mp hm _
          (by rw [inv_inv, hs]; exact Γ.mul_mem (Γ.inv_mem hγ) hγ')]

variable (c : DoubleCoset.Quotient (Γ : Set G) J → G)
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- The function reconstructed from its values $`m(q)` at the representatives $`c(q)`: its value at
$`g = \gamma \cdot c(q) \cdot u` is $`m q \mid u`, for one chosen factorization. -/
private noncomputable def ofPi
    (m : (q : DoubleCoset.Quotient (Γ : Set G) J) →
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))
    (g : G) : M :=
  ρ (op (Γ.exists_eq_mul_doubleCosetRep_mul hc g).choose.2) (m (DoubleCoset.mk Γ J g))

include hc in
private theorem ofPi_eq
    (m : (q : DoubleCoset.Quotient (Γ : Set G) J) →
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))
    {g : G} {q : DoubleCoset.Quotient (Γ : Set G) J} {γ : G} (hγ : γ ∈ Γ) (u : J)
    (hg : g = γ * c q * u) :
    ofPi c hc m g = ρ (op u) (m q) := by
  have hq : DoubleCoset.mk Γ J g = q :=
    (DoubleCoset.eq.mpr ⟨γ, hγ, u, u.property, hg⟩).symm.trans (hc q)
  subst hq
  have hch := (Γ.exists_eq_mul_doubleCosetRep_mul hc g).choose_spec
  exact apply_eq_of_mul_mul_eq (m _).property
    (Γ.exists_eq_mul_doubleCosetRep_mul hc g).choose.1.property hγ (hch.symm.trans hg)

/-- The values {lean}`(f : G → M) (c q)` of a level form at the representatives, each fixed by its
stabilizer. -/
private def evalPi (f : ρ.levelForms Γ) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)) :=
  ⟨(f : G → M) (c q), mem_invariants_mackeySubgroup_iff.mpr fun u hu ↦ by
    rw [inv_inv] at hu
    rw [← levelForms_apply_mul_right f]
    conv_rhs => rw [← levelForms_apply_mul_left f hu]
    group⟩

private theorem coe_evalPi (f : ρ.levelForms Γ) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    (evalPi c f q : M) = (f : G → M) (c q) :=
  rfl

variable (ρ Γ) in
/-- *Evaluation at double coset representatives.* For representatives $`c(q)` of the double cosets
$`q \in \Gamma \backslash G / J`, evaluation $`f \mapsto (f(c(q)))_q` identifies the level forms
with the product over $`q` of the invariants of the stabilizer $`J \cap (c q)^{-1} \Gamma (c q)`,
acting on {lean}`M` through the level. The inverse sends $`m` to the form with value $`m q \mid u`
at $`\gamma \cdot c(q) \cdot u` ({forward}`levelFormsEquivPi_symm_apply`). No finiteness of the
double coset space or of the stabilizers is needed. -/
noncomputable def levelFormsEquivPi :
    ρ.levelForms Γ ≃ₗ[R] ((q : DoubleCoset.Quotient (Γ : Set G) J) →
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))
    where
  toFun := evalPi c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨ofPi c hc m, by
    refine ⟨fun γ hγ g ↦ ?_, fun u g ↦ ?_⟩ <;>
      obtain ⟨⟨⟨γ₀, hγ₀⟩, u₀⟩, h₀ : g = γ₀ * _ * u₀⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
    · rw [ofPi_eq c hc m hγ₀ u₀ h₀, ofPi_eq c hc m (q := DoubleCoset.mk Γ J g)
        (Γ.mul_mem hγ hγ₀) u₀ (by (conv_lhs => rw [h₀]); simp only [mul_assoc])]
    · rw [ofPi_eq c hc m hγ₀ u₀ h₀, ofPi_eq c hc m (q := DoubleCoset.mk Γ J g) hγ₀ (u₀ * u)
        (by (conv_lhs => rw [h₀]); simp only [Subgroup.coe_mul, mul_assoc]), apply_op_apply_op]⟩
  left_inv f := by
    ext g
    obtain ⟨⟨⟨γ₀, hγ₀⟩, u₀⟩, h₀ : g = γ₀ * _ * u₀⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
    refine (ofPi_eq c hc (evalPi c f) hγ₀ u₀ h₀).trans ?_
    conv_rhs => rw [h₀, levelForms_apply_mul_right f, levelForms_apply_mul_left f hγ₀]
    rw [coe_evalPi]
  right_inv m := by
    ext q
    exact (ofPi_eq c hc m (q := q) Γ.one_mem 1 (by simp)).trans (by simp)

@[simp]
theorem coe_levelFormsEquivPi_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    (levelFormsEquivPi ρ Γ c hc f q : M) = (f : G → M) (c q) :=
  (rfl)

/-- The level form with prescribed values {lean}`m q` at the representatives {lean}`c q` takes the
value $`m q \mid u` at {lean}`γ * c q * u`, whatever the factorization. -/
theorem levelFormsEquivPi_symm_apply
    (m : (q : DoubleCoset.Quotient (Γ : Set G) J) →
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))
    (q : DoubleCoset.Quotient (Γ : Set G) J) {γ : G} (hγ : γ ∈ Γ) (u : J) :
    ((levelFormsEquivPi ρ Γ c hc).symm m : G → M) (γ * c q * u) = ρ (op u) (m q) :=
  ofPi_eq c hc m hγ u rfl

end Evaluation

/-! ### Coefficient maps -/

section Map

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
variable {ρ : Representation R Jᵐᵒᵖ M} {σ : Representation R Jᵐᵒᵖ N}
  {τ : Representation R Jᵐᵒᵖ P} (Γ : Subgroup G)

/-- The map on level forms induced by a {lean}`J`-equivariant map of coefficients,
$`f \mapsto \varphi \circ f`. -/
def levelFormsMap (φ : IntertwiningMap ρ σ) : ρ.levelForms Γ →ₗ[R] σ.levelForms Γ where
  toFun f := ⟨φ ∘ f, fun γ hγ g ↦ by simp [levelForms_apply_mul_left f hγ],
    fun u g ↦ by simp [levelForms_apply_mul_right f, IntertwiningMap.isIntertwining]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem coe_levelFormsMap_apply (φ : IntertwiningMap ρ σ) (f : ρ.levelForms Γ) :
    (levelFormsMap Γ φ f : G → N) = φ ∘ f :=
  (rfl)

@[simp]
theorem levelFormsMap_id : levelFormsMap Γ (IntertwiningMap.id ρ) = LinearMap.id :=
  (rfl)

theorem levelFormsMap_comp (φ : IntertwiningMap σ τ) (ψ : IntertwiningMap ρ σ) :
    levelFormsMap Γ (φ.comp ψ) = levelFormsMap Γ φ ∘ₗ levelFormsMap Γ ψ :=
  (rfl)

end Map

/-! ### Restriction and trace between levels -/

section Level

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G) {J' : Subgroup G} (h : J' ≤ J)

/-- Level forms of level {lean}`J` are level forms of any smaller level {lean}`J'`, for the
restricted coefficient action. -/
theorem levelForms_le_levelForms_comp :
    ρ.levelForms Γ ≤ levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ :=
  fun _ hf ↦ ⟨hf.1, fun u g ↦ hf.2 (Subgroup.inclusion h u) g⟩

/-- *Restriction* to a smaller level $`J' \le J`; it is the identity on functions
({forward}`coe_levelFormsRes_apply`). -/
def levelFormsRes :
    ρ.levelForms Γ →ₗ[R] levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ :=
  Submodule.inclusion (levelForms_le_levelForms_comp ρ Γ h)

@[simp]
theorem coe_levelFormsRes_apply (f : ρ.levelForms Γ) :
    (levelFormsRes ρ Γ h f : G → M) = f :=
  (rfl)

theorem levelFormsRes_injective : Function.Injective (levelFormsRes ρ Γ h) :=
  Submodule.inclusion_injective _

/-- Restricting from {lean}`J` to {lean}`J'` and then to $`J'' \le J'` is restricting from {lean}`J`
to {lean}`J''`. -/
@[simp]
theorem levelFormsRes_comp {J'' : Subgroup G} (h' : J'' ≤ J') :
    levelFormsRes (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ h' ∘ₗ levelFormsRes ρ Γ h =
      levelFormsRes ρ Γ (h'.trans h) :=
  (rfl)

variable {ρ Γ h}

/-- A level form of the smaller level {lean}`J'` is fixed by $`J' \cap J` acting through
{lean}`levelAction ρ`. -/
private theorem levelAction_apply_eq_self_of_mem {f : G → M}
    (hf : f ∈ levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ)
    (u : J'.subgroupOf J) : levelAction ρ u f = f :=
  (mem_levelForms_iff_levelAction.mp hf).2 ⟨u, Subgroup.mem_subgroupOf.mp u.property⟩

variable [J'.IsFiniteRelIndex J] (ρ Γ h)

/-- *The trace* from a level {lean}`J'` of finite index in {lean}`J` down to {lean}`J`:
$`(\operatorname{tr} f)(g) = \sum_{u J' \in J / J'} f(g \cdot u) \mid u^{-1}`, summed over the left
cosets $`u J'`. It is the relative norm {name}`Representation.relNorm` of $`J' \cap J` in {lean}`J`
for {lean}`levelAction ρ`. The summand is constant on each left coset, so the sum does not depend on
the representatives ({forward}`levelFormsTrace_apply`). -/
noncomputable def levelFormsTrace :
    levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ →ₗ[R] ρ.levelForms Γ :=
  letI := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  (relNorm (levelAction ρ) (J'.subgroupOf J)).restrict fun f hf ↦
    mem_levelForms_iff_levelAction.mpr ⟨fun γ hγ g ↦ by
      simp only [relNorm_apply, Finset.sum_apply, levelAction_apply, mul_assoc, hf.1 γ hγ],
      relNorm_apply_eq_self _ (levelAction_apply_eq_self_of_mem hf)⟩

/-- On underlying functions the trace is the relative norm of {lean}`levelAction ρ`, for any
{name}`Fintype` structure on $`J / J'`. -/
@[simp]
theorem coe_levelFormsTrace_apply [Fintype (J ⧸ J'.subgroupOf J)]
    (f : levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ) :
    (levelFormsTrace ρ Γ h f : G → M) = relNorm (levelAction ρ) (J'.subgroupOf J) (f : G → M) := by
  rw [levelFormsTrace, LinearMap.coe_restrict_apply]
  congr
  exact Subsingleton.elim _ _

/-- The trace $`(\operatorname{tr} f)(g) = \sum_{u J' \in J / J'} f(g \cdot u) \mid u^{-1}`,
computed with any choice of representatives $`s(x)` of the left cosets $`x` of {lean}`J'` in
{lean}`J`. -/
theorem levelFormsTrace_apply [Fintype (J ⧸ J'.subgroupOf J)]
    (f : levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ)
    (s : J ⧸ J'.subgroupOf J → J) (hs : ∀ x, (s x : J ⧸ J'.subgroupOf J) = x) (g : G) :
    (levelFormsTrace ρ Γ h f : G → M) g = ∑ x, ρ (op (s x)⁻¹) ((f : G → M) (g * s x)) := by
  rw [coe_levelFormsTrace_apply, relNorm_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← levelAction_apply]
  exact congrFun (apply_eq_apply_of_quotientGroup_mk_eq _
    (levelAction_apply_eq_self_of_mem f.property) ((QuotientGroup.out_eq' x).trans (hs x).symm)) g

/-- *Trace after restriction is multiplication by the index*:
$`\operatorname{tr} \circ \operatorname{res} = [J : J'] \cdot \operatorname{id}`. -/
@[simp]
theorem levelFormsTrace_levelFormsRes (f : ρ.levelForms Γ) :
    levelFormsTrace ρ Γ h (levelFormsRes ρ Γ h f) = J'.relIndex J • f := by
  let _ := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  refine Subtype.ext ?_
  rw [coe_levelFormsTrace_apply, coe_levelFormsRes_apply, Submodule.coe_smul_of_tower,
    relNorm_apply_of_forall_apply_eq _ (mem_levelForms_iff_levelAction.mp f.property).2,
    Subgroup.relIndex]

end Level

end Representation
