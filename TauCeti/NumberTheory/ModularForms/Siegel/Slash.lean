/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.GenusOne
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
import TauCeti.Algebra.Group.AutomorphyFactor.Map
import TauCeti.NumberTheory.ModularForms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Slash operators for Siegel modular forms

Let $`\rho : \operatorname{GL}_g(\mathbb{C}) \to \operatorname{GL}(V)` be a representation (the
weight). The positive similitude group $`\operatorname{GSp}^+_{2g}(\mathbb{R})` acts on functions
$`f : H_g \to V` on the Siegel upper half space by the *slash operator*
$`(f \mid_\rho \gamma)(\Omega) = \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)` for
$`\gamma = [[A, B], [C, D]]`, where $`C \Omega + D = j(\gamma, \Omega)` is the automorphy factor
({name}`TauCeti.SiegelUpperHalfSpace.autFactor`). The cocycle relation
$`j(\gamma \delta, \Omega) = j(\gamma, \delta \cdot \Omega) j(\delta, \Omega)` makes this a right
action, $`f \mid (\gamma \delta) = (f \mid \gamma) \mid \delta`, so it is a Mathlib
{name}`SlashAction` indexed by the representation, and Mathlib's notation $`f \mid[\rho] \gamma`
applies. It is the slash action {name}`TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor` of
the automorphy factors $`\rho \circ j`. The symplectic group $`\operatorname{Sp}_{2g}(\mathbb{R})`,
and through it every arithmetic subgroup, acts through its inclusion in
$`\operatorname{GSp}^+_{2g}(\mathbb{R})`. A Siegel modular form of weight $`\rho` for
$`\Gamma \le \operatorname{Sp}_{2g}(\mathbb{R})` is a holomorphic $`f` with
$`f \mid[\rho] \gamma = f` for $`\gamma \in \Gamma` and a growth condition.

Since $`-1` acts trivially on $`H_g` with automorphy factor $`-1`, the slash by $`-1` is the
value-wise action of $`\rho(-1)` ({forward}`TauCeti.SiegelModularForm.slash_of_coe_eq_neg_one`);
this is the source of the parity constraints on Siegel modular forms. For the scalar weight
$`\det^k` ({forward_lean}`TauCeti.detPowerRep ℂ g k`) the slash is
$`\det(C \Omega + D)^{-k} f(\gamma \cdot \Omega)`; it is multiplicative in the weight,
$`(f h) \mid_{k+l} \gamma = (f \mid_k \gamma) (h \mid_l \gamma)`, so products of invariant functions
of scalar weights $`k` and $`l` are invariant of weight $`k + l`.

For the Hecke operators the slash is twisted by a power of the multiplier $`\mu(\gamma)`:
$`f \mid_{\rho,e} \gamma = \mu(\gamma)^e (f \mid_\rho \gamma)`
({forward}`TauCeti.SiegelModularForm.multiplierSlash`). It is again a right action, it agrees with
$`f \mid_\rho \gamma` on $`\operatorname{Sp}_{2g}(\mathbb{R})`, and changing the exponent multiplies
it by a power of $`\mu(\gamma)`. In genus one, with $`\rho = \det^k` and $`e = k - 1`, it is
Mathlib's weight-$`k` slash $`f \mid[k] \gamma` of {lean}`GL (Fin 2) ℝ` on the upper half plane,
whose factor $`|\det \gamma|^{k-1}` is $`\mu(\gamma)^{k-1}`
({forward}`TauCeti.SiegelModularForm.multiplierSlash_detPowerRep_comp_symm`).

## Main definitions

* The instance
  $`\operatorname{SlashAction}(\operatorname{Representation}(\mathbb{C}, \operatorname{GL}(\operatorname{Fin}(g), \mathbb{C}), V), \operatorname{GSpPos}(\operatorname{Fin}(g), \mathbb{R}), H_g \to V)`,
  with {forward}`TauCeti.SiegelModularForm.slash_apply`, and the same action of
  {forward_lean (ns := TauCeti.SiegelModularForm)}`GLSymplectic (Fin g) ℝ`, with
  {forward}`TauCeti.SiegelModularForm.GLSymplectic_slash_apply`.
* {forward}`TauCeti.SiegelModularForm.multiplierSlash` ρ e γ f: the slash
  $`\mu(\gamma)^e (f \mid_\rho \gamma)` twisted by the $`e`-th power of the multiplier, with
  {forward}`TauCeti.SiegelModularForm.multiplierSlash_apply`.

## Main results

* {forward}`TauCeti.SiegelModularForm.smul_slash`,
  {forward}`TauCeti.SiegelModularForm.GLSymplectic_smul_slash`: the slash is complex-linear.
* {forward}`TauCeti.SiegelModularForm.slash_inclusion`: $`\operatorname{Sp}_{2g}(\mathbb{R})`
  slashes through $`\operatorname{GSp}^+_{2g}(\mathbb{R})`.
* {forward}`TauCeti.SiegelModularForm.slash_of_coe_eq_neg_one`,
  {forward}`TauCeti.SiegelModularForm.GLSymplectic_slash_of_coe_eq_neg_one`:
  $`f \mid_\rho (-1) = \rho(-1) \circ f`.
* {forward}`TauCeti.SiegelModularForm.slash_detPowerRep_apply` and
  {forward}`TauCeti.SiegelModularForm.mul_slash_detPowerRep`: the scalar-weight slash and its
  multiplicativity in the weight.
* {forward}`TauCeti.SiegelModularForm.multiplierSlash_mul`,
  {forward (full := TauCeti.SiegelModularForm.multiplierSlash_one)}`multiplierSlash_one`: the
  twisted slash is a right action;
  {forward (full := TauCeti.SiegelModularForm.multiplierSlash_inclusion)}`multiplierSlash_inclusion`:
  it is the slash on $`\operatorname{Sp}_{2g}(\mathbb{R})`;
  {forward (full := TauCeti.SiegelModularForm.multiplierSlash_exponent_add)}`multiplierSlash_exponent_add`:
  changing the exponent multiplies it by a power of $`\mu(\gamma)`.
* {forward}`TauCeti.SiegelModularForm.multiplierSlash_detPowerRep_comp_symm`: in genus one the
  twisted scalar slash is Mathlib's $`f \mid[k] \gamma`.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of modular
  forms*, Springer (2008), §§3, 16: the slash operators and their normalization for Hecke operators.
-/

public section

open Matrix UpperHalfPlane
open scoped ModularForm

namespace TauCeti.SiegelModularForm

open SiegelUpperHalfSpace

variable {g : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-! ### The slash action -/

/-- The *slash action* of $`\operatorname{GSp}^+_{2g}(\mathbb{R})` on functions $`f : H_g \to V` in
weight {name}`ρ`: $`(f \mid_\rho \gamma)(\Omega) = \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`.
-/
@[no_expose]
noncomputable instance : SlashAction (Representation ℂ (GL (Fin g) ℂ) V) (GSpPos (Fin g) ℝ)
    (SiegelUpperHalfSpace g → V) :=
  AutomorphicBundles.slashActionOfAutomorphyFactor fun ρ ↦ autFactor.map ρ.asGroupHom

/-- The value of a slashed function:
$`(f \mid_\rho \gamma)(\Omega) = \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`. -/
theorem slash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    (f ∣[ρ] γ) Ω = ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) := by
  rw [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply
    (fun ρ : Representation ℂ (GL (Fin g) ℂ) V ↦ autFactor.map ρ.asGroupHom)]
  simp [← map_inv, Units.smul_def, Representation.asGroupHom_apply]

/-- The slashed function is $`\Omega \mapsto \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`. -/
theorem slash_def (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) :
    f ∣[ρ] γ = fun Ω ↦ ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) :=
  funext (slash_apply ρ γ f)

/-- *The slash is complex-linear.* -/
@[simp]
theorem smul_slash (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GSpPos (Fin g) ℝ) (c : ℂ)
    (f : SiegelUpperHalfSpace g → V) : (c • f) ∣[ρ] γ = c • f ∣[ρ] γ :=
  AutomorphicBundles.slashActionOfAutomorphyFactor_map_smul
    (fun ρ : Representation ℂ (GL (Fin g) ℂ) V ↦ autFactor.map ρ.asGroupHom) ρ γ c f

/-- The slash action of the real symplectic group $`\operatorname{Sp}_{2g}(\mathbb{R})`, through its
inclusion in $`\operatorname{GSp}^+_{2g}(\mathbb{R})`. -/
noncomputable instance : SlashAction (Representation ℂ (GL (Fin g) ℂ) V)
    (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g → V) :=
  monoidHomSlashAction (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-- An element of $`\operatorname{Sp}_{2g}(\mathbb{R})` slashes as its image in
$`\operatorname{GSp}^+_{2g}(\mathbb{R})`. -/
@[simp]
theorem slash_inclusion (ρ : Representation ℂ (GL (Fin g) ℂ) V) (γ : GLSymplectic (Fin g) ℝ)
    (f : SiegelUpperHalfSpace g → V) :
    f ∣[ρ] Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ = f ∣[ρ] γ :=
  (rfl)

/-- The value of a function slashed by $`\gamma \in \operatorname{Sp}_{2g}(\mathbb{R})`:
$`(f \mid_\rho \gamma)(\Omega) = \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`. -/
theorem GLSymplectic_slash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    (γ : GLSymplectic (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    (f ∣[ρ] γ) Ω =
      ρ (autFactor (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ) Ω)⁻¹
        (f (γ • Ω)) := by
  rw [← slash_inclusion, slash_apply, inclusion_smul]

/-- *The slash by $`\operatorname{Sp}_{2g}(\mathbb{R})` is complex-linear.* -/
@[simp]
theorem GLSymplectic_smul_slash (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    (γ : GLSymplectic (Fin g) ℝ) (c : ℂ) (f : SiegelUpperHalfSpace g → V) :
    (c • f) ∣[ρ] γ = c • f ∣[ρ] γ := by
  rw [← slash_inclusion, smul_slash, slash_inclusion]

/-- *The slash by $`-1` is $`\rho(-1)`*: $`-1` fixes every point of $`H_g` and has automorphy factor
$`-1`, so $`(f \mid_\rho (-1))(\Omega) = \rho(-1)^{-1} f(\Omega) = \rho(-1) f(\Omega)`. -/
theorem slash_of_coe_eq_neg_one (ρ : Representation ℂ (GL (Fin g) ℂ) V) {γ : GSpPos (Fin g) ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = -1)
    (f : SiegelUpperHalfSpace g → V) : f ∣[ρ] γ = fun Ω ↦ ρ (-1) (f Ω) := by
  rw [← neg_one_smul ℝ] at hγ
  have hj (Ω : SiegelUpperHalfSpace g) : autFactor γ Ω = -1 :=
    Units.ext <| by
      rw [coe_autFactor_of_coe_eq_smul_one hγ, Units.val_neg, Units.val_one]
      simp
  funext Ω
  rw [slash_apply, hj, inv_neg_one, smul_eq_self_of_coe_eq_smul_one (neg_ne_zero.2 one_ne_zero) hγ]

/-- *The slash by $`-1 \in \operatorname{Sp}_{2g}(\mathbb{R})` is $`\rho(-1)`*:
$`(f \mid_\rho (-1))(\Omega) = \rho(-1) f(\Omega)`. -/
theorem GLSymplectic_slash_of_coe_eq_neg_one (ρ : Representation ℂ (GL (Fin g) ℂ) V)
    {γ : GLSymplectic (Fin g) ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = -1)
    (f : SiegelUpperHalfSpace g → V) : f ∣[ρ] γ = fun Ω ↦ ρ (-1) (f Ω) := by
  rw [← slash_inclusion]
  exact slash_of_coe_eq_neg_one ρ hγ f

/-! ### Scalar weight -/

/-- *The slash in scalar weight $`\det^k`*:
$`(f \mid_k \gamma)(\Omega) = \det(C \Omega + D)^{-k} f(\gamma \cdot \Omega)`. -/
theorem slash_detPowerRep_apply (k : ℤ) (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    (f ∣[detPowerRep ℂ g k] γ) Ω =
      (siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ)).det ^ (-k) *
        f (γ • Ω) := by
  rw [slash_apply, detPowerRep_apply]
  simp [GeneralLinearGroup.val_det_apply]

/-- *The scalar slash is multiplicative*:
$`(f h) \mid_{k + l} \gamma = (f \mid_k \gamma) (h \mid_l \gamma)`. -/
theorem mul_slash_detPowerRep (k l : ℤ) (γ : GSpPos (Fin g) ℝ)
    (f h : SiegelUpperHalfSpace g → ℂ) :
    (f * h) ∣[detPowerRep ℂ g (k + l)] γ =
      f ∣[detPowerRep ℂ g k] γ * h ∣[detPowerRep ℂ g l] γ := by
  have hj (Ω : SiegelUpperHalfSpace g) :
      (siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ)).det ≠ 0 :=
    (SiegelUpperHalfSpace.isUnit_det_siegelFactor γ Ω).ne_zero
  funext Ω
  simp only [Pi.mul_apply, slash_detPowerRep_apply, neg_add, zpow_add₀ (hj Ω)]
  ring

/-! ### The slash twisted by a power of the multiplier -/

section Multiplier

variable [NeZero g]

/-- The slash twisted by the {lean}`e`-th power of the multiplier,
$`(f \mid_{\rho,e} \gamma)(\Omega) = \mu(\gamma)^e \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`.
With $`e = \sum \lambda_i - g(g+1)/2` for the highest weight $`\lambda` of {name}`ρ` this is the
normalization of the Hecke operators; on $`\operatorname{Sp}_{2g}(\mathbb{R})` it is the slash
$`f \mid_\rho \gamma` ({forward}`TauCeti.SiegelModularForm.multiplierSlash_inclusion`). -/
noncomputable def multiplierSlash (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) : SiegelUpperHalfSpace g → V :=
  ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • f ∣[ρ] γ

/-- The twisted slash is $`\mu(\gamma)^e` times the slash. -/
theorem multiplierSlash_def (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ f = ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • f ∣[ρ] γ :=
  (rfl)

/-- The value of the twisted slash:
$`(f \mid_{\rho,e} \gamma)(\Omega) = \mu(\gamma)^e \rho(C \Omega + D)^{-1} f(\gamma \cdot \Omega)`.
-/
theorem multiplierSlash_apply (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) (Ω : SiegelUpperHalfSpace g) :
    multiplierSlash ρ e γ f Ω =
      ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e • ρ (autFactor γ Ω)⁻¹ (f (γ • Ω)) := by
  rw [multiplierSlash_def, Pi.smul_apply, slash_apply]

/-- The twisted slash by the identity is the identity. -/
@[simp]
theorem multiplierSlash_one (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (f : SiegelUpperHalfSpace g → V) : multiplierSlash ρ e 1 f = f := by
  simp [multiplierSlash_def]

/-- *The twisted slash is a right action*:
$`f \mid_{\rho,e} (\gamma \delta) = (f \mid_{\rho,e} \gamma) \mid_{\rho,e} \delta`. -/
theorem multiplierSlash_mul (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ δ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e (γ * δ) f = multiplierSlash ρ e δ (multiplierSlash ρ e γ f) := by
  simp only [multiplierSlash_def, SlashAction.slash_mul, smul_slash, map_mul, Units.val_mul,
    Complex.ofReal_mul, mul_zpow, mul_smul,
    smul_comm (((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e)]

/-- The twisted slash is additive. -/
@[simp]
theorem multiplierSlash_add (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f f' : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ (f + f') = multiplierSlash ρ e γ f + multiplierSlash ρ e γ f' := by
  simp [multiplierSlash_def]

/-- The twisted slash is complex-linear. -/
@[simp]
theorem multiplierSlash_smul (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GSpPos (Fin g) ℝ) (c : ℂ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e γ (c • f) = c • multiplierSlash ρ e γ f := by
  simp only [multiplierSlash_def, smul_slash, smul_comm c]

/-- *On $`\operatorname{Sp}_{2g}(\mathbb{R})` the twisted slash is the slash*, since symplectic
matrices have multiplier $`1`. -/
@[simp]
theorem multiplierSlash_inclusion (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e : ℤ)
    (γ : GLSymplectic (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ e (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ) f =
      f ∣[ρ] γ := by
  simp [multiplierSlash_def]

/-- *Changing the exponent scales the twisted slash by a power of the multiplier*:
$`f \mid_{\rho,e+e'} \gamma = \mu(\gamma)^{e'} (f \mid_{\rho,e} \gamma)`. -/
theorem multiplierSlash_exponent_add (ρ : Representation ℂ (GL (Fin g) ℂ) V) (e e' : ℤ)
    (γ : GSpPos (Fin g) ℝ) (f : SiegelUpperHalfSpace g → V) :
    multiplierSlash ρ (e + e') γ f =
      ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ^ e' • multiplierSlash ρ e γ f := by
  have hμ : ((GSpPos.multiplier (Fin g) ℝ γ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (GSpPos.multiplier_pos γ).ne'
  rw [multiplierSlash_def, multiplierSlash_def, zpow_add₀ hμ, mul_comm, mul_smul]

end Multiplier

/-! ### Genus one -/

/-- *In genus one the twisted scalar slash is Mathlib's slash*: for
$`\gamma \in \operatorname{GSp}^+_2(\mathbb{R})` and $`f : \mathbb{H} \to \mathbb{C}`, the slash
$`f \mid_{\det^k, k-1} \gamma` of {lean}`f` read on $`H_1` is Mathlib's weight-{lean}`k` slash
$`f \mid[k] \gamma` of {lean}`γ` read as a $`2 \times 2` matrix,
$`\det(\gamma)^{k-1} (c \tau + d)^{-k} f(\gamma \tau)`. -/
theorem multiplierSlash_detPowerRep_comp_symm (k : ℤ) (γ : GSpPos (Fin 1) ℝ)
    (f : UpperHalfPlane → ℂ) :
    multiplierSlash (detPowerRep ℂ 1 k) (k - 1) γ (f ∘ siegelUpperHalfSpaceOneEquiv.symm) =
      (f ∣[k] GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv
        (γ : GL (Fin 1 ⊕ Fin 1) ℝ)) ∘ siegelUpperHalfSpaceOneEquiv.symm := by
  have hdet := GSpPos.det_reindex_pos γ
  funext Ω
  simp only [Function.comp_apply, multiplierSlash_def, Pi.smul_apply, slash_detPowerRep_apply,
    smul_eq_mul, ModularForm.slash_apply_of_det_pos k hdet, GeneralLinearGroup.val_det_apply,
    abs_of_pos hdet, GSpPos.multiplier_eq_det_reindex, det_siegelFactor_eq_denom,
    siegelUpperHalfSpaceOneEquiv_symm_smul, coe_siegelUpperHalfSpaceOneEquiv_symm_apply]
  ring

end TauCeti.SiegelModularForm
