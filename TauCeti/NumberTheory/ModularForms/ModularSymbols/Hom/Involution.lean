/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Gamma1
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action
import TauCeti.NumberTheory.ModularForms.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# The involution at infinity and the signs of modular symbols

The matrix {forward_lean}`ι = !![-1, 0; 0, 1]` has determinant $`-1` and square $`1`. It acts on the
cusps by $`x \mapsto -x`, fixing $`0` and $`\infty`, and it lies in the monoid $`\Sigma_0(N)` of
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Basic` ({name}`HeckeRing.GL2.Sigma0.iota`). So
when $`\Sigma_0(N)` acts on the right on the coefficients $`V` through $`\operatorname{act}`, every
additive map $`\varphi : \Delta_0 \to V` has the slash
$`(\varphi \mid \iota)(D) = \varphi(\iota D) \mid \iota`, and
$`\varphi \mid \iota \mid \iota = \varphi`.

Conjugation by $`\iota` negates the off-diagonal entries of a matrix
({name}`Matrix.SpecialLinearGroup.conjJ` on $`\operatorname{SL}(2, \mathbb{Z})`). Let
$`\Gamma \le \Gamma_0(N)` be stable under it, as $`\Gamma_0(N)` and $`\Gamma_1(N)` are, and let
$`\operatorname{act}` extend the representation $`\rho` of $`\Gamma`
({name}`TauCeti.ModularSymbol.IsSlashExtension`). Then $`\iota \gamma = \gamma' \iota` with
$`\gamma' = \operatorname{conjJ}(\gamma) \in \Gamma`, so the slash by $`\iota` maps a modular symbol
$`\varphi \in \operatorname{Symb}_\Gamma(V)`, which is fixed by the slash of $`\Gamma`, to a modular
symbol: this is the *involution at infinity* $`\varphi \mapsto \varphi \mid \iota` of
$`\operatorname{Symb}_\Gamma(V)`. Since $`\iota \notin \operatorname{SL}(2, \mathbb{Z})`, it is not
one of the trivial slashes by $`\Gamma`.

At level $`\Gamma_0(N)` the involution commutes with the Hecke operators $`T_p` and $`U_q`: $`\iota`
commutes with {forward_lean}`!![p, 0; 0, 1]`, and {forward_lean}`!![1, b; 0, q] ι` lies in the right
coset of $`\Gamma_0(N)` of $`\iota \begin{pmatrix} 1 & -b \\ 0 & q \end{pmatrix}`, so conjugation by
$`\iota` permutes the terms of $`U_q` modulo $`\Gamma_0(N)`.

If $`2` is a unit in $`R`, the module of modular symbols is the direct sum of the
$`\pm1`-eigenspaces $`\operatorname{Symb}_\Gamma(V)^\pm` of $`\iota`, through
$`\varphi = (\varphi + \varphi \mid \iota) / 2 + (\varphi - \varphi \mid \iota) / 2`, and the Hecke
operators preserve each sign ({name}`Module.End.mapsTo_genEigenspace_of_comm`). Over an arbitrary
ring, the sum of the two eigenspaces contains $`2 \varphi` for every $`\varphi`
({name}`TauCeti.two_smul_mem_eigenspace_one_sup_eigenspace_neg_one`), but it need not be everything.

## Main results

* {forward}`TauCeti.ModularSymbol.slash_iota_slash_iota`:
  $`\varphi \mid \iota \mid \iota = \varphi`.
* {forward}`TauCeti.ModularSymbol.slash_iota_mem_symb`: for $`\Gamma \le \Gamma_0(N)` stable under
  {name (full := Matrix.SpecialLinearGroup.conjJ)}`conjJ`, the slash by $`\iota` preserves
  $`\operatorname{Symb}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.iotaSymb`: the involution at infinity of
  $`\operatorname{Symb}_\Gamma(V)`, involutive by
  {forward}`TauCeti.ModularSymbol.iotaSymb_involutive`.
* {forward}`TauCeti.ModularSymbol.heckeU_slash_iota`,
  {forward}`TauCeti.ModularSymbol.heckeT_slash_iota`: on $`\operatorname{Symb}_{\Gamma_0(N)}(V)`,
  $`U_q` and $`T_p` commute with $`\iota`, and
  {forward}`TauCeti.ModularSymbol.commute_iotaSymb_heckeUSymb`,
  {forward}`TauCeti.ModularSymbol.commute_iotaSymb_heckeTSymb`: the same for the endomorphisms of
  the modular symbols.
* {forward}`TauCeti.ModularSymbol.isCompl_eigenspace_iotaSymb`: if $`2` is a unit,
  $`\operatorname{Symb}_\Gamma(V)` is the direct sum of its plus and minus parts.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup MulOpposite CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

section CommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-! ### The slash by $`\iota` -/

/-- *$`\varphi \mid \iota \mid \iota = \varphi`*, since $`\iota^2 = 1`. -/
@[simp]
theorem slash_iota_slash_iota (φ : degreeZero ℤ →+ V) :
    slash act (Sigma0.iota N) (slash act (Sigma0.iota N) φ) = φ := by
  rw [slash_slash, Sigma0.iota_mul_iota, slash_one, LinearMap.id_apply]

/-- The slash by $`\iota` is an involution of the additive maps from $`\Delta_0` to $`V`. -/
theorem slash_iota_involutive : Function.Involutive (slash act (Sigma0.iota N)) :=
  slash_iota_slash_iota

/-! ### The involution on modular symbols -/

variable {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- *The slash by $`\iota` preserves the modular symbols* of a subgroup $`\Gamma \le \Gamma_0(N)`
stable under conjugation by $`\iota` ({name}`Matrix.SpecialLinearGroup.conjJ`), when {lean}`act`
extends the representation of {lean}`Γ`: $`\iota \gamma = \gamma' \iota` with
$`\gamma' = \operatorname{conjJ}(\gamma) \in \Gamma`, and $`\gamma'` fixes {lean}`φ`. -/
theorem slash_iota_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slash act (Sigma0.iota N) φ ∈ symb ρ :=
  (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ by
    simpa only [slashRep_op] using Sigma0.apply_iota_apply_eq (A := slashRep act) hΓι
      (fun _ ↦ slashRep_gamma0ToSigma0_eq_self hact hφ) γ.property

/-- *The involution at infinity* $`\varphi \mapsto \varphi \mid \iota` of the modular symbols
$`\operatorname{Symb}_\Gamma(V)`, for a subgroup $`\Gamma \le \Gamma_0(N)` stable under conjugation
by $`\iota` and a right action {lean}`act` of $`\Sigma_0(N)` extending the representation of
{lean}`Γ` ({name}`slash_iota_mem_symb`). It is involutive ({forward}`iotaSymb_involutive`); its
$`\pm1` eigenspaces are the plus and minus parts of $`\operatorname{Symb}_\Gamma(V)`. For
$`\Gamma_0(N)` and $`\Gamma_1(N)` the stability hypothesis {lean}`hΓι` is
{name}`TauCeti.conjJ_mem_Gamma0` and {name}`TauCeti.conjJ_mem_Gamma1`. -/
noncomputable def iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : Module.End R (symb ρ) :=
  (slash act (Sigma0.iota N)).restrict fun _ ↦ slash_iota_mem_symb hact hΓ hΓι

/-- The modular symbol {lean}`iotaSymb hact hΓ hΓι φ` is $`\varphi \mid \iota`. -/
@[simp]
theorem coe_iotaSymb_apply (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (φ : symb ρ) :
    (iotaSymb hact hΓ hΓι φ : degreeZero ℤ →+ V) = slash act (Sigma0.iota N) φ :=
  (rfl)

/-- The involution at infinity is involutive. -/
theorem iotaSymb_involutive (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : Function.Involutive (iotaSymb hact hΓ hΓι) := fun φ ↦
  Subtype.ext <| by simp

/-- The involution at infinity squares to the identity. -/
@[simp]
theorem iotaSymb_mul_self (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : iotaSymb hact hΓ hΓι * iotaSymb hact hΓ hΓι = 1 :=
  LinearMap.ext <| iotaSymb_involutive hact hΓ hΓι

/-! ### Commutation with the Hecke operators at level $`\Gamma_0(N)` -/

variable {ρ : Representation R (Gamma0 N) V}

/-- *$`U_q` commutes with $`\iota` on the modular symbols of level $`\Gamma_0(N)`*:
$`(\varphi \mid \iota) \mid U_q = (\varphi \mid U_q) \mid \iota`. The terms
$`\varphi \mid \begin{pmatrix} 1 & b \\ 0 & q \end{pmatrix} \mid \iota` and
$`\varphi \mid \iota \mid \begin{pmatrix} 1 & -b \\ 0 & q \end{pmatrix}` agree, since the two
matrices {forward_lean}`!![1, b; 0, q] ι` and $`\iota \begin{pmatrix} 1 & -b \\ 0 & q \end{pmatrix}`
lie in the same right coset of $`\Gamma_0(N)`. -/
theorem heckeU_slash_iota (hact : IsSlashExtension act ρ) (q : ℕ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) :
    heckeU act q (slash act (Sigma0.iota N) φ) = slash act (Sigma0.iota N) (heckeU act q φ) := by
  rw [heckeU_def, slashSum_apply, slashSum_apply, map_sum]
  -- For `q = 0` both sums are empty; otherwise reindex by `b ↦ -b` in `ℤ / q`.
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have : NeZero q := ⟨hq⟩
  refine Fintype.sum_equiv (Equiv.neg (Fin q)) _ _ fun b ↦ ?_
  obtain ⟨γ, hγ⟩ := Sigma0.exists_upperTri_mul_iota_eq (N := N) q (-b)
  rw [neg_neg] at hγ
  rw [Equiv.neg_apply, slash_slash _ (Sigma0.upperTri N q (-b)), hγ, ← slash_slash,
    slash_gamma0ToSigma0_eq_self hact hφ γ.property, slash_slash]

/-- *$`T_p` commutes with $`\iota` on the modular symbols of level $`\Gamma_0(N)`*:
$`(\varphi \mid \iota) \mid T_p = (\varphi \mid T_p) \mid \iota`. Besides the terms of $`U_p`,
$`T_p` has the term {lean}`!![p, 0; 0, 1]` when $`p \nmid N`, which commutes with $`\iota`. -/
theorem heckeT_slash_iota (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    heckeT act p (slash act (Sigma0.iota N) φ) = slash act (Sigma0.iota N) (heckeT act p φ) := by
  rw [heckeT_def, LinearMap.add_apply, LinearMap.add_apply, map_add, heckeU_slash_iota hact p hφ]
  congr 1
  split_ifs with hpN
  · rw [slash_slash, slash_slash, (Sigma0.commute_iota_scale _ _ _).eq]
  · simp

/-- *$`U_q` commutes with the involution at infinity* on $`\operatorname{Symb}_{\Gamma_0(N)}(V)`,
for a prime $`q \mid N`.
-/
theorem commute_iotaSymb_heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime]
    (hqN : q ∣ N) :
    Commute (iotaSymb hact le_rfl fun _ ↦ TauCeti.conjJ_mem_Gamma0) (heckeUSymb hact q hqN) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp [heckeU_slash_iota hact q φ.property]

/-- *$`T_p` commutes with the involution at infinity* on $`\operatorname{Symb}_{\Gamma_0(N)}(V)`,
for every prime {lean}`p`.
-/
theorem commute_iotaSymb_heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime] :
    Commute (iotaSymb hact le_rfl fun _ ↦ TauCeti.conjJ_mem_Gamma0) (heckeTSymb hact p) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp [heckeT_slash_iota hact p φ.property]

/-! ### Commutation with the diamond operators at level $`\Gamma_1(N)` -/

/-- The involution at infinity commutes with the diamond operators at level $`\Gamma_1(N)`,
since conjugation by the involution preserves the diamond label. -/
theorem commute_diamondSymb_iotaSymb (hact : IsSlashExtension act ρ) (d : (ZMod N)ˣ) :
    Commute (diamondSymb ρ d)
      (iotaSymb (hact.comp_inclusion (Gamma1_le_Gamma0 N)) (Gamma1_le_Gamma0 N)
        fun _ ↦ TauCeti.conjJ_mem_Gamma1) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_diamondSymb_eq_slash hact g hg,
    coe_iotaSymb_apply, coe_iotaSymb_apply,
    coe_diamondSymb_eq_slash hact _ ((Gamma0Map_conjJ g).trans hg),
    slash_slash, slash_slash, Sigma0.iota_mul_gamma0ToSigma0]

end CommSemiring

/-! ### The plus and minus parts -/

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- A modular symbol lies in the {lean}`s`-eigenspace of the involution at infinity iff
$`\varphi \mid \iota = s \varphi`; for $`s = 1` and $`s = -1` these are the plus and minus parts of
$`\operatorname{Symb}_\Gamma(V)`. -/
theorem mem_eigenspace_iotaSymb_iff (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {s : R} {φ : symb ρ} :
    φ ∈ (iotaSymb hact hΓ hΓι).eigenspace s ↔
      slash act (Sigma0.iota N) φ = s • (φ : degreeZero ℤ →+ V) := by
  rw [Module.End.mem_eigenspace_iff, ← Subtype.coe_inj, coe_iotaSymb_apply, Submodule.coe_smul]

/-- *The plus/minus decomposition*: if $`2` is a unit in {lean}`R`, the modular symbols
$`\operatorname{Symb}_\Gamma(V)` are the direct sum of the $`\pm1`-eigenspaces
$`\operatorname{Symb}_\Gamma(V)^\pm` of the involution at infinity. -/
theorem isCompl_eigenspace_iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (h2 : IsUnit (2 : R)) :
    IsCompl ((iotaSymb hact hΓ hΓι).eigenspace 1) ((iotaSymb hact hΓ hΓι).eigenspace (-1)) :=
  isCompl_eigenspace_one_neg_one h2 (iotaSymb_involutive hact hΓ hΓι)

end CommRing

end TauCeti.ModularSymbol
