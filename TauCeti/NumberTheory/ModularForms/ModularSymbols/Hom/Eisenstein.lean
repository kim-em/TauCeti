/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Involution
import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators and the involution on boundary and Eisenstein symbols

Let $`V` be an $`R`-module with a right action $`v \mapsto v \mid \delta` of the monoid
$`\Sigma_0(N)`, recorded as a representation $`\operatorname{act}` of $`\Sigma_0(N)^{mop}`, which
extends a representation $`\rho` of a subgroup $`\Gamma \le \Gamma_0(N)`
({name}`TauCeti.ModularSymbol.IsSlashExtension`). Besides the additive maps on the degree-zero
divisors $`\Delta_0`, the monoid $`\Sigma_0(N)` acts on the right on the functions
$`\psi : \mathbb{P}^1(\mathbb{Q}) \to V` on the cusps by the same formula,
$`(\psi \mid \delta)(c) = \psi(\delta c) \mid \delta`. The boundary symbols
$`\operatorname{BSymb}_\Gamma(V)`, the functions with $`\psi(\gamma c) = \rho(\gamma) (\psi c)`, are
exactly the functions fixed by the slash of every $`\gamma \in \Gamma`. Restriction to $`\Delta_0`
({name}`TauCeti.ModularSymbol.restrictDivisor`) intertwines the two slashes: on the path
$`\{b\} - \{a\}` both $`\psi \mid \delta` and the slash of the restriction of $`\psi` take the value
$`(\psi(\delta b) - \psi(\delta a)) \mid \delta`.

The coset arguments that make the Hecke operators preserve the modular symbols hold for every right
action of $`\Sigma_0(N)` ({name}`HeckeRing.GL2.Sigma0.apply_sum_apply_eq`,
{name}`HeckeRing.GL2.Sigma0.apply_iota_apply_eq`), so they apply to the functions on the cusps as
well: a sum $`\sum_i \psi \mid \delta_i` over representatives of the right cosets of a double coset
$`\Gamma g \Gamma` is again a boundary symbol, and so is $`\psi \mid \iota` when $`\Gamma` is stable
under conjugation by $`\iota`. Restricting to $`\Delta_0`, the *Eisenstein symbols*
$`\operatorname{Eis}_\Gamma(V)`, the restrictions of the boundary symbols, are stable under the
corresponding operators on modular symbols: at level $`\Gamma_0(N)`, under $`T_p` for every prime
$`p` and under $`U_q` for every prime $`q \mid N`, and, for $`\Gamma` stable under conjugation by
$`\iota`, under the involution at infinity. So these operators descend to the quotient
$`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V)`, which the connecting map to group
cohomology identifies with parabolic cohomology
({name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Parabolic")}`TauCeti.ModularSymbol.symbQuotEisEquiv`).

## Main definitions

* {forward}`TauCeti.ModularSymbol.cuspSlashRep`, applied to a right action of $`\Sigma_0(N)` on
  $`V`: the slash $`(\psi \mid \delta)(c) = \psi(\delta c) \mid \delta` of $`\Sigma_0(N)` on
  the functions $`\mathbb{P}^1(\mathbb{Q}) \to V`, as a representation of $`\Sigma_0(N)^{mop}`.

## Main results

* {forward}`TauCeti.ModularSymbol.restrictDivisor_cuspSlashRep`,
  {forward}`TauCeti.ModularSymbol.restrictDivisor_sum_cuspSlashRep`: restriction to $`\Delta_0`
  intertwines the slash on functions on the cusps, and its sums over finite families, with the slash
  and {name}`TauCeti.ModularSymbol.slashSum` on additive maps on $`\Delta_0`.
* {forward}`TauCeti.ModularSymbol.mem_bsymb_iff_cuspSlashRep_eq`: for $`\Gamma \le \Gamma_0(N)`, the
  boundary symbols are the functions on the cusps fixed by the slash of $`\Gamma`.
* {forward}`TauCeti.ModularSymbol.sum_cuspSlashRep_mem_bsymb`: the sum over the right cosets of a
  double coset $`\Gamma g \Gamma` preserves $`\operatorname{BSymb}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.slashSum_mem_eis`: the Hecke operator of such a double coset
  preserves $`\operatorname{Eis}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.heckeT_mem_eis`, {forward}`TauCeti.ModularSymbol.heckeU_mem_eis`:
  $`T_p` for every prime $`p` and $`U_q` for every prime $`q \mid N` preserve
  $`\operatorname{Eis}_{\Gamma_0(N)}(V)`.
* {forward}`TauCeti.ModularSymbol.slash_iota_mem_eis`: the slash by $`\iota` preserves
  $`\operatorname{Eis}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.comap_subtype_eis_le_comap_slashSumSymb`,
  {forward}`TauCeti.ModularSymbol.comap_subtype_eis_le_comap_heckeTSymb`,
  {forward}`TauCeti.ModularSymbol.comap_subtype_eis_le_comap_heckeUSymb`,
  {forward}`TauCeti.ModularSymbol.comap_subtype_eis_le_comap_iotaSymb`: the same stability for the
  Eisenstein symbols as a submodule of $`\operatorname{Symb}_\Gamma(V)`, the hypothesis of
  {name}`Submodule.mapQ` for the induced operators on
  $`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V)`.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
* G. Wiese, _Computational arithmetic of modular forms_, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Definition 1.5 (boundary symbols).
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### The slash on functions on the cusps -/

section AddCommMonoid

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-- *The slash of a function on the cusps by $`\delta \in \Sigma_0(N)`*:
$`(\psi \mid \delta)(c) = \psi(\delta c) \mid \delta`, where $`\delta` acts on the cusps by Möbius
transformations through $`\Sigma_0(N) \to \operatorname{GL}(2, \mathbb{Q})` and on {lean}`V` through
the right action {lean}`act`. It is a right action of $`\Sigma_0(N)`, recorded as a representation
of $`\Sigma_0(N)^{mop}`. -/
noncomputable def cuspSlashRep : Representation R (Sigma0 N)ᵐᵒᵖ (OnePoint ℚ → V) where
  toFun δ :=
    { toFun ψ c := act δ (ψ (Sigma0.toGL N δ.unop • c))
      map_add' ψ χ := by
        ext c
        simp
      map_smul' a ψ := by
        ext c
        simp }
  map_one' := by
    ext ψ c
    simp
  map_mul' δ ε := by
    ext ψ c
    simp [mul_smul]

/-- The value of $`\psi \mid \delta` at a cusp {lean}`c`. -/
@[simp]
theorem cuspSlashRep_apply (δ : Sigma0 N) (ψ : OnePoint ℚ → V) (c : OnePoint ℚ) :
    cuspSlashRep act (op δ) ψ c = act (op δ) (ψ (Sigma0.toGL N δ • c)) :=
  (rfl)

variable {act} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- *The boundary symbols are the functions on the cusps fixed by the slash of {lean}`Γ`*: for
$`\Gamma \le \Gamma_0(N)` and {lean}`act` extending {lean}`ρ`,
$`\psi \in \operatorname{BSymb}_\Gamma(V)` if and only if $`\psi \mid \gamma = \psi` for every
$`\gamma \in \Gamma`. -/
theorem mem_bsymb_iff_cuspSlashRep_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ψ : OnePoint ℚ → V} :
    ψ ∈ bsymb ρ ↔ ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ →
      cuspSlashRep act (op (gamma0ToSigma0 N γ)) ψ = ψ := by
  refine ⟨fun hψ γ hγ ↦ funext fun c ↦ ?_, fun h ↦ mem_bsymb_iff.mpr fun γ c ↦ ?_⟩
  · rw [cuspSlashRep_apply, Sigma0.toGL_gamma0ToSigma0, hact.apply_gamma0ToSigma0 γ hγ,
      apply_mapGL_smul hψ ⟨γ, hγ⟩ c, Representation.inv_self_apply]
  · have hc := congrFun (h ⟨γ, hΓ γ.property⟩ γ.property) c
    rw [cuspSlashRep_apply, Sigma0.toGL_gamma0ToSigma0,
      hact.apply_gamma0ToSigma0 _ γ.property] at hc
    rw [← hc, Representation.self_inv_apply]

/-- *The sum over the right cosets of a double coset preserves the boundary symbols.* If {lean}`δ`
is a finite family in $`\Sigma_0(N)` whose right cosets $`\Gamma \delta_i` are pairwise distinct and
cover the double coset $`\Gamma g \Gamma` in $`\operatorname{GL}(2, \mathbb{Q})`, then
$`\psi \mapsto \sum_i \psi \mid \delta_i` maps $`\operatorname{BSymb}_\Gamma(V)` to itself. -/
theorem sum_cuspSlashRep_mem_bsymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {ψ : OnePoint ℚ → V} (hψ : ψ ∈ bsymb ρ) :
    ∑ i, cuspSlashRep act (op (δ i)) ψ ∈ bsymb ρ :=
  (mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mpr fun _ hγ ↦
    Sigma0.apply_sum_apply_eq hΓ ((mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mp hψ) hcover hinj hγ

/-- *The slash by $`\iota` preserves the boundary symbols* of a subgroup $`\Gamma \le \Gamma_0(N)`
stable under conjugation by $`\iota` ({name}`Matrix.SpecialLinearGroup.conjJ`). -/
theorem cuspSlashRep_iota_mem_bsymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {ψ : OnePoint ℚ → V} (hψ : ψ ∈ bsymb ρ) :
    cuspSlashRep act (op (Sigma0.iota N)) ψ ∈ bsymb ρ :=
  (mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mpr fun _ hγ ↦
    Sigma0.apply_iota_apply_eq hΓι ((mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mp hψ) hγ

end AddCommMonoid

/-! ### Stability of the Eisenstein symbols -/

section AddCommGroup

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-- *Restriction to $`\Delta_0` intertwines the slashes*: the restriction of $`\psi \mid \delta` to
the degree-zero divisors is the slash by {lean}`δ` of the restriction of {lean}`ψ`. Both take the
value $`(\psi(\delta b) - \psi(\delta a)) \mid \delta` on the path $`\{b\} - \{a\}`. -/
theorem restrictDivisor_cuspSlashRep (δ : Sigma0 N) (ψ : OnePoint ℚ → V) :
    restrictDivisor R (cuspSlashRep act (op δ) ψ) = slash act δ (restrictDivisor R ψ) :=
  addMonoidHom_ext_divisor fun a b ↦ by simp [map_sub]

/-- *Restriction to $`\Delta_0` intertwines the sums of slashes*: the restriction of
$`\sum_i \psi \mid \delta_i` to the degree-zero divisors is {lean}`slashSum act δ` applied to the
restriction of {lean}`ψ`. -/
theorem restrictDivisor_sum_cuspSlashRep {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N)
    (ψ : OnePoint ℚ → V) :
    restrictDivisor R (∑ i, cuspSlashRep act (op (δ i)) ψ) =
      slashSum act δ (restrictDivisor R ψ) := by
  simp only [map_sum, restrictDivisor_cuspSlashRep, slashSum_apply]

variable {act} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- *The Hecke operator of a double coset preserves the Eisenstein symbols.* If {lean}`δ` is a
finite family in $`\Sigma_0(N)` whose right cosets $`\Gamma \delta_i` are pairwise distinct and
cover the double coset $`\Gamma g \Gamma` in $`\operatorname{GL}(2, \mathbb{Q})`, then
$`\varphi \mapsto \sum_i \varphi \mid \delta_i` maps $`\operatorname{Eis}_\Gamma(V)` to itself: it
sends the restriction of a boundary symbol $`\psi` to the restriction of the boundary symbol
$`\sum_i \psi \mid \delta_i`. -/
theorem slashSum_mem_eis (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) :
    slashSum act δ φ ∈ eis ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  rw [← restrictDivisor_sum_cuspSlashRep]
  exact restrictDivisor_mem_eis (sum_cuspSlashRep_mem_bsymb hact hΓ hcover hinj hψ)

/-- *The Hecke operator of a double coset preserves the Eisenstein symbols*, as a submodule of the
modular symbols $`\operatorname{Symb}_\Gamma(V)`: the hypothesis of {name}`Submodule.mapQ` for the
induced operator on $`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V)`. -/
theorem comap_subtype_eis_le_comap_slashSumSymb (hact : IsSlashExtension act ρ)
    (hΓ : Γ ≤ Gamma0 N) {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (slashSumSymb hact hΓ hcover hinj) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_slashSumSymb_apply] using
      slashSum_mem_eis hact hΓ hcover hinj (Submodule.mem_comap.mp hφ)

/-- *The slash by $`\iota` preserves the Eisenstein symbols* of a subgroup $`\Gamma \le \Gamma_0(N)`
stable under conjugation by $`\iota`: it sends the restriction of a boundary symbol $`\psi` to the
restriction of the boundary symbol $`\psi \mid \iota`. -/
theorem slash_iota_mem_eis (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) :
    slash act (Sigma0.iota N) φ ∈ eis ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  rw [← restrictDivisor_cuspSlashRep]
  exact restrictDivisor_mem_eis (cuspSlashRep_iota_mem_bsymb hact hΓ hΓι hψ)

/-- *The involution at infinity preserves the Eisenstein symbols*, as a submodule of the modular
symbols $`\operatorname{Symb}_\Gamma(V)`: the hypothesis of {name}`Submodule.mapQ` for the induced
involution of $`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V)`. -/
theorem comap_subtype_eis_le_comap_iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (iotaSymb hact hΓ hΓι) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_iotaSymb_apply] using
      slash_iota_mem_eis hact hΓ hΓι (Submodule.mem_comap.mp hφ)

/-! ### The Hecke operators at level $`\Gamma_0(N)` -/

variable {ρ : Representation R (Gamma0 N) V}

/-- *$`U_q` preserves the Eisenstein symbols of level $`\Gamma_0(N)`* for a prime $`q \mid N`. -/
theorem heckeU_mem_eis (hact : IsSlashExtension act ρ) {q : ℕ} [hq : Fact q.Prime] (hqN : q ∣ N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) : heckeU act q φ ∈ eis ρ := by
  rw [heckeU_def]
  exact slashSum_mem_eis hact le_rfl
    (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri hq.out hqN)
    (Sigma0.op_toGL_upperTri_smul_injective q) hφ

/-- *$`T_p` preserves the Eisenstein symbols of level $`\Gamma_0(N)`* for every prime {lean}`p`. -/
theorem heckeT_mem_eis (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) : heckeT act p φ ∈ eis ρ := by
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hpN]
    exact heckeU_mem_eis hact hpN hφ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpN
  rw [heckeT_eq_slashSum_of_coprime hcop]
  exact slashSum_mem_eis hact le_rfl
    (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri hp.out hcop)
    (Sigma0.op_toGL_elim_scale_upperTri_smul_injective hp.out hcop) hφ

/-- *$`U_q` preserves the Eisenstein symbols*, as a submodule of
$`\operatorname{Symb}_{\Gamma_0(N)}(V)`, for a prime $`q \mid N`: the hypothesis of
{name}`Submodule.mapQ` for the induced operator on
$`\operatorname{Symb}_{\Gamma_0(N)}(V) / \operatorname{Eis}_{\Gamma_0(N)}(V)`. -/
theorem comap_subtype_eis_le_comap_heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ)
    [Fact q.Prime] (hqN : q ∣ N) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (heckeUSymb hact q hqN) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_heckeUSymb_apply] using
      heckeU_mem_eis hact hqN (Submodule.mem_comap.mp hφ)

/-- *$`T_p` preserves the Eisenstein symbols*, as a submodule of
$`\operatorname{Symb}_{\Gamma_0(N)}(V)`, for every prime {lean}`p`: the hypothesis of
{name}`Submodule.mapQ` for the induced operator on
$`\operatorname{Symb}_{\Gamma_0(N)}(V) / \operatorname{Eis}_{\Gamma_0(N)}(V)`. -/
theorem comap_subtype_eis_le_comap_heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (heckeTSymb hact p) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_heckeTSymb_apply] using
      heckeT_mem_eis (p := p) hact (Submodule.mem_comap.mp hφ)

end AddCommGroup

end TauCeti.ModularSymbol
