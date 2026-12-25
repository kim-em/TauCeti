/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Parabolic cohomology and modular symbols modulo Eisenstein symbols

Let $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` act on an $`R`-module $`V` through a
representation $`\rho`. The *parabolic cohomology* $`H^1_{\mathrm{par}}(\Gamma, V)` is the submodule
of $`H^1(\Gamma, V)` of the classes whose restriction to the stabiliser $`\Gamma_c` of every cusp
$`c \in \mathbb{P}^1(\mathbb{Q})` vanishes; on cocycles, a cocycle represents a parabolic class iff
it is a coboundary on each cusp stabiliser, with a coboundary depending on the cusp. This is the
cohomological target of the Eichler–Shimura isomorphism: a cusp form of weight $`k + 2` and level
$`\Gamma` gives a parabolic class with coefficients in the binary forms of degree $`k`.

Since $`\Gamma_{\gamma c} = \gamma \Gamma_c \gamma^{-1}`
({name}`TauCeti.ModularSymbol.cuspStabilizer_smul_eq_map_conj`) and a class restricts to zero on a
subgroup iff it restricts to zero on its conjugates
({name}`groupCohomology.resNatTrans_app_map_conj_eq_zero_iff`), it suffices to test one cusp in each
$`\Gamma`-orbit, so $`H^1_{\mathrm{par}}(\Gamma, V)` is the kernel of
$`H^1(\Gamma, V) \to \prod_c H^1(\Gamma_c, V)` for any choice of orbit representatives $`c`.

The boundary exact sequence of modular symbols
({module}`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology`) identifies the image of
the connecting map $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)` with
$`H^1_{\mathrm{par}}(\Gamma, V)` and its kernel with the Eisenstein symbols
$`\operatorname{Eis}_\Gamma(V)`. Hence $`\delta` induces an isomorphism
$`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V) \simeq H^1_{\mathrm{par}}(\Gamma, V)`,
for every subgroup $`\Gamma` and every representation $`V`, with no invertibility hypothesis. For
the full modular group with trivial coefficients both sides vanish.

## Main definitions

* {forward}`TauCeti.ModularSymbol.parabolicH1` ρ: the parabolic cohomology
  $`H^1_{\mathrm{par}}(\Gamma, V)`.
* {forward}`TauCeti.ModularSymbol.toParabolicH1` ρ: the map
  $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1_{\mathrm{par}}(\Gamma, V)`.
* {forward}`TauCeti.ModularSymbol.symbQuotEisEquiv` ρ: the isomorphism
  $`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V) \simeq H^1_{\mathrm{par}}(\Gamma, V)`
  induced by $`\delta`.

## Main results

* {forward}`TauCeti.ModularSymbol.H1π_mem_parabolicH1_iff`: the class of a cocycle is parabolic iff
  the cocycle is a coboundary on every cusp stabiliser.
* {forward}`TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`: one cusp in each
  $`\Gamma`-orbit suffices.
* {forward}`TauCeti.ModularSymbol.range_toH1`: the image of $`\delta` is
  $`H^1_{\mathrm{par}}(\Gamma, V)`.
* {forward}`TauCeti.ModularSymbol.ker_toParabolicH1` and
  {forward}`TauCeti.ModularSymbol.toParabolicH1_surjective`:
  $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1_{\mathrm{par}}(\Gamma, V)` is surjective with
  kernel $`\operatorname{Eis}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.parabolicH1_eq_bot_of_isTrivial`:
  $`H^1_{\mathrm{par}}(\operatorname{SL}(2, \mathbb{Z}), V) = 0` for a trivial action.

## Implementation notes

Following Wiese, Proposition 4.14, the parabolic condition asks that each restriction is a
coboundary. Wiese's Definition 6.12 instead asks for a cocycle whose restrictions to the cusp
stabilisers are zero as cocycles; the two predicates on cocycles are different, and only the
former is invariant under adding a coboundary.

## References

* G. Wiese, _Computational arithmetic of modular forms_, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Proposition 4.14, Theorem 5.9 (the homological counterpart) and Definition 6.12.
* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
-/

public section

open Matrix.SpecialLinearGroup OnePoint Representation groupCohomology
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}

/-! ### Parabolic cohomology -/

section ParabolicH1

variable (ρ : Representation R Γ V)

/-- *Parabolic cohomology* $`H^1_{\mathrm{par}}(\Gamma, V)`: the classes in $`H^1(\Gamma, V)` whose
restriction to the stabiliser $`\Gamma_c` of every cusp $`c \in \mathbb{P}^1(\mathbb{Q})` vanishes.
One cusp in each {lean}`Γ`-orbit suffices
({forward}`TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`). -/
noncomputable def parabolicH1 : Submodule R (H1 (Rep.of ρ)) :=
  ⨅ c : OnePoint ℚ,
    LinearMap.ker ((resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ)).hom

variable {ρ}

/-- A class is parabolic iff its restriction to the stabiliser of every cusp vanishes. -/
@[simp]
theorem mem_parabolicH1_iff {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  simp only [parabolicH1, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The class of a cocycle {lean}`f` is parabolic iff, for every cusp $`c`, {lean}`f` is a
coboundary $`\gamma \mapsto \rho(\gamma) v - v` on the stabiliser $`\Gamma_c`, for some $`v`
depending on $`c`. -/
theorem H1π_mem_parabolicH1_iff (f : cocycles₁ (Rep.of ρ)) :
    H1π (Rep.of ρ) f ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, ∃ v : V, ∀ γ ∈ cuspStabilizer Γ c, ρ γ v - v = f γ := by
  rw [mem_parabolicH1_iff]
  exact forall_congr' fun c ↦ resNatTrans_app_H1π_eq_zero_iff (Rep.of ρ) f

/-- *One cusp in each orbit suffices.* If every {lean}`Γ`-orbit of cusps meets {lean}`s`, a class is
parabolic iff its restriction to the stabiliser of every cusp in {lean}`s` vanishes. -/
theorem mem_parabolicH1_iff_of_forall_exists_smul_mem {s : Set (OnePoint ℚ)}
    (hs : ∀ c : OnePoint ℚ, ∃ γ : Γ, mapGL ℚ (γ : SL(2, ℤ)) • c ∈ s) {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c ∈ s, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  refine ⟨fun h c _ ↦ mem_parabolicH1_iff.1 h c, fun h ↦ mem_parabolicH1_iff.2 fun c ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hs c
  rw [← resNatTrans_app_map_conj_eq_zero_iff _ γ, ← cuspStabilizer_smul_eq_map_conj]
  exact h _ hγ

end ParabolicH1

/-! ### Modular symbols modulo Eisenstein symbols -/

section SymbQuotEis

variable (ρ : Representation R Γ V)

/-- *The image of $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)` is the parabolic
cohomology* $`H^1_{\mathrm{par}}(\Gamma, V)`. -/
theorem range_toH1 : LinearMap.range (toH1 ρ) = parabolicH1 ρ := by
  ext y
  rw [mem_range_toH1_iff, mem_parabolicH1_iff]

variable {ρ} in
/-- The class $`\delta(\varphi)` of a modular symbol is parabolic. -/
theorem toH1_mem_parabolicH1 (φ : symb ρ) : toH1 ρ φ ∈ parabolicH1 ρ :=
  range_toH1 ρ ▸ LinearMap.mem_range_self _ φ

/-- *The map $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1_{\mathrm{par}}(\Gamma, V)`*: the class
of a modular symbol, as an element of the parabolic cohomology. -/
noncomputable def toParabolicH1 : symb ρ →ₗ[R] parabolicH1 ρ :=
  (toH1 ρ).codRestrict (parabolicH1 ρ) toH1_mem_parabolicH1

@[simp]
theorem coe_toParabolicH1_apply (φ : symb ρ) : (toParabolicH1 ρ φ : H1 (Rep.of ρ)) = toH1 ρ φ :=
  LinearMap.codRestrict_apply _ _ _

/-- Every parabolic class is the class $`\delta(\varphi)` of a modular symbol $`\varphi`. -/
theorem toParabolicH1_surjective : Function.Surjective (toParabolicH1 ρ) := by
  rw [← LinearMap.range_eq_top, toParabolicH1, LinearMap.range_codRestrict, range_toH1,
    Submodule.comap_subtype_self]

/-- The kernel of $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1_{\mathrm{par}}(\Gamma, V)` is the
module $`\operatorname{Eis}_\Gamma(V)` of Eisenstein symbols. -/
theorem ker_toParabolicH1 :
    LinearMap.ker (toParabolicH1 ρ) = (eis ρ).comap (symb ρ).subtype := by
  rw [toParabolicH1, LinearMap.ker_codRestrict, ker_toH1]

/-- *Modular symbols modulo Eisenstein symbols are parabolic cohomology*: $`\delta` induces an
isomorphism
$`\operatorname{Symb}_\Gamma(V) / \operatorname{Eis}_\Gamma(V) \simeq H^1_{\mathrm{par}}(\Gamma, V)`,
for every subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` and every representation
{lean}`V`, with no invertibility hypothesis. -/
noncomputable def symbQuotEisEquiv :
    (symb ρ ⧸ (eis ρ).comap (symb ρ).subtype) ≃ₗ[R] parabolicH1 ρ :=
  (Submodule.quotEquivOfEq _ _ (ker_toParabolicH1 ρ).symm).trans
    ((toParabolicH1 ρ).quotKerEquivOfSurjective (toParabolicH1_surjective ρ))

@[simp]
theorem symbQuotEisEquiv_mk (φ : symb ρ) :
    symbQuotEisEquiv ρ (Submodule.Quotient.mk φ) = toParabolicH1 ρ φ := by
  rw [symbQuotEisEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end SymbQuotEis

/-- *Parabolic cohomology of the full modular group with trivial coefficients vanishes*:
$`H^1_{\mathrm{par}}(\operatorname{SL}(2, \mathbb{Z}), V) = 0` for the trivial action. -/
theorem parabolicH1_eq_bot_of_isTrivial (ρ : Representation R (⊤ : Subgroup SL(2, ℤ)) V)
    [ρ.IsTrivial] : parabolicH1 ρ = ⊥ := by
  rw [← range_toH1, LinearMap.range_eq_bot]
  refine LinearMap.ext fun φ ↦ ?_
  have hφ : φ = 0 := Subtype.ext <| by simpa [symb_trivial_eq_bot] using φ.property
  rw [hφ, map_zero, LinearMap.zero_apply]

end TauCeti.ModularSymbol
