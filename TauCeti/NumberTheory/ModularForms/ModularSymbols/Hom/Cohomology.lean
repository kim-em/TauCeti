/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular symbols and the first group cohomology

Let $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` act on an $`R`-module $`V` through a
representation $`\rho`. A modular symbol $`\varphi \in \operatorname{Symb}_\Gamma(V)` and a base
cusp $`x` give the function $`\gamma \mapsto \varphi(\{\gamma x\} - \{x\})` on $`\Gamma`, the value
of $`\varphi` on the path from $`x` to $`\gamma x`. Additivity of $`\varphi` on paths and its
equivariance give the cocycle identity
$`\varphi(\{\gamma \eta x\} - \{x\}) = \rho(\gamma) \varphi(\{\eta x\} - \{x\}) + \varphi(\{\gamma x\} - \{x\})`,
and moving the base cusp from $`x` to $`y` changes the cocycle by the coboundary of
$`\varphi(\{y\} - \{x\})`. So $`\varphi` has a class $`\delta(\varphi) \in H^1(\Gamma, V)`
independent of the base cusp. Up to sign, $`\delta` is the connecting map of
$`\operatorname{Hom}_{\Gamma}(-, V)` on the sequence
$`0 \to \Delta_0 \to \mathbb{Z}[\mathbb{P}^1(\mathbb{Q})] \to \mathbb{Z} \to 0`; it is built here
from the explicit cocycle, in Mathlib's degree-one group cohomology.

Together with the boundary symbols of
{module}`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary`, this gives the *boundary
exact sequence of modular symbols*
$`0 \to V^\Gamma \to \operatorname{BSymb}_\Gamma(V) \to \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V) \to \prod_c H^1(\Gamma_c, V)`,
exact for every subgroup $`\Gamma` and every representation $`V`, with no invertibility hypothesis.
The last map is the product of the restrictions to the stabilisers $`\Gamma_c` of the cusps $`c`.
Its kernel, the classes vanishing on every cusp stabiliser, is parabolic cohomology; the sequence
identifies it with the image of $`\delta`, and identifies the kernel of $`\delta` with the
Eisenstein symbols.

* The kernel of $`\delta` is $`\operatorname{Eis}_\Gamma(V)`: if
  $`\varphi(\{\gamma x\} - \{x\}) = \rho(\gamma) v - v`, then
  $`c \mapsto \varphi(\{c\} - \{x\}) + v` is a boundary symbol restricting to $`\varphi`.
* The image of $`\delta` is the kernel of the restrictions: moving the base point to a cusp $`c`
  shows that $`\delta(\varphi)` vanishes on $`\Gamma_c`; conversely, a cocycle that is a coboundary
  on every cusp stabiliser is the defect $`F(\gamma c) - \rho(\gamma) F(c)` of a function $`F` on
  the cusps ({name}`groupCohomology.exists_forall_apply_smul_eq_iff`), and $`F` restricts to a
  modular symbol with class $`\delta(F)` equal to the class of the cocycle.

Since the stabiliser of $`\gamma c` is the conjugate of the stabiliser of $`c`, it suffices to
restrict to one cusp in each $`\Gamma`-orbit; the statement here quantifies over all cusps.
Mathlib's group cohomology takes the scalars and the coefficients in the universe of the group, so
$`R` and $`V` live in {lean}`Type` here.

## Main definitions

* {forward_lean}`TauCeti.ModularSymbol.toCocycles₁ ρ x`: the cocycle
  $`\gamma \mapsto \varphi(\{\gamma x\} - \{x\})` of a modular symbol, for a base cusp $`x`.
* {forward_lean}`TauCeti.ModularSymbol.toH1 ρ`: the map
  $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)`.
* {forward_lean}`TauCeti.ModularSymbol.cuspStabilizer Γ c`: the stabiliser $`\Gamma_c` of a cusp
  $`c` in $`\Gamma`.

## Main results

* {forward}`TauCeti.ModularSymbol.toH1_eq_H1π_toCocycles₁`: $`\delta(\varphi)` is the class of the
  cocycle at every base cusp.
* {forward}`TauCeti.ModularSymbol.toH1_eq_zero_iff` and {forward}`TauCeti.ModularSymbol.ker_toH1`:
  exactness at $`\operatorname{Symb}_\Gamma(V)`, the kernel of $`\delta` is
  $`\operatorname{Eis}_\Gamma(V)`.
* {forward}`TauCeti.ModularSymbol.toH1_comp_bsymbRes`: $`\delta \circ \operatorname{res} = 0`.
* {forward}`TauCeti.ModularSymbol.range_bsymbRes_eq_ker_toH1`: exactness of
  $`\operatorname{BSymb}_\Gamma(V) \to \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)`, the image
  of $`\operatorname{res}` is the kernel of $`\delta`.
* {forward}`TauCeti.ModularSymbol.cuspStabilizer_smul_eq_map_conj`:
  $`\Gamma_{\gamma c} = \gamma \Gamma_c \gamma^{-1}`.
* {forward}`TauCeti.ModularSymbol.resNatTrans_app_toH1_eq_zero`: $`\delta(\varphi)` vanishes on
  every cusp stabiliser.
* {forward}`TauCeti.ModularSymbol.mem_range_toH1_iff`: exactness at $`H^1(\Gamma, V)`, a class is in
  the image of $`\delta` iff it restricts to zero on every cusp stabiliser.

## References

* G. Wiese, _Computational arithmetic of modular forms_, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Lemma 5.2, Proposition 4.14 and the proof of Proposition 6.7(a).
* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1.
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup OnePoint Representation groupCohomology
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

attribute [local instance] cuspMulAction

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}

/-! ### The cocycle of a modular symbol -/

section Cocycle

variable (ρ : Representation R Γ V)

/-- *The cocycle of a modular symbol* at the base cusp {lean}`x`: the one-cocycle
$`\gamma \mapsto \varphi(\{\gamma x\} - \{x\})` of {lean}`Γ` with values in {lean}`V`, the value of
$`\varphi` on the path from {lean}`x` to $`\gamma x`. Its class in $`H^1(\Gamma, V)` does not depend
on {lean}`x` ({forward}`TauCeti.ModularSymbol.toH1_eq_H1π_toCocycles₁`). -/
noncomputable def toCocycles₁ (x : OnePoint ℚ) : symb ρ →ₗ[R] cocycles₁ (Rep.of ρ) where
  toFun φ := ⟨fun γ ↦ (φ : degreeZero ℤ →+ V) (divisor ℤ x (mapGL ℚ (γ : SL(2, ℤ)) • x)), by
    refine (mem_cocycles₁_iff _).2 fun γ η ↦ ?_
    -- The path from `x` to `γ η x` passes through `γ x`, and its second leg is `γ` applied to
    -- the path from `x` to `η x`.
    rw [Subgroup.coe_mul, map_mul, mul_smul,
      ← divisor_add_divisor (R := ℤ) x (mapGL ℚ (γ : SL(2, ℤ)) • x), map_add,
      apply_divisor_smul φ.property, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ρ}

@[simp]
theorem toCocycles₁_apply (x : OnePoint ℚ) (φ : symb ρ) (γ : Γ) :
    toCocycles₁ ρ x φ γ = (φ : degreeZero ℤ →+ V) (divisor ℤ x (mapGL ℚ (γ : SL(2, ℤ)) • x)) :=
  (rfl)

/-- Moving the base cusp from {lean}`x` to {lean}`y` changes the cocycle of a modular symbol by the
coboundary of $`\varphi(\{y\} - \{x\})`. -/
theorem toCocycles₁_sub_toCocycles₁ (x y : OnePoint ℚ) (φ : symb ρ) :
    ⇑(toCocycles₁ ρ y φ) - ⇑(toCocycles₁ ρ x φ) = fun γ ↦
      ρ γ ((φ : degreeZero ℤ →+ V) (divisor ℤ x y)) - (φ : degreeZero ℤ →+ V) (divisor ℤ x y) := by
  funext γ
  -- `{γ y} - {y} = ({γ y} - {γ x}) + ({γ x} - {x}) + ({x} - {y})`.
  have h : divisor ℤ y (mapGL ℚ (γ : SL(2, ℤ)) • y) =
      divisor ℤ (mapGL ℚ (γ : SL(2, ℤ)) • x) (mapGL ℚ (γ : SL(2, ℤ)) • y) +
        divisor ℤ x (mapGL ℚ (γ : SL(2, ℤ)) • x) - divisor ℤ x y := by
    rw [sub_eq_add_neg, neg_divisor, add_comm (divisor ℤ _ _), divisor_add_divisor, add_comm,
      divisor_add_divisor]
  simp only [Pi.sub_apply, toCocycles₁_apply, h, map_sub, map_add, apply_divisor_smul φ.property]
  abel

end Cocycle

/-! ### The map to $`H^1(\Gamma, V)` -/

section ToH1

variable (ρ : Representation R Γ V)

/-- *The map $`\delta : \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)`* sending a modular symbol
$`\varphi` to the class of the cocycle $`\gamma \mapsto \varphi(\{\gamma x\} - \{x\})`. The class
does not depend on the base cusp $`x` ({forward}`TauCeti.ModularSymbol.toH1_eq_H1π_toCocycles₁`);
the definition uses $`x = \infty`. -/
noncomputable def toH1 : symb ρ →ₗ[R] H1 (Rep.of ρ) :=
  (H1π (Rep.of ρ)).hom ∘ₗ toCocycles₁ ρ ∞

variable {ρ}

/-- $`\delta(\varphi)` is the class of the cocycle $`\gamma \mapsto \varphi(\{\gamma x\} - \{x\})`
for every base cusp {lean}`x`. -/
theorem toH1_eq_H1π_toCocycles₁ (x : OnePoint ℚ) (φ : symb ρ) :
    toH1 ρ φ = H1π (Rep.of ρ) (toCocycles₁ ρ x φ) := by
  refine ((H1π_eq_iff _ _).2 ?_).symm
  rw [toCocycles₁_sub_toCocycles₁]
  exact ⟨_, funext fun γ ↦ d₀₁_hom_apply _ _ γ⟩

/-- *Exactness at $`\operatorname{Symb}_\Gamma(V)`*: a modular symbol has zero class in
$`H^1(\Gamma, V)` iff it is an Eisenstein symbol. -/
theorem toH1_eq_zero_iff (φ : symb ρ) : toH1 ρ φ = 0 ↔ (φ : degreeZero ℤ →+ V) ∈ eis ρ := by
  rw [toH1_eq_H1π_toCocycles₁ ∞, H1π_eq_zero_iff, mem_eis_iff]
  constructor
  · -- If `φ({γ ∞} - {∞}) = ρ(γ) v - v`, then `c ↦ φ({c} - {∞}) + v` is a boundary symbol.
    rintro ⟨v, hv⟩
    have hv' (γ : Γ) : (φ : degreeZero ℤ →+ V) (divisor ℤ ∞ (mapGL ℚ (γ : SL(2, ℤ)) • ∞)) =
        ρ γ v - v := by
      rw [← toCocycles₁_apply, ← hv, d₀₁_hom_apply]
    refine ⟨fun c ↦ (φ : degreeZero ℤ →+ V) (divisor ℤ ∞ c) + v, mem_bsymb_iff.2 fun γ c ↦ ?_,
      addMonoidHom_ext_divisor fun a b ↦ ?_⟩
    · rw [← divisor_add_divisor (R := ℤ) ∞ (mapGL ℚ (γ : SL(2, ℤ)) • ∞), map_add,
        apply_divisor_smul φ.property, hv', map_add]
      abel
    · rw [restrictDivisor_divisor, ← divisor_add_divisor (R := ℤ) a ∞ b,
        ← neg_divisor (R := ℤ) ∞ a, map_add, map_neg]
      abel
  · -- The cocycle of the restriction of `ψ` is the coboundary of `ψ ∞`.
    rintro ⟨ψ, hψ, hφ⟩
    refine ⟨ψ ∞, funext fun γ ↦ ?_⟩
    rw [d₀₁_hom_apply, toCocycles₁_apply, ← hφ, restrictDivisor_divisor, apply_mapGL_smul hψ]

/-- *Exactness at $`\operatorname{Symb}_\Gamma(V)`*: the kernel of
$`\delta : \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)` is $`\operatorname{Eis}_\Gamma(V)`. -/
theorem ker_toH1 : LinearMap.ker (toH1 ρ) = (eis ρ).comap (symb ρ).subtype := by
  ext φ
  exact toH1_eq_zero_iff φ

variable (ρ) in
/-- $`\delta \circ \operatorname{res} = 0`: the restriction of a boundary symbol has zero class in
$`H^1(\Gamma, V)`. -/
theorem toH1_comp_bsymbRes : toH1 ρ ∘ₗ bsymbRes ρ = 0 :=
  LinearMap.ext fun ψ ↦ (toH1_eq_zero_iff _).2 <| by
    rw [coe_bsymbRes]
    exact restrictDivisor_mem_eis ψ.property

variable (ρ) in
/-- *Exactness of
$`\operatorname{BSymb}_\Gamma(V) \to \operatorname{Symb}_\Gamma(V) \to H^1(\Gamma, V)`*: the image
of the restriction map is the kernel of $`\delta`. -/
theorem range_bsymbRes_eq_ker_toH1 : LinearMap.range (bsymbRes ρ) = LinearMap.ker (toH1 ρ) := by
  rw [ker_toH1, ← map_subtype_range_bsymbRes,
    Submodule.comap_map_eq_of_injective (symb ρ).injective_subtype]

end ToH1

/-! ### Restriction to the cusp stabilisers -/

section CuspStabilizer

/-- *The stabiliser $`\Gamma_c` of a cusp* $`c \in \mathbb{P}^1(\mathbb{Q})` in a subgroup
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`: the elements of {lean}`Γ` fixing {lean}`c` under the
Möbius action, as a subgroup of {lean}`Γ`. -/
def cuspStabilizer (Γ : Subgroup SL(2, ℤ)) (c : OnePoint ℚ) : Subgroup Γ :=
  (MulAction.stabilizer (GL (Fin 2) ℚ) c).comap ((mapGL ℚ).comp Γ.subtype)

@[simp]
theorem mem_cuspStabilizer_iff {c : OnePoint ℚ} {γ : Γ} :
    γ ∈ cuspStabilizer Γ c ↔ mapGL ℚ (γ : SL(2, ℤ)) • c = c :=
  Iff.rfl

/-- For the Möbius action on cusps, the action stabilizer is the cusp stabilizer. -/
theorem stabilizer_eq_cuspStabilizer (c : OnePoint ℚ) :
    MulAction.stabilizer Γ c = cuspStabilizer Γ c := by
  ext γ
  simp only [MulAction.mem_stabilizer_iff, MulAction.compHom_smul_def,
    MonoidHom.comp_apply, Subgroup.coe_subtype, mem_cuspStabilizer_iff]

section

variable {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W]
  (ρ : Representation S Γ W)

/-- The coefficient action identifies cusp invariants with stabilizer fixed points. -/
def cuspFixedPointsEquivInvariants (x : OnePoint ℚ) :
    letI : MulAction Γ W := MulAction.compHom W ρ
    MulAction.fixedPoints (MulAction.stabilizer Γ x) W ≃
      invariants (ρ.comp (cuspStabilizer Γ x).subtype) := by
  letI : MulAction Γ W := MulAction.compHom W ρ
  exact Equiv.subtypeEquivRight fun v ↦ by
    rw [stabilizer_eq_cuspStabilizer]
    simp only [MulAction.mem_fixedPoints, mem_invariants, Subtype.forall,
      Subgroup.smul_def, MulAction.compHom_smul_def, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Module.End.smul_def]

@[simp]
theorem coe_cuspFixedPointsEquivInvariants_apply (x : OnePoint ℚ) :
    letI : MulAction Γ W := MulAction.compHom W ρ
    ∀ v : MulAction.fixedPoints (MulAction.stabilizer Γ x) W,
      (cuspFixedPointsEquivInvariants ρ x v : W) = v :=
  (fun _ ↦ rfl)

@[simp]
theorem coe_cuspFixedPointsEquivInvariants_symm_apply (x : OnePoint ℚ)
    (v : invariants (ρ.comp (cuspStabilizer Γ x).subtype)) :
    ((cuspFixedPointsEquivInvariants ρ x).symm v : W) = v :=
  (rfl)

end

/-- The stabiliser of the cusp $`\gamma c` is the conjugate $`\gamma \Gamma_c \gamma^{-1}` of the
stabiliser of {lean}`c`. -/
theorem cuspStabilizer_smul_eq_map_conj (γ : Γ) (c : OnePoint ℚ) :
    cuspStabilizer Γ (mapGL ℚ (γ : SL(2, ℤ)) • c) =
      (cuspStabilizer Γ c).map (MulAut.conj γ).toMonoidHom := by
  ext η
  rw [Subgroup.mem_map_equiv]
  simp [mul_smul, inv_smul_eq_iff]

variable {ρ : Representation R Γ V}

/-- The class $`\delta(\varphi)` restricts to zero on every cusp stabiliser $`\Gamma_c`: with base
cusp {lean}`c`, the cocycle $`\gamma \mapsto \varphi(\{\gamma c\} - \{c\})` vanishes on $`\Gamma_c`.
-/
theorem resNatTrans_app_toH1_eq_zero (c : OnePoint ℚ) (φ : symb ρ) :
    (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) (toH1 ρ φ) = 0 := by
  rw [toH1_eq_H1π_toCocycles₁ c, resNatTrans_app_H1π_eq_zero_iff]
  exact ⟨0, fun γ hγ ↦ by rw [toCocycles₁_apply, mem_cuspStabilizer_iff.1 hγ]; simp⟩

/-- *Exactness at $`H^1(\Gamma, V)`* of the boundary exact sequence: a class in $`H^1(\Gamma, V)` is
$`\delta(\varphi)` for a modular symbol $`\varphi` iff it restricts to zero on the stabiliser
$`\Gamma_c` of every cusp $`c`. A cocycle that is a coboundary on every cusp stabiliser is the
defect $`F(\gamma c) - \rho(\gamma) F(c)` of a function $`F` on the cusps, and its class is
$`\delta` of the restriction of $`F` to the degree-zero divisors. -/
theorem mem_range_toH1_iff (y : H1 (Rep.of ρ)) :
    y ∈ LinearMap.range (toH1 ρ) ↔
      ∀ c : OnePoint ℚ, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, rfl⟩ c
    exact resNatTrans_app_toH1_eq_zero c φ
  induction y using H1_induction_on with | h f => ?_
  -- Integrate the cocycle along the action of `Γ` on the cusps through `mapGL ℚ`, whose
  -- stabilisers are the cusp stabilisers `Γ_c`.
  obtain ⟨F, hF⟩ := (exists_forall_apply_smul_eq_iff (X := OnePoint ℚ) f).2 fun c ↦ by
    obtain ⟨v, hv⟩ := (resNatTrans_app_H1π_eq_zero_iff _ f).1 (h c)
    exact ⟨v, fun γ hγ ↦ hv γ (by rwa [stabilizer_eq_cuspStabilizer] at hγ)⟩
  have hF' (γ : Γ) (c : OnePoint ℚ) :
      F (mapGL ℚ (γ : SL(2, ℤ)) • c) = ρ γ (F c) + f γ := by
    simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype]
      using hF γ c
  -- The restriction of `F` to `Δ₀` is a modular symbol whose cocycle differs from `f` by the
  -- coboundary of `F ∞`.
  refine ⟨⟨restrictDivisor R F, mem_symb_iff_divisor.2 fun γ a b ↦ ?_⟩, ?_⟩
  · rw [restrictDivisor_divisor, restrictDivisor_divisor, hF', hF', map_sub]
    abel
  rw [toH1_eq_H1π_toCocycles₁ ∞, H1π_eq_iff]
  refine ⟨F ∞, funext fun γ ↦ ?_⟩
  rw [d₀₁_hom_apply, Pi.sub_apply, toCocycles₁_apply, restrictDivisor_divisor, hF']
  abel

end CuspStabilizer

end TauCeti.ModularSymbol
