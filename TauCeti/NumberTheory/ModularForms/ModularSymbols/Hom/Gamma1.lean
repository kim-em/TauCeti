/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Diamond
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Hecke
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Gamma0Conjugation
import TauCeti.RingTheory.Coprime.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators on modular symbols of level $`\Gamma_1(N)`

Let $`V` be an $`R`-module with a right action $`v \mapsto v \mid \delta` of the monoid
$`\Sigma_0(N)` ({forward_lean}`HeckeRing.GL2.Sigma0 N`), recorded as a representation
$`\operatorname{act}` of $`\Sigma_0(N)^{mop}`, extending a representation $`\rho` of $`\Gamma_0(N)`
({name}`TauCeti.ModularSymbol.IsSlashExtension`, applied to $`\operatorname{act}` and $`\rho`).
This file builds the Hecke operators on the modular symbols $`\operatorname{Symb}_{\Gamma_1(N)}(V)`
for the restriction of $`\rho` to $`\Gamma_1(N)`.

For a prime $`p \nmid N` the double coset $`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)` is
the disjoint union of the $`p` right cosets of {forward_lean}`!![1, b; 0, p]`, $`b < p`, and of the
right coset of $`\sigma_p \operatorname{diag}(p, 1)`, where $`\sigma_p \in \Gamma_0(N)` has
lower-right entry $`p` ({name}`HeckeRing.GL2.doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`).
Unlike at level $`\Gamma_0(N)`, the twist $`\sigma_p` cannot be dropped, since it does not lie in
$`\Gamma_1(N)` unless $`p \equiv 1 (\operatorname{mod}(N))`. The *Hecke operator* is

$`\varphi \mid T_p = \varphi \mid \sigma_p \operatorname{diag}(p, 1) + \sum_{b < p} \varphi \mid \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} = (\langle p\rangle \varphi) \mid \operatorname{diag}(p, 1) + \varphi \mid U_p`,

with $`\langle p\rangle` the diamond operator ({name}`TauCeti.ModularSymbol.diamondSymb`), and
$`T_p = U_p` for $`p \mid N`. On a symbol in the $`\varepsilon`-eigenspace of the diamond operators
the diagonal term is $`\varepsilon(p) \varphi \mid \operatorname{diag}(p, 1)`. On the
$`\Gamma_0(N)`-symbols, which the diamond operators fix, $`T_p` is the operator of level
$`\Gamma_0(N)` ({name}`TauCeti.ModularSymbol.heckeT`).

The diamond operators commute with these Hecke operators. This is an instance of a general
principle: if $`c \in \Gamma_0(N)` normalises $`\Gamma \le \Gamma_0(N)`, then the slash by $`c`
preserves $`\operatorname{Symb}_\Gamma(V)`, and if moreover conjugation by $`c` maps a double coset
$`\Gamma g \Gamma` to itself, it permutes the right cosets $`\Gamma \delta_i` of $`\Gamma g \Gamma`
up to the right cosets $`\Gamma (c^{-1} \delta_i c)`, so the slash by $`c` commutes with the
operator $`\varphi \mapsto \sum_i \varphi \mid \delta_i` of that double coset
({name}`TauCeti.ModularSymbol.slash_slashSum_of_mem_normalizer`); this is the modular-symbol form of
the argument of
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Conjugation")}`HeckeRing.GL2.heckeSlashSum_slash_of_mem_normalizer`
for modular forms. Conjugation by $`\Gamma_0(N)` fixes the double coset
$`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)` for every prime $`p`
({name}`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_prime`), and for every $`p` whose prime
factors divide $`N` ({name}`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_isCoprime`).

## Main definitions

* {forward}`TauCeti.ModularSymbol.heckeTGamma1` applied to act and $`p`: $`T_p` at level
  $`\Gamma_1(N)`, on all additive maps from $`\Delta_0` to $`V`, with the twist $`\sigma_p` given by
  {name}`CongruenceSubgroup.gamma0Twist` at $`N` and $`p`.
* {forward}`TauCeti.ModularSymbol.heckeTGamma1Symb`,
  {forward}`TauCeti.ModularSymbol.heckeUGamma1Symb`: $`T_p` and $`U_q` as endomorphisms of
  $`\operatorname{Symb}_{\Gamma_1(N)}(V)`.

## Main results

* {forward}`TauCeti.ModularSymbol.coe_diamondSymb_eq_slash`: the diamond operator
  $`\langle d\rangle` is the slash by any lift of $`d` to $`\Gamma_0(N)`.
* {forward}`TauCeti.ModularSymbol.heckeTGamma1_mem_symb`,
  {forward}`TauCeti.ModularSymbol.heckeU_mem_symb_gamma1`: $`T_p` for every prime $`p`, and $`U_q`
  for every $`q` whose prime factors divide $`N`, preserve $`\operatorname{Symb}_{\Gamma_1(N)}(V)`.
* {forward}`TauCeti.ModularSymbol.heckeTGamma1_apply_of_coprime`: the twist $`\sigma_p` may be
  replaced by any element of $`\Gamma_0(N)` with lower-right entry $`p` modulo $`N`.
* {forward}`TauCeti.ModularSymbol.coe_heckeTGamma1Symb_apply_of_coprime`:
  $`\varphi \mid T_p = (\langle p\rangle \varphi) \mid \operatorname{diag}(p, 1) + \varphi \mid U_p`,
  and {forward}`TauCeti.ModularSymbol.coe_heckeTGamma1Symb_apply_of_diamondSymb_eq_smul` its form on
  a diamond eigensymbol.
* {forward}`TauCeti.ModularSymbol.heckeTGamma1_eq_heckeT`: on
  $`\operatorname{Symb}_{\Gamma_0(N)}(V)`, $`T_p` of level $`\Gamma_1(N)` is $`T_p` of level
  $`\Gamma_0(N)`.
* {forward}`TauCeti.ModularSymbol.commute_diamondSymb_heckeTGamma1Symb`,
  {forward}`TauCeti.ModularSymbol.commute_diamondSymb_heckeUGamma1Symb`: the diamond operators
  commute with $`T_p` and $`U_q`.

## References

* R. Pollack, _Overconvergent modular symbols_, Arizona Winter School 2011 lecture notes, §2.9.
* G. Wiese, _Computational arithmetic of modular forms_, course notes, arXiv:1809.04645 (2018),
  Proposition 7.9 and Definition 7.23.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.2.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-! ### Diamond operators as slashes -/

variable {ρ : Representation R (Gamma0 N) V}

/-- *The diamond operator $`\langle d\rangle` is the slash by any lift of {lean}`d`*:
$`\langle d\rangle \varphi = \varphi \mid g` for every $`g \in \Gamma_0(N)` with lower-right entry
{lean}`d` modulo {lean}`N`, when {lean}`act` extends {lean}`ρ`. -/
theorem coe_diamondSymb_eq_slash (hact : IsSlashExtension act ρ) {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) =
      slash act (gamma0ToSigma0 N g) (φ : degreeZero ℤ →+ V) := by
  ext D
  rw [coe_diamondSymb_apply ρ g hg, slash_apply, Sigma0.toGL_gamma0ToSigma0,
    hact.apply_gamma0ToSigma0 g g.property, degreeZeroRep_apply]

/-! ### The Hecke operators of level $`\Gamma_1(N)` -/

/-- The element $`\sigma_p \operatorname{diag}(p, 1)` of $`\Sigma_0(N)` whose right coset completes
those of the {forward_lean}`!![1, b; 0, p]` in $`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)`
for a prime $`p \nmid N`, where $`\sigma_p` given by {name}`CongruenceSubgroup.gamma0Twist` at $`N`
and $`p` has bottom row $`(N, p)`. -/
private noncomputable def twistScale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) : Sigma0 N :=
  gamma0ToSigma0 N ⟨gamma0Twist N p hpN, gamma0Twist_mem_Gamma0 hpN⟩ * Sigma0.scale N p hp hpN

private theorem toGL_twistScale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    Sigma0.toGL N (twistScale p hp hpN) = primeRep (gamma0Twist N p hpN) p none := by
  rw [twistScale, map_mul, Sigma0.toGL_gamma0ToSigma0, Sigma0.toGL_scale, primeRep_none]

variable (act) in
/-- *The Hecke operator $`T_p` of level $`\Gamma_1(N)`* for a prime {lean}`p`:
$`\varphi \mid T_p = \varphi \mid \sigma_p \operatorname{diag}(p, 1) + \sum_{b < p} \varphi \mid \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`
when $`p \nmid N`, where $`\sigma_p \in \Gamma_0(N)` (namely
{lean}`CongruenceSubgroup.gamma0Twist N p`) has lower-right entry {lean}`p`, and $`T_p = U_p` when
$`p \mid N`. It is the operator of the double coset
$`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)` and preserves
$`\operatorname{Symb}_{\Gamma_1(N)}(V)` ({forward}`heckeTGamma1_mem_symb`); on those symbols any
other lift of {lean}`p` to $`\Gamma_0(N)` gives the same operator
({forward}`heckeTGamma1_apply_of_coprime`). -/
noncomputable def heckeTGamma1 (p : ℕ) [hp : Fact p.Prime] :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  (if h : p.Coprime N then slash act (twistScale p hp.out.pos h) else 0) + heckeU act p

/-- The defining equation of {name}`heckeTGamma1`. -/
theorem heckeTGamma1_def (p : ℕ) [hp : Fact p.Prime] :
    heckeTGamma1 act p =
      (if h : p.Coprime N then
        slash act (gamma0ToSigma0 N ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩ *
          Sigma0.scale N p hp.out.pos h) else 0) + heckeU act p :=
  (rfl)

/-- The formula for $`T_p` of level $`\Gamma_1(N)` when {lean}`p` is coprime to {lean}`N`:
$`\varphi \mid T_p = \varphi \mid \sigma_p \operatorname{diag}(p, 1) + \varphi \mid U_p`. -/
theorem heckeTGamma1_of_coprime {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeTGamma1 act p =
      slash act (gamma0ToSigma0 N ⟨gamma0Twist N p hpN, gamma0Twist_mem_Gamma0 hpN⟩ *
        Sigma0.scale N p hp.out.pos hpN) + heckeU act p := by
  rw [heckeTGamma1_def, dite_eq_left hpN]

/-- *$`T_p = U_p` at level $`\Gamma_1(N)` for $`p \mid N`*: the diagonal term is absent. -/
theorem heckeTGamma1_of_dvd {p : ℕ} [hp : Fact p.Prime] (hpN : p ∣ N) :
    heckeTGamma1 act p = heckeU act p := by
  have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
  rw [heckeTGamma1_def, dite_eq_right h, zero_add]

/-- The decomposition of $`\Gamma_1(N) \operatorname{diag}(1, q) \Gamma_1(N)` into the right cosets
of the representatives {forward_lean}`!![1, b; 0, q]` of {name}`heckeU`, for $`q > 0` whose prime
factors divide {lean}`N`.
-/
private theorem doubleCoset_eq_iUnion_upperTri {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors) :
    doubleCoset (natDiagGL 2 ![1, q]) ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ b, op (Sigma0.toGL N (Sigma0.upperTri N q b)) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_eq_iUnion_rightCosets hq hqN]
  simp only [Sigma0.toGL_upperTri]

/-- The right cosets of $`\Gamma_1(N)` of the representatives {forward_lean}`!![1, b; 0, q]` of
{name}`heckeU` are pairwise distinct. -/
private theorem op_toGL_upperTri_smul_injective (q : ℕ) :
    Function.Injective fun b ↦ op (Sigma0.toGL N (Sigma0.upperTri N q b)) •
      ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  intro i j hij
  exact op_upperTriRep_smul_injective (G := Gamma1 N)
    (by simpa only [Sigma0.toGL_upperTri] using hij)

/-- *$`U_q` preserves the modular symbols of level $`\Gamma_1(N)`* for every $`q > 0` whose prime
factors divide {lean}`N`, in particular for every prime $`q \mid N`. -/
theorem heckeU_mem_symb_gamma1 (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeU act q φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  rw [heckeU_def]
  exact slashSum_mem_symb (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
    (doubleCoset_eq_iUnion_upperTri hq hqN) (op_toGL_upperTri_smul_injective q) hφ

/-- $`T_p` at a prime $`p \nmid N` is the sum of the slashes over the $`p + 1` right-coset
representatives {name}`HeckeRing.GL2.primeRep` of
$`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)`. -/
private theorem heckeTGamma1_eq_slashSum {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeTGamma1 act p = slashSum act fun i : Option (Fin p) ↦
      i.elim (twistScale p hp.out.pos hpN) (Sigma0.upperTri N p) := by
  rw [heckeTGamma1, dite_eq_left hpN, heckeU_def, slashSum_def, slashSum_def, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]

/-- The right cosets of the representatives of {name}`heckeTGamma1_eq_slashSum` are those of
{name}`HeckeRing.GL2.primeRep`. -/
private theorem op_toGL_elim_smul {p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (fun i : Option (Fin p) ↦ op (Sigma0.toGL N (i.elim (twistScale p hp hpN)
        (Sigma0.upperTri N p))) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep (gamma0Twist N p hpN) p i) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  funext i
  cases i with
  | none => rw [Option.elim_none, toGL_twistScale]
  | some b => rw [Option.elim_some, Sigma0.toGL_upperTri, primeRep_some]

/-- The decomposition of $`\Gamma_1(N) \operatorname{diag}(1, p) \Gamma_1(N)` into the right cosets
of the representatives of {name}`heckeTGamma1_eq_slashSum`, for a prime $`p \nmid N`. -/
private theorem doubleCoset_eq_iUnion_elim {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p), op (Sigma0.toGL N (i.elim (twistScale p hp.pos hpN)
        (Sigma0.upperTri N p))) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime hp (gamma0Twist_apply_one_zero hpN)
    (gamma0Twist_apply_one_one hpN)]
  exact congrArg Set.iUnion (op_toGL_elim_smul hp.pos hpN).symm

/-- *$`T_p` preserves the modular symbols of level $`\Gamma_1(N)`* for every prime {lean}`p`. -/
theorem heckeTGamma1_mem_symb [NeZero N] (hact : IsSlashExtension act ρ) {p : ℕ}
    [hp : Fact p.Prime] {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeTGamma1 act p φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_eq_slashSum hpN]
    refine slashSum_mem_symb (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
      (doubleCoset_eq_iUnion_elim hp.out hpN) ?_ hφ
    rw [op_toGL_elim_smul]
    exact op_primeRep_smul_injective hp.out.one_lt
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeTGamma1_of_dvd hpN']
    exact heckeU_mem_symb_gamma1 hact hp.out.pos (Nat.primeFactors_mono hpN' (NeZero.ne N)) hφ

/-- *The twist in $`T_p` may be any lift of {lean}`p`*: for a prime $`p \nmid N`, every
$`g \in \Gamma_0(N)` whose lower-right entry is {lean}`p` modulo {lean}`N`, and every modular symbol
{lean}`φ` of level $`\Gamma_1(N)`,
$`\varphi \mid T_p = \varphi \mid g \operatorname{diag}(p, 1) + \varphi \mid U_p`. -/
theorem heckeTGamma1_apply_of_coprime (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime]
    (hpN : p.Coprime N) (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = ZMod.unitOfCoprime p hpN)
    {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeTGamma1 act p φ =
      slash act (gamma0ToSigma0 N g * Sigma0.scale N p hp.out.pos hpN) φ + heckeU act p φ := by
  rw [heckeTGamma1_of_coprime hpN, LinearMap.add_apply, ← slash_slash, ← slash_slash,
    ← coe_diamondSymb_eq_slash hact _ (Gamma0Map_toHomUnits_gamma0Twist hpN) ⟨φ, hφ⟩,
    ← coe_diamondSymb_eq_slash hact g hg ⟨φ, hφ⟩]

/-- *$`T_p` of level $`\Gamma_1(N)` restricts to $`T_p` of level $`\Gamma_0(N)`*: on a modular
symbol for $`\Gamma_0(N)`, the twist $`\sigma_p \in \Gamma_0(N)` acts trivially, so
$`\varphi \mid T_p` is the operator {name}`heckeT` of level $`\Gamma_0(N)`. -/
theorem heckeTGamma1_eq_heckeT (hact : IsSlashExtension act ρ) (p : ℕ) [hp : Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeTGamma1 act p φ = heckeT act p φ := by
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_of_coprime hpN, heckeT_of_coprime hpN, LinearMap.add_apply,
      LinearMap.add_apply, ← slash_slash,
      slash_gamma0ToSigma0_eq_self hact hφ (gamma0Twist_mem_Gamma0 hpN)]
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeTGamma1_of_dvd hpN', heckeT_of_dvd hpN']

/-! ### The Hecke operators as endomorphisms of the modular symbols -/

/-- *$`T_p` on the modular symbols of level $`\Gamma_1(N)`*, for a prime {lean}`p`: the restriction
of {lean}`heckeTGamma1 act p` to an endomorphism of $`\operatorname{Symb}_{\Gamma_1(N)}(V)`
({name}`heckeTGamma1_mem_symb`). -/
noncomputable def heckeTGamma1Symb [NeZero N] (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] :
    Module.End R (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (heckeTGamma1 act p).restrict fun _ ↦ heckeTGamma1_mem_symb hact

/-- The modular symbol {lean}`heckeTGamma1Symb hact p φ` is $`\varphi \mid T_p`. -/
@[simp]
theorem coe_heckeTGamma1Symb_apply [NeZero N] (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) = heckeTGamma1 act p φ :=
  (rfl)

/-- *$`U_q` on the modular symbols of level $`\Gamma_1(N)`*, for $`q > 0` whose prime factors divide
{lean}`N`: the restriction of {lean}`heckeU act q` to an endomorphism of
$`\operatorname{Symb}_{\Gamma_1(N)}(V)` ({name}`heckeU_mem_symb_gamma1`). -/
noncomputable def heckeUGamma1Symb (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors) :
    Module.End R (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (heckeU act q).restrict fun _ ↦ heckeU_mem_symb_gamma1 hact hq hqN

/-- The modular symbol {lean}`heckeUGamma1Symb hact hq hqN φ` is $`\varphi \mid U_q`. -/
@[simp]
theorem coe_heckeUGamma1Symb_apply (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeUGamma1Symb hact hq hqN φ : degreeZero ℤ →+ V) = heckeU act q φ :=
  (rfl)

/-- *$`T_p` through the diamond operator $`\langle p\rangle`*: for a prime $`p \nmid N` and a
modular symbol {lean}`φ` of level $`\Gamma_1(N)`,
$`\varphi \mid T_p = (\langle p\rangle \varphi) \mid \operatorname{diag}(p, 1) + \varphi \mid U_p`.
-/
theorem coe_heckeTGamma1Symb_apply_of_coprime [NeZero N] (hact : IsSlashExtension act ρ) {p : ℕ}
    [hp : Fact p.Prime] (hpN : p.Coprime N)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) =
      slash act (Sigma0.scale N p hp.out.pos hpN)
        (diamondSymb ρ (ZMod.unitOfCoprime p hpN) φ) + heckeU act p φ := by
  rw [coe_heckeTGamma1Symb_apply, heckeTGamma1_of_coprime hpN, LinearMap.add_apply,
    ← slash_slash, ← coe_diamondSymb_eq_slash hact _ (Gamma0Map_toHomUnits_gamma0Twist hpN)]

/-- *$`T_p` on a diamond eigensymbol*: if $`\langle p\rangle \varphi = a \varphi`, for instance if
{lean}`φ` lies in the $`\varepsilon`-eigenspace of the diamond operators and $`a = \varepsilon(p)`,
then $`\varphi \mid T_p = a(\varphi \mid \operatorname{diag}(p, 1)) + \varphi \mid U_p`. -/
theorem coe_heckeTGamma1Symb_apply_of_diamondSymb_eq_smul [NeZero N]
    (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N)
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))} {a : R}
    (hφ : diamondSymb ρ (ZMod.unitOfCoprime p hpN) φ = a • φ) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) =
      a • slash act (Sigma0.scale N p hp.out.pos hpN) (φ : degreeZero ℤ →+ V) +
        heckeU act p φ := by
  rw [coe_heckeTGamma1Symb_apply_of_coprime hact hpN, hφ, Submodule.coe_smul, map_smul]

/-! ### Commutation with the diamond operators -/

/-- *The diamond operators commute with $`U_q` of level $`\Gamma_1(N)`*, for every $`q > 0` whose
prime factors divide {lean}`N`. -/
theorem commute_diamondSymb_heckeUGamma1Symb (hact : IsSlashExtension act ρ) (d : (ZMod N)ˣ)
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    Commute (diamondSymb ρ d) (heckeUGamma1Symb hact hq hqN) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_heckeUGamma1Symb_apply, coe_diamondSymb_eq_slash hact g hg,
    heckeU_def]
  -- The lower-right entry of `g⁻¹ ∈ Γ₀(N)` is coprime to `N`, hence to `q`.
  have hco : IsCoprime (((g : SL(2, ℤ))⁻¹ : SL(2, ℤ)) 1 1) (q : ℤ) :=
    (isCoprime_apply_one_one_of_mem_Gamma0 ((Gamma0 N).inv_mem g.property)).of_primeFactors_subset
      hq hqN
  -- So conjugation by `g` fixes the double coset `Γ₁(N) diag(1, q) Γ₁(N)`.
  have hcg := conj_natDiagGL_mem_doubleCoset_of_isCoprime hq ((Gamma0 N).inv_mem g.property) hco
  rw [map_inv, inv_inv] at hcg
  exact slash_slashSum_of_mem_normalizer (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
    (doubleCoset_eq_iUnion_upperTri hq hqN) (op_toGL_upperTri_smul_injective q)
    (Gamma0_le_normalizer_Gamma1 N g.property) hcg φ.property

/-- *The diamond operators commute with $`T_p` of level $`\Gamma_1(N)`*, for every prime {lean}`p`.
-/
theorem commute_diamondSymb_heckeTGamma1Symb [NeZero N] (hact : IsSlashExtension act ρ)
    (d : (ZMod N)ˣ) (p : ℕ) [hp : Fact p.Prime] :
    Commute (diamondSymb ρ d) (heckeTGamma1Symb hact p) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_heckeTGamma1Symb_apply, coe_diamondSymb_eq_slash hact g hg]
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_eq_slashSum hpN]
    -- Conjugation by `g` fixes the double coset `Γ₁(N) diag(1, p) Γ₁(N)`.
    have hcg := conj_natDiagGL_mem_doubleCoset_of_prime hp.out ((Gamma0 N).inv_mem g.property)
    rw [map_inv, inv_inv] at hcg
    refine slash_slashSum_of_mem_normalizer (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
      (doubleCoset_eq_iUnion_elim hp.out hpN) ?_ (Gamma0_le_normalizer_Gamma1 N g.property) hcg
      φ.property
    rw [op_toGL_elim_smul]
    exact op_primeRep_smul_injective hp.out.one_lt
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    have h := congrArg Subtype.val (LinearMap.congr_fun
      (commute_diamondSymb_heckeUGamma1Symb hact d hp.out.pos
        (Nat.primeFactors_mono hpN' (NeZero.ne N))).eq φ)
    simpa only [mul_apply_eq_comp, coe_heckeUGamma1Symb_apply,
      coe_diamondSymb_eq_slash hact g hg, heckeTGamma1_of_dvd hpN'] using h

end TauCeti.ModularSymbol
