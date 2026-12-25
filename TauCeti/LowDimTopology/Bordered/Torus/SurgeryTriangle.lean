/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The surgery exact triangle of the solid-torus type $`D` structures

The surgery exact triangle of Heegaard Floer homology relates the three-manifolds obtained by
filling a torus boundary along three slopes with pairwise intersection number one. In bordered Floer
homology Lipshitz, Ozsváth and Thurston deduce it from a statement about three type $`D` structures
over the torus algebra, those of solid tori with framings $`\infty`, $`-1` and $`0`: the third is
homotopy equivalent to the mapping cone of a homomorphism from the first to the second. Pairing with
the type $`A` module of the complement of a knot then turns the mapping cone of type $`D` structures
into a mapping cone of chain complexes, whose long exact sequence is the exact triangle. This file
proves the statement about type $`D` structures, over any ring $`R` of characteristic two.

The torus algebra and its chords $`\rho_1, \rho_2, \rho_3, \rho_{12}, \rho_{23}, \rho_{123}` and
idempotents $`\iota_0, \iota_1` are those of {module}`TauCeti.LowDimTopology.Bordered.Torus.TypeD`;
an arrow $`x \to y` labelled $`a` means that $`a \otimes y` is a term of $`\delta^1 x`. The three
structures are

* $`N_\infty` = {name}`TauCeti.StrandsAlgebra.torusRho₂₃TypeD`, one generator $`y` at $`\iota_1`
  with $`y \to y` labelled $`\rho_{23}`;
* $`N_{-1}` = {name}`TauCeti.StrandsAlgebra.torusChainTypeD` at $`0`, generators $`x` at $`\iota_0`
  and $`\gamma` at $`\iota_1` with $`x \to \gamma` labelled $`\rho_1 + \rho_3`;
* {forward_lean}`N_0 = TauCeti.StrandsAlgebra.torusRho₁₂TypeD`, one generator $`a` at $`\iota_0`
  with $`a \to a` labelled $`\rho_{12}`.

*The surgery map.* For every $`n`, the map {forward}`TauCeti.StrandsAlgebra.torusSurgeryMap` at $`n`
from $`N_{\infty}` to the chain $`\operatorname{torusChainTypeD}(n)` of framing $`-(n + 1)`, with
generators $`x` and $`\gamma_0, \ldots, \gamma_n`, is
$`y \mapsto \rho_2 \otimes x + \sum_l \iota_1 \otimes \gamma_l`. It is a homomorphism
({forward}`TauCeti.StrandsAlgebra.torusSurgeryMap_mem_morphisms`,
{forward}`TauCeti.StrandsAlgebra.morphismDifferential_torusSurgeryMap`): its differential from $`y`
to $`\gamma_l` has the term $`\rho_{23} \iota_1` and one more term equal to $`\rho_{23}`, either
$`\iota_1 \rho_{23}` through $`\gamma_{l+1}` or, for the last generator, $`\rho_2 \rho_3`, and the
two cancel in characteristic two; the remaining products $`\rho_{23} \rho_2` and $`\rho_2 \rho_1`
vanish. Its mapping cone is {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n`.

*The triangle $`\infty, -1, 0`.* For $`n = 0` the cone has the generators $`y, x, \gamma` and the
arrows $`y \to y` labelled $`\rho_{23}`, $`y \to x` labelled $`\rho_2`, $`y \to \gamma` labelled
$`\iota_1` and $`x \to \gamma` labelled $`\rho_1 + \rho_3`. Cancelling the arrow $`y \to \gamma`,
whose label is the idempotent, leaves the generator $`x` with the arrow $`x \to x` labelled
$`(\rho_1 + \rho_3) \rho_2 = \rho_{12}`, which is $`N_0`. Accordingly the cone is homotopy
equivalent to $`N_0`
({forward}`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`), by
the morphisms

* $`F : N_0 \to \text{cone}`, $`a \mapsto (\rho_1 + \rho_3) \otimes y + \iota_0 \otimes x`,
* $`G : \text{cone} \to N_0`, $`x \mapsto \iota_0 \otimes a`, $`\gamma \mapsto \rho_2 \otimes a`,
  $`y \mapsto 0`,

with $`F G = 1`, and the homotopy $`H : \gamma \mapsto \iota_1 \otimes y` with
$`\partial H = G F + 1`, the inverse of the cancelled arrow.

*The triangles $`\infty, -(n + 2), -(n + 1)`.* For every $`n` the cone
{forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n + 1`, with generators
$`y, x, \gamma_0, \ldots, \gamma_{n+1}`, is homotopy equivalent to the chain
$`\operatorname{torusChainTypeD}(n)` of framing $`-(n + 1)`, with generators $`a, c_0, \ldots, c_n`
({forward}`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ`).
Cancelling the arrow $`y \to \gamma_{n+1}`, labelled $`\iota_1`, leaves the generators
$`x, \gamma_0, \ldots, \gamma_n` with the arrows $`x \to \gamma_0` labelled $`\rho_1`,
$`x \to \gamma_j` labelled $`\rho_3` for every $`j \le n` (from $`x \to \gamma_{n+1}` labelled
$`\rho_3` followed by the arrows $`y \to \gamma_j`) and $`\gamma_{j+1} \to \gamma_j` labelled
$`\rho_{23}`; the new arrow $`x \to x` is labelled $`\rho_3 \rho_2 = 0`. In the basis
$`c_l = \gamma_0 + \cdots + \gamma_l` this is the chain: $`x \to c_0` labelled $`\rho_1`,
$`x \to c_n` labelled $`\rho_3` and $`c_{l+1} \to c_l` labelled $`\rho_{23}`. Accordingly the
morphisms are

* $`F : \text{chain} \to \text{cone}`, $`a \mapsto \rho_3 \otimes y + \iota_0 \otimes x`,
  $`c_l \mapsto \sum_{j \le l} \iota_1 \otimes \gamma_j`,
* $`G : \text{cone} \to \text{chain}`, $`y \mapsto 0`, $`x \mapsto \iota_0 \otimes a`,
  $`\gamma_j \mapsto \iota_1 \otimes c_j + \iota_1 \otimes c_{j-1}` for $`j \le n` (with
  $`c_{-1} = 0`) and $`\gamma_{n+1} \mapsto \rho_2 \otimes a + \iota_1 \otimes c_n`,

with $`F G = 1`, and the homotopy $`H : \gamma_{n+1} \mapsto \iota_1 \otimes y` with
$`\partial H = G F + 1`. Together with the case $`n = 0` this gives the triangle of type $`D`
structures for each pair of consecutive framings $`-(n + 1)`, $`-n` with $`\infty`, where
{forward_lean (ns := TauCeti.StrandsAlgebra)}`N_0 = torusRho₁₂TypeD` stands for framing $`0`.

These are algebraic structures. Identifying them with the type $`D` structures of the framed solid
tori defined by holomorphic curves and the long exact sequence obtained by pairing are not part of
this file.

## Main definitions

* {forward}`TauCeti.StrandsAlgebra.torusSurgeryMap`: the homomorphism from $`N_{\infty}` to the
  chain $`\operatorname{torusChainTypeD}(n)`.
* {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone`: its mapping cone.

## Main results

* {forward}`TauCeti.StrandsAlgebra.morphismDifferential_torusSurgeryMap`: the surgery map is a
  cycle.
* {forward}`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`: for
  $`n = 0` its mapping cone is homotopy equivalent to $`N_0`.
* {forward}`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ`: for
  $`n + 1` its mapping cone is homotopy equivalent to the chain
  $`\operatorname{torusChainTypeD}(n)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 (the type $`D` structures of solid tori and the surgery exact triangle).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle StrandDiagram

variable (R : Type*) [CommRing R]

/-- *The surgery map* of the solid-torus type $`D` structures, from $`N_\infty` =
{name}`TauCeti.StrandsAlgebra.torusRho₂₃TypeD` to the chain $`\operatorname{torusChainTypeD}(n)`: it
sends the generator $`y` to $`\rho_2 \otimes x + \sum_l \iota_1 \otimes \gamma_l`, where
{forward_lean}`x = none` and {forward_lean}`γₗ = some l` are the generators of the chain. For
$`n = 0` its mapping cone {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`0` is homotopy
equivalent to {forward_lean}`N_0 = torusRho₁₂TypeD`
({forward}`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`). -/
def torusSurgeryMap (n : ℕ) :
    Matrix Unit (Option (Fin (n + 1))) (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun _ ↦ fun
    | none => oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
    | some _ => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)

@[simp]
theorem torusSurgeryMap_none (n : ℕ) (y : Unit) :
    torusSurgeryMap R n y none = oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2) :=
  (rfl)

@[simp]
theorem torusSurgeryMap_some (n : ℕ) (y : Unit) (l : Fin (n + 1)) :
    torusSurgeryMap R n y (some l) =
      oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1) :=
  (rfl)

/-- The surgery map respects the idempotents: $`\rho_2` runs from $`\iota_1` to $`\iota_0`. -/
theorem torusSurgeryMap_mem_morphisms (n : ℕ) :
    torusSurgeryMap R n ∈ (torusRho₂₃TypeD R).morphisms (torusChainTypeD R n) := by
  rw [TypeDStructure.mem_morphisms_iff]
  rintro - (_ | l) <;> simp [genusOne_pair_one, genusOne_pair_two]

/-- *The surgery map is a homomorphism*, over a ring of characteristic two. Its differential from
$`y` to $`\gamma_l` has the term $`\rho_{23} \iota_1` and either the term $`\iota_1 \rho_{23}`
through $`\gamma_{l+1}` or, for the last generator $`\gamma_n`, the term $`\rho_2 \rho_3`; these are
all $`\rho_{23}`, and the two terms cancel. The other products $`\rho_{23} \rho_2` and
$`\rho_2 \rho_1` vanish. -/
theorem morphismDifferential_torusSurgeryMap [CharP R 2] (n : ℕ) :
    (torusRho₂₃TypeD R).morphismDifferential (torusChainTypeD R n) (torusSurgeryMap R n) = 0 := by
  refine Matrix.ext fun y x ↦ ?_
  simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl, Fintype.sum_option,
    Fintype.sum_unique, Matrix.zero_apply]
  rcases x with _ | l
  · simp [oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1)]
  · -- Only `γₗ₊₁` contributes to the sum over the generators of the chain.
    by_cases hl : l = Fin.last n
    · simp [hl, mul_add, sum_ite_val_eq, genusOne_pair_one, genusOne_pair_three,
        add_self_eq_zero_of_charTwo R,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
    · have : (l : ℕ) + 1 < n + 1 := by
        have := Fin.val_lt_last hl
        omega
      simp [hl, this, sum_ite_val_eq, genusOne_pair_one, genusOne_pair_three,
        add_self_eq_zero_of_charTwo R,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- *The mapping cone of the surgery map* into $`\operatorname{torusChainTypeD}(n)`, the type $`D`
structure on the generators {lean}`Unit ⊕ Option (Fin (n + 1))`, that is $`y`, $`x` and
$`\gamma_0, \ldots, \gamma_n`, with the arrows of the chain, $`y \to y` labelled $`\rho_{23}`,
$`y \to x` labelled $`\rho_2` and $`y \to \gamma_l` labelled $`\iota_1` for every $`l`. -/
abbrev torusSurgeryCone [CharP R 2] (n : ℕ) :
    TypeDStructure (matchedSummandDifferential R genusOne.pair 1) (oneStrandIdem R genusOne.pair)
      (Unit ⊕ Option (Fin (n + 1))) :=
  (torusRho₂₃TypeD R).cone (torusChainTypeD R n) (torusSurgeryMap R n)
    (torusSurgeryMap_mem_morphisms R n) (morphismDifferential_torusSurgeryMap R n)

/-- *The surgery exact triangle $`\infty, -1, 0` of the solid-torus type $`D` structures.* Over a
ring of characteristic two, the type $`D` structure {forward_lean}`N_0 = torusRho₁₂TypeD` is
homotopy equivalent to the mapping cone {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`0`
of the surgery map {lean}`torusSurgeryMap R 0` from $`N_\infty` =
{name}`TauCeti.StrandsAlgebra.torusRho₂₃TypeD` to $`N_{-1} = \operatorname{torusChainTypeD}(0)`. The
morphisms are $`F a = (\rho_1 + \rho_3) \otimes y + \iota_0 \otimes x` to the cone and
$`G x = \iota_0 \otimes a`, $`G \gamma = \rho_2 \otimes a`, $`G y = 0` back; both are cycles, $`F G`
is the identity, and the morphism $`H` with the single coefficient $`\iota_1` from $`\gamma` to $`y`
satisfies $`\partial H = G F + 1`. -/
theorem exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero [CharP R 2] :
    ∃ F ∈ (torusRho₁₂TypeD R).morphisms (torusSurgeryCone R 0),
    ∃ G ∈ (torusSurgeryCone R 0).morphisms (torusRho₁₂TypeD R),
      (torusRho₁₂TypeD R).morphismDifferential (torusSurgeryCone R 0) F = 0 ∧
      (torusSurgeryCone R 0).morphismDifferential (torusRho₁₂TypeD R) G = 0 ∧
      F * G = (torusRho₁₂TypeD R).idMorphism ∧
      ∃ H ∈ (torusSurgeryCone R 0).morphisms (torusSurgeryCone R 0),
        (torusSurgeryCone R 0).morphismDifferential (torusSurgeryCone R 0) H =
          G * F + (torusSurgeryCone R 0).idMorphism := by
  refine ⟨Matrix.of fun _ ↦ Sum.elim
      (fun _ ↦ oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) +
        oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3))
      fun
        | none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
        | some _ => 0, ?memF,
    Matrix.of fun u _ ↦ match u with
      | .inl _ => 0
      | .inr none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
      | .inr (some _) => oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2), ?memG,
    ?cycleF, ?cycleG, ?FG,
    Matrix.of fun u v ↦ match u, v with
      | .inr (some _), .inl _ =>
        oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      | _, _ => 0, ?memH, ?dH⟩
  -- `F`, `G` and `H` respect the idempotents, checked entrywise.
  case memF | memG | memH =>
    rw [TypeDStructure.mem_morphisms_iff]
    intro u v
    rcases u with u | (_ | l) <;> rcases v with v | (_ | l') <;> (try fin_cases l) <;>
      (try fin_cases l') <;> simp [mul_add, add_mul, genusOne_pair_zero, genusOne_pair_one,
        genusOne_pair_two, genusOne_pair_three]
  -- The cycle conditions, `F G = 1` and `∂H = G F + 1` are identities between explicit matrices
  -- over the torus algebra, checked entrywise. In `∂F = 0` the entry at `x` is
  -- `(ρ₁ + ρ₃) ρ₂ + ρ₁₂ = 0`; in `∂H = G F + 1` the entry from `γ` to `y` is `ρ₂ (ρ₁ + ρ₃) = ρ₂₃`,
  -- matching the term `ι₁ ρ₂₃` of `H δ`.
  case cycleF | cycleG | FG | dH =>
    refine Matrix.ext fun u v ↦ ?_
    simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl, Fintype.sum_sum_type,
      Fintype.sum_option, Fintype.sum_unique, Matrix.zero_apply]
    rcases u with u | (_ | l) <;> rcases v with v | (_ | l') <;> (try fin_cases l) <;>
      (try fin_cases l') <;>
      simp [Fin.default_eq_zero, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
        genusOne_pair_three, add_self_eq_zero_of_charTwo R, mul_add, add_mul,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-! ### The triangles $`\infty, -(n + 2), -(n + 1)` -/

/-- The morphism $`F` from the chain $`\operatorname{torusChainTypeD}(n)` to the cone
{forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n + 1`:
$`a \mapsto \rho_3 \otimes y + \iota_0 \otimes x` and
$`c_l \mapsto \sum_{j \le l} \iota_1 \otimes \gamma_j`. -/
private def chainToSurgeryConeSucc (n : ℕ) :
    Matrix (Option (Fin (n + 1))) (Unit ⊕ Option (Fin (n + 2)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | none, .inl _ => oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
    | none, .inr none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
    | some l, .inr (some j) =>
      if (j : ℕ) ≤ l then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- The morphism $`G` from the cone {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n + 1`
to the chain $`\operatorname{torusChainTypeD}(n)`: $`y \mapsto 0`, $`x \mapsto \iota_0 \otimes a`,
$`\gamma_j \mapsto \iota_1 \otimes c_j + \iota_1 \otimes c_{j-1}` and
$`\gamma_{n+1} \mapsto \rho_2 \otimes a + \iota_1 \otimes c_n`. -/
private def surgeryConeSuccToChain (n : ℕ) :
    Matrix (Unit ⊕ Option (Fin (n + 2))) (Option (Fin (n + 1)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | .inr none, none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
    | .inr (some j), none =>
      if (j : ℕ) = n + 1 then oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2) else 0
    | .inr (some j), some l =>
      (if (j : ℕ) = l then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
        else 0) +
      if (j : ℕ) = l + 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- The homotopy $`H` on the cone {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n + 1`,
with the single coefficient $`\iota_1` from $`\gamma_{n+1}` to $`y`: the inverse of the cancelled
arrow $`y \to \gamma_{n+1}`. -/
private def surgeryConeSuccHomotopy (n : ℕ) :
    Matrix (Unit ⊕ Option (Fin (n + 2))) (Unit ⊕ Option (Fin (n + 2)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | .inr (some j), .inl _ =>
      if (j : ℕ) = n + 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- $`F`, $`G` and $`H` respect the idempotents, checked entrywise. -/
private theorem mem_morphisms_surgeryConeSucc [CharP R 2] (n : ℕ) :
    chainToSurgeryConeSucc R n ∈ (torusChainTypeD R n).morphisms (torusSurgeryCone R (n + 1)) ∧
      surgeryConeSuccToChain R n ∈
        (torusSurgeryCone R (n + 1)).morphisms (torusChainTypeD R n) ∧
      surgeryConeSuccHomotopy R n ∈
        (torusSurgeryCone R (n + 1)).morphisms (torusSurgeryCone R (n + 1)) := by
  simp only [TypeDStructure.mem_morphisms_iff, Sum.forall, Option.forall]
  repeat' first | intro _ | apply And.intro
  all_goals simp [chainToSurgeryConeSucc, surgeryConeSuccToChain, surgeryConeSuccHomotopy,
    mul_add, add_mul, mul_ite, ite_mul, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
    genusOne_pair_three]

/-- The cycle conditions, $`F G = 1` and $`\partial H = G F + 1` for the morphisms $`F`, $`G` and
$`H`. These are identities between explicit matrices over the torus algebra, checked entrywise. The
sums over the generators $`\gamma_j` and $`c_l` are evaluated by {name}`TauCeti.sum_ite_val_add`,
leaving a case analysis on the indices in which every surviving term appears twice and cancels in
characteristic two. -/
private theorem surgeryConeSucc_identities [CharP R 2] (n : ℕ) :
    (torusChainTypeD R n).morphismDifferential (torusSurgeryCone R (n + 1))
        (chainToSurgeryConeSucc R n) = 0 ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusChainTypeD R n)
        (surgeryConeSuccToChain R n) = 0 ∧
      chainToSurgeryConeSucc R n * surgeryConeSuccToChain R n =
        (torusChainTypeD R n).idMorphism ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusSurgeryCone R (n + 1))
          (surgeryConeSuccHomotopy R n) =
        surgeryConeSuccToChain R n * chainToSurgeryConeSucc R n +
          (torusSurgeryCone R (n + 1)).idMorphism := by
  simp only [← Matrix.ext_iff, Sum.forall, Option.forall]
  repeat' first | intro _ | apply And.intro
  -- Evaluate every entry. This is `simp only` since `split_ifs` follows it, which the flexible
  -- linter forbids after a plain `simp`. `ite_ite_distrib_right` moves the guards `j ≤ l` of `F`
  -- inside the indicators of `G`, so that `sum_ite_val_add` and its `j = 0` cases evaluate the
  -- sums; it is pinned to these guards because, unpinned, it loops on the nested indicators.
  all_goals simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl,
    Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, Matrix.zero_apply,
    TypeDStructure.idMorphism_apply, chainToSurgeryConeSucc, surgeryConeSuccToChain,
    surgeryConeSuccHomotopy, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    TypeDStructure.cone_coeff, TypeDStructure.cone_idem, Sum.elim_inl, Sum.elim_inr,
    torusChainTypeD_coeff_none_right, torusChainTypeD_coeff_none_some,
    torusChainTypeD_coeff_some_some, torusChainTypeD_idem_none, torusChainTypeD_idem_some,
    torusRho₂₃TypeD_coeff, torusRho₂₃TypeD_idem, torusSurgeryMap_none, torusSurgeryMap_some,
    Set.subtypeVal_rangeFactorization, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
    genusOne_pair_three, oneStrandIdem_mul_oneStrandIdem, oneStrandIdem_mul_oneStrandChord,
    oneStrandChord_mul_oneStrandIdem, oneStrandChord_mul_oneStrandChord,
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
    add_self_eq_zero_of_charTwo R, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    add_zero, zero_add, add_eq_left, ite_self, Finset.sum_add_distrib, Finset.sum_const_zero,
    Fin.isValue, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, ite_add_zero,
    Fin.ext_iff, Fin.val_zero, Fin.val_last, ite_ite_distrib_right (p := (_ : ℕ) ≤ _),
    sum_ite_val_add, sum_ite_val_eq, sum_ite_eq_val]
  -- Split on the remaining index conditions: the branches with inconsistent conditions on the
  -- indices close by `omega`, and in the others the two sides agree up to the order of the
  -- summands and terms occurring twice, which cancel in characteristic two.
  all_goals split_ifs
  all_goals first
    | omega
    | simp [add_self_eq_zero_of_charTwo R, add_comm]

/-- *The surgery exact triangle $`\infty, -(n + 2), -(n + 1)` of the solid-torus type $`D`
structures.* Over a ring of characteristic two, the chain $`\operatorname{torusChainTypeD}(n)` of
framing $`-(n + 1)`, with generators $`a` and $`c_0, \ldots, c_n`, is homotopy equivalent to the
mapping cone {forward}`TauCeti.StrandsAlgebra.torusSurgeryCone` at $`n + 1` of the surgery map from
$`N_\infty` = {name}`TauCeti.StrandsAlgebra.torusRho₂₃TypeD` to the chain
$`\operatorname{torusChainTypeD}(n + 1)` of framing $`-(n + 2)`, with generators $`y`, $`x` and
$`\gamma_0, \ldots, \gamma_{n+1}`. The morphisms are

* $`F a = \rho_3 \otimes y + \iota_0 \otimes x` and
  $`F c_l = \sum_{j \le l} \iota_1 \otimes \gamma_j` to the cone,
* $`G y = 0`, $`G x = \iota_0 \otimes a`,
  $`G \gamma_j = \iota_1 \otimes c_j + \iota_1 \otimes c_{j-1}` for $`j \le n` (with $`c_{-1} = 0`)
  and $`G \gamma_{n+1} = \rho_2 \otimes a + \iota_1 \otimes c_n` back;

both are cycles, $`F G` is the identity, and the morphism $`H` with the single coefficient
$`\iota_1` from $`\gamma_{n+1}` to $`y` satisfies $`\partial H = G F + 1`. -/
theorem exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ [CharP R 2] (n : ℕ) :
    ∃ F ∈ (torusChainTypeD R n).morphisms (torusSurgeryCone R (n + 1)),
    ∃ G ∈ (torusSurgeryCone R (n + 1)).morphisms (torusChainTypeD R n),
      (torusChainTypeD R n).morphismDifferential (torusSurgeryCone R (n + 1)) F = 0 ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusChainTypeD R n) G = 0 ∧
      F * G = (torusChainTypeD R n).idMorphism ∧
      ∃ H ∈ (torusSurgeryCone R (n + 1)).morphisms (torusSurgeryCone R (n + 1)),
        (torusSurgeryCone R (n + 1)).morphismDifferential (torusSurgeryCone R (n + 1)) H =
          G * F + (torusSurgeryCone R (n + 1)).idMorphism :=
  have ⟨hF, hG, hH⟩ := mem_morphisms_surgeryConeSucc R n
  have ⟨hFc, hGc, hFG, hH'⟩ := surgeryConeSucc_identities R n
  ⟨_, hF, _, hG, hFc, hGc, hFG, _, hH, hH'⟩

end StrandsAlgebra

end TauCeti
