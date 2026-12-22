/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.Algebra.TemperleyLieb.Category.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagrammatic Markov trace and the conditional expectation

For a commutative ring $`R` and a loop value $`\delta : R`, closing the last strand of a diagram on
$`n + 1` strands to the right gives a diagram on $`n` strands: this is the *conditional expectation*
{forward_lean (ns := TauCeti.TLAlg)}`(condExp R δ n : TLAlg R δ (n + 1) →ₗ[R] TLAlg R δ n)`, the
composite
$`x \mapsto (𝟙 \otimes \operatorname{cup}) \gg (x \otimes 𝟙) \gg (𝟙 \otimes \operatorname{cap})` in
the linear Temperley–Lieb category. Closing every strand in this way, from the right, gives the
*diagrammatic Markov trace*
{forward_lean (ns := TauCeti.TLAlg)}`(trace R δ n : TLAlg R δ n →ₗ[R] R)`: a diagram with $`c`
closed circles after closing all its strands is sent to $`\delta^c`. The trace is unnormalized,
{tactic}`trace 1 = δ ^ n`.

The expectation is a bimodule map over the algebra on $`n` strands included by
{name}`TauCeti.TLAlg.incl`:
$`\operatorname{condExp}(\operatorname{incl}(a) \cdot x \cdot \operatorname{incl}(b)) = a \cdot \operatorname{condExp}(x) \cdot b`.
It multiplies the image of the tower inclusion by $`\delta` and sends the last generator to $`1`.
The trace on $`n + 1` strands is the trace on $`n` strands of the expectation, so the trace
satisfies the compatibility {tactic}`trace (incl x) = δ * trace x` and the *Markov property*
{tactic}`trace (incl x * e_last) = trace x`.

Traciality, the comparison with the Markov traces of the presented algebras and the uniqueness of
the diagrammatic trace are in {module -checked}`TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace`.

## Main definitions

* {forward}`TauCeti.TLAlg.condExp`: the conditional expectation closing the last strand.
* {forward}`TauCeti.TLAlg.trace`: the diagrammatic Markov trace closing all strands.

## Main results

* {forward}`TauCeti.TLAlg.condExp_incl_mul_mul_incl`, {forward}`TauCeti.TLAlg.condExp_incl_mul`,
  {forward}`TauCeti.TLAlg.condExp_mul_incl`: the expectation is a bimodule map.
* {forward}`TauCeti.TLAlg.condExp_incl`, {forward}`TauCeti.TLAlg.condExp_e_last`: the expectation of
  an included element and of the last generator.
* {forward}`TauCeti.TLAlg.trace_one`, {forward}`TauCeti.TLAlg.trace_incl`,
  {forward}`TauCeti.TLAlg.trace_incl_mul_e_last`: the normalization, the compatibility with the
  tower and the Markov property.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25, §§3–4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, _Coxeter graphs and towers of algebras_,
  MSRI Publications 14, Springer, 1989, §2.8.
* J. Chen, _The Temperley–Lieb categories and skein modules_, arXiv:1502.06845, Definition 2.1.7
  and Lemma 5.1.5.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

namespace TLAlg

variable (R : Type u) [CommRing R] (δ : R)

/-! ### The conditional expectation -/

/-- The *conditional expectation* $`\mathrm{TL}_{n+1} \to \mathrm{TL}_n`: close the last strand of a
diagram on $`n + 1` strands to the right, by a cup below and a cap above,
$`x \mapsto \rho^{-1} \gg (𝟙 \otimes \eta) \gg \alpha^{-1} \gg (x \otimes 𝟙) \gg \alpha \gg (𝟙 \otimes \varepsilon) \gg \rho`,
where the coevaluation $`\eta` and the evaluation $`\varepsilon` of {lean}`TLCat.of 1` are
{name}`TLCat.cup` and {name}`TLCat.cap`. A circle closed in the process evaluates to {lean}`δ`. -/
noncomputable def condExp (n : ℕ) : TLAlg R δ (n + 1) →ₗ[R] TLAlg R δ n where
  toFun x := End.of ((ρ_ (TLCat.of n)).inv ≫ TLCat.of n ◁ η_ (TLCat.of 1) (TLCat.of 1) ≫
    (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).inv ≫ x.asHom ▷ TLCat.of 1 ≫
    (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).hom ≫ TLCat.of n ◁ ε_ (TLCat.of 1) (TLCat.of 1) ≫
    (ρ_ (TLCat.of n)).hom)
  map_add' x y := by ext1; simp
  map_smul' r x := by ext1; simp

variable {R δ}

/-- The defining formula of the conditional expectation. -/
theorem asHom_condExp {n : ℕ} (x : TLAlg R δ (n + 1)) :
    (condExp R δ n x).asHom = (ρ_ (TLCat.of n)).inv ≫ TLCat.of n ◁ η_ (TLCat.of 1) (TLCat.of 1) ≫
      (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).inv ≫ x.asHom ▷ TLCat.of 1 ≫
      (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).hom ≫ TLCat.of n ◁ ε_ (TLCat.of 1) (TLCat.of 1) ≫
      (ρ_ (TLCat.of n)).hom :=
  (rfl)

/-- *The expectation is a bimodule map* over the algebra on {lean}`n` strands, included by adding a
strand on the right:
$`\operatorname{condExp}(\operatorname{incl}(a) \cdot x \cdot \operatorname{incl}(b)) = a \cdot \operatorname{condExp}(x) \cdot b`.
-/
theorem condExp_incl_mul_mul_incl {n : ℕ} (a b : TLAlg R δ n) (x : TLAlg R δ (n + 1)) :
    condExp R δ n (incl R δ n a * x * incl R δ n b) = a * condExp R δ n x * b := by
  ext1
  simp only [asHom_condExp, End.mul_asHom, asHom_incl, comp_whiskerRight, Category.assoc]
  -- Slide `b` below the cup and `a` above the cap.
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- The expectation is a left module map:
{lean}`condExp R δ n (incl R δ n a * x) = a * condExp R δ n x`. -/
theorem condExp_incl_mul {n : ℕ} (a : TLAlg R δ n) (x : TLAlg R δ (n + 1)) :
    condExp R δ n (incl R δ n a * x) = a * condExp R δ n x := by
  simpa using condExp_incl_mul_mul_incl a 1 x

/-- The expectation is a right module map:
{lean}`condExp R δ n (x * incl R δ n b) = condExp R δ n x * b`. -/
theorem condExp_mul_incl {n : ℕ} (x : TLAlg R δ (n + 1)) (b : TLAlg R δ n) :
    condExp R δ n (x * incl R δ n b) = condExp R δ n x * b := by
  simpa using condExp_incl_mul_mul_incl 1 b x

/-- The expectation of the unit is {lean}`δ`: closing a straight strand gives one circle. -/
@[simp]
theorem condExp_one (n : ℕ) : condExp R δ n 1 = δ • 1 := by
  ext1
  -- Normalizing the objects makes the associators transports along `rfl`.
  simp only [asHom_condExp, End.one_asHom, id_whiskerRight, TLCat.associator_hom,
    TLCat.associator_inv, TLCat.tensorObj_of, eqToHom_refl, Category.id_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, TLCat.coevaluation_comp_evaluation_one]
  simp

/-- Closing the added strand of an included element is a closed circle:
{lean}`condExp R δ n (incl R δ n a) = δ • a`.
-/
@[simp]
theorem condExp_incl {n : ℕ} (a : TLAlg R δ n) : condExp R δ n (incl R δ n a) = δ • a := by
  simpa using condExp_incl_mul a 1

/-- *The expectation of the last generator is $`1`*: closing the last strand of $`e_{n+1}` on
$`n + 2` strands straightens a zigzag. -/
@[simp]
theorem condExp_e_last (n : ℕ) : condExp R δ (n + 1) (e R δ (Fin.last n)) = 1 := by
  ext1
  rw [asHom_condExp, asHom_e_last, End.one_asHom, TLCat.coevaluation_one, TLCat.evaluation_one]
  -- Split the `n + 1` strands left of the cup and of the cap as `n` strands and one strand.
  rw [TLCat.whiskerLeft_of_add n 1, TLCat.whiskerLeft_of_add n 1, tensor_whiskerLeft,
    tensor_whiskerLeft, whisker_assoc]
  -- Normalizing the objects makes the structural isomorphisms transports along `rfl`.
  simp only [TLCat.associator_hom, TLCat.associator_inv, TLCat.rightUnitor_hom,
    TLCat.rightUnitor_inv, TLCat.tensorObj_of, TLCat.tensorUnit_eq, Nat.add_zero, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  -- What remains is `n` straight strands to the left of the two zigzags.
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp [TLCat.tensorObj_of]

/-- Closing the last strand of
$`\operatorname{incl}(a) \cdot e_{\mathrm{last}} \cdot \operatorname{incl}(b)` straightens the
zigzag:
$`\operatorname{condExp}(\operatorname{incl}(a) \cdot e_{\mathrm{last}} \cdot \operatorname{incl}(b)) = a \cdot b`.
-/
@[simp]
theorem condExp_incl_mul_e_last_mul_incl {n : ℕ} (a b : TLAlg R δ (n + 1)) :
    condExp R δ (n + 1) (incl R δ (n + 1) a * e R δ (Fin.last n) * incl R δ (n + 1) b) = a * b := by
  rw [condExp_incl_mul_mul_incl, condExp_e_last, mul_one]

/-- Closing the last strand of $`\operatorname{incl}(a) \cdot e_{\mathrm{last}}` gives {lean}`a`. -/
@[simp]
theorem condExp_incl_mul_e_last {n : ℕ} (a : TLAlg R δ (n + 1)) :
    condExp R δ (n + 1) (incl R δ (n + 1) a * e R δ (Fin.last n)) = a := by
  rw [condExp_incl_mul, condExp_e_last, mul_one]

/-! ### The diagrammatic Markov trace -/

variable (R δ) in
/-- The *diagrammatic Markov trace* $`\mathrm{TL}_n \to R`: close every strand to the right, one at
a time from the last one, and read off the resulting multiple of the empty diagram. So a diagram is
sent to $`\delta^c`, where $`c` is the number of circles of its closure; the trace is unnormalized,
{tactic}`trace 1 = δ ^ n`. -/
noncomputable def trace : ∀ n : ℕ, TLAlg R δ n →ₗ[R] R
  | 0 => TLCat.endZeroAlgEquiv.toLinearMap
  | n + 1 => trace n ∘ₗ condExp R δ n

/-- On no strands, the trace is the identification of $`\operatorname{End}(\operatorname{of}(0))`
with {lean}`R`. -/
@[simp]
theorem trace_zero_strands (x : TLAlg R δ 0) : trace R δ 0 x = TLCat.endZeroAlgEquiv x :=
  (rfl)

/-- *The trace factors through the expectation*: closing the last strand and then the others
is closing all strands. -/
@[simp]
theorem trace_condExp {n : ℕ} (x : TLAlg R δ (n + 1)) :
    trace R δ n (condExp R δ n x) = trace R δ (n + 1) x :=
  (rfl)

/-- *Compatibility with the tower*: adding a strand multiplies the trace by {lean}`δ`. -/
@[simp]
theorem trace_incl {n : ℕ} (x : TLAlg R δ n) :
    trace R δ (n + 1) (incl R δ n x) = δ * trace R δ n x := by
  rw [← trace_condExp, condExp_incl, map_smul, smul_eq_mul]

/-- A family of linear forms on the diagram algebras that sends the unit on no strands to $`1` and
is multiplied by {lean}`δ` under the tower inclusion sends the unit on {lean}`n` strands to
$`\delta^n`. -/
theorem map_one_eq_pow {f : ∀ n : ℕ, TLAlg R δ n →ₗ[R] R} (h_zero : f 0 1 = 1)
    (h_incl : ∀ n (x : TLAlg R δ n), f (n + 1) (incl R δ n x) = δ * f n x) (n : ℕ) :
    f n 1 = δ ^ n := by
  induction n with
  | zero => rw [h_zero, pow_zero]
  | succ n ih => rw [← map_one (incl R δ n), h_incl, ih, pow_succ']

/-- The trace of the identity on {lean}`n` strands is $`\delta^n`, the value of {lean}`n` nested
circles. -/
@[simp]
theorem trace_one (n : ℕ) : trace R δ n 1 = δ ^ n :=
  map_one_eq_pow (by simp) (fun _ ↦ trace_incl) n

/-- *The Markov property*: closing $`\operatorname{incl}(x) \cdot e_{\mathrm{last}}` on $`n + 2`
strands is closing {lean}`x` on $`n + 1` strands. -/
@[simp]
theorem trace_incl_mul_e_last {n : ℕ} (x : TLAlg R δ (n + 1)) :
    trace R δ (n + 2) (incl R δ (n + 1) x * e R δ (Fin.last n)) = trace R δ (n + 1) x := by
  rw [← trace_condExp, condExp_incl_mul_e_last]

end TLAlg

end TauCeti
