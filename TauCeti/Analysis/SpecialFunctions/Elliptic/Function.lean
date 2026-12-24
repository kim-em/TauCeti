/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import TauCeti.Analysis.Calculus.PeriodicDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic functions

{forward}`PeriodPair.IsEllipticFunction` expresses meromorphy on $`\mathbb{C}` and periodicity under
every vector of a period lattice; periodicity is invariance under the action of the lattice on
$`\mathbb{C}` by translation ({forward}`PeriodPair.map_vadd_of_periodic`).
{forward}`PeriodPair.IsEllipticFunction.deriv` shows that differentiation preserves ellipticity,
using {name}`Meromorphic.deriv` and {name}`Function.Periodic.deriv`.

The elliptic functions for $`L` form the $`\mathbb{C}`-subalgebra
{forward_lean}`PeriodPair.ellipticSubalgebra L` of the functions $`\mathbb{C} \to \mathbb{C}`, with
constants, sums and products taken pointwise (Lang, _Elliptic Functions_, Chapter 1, §2, p. 8). They
are also closed under negation, subtraction, inversion
({forward}`PeriodPair.IsEllipticFunction.inv`), division
({forward}`PeriodPair.IsEllipticFunction.div`), logarithmic differentiation
({forward}`PeriodPair.IsEllipticFunction.logDeriv`), translation
({forward}`PeriodPair.IsEllipticFunction.comp_add_const`), reflection
({forward}`PeriodPair.IsEllipticFunction.comp_neg`) and polynomial expressions
({forward}`PeriodPair.IsEllipticFunction.polynomial_eval`). The Weierstrass function
{forward_lean}`℘` and its derivative are elliptic
({forward}`PeriodPair.isEllipticFunction_weierstrassP`,
{forward}`PeriodPair.isEllipticFunction_derivWeierstrassP`).
-/

public section

namespace PeriodPair

/-- A function $`f : \mathbb{C} \to \mathbb{C}` is elliptic for {lean}`L` if it is meromorphic on
$`\mathbb{C}` and periodic under every vector in {lean}`L.lattice` (Lang, _Elliptic Functions_,
Chapter 1, §1). -/
structure IsEllipticFunction (L : PeriodPair) (f : ℂ → ℂ) : Prop where
  /-- The function is meromorphic on the complex plane. -/
  meromorphic : Meromorphic f
  /-- Every vector in the lattice is a period of the function. -/
  periodic : ∀ l ∈ L.lattice, Function.Periodic f l

/-- A function with every vector of {lean}`L.lattice` as a period is invariant under the action of
the lattice on $`\mathbb{C}` by translation. -/
theorem map_vadd_of_periodic {L : PeriodPair} {f : ℂ → ℂ}
    (hf : ∀ l ∈ L.lattice, Function.Periodic f l) (l : L.lattice) (z : ℂ) : f (l +ᵥ z) = f z := by
  rw [Submodule.vadd_def, vadd_eq_add, add_comm]
  exact hf l l.property z

/-- The Weierstrass function {forward_lean}`℘` of {lean}`L` is elliptic for {lean}`L`. -/
theorem isEllipticFunction_weierstrassP (L : PeriodPair) : L.IsEllipticFunction L.weierstrassP :=
  ⟨L.meromorphic_weierstrassP, fun l hl ↦ L.periodic_weierstrassP ⟨l, hl⟩⟩

/-- The derivative {forward_lean}`℘'` of the Weierstrass function of {lean}`L` is elliptic for
{lean}`L`. -/
theorem isEllipticFunction_derivWeierstrassP (L : PeriodPair) :
    L.IsEllipticFunction L.derivWeierstrassP :=
  ⟨L.meromorphic_derivWeierstrassP, fun l hl ↦ L.periodic_derivWeierstrassP ⟨l, hl⟩⟩

/-- The derivative of an elliptic function for {lean}`L` is elliptic for the same lattice. -/
protected theorem IsEllipticFunction.deriv {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) : L.IsEllipticFunction (deriv f) := by
  refine ⟨hf.meromorphic.deriv, ?_⟩
  exact fun l hl => (hf.periodic l hl).deriv

-- Not @[simp]: preserve `IsEllipticFunction` for closure lemmas such as `.deriv`.
/-- Ellipticity is equivalent to meromorphy and periodicity under every lattice vector. -/
theorem isEllipticFunction_iff {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsEllipticFunction f ↔ Meromorphic f ∧ ∀ l ∈ L.lattice, Function.Periodic f l :=
  ⟨fun hf => ⟨hf.meromorphic, hf.periodic⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsEllipticFunction

variable {L : PeriodPair} {f g : ℂ → ℂ}

/-- A constant function is elliptic for every lattice. -/
protected theorem const (L : PeriodPair) (c : ℂ) : L.IsEllipticFunction fun _ ↦ c :=
  ⟨Meromorphic.const c, fun _ _ _ ↦ rfl⟩

/-- The sum of two elliptic functions for {lean}`L` is elliptic. -/
protected theorem add (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f + g) :=
  ⟨hf.meromorphic.add hg.meromorphic, fun l hl ↦ (hf.periodic l hl).add (hg.periodic l hl)⟩

/-- The product of two elliptic functions for {lean}`L` is elliptic. -/
protected theorem mul (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f * g) :=
  ⟨hf.meromorphic.mul hg.meromorphic, fun l hl ↦ (hf.periodic l hl).mul (hg.periodic l hl)⟩

/-- The negative of an elliptic function for {lean}`L` is elliptic. -/
protected theorem neg (hf : L.IsEllipticFunction f) : L.IsEllipticFunction (-f) :=
  ⟨hf.meromorphic.neg, fun l hl z ↦ by simp only [Pi.neg_apply, hf.periodic l hl z]⟩

/-- The difference of two elliptic functions for {lean}`L` is elliptic. -/
protected theorem sub (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f - g) :=
  ⟨hf.meromorphic.sub hg.meromorphic, fun l hl ↦ (hf.periodic l hl).sub (hg.periodic l hl)⟩

/-- The pointwise inverse of an elliptic function for {lean}`L` is elliptic. Together with the
subalgebra structure, this is the closure underlying the classical fact, not formalized here,
that all elliptic functions for {lean}`L` form a field once functions equal off a discrete set are
identified (Lang, _Elliptic Functions_, Chapter 1, §2). -/
protected theorem inv (hf : L.IsEllipticFunction f) : L.IsEllipticFunction f⁻¹ :=
  ⟨hf.meromorphic.inv, fun l hl z ↦ by simp only [Pi.inv_apply, hf.periodic l hl z]⟩

/-- The pointwise quotient of two elliptic functions for {lean}`L` is elliptic. -/
protected theorem div (hf : L.IsEllipticFunction f) (hg : L.IsEllipticFunction g) :
    L.IsEllipticFunction (f / g) :=
  ⟨hf.meromorphic.div hg.meromorphic, fun l hl ↦ (hf.periodic l hl).div (hg.periodic l hl)⟩

/-- The logarithmic derivative $`f' / f` of an elliptic function for {lean}`L` is elliptic. -/
protected theorem logDeriv (hf : L.IsEllipticFunction f) : L.IsEllipticFunction (logDeriv f) := by
  rw [logDeriv]
  exact hf.deriv.div hf

/-- A translate $`z \mapsto f (z + a)` of an elliptic function for {lean}`L` is elliptic. -/
protected theorem comp_add_const (hf : L.IsEllipticFunction f) (a : ℂ) :
    L.IsEllipticFunction fun z ↦ f (z + a) :=
  ⟨Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.2 hf.meromorphic,
    fun l hl ↦ (hf.periodic l hl).add_const a⟩

/-- If {lean}`f` is elliptic for {lean}`L'` and $`a \Lambda \subseteq \Lambda'`, then
{lean}`fun z ↦ f (a * z + b)` is elliptic for {lean}`L`. -/
protected theorem comp_mul_add {L' : PeriodPair} (hf : L'.IsEllipticFunction f) (a b : ℂ)
    (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) :
    L.IsEllipticFunction fun z ↦ f (a * z + b) :=
  ⟨fun z ↦ (hf.meromorphic _).comp_analyticAt (g := fun z ↦ a * z + b) (by fun_prop),
    fun l hl z ↦ by
      rw [mul_add, add_right_comm]
      exact hf.periodic _ (h l hl) _⟩

/-- If {lean}`f` is elliptic for {lean}`L'` and $`a \Lambda \subseteq \Lambda'`, then
{lean}`fun z ↦ f (a * z)` is elliptic for {lean}`L`. -/
protected theorem comp_mul {L' : PeriodPair} (hf : L'.IsEllipticFunction f) (a : ℂ)
    (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) : L.IsEllipticFunction fun z ↦ f (a * z) := by
  simpa using hf.comp_mul_add a 0 h

/-- The reflection $`z \mapsto f (-z)` of an elliptic function for {lean}`L` is elliptic. -/
protected theorem comp_neg (hf : L.IsEllipticFunction f) : L.IsEllipticFunction fun z ↦ f (-z) :=
  ⟨meromorphicOn_univ.1 (hf.meromorphic.comp_analyticOnNhd analyticOnNhd_id.neg), fun l hl z ↦ by
    rw [neg_add, ← sub_eq_add_neg]
    exact (hf.periodic l hl).sub_eq (-z)⟩

end IsEllipticFunction

/-- The elliptic functions for {lean}`L` form a $`\mathbb{C}`-subalgebra of the functions
$`\mathbb{C} \to \mathbb{C}`, with constants, sums and products taken pointwise. -/
def ellipticSubalgebra (L : PeriodPair) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | L.IsEllipticFunction f}
  mul_mem' := fun hf hg ↦ hf.mul hg
  add_mem' := fun hf hg ↦ hf.add hg
  algebraMap_mem' := fun c ↦ IsEllipticFunction.const L c

@[simp]
theorem mem_ellipticSubalgebra {L : PeriodPair} {f : ℂ → ℂ} :
    f ∈ L.ellipticSubalgebra ↔ L.IsEllipticFunction f :=
  Iff.rfl

/-- A polynomial {lean}`fun z ↦ P.eval (f z)` in an elliptic function {lean}`f` for {lean}`L` is
elliptic: it is the evaluation of {lean}`P` at {lean}`f` in the subalgebra
{lean}`PeriodPair.ellipticSubalgebra L`.
-/
protected theorem IsEllipticFunction.polynomial_eval {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (P : Polynomial ℂ) :
    L.IsEllipticFunction fun z ↦ P.eval (f z) := by
  have h := (Polynomial.aeval (⟨f, mem_ellipticSubalgebra.2 hf⟩ : L.ellipticSubalgebra) P).property
  rw [Polynomial.aeval_subalgebra_coe] at h
  convert mem_ellipticSubalgebra.1 h using 1
  ext z
  simp [Polynomial.aeval_fn_apply]

end PeriodPair
