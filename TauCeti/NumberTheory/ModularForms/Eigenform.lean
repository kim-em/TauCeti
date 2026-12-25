/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import scripts.DocRoles

set_option doc.verso true

/-!
# Good Hecke eigenforms

A cusp form is a _good Hecke eigenform_ when it is a simultaneous eigenvector of the Hecke operators
$`T_n` for every $`n` coprime to the level. This file names that condition as
{forward (full := HeckeRing.GL2.IsEigenformAwayFromLevel)}`IsEigenformAwayFromLevel` and records the
one fact that makes it usable: for such a form, the $`T_p` eigenvalue at a good prime is the $`p`-th
Fourier coefficient.

## Why "away from level"

The eigenvector condition is imposed only at $`n` coprime to $`N`. At the bad primes $`p \mid N` the
operator $`U_p` is a different object and a form need not be an eigenvector of it, so naming the
predicate a bare "eigenform" would be a promise it does not keep — hence the qualified name.

## Main declarations

* {forward}`HeckeRing.GL2.IsEigenformAwayFromLevel`: the predicate, with
  {forward}`HeckeRing.GL2.isEigenformAwayFromLevel_def` as its characteristic restatement — the
  module does not expose the definition's body, so that lemma is how downstream callers prove and
  eliminate it.
* {forward}`HeckeRing.GL2.heckeTCuspNat_eq_qExpansion_coeff_smul_of_isEigenformAwayFromLevel`: for a
  normalized good eigenform, the $`T_p` eigenvalue at a good prime is $`a_p(f)`.

No bundled structure is introduced: this is a {lean}`Prop` on an existing {name}`CuspForm`, because
that is what the consumers need.

## Implementation notes

The condition is stated over {name}`HeckeRing.GL2.heckeTCuspNat`, the packaged operator of
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators`, rather than over the raw
double-coset endomorphism it unfolds to. That packaging exists precisely so that statements about
$`T_n` have one spelling.

## Provenance

Adapted from the AINTLIB LeanModularForms project (the source file on GL2 newforms, Chris Birkbeck,
Apache-2.0): the predicate IsEigenform, renamed to
{forward (full := HeckeRing.GL2.IsEigenformAwayFromLevel)}`IsEigenformAwayFromLevel` and restated
over {name}`HeckeRing.GL2.heckeTCuspNat`. The source's all-$`n` variant IsFullEigenform, its bundled
a bare name Eigenform structure and that structure's accessors are deliberately not ported — the
consumers here need the predicate.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} (k : ℤ)
variable [NeZero N]

/-- *A good Hecke eigenform*: {lean}`f` is a simultaneous eigenvector of every $`T_n` with $`n`
coprime to the level {lean}`N`. The eigenvalue system is the witness $`a`. -/
def IsEigenformAwayFromLevel (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : Prop :=
  ∃ a : ℕ+ → ℂ, ∀ n : ℕ+, Nat.Coprime n.val N →
    haveI : NeZero n.val := ⟨n.pos.ne'⟩
    heckeTCuspNat k n.val f = a n • f

/-- The defining equation of {name}`IsEigenformAwayFromLevel`. The module does not expose the
definition's body, so this is how downstream modules prove and eliminate the predicate. -/
theorem isEigenformAwayFromLevel_def (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    IsEigenformAwayFromLevel k f ↔ ∃ a : ℕ+ → ℂ, ∀ n : ℕ+, Nat.Coprime n.val N →
      haveI : NeZero n.val := ⟨n.pos.ne'⟩
      heckeTCuspNat k n.val f = a n • f := Iff.rfl

/-- *The $`T_p` eigenvalue of a normalized good eigenform is its {lean}`p`-th Fourier coefficient.*
For {lean}`p` a prime not dividing the level and {lean}`f` normalized ($`a_1(f) = 1`), the
eigenvector equation at {lean}`p` holds with the scalar named explicitly as $`a_p(f)`.

This is {name}`eq_qExpansion_coeff_of_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_eq_smul` read
through {name}`IsEigenformAwayFromLevel`: that theorem identifies the eigenvalue of a given
eigenvector equation, and this one supplies the equation from the predicate. -/
theorem heckeTCuspNat_eq_qExpansion_coeff_smul_of_isEigenformAwayFromLevel
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : IsEigenformAwayFromLevel k f)
    (hp : p.Prime) (hpN : Nat.Coprime p N) (h1 : (qExpansion 1 f).coeff 1 = 1) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    heckeTCuspNat k p f = ((qExpansion 1 f).coeff p) • f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha⟩ := hf
  -- The witness is indexed by `ℕ+`, so `ha` speaks of `heckeTCuspNat k ↑⟨p, _⟩`. That coercion is
  -- definitionally `p` but not syntactically, so the equation is ascribed rather than rewritten.
  have heq : heckeTCuspNat k p f = a ⟨p, hp.pos⟩ • f := ha ⟨p, hp.pos⟩ hpN
  have hc : heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f = a ⟨p, hp.pos⟩ • f := by
    rwa [heckeTCuspNat_def] at heq
  rw [heq, eq_qExpansion_coeff_of_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_eq_smul k hp hc h1]

end HeckeRing.GL2

end
