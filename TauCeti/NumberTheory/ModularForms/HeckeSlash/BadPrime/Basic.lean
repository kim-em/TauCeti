/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import scripts.DocRoles

set_option doc.verso true

/-!
# The bad-prime operator $`U_p`

For a prime $`p` dividing the level $`N`, the classical operator often denoted $`U_p` is not a
second Hecke operator: it is the bad-prime specialization of the uniform operator $`T_p`. This file
introduces {forward (full := HeckeRing.GL2.heckeUNat)}`heckeUNat` and
{forward (full := HeckeRing.GL2.heckeUCuspNat)}`heckeUCuspNat` as aliases of
{name (full := HeckeRing.GL2.heckeTNat)}`heckeTNat` and
{name (full := HeckeRing.GL2.heckeTCuspNat)}`heckeTCuspNat`, with the hypotheses that $`p` is
prime ({name}`Nat.Prime`) and $`p \mid N` making the bad-prime convention explicit in their
types.

The theorem {forward (full := HeckeRing.GL2.heckeUNat_eq_heckeTNat)}`heckeUNat_eq_heckeTNat` records
this identification. All operational properties of $`U_p` are inherited directly from the existing
$`T_p` API through this equality.

## Main definitions

* {forward}`HeckeRing.GL2.heckeUNat`: the bad-prime alias of $`T_p` on modular forms.
* {forward}`HeckeRing.GL2.heckeUCuspNat`: the corresponding alias on cusp forms.

## Main results

* {forward}`HeckeRing.GL2.heckeUNat_eq_heckeTNat` and
  {forward}`HeckeRing.GL2.heckeUCuspNat_eq_heckeTCuspNat`: *$`U_p = T_p`*.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Propositions 5.2.1--5.2.2 and equations (5.3)--(5.4).
* T. Miyake, _Modular forms_, §4.5, Lemma 4.5.7.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.12.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] (k : ℤ)

/-- *The bad-prime operator $`U_p` on $`M_k(\Gamma_1(N))`.* For a prime $`p \mid N`, this is an
alias of the uniform Hecke operator $`T_p`, not an independently defined operator. -/
noncomputable abbrev heckeUNat (p : ℕ) (hp : p.Prime) (_hpN : p ∣ N) :
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)

/-- *The bad-prime operator $`U_p` on $`S_k(\Gamma_1(N))`.* It is the cusp-form alias of the
uniform operator $`T_p`. -/
noncomputable abbrev heckeUCuspNat (p : ℕ) (hp : p.Prime) (_hpN : p ∣ N) :
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)

/-- *At a prime dividing the level, $`U_p = T_p` on modular forms.* -/
theorem heckeUNat_eq_heckeTNat (hp : p.Prime) (hpN : p ∣ N) :
    heckeUNat (N := N) k p hp hpN =
      heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) :=
  (rfl)

/-- *At a prime dividing the level, $`U_p = T_p` on cusp forms.* -/
theorem heckeUCuspNat_eq_heckeTCuspNat (hp : p.Prime) (hpN : p ∣ N) :
    heckeUCuspNat (N := N) k p hp hpN =
      heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) :=
  (rfl)

end HeckeRing.GL2

end
