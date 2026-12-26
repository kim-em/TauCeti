/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Puiseux.FiniteExtension
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Residue
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues on ramified levels and on finite extensions of $`K(\!(X)\!)`

Let $`K` be a field and $`d` a positive integer. On the ramified level $`K(\!(u)\!)` over
$`K(\!(t)\!)`, with $`t = u^d`, a form $`x\,dt` is written in the level parameter as
$`x \cdot d(u^d)/du \cdot du`, and its residue {forward}`TauCeti.LaurentSeries.Level.residue`
applied to $`K`, $`d` and $`x` is the coefficient of $`u^{-1}` in $`x \cdot d(u^d)/du`. Since
$`d(u^d)/du = d u^{d - 1}`, it is $`d` times the coefficient of $`u^{-d}` in $`x`. On a base form
$`f\,dt`, $`f \in K(\!(t)\!)`, it is $`d` times the residue of $`f\,dt`, and on the actual level
$`d` of the Puiseux field it is $`d` times the rational-exponent residue
{name}`TauCeti.puiseuxField.residue`.

This residue is invariant under every automorphism of the level over $`K(\!(t)\!)`, in every
characteristic. Such an automorphism sends $`u` to $`\eta u` for a $`d`-th root of unity
$`\eta \in K` ({name}`TauCeti.LaurentSeries.Level.kummer_surjective`), so it is the coordinate
change $`u \mapsto \eta u`; it multiplies the coefficient of $`u^{-d}` by $`\eta^{-d} = 1`.
Consequently, for an extension $`L` of $`K(\!(t)\!)`, the residue
$`\operatorname{Res}_u(\varphi(x, dt))` computed through an isomorphism of $`K(\!(t)\!)`-algebras
$`\varphi : L \to K(\!(u)\!)` does not depend on $`\varphi`, since two choices differ by an
automorphism of the level.

When $`K` is algebraically closed of characteristic zero, every extension of $`K(\!(t)\!)` of degree
$`e` is isomorphic to the level $`K(\!(u)\!)`, $`u^e = t`
({name}`TauCeti.LaurentSeries.Level.algEquivOfFinrankEq`), so every finite extension $`L` carries a
residue of forms {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq`, computed through any
such isomorphism and preserved by isomorphisms of extensions. This residue is the coefficient of
$`t^{-1}` in $`\operatorname{Tr}_{L/K(\!(t)\!)}(x)`, so it can be computed without choosing a level
presentation. For a tower $`L/M/K(\!(t)\!)`, transitivity of trace gives
$`\operatorname{Res}_M(\operatorname{Tr}_{L/M}(x) dt) = \operatorname{Res}_L(x dt)`. All residues
use the same base differential $`dt`; the ramification factors are already included in the residue.

## Main definitions

* {forward}`TauCeti.LaurentSeries.Level.residue` (for $`K` and $`d`): the residue of $`x\,dt` on the
  level $`K(\!(u)\!)`, $`u^d = t`.
* {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq`: the residue of $`x\,dt` on a finite
  extension of $`K(\!(t)\!)`, for $`K` algebraically closed of characteristic zero.

## Main results

* {forward}`TauCeti.LaurentSeries.Level.residue_eq_nsmul_coeff`: the residue of $`x\,dt` is $`d`
  times the coefficient of $`u^{-d}` in $`x`.
* {forward}`TauCeti.LaurentSeries.Level.residue_algebraMap`: on base forms, the residue is
  multiplied by the degree $`d`.
* {forward}`TauCeti.LaurentSeries.Level.residue_eq_nsmul_residue_toPuiseux`: on the Puiseux field,
  the level residue is $`d` times the rational-exponent residue.
* {forward}`TauCeti.LaurentSeries.Level.residue_algEquiv_apply`: the residue is invariant under the
  automorphisms of the level over $`K(\!(t)\!)`.
* {forward}`TauCeti.LaurentSeries.Level.residue_apply_eq_of_algEquiv`: the residue computed through
  an isomorphism with the level does not depend on the isomorphism.
* {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq_apply`: the residue of a finite extension
  is computed through any isomorphism with the level.
* {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq_eq_coeff_neg_one_trace`: the residue of
  $`x\,dt` is the coefficient of $`t^{-1}` in its trace to the base Laurent field.
* {forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq_trace`: trace preserves residues in
  finite towers, with every form expressed as a multiple of the same base differential $`dt`.

The trace comparison transports {name}`TauCeti.LaurentSeries.Level.coeff_neg_one_trace` using
Mathlib's {name}`Algebra.trace_eq_of_algEquiv` and {name}`Algebra.trace_trace`.

## References

* J. Tate, _Residues of differentials on curves_, Ann. Sci. ÉNS 1 (1968).
-/

public section

open HahnSeries LaurentSeries Module
open scoped LaurentSeries

namespace TauCeti.LaurentSeries.Level

section Residue

variable (K : Type*) [Field K] (d : ℕ+)

/-- The *residue* of the form $`x\,dt` on the ramified level $`K(\!(u)\!)`, $`u^d = t`: the
coefficient of $`u^{-1}` in $`x \cdot d(u^d)/du`, since $`dt = d(u^d)`. -/
noncomputable def residue : Level K d →+ K where
  toFun x := (ringEquivLaurentSeries K d x * derivative K (single (d : ℤ) 1)).coeff (-1)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

variable {K d}

/-- The residue of $`x\,dt` on level {lean}`d` is the coefficient of $`u^{-1}` in
$`x \cdot d(u^d)/du`. -/
theorem residue_apply (x : Level K d) :
    residue K d x =
      (ringEquivLaurentSeries K d x * derivative K (single (d : ℤ) 1)).coeff (-1) :=
  (rfl)

/-- The residue of $`x\,dt` on level {lean}`d` is {lean}`d` times the coefficient of $`u^{-d}` in
{lean}`x`. -/
theorem residue_eq_nsmul_coeff (x : Level K d) :
    residue K d x = (d : ℕ) • (ringEquivLaurentSeries K d x).coeff (-d) := by
  rw [residue_apply, puiseuxField.coeff_neg_one_mul_derivative_single_eq_nsmul_residue,
    puiseuxField.residue_levelEmbedding]

/-- On level {lean}`d`, the residue of a base form $`f\,dt`, $`f \in K(\!(t)\!)`, is {lean}`d` times
its residue $`\operatorname{Res}_t(f(dt))`. -/
@[simp]
theorem residue_algebraMap (f : K⸨X⸩) :
    residue K d (Algebra.algebraMap K⸨X⸩ (Level K d) f) = (d : ℕ) • f.coeff (-1) := by
  rw [residue_eq_nsmul_coeff, algebraMap_apply, ← mul_neg_one, coeff_expand_mul]

/-- The residue on level {lean}`d` is {lean}`K`-linear: the residue of $`(a x)\,dt`, for a constant
$`a \in K`, is {lean}`a` times the residue of $`x\,dt`. -/
@[simp]
theorem residue_algebraMap_algebraMap_mul (a : K) (x : Level K d) :
    residue K d (Algebra.algebraMap K⸨X⸩ (Level K d) (Algebra.algebraMap K K⸨X⸩ a) * x) =
      a * residue K d x := by
  rw [residue_eq_nsmul_coeff, residue_eq_nsmul_coeff, map_mul, algebraMap_apply, AlgHom.commutes,
    _root_.LaurentSeries.algebraMap_apply, C_mul_eq_smul, coeff_smul, smul_eq_mul, mul_smul_comm]

/-- Embedded in the Puiseux field, the residue of $`x\,dt` on level {lean}`d` is {lean}`d` times the
rational-exponent residue, the coefficient of $`t^{-1}`. -/
theorem residue_eq_nsmul_residue_toPuiseux (x : Level K d) :
    residue K d x = (d : ℕ) • puiseuxField.residue K (toPuiseux K d x) := by
  rw [residue_apply, puiseuxField.coeff_neg_one_mul_derivative_single_eq_nsmul_residue,
    toPuiseux_apply]

/-- The residue on level {lean}`d` is invariant under every automorphism of the level over
$`K(\!(t)\!)`, over every field {lean}`K`: such an automorphism is a Kummer automorphism
$`u \mapsto \eta u`, which multiplies the coefficient of $`u^{-d}` by $`\eta^{-d} = 1`. -/
@[simp]
theorem residue_algEquiv_apply (σ : Level K d ≃ₐ[K⸨X⸩] Level K d) (x : Level K d) :
    residue K d (σ x) = residue K d x := by
  obtain ⟨η, rfl⟩ := kummer_surjective σ
  have hη : (η : Kˣ) ^ (-(d : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, (mem_rootsOfUnity _ _).mp η.prop, inv_one]
  rw [residue_eq_nsmul_coeff, residue_eq_nsmul_coeff, ringEquivLaurentSeries_kummer,
    TauCeti.LaurentSeries.coeff_rescale, hη, Units.val_one, one_mul]

/-- *Independence of the chosen isomorphism.* For an extension {lean}`L` of $`K(\!(t)\!)`, the
residue of $`x\,dt` computed through an isomorphism $`L \to K(\!(u)\!)` of $`K(\!(t)\!)`-algebras
with the level, $`u^d = t`, does not depend on the isomorphism. -/
theorem residue_apply_eq_of_algEquiv {L : Type*} [Semiring L] [Algebra K⸨X⸩ L]
    (φ ψ : L ≃ₐ[K⸨X⸩] Level K d) (x : L) :
    residue K d (φ x) = residue K d (ψ x) := by
  rw [← residue_algEquiv_apply (φ.symm.trans ψ), AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

end Residue

section FiniteExtension

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  {L : Type*} [Field L] [Algebra K⸨X⸩ L] {e : ℕ+}

/-- The *residue* of the form $`x\,dt` on an extension {lean}`L` of $`K(\!(t)\!)` of degree
{lean}`e`, for {lean}`K` algebraically closed of characteristic zero: the level residue of the image
of $`x` under an isomorphism $`L \to K(\!(u)\!)` of $`K(\!(t)\!)`-algebras, $`u^e = t`. It does not
depend on the isomorphism ({forward}`TauCeti.LaurentSeries.Level.residueOfFinrankEq_apply`). -/
noncomputable def residueOfFinrankEq (h : finrank K⸨X⸩ L = e) : L →+ K :=
  (residue K e).comp (algEquivOfFinrankEq h).toAddMonoidHom

/-- The residue of a finite extension is computed through any isomorphism with the level. -/
theorem residueOfFinrankEq_apply (h : finrank K⸨X⸩ L = e) (φ : L ≃ₐ[K⸨X⸩] Level K e) (x : L) :
    residueOfFinrankEq h x = residue K e (φ x) :=
  residue_apply_eq_of_algEquiv _ φ x

/-- The residue of a finite extension is {lean}`K`-linear: the residue of $`(a x)\,dt`, for a
constant $`a \in K`, is {lean}`a` times the residue of $`x\,dt`. -/
@[simp]
theorem residueOfFinrankEq_algebraMap_algebraMap_mul (h : finrank K⸨X⸩ L = e) (a : K) (x : L) :
    residueOfFinrankEq h (Algebra.algebraMap K⸨X⸩ L (Algebra.algebraMap K K⸨X⸩ a) * x) =
      a * residueOfFinrankEq h x := by
  rw [residueOfFinrankEq_apply h (algEquivOfFinrankEq h), map_mul, AlgEquiv.commutes,
    residue_algebraMap_algebraMap_mul, residueOfFinrankEq_apply h (algEquivOfFinrankEq h)]

/-- The residue of finite extensions is preserved by isomorphisms of extensions of $`K(\!(t)\!)`. -/
@[simp]
theorem residueOfFinrankEq_algEquiv_apply {L' : Type*} [Field L'] [Algebra K⸨X⸩ L']
    (h : finrank K⸨X⸩ L = e) (h' : finrank K⸨X⸩ L' = e) (ψ : L ≃ₐ[K⸨X⸩] L') (x : L) :
    residueOfFinrankEq h' (ψ x) = residueOfFinrankEq h x := by
  rw [residueOfFinrankEq_apply h' (ψ.symm.trans (algEquivOfFinrankEq h)),
    residueOfFinrankEq_apply h (algEquivOfFinrankEq h), AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]

/-- The residue of $`x\,dt` in a finite extension is the residue of its trace down to the
base Laurent field. This computes the residue without a choice of level presentation. -/
theorem residueOfFinrankEq_eq_coeff_neg_one_trace (h : finrank K⸨X⸩ L = e) (x : L) :
    residueOfFinrankEq h x = (Algebra.trace K⸨X⸩ L x).coeff (-1) := by
  rw [residueOfFinrankEq_apply h (algEquivOfFinrankEq h), residue_apply,
    ← coeff_neg_one_trace, Algebra.trace_eq_of_algEquiv]

/-- Trace preserves residues in any tower of finite extensions of $`K(\!(t)\!)`, with every
form expressed as a multiple of the same base differential $`dt`. -/
theorem residueOfFinrankEq_trace {M : Type*} [Field M] [Algebra K⸨X⸩ M]
    [Algebra M L] [IsScalarTower K⸨X⸩ M L] {d : ℕ+}
    (hM : finrank K⸨X⸩ M = d) (hL : finrank K⸨X⸩ L = e) (x : L) :
    residueOfFinrankEq hM (Algebra.trace M L x) = residueOfFinrankEq hL x := by
  have : FiniteDimensional K⸨X⸩ M := .of_finrank_pos (hM ▸ d.pos)
  have : FiniteDimensional K⸨X⸩ L := .of_finrank_pos (hL ▸ e.pos)
  have : FiniteDimensional M L := .right K⸨X⸩ M L
  rw [residueOfFinrankEq_eq_coeff_neg_one_trace,
    residueOfFinrankEq_eq_coeff_neg_one_trace, Algebra.trace_trace]

end FiniteExtension

end TauCeti.LaurentSeries.Level
