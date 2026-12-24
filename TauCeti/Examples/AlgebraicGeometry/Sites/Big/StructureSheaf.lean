/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.RingTheory.RootsOfUnity.Basic

set_option doc.verso true

/-!
# Examples: values of $`\mathbb{G}_a`, $`\mathbb{G}_m` and $`\mu_n` on the big site

Checks on the structure sheaf of the big fpqc site over a scheme $`S` and the sheaves
$`\mathbb{G}_a`, $`\mathbb{G}_m` and $`\mu_n` ({name}`AlgebraicGeometry.Scheme.bigStructureSheaf`,
{name (full := AlgebraicGeometry.Scheme.Ga)}`Ga`, {name (full := AlgebraicGeometry.Scheme.Gm)}`Gm`,
{name (full := AlgebraicGeometry.Scheme.mu)}`mu`), whose values on affine test schemes
$`\operatorname{Spec} R \longrightarrow S` are $`R`, $`R`, $`R^x` and the $`n`-th roots of unity of
$`R` ({name (full := AlgebraicGeometry.Scheme.gaObjSpecEquiv)}`Scheme.gaObjSpecEquiv`,
{name (full := AlgebraicGeometry.Scheme.gmObjSpecEquiv)}`Scheme.gmObjSpecEquiv`,
{name (full := AlgebraicGeometry.Scheme.muObjSpecEquiv)}`Scheme.muObjSpecEquiv`):

* the big structure sheaf vanishes on the empty test scheme;
* $`\mathbb{G}_m(\operatorname{Spec} \mathbb{Q}) = \mathbb{Q}^x`, and
  $`\mu_2(\operatorname{Spec} \mathbb{Q})` has two elements;
* in characteristic $`p`, $`\mu_{p^j}` has only the trivial section on every reduced test scheme,
  but the section $`1 + \varepsilon` of $`\mu_p` on
  $`\operatorname{Spec} \mathbb{F}_p[\varepsilon]/(\varepsilon^p)` is nontrivial, so $`\mu_p` is not
  the zero sheaf over $`\mathbb{F}_p`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

namespace TauCeti.AlgebraicGeometry.BigSiteExamples

universe u

variable {S : Scheme.{u}}

/-- *The big structure sheaf vanishes on the empty test scheme*: its value is the zero ring. -/
theorem subsingleton_bigStructureSheaf_obj_of_isEmpty (T : Over S) [IsEmpty T.left] :
    Subsingleton ((Scheme.bigStructureSheaf S).obj.obj (op T)) := by
  rw [Scheme.bigStructureSheaf_obj]
  infer_instance

/-- The rational numbers as an object of {name}`CommRingCat`. -/
abbrev ratRing : CommRingCat := .of ℚ

/-- *$`\mathbb{G}_m(\operatorname{Spec} \mathbb{Q}) = \mathbb{Q}^x`*: the value of $`\mathbb{G}_m`
over $`\operatorname{Spec} \mathbb{Q}` on $`\operatorname{Spec} \mathbb{Q}` itself. -/
noncomputable def gmObjSpecRatEquiv :
    (Scheme.Gm (Spec ratRing)).obj.obj (op (Over.mk (𝟙 (Spec ratRing)))) ≃+ Additive ℚˣ :=
  Scheme.gmObjSpecEquiv _ ratRing (𝟙 _)

/-- *$`\mu_2(\operatorname{Spec} \mathbb{Q})` has two elements*: the value of $`\mu_2` over
$`\operatorname{Spec} \mathbb{Q}` on $`\operatorname{Spec} \mathbb{Q}` itself is
{lean}`rootsOfUnity 2 ℚ` $`= \{\pm 1\}`. -/
theorem card_muObjSpecRat :
    Nat.card ((Scheme.mu (Spec ratRing) 2).obj.obj (op (Over.mk (𝟙 (Spec ratRing))))) =
      2 := by
  rw [Nat.card_congr ((Scheme.muObjSpecEquiv _ 2 ratRing (𝟙 _)).toEquiv.trans Additive.toMul)]
  exact (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by norm_num)).card_rootsOfUnity

/-- *$`\mu_{p^j}` vanishes on reduced test schemes in characteristic {lean}`p`.* For every
{lean}`S`-scheme {lean}`T` that is reduced and whose global sections have exponential characteristic
{lean}`p`, $`\mu_{p^j}(T)` is trivial: a $`p^j`-th root of unity $`u` satisfies
$`(u - 1)^{p^j} = 0`.
-/
theorem subsingleton_mu_obj_of_isReduced (p j : ℕ) (T : Over S) [IsReduced T.left]
    [ExpChar Γ(T.left, ⊤) p] : Subsingleton ((Scheme.mu S (p ^ j)).obj.obj (op T)) := by
  rw [Scheme.mu_obj]
  have := subsingleton_rootsOfUnity_prime_pow (R := Γ(T.left, ⊤)) p j
  infer_instance

/-- *$`\mu_p` is nonzero on a nonreduced test scheme in characteristic {lean}`p`.* If {lean}`R` has
characteristic {lean}`p` and a nonzero element {lean}`ε` with $`\varepsilon^p = 0`, then
$`1 + \varepsilon` is a {lean}`p`-th root of unity different from $`1`, so
$`\mu_p(\operatorname{Spec} R)` is nontrivial. -/
theorem nontrivial_muObjSpec_of_pow_eq_zero (p : ℕ) [Fact p.Prime] (R : CommRingCat.{u})
    [CharP R p] {ε : R} (hε : ε ^ p = 0) (hε0 : ε ≠ 0) (h : Spec R ⟶ S) :
    Nontrivial ((Scheme.mu S p).obj.obj (op (Over.mk h))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : (1 + ε) ^ p = 1 := by rw [add_pow_char, one_pow, hε, add_zero]
  refine (Scheme.muObjSpecEquiv S p R h).toEquiv.nontrivial_congr.2 ⟨⟨Additive.ofMul
    (rootsOfUnity.mkOfPowEq (1 + ε) hx), 0, fun he ↦ hε0 ?_⟩⟩
  have := congrArg (fun ζ : Additive (rootsOfUnity p R) ↦ ((ζ.toMul : Rˣ) : R)) he
  simpa using this

/-- *$`\mu_p` is not zero over $`\mathbb{F}_p`.* The value of $`\mu_p` on
$`\operatorname{Spec} \mathbb{F}_p[\varepsilon]/(\varepsilon^p)`, over any base, is nontrivial:
$`1 + \varepsilon` is a {lean}`p`-th root of unity different from $`1`. So $`\mu_p` is not the zero
sheaf over $`\mathbb{F}_p`, although it vanishes on reduced test schemes
({name}`subsingleton_mu_obj_of_isReduced`). Here $`\mathbb{F}_p[\varepsilon]/(\varepsilon^p)` is the
truncated polynomial algebra {lean}`AdjoinRoot ((X : (ZMod p)[X]) ^ p)`, with $`\varepsilon` its
root. -/
theorem nontrivial_muObjSpec_truncated (p : ℕ) [Fact p.Prime] {S : Scheme.{0}}
    (h : Spec (.of (AdjoinRoot ((X : (ZMod p)[X]) ^ p))) ⟶ S) :
    Nontrivial ((Scheme.mu S p).obj.obj (op (Over.mk h))) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hε : AdjoinRoot.root ((X : (ZMod p)[X]) ^ p) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow p) X_ne_zero (by simpa using hp)
  have : Nontrivial (AdjoinRoot ((X : (ZMod p)[X]) ^ p)) := ⟨⟨_, 0, hε⟩⟩
  have : CharP (AdjoinRoot ((X : (ZMod p)[X]) ^ p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hεp : AdjoinRoot.root ((X : (ZMod p)[X]) ^ p) ^ p = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  exact nontrivial_muObjSpec_of_pow_eq_zero p (.of (AdjoinRoot ((X : (ZMod p)[X]) ^ p))) hεp hε h

end TauCeti.AlgebraicGeometry.BigSiteExamples
