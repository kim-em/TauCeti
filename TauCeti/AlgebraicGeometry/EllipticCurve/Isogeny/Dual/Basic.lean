/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separable
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Commute
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
-- Proof-only: every isogeny is a separable isogeny after a Frobenius power, `p ^ r` divides the
-- inseparable degree of `[p ^ r]`, and base change preserves degrees and `[n]`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`F`. Then
$`[\deg \varphi]` factors through $`\varphi` by a unique isogeny. This factor is the *dual isogeny*
$`\hat{\varphi} : W_2 \to W_1` (Silverman III.6.1), and this file names it and proves its basic
properties (Silverman III.6.2(a), (c), (d), (e), (f)):

* $`\hat{\varphi} \circ \varphi = [\deg \varphi]` on $`W_1`, and $`\hat{\varphi}` is the only
  isogeny with this property;
* $`\varphi \circ \hat{\varphi} = [\deg \varphi]` on $`W_2`;
* $`\deg \hat{\varphi} = \deg \varphi`;
* $`\widehat{\psi \circ \varphi} = \hat{\varphi} \circ \hat{\psi}`;
* $`\hat{\hat{\varphi}} = \varphi`;
* $`\widehat{[n]} = [n]`;
* $`\hat{\varphi}` commutes with base change along any homomorphism of fields.

No separability, perfectness or closure hypothesis is made. The separable case is
{name}`TauCeti.Isogeny.existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable`, and the
general case reduces to it through Frobenius, as in the proof of Silverman III.6.1. Let $`p` be the
exponential characteristic of $`F` and $`p^r` the inseparable degree of $`\varphi`. Then
$`\varphi = \varphi_s \circ F^r` with $`F^r : W_1 \to W_1^{(pr)}` the $`r`-fold relative Frobenius
and $`\varphi_s` separable (Silverman II.2.12,
{name}`TauCeti.Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq`). Then $`p^r`
divides the inseparable degree of $`[p^r] = [p]^r`: when $`p > 1` this is because $`[p]` is
inseparable, and when $`p = 1` (characteristic zero) it is trivial, with $`r = 0` and $`F^0` the
identity. So $`[p^r]` factors through $`F^r` as $`V \circ F^r`. With
$`\hat{\varphi}_s \circ \varphi_s = [\deg \varphi_s]` and
$`[\deg \varphi_s] \circ F^r = F^r \circ [\deg \varphi_s]`,
$`V \circ \hat{\varphi}_s \circ \varphi = V \circ F^r \circ [\deg \varphi_s] = [p^r \cdot \deg \varphi_s] = [\deg \varphi]`.

The identity $`\varphi \circ \hat{\varphi} = [\deg \varphi]` needs
$`\varphi \circ [n] = [n] \circ \varphi` ({name}`TauCeti.Isogeny.comp_mulByIntIsogenyOfNeZero`).
Precomposing with $`\varphi` is injective, so it cancels from
$`\varphi \circ \hat{\varphi} \circ \varphi = \varphi \circ [\deg \varphi] = [\deg \varphi] \circ \varphi`.

The same argument compares two isogenies $`\varphi` and $`\psi` of equal degree. If isogenies $`i`
and $`j` satisfy $`i \circ \hat{\varphi} = \hat{\psi} \circ j`, then precomposing either
$`j \circ \varphi` or $`\psi \circ i` with $`\hat{\varphi}` gives $`[\deg \varphi] \circ j`.
Cancelling $`\hat{\varphi}` gives $`j \circ \varphi = \psi \circ i`. Conversely, apply this argument
to $`\hat{\varphi}` and $`\hat{\psi}`, which have the same degree and whose duals are $`\varphi` and
$`\psi`.

The dual extends to the additive group of morphisms by $`\hat{0} = 0`
({forward}`TauCeti.Isogeny.Hom.dual`), the form in which it is additive and the degree is a
quadratic form.

## Main definitions

* {forward}`TauCeti.Isogeny.dual`: the dual $`\hat{\varphi}` of an isogeny $`\varphi`.
* {forward}`TauCeti.Isogeny.Hom.dual`: the dual extended to the group of morphisms, with
  $`\hat{0} = 0`.

## Main results

* {forward}`TauCeti.Isogeny.existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree`: $`[\deg \varphi]`
  factors uniquely through every isogeny $`\varphi`, over any field.
* {forward}`TauCeti.Isogeny.dual_comp` and {forward}`TauCeti.Isogeny.eq_dual_iff_comp_eq`:
  $`\hat{\varphi} \circ \varphi = [\deg \varphi]`, and this characterises $`\hat{\varphi}`.
* {forward}`TauCeti.Isogeny.comp_dual`: $`\varphi \circ \hat{\varphi} = [\deg \varphi]`.
* {forward}`TauCeti.Isogeny.degree_dual`: $`\deg \hat{\varphi} = \deg \varphi`.
* {forward}`TauCeti.Isogeny.ofIsogeny_dual_comp_ofIsogeny` and
  {forward}`TauCeti.Isogeny.ofIsogeny_comp_ofIsogeny_dual`: the two composites are
  $`\deg \varphi \cdot 1` in the additive groups of morphisms.
* {forward}`TauCeti.Isogeny.pointMap_dual_pointMap` and
  {forward}`TauCeti.Isogeny.pointMap_pointMap_dual`: on points,
  $`\hat{\varphi} (\varphi P) = \deg \varphi \cdot P` and
  $`\varphi (\hat{\varphi} Q) = \deg \varphi \cdot Q`.
* {forward}`TauCeti.Isogeny.dual_comp_dual`:
  $`\widehat{\psi \circ \varphi} = \hat{\varphi} \circ \hat{\psi}`.
* {forward}`TauCeti.Isogeny.dual_dual`: $`\hat{\hat{\varphi}} = \varphi`.
* {forward}`TauCeti.Isogeny.comp_dual_eq_dual_comp_iff`: for horizontal isogenies $`\varphi` and
  $`\psi` of equal degree and vertical isogenies $`i` and $`j`,
  $`i \circ \hat{\varphi} = \hat{\psi} \circ j` if and only if $`j \circ \varphi = \psi \circ i`.
* {forward}`TauCeti.Isogeny.dual_mulByIntIsogeny`: $`[n]` is self-dual.
* {forward}`TauCeti.Isogeny.dual_map`: the dual of the base change is the base change of the dual.
* {forward}`TauCeti.Isogeny.Hom.dual_comp_self`, {forward}`TauCeti.Isogeny.Hom.dual_dual` and
  {forward}`TauCeti.Isogeny.Hom.dual_comp`: the same identities for the dual of a morphism.
* {forward}`TauCeti.Isogeny.Hom.dual_pointMapHom_comp_pointMapHom`: $`\hat{f} \circ f` acts on
  points as multiplication by $`\deg f`.
* {forward}`TauCeti.Isogeny.Hom.degree_sub_one_nsmul_eq_zero_of_pointMap_eq_self`: a point fixed by
  an endomorphism $`f` is killed by $`\deg (f - 1)`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.12, III.6.1 and
  III.6.2.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁ W₂)

/-- *$`[\deg \varphi]` factors uniquely through every isogeny {lean}`φ`*, over any field
(Silverman III.6.1). -/
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' h h' ↦
    comp_right_injective φ (h.trans h'.symm)
  obtain ⟨p, _⟩ : ∃ p, ExpChar F p := ⟨_, ringExpChar.expChar F⟩
  -- `φ = φₛ ∘ F^r` with `φₛ` separable
  obtain ⟨r, φₛ, _, hφ⟩ := exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  set Fr := iterateRelativeFrobeniusIsogeny p W₁ r
  have hp : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (mod_cast expChar_ne_zero F p)
  have hs : (φₛ.degree : ℤ) ≠ 0 := mod_cast φₛ.degree_ne_zero
  -- `[p ^ r] = V ∘ F^r`, and `χ ∘ φₛ = [deg φₛ]`
  obtain ⟨V, hV, -⟩ := (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff p
    (mulByIntIsogenyOfNeZero W₁ hp)).2
    (pow_dvd_inseparableDegree_mulByIntIsogenyOfNeZero_pow W₁ p r)
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable φₛ
  refine ⟨V.comp χ, ?_⟩
  calc (V.comp χ).comp φ = V.comp ((χ.comp φₛ).comp Fr) := by
        rw [← hφ, comp_assoc, comp_assoc]
    _ = (V.comp Fr).comp (mulByIntIsogenyOfNeZero W₁ hs) := by
        rw [hχ, ← comp_mulByIntIsogenyOfNeZero, comp_assoc]
    _ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
        rw [hV, mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero, mulByIntIsogeny_inj, ← hφ,
          degree_comp, degree_iterateRelativeFrobeniusIsogeny]
        push_cast
        ring

/-- *The dual isogeny* $`\hat{\varphi} : W_2 \to W_1` of an isogeny $`\varphi : W_1 \to W_2`: the
unique isogeny with $`\hat{\varphi} \circ \varphi = [\deg \varphi]` (Silverman III.6.1). -/
noncomputable def dual : Isogeny W₂ W₁ :=
  (existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree φ).exists.choose

/-- *The dual of {lean}`φ` composed with {lean}`φ` is multiplication by $`\deg \varphi`* on
{lean}`W₁` (Silverman III.6.1, III.6.2(a)). -/
@[simp]
theorem dual_comp :
    φ.dual.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  (existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree φ).exists.choose_spec

/-- *$`\hat{\varphi}` is the only isogeny {lean}`χ` with $`\chi \circ \varphi = [\deg \varphi]`.* -/
theorem eq_dual_iff_comp_eq {χ : Isogeny W₂ W₁} :
    χ = φ.dual ↔
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  ⟨fun h ↦ h ▸ φ.dual_comp, fun h ↦ comp_right_injective φ (h.trans φ.dual_comp.symm)⟩

/-- *The dual has the same degree* (Silverman III.6.2(e)). -/
@[simp]
theorem degree_dual : φ.dual.degree = φ.degree :=
  degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree φ.dual_comp

/-- *{lean}`φ` composed with its dual is multiplication by $`\deg \varphi`* on {lean}`W₂` (Silverman
III.6.2(a)). -/
@[simp]
theorem comp_dual :
    φ.comp φ.dual = mulByIntIsogenyOfNeZero W₂ (n := φ.degree) (mod_cast φ.degree_ne_zero) :=
  comp_right_inj.mp <| by rw [comp_assoc, dual_comp, comp_mulByIntIsogenyOfNeZero]

/-- *$`\hat{\varphi} \circ \varphi = \deg \varphi \cdot 1`* in the additive group of morphisms of
{lean}`W₁`. -/
theorem ofIsogeny_dual_comp_ofIsogeny :
    (Hom.ofIsogeny φ.dual).comp (Hom.ofIsogeny φ) = φ.degree • Hom.id W₁ := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, dual_comp, ofIsogeny_mulByIntIsogeny, natCast_zsmul]

/-- *$`\varphi \circ \hat{\varphi} = \deg \varphi \cdot 1`* in the additive group of morphisms of
{lean}`W₂`. -/
theorem ofIsogeny_comp_ofIsogeny_dual :
    (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ.dual) = φ.degree • Hom.id W₂ := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, comp_dual, ofIsogeny_mulByIntIsogeny, natCast_zsmul]

/-- *On points, $`\hat{\varphi} (\varphi P) = \deg \varphi \cdot P`.* -/
@[simp]
theorem pointMap_dual_pointMap [DecidableEq F] (P : W₁.Point) :
    (Hom.ofIsogeny φ.dual).pointMap ((Hom.ofIsogeny φ).pointMap P) = φ.degree • P := by
  rw [← Hom.comp_pointMap, ofIsogeny_dual_comp_ofIsogeny, Hom.nsmul_pointMap, Hom.id_pointMap]

/-- *On points, $`\varphi (\hat{\varphi} Q) = \deg \varphi \cdot Q`.* -/
@[simp]
theorem pointMap_pointMap_dual [DecidableEq F] (Q : W₂.Point) :
    (Hom.ofIsogeny φ).pointMap ((Hom.ofIsogeny φ.dual).pointMap Q) = φ.degree • Q := by
  rw [← Hom.comp_pointMap, ofIsogeny_comp_ofIsogeny_dual, Hom.nsmul_pointMap, Hom.id_pointMap]

/-- *The dual of the dual is the original isogeny* (Silverman III.6.2(f)). -/
@[simp]
theorem dual_dual : φ.dual.dual = φ :=
  ((eq_dual_iff_comp_eq φ.dual).mpr <| by
    rw [comp_dual, mulByIntIsogeny_inj, degree_dual]).symm

section Comparison

variable {W₃ W₄ : WeierstrassCurve.Affine F} [W₃.IsElliptic] [W₄.IsElliptic]

/-- For isogenies {lean}`φ` and {lean}`ψ` of equal degree,
$`i \circ \hat{\varphi} = \hat{\psi} \circ j` if and only if $`j \circ \varphi = \psi \circ i`. The
vertical isogenies {lean}`i` and {lean}`j` need not be isomorphisms. -/
theorem comp_dual_eq_dual_comp_iff {ψ : Isogeny W₃ W₄} (hd : ψ.degree = φ.degree)
    {i : Isogeny W₁ W₃} {j : Isogeny W₂ W₄} :
    i.comp φ.dual = ψ.dual.comp j ↔ j.comp φ = ψ.comp i := by
  have forward {A B C D : WeierstrassCurve.Affine F}
      [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
      (f : Isogeny A B) (g : Isogeny C D) (hdeg : g.degree = f.degree)
      {u : Isogeny A C} {v : Isogeny B D} (h : u.comp f.dual = g.dual.comp v) :
      v.comp f = g.comp u := by
    apply comp_right_injective f.dual
    calc
      (v.comp f).comp f.dual = v.comp (f.comp f.dual) := comp_assoc ..
      _ = (g.comp g.dual).comp v := by
        simp only [comp_dual, comp_mulByIntIsogenyOfNeZero, hdeg]
      _ = (g.comp u).comp f.dual := by simp only [comp_assoc, h]
  refine ⟨forward φ ψ hd, fun h ↦ forward φ.dual ψ.dual ?_ ?_⟩
  · simpa only [degree_dual] using hd
  · simpa only [dual_dual] using h

end Comparison

variable {W₃ : WeierstrassCurve.Affine F} [W₃.IsElliptic] (ψ : Isogeny W₂ W₃)

/-- *The dual of a composite is the composite of the duals in the opposite order*:
$`\widehat{\psi \circ \varphi} = \hat{\varphi} \circ \hat{\psi}` (Silverman III.6.2(c)). -/
theorem dual_comp_dual : φ.dual.comp ψ.dual = (ψ.comp φ).dual := by
  have hφ : (φ.degree : ℤ) ≠ 0 := mod_cast φ.degree_ne_zero
  have hψ : (ψ.degree : ℤ) ≠ 0 := mod_cast ψ.degree_ne_zero
  -- `φ̂ ∘ ψ̂` composed with `ψ ∘ φ` cancels `ψ̂ ∘ ψ` to `[deg ψ]`, then `φ̂ ∘ φ` to `[deg φ]`
  refine (eq_dual_iff_comp_eq (ψ.comp φ)).mpr ?_
  calc (φ.dual.comp ψ.dual).comp (ψ.comp φ)
      = φ.dual.comp ((ψ.dual.comp ψ).comp φ) := by rw [comp_assoc, comp_assoc]
    _ = (φ.dual.comp φ).comp (mulByIntIsogenyOfNeZero W₁ hψ) := by
        rw [dual_comp ψ, ← comp_mulByIntIsogenyOfNeZero φ, comp_assoc]
    _ = mulByIntIsogenyOfNeZero W₁ (mul_ne_zero hφ hψ) := by
        rw [dual_comp φ, mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
    _ = mulByIntIsogenyOfNeZero W₁ (n := (ψ.comp φ).degree)
          (mod_cast (ψ.comp φ).degree_ne_zero) := by
        rw [mulByIntIsogeny_inj, degree_comp, Nat.cast_mul, mul_comm]

variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- *Multiplication by {lean}`n` is self-dual* (Silverman III.6.2(d)). -/
@[simp]
theorem dual_mulByIntIsogeny {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).dual = mulByIntIsogeny W hn :=
  ((eq_dual_iff_comp_eq _).mpr <| by
    -- `[n]` has degree `n²`, which is nonzero, so `n ≠ 0`
    have hn₀ : n ≠ 0 := by
      have h := (mulByIntIsogeny W hn).degree_ne_zero
      rwa [degree_mulByIntIsogeny, pow_ne_zero_iff two_ne_zero, Int.natAbs_ne_zero] at h
    rw [mulByIntIsogeny_comp_mulByIntIsogeny W hn hn
        (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero (mul_ne_zero hn₀ hn₀)),
      mulByIntIsogeny_inj, degree_mulByIntIsogeny, Nat.cast_pow, Int.natAbs_sq, sq]).symm

variable {K : Type*} [Field K]

/-- *The dual commutes with base change*: along any homomorphism of fields {lean}`f`, the base
change of $`\hat{\varphi}` is the dual of the base change of {lean}`φ`. -/
@[simp]
theorem dual_map (f : F →+* K) : φ.dual.map f = (φ.map f).dual :=
  (eq_dual_iff_comp_eq _).mpr <| by
    rw [← comp_map, dual_comp, mulByIntIsogeny_map, mulByIntIsogeny_inj, degree_map]

/-! ### The dual of a morphism -/

namespace Hom

variable {W₃ : WeierstrassCurve.Affine F} [W₃.IsElliptic]

open scoped Classical in
/-- *The dual of a morphism* $`f : W_1 \to W_2`: the dual isogeny $`\hat{\varphi}` when {lean}`f` is
the isogeny $`\varphi`, and the zero map when {lean}`f` is zero. -/
noncomputable def dual (f : Hom W₁ W₂) : Hom W₂ W₁ :=
  if hf : f = 0 then 0 else ofIsogeny (toIsogeny hf).dual

/-- The dual of the zero map is the zero map. -/
@[simp]
theorem dual_zero : (0 : Hom W₁ W₂).dual = 0 := by
  classical
  simp [dual]

/-- On an isogeny, the dual of a morphism is the dual isogeny. -/
@[simp]
theorem dual_ofIsogeny (φ : Isogeny W₁ W₂) : (ofIsogeny φ).dual = ofIsogeny φ.dual := by
  classical
  simp [dual]

/-- *The dual of the dual is the original morphism.* -/
@[simp]
theorem dual_dual (f : Hom W₁ W₂) : f.dual.dual = f := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp

/-- The dual of a morphism vanishes exactly when the morphism does. -/
@[simp]
theorem dual_eq_zero_iff {f : Hom W₁ W₂} : f.dual = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← f.dual_dual, h, dual_zero], fun h ↦ h ▸ dual_zero⟩

/-- *The dual has the same degree.* -/
@[simp]
theorem degree_dual (f : Hom W₁ W₂) : f.dual.degree = f.degree := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp

/-- *$`\hat{f} \circ f = \deg f \cdot 1`* in the additive group of morphisms of {lean}`W₁`. -/
@[simp]
theorem dual_comp_self (f : Hom W₁ W₂) : f.dual.comp f = f.degree • id W₁ := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  · rw [dual_ofIsogeny, ofIsogeny_dual_comp_ofIsogeny, degree_ofIsogeny]

/-- *$`f \circ \hat{f} = \deg f \cdot 1`* in the additive group of morphisms of {lean}`W₂`. -/
@[simp]
theorem comp_dual_self (f : Hom W₁ W₂) : f.comp f.dual = f.degree • id W₂ := by
  simpa only [dual_dual, degree_dual] using f.dual.dual_comp_self

/-- On points, the dual composed with the morphism is multiplication by its degree. -/
@[simp]
theorem dual_pointMap_pointMap [DecidableEq F] (f : Hom W₁ W₂) (P : W₁.Point) :
    f.dual.pointMap (f.pointMap P) = f.degree • P := by
  rw [← comp_pointMap, dual_comp_self, nsmul_pointMap, id_pointMap]

/-- On points, the morphism composed with its dual is multiplication by its degree. -/
@[simp]
theorem pointMap_dual_pointMap [DecidableEq F] (f : Hom W₁ W₂) (Q : W₂.Point) :
    f.pointMap (f.dual.pointMap Q) = f.degree • Q := by
  rw [← comp_pointMap, comp_dual_self, nsmul_pointMap, id_pointMap]

/-- *A point fixed by an endomorphism {lean}`f` is killed by the degree of $`f - 1`*: apply the dual
of $`f - 1` to $`(f - 1)(P) = 0`. -/
theorem degree_sub_one_nsmul_eq_zero_of_pointMap_eq_self [DecidableEq F] {f : Hom W₁ W₁}
    {P : W₁.Point} (hP : f.pointMap P = P) : (f - 1).degree • P = 0 := by
  rw [← dual_pointMap_pointMap, sub_pointMap, one_def, id_pointMap, hP, sub_self, pointMap_zero]

/-- $`\hat{f} \circ f` acts on points as multiplication by $`\deg f`. -/
@[simp]
theorem dual_pointMapHom_comp_pointMapHom [DecidableEq F] (f : Hom W₁ W₂) :
    f.dual.pointMapHom.comp f.pointMapHom = nsmulAddMonoidHom f.degree := by
  ext P
  simp

/-- *The dual of a composite is the composite of the duals in the opposite order*:
$`\widehat{g \circ f} = \hat{f} \circ \hat{g}`. -/
@[simp]
theorem dual_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) : (g.comp f).dual = f.dual.comp g.dual := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp
  simp [dual_comp_dual]

/-- *The identity is self-dual.* -/
@[simp]
theorem dual_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] : (id W).dual = id W := by
  have h := psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero one_ne_zero
  rw [← one_smul ℤ (id W), ← ofIsogeny_mulByIntIsogeny W h, dual_ofIsogeny,
    dual_mulByIntIsogeny]

end Hom

end TauCeti.Isogeny

end
