/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.RingTheory.DeltaRing.Log.MonoidFrobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending $`\delta_{\log}` to the group completion

Let $`(A, \alpha, \delta_{\log})`, with $`\alpha` a monoid homomorphism from $`M` to $`A`, be a
$`\delta_{\log}`-ring with $`p` in the Jacobson radical of $`A`. Then $`\delta_{\log}` extends in
exactly one way to a map $`\delta_{\log} : M^{\mathrm{gp}} \to A` on the group completion of $`M`
that still satisfies
$`\delta_{\log}(x y) = \delta_{\log}(x) + \delta_{\log}(y) + p \, \delta_{\log}(x) \, \delta_{\log}(y)`
(Koshikawa, Proposition 2.16): on a fraction it is

$$`\delta_{\log}(m' / m) = \frac{\delta_{\log}(m') - \delta_{\log}(m)}{1 + p \, \delta_{\log}(m)}.`

The extension is the coefficient of index one of the extension of the monoid homomorphism
$`w_{\log} : M \to W_2(A)`, $`m \mapsto (1, \delta_{\log}(m))`, to the group completion: the ghost
components of $`w_{\log}(m)` are $`1` and the correction factor $`1 + p \, \delta_{\log}(m)`, which
is a unit since $`p` lies in the Jacobson radical, so $`w_{\log}(m)` is a unit of $`W_2(A)`. No
integrality of $`M` is needed; in particular $`\delta_{\log}` takes equal values on elements of $`M`
with the same image in $`M^{\mathrm{gp}}`.

The extension is not a $`\delta_{\log}`-structure on $`M^{\mathrm{gp}}`, as $`\alpha` need not
extend to $`M^{\mathrm{gp}}`; it is the input for the $`\delta_{\log}`-structure on
$`A \otimes_{\mathbb{Z}[M]} \mathbb{Z}[N]` for submonoids
$`M \subseteq N \subseteq M^{\mathrm{gp}}`.

## Main definitions

* {forward}`TauCeti.DeltaLogStructure.wittLogGp`: the extension $`M^{\mathrm{gp}} \to W_2(A)^\times`
  (a monoid homomorphism) of $`w_{\log}`.
* {forward}`TauCeti.DeltaLogStructure.deltaLogGp`: the extension $`M^{\mathrm{gp}} \to A` of
  $`\delta_{\log}`.

## Main statements

* {forward}`TauCeti.DeltaLogStructure.deltaLogGp_of`:
  {forward (full := TauCeti.DeltaLogStructure.deltaLogGp)}`deltaLogGp` extends $`\delta_{\log}`.
* {forward}`TauCeti.DeltaLogStructure.deltaLogGp_mul`: the cocycle identity on $`M^{\mathrm{gp}}`.
* {forward}`TauCeti.DeltaLogStructure.deltaLogGp_div_mul_correction`: the formula on fractions.
* {forward}`TauCeti.DeltaLogStructure.eq_deltaLogGp`: uniqueness of the extension.

## References

* T. Koshikawa, _Logarithmic prismatic cohomology I_, §2, Proposition 2.16.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing TruncatedWittVector Algebra

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  {α : M →* A}

/-- If {lean}`p` lies in the Jacobson radical of {lean}`A`, $`w_{\log}(m) = (1, \delta_{\log}(m))`
is a unit of $`W_2(A)`: its ghost components are $`1` and the unit $`1 + p \, \delta_{\log}(m)`. -/
theorem isUnit_wittLog (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) (m : M) :
    IsUnit (D.wittLog m) :=
  (isUnit_iff_isUnit_ghostComponents _).mpr
    ⟨by simp, by simpa using D.isUnit_correction hp m⟩

/-- The extension $`M^{\mathrm{gp}} \to W_2(A)^\times` (a monoid homomorphism) of the monoid
homomorphism $`w_{\log} : M \to W_2(A)`, $`m \mapsto (1, \delta_{\log}(m))`, to the group completion
of {lean}`M`, for {lean}`p` in the Jacobson radical of {lean}`A`. Its values are
$`(1, \delta_{\log}(x))` for the extension {forward}`deltaLogGp` of $`\delta_{\log}`. -/
noncomputable def wittLogGp (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) :
    GrothendieckGroup M →* (TruncatedWittVector p 2 A)ˣ :=
  GrothendieckGroup.lift (IsUnit.liftRight D.wittLog (D.isUnit_wittLog hp))

variable (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A)

/-- {name}`wittLogGp` extends $`w_{\log}`. -/
theorem coe_wittLogGp_of (m : M) :
    (D.wittLogGp hp (GrothendieckGroup.of m) : TruncatedWittVector p 2 A) = D.wittLog m := by
  rw [wittLogGp, GrothendieckGroup.lift_of, IsUnit.coe_liftRight]

/-- The values of {name}`wittLogGp` have zeroth coordinate $`1`. -/
@[simp]
theorem wittLogGp_coeff_zero (x : GrothendieckGroup M) :
    (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 0 = 1 := by
  obtain ⟨a, b, h⟩ := GrothendieckGroup.exists_mul_of_eq_of x
  have h' := congr(((D.wittLogGp hp $h : TruncatedWittVector p 2 A)).coeff 0)
  simpa only [map_mul, Units.val_mul, mul_coeff_zero, coe_wittLogGp_of, wittLog_coeff_zero,
    mul_one] using h'

/-- The extension $`M^{\mathrm{gp}} \to A` of $`\delta_{\log}` to the group completion of {lean}`M`,
for {lean}`p` in the Jacobson radical of {lean}`A` (Koshikawa, Proposition 2.16). It satisfies the
cocycle identity of $`\delta_{\log}` ({forward}`deltaLogGp_mul`), and it is the only extension that
does ({forward}`eq_deltaLogGp`). -/
noncomputable def deltaLogGp (x : GrothendieckGroup M) : A :=
  (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 1

/-- The first coordinate of {lean}`D.wittLogGp hp x` is {lean}`D.deltaLogGp hp x`. -/
@[simp]
theorem wittLogGp_coeff_one (x : GrothendieckGroup M) :
    (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 1 = D.deltaLogGp hp x :=
  (rfl)

/-- {name}`deltaLogGp` extends $`\delta_{\log}`. -/
theorem deltaLogGp_of (m : M) : D.deltaLogGp hp (GrothendieckGroup.of m) = D.deltaLog m := by
  rw [deltaLogGp, coe_wittLogGp_of, wittLog_coeff_one]

@[simp]
theorem deltaLogGp_one : D.deltaLogGp hp 1 = 0 := by
  simp [deltaLogGp]

/-- The cocycle identity of $`\delta_{\log}` on the group completion. -/
theorem deltaLogGp_mul (x y : GrothendieckGroup M) :
    D.deltaLogGp hp (x * y) =
      D.deltaLogGp hp x + D.deltaLogGp hp y + p * D.deltaLogGp hp x * D.deltaLogGp hp y := by
  simp only [deltaLogGp, map_mul, Units.val_mul, mul_coeff_one, wittLogGp_coeff_zero, one_pow,
    one_mul]
  ring

/-- {lean}`D.deltaLogGp hp x` multiplied by the correction factor of {lean}`b` is
$`\delta_{\log}(a) - \delta_{\log}(b)` whenever $`x \cdot b = a` in the group completion. -/
theorem deltaLogGp_mul_correction {x : GrothendieckGroup M} {a b : M}
    (h : x * GrothendieckGroup.of b = GrothendieckGroup.of a) :
    D.deltaLogGp hp x * D.correction b = D.deltaLog a - D.deltaLog b := by
  have h' := congrArg (D.deltaLogGp hp) h
  rw [deltaLogGp_mul, deltaLogGp_of, deltaLogGp_of] at h'
  rw [correction_apply, ← h']
  ring

/-- The formula for {name}`deltaLogGp` on fractions:
$`\delta_{\log}(a / b) \, (1 + p \, \delta_{\log}(b)) = \delta_{\log}(a) - \delta_{\log}(b)`. -/
theorem deltaLogGp_div_mul_correction (a b : M) :
    D.deltaLogGp hp (GrothendieckGroup.of a / GrothendieckGroup.of b) * D.correction b =
      D.deltaLog a - D.deltaLog b :=
  D.deltaLogGp_mul_correction hp (div_mul_cancel _ _)

/-- Uniqueness of the extension of $`\delta_{\log}` to the group completion: a map
$`M^{\mathrm{gp}} \to A` extending $`\delta_{\log}` and satisfying its cocycle identity is
{name}`deltaLogGp`. -/
theorem eq_deltaLogGp (f : GrothendieckGroup M → A)
    (hf : ∀ m, f (GrothendieckGroup.of m) = D.deltaLog m)
    (hmul : ∀ x y, f (x * y) = f x + f y + p * f x * f y) : f = D.deltaLogGp hp := by
  funext x
  obtain ⟨a, b, h⟩ := GrothendieckGroup.exists_mul_of_eq_of x
  refine (D.isUnit_correction hp b).mul_right_cancel ?_
  have hfx := congrArg f h
  rw [hmul, hf, hf] at hfx
  rw [D.deltaLogGp_mul_correction hp h, correction_apply, ← hfx]
  ring

end DeltaLogStructure

end TauCeti
