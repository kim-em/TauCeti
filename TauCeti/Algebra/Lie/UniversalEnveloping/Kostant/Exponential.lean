/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Form
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Root subgroup elements of a Kostant integral form

Let $`L` be a Lie algebra over $`\mathbb{Q}` with distinguished root vectors $`e : \iota \to L` and
Cartan vectors $`h : \kappa \to L`, and let $`U_{\mathbb{Z}} = \operatorname{kostantForm}(e, h)` be
the integral form they generate inside $`\operatorname{UniversalEnvelopingAlgebra}(\mathbb{Q}, L)`.
A root vector $`e_i` need not be nilpotent in the enveloping algebra itself — a nonzero Chevalley
root vector never is, the enveloping algebra being a domain — but whenever its image under an
algebra map $`f` is nilpotent — as it is for the finite-dimensional representations the construction
is applied to —

```
x_i(t) = exp (t • f (ι ℚ (eᵢ))) = ∑ n, tⁿ • f (eᵢ⁽ⁿ⁾)
```

makes sense and has integer coefficients on the images of the root-vector generators of the Kostant
form. The statements below carry no nilpotency hypothesis: {name}`IsNilpotent.exp` is the junk value
$`0` at a non-nilpotent element, and $`t \cdot f (\iota \mathbb{Q} (e_i))` is non-nilpotent whenever
$`t \ne 0` and $`f (\iota \mathbb{Q} (e_i))` is, since $`A` is a $`\mathbb{Q}`-algebra. For such
$`f` and $`t \ne 0` the membership statements hold only through this junk value and say nothing
about root subgroups: there is no inverse $`x_i(-t)` and no group of automorphisms, and the
interpretation as a root subgroup element needs nilpotency of $`f (\iota \mathbb{Q} (e_i))`. What is
built here is this integral-point family of units, indexed by $`t : \mathbb{Z}`; a later development
is to exhibit it as the $`\mathbb{Z}`-points of a *root subgroup map*
$`x_{\alpha} : \mathbb{G}_a \to G` of the Chevalley--Demazure construction. No scheme, and no
morphism of schemes, appears below.

The results below record what integrality buys. First, $`x_i(t)` lies in the image of the Kostant
form. Second, and this is the form the construction of a Chevalley group actually uses, $`x_i(t)`
preserves any additive subgroup of a representation that the Kostant form preserves — an
_admissible lattice_. Both statements are for an arbitrary integer $`t`, which is exactly the range
of scalars for which the rational coefficients $`t^n/n!` of the ordinary exponential series
recombine into integers.

The divided-power expansion, the one-parameter group law $`x_i(t) x_i(u) = x_i(t + u)` and the
general stability statements are in {module}`TauCeti.RingTheory.Nilpotent.Exp.Basic`;
nothing here re-proves them. Nothing here assumes the Chevalley relations either: the results hold
for any families of distinguished vectors, and a pinned root datum will supply the specific ones.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.exp_zsmul_mem_map_kostantForm`: the exponential
  $`\exp (t \cdot f (e_i))` lies in the image of the Kostant form; for nilpotent $`f (e_i)` it is a
  root subgroup element.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.dividedPower_apply_mem_of_kostantForm_apply_mem`:
  divided powers of root vectors preserve any Kostant-stable additive subgroup.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.exp_zsmul_apply_mem_of_kostantForm_apply_mem`: the
  exponential $`\exp (t \cdot \rho (e_i))`, a root subgroup element when $`\rho (e_i)` is nilpotent,
  preserves every additive subgroup of a representation that the Kostant form preserves.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §26--27.
* R. W. Carter, _Simple Groups of Lie Type_, §4.4.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type w} {κ : Type*}
variable {A : Type v} [Ring A] [Algebra ℚ A]

/-! ## Root subgroup elements inside the integral form -/

/-- The exponential $`\exp (t \cdot f (e_i))` lies in the image of the Kostant integral form. When
$`f (e_i)` is nilpotent this is a *root subgroup element*; otherwise, for $`t \ne 0`, it is the junk
value $`0` of {name}`IsNilpotent.exp` and the statement is trivially true.

The exponential is an a priori rational combination of powers of $`f (e_i)`; the content, for
nilpotent $`f (e_i)`, is that it is an integral combination of the images of the root-vector
generators $`e_i^{(n)}`. -/
theorem exp_zsmul_mem_map_kostantForm (e : ι → L) (h : κ → L)
    (f : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] A) {i : ι} (t : ℤ) :
    IsNilpotent.exp (t • f (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) ∈
      (kostantForm e h).map (f : _root_.UniversalEnvelopingAlgebra ℚ L →+* A) :=
  exp_zsmul_mem (dividedPower_mem_map_kostantForm e h f i) t

/-! ## Root subgroup elements act on admissible lattices -/

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every designated root vector's divided powers preserve an additive subgroup stable under the
whole Kostant form. -/
theorem dividedPower_apply_mem_of_kostantForm_apply_mem (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) {M : AddSubgroup V}
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) (i : ι) (n : ℕ)
    {v : V} (hv : v ∈ M) :
    Associative.dividedPower n
      (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) v ∈ M := by
  rw [← Associative.map_dividedPower ρ n]
  exact hM _ (dividedPower_mem_kostantForm e h i n) v hv

/-- *A root subgroup element preserves an admissible lattice.* If an additive subgroup {lean}`M` of
a representation {lean}`V` of {lean}`L` is stable under the Kostant integral form, then it is stable
under the exponential $`\exp (t \cdot \rho (e_i))` with {lean}`t` an integer, which is a root
subgroup element when $`\rho (e_i)` is nilpotent. Without nilpotency and for $`t \ne 0` the
exponential is the junk value $`0`, which preserves {lean}`M` trivially.

Only stability under the divided powers of the single root vector $`e_i` is used; that weaker
statement is {name}`TauCeti.exp_zsmul_smul_mem`.

For nilpotent $`\rho (e_i)`, stability of {lean}`M` under the whole group generated by these
elements follows, since the inverse of $`\exp (t \cdot \rho (e_i))` is
$`\exp (-t \cdot \rho (e_i))`, of the same shape. This is how a Chevalley group is cut out as a
group of automorphisms of a lattice. -/
theorem exp_zsmul_apply_mem_of_kostantForm_apply_mem (e : ι → L) (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) {M : AddSubgroup V}
    (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M) {i : ι} (t : ℤ)
    {v : V} (hv : v ∈ M) :
    IsNilpotent.exp (t • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) v ∈ M :=
  exp_zsmul_smul_mem (x := ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) (fun n _ hw =>
    dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i n hw) t hv

end TauCeti.UniversalEnvelopingAlgebra
