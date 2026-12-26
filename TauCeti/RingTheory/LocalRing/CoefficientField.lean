/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import TauCeti.Algebra.Module.SpanRank
public import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient fields of complete local rings

Let $`R` be a local ring which is complete for the adic topology of its maximal ideal
$`\mathfrak{m}`, and let $`k \to R` be a ring homomorphism such that the residue field
$`R / \mathfrak{m}` is formally étale over $`k`; the main case is a field $`k` over which
$`R / \mathfrak{m}` is algebraic and separable ({name}`Algebra.FormallyEtale.of_isSeparable`). Then
reduction $`R \to R / \mathfrak{m}` has a unique $`k`-algebra section: the residue field lifts to a
_coefficient field_ of $`R` containing the image of $`k`.

Existence is Hensel's lemma in the guise of formal smoothness: the identity of $`R / \mathfrak{m}`
lifts along the $`\mathfrak{m}`-adically complete ring $`R`
({name}`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`). Uniqueness only needs formal
unramifiedness and the Krull intersection $`\bigcap \mathfrak{m}^n = 0`.

Without separability the section need not exist over $`k`: in $`\mathbb{F}_p(s)[[T]]`, viewed as an
$`\mathbb{F}_p(u)`-algebra through $`u \mapsto s^p + T`, a section would send $`s` to a $`p`-th root
of $`s^p + T`, and there is none, since every $`p`-th power in $`\mathbb{F}_p(s)[[T]]` is a power
series in $`T^p`.

Over a perfect field $`k` every residue field is formally smooth
({name}`TauCeti.formallySmooth_of_perfectField`), so a $`k`-algebra section always exists, although
it need no longer be unique. Applied to the prime field, this is Cohen's theorem that a complete
local ring containing a field has a coefficient field
({forward}`TauCeti.exists_residueFieldSection`). Such a coefficient field need not contain the image
of the given field.

In the theory of algebraic function fields this is the device that turns the completion of the
function field at a place with residue field $`F_P` into a field of Laurent series over $`F_P`, and
so gives $`F_P`-valued expansion coefficients and residues at places that are not rational.

Any coefficient field, together with finitely many generators of $`\mathfrak{m}`, presents $`R` as a
quotient of a power series ring over its residue field: this is
{name}`MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete` with $`I := \mathfrak{m}`.
Together with Cohen's theorem it gives the *Cohen structure theorem* for complete local rings
containing a field ({forward}`TauCeti.exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal`). The
number of variables can be taken to be the minimal number of generators of $`\mathfrak{m}`
({forward}`TauCeti.exists_surjective_mvPowerSeries_spanFinrank`). A ring of prime characteristic
$`p` contains the field $`\mathbb{F}_p`, so this applies to every complete Noetherian local ring of
characteristic $`p`. No regularity is involved: for instance $`k[\varepsilon]/(\varepsilon^2)` is
the quotient $`k[\![X]\!]/(X^2)`.

## Main definitions

* {forward}`TauCeti.residueFieldSection`: the coefficient field, as a $`k`-algebra map
  from $`\operatorname{ResidueField}(R)` to $`R`.

## Main results

* {forward}`TauCeti.residue_residueFieldSection`: it is a section of reduction.
* {forward}`TauCeti.eq_residueFieldSection`: it is the only $`k`-algebra section of reduction.
* {forward}`TauCeti.exists_residueFieldSection`: *Cohen's theorem*, a complete local ring containing
  a field has a coefficient field.
* {forward}`TauCeti.exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal`: the *Cohen structure
  theorem*, such a ring is a quotient of a power series ring over its residue field, with the
  variables sent to any given finite generating family of $`\mathfrak{m}`.
* {forward}`TauCeti.exists_surjective_mvPowerSeries_spanFinrank`: the same with
  $`\operatorname{spanFinrank}(\mathfrak{m})` variables.

## References

* I. S. Cohen, _On the structure and ideal theory of complete local rings_, Trans. Amer. Math.
  Soc. 59 (1946), 54–106.
* J.-P. Serre, _Local Fields_, GTM 67, Springer, 1979, Chapter II, §4.
* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A), the Cohen structure
  theorem.
-/

public section

namespace TauCeti

open IsLocalRing

section FormallySmooth

variable (k R : Type*) [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

/-- The *coefficient field* of a complete local {lean}`k`-algebra {lean}`R` whose residue field is
formally smooth over {lean}`k` (for instance a field separable over a field {lean}`k`): a
{lean}`k`-algebra section {lean}`ResidueField R →ₐ[k] R` of reduction
({forward}`TauCeti.residue_residueFieldSection`). When the residue field is moreover formally
unramified over {lean}`k` it is the only one ({forward}`TauCeti.eq_residueFieldSection`). -/
noncomputable def residueFieldSection [Algebra.FormallySmooth k (ResidueField R)] :
    ResidueField R →ₐ[k] R :=
  (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose

/-- The coefficient field is a section of reduction. -/
@[simp]
theorem residue_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    (a : ResidueField R) : residue R (residueFieldSection k R a) = a :=
  -- `residue R` is the quotient map by `𝔪`, which `Ideal.Quotient.mkₐ k` bundles over `k`.
  AlgHom.congr_fun (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose_spec a

/-- The coefficient field is the only {lean}`k`-algebra section of reduction when the residue field
is formally étale over {lean}`k`. Uniqueness uses only the Krull intersection
$`\bigcap \mathfrak{m}^n = 0`. -/
theorem eq_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    [Algebra.FormallyUnramified k (ResidueField R)]
    {s : ResidueField R →ₐ[k] R} (hs : ∀ a, residue R (s a) = a) :
    s = residueFieldSection k R := by
  have hI : ⨅ n : ℕ, maximalIdeal R ^ n = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsAdicComplete.toIsHausdorff (I := maximalIdeal R) (M := R)).iInf_pow_smul
  -- As above, `residue R` is the quotient map `Ideal.Quotient.mk (maximalIdeal R)`.
  exact Algebra.FormallyUnramified.ext_of_iInf _ hI fun a ↦
    (hs a).trans (residue_residueFieldSection k R a).symm

end FormallySmooth

variable (k R : Type*) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

include k in
/-- *Cohen's theorem: a complete local ring containing a field has a coefficient field.* If the
complete local ring {lean}`R` is an algebra over some field {lean}`k`, then reduction
{lean}`R → ResidueField R` has a ring homomorphism section. When {lean}`k` is perfect,
{name}`TauCeti.residueFieldSection` (applied to {lean}`k` and {lean}`R`) is even a {lean}`k`-algebra
section. In general a {lean}`k`-algebra section need not exist. -/
theorem exists_residueFieldSection :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · -- in characteristic zero `k` is perfect
    exact ⟨residueFieldSection k R, residue_residueFieldSection k R⟩
  · -- in characteristic `p`, use the perfect prime field `𝔽_p`
    let : Algebra (ZMod p) R := ((algebraMap k R).comp (ZMod.castHom dvd_rfl k)).toAlgebra
    exact ⟨residueFieldSection (ZMod p) R, residue_residueFieldSection (ZMod p) R⟩

open MvPowerSeries in
include k in
/-- *Cohen structure theorem for complete local rings containing a field.* Let {lean}`R` be a
complete local ring containing a field, and let a finite family {lean}`x` generate its maximal
ideal. Then {lean}`R` has a coefficient field $`s`, and there is a surjective ring homomorphism from
the power series ring over the residue field onto {lean}`R` that is $`s` on constants and sends each
variable $`X_i` to $`x_i`. Such a surjection exists for every coefficient field
({name}`MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete`). -/
theorem exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal {σ : Type*} [Finite σ]
    (x : σ → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      ∃ φ : MvPowerSeries σ (ResidueField R) →+* R,
        Function.Surjective φ ∧ φ.comp C = s ∧ ∀ i, φ (X i) = x i :=
  -- `ResidueField R` is `R ⧸ 𝔪` and `residue R` is `Ideal.Quotient.mk 𝔪`, so `hs a` shows that
  -- `Ideal.Quotient.mk 𝔪 ∘ s` reaches the class `a`.
  (exists_residueFieldSection k R).imp fun s hs ↦
    ⟨hs, exists_surjective_ringHom_of_isAdicComplete s (fun a ↦ ⟨a, hs a⟩) x hx⟩

open MvPowerSeries in
include k in
/-- *Cohen structure theorem with the minimal number of variables.* A complete local ring containing
a field whose maximal ideal $`\mathfrak{m}` is finitely generated has a coefficient field $`s` and
is a quotient of the power series ring over its residue field in
$`\operatorname{spanFinrank}(\mathfrak{m})` variables, by a surjection which is $`s` on constants
and sends the variables to generators of $`\mathfrak{m}`. -/
theorem exists_surjective_mvPowerSeries_spanFinrank (hfg : (maximalIdeal R).FG) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R,
        Function.Surjective φ ∧ φ.comp C = s ∧
          Ideal.span (Set.range fun i ↦ φ (X i)) = maximalIdeal R := by
  obtain ⟨x, hx⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg _).mp le_rfl
  obtain ⟨s, hs, φ, hφ, hC, hX⟩ :=
    exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal k R x hx
  exact ⟨s, hs, φ, hφ, hC, by rwa [funext hX]⟩

end TauCeti
