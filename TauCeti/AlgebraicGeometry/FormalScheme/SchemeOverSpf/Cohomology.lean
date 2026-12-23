/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Coherent cohomology of schemes over a formal spectrum

Let $`A` be a noetherian adic ring with an ideal of definition $`I`, and
$`f \colon W \longrightarrow \operatorname{Spf} A` a morphism from a scheme whose underlying
morphism of schemes $`W \longrightarrow \operatorname{Spec} A` is proper. The cohomology modules of
a coherent module on $`W` are finite $`A`-modules, as $`W` is proper over the noetherian ring $`A`.
They are killed by $`I^{n + 1}` for some $`n`: $`A` acts on them through
$`\operatorname{sectionsHom}(f)`, whose kernel is open
({name}`TauCeti.FormalScheme.isOpen_ker_sectionsHom`) and so contains a power of $`I`. If $`A / I`
is Artinian, for instance if $`A` is a complete discrete valuation ring, they therefore have finite
length over $`A`.

Since $`W` is moreover quasi-compact and separated, its coherent cohomology vanishes in large
degrees, so the alternating sum of these lengths is an integer, the _Euler degree_
$`\chi_A(W, M) = \sum_i (-1)^i \ell_A H^i(W, M)` of Zhang's Appendix B.1
({name (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar)}`Scheme.Modules.lengthEulerChar`
applied to $`A` and $`M`). It is additive on short exact sequences of coherent modules, which is
what is needed for it to induce a homomorphism on the Grothendieck group of coherent modules on
$`W`. It does not depend on the thickening through which $`f` factors: if $`f` factors through
$`\operatorname{Spec}(A / J) \longrightarrow \operatorname{Spf} A`, the Euler degrees computed over
$`A` and over $`A / J` agree. For instance, over a discrete valuation ring $`A` with maximal ideal
$`\mathfrak{m}`, the structure sheaf of the thickening $`\operatorname{Spec} (A / \mathfrak{m}^n)`
has Euler degree $`n`
({name (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal)}`Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal`).

## Main results

* {forward}`TauCeti.FormalScheme.isFiniteLength_cohomology_of_isProper`: if $`A / I` is Artinian,
  the cohomology of a coherent module on a scheme over $`\operatorname{Spf} A` whose underlying
  morphism to $`\operatorname{Spec} A` is proper has finite length over $`A`.
* {forward}`TauCeti.FormalScheme.lengthEulerChar_eq_add_of_isProper`: the Euler degree of such a
  scheme is additive on short exact sequences of coherent modules.
* {forward}`TauCeti.FormalScheme.lengthEulerChar_quotient_eq`: the Euler degree computed over
  $`A / J`, for a thickening $`\operatorname{Spec}(A / J) \longrightarrow \operatorname{Spf} A`
  through which $`f` factors, is the one computed over $`A`.

## References

* W. Zhang, _Weil representation and arithmetic fundamental lemma_, Ann. of Math. (2) 193 (2021),
  Appendix B.1.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {I J : Ideal A} {W : Scheme.{u}}

/-- *Coherent cohomology of a scheme over {lean}`Spf A` whose underlying morphism to
$`\operatorname{Spec} A` is proper has finite length.* Let {lean}`A` be a noetherian adic ring with
an ideal of definition {lean}`I` such that $`A / I` is Artinian, for instance a complete discrete
valuation ring with its maximal ideal. If {lean}`W` lies over $`\operatorname{Spec} A` through the
underlying morphism of schemes of some $`f \colon W \longrightarrow \operatorname{Spf} A`, and is
proper over $`\operatorname{Spec} A`, then the cohomology of every coherent module on {lean}`W` has
finite length over {lean}`A`. -/
theorem isFiniteLength_cohomology_of_isProper [IsNoetherianRing A] (hI : IsAdic I)
    [IsArtinianRing (A ⧸ I)] [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
    (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A)) (M : W.Modules)
    [M.IsFinitePresentation] (q : ℕ) : IsFiniteLength A (Cohomology M q) := by
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le (isOpen_ker_sectionsHom f)
  have := finite_cohomology_of_isProper A M q
  -- `A` acts on cohomology through `sectionsHom f`, which kills `I ^ (n + 1)`.
  refine isFiniteLength_of_isTorsionBySet (I := I ^ (n + 1)) fun x a ↦ ?_
  rw [base_smul_cohomology, baseRingToGlobalSections_apply, ← hf, ΓSpecIso_inv_toSpec_appTop_apply,
    RingHom.mem_ker.mp (hn a.property)]
  -- The zero of the global functions of `ofScheme.obj W` is that of `Γ(W, ⊤)`.
  exact zero_smul Γ(W, ⊤) x

/-- *Additivity of the Euler degree.* Let {lean}`A` be a noetherian adic ring with an ideal of
definition {lean}`I` such that $`A / I` is Artinian, for instance a complete discrete valuation
ring, and let {lean}`W` be a scheme over {lean}`Spf A` whose underlying morphism to
$`\operatorname{Spec} A` is proper. For a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules on {lean}`W` with $`M_1` and $`M_2` coherent, the Euler degrees
$`\chi_A(W, M) = \sum_i (-1)^i \ell_A H^i(W, M)` satisfy
$`\chi_A(W, M_2) = \chi_A(W, M_1) + \chi_A(W, M_3)`. -/
theorem lengthEulerChar_eq_add_of_isProper [IsNoetherianRing A] (hI : IsAdic I)
    [IsArtinianRing (A ⧸ I)] [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
    (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A))
    {S : ShortComplex W.Modules} (hS : S.ShortExact) [S.X₁.IsFinitePresentation]
    [S.X₂.IsFinitePresentation] :
    lengthEulerChar A S.X₂ = lengthEulerChar A S.X₁ + lengthEulerChar A S.X₃ := by
  -- `W` is quasi-compact and quasi-separated, so its coherent cohomology vanishes in large degrees
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  have := quasiSeparatedSpace_of_quasiSeparated (W ↘ Spec (.of A))
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology W
  exact lengthEulerChar_eq_add A hS (isFiniteLength_cohomology_of_isProper hI f hf S.X₁)
    (isFiniteLength_cohomology_of_isProper hI f hf S.X₂) (hN S.X₁) (hN S.X₂)

/-- *The Euler degree does not depend on the thickening.* If a morphism
$`f \colon W \longrightarrow \operatorname{Spf} A` from a scheme factors through the thickening
$`\operatorname{Spec}(A / J) \longrightarrow \operatorname{Spf} A` of an ideal of definition
{lean}`J`, then the Euler degree of a sheaf of modules on {lean}`W`, computed with lengths over
$`A / J`, is the one computed with lengths over {lean}`A`. In particular it is the same for all the
thickenings $`\operatorname{Spec} (A / I^n)` through which {lean}`f` factors. -/
theorem lengthEulerChar_quotient_eq (hJ : IsAdic J) [W.Over (Spec (.of A))]
    [W.Over (Spec (.of (A ⧸ J)))] (f : ofScheme.obj W ⟶ ofSpf A)
    (hf : toSpec f = W ↘ Spec (.of A))
    (hg : ofScheme.map (W ↘ Spec (.of (A ⧸ J))) ≫ specQuotientι hJ = f) (M : W.Modules) :
    lengthEulerChar (A ⧸ J) M = lengthEulerChar A M :=
  (lengthEulerChar_eq_of_surjective A (((ofScheme_map_comp_specQuotientι_eq_iff hJ _ f).mp
    hg).trans hf) Ideal.Quotient.mk_surjective M).symm

end TauCeti.FormalScheme
