/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Similitude
import scripts.DocRoles

set_option doc.verso true

/-!
# The double coset of $`\tau_{w,j}`

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles,
$`\operatorname{GU} \subseteq \operatorname{GL}_n(\mathbb{A}_f)` the unitary similitudes with
rational multipliers, $`\operatorname{GU}^+ \subseteq \operatorname{GU}` the monoid of those with
integral inverse, $`K(\mathfrak{N})` the principal level of an ideal $`\mathfrak{N}` of
$`\mathcal{O} E` ({name}`TauCeti.similitudePrincipalLevel`) and $`K_0 \subseteq E` an imaginary
quadratic field. Let $`w` be a split finite place of $`E` with $`\mathfrak{N}` contained in neither
$`w` nor $`\operatorname{conj}(w)`, in particular a safe place ({name}`TauCeti.IsSafePlace.not_le`,
{name}`TauCeti.IsSafePlace.not_le_conjPlace`), $`\varpi` a uniformizer of $`\mathcal{O}_w` with
image $`\pi` in $`E_w`, $`j \le n`, and $`c_w` the central scalar of $`\pi`
({name}`TauCeti.centralScalar`). For each $`j`-dimensional subspace $`U` of $`k_w^n` let
$`\gamma_U \in \operatorname{GL}_n(E_w)` be the image of an integral $`A` with $`A B = \varpi 1` for
an integral $`B` and $`\ker \bar{A} = U`, and $`g_U = c_w^{-j} j_w(\gamma_U^T)`
({name}`TauCeti.heckeElement`).

* The cosets $`g_U K(\mathfrak{N})` are distinct and their union is the double coset
  $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})` of $`g_{w,j} = c_w^{-j} j_w(\eta_j^T)`,
  $`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n - j})`, which is contained in $`\operatorname{GU}^+`
  ({name}`TauCeti.heckeElement_minusculeDiag_mem_unitarySimilitudesPlus`). For
  $`\operatorname{GL}_n(\mathcal{O}_w)` the cosets $`\gamma_U^T \operatorname{GL}_n(\mathcal{O}_w)`
  decompose $`\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)`
  ({name}`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps`);
  $`\kappa \mapsto (\kappa_w^T)^{-1}` retracts $`j_w`, maps $`K(\mathfrak{N})` into
  $`\operatorname{GL}_n(\mathcal{O}_w)`, and the elements of $`K(\mathfrak{N})` in its kernel
  commute with the image of $`j_w`
  ({name}`TauCeti.finiteAdelicUnitaryGroup.commute_dualOfSplitPlace_of_mem_ker_inf`), so $`j_w`
  carries this decomposition to one of $`K(\mathfrak{N}) j_w(\eta_j) K(\mathfrak{N})`
  ({name}`Subgroup.IsCosetSystem.map_of_retraction`), and the central $`c_w^{-j}` translates it, as
  $`\eta_j^T = \eta_j`.
* Hence the coset function
  $`x K(\mathfrak{N}) \mapsto \sum_{g_U K(\mathfrak{N}) = x K(\mathfrak{N})} 1` of
  $`\tau_{w,j} = \sum_{\dim U = j} [g_U]` ({name}`TauCeti.tauHecke`) on
  $`\operatorname{GL}_n(\mathbb{A}_f) / K(\mathfrak{N})` is the indicator of the image of
  $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`: the function corresponding to the basis element of
  this double coset in the Hecke ring of the Hecke pair $`(K(\mathfrak{N}), \operatorname{GU}^+)`.
  On $`K(\mathfrak{N})`-fixed vectors of a representation of $`\operatorname{GL}_n(\mathbb{A}_f)`,
  $`\tau_{w,j}` acts as the double coset operator of $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`,
  which is the action of that basis element.

The decomposition is for $`\operatorname{GL}_n` indexed by {forward_lean}`Fin n`, as is $`\eta_j`
({name}`HeckeRing.GLn.minusculeDiag`).

## Main results

* {forward}`TauCeti.isCosetSystem_heckeElement`: the cosets $`g_U K(\mathfrak{N})` are distinct and
  fill $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`;
  {forward}`TauCeti.isCosetSystem_heckeElement_tauHecke`: the same, indexed as the summands of
  $`\tau_{w,j}`.
* {forward}`TauCeti.doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus`:
  $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N}) \subseteq \operatorname{GU}^+`.
* {forward}`TauCeti.coe_mapDomain_coeff_tauHecke`: the coset function of $`\tau_{w,j}` is the
  indicator of the image of $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})` in
  $`\operatorname{GL}_n(\mathbb{A}_f) / K(\mathfrak{N})`.
* {forward}`Representation.asAlgebraHom_tauHecke_apply_eq_doubleCosetOperator`: on
  $`K(\mathfrak{N})`-fixed vectors $`\tau_{w,j}` acts as the double coset operator of
  $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`.
* {forward}`Representation.asAlgebraHom_tauHecke_apply_eq_invariantsAction`: on
  $`K(\mathfrak{N})`-fixed vectors $`\tau_{w,j}` acts as its basis element in the Hecke ring of
  $`(K(\mathfrak{N}), \operatorname{GU}^+)` ({name}`HeckeCosetModule.invariantsAction`).

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.1.

## Attribution

The objects are those of the source's inverse Hecke isogeny, Hecke sum and
Hecke operator $`\tau_{w,j}` in [src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] and
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean). That project proves that $`\tau_{w,j}` maps
$`K(\mathfrak{N})`-fixed vectors to $`K(\mathfrak{N})`-fixed vectors
([New.Variety.heckeSum_mem_heckeAlgebra][Model-533]); the decomposition of the double coset is
new here, adapting the retraction argument of that proof.

[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[Model-533]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean#L533
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField DoubleCoset
  TauCeti.finiteAdelicUnitaryGroup HeckeRing.GLn IsLocalRing Module
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

variable {n : ℕ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
  {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}

/-- *The cosets $`g_U K(\mathfrak{N})` decompose $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`.* Let
{lean}`𝔑` be contained in neither {lean}`w` nor $`\operatorname{conj}(w)`, {lean}`ϖ` a uniformizer
of $`\mathcal{O}_w` with image {lean}`π`, $`j \le n`, and for each {lean}`j`-dimensional subspace
$`U` of $`k_w^n` let $`\gamma_U` be the image of an integral $`A` with $`A B = \varpi 1` for an
integral $`B` and $`\ker \bar{A} = U`. Then the cosets $`c_w^{-j} j_w(\gamma_U^T) K(\mathfrak{N})`,
one for each such $`U`, are distinct and their union is
$`K(\mathfrak{N}) c_w^{-j} j_w(\eta_j^T) K(\mathfrak{N})`, for
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n - j})`. -/
theorem isCosetSystem_heckeElement (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    (similitudePrincipalLevel E (Fin n) 𝔑).IsCosetSystem (similitudePrincipalLevel E (Fin n) 𝔑)
      (heckeElement K₀ hw π j (minusculeDiag π n j))
      fun U : {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (Fin n → ResidueField (w.adicCompletionIntegers E)) //
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j} ↦
        heckeElement K₀ hw π j (γ U) := by
  -- the local decomposition of `GL_n(𝒪_w) η_j GL_n(𝒪_w)`, carried to `K(𝔑)` by `j_w`; an element
  -- of `K(𝔑)` in the kernel of the retraction commutes with the image of `j_w`
  have hglob := (isCosetSystem_minusculeDiag_transpose_reps hϖ hπ hj γ hγ).map_of_retraction
    (a := (finiteAdelicUnitaryGroup E (Fin n)).subtype.comp (dualOfSplitPlace E (Fin n) w hw))
    (r := GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)))
    (inverseTranspose_map_proj_dualOfSplitPlace hw)
    (fun _ hh ↦ dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' hh)
    (fun _ hκ ↦ inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel hκ)
    (fun κ hκ ↦ by
      have hc := commute_dualOfSplitPlace_of_mem_ker_inf hw
        (inf_le_inf_left _ (similitudePrincipalLevel_le 𝔑) hκ) (minusculeDiag π n j)
      simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, hc.inv_mul_cancel] using
        (Subgroup.mem_inf.mp hκ).2)
  -- translated by the central `c_w^{-j}`, as `η_jᵀ = η_j`
  simpa only [heckeElement_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
    transposeMulEquiv_minusculeDiag] using hglob.mul_left_of_mem_normalizer
    (c := (centralScalar E K₀ (Fin n) w π ^ j)⁻¹) (Subgroup.mem_normalizer_iff.mpr fun κ ↦ by
      rw [(((commute_centralScalar w π κ).pow_left j).inv_left).eq, mul_inv_cancel_right])

variable (K₀) in
/-- *The summands of $`\tau_{w,j}` decompose $`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`.* The coset
system of {name}`TauCeti.isCosetSystem_heckeElement`, indexed as in {name}`TauCeti.tauHecke` by the
finite set of {lean}`j`-dimensional subspaces $`U` of $`k_w^n`: the cosets $`g_U K(\mathfrak{N})` of
the summands $`[g_U]` of $`\tau_{w,j}` are distinct and their union is
$`K(\mathfrak{N}) c_w^{-j} j_w(\eta_j^T) K(\mathfrak{N})`. -/
theorem isCosetSystem_heckeElement_tauHecke (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    (similitudePrincipalLevel E (Fin n) 𝔑).IsCosetSystem (similitudePrincipalLevel E (Fin n) 𝔑)
      (heckeElement K₀ hw π j (minusculeDiag π n j))
      fun U : (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (Fin n → ResidueField (w.adicCompletionIntegers E)) |
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset ↦
        heckeElement K₀ hw π j (γ U) :=
  (isCosetSystem_heckeElement hw h𝔑 h𝔑' hϖ hπ hj γ hγ).comp_equiv
    (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _)

/-- *$`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N}) \subseteq \operatorname{GU}^+`.* For an imaginary
quadratic field $`K_0 \subseteq E`, an element {lean}`ϖ` of $`\mathcal{O}_w` whose image {lean}`π`
in $`E_w` is a unit, and any {lean}`j`, the double coset of $`c_w^{-j} j_w(\eta_j^T)` under
$`K(\mathfrak{N})`, for $`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n - j})`, is contained in
$`\operatorname{GU}^+`. -/
theorem doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (𝔑 : Ideal (𝓞 E))
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ) :
    doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
        (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑) ⊆
      unitarySimilitudesPlus E (Fin n) := fun _ hx ↦
  IsHeckeTriple.mem_of_mem_doubleCoset
    (heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j) hx

variable (K₀) in
/-- *The coset function of $`\tau_{w,j}` is the indicator of
$`K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})`.* Let {lean}`𝔑` be contained in neither {lean}`w` nor
$`\operatorname{conj}(w)`, {lean}`ϖ` a uniformizer of $`\mathcal{O}_w` with image {lean}`π`,
$`j \le n`, and for each {lean}`j`-dimensional subspace $`U` of $`k_w^n` let $`\gamma_U` be the
image of an integral $`A` with $`A B = \varpi 1` for an integral $`B` and $`\ker \bar{A} = U`. The
image of $`\tau_{w,j} = \sum_{\dim U = j} [g_U]` in the functions on
$`\operatorname{GL}_n(\mathbb{A}_f) / K(\mathfrak{N})` is the indicator of the image of
$`K(\mathfrak{N}) c_w^{-j} j_w(\eta_j^T) K(\mathfrak{N})`. -/
theorem coe_mapDomain_coeff_tauHecke (S : Type*) [Semiring S] (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ⇑(Finsupp.mapDomain
        (QuotientGroup.mk : GL (Fin n) 𝔸ᶠ[E] → _ ⧸ similitudePrincipalLevel E (Fin n) 𝔑)
        (tauHecke K₀ hw S π j γ).coeff) =
      ((QuotientGroup.mk : GL (Fin n) 𝔸ᶠ[E] → _ ⧸ similitudePrincipalLevel E (Fin n) 𝔑) ''
        doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
          (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑)).indicator
        1 := by
  rw [← (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ
      hγ).coe_mapDomain_sum_single,
    Finset.sum_coe_sort _ fun U ↦ Finsupp.single (heckeElement K₀ hw π j (γ U)) (1 : S),
    tauHecke_def, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]

end TauCeti

namespace Representation

open TauCeti

variable {S : Type*} [CommSemiring S] {V : Type*} [AddCommMonoid V] [Module S V] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)}

/-- *$`\tau_{w,j}` acts on $`K(\mathfrak{N})`-fixed vectors as its double coset operator.* Let
{lean}`𝔑` be contained in neither {lean}`w` nor $`\operatorname{conj}(w)`, {lean}`ϖ` a uniformizer
of $`\mathcal{O}_w` with image {lean}`π`, $`j \le n`, and for each {lean}`j`-dimensional subspace
$`U` of $`k_w^n` let $`\gamma_U` be the image of an integral $`A` with $`A B = \varpi 1` for an
integral $`B` and $`\ker \bar{A} = U`. On a $`K(\mathfrak{N})`-fixed vector {lean}`v` of a
representation {lean}`ρ` of $`\operatorname{GL}_n(\mathbb{A}_f)`, $`\tau_{w,j}` acts as the double
coset operator of $`K(\mathfrak{N}) c_w^{-j} j_w(\eta_j^T) K(\mathfrak{N})`. -/
theorem asAlgebraHom_tauHecke_apply_eq_doubleCosetOperator
    (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j γ) v =
      ρ.doubleCosetOperator (similitudePrincipalLevel E (Fin n) 𝔑)
        (heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j)) v := by
  rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ hγ) hv,
    finsum_eq_sum_of_fintype, Finset.sum_coe_sort _ fun U ↦ ρ (heckeElement K₀ hw π j (γ U)) v,
    asAlgebraHom_tauHecke_apply_eq_sum]

/-- *$`\tau_{w,j}` acts on $`K(\mathfrak{N})`-fixed vectors as its basis element in the Hecke ring.*
For an imaginary quadratic field $`K_0 \subseteq E`, let {lean}`𝔑` be contained in neither {lean}`w`
nor $`\operatorname{conj}(w)`, {lean}`ϖ` a uniformizer of $`\mathcal{O}_w` with image {lean}`π`,
$`j \le n`, and for each {lean}`j`-dimensional subspace $`U` of $`k_w^n` let $`\gamma_U` be the
image of an integral $`A` with $`A B = \varpi 1` for an integral $`B` and $`\ker \bar{A} = U`. On a
$`K(\mathfrak{N})`-fixed vector {lean}`v` of a representation {lean}`ρ` of
$`\operatorname{GL}_n(\mathbb{A}_f)` over a commutative ring {lean}`R`, $`\tau_{w,j}` acts as the
basis element $`[K(\mathfrak{N}) g_{w,j} K(\mathfrak{N})]` of the Hecke ring of the Hecke pair
$`(K(\mathfrak{N}), \operatorname{GU}^+)`, for $`g_{w,j} = c_w^{-j} j_w(\eta_j^T)`. -/
theorem asAlgebraHom_tauHecke_apply_eq_invariantsAction {R : Type*} [CommRing R] {V : Type*}
    [AddCommGroup V] [Module R V] [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (ρ : Representation R (GL (Fin n) 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (v : invariants (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype)) :
    ρ.asAlgebraHom (tauHecke K₀ hw R π j γ) v =
      HeckeCosetModule.invariantsAction (Δ := unitarySimilitudesPlus E (Fin n)) ρ
        (HeckeCosetModule.single R (HeckeCoset.mk _ _
          ⟨heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j),
            heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j⟩) 1) v := by
  rw [HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem ρ _
      (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ hγ),
    Finset.sum_coe_sort _ fun U ↦ ρ (heckeElement K₀ hw π j (γ U)) v,
    asAlgebraHom_tauHecke_apply_eq_sum]

end Representation
