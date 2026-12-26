/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
public import TauCeti.LinearAlgebra.PiTensorProduct.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Multilinear.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of Hochschild cohomology in the coefficients

Let $`A` be an algebra over a commutative ring $`R` and $`0 \to M_1 \to M_2 \to M_3 \to 0` a short
exact sequence of $`A`-bimodules, given by bimodule homomorphisms $`R`-linear
$`f \colon M_1 \to M_2` and $`g \colon M_2 \to M_3` (also $`R`-linear). In degree $`n` the induced
sequence of Hochschild cochains is

$`0 \to \operatorname{MultilinearMap}_R(A^n, M_1) \to \operatorname{MultilinearMap}_R(A^n, M_2) \to \operatorname{MultilinearMap}_R(A^n, M_3) \to 0`
(spaces of $`R`-multilinear maps),

postcomposition with $`f` and $`g`. Since the cochains are the linear maps out of $`A^{\otimes n}`,
it is always exact on the left and at the middle ({name}`LinearMap.exact_compMultilinearMap`), and
it is exact on the right when $`A` is projective over $`R` (then so is $`A^{\otimes n}`,
{name}`Module.Projective.piTensorProduct`, and cochains lift along $`g`,
{name}`LinearMap.compMultilinearMap_surjective`) or when $`g` has an $`R`-linear section. Under
either hypothesis the sequence of Hochschild cochain complexes
$`0 \to C^\bullet(A, M_1) \to C^\bullet(A, M_2) \to C^\bullet(A, M_3) \to 0` is short exact, and the
homology sequence of a short exact sequence of complexes gives the long exact sequence

$`\cdots \to \operatorname{HH}^n(A, M_1) \to \operatorname{HH}^n(A, M_2) \to \operatorname{HH}^n(A, M_3) \to \operatorname{HH}^{n+1}(A, M_1) \to \cdots`,

whose connecting maps are natural in morphisms of short exact sequences of bimodules.

Without either hypothesis the conclusion fails: over $`R = \mathbb{Z}`, for the non-projective
algebra $`A = \mathbb{Z}[\varepsilon]/(\varepsilon^2, 2\varepsilon)` and the sequence
$`0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/2 \to 0` (multiplication by $`2`, with
$`\varepsilon` acting by zero), the cochain in $`C^1(A, \mathbb{Z}/2)` sending $`\varepsilon` to
$`1` and $`1` to $`0` does not lift to $`C^1(A, \mathbb{Z})`, because every $`\mathbb{Z}`-linear map
$`A \to \mathbb{Z}` kills the torsion element $`\varepsilon`.

## Main definitions

* {forward}`TauCeti.hochschildBimoduleCochainComplexShortComplex`: the short complex
  $`C^\bullet(A, M_1) \longrightarrow C^\bullet(A, M_2) \longrightarrow C^\bullet(A, M_3)` of
  Hochschild cochain complexes.
* {forward}`TauCeti.hochschildBimoduleCohomologyδ`: the connecting map
  $`\operatorname{HH}^n(A, M_3) \to \operatorname{HH}^{n+1}(A, M_1)`.

## Main results

* {forward}`TauCeti.hochschildBimoduleCochainComplexShortComplex_shortExact_of_projective`,
  {forward}`TauCeti.hochschildBimoduleCochainComplexShortComplex_shortExact_of_comp_eq_id`: the
  sequence of cochain complexes is short exact when $`A` is projective over $`R`, or when $`g` has
  an $`R`-linear section.
* {forward}`TauCeti.exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyMap`,
  {forward}`TauCeti.exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyδ`,
  {forward}`TauCeti.exact_hochschildBimoduleCohomologyδ_hochschildBimoduleCohomologyMap`: exactness
  of the long exact sequence at its three kinds of terms.
* {forward}`TauCeti.hochschildBimoduleCohomologyδ_naturality`: naturality of the connecting maps.
* {forward}`TauCeti.hochschildBimoduleCohomologyδ_def`: the connecting map is that of the homology
  sequence of the short exact sequence of cochain complexes, so Mathlib's description of it applies.

## References

* H. Cartan and S. Eilenberg, _Homological Algebra_, Chapter IX.
* C. A. Weibel, _An Introduction to Homological Algebra_, §9.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

open NonUnitalAlgHom

universe u v w

variable {R : Type u} {A : Type v} {M₁ M₂ M₃ : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M₁] [Module R M₁] [Module A M₁] [Module Aᵐᵒᵖ M₁] [IsScalarTower R A M₁]
  [IsScalarTower R Aᵐᵒᵖ M₁] [SMulCommClass A Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module R M₂] [Module A M₂] [Module Aᵐᵒᵖ M₂] [IsScalarTower R A M₂]
  [IsScalarTower R Aᵐᵒᵖ M₂] [SMulCommClass A Aᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module R M₃] [Module A M₃] [Module Aᵐᵒᵖ M₃] [IsScalarTower R A M₃]
  [IsScalarTower R Aᵐᵒᵖ M₃] [SMulCommClass A Aᵐᵒᵖ M₃]

/-! ### The short exact sequence of cochain complexes -/

section ShortComplex

variable (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
  (hlf : ∀ (a : A) (x : M₁), f (a • x) = a • f x)
  (hrf : ∀ (a : A) (x : M₁), f (op a • x) = op a • f x)
  (hlg : ∀ (a : A) (x : M₂), g (a • x) = a • g x)
  (hrg : ∀ (a : A) (x : M₂), g (op a • x) = op a • g x)

/-- The short complex
$`C^\bullet(A, M_1) \longrightarrow C^\bullet(A, M_2) \longrightarrow C^\bullet(A, M_3)` of
Hochschild cochain complexes induced by bimodule homomorphisms {lean}`f : M₁ →ₗ[R] M₂` and
{lean}`g : M₂ →ₗ[R] M₃` with $`g \circ f = 0`.
-/
-- Exposed so that the statements below can identify its terms and maps with the Hochschild
-- cochain complexes and cochain maps, which `simps` records as `rfl` lemmas.
@[expose, simps] def hochschildBimoduleCochainComplexShortComplex (hfg : g ∘ₗ f = 0) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk (hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) f hlf hrf)
    (hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) g hlg hrg) <|
    HomologicalComplex.hom_ext _ _ fun n ↦ by
      rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M₃ n).hom]
      simp [hochschildBimoduleCochainComplexMap_id_f g hlg hrg n,
        reassoc_of% hochschildBimoduleCochainComplexMap_id_f f hlf hrf n, ← ModuleCat.ofHom_comp,
        LinearMap.compMultilinearMapₗ_comp_compMultilinearMapₗ_eq_zero hfg]

variable {f g}

/-- The sequence of cochain complexes is short exact as soon as postcomposition with {lean}`g` is
surjective on $`n`-cochains for every $`n`: left exactness of postcomposition gives the rest. -/
private theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : ∀ n : ℕ, Function.Surjective
      (g.compMultilinearMap : ((Fin n → A) →ₘₗ[R] M₂) → (Fin n → A) →ₘₗ[R] M₃)) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    -- In degree `n` the sequence is isomorphic to the sequence of `n`-cochains, whose maps are
    -- postcomposition with `f` and with `g`.
    let T := ModuleCat.shortComplexOfCompEqZero
      (f.compMultilinearMapₗ R : ((Fin n → A) →ₘₗ[R] M₁) →ₗ[R] _) (g.compMultilinearMapₗ R)
      (LinearMap.compMultilinearMapₗ_comp_compMultilinearMapₗ_eq_zero hfg.linearMap_comp_eq_zero)
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
      (LinearMap.exact_compMultilinearMap hf hfg) (LinearMap.compMultilinearMap_injective hf)
      (hg n)
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (hochschildBimoduleCochainComplexXIso R A M₁ n)
      (hochschildBimoduleCochainComplexXIso R A M₂ n)
      (hochschildBimoduleCochainComplexXIso R A M₃ n)
      (hochschildBimoduleCochainComplexMap_id_f f hlf hrf n).symm
      (hochschildBimoduleCochainComplexMap_id_f g hlg hrg n).symm).symm hT

/-- If {lean}`A` is projective over {lean}`R`, a short exact sequence
$`0 \to M_1 \to M_2 \to M_3 \to 0` of bimodules induces a short exact sequence
$`0 \to C^\bullet(A, M_1) \to C^\bullet(A, M_2) \to C^\bullet(A, M_3) \to 0` of Hochschild cochain
complexes. -/
theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_projective
    [Module.Projective R A] (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective hlf hrf hlg hrg hf hfg
    fun _ ↦ LinearMap.compMultilinearMap_surjective hg

/-- A short exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0` of bimodules that splits
{lean}`R`-linearly, {lean}`g` having an {lean}`R`-linear section {lean}`s`, induces a short exact
sequence $`0 \to C^\bullet(A, M_1) \to C^\bullet(A, M_2) \to C^\bullet(A, M_3) \to 0` of Hochschild
cochain complexes, whatever {lean}`A` is. -/
theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_comp_eq_id
    (s : M₃ →ₗ[R] M₂) (hs : g ∘ₗ s = LinearMap.id) (hf : Function.Injective f)
    (hfg : Function.Exact f g) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective hlf hrf hlg hrg hf hfg
    fun _ φ ↦ ⟨s.compMultilinearMap φ, MultilinearMap.ext fun a ↦ LinearMap.congr_fun hs (φ a)⟩

end ShortComplex

/-! ### The long exact sequence -/

section LongExactSequence

variable {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
  {hlf : ∀ (a : A) (x : M₁), f (a • x) = a • f x}
  {hrf : ∀ (a : A) (x : M₁), f (op a • x) = op a • f x}
  {hlg : ∀ (a : A) (x : M₂), g (a • x) = a • g x}
  {hrg : ∀ (a : A) (x : M₂), g (op a • x) = op a • g x} {hfg : g ∘ₗ f = 0}
  (hS : (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg hfg).ShortExact)

/-- The connecting map $`\operatorname{HH}^n(A, M_3) \to \operatorname{HH}^{n+1}(A, M_1)` of the
long exact sequence of Hochschild cohomology attached to a short exact sequence
$`0 \to M_1 \to M_2 \to M_3 \to 0` of bimodules whose sequence of Hochschild cochain complexes is
short exact. -/
def hochschildBimoduleCohomologyδ (n : ℕ) :
    hochschildBimoduleCohomology R A M₃ n →ₗ[R] hochschildBimoduleCohomology R A M₁ (n + 1) :=
  (hS.δ n (n + 1) rfl).hom

/-- The connecting map is the connecting map of the homology sequence of the short exact sequence
of cochain complexes. -/
theorem hochschildBimoduleCohomologyδ_def (n : ℕ) :
    hochschildBimoduleCohomologyδ hS n = (hS.δ n (n + 1) rfl).hom :=
  (rfl)

include hS in
/-- Exactness of
$`\operatorname{HH}^n(A, M_1) \to \operatorname{HH}^n(A, M_2) \to \operatorname{HH}^n(A, M_3)`. -/
theorem exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyMap (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) f hlf hrf n)
      (hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) g hlg hrg n) := by
  rw [hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) f hlf hrf n,
    hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) g hlg hrg n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ n)

/-- Exactness of
$`\operatorname{HH}^n(A, M_2) \to \operatorname{HH}^n(A, M_3) \to \operatorname{HH}^{n+1}(A, M_1)`.
-/
theorem exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyδ (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) g hlg hrg n)
      (hochschildBimoduleCohomologyδ hS n) := by
  rw [hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) g hlg hrg n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₃ n (n + 1) rfl)

/-- Exactness of
$`\operatorname{HH}^n(A, M_3) \to \operatorname{HH}^{n+1}(A, M_1) \to \operatorname{HH}^{n+1}(A, M_2)`.
-/
theorem exact_hochschildBimoduleCohomologyδ_hochschildBimoduleCohomologyMap (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyδ hS n)
      (hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) f hlf hrf (n + 1)) := by
  rw [hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) f hlf hrf (n + 1)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₁ n (n + 1) rfl)

variable {N₁ N₂ N₃ : Type w}
  [AddCommGroup N₁] [Module R N₁] [Module A N₁] [Module Aᵐᵒᵖ N₁] [IsScalarTower R A N₁]
  [IsScalarTower R Aᵐᵒᵖ N₁] [SMulCommClass A Aᵐᵒᵖ N₁]
  [AddCommGroup N₂] [Module R N₂] [Module A N₂] [Module Aᵐᵒᵖ N₂] [IsScalarTower R A N₂]
  [IsScalarTower R Aᵐᵒᵖ N₂] [SMulCommClass A Aᵐᵒᵖ N₂]
  [AddCommGroup N₃] [Module R N₃] [Module A N₃] [Module Aᵐᵒᵖ N₃] [IsScalarTower R A N₃]
  [IsScalarTower R Aᵐᵒᵖ N₃] [SMulCommClass A Aᵐᵒᵖ N₃]
  {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
  {hlf' : ∀ (a : A) (x : N₁), f' (a • x) = a • f' x}
  {hrf' : ∀ (a : A) (x : N₁), f' (op a • x) = op a • f' x}
  {hlg' : ∀ (a : A) (x : N₂), g' (a • x) = a • g' x}
  {hrg' : ∀ (a : A) (x : N₂), g' (op a • x) = op a • g' x} {hfg' : g' ∘ₗ f' = 0}
  (hS' : (hochschildBimoduleCochainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg').ShortExact)

/-- The connecting maps are natural: a morphism $`(\alpha_1, \alpha_2, \alpha_3)` from the short
exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0` to $`0 \to N_1 \to N_2 \to N_3 \to 0` of bimodules
gives $`\operatorname{HH}(\alpha_1) \circ \delta = \delta' \circ \operatorname{HH}(\alpha_3)`. -/
theorem hochschildBimoduleCohomologyδ_naturality (α₁ : M₁ →ₗ[R] N₁)
    (α₂ : M₂ →ₗ[R] N₂) (α₃ : M₃ →ₗ[R] N₃) (hl₁ : ∀ (a : A) (x : M₁), α₁ (a • x) = a • α₁ x)
    (hr₁ : ∀ (a : A) (x : M₁), α₁ (op a • x) = op a • α₁ x)
    (hl₂ : ∀ (a : A) (x : M₂), α₂ (a • x) = a • α₂ x)
    (hr₂ : ∀ (a : A) (x : M₂), α₂ (op a • x) = op a • α₂ x)
    (hl₃ : ∀ (a : A) (x : M₃), α₃ (a • x) = a • α₃ x)
    (hr₃ : ∀ (a : A) (x : M₃), α₃ (op a • x) = op a • α₃ x)
    (h₁₂ : α₂ ∘ₗ f = f' ∘ₗ α₁) (h₂₃ : α₃ ∘ₗ g = g' ∘ₗ α₂) (n : ℕ) :
    hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) α₁ hl₁ hr₁ (n + 1) ∘ₗ
        hochschildBimoduleCohomologyδ hS n =
      hochschildBimoduleCohomologyδ hS' n ∘ₗ
        hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) α₃ hl₃ hr₃ n := by
  -- The three cochain maps form a morphism of short complexes of cochain complexes, whose
  -- connecting maps are natural.
  let φ : hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg hfg ⟶
      hochschildBimoduleCochainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg' :=
    { τ₁ := hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) α₁ hl₁ hr₁
      τ₂ := hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) α₂ hl₂ hr₂
      τ₃ := hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) α₃ hl₃ hr₃
      comm₁₂ := hochschildBimoduleCochainComplexMap_comm _ _ hlf' hrf' hl₁ hr₁ hl₂ hr₂ hlf hrf
        h₁₂.symm
      comm₂₃ := hochschildBimoduleCochainComplexMap_comm _ _ hlg' hrg' hl₂ hr₂ hl₃ hr₃ hlg hrg
        h₂₃.symm }
  rw [hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) α₁ hl₁ hr₁ (n + 1),
    hochschildBimoduleCohomologyMap_def (NonUnitalAlgHom.id R A) α₃ hl₃ hr₃ n]
  exact congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hS' n (n + 1) rfl)

end LongExactSequence

end TauCeti

end
