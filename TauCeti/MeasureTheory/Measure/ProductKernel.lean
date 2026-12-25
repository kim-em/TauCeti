/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
-- Public: `Measure.infinitePi` appears in the infinite-product statement.
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Basic
-- Non-public: `map_infinitePi_infinitePi_of_inj` is used inside the prefix-marginal and
-- block-selection proofs.
import Mathlib.Probability.Independence.InfinitePi
import scripts.DocRoles

set_option doc.verso true

/-!
# Product probability-measure kernels

This file provides the basic theory of products of probability measures, phrased directly over
Mathlib's {name (full := MeasureTheory.ProbabilityMeasure.pi)}`ProbabilityMeasure.pi` and
{name (full := MeasureTheory.Measure.infinitePi)}`Measure.infinitePi`: measurability of the product
kernel — finite and countable — and
{name (full := MeasureTheory.Measure.bind)}`Measure.bind`-evaluation of the mixture the finite
product induces.

Measurability:
* {forward (full := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi)}`measurable_probabilityMeasure_pi`
  — the product combinator
  {name (full := MeasureTheory.ProbabilityMeasure.pi)}`ProbabilityMeasure.pi`, a map
  $`\prod_i \operatorname{ProbabilityMeasure}(\alpha_i) \to \operatorname{ProbabilityMeasure}(\prod_i \alpha_i)`,
  is measurable.
* {forward (full := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure)}`measurable_probabilityMeasure_pi_toMeasure`
  — the measure-valued random product
  $`\omega \mapsto \operatorname{ProbabilityMeasure.pi}(i \mapsto \nu(i, \omega))`, taken as a
  measure, is measurable, for measurable coordinate kernels $`\nu i`.
* {forward (full := TauCeti.MeasureTheory.aemeasurable_probabilityMeasure_pi_toMeasure)}`aemeasurable_probabilityMeasure_pi_toMeasure`
  — the same map is {name}`AEMeasurable` from a.e.-measurable coordinate kernels
  ($`\forall i, \operatorname{AEMeasurable}(\nu(i), \mu)`).
* the constant-coordinate ($`(\_ : \iota) \mapsto \nu(\omega)`) specializations
  {forward (full := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure)}`measurable_probabilityMeasure_pi_const_toMeasure`
  and
  {forward (full := TauCeti.MeasureTheory.aemeasurable_probabilityMeasure_pi_const_toMeasure)}`aemeasurable_probabilityMeasure_pi_const_toMeasure`.
* {forward (full := TauCeti.MeasureTheory.iidBlockKernel)}`iidBlockKernel` — the Markov kernel
  sending a probability measure to its finite i.i.d. product law.
* {forward (full := TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure)}`measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure`
  — the *joint* kernel $`\omega \mapsto \delta_{\nu \omega} \otimes (\nu \omega)^{\otimes\iota}`,
  pairing the block kernel with a Dirac mass at the mixing measure. This is the joint-space input a
  conditional (joint-law) reading of the mixture identity needs, as opposed to the block kernel
  alone.
* {forward (full := TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const)}`measurable_dirac_prod_infinitePi_const`
  — the parameter-tagged product kernel $`t \mapsto \delta_t \otimes (P t)^{\otimes\iota}` over an
  *arbitrary* index type, for a measurable family $`P` of probability measures. Here the Dirac
  factor sits on the parameter rather than on the measure it selects, which is what a mixture
  retaining its parameter as a coordinate needs.
* {forward (full := TauCeti.MeasureTheory.measurable_infinitePi)}`measurable_infinitePi` — the
  product $`p \mapsto \bigotimes_i p(i)` over an *arbitrary* index type, of a dependent family of
  probability measures, is measurable in the measure argument;
  {forward (full := TauCeti.MeasureTheory.measurable_infinitePi_const)}`measurable_infinitePi_const`
  is the constant-power specialization $`p \mapsto p^{\otimes\iota}`. Mathlib supplies
  {name (full := MeasureTheory.Measure.infinitePi)}`Measure.infinitePi` and its projective-limit API
  but not this measurability, which is what a mixture of such products needs for
  {name (full := MeasureTheory.Measure.bind_apply)}`Measure.bind_apply` and the expected evaluation
  of the mixture as an integral.
* {forward (full := TauCeti.MeasureTheory.map_prefixProj_infinitePi)}`map_prefixProj_infinitePi` —
  the finite-prefix marginal of a countable product, its first $`n` coordinates being the
  corresponding finite product, with
  {forward (full := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const)}`map_prefixProj_infinitePi_const`
  the constant-family form. Mathlib's
  {name (full := MeasureTheory.Measure.infinitePi_map_restrict)}`Measure.infinitePi_map_restrict`
  gives the marginal indexed by a coerced {name}`Finset`; this is the {forward_lean}`Fin n`-prefix
  form that prefix-marginal arguments on $`\mathbb{N} \to \alpha` use.
* {forward (full := TauCeti.MeasureTheory.map_infinitePi_pair_block)}`map_infinitePi_pair_block` —
  an *arbitrary injective finite block* of coordinates read off a constant power, and tagged with an
  arbitrary $`t`: $`Q^{\otimes\iota'}` pushed along $`x \mapsto (t, x \circ k)` is
  $`\delta_t \otimes Q^{\otimes\iota}`. This generalizes the prefix marginal above from
  {name}`Fin.val` to any injective $`k`, and pairs it with the Dirac factor, which is the form a
  disintegration against a directing measure consumes.
* {forward (full := TauCeti.MeasureTheory.map_infinitePi_comp_injective)}`map_infinitePi_comp_injective`
  — reading the coordinates of $`Q^{\otimes\iota}` along an injective map and applying a measurable
  $`h` to each gives $`(\operatorname{map}(Q, h))^{\otimes\kappa}`, the form an equivariance
  argument for i.i.d. mixtures consumes.

Bind-evaluation of the mixture
$`\operatorname{bind}(\mu, \omega \mapsto \operatorname{ProbabilityMeasure.pi}(i \mapsto \nu(i, \omega)))`:
* {forward (full := TauCeti.MeasureTheory.bind_probabilityMeasure_pi_apply)}`bind_probabilityMeasure_pi_apply`
  — evaluation on a measurable set as the integral of the product kernel, from a.e.-measurable
  coordinate kernels.
* {forward (full := TauCeti.MeasureTheory.bind_probabilityMeasure_pi_pi)}`bind_probabilityMeasure_pi_pi`
  — evaluation on a measurable rectangle as the integral of the product of coordinate measures, with
  constant-coordinate forms
  {forward (full := TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_apply)}`bind_probabilityMeasure_pi_const_apply`
  and
  {forward (full := TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_pi)}`bind_probabilityMeasure_pi_const_pi`.
* {forward (full := TauCeti.MeasureTheory.map_prefixProj_bind_infinitePi_pi)}`map_prefixProj_bind_infinitePi_pi`
  — the same evaluation for the _countable_-product mixture
  $`\operatorname{bind}(\pi, P \mapsto P^{\otimes\mathbb{N}})`: its finite-prefix rectangle
  probabilities are the mixed moments $`\int^{-} \prod_i P(B(i)) \, d\pi(P)` of the evaluation maps.
  This pairs the prefix-marginal lemma above with bind-evaluation, and is what identifiability
  arguments for the mixing measure consume.

This file does not introduce a new product-kernel structure; the lemmas live directly over Mathlib's
{name (full := MeasureTheory.ProbabilityMeasure.pi)}`ProbabilityMeasure.pi`. It is motivated by the
product-kernel layer of
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) (MeasureKernels.lean
and the bind-evaluation lemma of DeFinetti/CommonEnding.lean, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)),
implemented using Mathlib's
{name (full := MeasureTheory.ProbabilityMeasure.pi)}`ProbabilityMeasure.pi`,
{name (full := MeasureTheory.Measure.bind_apply)}`Measure.bind_apply`, and Giry measurability API;
the combinator generalizes Mathlib's binary
{name (full := MeasureTheory.ProbabilityMeasure.measurable_fun_prod)}`ProbabilityMeasure.measurable_fun_prod`
to finite index types.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] {μ : Measure Ω}

/-- The finite product combinator {name}`ProbabilityMeasure.pi` is a measurable map
{lean}`(Π i, ProbabilityMeasure (α i)) → ProbabilityMeasure (Π i, α i)`. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi :
    Measurable (ProbabilityMeasure.pi : (∀ i, ProbabilityMeasure (α i)) → ProbabilityMeasure
      (∀ i, α i)) := by
  have hcore : Measurable fun p : ∀ i, ProbabilityMeasure (α i) ↦
      (ProbabilityMeasure.pi p).toMeasure := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.pi univ '' Set.pi univ fun i ↦ {s : Set (α i) | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨B, hB, rfl⟩
    have hBmeas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (mem_univ i)
    simp_rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_coe (hBmeas i)).comp (measurable_subtypeVal.comp (measurable_pi_apply i))
  exact hcore.subtype_mk

/-- A finite product of measurable probability-measure kernels is a measurable measure-valued map:
if each {lean}`(ν : ∀ i, Ω → ProbabilityMeasure (α i))` is measurable, then
{lean}`fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure` is measurable. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi_toMeasure
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, Measurable (ν i)) :
    Measurable fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure :=
  (measurable_subtypeVal.comp measurable_probabilityMeasure_pi).comp (Measurable.of_eval hν)

/-- A finite product of a.e.-measurable probability-measure kernels is an a.e.-measurable
measure-valued map: if each {lean}`(ν : ∀ i, Ω → ProbabilityMeasure (α i))` is {name}`AEMeasurable`,
then so is {lean}`fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure`. -/
@[fun_prop]
theorem aemeasurable_probabilityMeasure_pi_toMeasure
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ) :
    AEMeasurable (fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) μ :=
  (measurable_subtypeVal.comp measurable_probabilityMeasure_pi).comp_aemeasurable
    (AEMeasurable.of_eval hν)

/-- Constant-coordinate specialization of {name}`measurable_probabilityMeasure_pi_toMeasure`: the
random product $`\omega \mapsto (\nu \omega)^{\otimes\iota}` over a finite index type {lean}`ι` is
measurable. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi_const_toMeasure {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : Measurable ν) :
    Measurable fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure :=
  measurable_probabilityMeasure_pi_toMeasure (fun _ ↦ ν) (fun _ ↦ hν)

/-- Constant-coordinate specialization of {name}`aemeasurable_probabilityMeasure_pi_toMeasure`: the
random product $`\omega \mapsto (\nu \omega)^{\otimes\iota}` over a finite index type {lean}`ι` is
{name}`AEMeasurable` from an a.e.-measurable kernel {lean}`ν`. -/
@[fun_prop]
theorem aemeasurable_probabilityMeasure_pi_const_toMeasure {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ) :
    AEMeasurable (fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) μ :=
  aemeasurable_probabilityMeasure_pi_toMeasure (fun _ ↦ ν) (fun _ ↦ hν)

/-- The Markov kernel taking a probability measure $`P` to its i.i.d. product law
$`P^{\otimes\iota}` over a finite index type {lean}`ι`. -/
def iidBlockKernel {α : Type*} [MeasurableSpace α] (ι : Type*) [Fintype ι] :
    ProbabilityTheory.Kernel (ProbabilityMeasure α) (ι → α) where
  toFun P := (ProbabilityMeasure.pi fun _ : ι => P).toMeasure
  measurable' := measurable_probabilityMeasure_pi_const_toMeasure id measurable_id

/-- Evaluating the finite i.i.d. block kernel gives the product measure. -/
@[simp]
theorem iidBlockKernel_apply {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    iidBlockKernel ι P = (ProbabilityMeasure.pi fun _ : ι => P).toMeasure := by
  unfold iidBlockKernel
  rfl

instance instIsMarkovKernelIidBlockKernel {α : Type*} [MeasurableSpace α] :
    ProbabilityTheory.IsMarkovKernel (iidBlockKernel (α := α) ι) :=
  ⟨fun P => by rw [iidBlockKernel_apply]; infer_instance⟩

/-- *Joint-kernel measurability.* The random measure
$`\omega \mapsto \delta_{\nu \omega} \otimes (\nu \omega)^{\otimes\iota}` on
{lean}`ProbabilityMeasure α × (ι → α)` is measurable.

This is the joint-space companion of {name}`measurable_probabilityMeasure_pi_const_toMeasure`: where
that one gives the block kernel alone, this one pairs it with a Dirac mass at the mixing measure
itself, which is what a conditional (joint-law) reading of the de Finetti mixture identity has to
speak about. It supplies the {name}`Measure.bind_apply` and measure-extensionality inputs on the
joint space. No hypotheses beyond measurability of {lean}`ν`. -/
-- The product step is Mathlib's `ProbabilityMeasure.measurable_fun_prod`; all this adds is that
-- both components are measurable in `ω`. Applying it needs both presented as
-- `ProbabilityMeasure`-valued, hence the `subtype_mk` bundling of the Dirac side.
@[fun_prop]
theorem measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure {α : Type*}
    [MeasurableSpace α] (ν : Ω → ProbabilityMeasure α) (hν : Measurable ν) :
    Measurable fun ω ↦
      (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure := by
  have hdirac : Measurable fun ω ↦
      (⟨Measure.dirac (ν ω), inferInstance⟩ : ProbabilityMeasure (ProbabilityMeasure α)) :=
    (Measure.measurable_dirac.comp hν).subtype_mk
  have hpi : Measurable fun ω ↦ ProbabilityMeasure.pi fun _ : ι ↦ ν ω :=
    measurable_probabilityMeasure_pi.comp (Measurable.of_eval fun _ ↦ hν)
  exact ProbabilityMeasure.measurable_fun_prod.comp (hdirac.prodMk hpi)

/-- *Product measurability in the measure argument.* For an arbitrary index type and a dependent
family of measurable spaces, $`p \mapsto \bigotimes_i p(i)` is a measurable map
{lean}`(∀ i, ProbabilityMeasure (β i)) → Measure (∀ i, β i)`.

This is the arbitrary-index companion of {name}`measurable_probabilityMeasure_pi_toMeasure`, which
covers the finite case through {name}`ProbabilityMeasure.pi`. Mathlib supplies
{name}`Measure.infinitePi` and its projective-limit API but not this measurability, which is what a
mixture of such products needs for {name}`Measure.bind_apply` and for evaluating the mixture as an
integral — the shape the de Finetti mixture representation takes. -/
@[fun_prop]
theorem measurable_infinitePi {ι' : Type*} {β : ι' → Type*} [∀ i, MeasurableSpace (β i)] :
    Measurable fun p : ∀ i, ProbabilityMeasure (β i) ↦
      Measure.infinitePi fun i ↦ (p i : Measure (β i)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := measurableCylinders β) generateFrom_measurableCylinders.symm
    isSetRing_measurableCylinders.isSetSemiring.isPiSystem ?_
  intro t ht
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
  simp_rw [Measure.infinitePi_cylinder _ hS]
  simpa only [ProbabilityMeasure.toMeasure_pi, Function.comp_def] using
    (Measure.measurable_coe hS).comp
      (measurable_probabilityMeasure_pi_toMeasure
        (fun i : s ↦ fun p : ∀ j, ProbabilityMeasure (β j) ↦ p i.val)
        fun i ↦ measurable_pi_apply i.val)

/-- Constant-coordinate specialization of {name}`measurable_infinitePi`: the power
$`p \mapsto p^{\otimes\iota}` over an arbitrary index type $`\iota` is measurable. -/
@[fun_prop]
theorem measurable_infinitePi_const {α ι' : Type*} [MeasurableSpace α] :
    Measurable fun p : ProbabilityMeasure α ↦
      Measure.infinitePi (fun _ : ι' ↦ (p : Measure α)) :=
  measurable_infinitePi.comp (Measurable.of_eval fun _ ↦ measurable_id)

/-- The mixture $`\int P^{\otimes\iota} \, d\pi(P)` of the powers of $`P` indexed by an arbitrary
type {lean}`ι` has the same total mass as the mixing measure {lean}`π`, since every infinite product
of probability measures is itself a probability measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.bind_infinitePi_univ {α ι : Type*} [MeasurableSpace α]
    (π : Measure (ProbabilityMeasure α)) :
    (π.bind fun P => Measure.infinitePi fun _ : ι => (P : Measure α)) Set.univ = π Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ measurable_infinitePi_const.aemeasurable]
  simp

/-- *Parameter-tagged product kernel.* For a measurable family of probability measures
{lean}`P : T → ProbabilityMeasure α`, the random measure
$`t \mapsto \delta_t \otimes (P t)^{\otimes\iota}` on $`T \times (\iota \to \alpha)` is measurable,
over an arbitrary index type $`\iota`.

This is the arbitrary-power companion of
{name}`measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure`, with the Dirac factor sitting
on the _parameter_ rather than on the measure it selects. It is what a mixture that retains its
parameter as a coordinate needs for {name}`Measure.bind_apply`. -/
@[fun_prop]
theorem measurable_dirac_prod_infinitePi_const {T α ι' : Type*} [MeasurableSpace T]
    [MeasurableSpace α] (P : T → ProbabilityMeasure α) (hP : Measurable P) :
    Measurable fun t ↦
      (Measure.dirac t).prod (Measure.infinitePi fun _ : ι' ↦ (P t : Measure α)) := by
  have hdirac : Measurable fun t ↦ (⟨Measure.dirac t, inferInstance⟩ : ProbabilityMeasure T) :=
    Measure.measurable_dirac.subtype_mk
  have hpow : Measurable fun t ↦
      (⟨Measure.infinitePi fun _ : ι' ↦ (P t : Measure α), inferInstance⟩ :
        ProbabilityMeasure (ι' → α)) :=
    (measurable_infinitePi_const.comp hP).subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp (hdirac.prodMk hpow)

/-- *Finite-prefix marginal of a countable product.* Restricting $`\bigotimes_j p(j)` to its first
{lean}`n` coordinates gives the finite product $`\bigotimes_{i : \operatorname{Fin} n} p(i)`.

Mathlib's {name}`Measure.infinitePi_map_restrict` gives the marginal along a
{name}`Finset.restrict`, indexed by the coerced finite set; this is the {lean}`Fin n`-prefix form,
which is what prefix-marginal arguments on $`\mathbb{N} \to \alpha` use. Stated with the bare prefix
map rather than any particular prefix abbreviation, so it stays independent of downstream
conventions. -/
theorem map_prefixProj_infinitePi {α : Type*} [MeasurableSpace α] (p : ℕ → ProbabilityMeasure α)
    (n : ℕ) :
    (Measure.infinitePi fun j : ℕ ↦ (p j : Measure α)).map (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)
      = Measure.pi fun i : Fin n ↦ (p i : Measure α) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- Constant-coordinate specialization of {name}`map_prefixProj_infinitePi`: the first {lean}`n`
coordinates of $`p^{\otimes\mathbb{N}}` are distributed as $`p^{\otimes \operatorname{Fin} n}`. -/
theorem map_prefixProj_infinitePi_const {α : Type*} [MeasurableSpace α] (p : ProbabilityMeasure α)
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ (p : Measure α))).map (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)
      = Measure.pi (fun _ : Fin n ↦ (p : Measure α)) :=
  map_prefixProj_infinitePi (fun _ ↦ p) n

/-- *Selecting a block from an i.i.d. power, tagged.* Reading an injective block
$`k : \iota \to \iota'` of coordinates, with {lean}`ι` finite, off the power $`Q^{\otimes\iota'}`
and recording a tag {lean}`t` alongside the result gives $`\delta_t \otimes Q^{\otimes\iota}`;
injectivity is what makes the selected coordinates independent.

The tag is arbitrary and need not be {lean}`Q` itself: a mixture law carries the _parameter_
{lean}`t` while sampling from $`P(t)`, so the two differ there. Tagging with the law itself is the
instance {forward}`TauCeti.MeasureTheory.map_infinitePi_pair_block` with both the tag and the law
equal to {lean}`Q`.

This is {name}`map_prefixProj_infinitePi_const` for an arbitrary injective block rather than a
prefix, paired with a tag, which is the form a disintegration against a directing measure consumes.
-/
theorem map_infinitePi_pair_block {T α ι' : Type*} [MeasurableSpace T] [MeasurableSpace α] (t : T)
    (Q : ProbabilityMeasure α) {k : ι → ι'} (hk : Function.Injective k) :
    (Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
        (fun x : ι' → α ↦ (t, fun i : ι ↦ x (k i)))
      = (Measure.dirac t).prod (ProbabilityMeasure.pi fun _ : ι ↦ Q).toMeasure := by
  have hblk : Measurable fun x : ι' → α ↦ fun i : ι ↦ x (k i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  calc (Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
        (fun x : ι' → α ↦ (t, fun i : ι ↦ x (k i)))
      = ((Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
          fun x : ι' → α ↦ fun i : ι ↦ x (k i)).map (Prod.mk t) :=
        (Measure.map_map measurable_prodMk_left hblk).symm
    _ = (Measure.pi fun _ : ι ↦ (Q : Measure α)).map (Prod.mk t) := by
        rw [Measure.map_infinitePi_infinitePi_of_inj hk, Measure.infinitePi_eq_pi]
    _ = (Measure.dirac t).prod (ProbabilityMeasure.pi fun _ : ι ↦ Q).toMeasure := by
        rw [ProbabilityMeasure.toMeasure_pi, Measure.dirac_prod]

/-- *Reindexing and transforming the coordinates of an i.i.d. power.* Reading the coordinates of
$`Q^{\otimes\iota}` along an injective $`k : \kappa \to \iota` and applying a measurable {lean}`h`
to each of them gives the power $`(\operatorname{map}(Q, h))^{\otimes\kappa}`. -/
theorem map_infinitePi_comp_injective {ι κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : ProbabilityMeasure α) {k : κ → ι} (hk : Function.Injective k) {h : α → β}
    (hh : Measurable h) :
    (Measure.infinitePi fun _ : ι ↦ (Q : Measure α)).map (fun x i ↦ h (x (k i)))
      = Measure.infinitePi fun _ : κ ↦ (Q.map h : Measure β) := by
  have hr : Measurable fun (x : ι → α) (i : κ) ↦ x (k i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hc : Measurable fun (x : κ → α) (i : κ) ↦ h (x i) :=
    Measurable.of_eval fun i ↦ hh.comp (measurable_pi_apply i)
  refine (Measure.map_map hc hr).symm.trans ?_
  rw [Measure.map_infinitePi_infinitePi_of_inj hk, Measure.infinitePi_map_pi _ fun _ ↦ hh,
    ProbabilityMeasure.toMeasure_map]

/-- *Bind-evaluation.* Evaluating the mixture
{lean}`μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure` on a measurable set {lean}`s`
gives $`\int^{-} \ldots(s) \, d\mu(\omega)`, requiring only a.e.-measurability of each coordinate
kernel $`\nu i`. -/
theorem bind_probabilityMeasure_pi_apply
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ)
    {s : Set (∀ i, α i)} (hs : MeasurableSet s) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) s
      = ∫⁻ ω, (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure s ∂μ :=
  Measure.bind_apply hs (aemeasurable_probabilityMeasure_pi_toMeasure ν hν)

-- Not `@[simp]`: `simp` unfolds `(ProbabilityMeasure.pi …).toMeasure` via `toMeasure_pi`, so the
-- `.toMeasure`-shaped (`MixedIIDWith`-shaped) LHS here is not simp-normal and a `@[simp]`
-- tag never fires; this is an explicit `rw` lemma in the shape later de Finetti code rewrites with.
/-- *Bind-evaluation on a rectangle.* On a rectangle {lean}`Set.univ.pi B`, the mixture equals
{lean}`∫⁻ ω, ∏ i, (ν i ω) (B i) ∂μ`. -/
theorem bind_probabilityMeasure_pi_pi
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ)
    (B : ∀ i, Set (α i)) (hB : ∀ i, MeasurableSet (B i)) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) (Set.univ.pi B)
      = ∫⁻ ω, ∏ i, (ν i ω : Measure (α i)) (B i) ∂μ := by
  rw [bind_probabilityMeasure_pi_apply ν hν (MeasurableSet.univ_pi hB)]
  simp_rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]

/-- Constant-coordinate specialization of {name}`bind_probabilityMeasure_pi_apply`, over a finite
index type {lean}`ι`. -/
theorem bind_probabilityMeasure_pi_const_apply {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ)
    {s : Set (ι → α)} (hs : MeasurableSet s) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) s
      = ∫⁻ ω, (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure s ∂μ :=
  bind_probabilityMeasure_pi_apply (fun _ ↦ ν) (fun _ ↦ hν) hs

/-- Constant-coordinate specialization of {name}`bind_probabilityMeasure_pi_pi`, over a finite index
type {lean}`ι`: the finite-block mixture identity the de Finetti common ending consumes. -/
theorem bind_probabilityMeasure_pi_const_pi {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ)
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) (Set.univ.pi B)
      = ∫⁻ ω, ∏ i, (ν ω : Measure α) (B i) ∂μ :=
  bind_probabilityMeasure_pi_pi (fun _ ↦ ν) (fun _ ↦ hν) B hB

/-- The mixture's finite-dimensional rectangle probabilities are the mixed moments of the evaluation
maps: pushing $`\operatorname{bind}(\pi, P \mapsto P^{\otimes\mathbb{N}})` to its first {lean}`n`
coordinates and evaluating on a rectangle $`\prod_i B(i)` gives {lean}`∫⁻ P, ∏ i, P (B i) ∂π`. -/
theorem map_prefixProj_bind_infinitePi_pi {α : Type*} [MeasurableSpace α]
    (π : Measure (ProbabilityMeasure α)) {n : ℕ} (B : Fin n → Set α)
    (hB : ∀ i, MeasurableSet (B i)) :
    ((π.bind fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)).map
        (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)) (Set.univ.pi B)
      = ∫⁻ P, ∏ i, (P : Measure α) (B i) ∂π := by
  have hproj : Measurable (fun x : ℕ → α ↦ fun i : Fin n ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hmeas : AEMeasurable (fun P : ProbabilityMeasure α ↦
      (Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)).map
        fun x : ℕ → α ↦ fun i : Fin n ↦ x i) π :=
    ((Measure.measurable_map _ hproj).comp measurable_infinitePi_const).aemeasurable
  rw [Measure.map_bind measurable_infinitePi_const.aemeasurable hproj.aemeasurable,
    Measure.bind_apply (MeasurableSet.univ_pi hB) hmeas]
  refine lintegral_congr fun P ↦ ?_
  rw [map_prefixProj_infinitePi_const, Measure.pi_pi]

end MeasureTheory

end TauCeti
