/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Adelic Schwartz–Bruhat functions and their Fourier transform

Let $`K` be a number field with adeles $`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_f`. This file
defines the adelic Schwartz–Bruhat space $`S(\mathbb{A}_K)` as a space of functions and proves that
the adelic Fourier transform preserves it, acts factorwise and satisfies Fourier inversion.

$`S(\mathbb{A}_K)`
({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhat)}`adeleSchwartzBruhat`) is the
$`\mathbb{C}`-span of the pure tensors $`x \mapsto \varphi (x_{\infty}) 1_{a + L} (x_f)`
({forward (full := TauCeti.GlobalNumberFields.adeleTensor)}`adeleTensor`), with $`\varphi` a
Schwartz function on the mixed space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}` and $`a + L` a
coset of a compact open subgroup of $`\mathbb{A}_f`. As a set of functions this is the inductive
limit, over pairs $`L_2 \subseteq L_1` of compact open subgroups, of the Schwartz space of
$`K_{\infty}` tensored with the functions on $`L_1 / L_2`; it is also spanned by the tensors
$`\varphi \otimes g` with $`g \in C_c^{\infty}(\mathbb{A}_f)`
({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhat_eq_span)}`adeleSchwartzBruhat_eq_span`).
No topology is put on it here.

The transform is $`\mathcal{F} f (y) = \int \psi(-x y) f(x) \, d\mu_{\mathbb{A}}(x)`
({forward (full := TauCeti.GlobalNumberFields.adeleFourier)}`adeleFourier`), for the standard
character $`\psi = \psi_{\infty} \psi_f` of
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar` and the normalized Haar measure
$`\mu_{\mathbb{A}} = \mu_{\infty} \times \mu_f` of
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar`. Since $`\psi` and
$`\mu_{\mathbb{A}}` are products,
$`\mathcal{F} (\varphi \otimes g) = \mathcal{F}_{\infty} \varphi \otimes \mathcal{F}_f g`
({forward (full := TauCeti.GlobalNumberFields.adeleFourier_adeleTensor)}`adeleFourier_adeleTensor`),
and the results of the two factor files give:

* $`\mathcal{F}` maps $`S(\mathbb{A}_K)` to itself
  ({forward (full := TauCeti.GlobalNumberFields.adeleFourier_mem_adeleSchwartzBruhat)}`adeleFourier_mem_adeleSchwartzBruhat`,
  {forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier)}`adeleSchwartzBruhatFourier`),
  bijectively
  ({forward (full := TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier_bijective)}`adeleSchwartzBruhatFourier_bijective`);
* $`\mathcal{F} (\mathcal{F} f) (x) = |d_K| \cdot f (-x)` for $`f \in S(\mathbb{A}_K)`
  ({forward (full := TauCeti.GlobalNumberFields.adeleFourier_adeleFourier)}`adeleFourier_adeleFourier`).
  The infinite part $`\mu_{\infty}` is already self-dual and the finite part $`\mu_f` is
  $`|d_K|^{1/2}` times its self-dual measure, so for the self-dual measure
  $`|d_K|^{-1/2} \mu_{\mathbb{A}}` this is $`f(-x)`.

At the real place $`\psi` is $`x \mapsto \exp(-2\pi i x)`, so $`\psi` is Tate's standard character
$`x \mapsto \exp(2\pi i \Lambda(x))` with $`\Lambda(x) = -x \bmod 1` (Tate, §§2.2, 4.1), and Tate's
transform is $`\hat{f}(y) = \int f(x) \psi(x y) \, dx`. Hence $`\mathcal{F} f (y) = \hat{f} (-y)`;
equivalently, $`\mathcal{F}` is the transform $`\int f(x) \psi'(x y) \, dx` for the character
$`\psi' = \psi (-\cdot)`, which is $`\exp(2\pi i x)` at the real place.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adeleTensor`: the pure tensor $`\varphi \otimes g`.
* {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhat`: the adelic Schwartz–Bruhat space
  $`S(\mathbb{A}_K)`.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier`: the adelic Fourier transform.
* {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier`: the transform as a
  $`\mathbb{C}`-linear endomorphism of $`S(\mathbb{A}_K)`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.adeleTensor_mem_adeleSchwartzBruhat`,
  {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhat_eq_span`: tensors with test functions on
  $`\mathbb{A}_f` are Schwartz–Bruhat, and span $`S(\mathbb{A}_K)`.
* {forward}`TauCeti.GlobalNumberFields.mem_adeleSchwartzBruhat_iff`: the functions in
  $`S(\mathbb{A}_K)` are the finite sums of such tensors.
* {forward}`TauCeti.GlobalNumberFields.exists_mem_adeleSchwartzBruhat_nonneg_ne_zero_support_subset`:
  every neighborhood of $`0` supports a nonnegative test function not vanishing at $`0`.
* {forward}`TauCeti.GlobalNumberFields.integrable_of_mem_adeleSchwartzBruhat`: Schwartz–Bruhat
  functions are integrable.
* {forward}`TauCeti.GlobalNumberFields.continuous_of_mem_adeleSchwartzBruhat`: Schwartz–Bruhat
  functions are continuous.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_adeleTensor`: the transform acts factorwise.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_mem_adeleSchwartzBruhat`: it preserves
  $`S(\mathbb{A}_K)`.
* {forward}`TauCeti.GlobalNumberFields.adeleFourier_adeleFourier`: Fourier inversion on
  $`S(\mathbb{A}_K)`.
* {forward}`TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier_bijective`: the transform is a
  linear bijection of $`S(\mathbb{A}_K)`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§4.1–4.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
* D. Ramakrishnan and R. J. Valenza, _Fourier Analysis on Number Fields_, Graduate Texts in
  Mathematics 186, Springer, 1999, Chapter 5.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### Pure tensors and the Schwartz–Bruhat space -/

open scoped Classical in
variable (K) in
/-- The pure tensor $`\varphi \otimes g` of a Schwartz function {lean}`φ` on the mixed space and a
function {lean}`g` on the finite adeles: $`x \mapsto \varphi (x_{\infty}) g (x_f)`, with
$`x_{\infty}` read in the mixed space through
{name}`InfiniteAdeleRing.continuousAddEquivMixedSpace`. -/
def adeleTensor (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸f → ℂ) : 𝔸[K] → ℂ :=
  fun x ↦ φ (eMixed x.1) * g x.2

open scoped Classical in
@[simp]
theorem adeleTensor_apply (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸f → ℂ) (x : 𝔸[K]) :
    adeleTensor K φ g x = φ (eMixed x.1) * g x.2 :=
  (rfl)

open scoped Classical in
variable (K) in
/-- *The adelic Schwartz–Bruhat space* $`S(\mathbb{A}_K)`: the $`\mathbb{C}`-span of the pure
tensors $`x \mapsto \varphi (x_{\infty}) 1_{a + L} (x_f)`, where $`\varphi` is a Schwartz function
on the mixed space and $`a + L` is a coset of a compact open subgroup $`L` of the finite adeles. It
is the space of functions of the inductive limit, over pairs $`L_2 \subseteq L_1` of compact open
subgroups of $`\mathbb{A}_f`, of $`\mathcal{S}(K_{\infty})` tensored with the functions on
$`L_1 / L_2`; equivalently it is spanned by the tensors $`\varphi \otimes g` with $`g` locally
constant and compactly supported ({forward}`adeleSchwartzBruhat_eq_span`). -/
def adeleSchwartzBruhat : Submodule ℂ (𝔸[K] → ℂ) :=
  Submodule.span ℂ {f | ∃ (φ : 𝓢(mixedSpace K, ℂ)) (L : OpenAddSubgroup 𝔸f) (a : 𝔸f),
    IsCompact (L : Set 𝔸f) ∧ f = adeleTensor K φ fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)}

open scoped Classical in
variable (K) in
/-- $`S(\mathbb{A}_K)` is the $`\mathbb{C}`-span of the pure tensors $`\varphi \otimes 1_{a + L}`.
-/
theorem adeleSchwartzBruhat_def :
    adeleSchwartzBruhat K = Submodule.span ℂ {f | ∃ (φ : 𝓢(mixedSpace K, ℂ))
      (L : OpenAddSubgroup 𝔸f) (a : 𝔸f),
      IsCompact (L : Set 𝔸f) ∧ f = adeleTensor K φ fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)} :=
  (rfl)

open scoped Classical in
/-- The pure tensor of a Schwartz function and the indicator of a coset of a compact open
subgroup is Schwartz–Bruhat. -/
theorem adeleTensor_indicator_mem_adeleSchwartzBruhat (φ : 𝓢(mixedSpace K, ℂ))
    {L : OpenAddSubgroup 𝔸f} (hL : IsCompact (L : Set 𝔸f)) (a : 𝔸f) :
    adeleTensor K φ (fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)) ∈ adeleSchwartzBruhat K := by
  rw [adeleSchwartzBruhat_def]
  exact Submodule.subset_span ⟨φ, L, a, hL, rfl⟩

open scoped Classical in
/-- *Induction on $`S(\mathbb{A}_K)`.* A property of Schwartz–Bruhat functions holds for all of them
if it holds for the generators $`\varphi \otimes 1_{a + L}` and is stable under $`0`, sums and
scalar multiples. -/
@[elab_as_elim]
theorem adeleSchwartzBruhat_induction
    {motive : (f : 𝔸[K] → ℂ) → f ∈ adeleSchwartzBruhat K → Prop}
    (tensor : ∀ (φ : 𝓢(mixedSpace K, ℂ)) (L : OpenAddSubgroup 𝔸f) (a : 𝔸f)
      (hL : IsCompact (L : Set 𝔸f)),
      motive (adeleTensor K φ fun x ↦ (L : Set 𝔸f).indicator 1 (x - a))
        (adeleTensor_indicator_mem_adeleSchwartzBruhat φ hL a))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g (hf : f ∈ adeleSchwartzBruhat K) (hg : g ∈ adeleSchwartzBruhat K),
      motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : ℂ) f (hf : f ∈ adeleSchwartzBruhat K),
      motive f hf → motive (c • f) (Submodule.smul_mem _ c hf))
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) : motive f hf := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨φ, L, a, hL, rfl⟩ := hf
    exact tensor φ L a hL
  | zero => exact zero
  | add f g hf hg hFf hFg => exact add f g hf hg hFf hFg
  | smul c f hf hFf => exact smul c f hf hFf

open scoped Classical in
/-- *Pure tensors with a test function are Schwartz–Bruhat.* For {lean}`φ` Schwartz on the mixed
space and {lean}`g` locally constant and compactly supported on the finite adeles,
$`\varphi \otimes g \in S(\mathbb{A}_K)`: {lean}`g` is a finite combination of indicators of cosets
of one adelic ideal $`t \hat{O}`. -/
theorem adeleTensor_mem_adeleSchwartzBruhat (φ : 𝓢(mixedSpace K, ℂ)) {g : 𝔸f → ℂ}
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    adeleTensor K φ g ∈ adeleSchwartzBruhat K := by
  obtain ⟨t, s, hs⟩ := exists_eq_sum_indicator_finiteAdelicIdeal hg hgc
  let L : OpenAddSubgroup 𝔸f :=
    ⟨(finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup, isOpen_finiteAdelicIdeal _⟩
  have hL : IsCompact (L : Set 𝔸f) := Units.isCompact_finiteAdelicIdeal _
  have heq : adeleTensor K φ g = ∑ y ∈ s,
      g y • adeleTensor K φ (fun x ↦ (L : Set 𝔸f).indicator 1 (x - y)) := by
    ext x
    simp only [adeleTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hs x.2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : x.2 - y ∈ finiteAdelicIdeal (toFractionalIdeal t)
    · simp [Set.indicator_of_mem (s := (L : Set 𝔸f)) hy, Set.indicator_of_mem
        (s := (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸f)) hy, mul_comm]
    · simp [Set.indicator_of_notMem (s := (L : Set 𝔸f)) hy, Set.indicator_of_notMem
        (s := (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸f)) hy]
  rw [heq]
  exact Submodule.sum_mem _ fun y _ ↦
    Submodule.smul_mem _ _ (adeleTensor_indicator_mem_adeleSchwartzBruhat φ hL y)

open scoped Classical in
/-- *$`S(\mathbb{A}_K)` is spanned by the tensors with test functions*: the pure tensors
$`\varphi \otimes g` with $`\varphi` Schwartz on the mixed space and $`g` locally constant and
compactly supported on the finite adeles span the adelic Schwartz–Bruhat space. -/
theorem adeleSchwartzBruhat_eq_span :
    adeleSchwartzBruhat K = Submodule.span ℂ {f | ∃ (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸f → ℂ),
      IsLocallyConstant g ∧ HasCompactSupport g ∧ f = adeleTensor K φ g} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [adeleSchwartzBruhat_def, Submodule.span_le]
    rintro _ ⟨φ, L, a, hL, rfl⟩
    exact Submodule.subset_span ⟨φ, _, L.isLocallyConstant_indicator_sub a,
      hL.hasCompactSupport_indicator_sub 1 a, rfl⟩
  · rintro _ ⟨φ, g, hg, hgc, rfl⟩
    exact adeleTensor_mem_adeleSchwartzBruhat φ hg hgc

open scoped Classical in
/-- *Membership in $`S(\mathbb{A}_K)` by finite tensor expansions*: $`f \in S(\mathbb{A}_K)` exactly
when {lean}`f` is a finite sum $`\sum_j \varphi_j \otimes g_j` of tensors with test functions $`g_j`
on $`\mathbb{A}_f`. Scalar coefficients are absorbed into the Schwartz factors $`\varphi_j`. -/
theorem mem_adeleSchwartzBruhat_iff {f : 𝔸[K] → ℂ} :
    f ∈ adeleSchwartzBruhat K ↔ ∃ (n : ℕ) (φ : Fin n → 𝓢(mixedSpace K, ℂ)) (g : Fin n → 𝔸f → ℂ),
      (∀ j, IsLocallyConstant (g j)) ∧ (∀ j, HasCompactSupport (g j)) ∧
        f = ∑ j, adeleTensor K (φ j) (g j) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨n, c, t, rfl⟩ := Submodule.mem_span_set'.mp (adeleSchwartzBruhat_eq_span (K := K) ▸ hf)
    choose φ g hg hgc ht using fun j ↦ (t j).property
    refine ⟨n, fun j ↦ c j • φ j, g, hg, hgc, ?_⟩
    ext x
    simp [ht, mul_assoc]
  · rintro ⟨n, φ, g, hg, hgc, rfl⟩
    exact sum_mem fun j _ ↦ adeleTensor_mem_adeleSchwartzBruhat (φ j) (hg j) (hgc j)

/-! ### The adelic Fourier transform -/

variable (K) in
/-- *The Fourier transform on the adeles*, for the standard character $`\psi` of $`\mathbb{A}_K` and
the normalized Haar measure $`\mu_{\mathbb{A}} = \mu_{\infty} \times \mu_f` ({name}`adeleHaar`):
$`\mathcal{F} f (y) = \int \psi(-x y) f(x) \, d\mu_{\mathbb{A}}(x)`. It is
{name}`VectorFourier.fourierIntegral` for the multiplication pairing. Tate's standard character
(Tate, §§2.2, 4.1) is $`\psi` itself, so in terms of Tate's transform
$`\hat{f}(y) = \int f(x) \psi(x y) \, dx` this is $`\mathcal{F} f (y) = \hat{f} (-y)`. -/
def adeleFourier (f : 𝔸[K] → ℂ) : 𝔸[K] → ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (adeleHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f

/-- {name}`adeleFourier` is {name}`VectorFourier.fourierIntegral` for {name}`adeleAddChar`,
{name}`adeleHaar` and the multiplication pairing. -/
theorem adeleFourier_eq_fourierIntegral (f : 𝔸[K] → ℂ) :
    adeleFourier K f =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f :=
  (rfl)

theorem adeleFourier_apply (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleFourier K f y = ∫ x, adeleAddChar K (-(x * y)) • f x ∂adeleHaar K :=
  (rfl)

open scoped Classical in
/-- *The adelic transform acts factorwise*: the transform of $`\varphi \otimes g` is
$`\operatorname{mixedSchwartzFourier}(K, \varphi) \otimes \operatorname{finiteAdeleFourier}(K, g)`,
because $`\psi` and $`\mu_{\mathbb{A}}` are products of their infinite and finite parts. No
hypothesis on {lean}`g` is needed. -/
theorem adeleFourier_adeleTensor (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸f → ℂ) :
    adeleFourier K (adeleTensor K φ g) =
      adeleTensor K (mixedSchwartzFourier K φ) (finiteAdeleFourier K g) := by
  ext y
  have h (x : 𝔸[K]) : adeleAddChar K (-(x * y)) • adeleTensor K φ g x =
      (infiniteAdeleAddChar K (-(x.1 * y.1)) • φ (eMixed x.1)) *
        (finiteAdeleAddChar K (-(x.2 * y.2)) • g x.2) := by
    rw [adeleAddChar_apply, adeleTensor_apply, AdeleRing.fst_neg, AdeleRing.snd_neg,
      AdeleRing.fst_mul, AdeleRing.snd_mul]
    simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]
    ring
  rw [adeleFourier_apply, adeleTensor_apply,
    ← infiniteAdeleFourier_comp_continuousAddEquivMixedSpace, infiniteAdeleFourier_apply,
    finiteAdeleFourier_apply, adeleHaar_def]
  simp_rw [h]
  exact integral_prod_mul (μ := infiniteAdeleHaar K) (ν := finiteAdeleHaar K)
    (fun x ↦ infiniteAdeleAddChar K (-(x * y.1)) • φ (eMixed x))
    (fun x ↦ finiteAdeleAddChar K (-(x * y.2)) • g x)

open scoped Classical in
/-- Adelic Schwartz–Bruhat functions are integrable for the normalized Haar measure. -/
theorem integrable_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    Integrable f (adeleHaar K) := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a hL =>
    rw [adeleHaar_def]
    exact (integrable_comp_continuousAddEquivMixedSpace φ).mul_prod
      ((L.isLocallyConstant_indicator_sub a).continuous.integrable_of_hasCompactSupport
        (μ := finiteAdeleHaar K) (hL.hasCompactSupport_indicator_sub 1 a))
  | zero => exact integrable_zero _ _ _
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

open scoped Classical in
/-- Adelic Schwartz–Bruhat functions are continuous. -/
theorem continuous_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    Continuous f := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a _ =>
    exact (φ.continuous.comp ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).continuous.comp
      continuous_fst)).mul ((L.isLocallyConstant_indicator_sub a).continuous.comp continuous_snd)
  | zero => exact continuous_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- The adelic transform is additive on integrable functions. -/
theorem adeleFourier_add {f g : 𝔸[K] → ℂ} (hf : Integrable f (adeleHaar K))
    (hg : Integrable g (adeleHaar K)) :
    adeleFourier K (f + g) = adeleFourier K f + adeleFourier K g :=
  VectorFourier.fourierIntegral_add continuous_adeleAddChar continuous_mul hf hg

/-- The adelic transform is $`\mathbb{C}`-homogeneous. -/
theorem adeleFourier_smul (c : ℂ) (f : 𝔸[K] → ℂ) :
    adeleFourier K (c • f) = c • adeleFourier K f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The adelic transform of zero is zero. -/
@[simp]
theorem adeleFourier_zero : adeleFourier K 0 = 0 := by
  simpa using adeleFourier_smul (K := K) 0 0

open scoped Classical in
/-- *The adelic transform preserves $`S(\mathbb{A}_K)`.* On a generator $`\varphi \otimes 1_{a + L}`
it is $`\operatorname{mixedSchwartzFourier}(K, \varphi) \otimes \mathcal{F}_f(1_{a + L})`, and the
finite transform of a coset indicator is locally constant with compact support. -/
theorem adeleFourier_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    adeleFourier K f ∈ adeleSchwartzBruhat K := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a hL =>
    rw [adeleFourier_adeleTensor]
    exact adeleTensor_mem_adeleSchwartzBruhat _
      (isLocallyConstant_finiteAdeleFourier (hL.hasCompactSupport_indicator_sub 1 a))
      (hasCompactSupport_finiteAdeleFourier (L.isLocallyConstant_indicator_sub a)
        (hL.hasCompactSupport_indicator_sub 1 a))
  | zero => simp
  | add f g hf hg hFf hFg =>
    rw [adeleFourier_add (integrable_of_mem_adeleSchwartzBruhat hf)
      (integrable_of_mem_adeleSchwartzBruhat hg)]
    exact add_mem hFf hFg
  | smul c f _ hFf => rw [adeleFourier_smul]; exact Submodule.smul_mem _ c hFf

variable (K) in
/-- *The adelic Fourier transform on $`S(\mathbb{A}_K)`*, as a $`\mathbb{C}`-linear endomorphism. -/
def adeleSchwartzBruhatFourier : adeleSchwartzBruhat K →ₗ[ℂ] adeleSchwartzBruhat K where
  toFun f := ⟨adeleFourier K f, adeleFourier_mem_adeleSchwartzBruhat f.property⟩
  map_add' f g := Subtype.ext (adeleFourier_add (integrable_of_mem_adeleSchwartzBruhat f.property)
    (integrable_of_mem_adeleSchwartzBruhat g.property))
  map_smul' c f := Subtype.ext (adeleFourier_smul (K := K) c (f : 𝔸[K] → ℂ))

@[simp]
theorem coe_adeleSchwartzBruhatFourier (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatFourier K f : 𝔸[K] → ℂ) = adeleFourier K f := by
  simp [adeleSchwartzBruhatFourier]

open scoped Classical in
/-- *Fourier inversion on $`S(\mathbb{A}_K)`.* For an adelic Schwartz–Bruhat function {lean}`f`,
$`\mathcal{F} (\mathcal{F} f) (x) = |d_K| \cdot f (-x)`. The infinite part $`\mu_{\infty}` of the
normalized measure is self-dual ({name}`mixedSchwartzFourier_mixedSchwartzFourier`) and the finite
part contributes $`\mu_f(\mathfrak{D}^{-1} \hat{O}) = |d_K|`
({name}`finiteAdeleFourier_finiteAdeleFourier`). -/
theorem adeleFourier_adeleFourier {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    adeleFourier K (adeleFourier K f) x = |(discr K : ℝ)| • f (-x) := by
  induction hf using adeleSchwartzBruhat_induction generalizing x with
  | tensor φ L a hL =>
    rw [adeleFourier_adeleTensor, adeleFourier_adeleTensor, adeleTensor_apply,
      mixedSchwartzFourier_mixedSchwartzFourier, finiteAdeleFourier_finiteAdeleFourier
        (L.isLocallyConstant_indicator_sub a) (hL.hasCompactSupport_indicator_sub 1 a),
      adeleTensor_apply, ← map_neg, AdeleRing.fst_neg, AdeleRing.snd_neg,
      Complex.real_smul, Complex.real_smul]
    ring
  | zero => simp
  | add f g hf hg hFf hFg =>
    have hFf' := integrable_of_mem_adeleSchwartzBruhat (adeleFourier_mem_adeleSchwartzBruhat hf)
    have hFg' := integrable_of_mem_adeleSchwartzBruhat (adeleFourier_mem_adeleSchwartzBruhat hg)
    rw [adeleFourier_add (integrable_of_mem_adeleSchwartzBruhat hf)
        (integrable_of_mem_adeleSchwartzBruhat hg), adeleFourier_add hFf' hFg',
      Pi.add_apply, hFf, hFg, Pi.add_apply, smul_add]
  | smul c f _ hFf =>
    rw [adeleFourier_smul, adeleFourier_smul, Pi.smul_apply, hFf, Pi.smul_apply, smul_comm]

open scoped Classical in
/-- $`S(\mathbb{A}_K)` is stable under $`f \mapsto (x \mapsto f (-x))`: $`\varphi \otimes 1_{a + L}`
goes to $`\varphi (-\cdot) \otimes 1_{-a + L}`. -/
theorem comp_neg_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    (fun x ↦ f (-x)) ∈ adeleSchwartzBruhat K := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a hL =>
    convert adeleTensor_indicator_mem_adeleSchwartzBruhat
      (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ) hL (-a) using 1
    ext x
    have hL' : (-x.2 - a ∈ L) ↔ (x.2 - -a ∈ L) := by
      rw [show x.2 - -a = -(-x.2 - a) by abel]
      exact ⟨fun h ↦ neg_mem h, fun h ↦ by simpa only [neg_neg] using neg_mem h⟩
    simp only [adeleTensor_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.neg_apply, AdeleRing.fst_neg, AdeleRing.snd_neg, map_neg,
      Set.indicator_apply, SetLike.mem_coe, hL', Pi.one_apply]
  | zero => exact (adeleSchwartzBruhat K).zero_mem
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- *The adelic Fourier transform is a linear bijection of $`S(\mathbb{A}_K)`.* Its inverse is
$`f \mapsto |d_K|^{-1} \cdot \mathcal{F}(x \mapsto f(-x))`, by Fourier inversion. -/
theorem adeleSchwartzBruhatFourier_bijective : Bijective (adeleSchwartzBruhatFourier K) := by
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  refine ⟨fun f g hfg ↦ Subtype.ext (funext fun x ↦ ?_), fun g ↦ ?_⟩
  · have h := congrArg (fun h : adeleSchwartzBruhat K ↦ adeleFourier K h (-x)) hfg
    simp only [coe_adeleSchwartzBruhatFourier, adeleFourier_adeleFourier f.property,
      adeleFourier_adeleFourier g.property, neg_neg, Complex.real_smul] at h
    exact mul_left_cancel₀ hd h
  · have hg := comp_neg_mem_adeleSchwartzBruhat g.property
    refine ⟨⟨((|(discr K : ℝ)| : ℝ) : ℂ)⁻¹ • adeleFourier K (fun x ↦ (g : 𝔸[K] → ℂ) (-x)),
      Submodule.smul_mem _ _ (adeleFourier_mem_adeleSchwartzBruhat hg)⟩, Subtype.ext ?_⟩
    ext x
    simp only [coe_adeleSchwartzBruhatFourier, adeleFourier_smul, Pi.smul_apply,
      adeleFourier_adeleFourier hg, neg_neg, Complex.real_smul, smul_eq_mul]
    field_simp

/-- Every neighborhood of zero in the adeles supports a nonnegative Schwartz–Bruhat function
that is nonzero at zero. Take the tensor of an archimedean bump and the indicator of a finite
adelic ideal. -/
theorem exists_mem_adeleSchwartzBruhat_nonneg_ne_zero_support_subset {U : Set 𝔸[K]}
    (hU : U ∈ nhds 0) :
    ∃ k : 𝔸[K] → ℝ, (fun x ↦ (k x : ℂ)) ∈ adeleSchwartzBruhat K ∧
      0 ≤ k ∧ k 0 ≠ 0 ∧ support k ⊆ U := by
  classical
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hU
  let e := (eMixed).symm
  have hVm : e ⁻¹' V ∈ nhds (0 : mixedSpace K) := by
    have h0 : V ∈ nhds (e 0) := by rwa [map_zero]
    exact (map_continuous e).continuousAt.preimage_mem_nhds h0
  obtain ⟨u, huV, hu, hsm, hu01, hu0⟩ := exists_contDiff_tsupport_subset (n := ⊤) hVm
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero hW
  let I := toFractionalIdeal t
  let L : OpenAddSubgroup 𝔸f := ⟨(finiteAdelicIdeal I).toAddSubgroup, isOpen_finiteAdelicIdeal I⟩
  let φ : 𝓢(mixedSpace K, ℂ) :=
    (hu.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsm)
  let g : 𝔸[K] → ℝ := fun x ↦ u (eMixed x.1) * (L : Set 𝔸f).indicator 1 x.2
  have hg : (fun x ↦ (g x : ℂ)) ∈ adeleSchwartzBruhat K := by
    convert adeleTensor_indicator_mem_adeleSchwartzBruhat φ (L := L)
      (Units.isCompact_finiteAdelicIdeal I) 0 using 1
    ext x
    by_cases hx : x.2 ∈ (L : Set 𝔸f) <;>
      simp [g, φ, adeleTensor_apply, HasCompactSupport.toSchwartzMap_toFun, hx]
  refine ⟨g, hg, fun x ↦ mul_nonneg (hu01 (mem_range_self _)).1
    (indicator_nonneg (fun _ _ ↦ zero_le_one) _), ?_, ?_⟩
  · have hL₀ : (0 : 𝔸f) ∈ (L : Set 𝔸f) := L.zero_mem
    simpa only [g, Prod.fst_zero, Prod.snd_zero, map_zero, hu0, indicator_of_mem hL₀,
      Pi.one_apply, mul_one] using (one_ne_zero : (1 : ℝ) ≠ 0)
  · intro x hx
    simp only [mem_support, g] at hx
    apply hVW
    refine ⟨?_, ht ?_⟩
    · have h : e (eMixed x.1) ∈ V := huV (subset_tsupport _ (left_ne_zero_of_mul hx))
      simpa only [e, ContinuousAddEquiv.symm_apply_apply] using h
    · by_contra hn
      exact hx (by simp only [indicator_of_notMem (s := (L : Set 𝔸f)) hn, mul_zero])

end TauCeti.GlobalNumberFields
