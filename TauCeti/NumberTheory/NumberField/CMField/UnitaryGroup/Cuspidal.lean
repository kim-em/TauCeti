/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import Mathlib.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions on the finite adelic unitary group that are cuspidal at a split place

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` the finite adelic unitary group
({name}`TauCeti.finiteAdelicUnitaryGroup`), and $`w` a split finite place
($`\operatorname{conj}(w) \ne w`), with ring of integers $`\mathcal{O}_w`, residue field $`k_w` and
the embedding $`\iota_w : \operatorname{GL}_n(E_w) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`). For a set $`T` of coordinates, neither
empty nor everything, with coordinate projector $`p_T` (the diagonal matrix
$`\operatorname{diagonal}(\operatorname{indicator}_T(1))`), the matrices $`1 + p_T Z (1 - p_T)`
({name}`IsIdempotentElem.radicalHom`) form the unipotent radical $`N_T(k)` of the parabolic subgroup
of $`\operatorname{GL}_n(k)` stabilising the span of the coordinates in $`T`.

A function $`\varphi` on $`G_f` is *cuspidal at $`w`* ({forward}`TauCeti.IsCuspidalAt`) if for every
such $`T`, every $`t \in \operatorname{GL}_n(k_w)`, every map
$`\mathcal{l} : M_n(k_w) \to \operatorname{GL}_n(\mathcal{O}_w)` whose reduction modulo $`w` is
$`Z \mapsto (1 + p_T Z (1 - p_T)) t`, and every $`g \in G_f`,

$`\sum_{Z \in M_n(k_w)} \varphi(g \cdot \iota_w(\mathcal{l}(Z))) = 0`.

So every left translate of $`\varphi` has sum zero over every lifted coset $`N_T(k_w) t` read at
$`w`; the sum runs over all of $`M_n(k_w)`, which is finite and meets each element of $`N_T(k_w) t`
equally often. This is the local condition imposed at a split place on the test functions of the
comparison of traces: an invariant distribution supported on the elements whose characteristic
polynomial at $`w` has coprime factors vanishes on such test functions. The values may lie in any
additive commutative monoid.

## Main definitions

* {forward}`TauCeti.IsCuspidalAt`: $`\varphi` is cuspidal at the split place $`w`.

## Main results

* {forward}`TauCeti.isCuspidalAt_zero`, {forward}`TauCeti.IsCuspidalAt.add`,
  {forward}`TauCeti.IsCuspidalAt.sum`, {forward}`TauCeti.IsCuspidalAt.map`,
  {forward}`TauCeti.IsCuspidalAt.smul`, {forward}`TauCeti.IsCuspidalAt.neg`,
  {forward}`TauCeti.IsCuspidalAt.sub`: cuspidal functions are closed under sums, additive maps of
  the values, scalar multiples and differences.
* {forward}`TauCeti.IsCuspidalAt.comp_mul_left`: left translates of cuspidal functions are cuspidal.
* {forward}`TauCeti.IsCuspidalAt.convIndicator_mul`: if $`a \star 1_U` is cuspidal at $`w`, so is
  $`(b * a) \star 1_U` for every $`b` in the group algebra.
* {forward}`TauCeti.isCuspidalAt_of_forall_exists`: for a function invariant on the right under
  $`\iota_w(\ker(\operatorname{GL}_n(\mathcal{O}_w) \to \operatorname{GL}_n(k_w)))`, one lift
  $`\mathcal{l}` for each $`T`, $`t` and $`g` suffices.
* {forward}`TauCeti.IsCuspidalAt.finsum_radicalHom_mul_eq_zero`: for an entrywise lift $`s` of
  matrices from $`k_w` to $`\mathcal{O}_w` and every $`k \in \operatorname{GL}_n(\mathcal{O}_w)`,
  the right translates of a cuspidal function by $`\iota_w((1 + p_T s(Z) (1 - p_T)) k)` sum to zero
  over $`Z \in M_n(k_w)`.
* {forward}`TauCeti.isCuspidalAt_of_subsingleton`: for $`n \le 1` there is no admissible $`T`, and
  every function is cuspidal.

## References

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in _Représentations des groupes réductifs sur un corps local_, Hermann, 1984, for
  test functions cuspidal at a place in the simple trace formula.

The definition and the statements {forward}`TauCeti.IsCuspidalAt.finsum_radicalHom_mul_eq_zero` and
{forward}`TauCeti.IsCuspidalAt.convIndicator_mul` follow the source's definition of cuspidality, the
source's lemma on the vanishing of sums of translates and the source's corresponding lemma on
convolution with indicators of \[ShortProof\], grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Adelic/TraceFormula/TestFunction.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/TraceFormula/TestFunction.lean),
as do the source's coordinate projector and the naturality of the radical under
reduction (the source's naturality lemma for the radical).
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix Multiplicative IsLocalRing MonoidAlgebra

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} {M : Type*} [AddCommMonoid M]

/-- A function {lean}`φ` on the finite adelic unitary group $`G_f` is *cuspidal at the split place
{lean}`w`* if, for every set $`T` of coordinates that is neither empty nor everything, every
$`t \in \operatorname{GL}_n(k_w)` and every map
$`\mathcal{l} : M_n(k_w) \to \operatorname{GL}_n(\mathcal{O}_w)` whose reduction modulo {lean}`w` is
$`Z \mapsto (1 + p_T Z (1 - p_T)) t` (with
$`p_T = \operatorname{diagonal}(\operatorname{indicator}_T(1))` the coordinate projector), the sum
of $`\varphi(g \cdot \iota_w(\mathcal{l}(Z)))` over all $`Z \in M_n(k_w)` vanishes for every
$`g \in G_f`. Here $`\iota_w = \operatorname{ofSplitPlace}(E, \iota, w, hw)`, and $`M_n(k_w)` is
finite. -/
def IsCuspidalAt (hw : w.conjPlace ≠ w) (φ : finiteAdelicUnitaryGroup E ι → M) : Prop :=
  ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
    ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E)))
      (ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
        GL ι (w.adicCompletionIntegers E)),
      (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
        (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) →
      ∀ g, ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
        (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0

variable {hw : w.conjPlace ≠ w} {φ ψ : finiteAdelicUnitaryGroup E ι → M}

/-- Unfolding {name}`TauCeti.IsCuspidalAt`. -/
theorem isCuspidalAt_iff : IsCuspidalAt hw φ ↔
    ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E)))
        (ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
          GL ι (w.adicCompletionIntegers E)),
        (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
          (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) →
        ∀ g, ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
          (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0 :=
  Iff.rfl

/-! ### Closure properties -/

/-- The zero function is cuspidal. -/
@[simp]
theorem isCuspidalAt_zero : IsCuspidalAt hw (0 : finiteAdelicUnitaryGroup E ι → M) :=
  fun _ _ _ _ _ _ _ ↦ by simp

/-- The sum of two cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.add (hφ : IsCuspidalAt hw φ) (hψ : IsCuspidalAt hw ψ) :
    IsCuspidalAt hw (φ + ψ) := fun T hT hT' t ℓ hℓ g ↦ by
  simp only [Pi.add_apply]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), hφ T hT hT' t ℓ hℓ g,
    hψ T hT hT' t ℓ hℓ g, add_zero]

/-- A finite sum of cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.sum {α : Type*} {s : Finset α} {φ : α → finiteAdelicUnitaryGroup E ι → M}
    (hφ : ∀ a ∈ s, IsCuspidalAt hw (φ a)) : IsCuspidalAt hw (∑ a ∈ s, φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hφ a (s.mem_insert_self a)).add (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- Composing a cuspidal function with an additive map of the values gives a cuspidal function. -/
theorem IsCuspidalAt.map {N F : Type*} [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]
    (hφ : IsCuspidalAt hw φ) (f : F) : IsCuspidalAt hw (f ∘ φ) := fun T hT hT' t ℓ hℓ g ↦ by
  simp only [Function.comp_apply]
  rw [← map_finsum f (Set.toFinite _), hφ T hT hT' t ℓ hℓ g, map_zero]

/-- A scalar multiple of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.smul {R : Type*} [DistribSMul R M] (hφ : IsCuspidalAt hw φ) (c : R) :
    IsCuspidalAt hw (c • φ) :=
  hφ.map (DistribSMul.toAddMonoidHom M c)

/-- The negative of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.neg {M : Type*} [AddCommGroup M] {φ : finiteAdelicUnitaryGroup E ι → M}
    (hφ : IsCuspidalAt hw φ) : IsCuspidalAt hw (-φ) :=
  hφ.map (negAddMonoidHom : M →+ M)

/-- The difference of two cuspidal functions is cuspidal. -/
theorem IsCuspidalAt.sub {M : Type*} [AddCommGroup M] {φ ψ : finiteAdelicUnitaryGroup E ι → M}
    (hφ : IsCuspidalAt hw φ) (hψ : IsCuspidalAt hw ψ) : IsCuspidalAt hw (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- A left translate {lean}`fun x ↦ φ (g₀ * x)` of a cuspidal function is cuspidal. -/
theorem IsCuspidalAt.comp_mul_left (hφ : IsCuspidalAt hw φ) (g₀ : finiteAdelicUnitaryGroup E ι) :
    IsCuspidalAt hw fun x ↦ φ (g₀ * x) := fun T hT hT' t ℓ hℓ g ↦ by
  simpa only [mul_assoc] using hφ T hT hT' t ℓ hℓ (g₀ * g)

/-- If the test function $`a \star 1_U` of an element {lean}`a` of the group algebra is cuspidal at
{lean}`w`, so is $`(b * a) \star 1_U` for every {lean}`b`: it is a linear combination of left
translates of $`a \star 1_U`. -/
theorem IsCuspidalAt.convIndicator_mul {R : Type*} [Semiring R]
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    {hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι))}
    {a : R[finiteAdelicUnitaryGroup E ι]}
    (ha : IsCuspidalAt hw ⇑(convIndicator R U hU a).val) (b : R[finiteAdelicUnitaryGroup E ι]) :
    IsCuspidalAt hw ⇑(convIndicator R U hU (b * a)).val := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' =>
    simpa only [add_mul, map_add, Submodule.coe_add, FunLike.coe_add] using hb.add hb'
  | single g c =>
    -- `(c g * a) ⋆ 1_U` is `c` times the left translate `x ↦ (a ⋆ 1_U) (g⁻¹ * x)`.
    convert (ha.comp_mul_left g⁻¹).map (AddMonoidHom.mulLeft c) using 1
    exact funext (convIndicator_single_mul_apply g c a)

/-- For $`n \le 1` there is no set of coordinates that is neither empty nor everything, so every
function is cuspidal at {lean}`w`. -/
theorem isCuspidalAt_of_subsingleton [Subsingleton ι] (φ : finiteAdelicUnitaryGroup E ι → M) :
    IsCuspidalAt hw φ :=
  fun _ hT hT' ↦ absurd hT.eq_univ hT'

/-! ### Changing the lift -/

/-- *One lift suffices.* Let {lean}`φ` be invariant on the right under $`\iota_w(k)` for every $`k`
in the kernel of the reduction $`\operatorname{GL}_n(\mathcal{O}_w) \to \operatorname{GL}_n(k_w)`.
If for every admissible {lean}`T`, every $`t \in \operatorname{GL}_n(k_w)` and every {lean}`g` some
map {lean}`ℓ` lifting $`Z \mapsto (1 + p_T Z (1 - p_T)) t` has
$`\sum_Z \varphi(g \cdot \iota_w(\mathcal{l}(Z))) = 0`, then {lean}`φ` is cuspidal at {lean}`w`: the
sum does not depend on the lift. -/
theorem isCuspidalAt_of_forall_exists
    (hinv : ∀ (x : finiteAdelicUnitaryGroup E ι) (k : GL ι (w.adicCompletionIntegers E)),
      GeneralLinearGroup.map (residue _) k = 1 →
        φ (x * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
          (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k)) = φ x)
    (h : ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ (t : GL ι (ResidueField (w.adicCompletionIntegers E))) (g : finiteAdelicUnitaryGroup E ι),
        ∃ ℓ : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
            GL ι (w.adicCompletionIntegers E),
          (∀ Z, GeneralLinearGroup.map (residue _) (ℓ Z) =
            (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) ∧
          ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
            (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (ℓ Z))) = 0) :
    IsCuspidalAt hw φ := by
  intro T hT hT' t ℓ' hℓ' g
  obtain ⟨ℓ, hℓ, hsum⟩ := h T hT hT' t g
  refine (finsum_congr fun Z ↦ ?_).trans hsum
  -- `ℓ' Z = ℓ Z * k` with `k = (ℓ Z)⁻¹ * ℓ' Z` reducing to `1`.
  have hk : GeneralLinearGroup.map (residue _) ((ℓ Z)⁻¹ * ℓ' Z) = 1 := by
    rw [map_mul, map_inv, hℓ, hℓ', inv_mul_cancel]
  refine Eq.trans ?_ (hinv _ _ hk)
  rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]

/-! ### Sums over a fixed lift of the radical -/

/-- *Vanishing sums over the lifted radical.* Let {lean}`φ` be cuspidal at {lean}`w`, {lean}`T` a
set of coordinates that is neither empty nor everything, and $`s : M_n(k_w) \to M_n(\mathcal{O}_w)`
an entrywise lift of matrices. Then for every $`k \in \operatorname{GL}_n(\mathcal{O}_w)` and every
{lean}`g`, the values $`\varphi(g \cdot \iota_w((1 + p_T s(Z) (1 - p_T)) k))` sum to zero over
$`Z \in M_n(k_w)`. -/
theorem IsCuspidalAt.finsum_radicalHom_mul_eq_zero (hφ : IsCuspidalAt hw φ) {T : Set ι}
    (hT : T.Nonempty) (hT' : T ≠ Set.univ)
    {s : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
      Matrix ι ι (w.adicCompletionIntegers E)}
    (hs : ∀ Z, (s Z).map (residue _) = Z) (k : GL ι (w.adicCompletionIntegers E))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∑ᶠ Z, φ (g * finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype
        ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd (s Z)) * k))) = 0 := by
  refine hφ T hT hT' (GeneralLinearGroup.map (residue _) k) _ (fun Z ↦ ?_) g
  rw [map_mul, GeneralLinearGroup.map_radicalHom _ _ (isIdempotentElem_diagonal_indicator_one T)
    (by ext i j; by_cases hi : i ∈ T <;> simp [diagonal_apply, hi, apply_ite]), toAdd_ofAdd, hs]

end TauCeti
