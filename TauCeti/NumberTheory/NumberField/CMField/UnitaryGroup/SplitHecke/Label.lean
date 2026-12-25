/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.Coset
import scripts.DocRoles

set_option doc.verso true

/-!
# Vectors with a label at a split place

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` the finite adelic unitary group
({name}`TauCeti.finiteAdelicUnitaryGroup`, applied to $`E` and an index type $`\iota` of size
$`n`), $`\rho` a representation of $`G_f` on an $`A`-module $`W`, and $`w` a split finite place
($`\operatorname{conj}(w) \ne w`), with ring of integers $`\mathcal{O}_w`, residue field $`k_w`
and the embedding
$`\iota_w : \operatorname{GL}_n(E_w) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`).

For $`\Xi : \operatorname{GL}_n(k_w) \to A`, a vector $`v` *has the label $`\Xi` at $`w`*
({forward}`Representation.HasSplitLabelAt` ρ w hw v Ξ) if $`\rho \circ \iota_w` fixes $`v` on the
kernel of the reduction $`\operatorname{GL}_n(\mathcal{O}_w) \to \operatorname{GL}_n(k_w)`, and the
vector

$`\sum_{x \in \operatorname{GL}_n(k_w)} \operatorname{conj}(\Xi(x)) \cdot \rho(\iota_w(\mathcal{l}(x))) v`

is nonzero, where $`\mathcal{l}(x) \in \operatorname{GL}_n(\mathcal{O}_w)` is a lift of $`x`. The
coefficients $`A` carry a {name}`Star`, standing for complex conjugation. For functions
$`f : G_f \to M` with $`G_f` acting by right translation (for instance the algebraic modular forms,
inside the coinduced representation), $`\rho(\iota_w(\mathcal{l}(x))) f` is the translate
$`g \mapsto f(g \cdot \iota_w(\mathcal{l}(x)))`. Given the fixing condition the sum does not depend
on the lift: the definition asks for one lift, and {forward}`Representation.hasSplitLabelAt_iff` and
{forward}`Representation.hasSplitLabelAt_iff_forall` read the condition off any lift.

## Main definitions

* {forward}`Representation.splitLabelSum` ρ w hw Ξ ℓ v: the sum above, for a map $`\mathcal{l}`
  choosing the lifts.
* {forward}`Representation.HasSplitLabelAt` ρ w hw v Ξ: $`v` has the label $`\Xi` at the split place
  $`w`.

## Main results

* {forward}`Representation.splitLabelSum_congr_lift`: for $`v` fixed by the kernel of reduction, the
  sum does not depend on the lift.
* {forward}`Representation.hasSplitLabelAt_iff`,
  {forward}`Representation.hasSplitLabelAt_iff_forall`: $`v` has the label $`\Xi` exactly when it is
  fixed by the kernel of reduction and the sum built with a given lift, respectively with every
  lift, is nonzero.
* {forward}`Representation.hasSplitLabelAt_iff_of_mem_splitSphericalVectors`: a vector spherical at
  $`w` has the label $`\Xi` exactly when
  $`\left(\sum_x \operatorname{conj}(\Xi(x))\right) \cdot v \ne 0`.
* {forward}`Representation.HasSplitLabelAt.ne_zero`, {forward}`Representation.HasSplitLabelAt.smul`,
  {forward}`Representation.HasSplitLabelAt.map`,
  {forward}`Representation.HasSplitLabelAt.apply_of_mem_supportedOn`: a vector with a label is
  nonzero, and labels pass to scalar multiples by non-zero-divisors, along injective intertwiners of
  $`\rho \circ \iota_w`, and to translates by elements trivial at $`\{w, \operatorname{conj}(w)\}`.

## References

The definition follows the source's definition New.HasLabel of \[ShortProof\], grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/GaloisRep/Main/Defs.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/GaloisRep/Main/Defs.lean),
there for the right regular representation on functions and with a lift chosen by
{name}`Function.surjInv`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix IsLocalRing
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {A W : Type*} [CommSemiring A] [Star A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (finiteAdelicUnitaryGroup E ι) W) (w : HeightOneSpectrum (𝓞 E))
  (hw : w.conjPlace ≠ w)

/-- The vector
$`\sum_{x \in \operatorname{GL}_n(k_w)} \operatorname{conj}(\Xi(x)) \cdot \rho(\iota_w(\mathcal{l}(x))) v`,
for a map $`\mathcal{l} : \operatorname{GL}_n(k_w) \to \operatorname{GL}_n(\mathcal{O}_w)` choosing
the lifts.
-/
def splitLabelSum (Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A)
    (ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E))
    (v : W) : W :=
  ∑ᶠ x, star (Ξ x) • ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
    (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) (ℓ x))) v

/-- A vector {lean}`v` *has the label {lean}`Ξ` at the split place {lean}`w`* if
$`\rho(\iota_w(k)) v = v` for every $`k` in the kernel of the reduction
$`\operatorname{GL}_n(\mathcal{O}_w) \to \operatorname{GL}_n(k_w)`, and for some lift
$`\mathcal{l} : \operatorname{GL}_n(k_w) \to \operatorname{GL}_n(\mathcal{O}_w)` the vector
$`\sum_{x \in \operatorname{GL}_n(k_w)} \operatorname{conj}(\Xi(x)) \cdot \rho(\iota_w(\mathcal{l}(x))) v`
({name}`Representation.splitLabelSum`) is nonzero. By {forward}`Representation.hasSplitLabelAt_iff`,
any lift may then be used. -/
def HasSplitLabelAt (v : W) (Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A) : Prop :=
  (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
    ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
  ∃ ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E),
    (∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) ∧ ρ.splitLabelSum w hw Ξ ℓ v ≠ 0

variable {ρ w hw} {v : W} {Ξ : GL ι (ResidueField (w.adicCompletionIntegers E)) → A}

/-- The defining formula of {name}`Representation.splitLabelSum`. -/
theorem splitLabelSum_def
    (ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)) :
    ρ.splitLabelSum w hw Ξ ℓ v = ∑ᶠ x, star (Ξ x) • ρ (ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        (ℓ x))) v := by
  rw [splitLabelSum]

/-- *The label sum does not depend on the lift.* If $`\rho \circ \iota_w` fixes {lean}`v` on the
kernel of reduction, any two lifts {lean}`ℓ`, {lean}`ℓ'` give the same sum. -/
theorem splitLabelSum_congr_lift
    (hinv : ∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
      ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v)
    {ℓ ℓ' : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x)
    (hℓ' : ∀ x, GeneralLinearGroup.map (residue _) (ℓ' x) = x) :
    ρ.splitLabelSum w hw Ξ ℓ v = ρ.splitLabelSum w hw Ξ ℓ' v := by
  refine finsum_congr fun x ↦ congrArg _ ?_
  refine apply_eq_apply_of_quotientGroup_mk_eq (ρ.comp ((ofSplitPlace E ι w hw).comp
    (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)))))
    (H := (GeneralLinearGroup.map (residue _)).ker)
    (fun k ↦ hinv k (MonoidHom.mem_ker.mp k.property)) ?_
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, hℓ, hℓ', inv_mul_cancel]

/-- {lean}`v` has the label {lean}`Ξ` at {lean}`w` exactly when $`\rho \circ \iota_w` fixes
{lean}`v` on the kernel of reduction and, for any given lift {lean}`ℓ`, the label sum built with
{lean}`ℓ` is nonzero. -/
theorem hasSplitLabelAt_iff
    {ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E)}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) :
    ρ.HasSplitLabelAt w hw v Ξ ↔
      (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
        ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
          (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
      ρ.splitLabelSum w hw Ξ ℓ v ≠ 0 := by
  refine ⟨fun ⟨hinv, ℓ', hℓ', h⟩ ↦ ⟨hinv, ?_⟩, fun ⟨hinv, h⟩ ↦ ⟨hinv, ℓ, hℓ, h⟩⟩
  rwa [splitLabelSum_congr_lift hinv hℓ hℓ']

/-- {lean}`v` has the label {lean}`Ξ` at {lean}`w` exactly when $`\rho \circ \iota_w` fixes
{lean}`v` on the kernel of reduction and the label sum built with every lift is nonzero. -/
theorem hasSplitLabelAt_iff_forall :
    ρ.HasSplitLabelAt w hw v Ξ ↔
      (∀ k : GL ι (w.adicCompletionIntegers E), GeneralLinearGroup.map (residue _) k = 1 →
        ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
          (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v) ∧
      ∀ ℓ : GL ι (ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletionIntegers E),
        (∀ x, GeneralLinearGroup.map (residue _) (ℓ x) = x) → ρ.splitLabelSum w hw Ξ ℓ v ≠ 0 := by
  have hℓ := Function.rightInverse_surjInv <| GeneralLinearGroup.map_surjective (n := ι)
    (residue (w.adicCompletionIntegers E)) residue_surjective
  exact ⟨fun h ↦ ⟨h.left, fun ℓ hℓ ↦ ((hasSplitLabelAt_iff hℓ).mp h).right⟩,
    fun ⟨hinv, h⟩ ↦ ⟨hinv, _, hℓ, h _ hℓ⟩⟩

/-- A vector with a label at {lean}`w` is fixed by $`\rho \circ \iota_w` on the kernel of reduction.
-/
theorem HasSplitLabelAt.apply_ofSplitPlace_eq (hv : ρ.HasSplitLabelAt w hw v Ξ)
    {k : GL ι (w.adicCompletionIntegers E)} (hk : GeneralLinearGroup.map (residue _) k = 1) :
    ρ (ofSplitPlace E ι w hw (GeneralLinearGroup.map
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k)) v = v :=
  hv.left k hk

/-- *Labels of spherical vectors.* A vector spherical at {lean}`w` has the label {lean}`Ξ` exactly
when
$`\left(\sum_{x \in \operatorname{GL}_n(k_w)} \operatorname{conj}(\Xi(x))\right) \cdot v \ne 0`. -/
theorem hasSplitLabelAt_iff_of_mem_splitSphericalVectors (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.HasSplitLabelAt w hw v Ξ ↔ (∑ᶠ x, star (Ξ x)) • v ≠ 0 := by
  have hfix (k : GL ι (w.adicCompletionIntegers E)) : ρ (ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) _) k)) v = v :=
    (mem_splitSphericalVectors_iff hw).mp hv _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).mpr ⟨k, rfl⟩)
  have hsurj := GeneralLinearGroup.map_surjective (n := ι) (residue (w.adicCompletionIntegers E))
    residue_surjective
  rw [hasSplitLabelAt_iff (Function.rightInverse_surjInv hsurj), splitLabelSum,
    finsum_smul' (Set.toFinite _)]
  simp only [hfix, implies_true, true_and]

/-- A vector with a label is nonzero. -/
theorem HasSplitLabelAt.ne_zero (hv : ρ.HasSplitLabelAt w hw v Ξ) : v ≠ 0 := by
  rintro rfl
  obtain ⟨-, ℓ, -, h⟩ := hv
  exact h (by simp [splitLabelSum])

/-- Pushing a vector with label {lean}`Ξ` along an injective linear map intertwining
$`\rho \circ \iota_w` and $`\rho' \circ \iota_w` gives a vector with label {lean}`Ξ`. -/
theorem HasSplitLabelAt.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hLinj : Function.Injective L) (hv : ρ.HasSplitLabelAt w hw v Ξ) :
    ρ'.HasSplitLabelAt w hw (L v) Ξ := by
  obtain ⟨hinv, ℓ, hℓ, h⟩ := hv
  refine ⟨fun k hk ↦ by rw [← hL, hinv k hk], ℓ, hℓ, ?_⟩
  have hsum : ρ'.splitLabelSum w hw Ξ ℓ (L v) = L (ρ.splitLabelSum w hw Ξ ℓ v) := by
    simp only [splitLabelSum, ← hL, ← map_smul]
    exact (map_finsum L (Set.toFinite _)).symm
  rw [hsum]
  exact (map_ne_zero_iff L hLinj).mpr h

/-- A scalar multiple $`c \cdot v`, with {lean}`c` not a zero divisor on {lean}`W`, of a vector with
label {lean}`Ξ` has label {lean}`Ξ`. -/
theorem HasSplitLabelAt.smul (hv : ρ.HasSplitLabelAt w hw v Ξ) {c : A} (hc : IsSMulRegular W c) :
    ρ.HasSplitLabelAt w hw (c • v) Ξ :=
  hv.map (c • LinearMap.id) (fun x y ↦ (map_smul (ρ _) c y).symm)
    fun _ _ h ↦ hc (by simpa using h)

/-- A translate $`\rho(g) v`, with {lean}`g` trivial at {lean}`w` and $`\operatorname{conj}(w)`, of
a vector with label {lean}`Ξ` has label {lean}`Ξ`. -/
theorem HasSplitLabelAt.apply_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hv : ρ.HasSplitLabelAt w hw v Ξ) : ρ.HasSplitLabelAt w hw (ρ g v) Ξ :=
  hv.map (ρ g) (apply_ofSplitPlace_comm hw hg) fun y z h ↦ by
    simpa using congrArg (ρ g⁻¹) h

end Representation
