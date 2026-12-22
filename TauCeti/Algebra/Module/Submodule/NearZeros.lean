/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.RingTheory.Perfect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Near-zero submodules and radical near-zero ideals

Let $`A` be a commutative ring, $`I` an ideal of $`A`, and $`\varphi = (\varphi_i)_i`, with
$`\varphi_i` a ring homomorphism from $`A` to $`B(i)`, a family of ring homomorphisms. For any
family of $`S`-submodules $`\kappa i` of an $`S`-module $`X`, the *near-zero submodule*
$`\operatorname{nearZeros}(I, \varphi, \kappa)` consists of those $`x : X` for which there exists
$`a \in I` such that $`x \in \kappa i` whenever $`\varphi i (1 - a)` is a unit. Geometrically,
$`\varphi i (1 - a)` being a unit means $`\operatorname{Spec}(B(i))` lands in the basic open
neighbourhood $`D(1 - a)` of $`V(I)` in $`\operatorname{Spec} A`. Closure under addition follows
from $`1 - (a + (1 - a) \cdot b) = (1 - a) \cdot (1 - b)`.

When $`\kappa i` is a family of radical ideals of a commutative semiring $`R`,
$`\operatorname{nearZeros}(I, \varphi, \kappa)` is again a radical ideal of $`R`; if $`R` is a
perfect ring of exponential characteristic $`p`, the quotient by this ideal is again perfect. By
right exactness of tensor products, the kernel of right tensoring with the quotient map lands inside
the near-zero submodule of the tensored kernels.

## Main definitions

* {forward}`Ideal.nearZeros`: the submodule of $`x` for which some $`a \in I` has $`x \in \kappa i`
  whenever $`\varphi i (1 - a)` is a unit.

## Main results

* {forward}`Ideal.mem_nearZeros`, {forward}`Ideal.nearZeros_mono`,
  {forward}`Ideal.iInf_le_nearZeros`, {forward}`Ideal.nearZeros_bot`,
  {forward}`Ideal.restrictScalars_nearZeros`: membership, monotonicity, infimum bound, value at
  $`\bot`, and scalar restriction for {forward (full := Ideal.nearZeros)}`nearZeros`.
* {forward}`Ideal.nearZeros_le_of_le_ker`: if $`I \le \ker(\varphi(i))`, then
  $`\operatorname{nearZeros}(I, \varphi, \kappa) \le \kappa(i)`.
* {forward}`Ideal.isRadical_nearZeros`: if every ideal $`\kappa i` is radical, then
  $`\operatorname{nearZeros}(I, \varphi, \kappa)` is radical.
* {forward}`Ideal.perfectRing_quotient_nearZeros`: the quotient of a perfect ring of exponential
  characteristic $`p` by $`\operatorname{nearZeros}(I, \varphi, \kappa)` is perfect when every
  $`\kappa i` is radical.
* {forward}`Ideal.ker_rTensor_mkQ_nearZeros_le`, {forward}`Ideal.ker_rTensor_mkₐ_nearZeros_le`:
  compatibility of near-zero kernels with right tensoring.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] (the
source's definition New.Variety.PadicTest.nearZeros,
{name (scope := "TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros")}`New.Variety.PadicTest.tiltNearZeros`,
{name (scope := "TauCeti.RingTheory.Perfectoid.PadicTest.NearZeros")}`New.Variety.PadicTest.perfectRing_quotient_tiltNearZeros`,
the source's lemma
[`New.Variety.PadicTest.mem_nearZeros_of_rTensor_eq_zero`][PeriodCoefficients-622]).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[PeriodCoefficients-622]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L622
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A] {ι : Sort*} {B : ι → Type*} [∀ i, Semiring (B i)]

section Basic

variable {S X : Type*} [Semiring S] [AddCommMonoid X] [Module S X]

/-- Given an ideal {lean}`I` of a commutative ring {lean}`A`, ring homomorphisms
{lean}`φ : ∀ i, A →+* B i`, and {lean}`S`-submodules $`\kappa i` of {lean}`X`, the _near-zero
submodule_ consists of all $`x : X` for which there exists $`a \in I` such that $`x \in \kappa i`
whenever $`\varphi i (1 - a)` is a unit. -/
def nearZeros (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) : Submodule S X where
  carrier := {x : X | ∃ a ∈ I, ∀ i, IsUnit (φ i (1 - a)) → x ∈ κ i}
  zero_mem' := ⟨0, I.zero_mem, fun i _ ↦ (κ i).zero_mem⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + (1 - a) * b, I.add_mem ha (I.mul_mem_left _ hb), fun i hi ↦ ?_⟩
    have h : 1 - (a + (1 - a) * b) = (1 - a) * (1 - b) := by ring
    rw [h, map_mul, ((Commute.all _ _).map (φ i)).isUnit_mul_iff] at hi
    exact (κ i).add_mem (hx i hi.left) (hy i hi.right)
  smul_mem' s x := fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, fun i hi ↦ (κ i).smul_mem s (hx i hi)⟩

@[simp]
theorem mem_nearZeros {I : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ : ι → Submodule S X} {x : X} :
    x ∈ nearZeros I φ κ ↔ ∃ a ∈ I, ∀ i, IsUnit (φ i (1 - a)) → x ∈ κ i :=
  Iff.rfl

/-- {name}`nearZeros` is monotone in both the ideal {lean}`I` and the submodule family {lean}`κ`. -/
theorem nearZeros_mono {I I' : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ κ' : ι → Submodule S X}
    (hI : I ≤ I') (hκ : ∀ i, κ i ≤ κ' i) : nearZeros I φ κ ≤ nearZeros I' φ κ' :=
  fun _ ⟨a, ha, hx⟩ ↦ ⟨a, hI ha, fun i hi ↦ hκ i (hx i hi)⟩

/-- Every element in the intersection of all $`\kappa i` lies in {lean}`nearZeros I φ κ`. -/
theorem iInf_le_nearZeros (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) :
    ⨅ i, κ i ≤ nearZeros I φ κ :=
  fun _ hx ↦ ⟨0, I.zero_mem, fun i _ ↦ iInf_le κ i hx⟩

/-- For the zero ideal $`\bot`, {lean}`nearZeros ⊥ φ κ` is the intersection {lean}`⨅ i, κ i`. -/
@[simp]
theorem nearZeros_bot (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) :
    nearZeros ⊥ φ κ = ⨅ i, κ i := by
  refine le_antisymm ?_ (iInf_le_nearZeros ⊥ φ κ)
  rintro x ⟨a, ha, hx⟩
  rw [Ideal.mem_bot] at ha
  subst ha
  rw [Submodule.mem_iInf]
  exact fun i ↦ hx i (by rw [sub_zero, map_one]; exact isUnit_one)

/-- If {lean}`φ i` vanishes on {lean}`I`, then {lean}`nearZeros I φ κ ≤ κ i`. -/
theorem nearZeros_le_of_le_ker {I : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ : ι → Submodule S X}
    {i : ι} (hi : I ≤ RingHom.ker (φ i)) : nearZeros I φ κ ≤ κ i := by
  rintro x ⟨a, ha, hx⟩
  have h1 : φ i (1 - a) = 1 := by
    have hadd : φ i (1 - a) + φ i a = φ i 1 := by rw [← map_add, sub_add_cancel]
    rwa [RingHom.mem_ker.mp (hi ha), add_zero, map_one] at hadd
  exact hx i (h1.symm ▸ isUnit_one)

/-- Restricting scalars commutes with {name}`nearZeros`. -/
@[simp]
theorem restrictScalars_nearZeros (R : Type*) [Semiring R] [Module R X] [SMul R S]
    [IsScalarTower R S X] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) :
    (nearZeros I φ κ).restrictScalars R = nearZeros I φ fun i ↦ (κ i).restrictScalars R := by
  ext x
  simp

end Basic

section Radical

/-- If every ideal $`\kappa i` is radical, then the near-zero ideal {lean}`nearZeros I φ κ` is
radical. -/
theorem isRadical_nearZeros {R : Type*} [CommSemiring R]
    (I : Ideal A) (φ : ∀ i : ι, A →+* B i) {κ : ι → Ideal R} (hκ : ∀ i, (κ i).IsRadical) :
    Ideal.IsRadical (nearZeros I φ κ) := by
  rintro x ⟨n, a, ha, hx⟩
  exact ⟨a, ha, fun i hi ↦ hκ i ⟨n, hx i hi⟩⟩

/-- If {lean}`R` is a perfect ring of exponential characteristic {lean}`p` and every ideal
$`\kappa i` is radical, then the quotient of {lean}`R` by {lean}`nearZeros I φ κ` is perfect. -/
theorem perfectRing_quotient_nearZeros {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [PerfectRing R p] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) {κ : ι → Ideal R}
    (hκ : ∀ i, (κ i).IsRadical) :
    PerfectRing (R ⧸ nearZeros I φ κ) p :=
  (isRadical_nearZeros I φ hκ).perfectRing_quotient p

end Radical

section TensorProduct

variable {k : Type*} [CommRing k]

/-- For {lean}`k`-linear maps {lean}`fun i ↦ (ψ i : N →ₗ[k] C i)` and a {lean}`k`-module {lean}`M`,
the kernel of {lean}`(nearZeros I φ (fun i ↦ LinearMap.ker (ψ i))).mkQ.rTensor M` lies in
{lean}`nearZeros I φ (fun i ↦ LinearMap.ker ((ψ i).rTensor M))`. -/
theorem ker_rTensor_mkQ_nearZeros_le {N M : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup M] [Module k M] {C : ι → Type*} [∀ i, AddCommMonoid (C i)]
    [∀ i, Module k (C i)] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, N →ₗ[k] C i) :
    LinearMap.ker ((nearZeros I φ fun i ↦ LinearMap.ker (ψ i)).mkQ.rTensor M) ≤
      nearZeros I φ fun i ↦ LinearMap.ker ((ψ i).rTensor M) := by
  rw [rTensor_mkQ]
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul y m =>
    obtain ⟨a, ha, hy⟩ := y.property
    refine ⟨a, ha, fun i hi ↦ ?_⟩
    simp [LinearMap.mem_ker, LinearMap.mem_ker.mp (hy i hi)]
  | add _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- Algebra-quotient form of {name}`ker_rTensor_mkQ_nearZeros_le`: for {lean}`k`-algebra
homomorphisms {lean}`fun i ↦ (ψ i : R →ₐ[k] C i)` and a {lean}`k`-module {lean}`M`, the kernel of
right tensoring the quotient map
{lean}`R →ₐ[k] R ⧸ nearZeros I φ (fun i ↦ RingHom.ker (ψ i).toRingHom)` with {lean}`M` lies in
{lean}`nearZeros I φ (fun i ↦ LinearMap.ker ((ψ i).toLinearMap.rTensor M))`. -/
theorem ker_rTensor_mkₐ_nearZeros_le {R M : Type*} [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra k (C i)] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, R →ₐ[k] C i) :
    LinearMap.ker ((Ideal.Quotient.mkₐ k
      (nearZeros I φ fun i ↦ RingHom.ker (ψ i).toRingHom)).toLinearMap.rTensor M) ≤
      nearZeros I φ fun i ↦ LinearMap.ker ((ψ i).toLinearMap.rTensor M) := by
  set J := nearZeros I φ fun i ↦ RingHom.ker (ψ i).toRingHom
  have hmk : (Ideal.Quotient.mkₐ k J).toLinearMap =
      (Submodule.Quotient.restrictScalarsEquiv k J).toLinearMap.comp
        (J.restrictScalars k).mkQ :=
    LinearMap.ext fun x ↦ by
      simp [Submodule.Quotient.restrictScalarsEquiv_mk]
  have hker_eq : LinearMap.ker
      ((Submodule.Quotient.restrictScalarsEquiv k J).toLinearMap.rTensor M) = ⊥ :=
    LinearEquiv.ker ((Submodule.Quotient.restrictScalarsEquiv k J).rTensor M)
  have hker : J.restrictScalars k = nearZeros I φ fun i ↦ LinearMap.ker (ψ i).toLinearMap := by
    rw [restrictScalars_nearZeros]
    refine congr_arg (nearZeros I φ) (funext fun i ↦ Submodule.ext fun x ↦ ?_)
    simp [LinearMap.mem_ker, RingHom.mem_ker]
  rw [hmk, LinearMap.rTensor_comp, LinearMap.ker_comp_of_ker_eq_bot _ hker_eq, hker]
  exact ker_rTensor_mkQ_nearZeros_le I φ fun i ↦ (ψ i).toLinearMap

end TensorProduct

end Ideal
