/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# When the kernel of a linear map commutes with a base change

For an $`R`-linear map $`f \colon M \to N` and a module $`P`, Mathlib's
{name}`LinearMap.tensorKer` is the comparison map $`P \otimes_{R} \ker f \to \ker (P \otimes f)`.
It is an isomorphism when $`P` is flat ({name}`LinearMap.tensorKerEquiv`), but for
a general $`P` it need not be injective or surjective. This file
says exactly when it is each, in terms of the factorization
$`M \twoheadrightarrow \operatorname{range} f \hookrightarrow N` of $`f`:

* it is surjective exactly when $`P \otimes \operatorname{range} f \to P \otimes N` is injective;
* it is injective exactly when $`P \otimes \ker f \to P \otimes M` is injective.

Hence it is bijective for every $`P` as soon as the cokernel $`N / \operatorname{range} f` and the
image $`\operatorname{range} f` are flat. These criteria are the linear algebra behind the theorem
on cohomology and base change. For a complex $`K_1 \to K_2 \to K_3`, let
$`f \colon K_2 / \operatorname{range} d_1 \to K_3` be the map induced by the second differential.
Then $`\ker f` is the homology at $`K_2`, and by right exactness of the tensor product
$`\ker (P \otimes f)` is the homology of the complex tensored with $`P`
({forward}`LinearMap.map_ker_lTensor_liftQ`), so {forward_lean (ns := LinearMap.rTensor)}`tensorKer`
is the base change map on homology. In particular the tensored complex is exact at $`P \otimes K_2`
exactly when $`P \otimes f` is injective, which holds for every $`P` when the complex is exact at
$`K_2` and $`\operatorname{range} d_2` is a direct summand of $`K_3`.

## Main results

* {forward}`LinearMap.surjective_tensorKer_iff`: $`P \otimes \ker f \to \ker (P \otimes f)` is
  surjective if and only if $`P \otimes \operatorname{range} f \to P \otimes N` is injective.
* {forward}`LinearMap.surjective_tensorKer_of_flat`: it is surjective when
  $`N / \operatorname{range} f` is flat.
* {forward}`LinearMap.injective_tensorKer_iff`: it is injective if and only if
  $`P \otimes \ker f \to P \otimes M` is.
* {forward}`LinearMap.bijective_tensorKer_of_flat`: it is bijective when
  $`N / \operatorname{range} f` and $`\operatorname{range} f` are flat.
* {forward}`LinearMap.map_ker_lTensor_liftQ`: for a complex, the kernel of $`P \otimes f` is the
  homology of the tensored complex.
* {forward}`LinearMap.exact_lTensor_iff_injective_lTensor_liftQ`: for a complex
  $`K_1 \to K_2 \to K_3`, the tensored complex is exact in the middle exactly when
  $`P \otimes (K_2 / \operatorname{range} d_1) \to P \otimes K_3` is injective.
* {forward}`LinearMap.exact_lTensor_of_isComplemented_range`: a complex exact in the middle whose
  last image has a complement stays exact after tensoring with any module.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, the proof of Theorem III.12.11.
* D. Mumford, _Abelian Varieties_, Tata Institute, 1970, §5.
-/

public section

open TensorProduct

namespace LinearMap

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (P : Type*) [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- *Surjectivity of the base change map on kernels.* The comparison map
$`P \otimes_{R} \ker f \to \ker (P \otimes f)` is surjective if and only if tensoring the inclusion
of the image, $`P \otimes \operatorname{range} f \to P \otimes N`, is injective. In particular it is
surjective for every {lean}`P` when the cokernel {lean}`N ⧸ range f` is flat
({forward}`LinearMap.surjective_tensorKer_of_flat`). -/
theorem surjective_tensorKer_iff :
    Function.Surjective (f.tensorKer S P) ↔ Function.Injective ((range f).subtype.lTensor P) := by
  have hexact : Function.Exact ((ker f).subtype.lTensor P) (f.rangeRestrict.lTensor P) :=
    lTensor_exact P (exact_subtype_rangeRestrict f) f.surjective_rangeRestrict
  -- `P ⊗ f` is `P ⊗ range f → P ⊗ N` after the surjection `P ⊗ M → P ⊗ range f`.
  have hcomp (x : P ⊗[R] M) :
      (range f).subtype.lTensor P (f.rangeRestrict.lTensor P x) = f.lTensor P x := by
    rw [← comp_apply, ← lTensor_comp, subtype_comp_rangeRestrict]
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := lTensor_surjective P f.surjective_rangeRestrict y
    obtain ⟨z, hz⟩ := h ⟨x, by simpa [mem_ker, ← hcomp] using hy⟩
    have hzx : (ker f).subtype.lTensor P z = x := by
      rw [← tensorKer_coe S, hz]
    rw [← hzx]
    exact hexact.apply_apply_eq_zero z
  · have hx' : f.rangeRestrict.lTensor P x = 0 :=
      h (by rw [map_zero, hcomp]; simpa [mem_ker] using hx)
    obtain ⟨z, hz⟩ := (hexact x).mp hx'
    exact ⟨z, Subtype.ext (by rw [tensorKer_coe, hz])⟩

/-- *The base change map on kernels is surjective when the cokernel is flat.* If the cokernel
{lean}`N ⧸ range f` is flat, then the comparison map $`P \otimes_{R} \ker f \to \ker (P \otimes f)`
is surjective for every {lean}`P`, since $`P \otimes \operatorname{range} f \to P \otimes N` is then
injective. -/
theorem surjective_tensorKer_of_flat [Module.Flat R (N ⧸ range f)] :
    Function.Surjective (f.tensorKer S P) :=
  (surjective_tensorKer_iff S P f).mpr <| lTensor_injective_of_exact_of_flat _
    (range f).mkQ_surjective _ (range f).injective_subtype (exact_subtype_mkQ _) P

/-- *Injectivity of the base change map on kernels.* The comparison map
$`P \otimes_{R} \ker f \to \ker (P \otimes f)` is injective if and only if tensoring the inclusion
of the kernel, $`P \otimes \ker f \to P \otimes M`, is injective. -/
theorem injective_tensorKer_iff :
    Function.Injective (f.tensorKer S P) ↔ Function.Injective ((ker f).subtype.lTensor P) := by
  have h : (ker f).subtype.lTensor P = Subtype.val ∘ f.tensorKer S P := by
    ext x
    simp
  rw [h, Function.Injective.of_comp_iff Subtype.val_injective]

/-- *The base change map on kernels is bijective when the image and cokernel are flat.* If the
cokernel {lean}`N ⧸ range f` and the image {lean}`range f` of {lean}`f` are flat, then the
comparison map $`P \otimes_{R} \ker f \to \ker (P \otimes f)` is bijective for every {lean}`P`: the
first hypothesis makes $`P \otimes \operatorname{range} f \to P \otimes N` injective and the second
makes $`P \otimes \ker f \to P \otimes M` injective. -/
theorem bijective_tensorKer_of_flat [Module.Flat R (N ⧸ range f)] [Module.Flat R (range f)] :
    Function.Bijective (f.tensorKer S P) :=
  ⟨(injective_tensorKer_iff S P f).mpr <| lTensor_injective_of_exact_of_flat _
      f.surjective_rangeRestrict _ (ker f).injective_subtype (exact_subtype_rangeRestrict f) P,
    surjective_tensorKer_of_flat S P f⟩

section Homology

variable {K₁ K₂ K₃ : Type*} [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]
  [AddCommGroup K₃] [Module R K₃] {d₁ : K₁ →ₗ[R] K₂} {d₂ : K₂ →ₗ[R] K₃}

/-- The right exactness isomorphism
$`(P \otimes K_2) / \operatorname{range}(P \otimes d_1) \simeq P \otimes K_3` of an exact sequence
$`K_1 \to K_2 \to K_3 \to 0` sends the class of {lean}`y` to $`(P \otimes d_2) y`. -/
theorem lTensor.equiv_mk (hd : Function.Exact d₁ d₂) (hd₂ : Function.Surjective d₂)
    (y : P ⊗[R] K₂) : lTensor.equiv P hd hd₂ (Submodule.Quotient.mk y) = d₂.lTensor P y := by
  rw [lTensor.equiv, lTensor.linearEquiv_of_rightInverse, LinearEquiv.coe_mk, lTensor.toFun,
    Submodule.liftQ_apply]

/-- The right exactness isomorphism
$`(K_2 \otimes P) / \operatorname{range}(d_1 \otimes P) \simeq K_3 \otimes P` of an exact sequence
$`K_1 \to K_2 \to K_3 \to 0` sends the class of {lean}`y` to $`(d_2 \otimes P) y`. -/
theorem rTensor.equiv_mk (hd : Function.Exact d₁ d₂) (hd₂ : Function.Surjective d₂)
    (y : K₂ ⊗[R] P) : rTensor.equiv P hd hd₂ (Submodule.Quotient.mk y) = d₂.rTensor P y := by
  rw [rTensor.equiv, rTensor.linearEquiv_of_rightInverse, LinearEquiv.coe_mk, rTensor.toFun,
    Submodule.liftQ_apply]

/-- Tensoring a complex $`K_1 \to K_2 \to K_3` with {lean}`P` gives a complex. -/
theorem range_lTensor_le_ker_lTensor (h : range d₁ ≤ ker d₂) :
    range (d₁.lTensor P) ≤ ker (d₂.lTensor P) := by
  rw [range_le_ker_iff, ← lTensor_comp, range_le_ker_iff.mp h, lTensor_zero]

/-- *The kernel of $`P \otimes f` is the homology of the tensored complex.* For a complex
$`K_1 \to K_2 \to K_3` with differentials {lean}`d₁`, {lean}`d₂`, let
$`f \colon K_2 / \operatorname{range} d_1 \to K_3` be the map induced by {lean}`d₂`, whose kernel is
the homology at {lean}`K₂`. Under the right exactness isomorphism
$`(P \otimes K_2) / \operatorname{range}(P \otimes d_1) \simeq P \otimes (K_2 / \operatorname{range} d_1)`
({name (full := _root_.lTensor.equiv)}`lTensor.equiv`), the kernel of $`P \otimes f` corresponds
to the homology at $`P \otimes K_2` of the tensored complex, the kernel of the map
$`(P \otimes K_2) / \operatorname{range}(P \otimes d_1) \to P \otimes K_3` induced by
$`P \otimes d_2`. So {name}`LinearMap.tensorKer` for $`f` is the base change map on homology,
sending $`p \otimes [x]` to $`[p \otimes x]`. -/
theorem map_ker_lTensor_liftQ (h : range d₁ ≤ ker d₂) :
    (ker (((range d₁).liftQ d₂ h).lTensor P)).map
        (lTensor.equiv P (exact_map_mkQ_range d₁) (range d₁).mkQ_surjective).symm.toLinearMap =
      ker ((range (d₁.lTensor P)).liftQ (d₂.lTensor P) (range_lTensor_le_ker_lTensor P h)) := by
  set e := lTensor.equiv P (exact_map_mkQ_range d₁) (range d₁).mkQ_surjective
  have he : ((range d₁).liftQ d₂ h).lTensor P ∘ₗ e.toLinearMap =
      (range (d₁.lTensor P)).liftQ (d₂.lTensor P) (range_lTensor_le_ker_lTensor P h) := by
    ext p x
    simp [e, lTensor.equiv_mk]
  rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm, ← ker_comp, he]

/-- *Exactness after base change through the induced map on the cokernel.* For a complex
$`K_1 \to K_2 \to K_3` with differentials {lean}`d₁`, {lean}`d₂`, the tensored complex
$`P \otimes K_1 \to P \otimes K_2 \to P \otimes K_3` is exact at $`P \otimes K_2` if and only if the
map {lean}`K₂ ⧸ range d₁ → K₃` induced by {lean}`d₂` stays injective after tensoring with {lean}`P`.
Without the tensor product this is Mathlib's {name}`LinearMap.ker_eq_bot_range_liftQ_iff`. -/
theorem exact_lTensor_iff_injective_lTensor_liftQ (h : range d₁ ≤ ker d₂) :
    Function.Exact (d₁.lTensor P) (d₂.lTensor P) ↔
      Function.Injective (((range d₁).liftQ d₂ h).lTensor P) := by
  rw [exact_iff, ← ker_eq_bot_range_liftQ_iff (range_lTensor_le_ker_lTensor P h),
    ← map_ker_lTensor_liftQ P h, Submodule.map_eq_bot_iff, ker_eq_bot]

/-- *Split exact complexes stay exact after base change.* If $`K_1 \to K_2 \to K_3` is exact at
{lean}`K₂` and the image of {lean}`d₂` has a complement in {lean}`K₃`, then the complex tensored
with any module {lean}`P` is exact at $`P \otimes K_2`: the map {lean}`K₂ ⧸ range d₁ → K₃` induced
by {lean}`d₂` is then a split injection, which stays injective after tensoring
({name}`LinearMap.lTensor_injective_of_isComplemented`). -/
theorem exact_lTensor_of_isComplemented_range (hd : Function.Exact d₁ d₂)
    (hC : IsComplemented (range d₂)) : Function.Exact (d₁.lTensor P) (d₂.lTensor P) := by
  have h : range d₁ ≤ ker d₂ := (exact_iff.mp hd).ge
  refine (exact_lTensor_iff_injective_lTensor_liftQ P h).mpr <|
    lTensor_injective_of_isComplemented _ (injective_range_liftQ_of_exact hd) ?_
  rwa [Submodule.range_liftQ]

end Homology

end LinearMap
