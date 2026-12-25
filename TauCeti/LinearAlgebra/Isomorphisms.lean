/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Colon
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverses up to a scalar

If an element $`c` of a commutative ring kills the kernel of a linear map $`f : M \to N` and $`b`
kills its cokernel, then $`f` has an inverse up to $`b \cdot c`: the linear map
$`g : N \to M` ({forward}`LinearMap.scaledInverse`) with $`f \circ g = (b \cdot c) \cdot` and
$`g \circ f = (b \cdot c) \cdot`. It sends $`n` to $`c \cdot m` for every $`m` with
$`f m = b \cdot n` ({forward}`LinearMap.scaledInverse_eq`): such an $`m` exists because $`b` kills
the cokernel, and two choices differ by an element of the kernel, which $`c` kills. The map is built
from the first isomorphism theorem {name}`LinearMap.quotKerEquivRange`. It is a selected element of
the fibre of $`f` over $`(b \cdot c) \cdot n`, not the only one: over $`\mathbb{Z}`, the reduction
$`\mathbb{Z} / 25 \to \mathbb{Z} / 5` with $`b = c = 5` has scaled inverse zero, while the fibre
over zero has five elements.

If $`f = s \circ r` and $`c` also kills the kernel of $`s`, the scaled inverse is computed through
any preimage under $`s`: $`s(z) = n` implies $`r(g(n)) = (b \cdot c) \cdot z`
({forward}`LinearMap.apply_scaledInverse_of_comp_eq`). This is the form in which classes are
descended along a restriction map of cohomology with bounded kernel and cokernel (Castella–Hsieh,
§7.2) and then compared with a class in an intermediate cohomology group, with no injectivity
assumed of the restriction from that intermediate group.

Such bounds compose: if $`a` kills the kernel (or the cokernel) of $`f : M \to N` and $`b` kills
that of $`g : N \to P`, then $`a \cdot b` kills the kernel (or the cokernel) of $`g \circ f`
({forward}`LinearMap.mul_mem_annihilator_ker_comp`,
{forward}`LinearMap.mul_mem_annihilator_range_comp`).

A linear map with a linear map $`g` such that both composites are multiplication by the same unit
is bijective ({forward}`LinearMap.bijective_of_comp_eq_smul`).

The endomorphism of the range of $`\iota` induced through {name}`LinearMap.quotKerEquivRange` by an
endomorphism $`f` preserving $`\ker \iota` sends $`\iota x` to $`\iota(f(x))`
({forward}`LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict`).

The file also records the values of Mathlib's third isomorphism theorems
{name}`Submodule.quotientQuotientEquivQuotient` and
{name}`Submodule.quotientQuotientEquivQuotientSup` on representatives
({forward}`Submodule.quotientQuotientEquivQuotient_mk`,
{forward}`Submodule.quotientQuotientEquivQuotientSup_mk_mk`).

## References

* F. Castella and M.-L. Hsieh, _Heegner cycles and $`p`-adic $`L`-functions_, §7.2.
-/

public section

namespace LinearMap

variable {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

section ScaledInverse

variable (f : M →ₗ[A] N) {b c : A} (hker : c ∈ Module.annihilator A (ker f))
  (hcoker : b ∈ Module.annihilator A (N ⧸ range f))

/-- *The inverse of {lean}`f` up to $`b \cdot c`.* If {lean}`c` kills the kernel and {lean}`b` kills
the cokernel of $`f : M \to N`, this is the linear map $`N \to M` sending $`n` to $`c \cdot m` for
any $`m` with $`f m = b \cdot n` ({forward}`LinearMap.scaledInverse_eq`). Such an $`m` exists
because {lean}`b` kills the cokernel, and $`c \cdot m` does not depend on its choice because
{lean}`c` kills the kernel. It satisfies $`f \circ g = (b \cdot c) \cdot` and
$`g \circ f = (b \cdot c) \cdot`. -/
noncomputable def scaledInverse : N →ₗ[A] M :=
  (ker f).liftQ (c • LinearMap.id)
      (fun m hm ↦ mem_ker.mpr (Submodule.mem_annihilator.mp hker m hm)) ∘ₗ
    (f.quotKerEquivRange.symm : range f →ₗ[A] M ⧸ ker f) ∘ₗ
    (b • LinearMap.id).codRestrict _ (Submodule.mem_annihilator_quotient_iff.mp hcoker)

/-- *Characterization of {name}`LinearMap.scaledInverse`.* It sends {lean}`n` to $`c \cdot m` for
every {lean}`m` with {lean}`f m = b • n`. -/
theorem scaledInverse_eq {m : M} {n : N} (h : f m = b • n) :
    f.scaledInverse hker hcoker n = c • m := by
  rw [scaledInverse, comp_apply, comp_apply,
    show (b • LinearMap.id).codRestrict (range f) _ n = ⟨f m, mem_range_self f m⟩ from
      Subtype.ext (by simp [h])]
  simp

/-- $`f(g(n)) = (b \cdot c) \cdot n` for the inverse $`g` of {lean}`f` up to $`b \cdot c`. -/
@[simp]
theorem apply_scaledInverse_apply (n : N) :
    f (f.scaledInverse hker hcoker n) = (b * c) • n := by
  obtain ⟨m, hm⟩ := Submodule.mem_annihilator_quotient_iff.mp hcoker n
  rw [scaledInverse_eq f hker _ hm, map_smul, hm, smul_smul, mul_comm]

/-- $`g(f(m)) = (b \cdot c) \cdot m` for the inverse $`g` of {lean}`f` up to $`b \cdot c`. -/
@[simp]
theorem scaledInverse_apply_apply (m : M) :
    f.scaledInverse hker hcoker (f m) = (b * c) • m := by
  rw [scaledInverse_eq f hker hcoker (map_smul f b m), smul_smul, mul_comm]

/-- The inverse $`g` of {lean}`f` up to $`b \cdot c` satisfies $`f \circ g = (b \cdot c) \cdot`. -/
theorem comp_scaledInverse : f ∘ₗ f.scaledInverse hker hcoker = lsmul A N (b * c) :=
  ext fun n ↦ by simp

/-- The inverse $`g` of {lean}`f` up to $`b \cdot c` satisfies $`g \circ f = (b \cdot c) \cdot`. -/
theorem scaledInverse_comp : f.scaledInverse hker hcoker ∘ₗ f = lsmul A M (b * c) :=
  ext fun m ↦ by simp

/-- *The inverse up to a scalar through a factorization.* Let $`f = s \circ r` and suppose that
{lean}`c` kills the kernel of {lean}`s` as well. If {lean}`s z = n`, then {lean}`r` sends the image
of {lean}`n` under the inverse of {lean}`f` up to $`b \cdot c` to $`(b \cdot c) \cdot z`. No
injectivity of {lean}`s` is needed. -/
theorem apply_scaledInverse_of_comp_eq {r : M →ₗ[A] P} {s : P →ₗ[A] N} (hrs : s ∘ₗ r = f)
    (hs : c ∈ Module.annihilator A (ker s)) {n : N} {z : P} (hz : s z = n) :
    r (f.scaledInverse hker hcoker n) = (b * c) • z := by
  obtain ⟨m, hm⟩ := Submodule.mem_annihilator_quotient_iff.mp hcoker n
  -- `s (r m) = b • n = s (b • z)`, so `r m - b • z` lies in the kernel of `s`, which `c` kills.
  have hsr : s (r m) = f m := LinearMap.congr_fun hrs m
  have hmem : r m - b • z ∈ ker s := by simp [hsr, hm, hz]
  have hc : c • (r m - b • z) = 0 := Submodule.mem_annihilator.mp hs _ hmem
  rw [smul_sub, sub_eq_zero] at hc
  rw [scaledInverse_eq f hker _ hm, map_smul, hc, smul_smul, mul_comm]

end ScaledInverse

/-- A linear map {lean}`f` with a linear map {lean}`g` such that $`g \circ f = s \cdot` and
$`f \circ g = s \cdot` for a unit {lean}`s` is bijective: $`s^{-1} \cdot g` is its inverse. -/
theorem bijective_of_comp_eq_smul {f : M →ₗ[A] N} {g : N →ₗ[A] M} {s : A} (hs : IsUnit s)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id) :
    Function.Bijective f :=
  (LinearEquiv.ofLinearMap f (((hs.unit⁻¹ : Aˣ) : A) • g)
    (by rw [comp_smul, hfg, smul_smul, hs.val_inv_mul, one_smul])
    (by rw [smul_comp, hgf, smul_smul, hs.val_inv_mul, one_smul]) : M ≃ₗ[A] N).bijective

/-- If {lean}`a` kills the kernel of {lean}`f` and {lean}`b` kills the kernel of {lean}`g`, then
$`a \cdot b` kills the kernel of $`g \circ f`. -/
theorem mul_mem_annihilator_ker_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) {a b : A}
    (ha : a ∈ Module.annihilator A (ker f)) (hb : b ∈ Module.annihilator A (ker g)) :
    a * b ∈ Module.annihilator A (ker (g ∘ₗ f)) := by
  refine Submodule.mem_annihilator.mpr fun m hm ↦ ?_
  have hbm : b • m ∈ ker f := by simpa using Submodule.mem_annihilator.mp hb (f m) hm
  rw [mul_smul, Submodule.mem_annihilator.mp ha _ hbm]

/-- If {lean}`a` kills the cokernel of {lean}`f` and {lean}`b` kills the cokernel of {lean}`g`, then
$`a \cdot b` kills the cokernel of $`g \circ f`. -/
theorem mul_mem_annihilator_range_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) {a b : A}
    (ha : a ∈ Module.annihilator A (N ⧸ range f)) (hb : b ∈ Module.annihilator A (P ⧸ range g)) :
    a * b ∈ Module.annihilator A (P ⧸ range (g ∘ₗ f)) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at ha hb ⊢
  intro y _
  obtain ⟨n, hn⟩ := hb y trivial
  obtain ⟨m, hm⟩ := ha n trivial
  exact ⟨m, by rw [comp_apply, hm, map_smul, hn, mul_smul]⟩

/-- The endomorphism of the range of {lean}`ι` induced by an endomorphism {lean}`f` that preserves
{lean}`ker ι` sends {lean}`ι x` to {lean}`ι (f x)`. -/
@[simp]
theorem quotKerEquivRange_conj_mapQ_rangeRestrict (ι : M →ₗ[A] N) (f : Module.End A M)
    (hf : ι.ker ≤ ι.ker.comap f) (x : M) :
    ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker f hf) (ι.rangeRestrict x) =
      ι.rangeRestrict (f x) := by
  simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image, Subtype.ext_iff,
    LinearMap.quotKerEquivRange_apply_mk]

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The third isomorphism theorem $`(M / S) / (T / S) \simeq M / T` sends the class of $`x : M / S`
to its image under the quotient map $`M / S \to M / T`. -/
@[simp]
theorem quotientQuotientEquivQuotient_mk (S T : Submodule R M) (h : S ≤ T) (x : M ⧸ S) :
    quotientQuotientEquivQuotient S T h (Quotient.mk x) = mapQ S T LinearMap.id h x :=
  quotientQuotientEquivQuotientAux_mk S T h x

/-- The third isomorphism theorem $`(M / S) / (T / S) \simeq M / (S \sqcup T)` sends the class of
the class of {lean}`x` to the class of {lean}`x`. -/
@[simp]
theorem quotientQuotientEquivQuotientSup_mk_mk (S T : Submodule R M) (x : M) :
    quotientQuotientEquivQuotientSup S T (Quotient.mk (Quotient.mk x)) = Quotient.mk x := by
  rw [quotientQuotientEquivQuotientSup, LinearEquiv.trans_apply, quotEquivOfEq_mk]
  exact quotientQuotientEquivQuotientAux_mk_mk _ _ _ _

end Submodule
