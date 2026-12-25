/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BoundedPointLattices
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Witt
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely many representatives of the points under the lattice bounds

Let $`V = (J, x)` be a hermitian space with adelic frame over a CM field $`E` containing a primitive
fourth and a primitive seventh root of unity, $`W` a submodule of $`\mathbb{A}_f^n` over the finite
adeles containing the columns of a matrix $`B` with a left inverse, and $`a, b \in \mathbb{A}_f`
units. Say that a finite unitary point $`g` _satisfies the bounds_ if
$`a (\Lambda_1 \cap W) \subseteq \Lambda_g \cap W` and
$`b (\Lambda_g \cap W) \subseteq \Lambda_1 \cap W`, where $`\Lambda_g` is the point lattice of $`g`.
Let $`T` be a set of finite places stable under conjugation, with $`a` and $`b` having integral
inverses away from $`T`.

Then there is a finite set $`S` of points supported on $`T` such that for every $`g` satisfying the
bounds, some point $`r` fixing the columns of $`B` has $`r g \in S K_0`. The proof takes one point
for each of the finitely many lattices $`\Lambda_g \cap W`
({name (full := TauCeti.FramedHermitianSpace.finite_image_finiteLattice_inf)}`finite_image_finiteLattice_inf`)
and keeps its cut along $`T`, which has the same intersection with $`W`
({name (full := TauCeti.FramedHermitianSpace.finiteLattice_cut_inf_eq)}`finiteLattice_cut_inf_eq`).
Since the columns of $`B` lie in $`W`, points with the same intersection with $`W` have the same
preimage under $`B`, so they are carried to one another, up to $`K_0`, by a point fixing $`B`
({name (full := TauCeti.FramedHermitianSpace.exists_mul_eq_and_finiteLattice_mul_eq)}`exists_mul_eq_and_finiteLattice_mul_eq`).

## Main results

* {forward}`TauCeti.FramedHermitianSpace.exists_finite_mul_mem_mul_integralAdelicUnitaryGroup`:
  finitely many points supported on $`T` represent, up to points fixing $`B` and $`K_0`, all points
  satisfying the bounds.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/Weil/Periods/LatticeBounds.lean][LatticeBounds], declaration
[`New.Grading.exists_finite_representatives`][LatticeBounds-195]. Here $`W` is any submodule
containing the columns of a matrix with a left inverse, in place of the complement $`X^\perp` of
a graded space, the bounds are given by arbitrary units $`a`, $`b` in place of
$`(\operatorname{star} q)^k`, $`q^k`, and $`r` is a point fixing $`B` in place of a point of the
finite Bessel subgroup. The bounds are assumed of $`g` itself rather than of some point of its
orbit under that subgroup, and the gradedness of the lattices is not used.

[LatticeBounds]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/LatticeBounds.lean
[LatticeBounds-195]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/LatticeBounds.lean#L195
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
open NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- *Finitely many representatives of the points under the bounds.* Let {lean}`E` contain a
primitive fourth and a primitive seventh root of unity, {lean}`B` have a left inverse {lean}`M` over
$`\mathbb{A}^f` and columns in {lean}`W`, {lean}`T` be a set of finite places stable under
conjugation, and $`a, b` be units of $`\mathbb{A}^f` with $`c a = e_{T^c}` and $`c' b = e_{T^c}` for
some integral $`c, c'`. Then there is a finite set $`S` of points supported on {lean}`T` such that
for every $`g` with $`a (\Lambda_1 \cap W) \subseteq \Lambda_g \cap W` and
$`b (\Lambda_g \cap W) \subseteq \Lambda_1 \cap W`, some point $`r`, read in rational coordinates as
$`x_f r x_f^{-1}`, fixes the columns of {lean}`B` and has $`r g \in S K_0`. -/
theorem exists_finite_mul_mem_mul_integralAdelicUnitaryGroup {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Submodule 𝔸ᶠ[E] (ι → 𝔸ᶠ[E])} {B : Matrix ι κ 𝔸ᶠ[E]}
    {M : Matrix κ ι 𝔸ᶠ[E]} (hMB : M * B = 1) (hBW : ∀ c, B *ᵥ c ∈ W)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : conjPlace ⁻¹' T = T) {a b : 𝔸ᶠ[E]}
    (ha : IsUnit a) (hb : IsUnit b)
    (ha' : ∃ c ∈ integralAdeles (𝓞 E) E, c * a = indicatorOne Tᶜ)
    (hb' : ∃ c ∈ integralAdeles (𝓞 E) E, c * b = indicatorOne Tᶜ) :
    ∃ S : Set (finiteAdelicUnitaryGroup E ι), S.Finite ∧
      S ⊆ finiteAdelicUnitaryGroup.supportedOn E ι T ∧
      ∀ g : finiteAdelicUnitaryGroup E ι,
        a • (V.finiteLattice 1 ⊓ W.restrictScalars _) ≤ V.finiteLattice g ⊓ W.restrictScalars _ →
        b • (V.finiteLattice g ⊓ W.restrictScalars _) ≤ V.finiteLattice 1 ⊓ W.restrictScalars _ →
        ∃ r : finiteAdelicUnitaryGroup E ι,
          (↑(V.frame.2 * r * V.frame.2⁻¹) : Matrix ι ι 𝔸ᶠ[E]) * B = B ∧
            r * g ∈ S * (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι)) := by
  -- Take one point for each of the finitely many `Λ_g ∩ W`, and keep its cut along `T`.
  set f := fun g : finiteAdelicUnitaryGroup E ι ↦ V.finiteLattice g ⊓ W.restrictScalars _
  set D := {g : finiteAdelicUnitaryGroup E ι |
    a • (V.finiteLattice 1 ⊓ W.restrictScalars _) ≤ V.finiteLattice g ⊓ W.restrictScalars _ ∧
      b • (V.finiteLattice g ⊓ W.restrictScalars _) ≤ V.finiteLattice 1 ⊓ W.restrictScalars _}
  obtain ⟨R, hRD, hR, hRf⟩ : ∃ R ⊆ D, R.Finite ∧ f '' D ⊆ f '' R :=
    Set.exists_subset_image_finite_and.1
      ⟨f '' D, subset_rfl, V.finite_image_finiteLattice_inf W ha hb, subset_rfl⟩
  refine ⟨finiteAdelicUnitaryGroup.cut E ι T hT '' R, hR.image _,
    Set.image_subset_iff.2 fun _ _ ↦ finiteAdelicUnitaryGroup.cut_mem_supportedOn hT _,
    fun g hlow hup ↦ ?_⟩
  obtain ⟨t, ht, hfg⟩ := hRf ⟨g, ⟨hlow, hup⟩, rfl⟩
  set t' := finiteAdelicUnitaryGroup.cut E ι T hT t
  -- The cut `t'` has the same intersection with `W` as `g`.
  have hcut : f t' = f g :=
    (V.finiteLattice_cut_inf_eq hT W ha' hb' (hRD ht).1 (hRD ht).2).trans hfg
  -- The columns of `B` lie in `W`, so `Λ_g` and `Λ_{t'}` have the same preimage under `B`, and
  -- `Λ_{r g} = Λ_{t'}` for some `r` fixing `B`.
  have hcomap : (V.finiteLattice g).comap (B.mulVecLin.restrictScalars _) =
      (V.finiteLattice t').comap (B.mulVecLin.restrictScalars _) := by
    ext c
    simpa [f, hBW c] using SetLike.ext_iff.1 hcut.symm (B *ᵥ c)
  obtain ⟨r, hrB, hr⟩ := V.exists_mul_eq_and_finiteLattice_mul_eq h₄ h₇ hMB hcomap
  refine ⟨r, hrB, ?_⟩
  rw [← mul_inv_cancel_left t' (r * g)]
  exact Set.mul_mem_mul ⟨t, ht, rfl⟩ ((V.finiteLattice_eq_iff _ _).1 hr.symm)

end TauCeti.FramedHermitianSpace
