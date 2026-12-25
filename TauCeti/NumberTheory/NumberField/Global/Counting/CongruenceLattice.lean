/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence lattice of a modulus

Let $`\mathfrak{m}` be a modulus of a number field $`K` with finite part $`\mathfrak{m}_0`, and let
$`I` be an invertible fractional ideal. Under the mixed embedding
$`K \to \mathbb{R}^r_1 \times \mathbb{C}^r_2`, the ideal $`I` becomes the full lattice
{name}`NumberField.mixedEmbedding.idealLattice` of $`K` and $`I`. The *congruence lattice*
{forward_lean (ns := TauCeti.GlobalNumberFields)}`congruenceLattice 𝔪 I` is the sublattice coming
from $`I \cdot \mathfrak{m}_0`: the elements of $`I` congruent to $`0` modulo
$`I \cdot \mathfrak{m}_0`.

Counting the elements of $`I` in a region that satisfy a congruence
$`x \equiv a \bmod I \cdot \mathfrak{m}_0` is counting the points of one coset of this sublattice,
which is itself a translate of a full lattice. The index computation below says that there are
exactly $`N \mathfrak{m}_0` such cosets, and the covolume grows by the factor $`N \mathfrak{m}_0`.
These are the lattice inputs to counting integral ideals in a ray class.

Only the finite part $`\mathfrak{m}_0` enters the lattice: the infinite part of $`\mathfrak{m}`
plays no role here, and the sign conditions at the real places in the infinite part
{name (full := TauCeti.GlobalNumberFields.Modulus.infinitePart)}`Modulus.infinitePart` of
$`\mathfrak{m}` are imposed by the region, not by the sublattice.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.congruenceLattice`: the lattice of $`I \cdot \mathfrak{m}_0`
  in the mixed space.

## Main results

* {forward}`TauCeti.GlobalNumberFields.mem_congruenceLattice_iff`: its points are the images of the
  elements of $`I \cdot \mathfrak{m}_0`.
* {forward}`TauCeti.GlobalNumberFields.coe_congruenceLattice_mk0_eq_image`: for an integral ideal
  $`\mathfrak{a}`, the same description over $`\mathfrak{a} \cdot \mathfrak{m}_0`.
* {forward}`TauCeti.GlobalNumberFields.congruenceLattice_le_idealLattice`: it is a sublattice of the
  ideal lattice of $`I`.
* {forward}`TauCeti.GlobalNumberFields.relIndex_congruenceLattice`: its index in the ideal lattice
  of $`I` is the absolute norm of $`\mathfrak{m}_0`.
* {forward}`TauCeti.GlobalNumberFields.covolume_congruenceLattice`: its covolume is
  $`N \mathfrak{m}_0` times the covolume of the ideal lattice of $`I`.
* {forward}`TauCeti.GlobalNumberFields.covolume_congruenceLattice_div_absNorm`: its covolume divided
  by $`N I` is $`N \mathfrak{m}_0 \cdot \sqrt{|}d_K| / 2^r_2`.
* {forward}`TauCeti.GlobalNumberFields.congruenceLattice_eq_of_finitePart_eq`: it depends only on
  the finite part of the modulus.
* {forward}`TauCeti.GlobalNumberFields.congruenceLattice_eq_idealLattice_of_finitePart_eq_top`: for
  a modulus with trivial finite part it is the ideal lattice itself;
  {forward (full := TauCeti.GlobalNumberFields.congruenceLattice_one)}`congruenceLattice_one` and
  {forward (full := TauCeti.GlobalNumberFields.congruenceLattice_narrowModulus)}`congruenceLattice_narrowModulus`
  are the cases of the trivial and the narrow modulus.

## References

* S. Lang, _Algebraic Number Theory_, Chapter VI, §3.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.
-/

public section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The *congruence lattice* of a modulus {lean}`𝔪` inside the ideal lattice of {lean}`I`: the image
in the mixed space of the fractional ideal $`I \cdot \mathfrak{m}_0`, whose elements are those of
{lean}`I` congruent to $`0` modulo $`I \cdot \mathfrak{m}_0`, where $`\mathfrak{m}_0` is the finite
part of {lean}`𝔪`. -/
noncomputable def congruenceLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedSpace K) :=
  idealLattice K
    (I * FractionalIdeal.mk0 K ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_zero⟩)

/-- The congruence lattice is the ideal lattice of $`I \cdot \mathfrak{m}_0`. -/
theorem congruenceLattice_def (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice 𝔪 I = idealLattice K (I * FractionalIdeal.mk0 K
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_zero⟩) :=
  (rfl)

/-- The congruence lattice is a discrete subgroup of the mixed space. -/
instance (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (congruenceLattice 𝔪 I) := by
  unfold congruenceLattice
  infer_instance

open scoped Classical in
/-- The congruence lattice is a full $`\mathbb{Z}`-lattice in the mixed space. -/
instance (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (congruenceLattice 𝔪 I) := by
  unfold congruenceLattice
  infer_instance

/-- The points of the congruence lattice are the images of the elements of
$`I \cdot \mathfrak{m}_0`. -/
@[simp]
theorem mem_congruenceLattice_iff {𝔪 : Modulus K} {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {x : mixedSpace K} :
    x ∈ congruenceLattice 𝔪 I ↔
      ∃ y ∈ (I : FractionalIdeal (𝓞 K)⁰ K) * 𝔪.finitePart, mixedEmbedding K y = x := by
  rw [congruenceLattice_def, mem_idealLattice]
  simp [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]

/-- The congruence lattice is a sublattice of the ideal lattice of {lean}`I`. -/
theorem congruenceLattice_le_idealLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice 𝔪 I ≤ idealLattice K I := fun x hx ↦ by
  obtain ⟨y, hy, rfl⟩ := mem_congruenceLattice_iff.mp hx
  exact (mem_idealLattice K I).mpr
    ⟨y, mul_le_of_le_one_right' FractionalIdeal.coeIdeal_le_one hy, rfl⟩

/-- *The index of the congruence lattice.* The congruence lattice of {lean}`𝔪` has index
$`N \mathfrak{m}_0` in the ideal lattice of {lean}`I`, so it has exactly $`N \mathfrak{m}_0` cosets
there, one for each residue class modulo $`I \cdot \mathfrak{m}_0`. -/
@[simp]
theorem relIndex_congruenceLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (congruenceLattice 𝔪 I).toAddSubgroup.relIndex (idealLattice K I).toAddSubgroup =
      Ideal.absNorm 𝔪.finitePart := by
  rw [congruenceLattice_def, relIndex_idealLattice_mul_mk0]

open scoped Classical in
/-- *The covolume of the congruence lattice* is $`N \mathfrak{m}_0` times the covolume of the ideal
lattice of {lean}`I`. -/
@[simp]
theorem covolume_congruenceLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (congruenceLattice 𝔪 I) =
      Ideal.absNorm 𝔪.finitePart * ZLattice.covolume (idealLattice K I) := by
  rw [congruenceLattice_def, covolume_idealLattice_mul_mk0]

open scoped Classical in
/-- *The covolume of the congruence lattice, per unit norm.* For an invertible fractional ideal
{lean}`I`, the covolume of the congruence lattice of {lean}`𝔪` at {lean}`I`, divided by $`N I`, is
$`N \mathfrak{m}_0 \cdot \sqrt{|}d_K| / 2^r_2`, where $`d_K` is the discriminant and $`r_2` the
number of complex places of {lean}`K`; in particular it does not depend on {lean}`I`. -/
theorem covolume_congruenceLattice_div_absNorm (𝔪 : Modulus K)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (congruenceLattice 𝔪 I) volume /
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Ideal.absNorm 𝔪.finitePart * √|(discr K : ℝ)| / 2 ^ nrComplexPlaces K := by
  simp only [covolume_congruenceLattice, covolume_idealLattice, inv_pow]
  field_simp

/-- The congruence lattice depends only on the finite part of the modulus. -/
theorem congruenceLattice_eq_of_finitePart_eq {𝔪 𝔫 : Modulus K}
    (h : 𝔪.finitePart = 𝔫.finitePart) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice 𝔪 I = congruenceLattice 𝔫 I := by
  ext x
  simp [mem_congruenceLattice_iff, h]

/-- For a modulus with trivial finite part the congruence lattice is the whole ideal lattice. -/
theorem congruenceLattice_eq_idealLattice_of_finitePart_eq_top {𝔪 : Modulus K}
    (h : 𝔪.finitePart = ⊤) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice 𝔪 I = idealLattice K I := by
  ext x
  simp [mem_congruenceLattice_iff, h]

/-- For the trivial modulus the congruence lattice is the whole ideal lattice. -/
@[simp]
theorem congruenceLattice_one (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice (Modulus.one K) I = idealLattice K I :=
  congruenceLattice_eq_idealLattice_of_finitePart_eq_top (Modulus.one_finitePart) I

/-- For the narrow modulus the congruence lattice is the whole ideal lattice. -/
@[simp]
theorem congruenceLattice_narrowModulus (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice (narrowModulus K) I = idealLattice K I :=
  congruenceLattice_eq_idealLattice_of_finitePart_eq_top (narrowModulus_finitePart) I

/-- *The congruence lattice of an integral ideal, upstairs.* For a nonzero integral ideal {lean}`𝔞`,
the congruence lattice of {lean}`𝔪` at $`\operatorname{mk0}(\mathfrak{a})` is the image under
{name}`mixedEmbedding` of the ideal $`\mathfrak{a} \cdot \mathfrak{m}_0` of {lean}`𝓞 K`. -/
@[simp]
theorem coe_congruenceLattice_mk0_eq_image (𝔪 : Modulus K) (𝔞 : (Ideal (𝓞 K))⁰) :
    (congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞) : Set (mixedSpace K)) =
      (fun y : 𝓞 K ↦ mixedEmbedding K (y : K)) ''
        ((𝔞 : Ideal (𝓞 K)) * 𝔪.finitePart : Ideal (𝓞 K)) := by
  ext x
  simp [mem_congruenceLattice_iff, FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.mem_coeIdeal]

end TauCeti.GlobalNumberFields
