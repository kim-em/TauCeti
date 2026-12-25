/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois representations with open kernel have finite ramification set

Let $`F` be a number field and $`G_F` its absolute Galois group. For a finite normal subextension
$`E` of $`F^{\mathrm{alg}} / F`, the inertia group at a prime above a place $`v` of $`F` unramified
in $`E` fixes $`E` pointwise ({name}`TauCeti.GaloisRep.inertiaGroup_le_fixingSubgroup`).

For an open subgroup $`U` of $`G_F` the inertia groups above all but finitely many places lie in
$`U` ({name}`TauCeti.GaloisRep.eventually_inertiaGroup_le_of_isOpen`). Applied to the kernel, a
continuous representation $`\rho` of $`G_F` whose kernel is open has finite ramification set
({forward}`TauCeti.ContinuousRep.finite_ramificationSet_of_isOpen_ker`). Open kernel is the right
hypothesis: finite image alone does not suffice, since over an indiscrete coefficient ring the
kernel of a character with finite image can be dense.

Conversely, the image of $`I_Q` in $`\operatorname{Gal}(E/F)` is the inertia group of the prime of
$`\mathcal{O} E` below $`Q` ({name}`TauCeti.GaloisRep.map_inertiaGroup_restrictNormalHom`). So when
the kernel of $`\rho` is exactly the fixing subgroup of $`E`, that is, when $`E` is the field cut
out by $`\rho`, $`\rho` is unramified at $`v` exactly when $`v` is unramified in $`E`, and the
ramification set of $`\rho` is the set of places ramified in $`E`
({forward}`TauCeti.ContinuousRep.ramificationSet_eq_ramifiedPrimes`).

## Main results

* {forward}`TauCeti.ContinuousRep.ramificationSet_subset_ramifiedPrimes`: if the kernel of $`\rho`
  contains the fixing subgroup of a finite normal $`E`, then $`\operatorname{Ram}(\rho)` lies in the
  set of places ramified in $`E`.
* {forward}`TauCeti.ContinuousRep.finite_ramificationSet_of_isOpen_ker`: the ramification set of a
  representation with open kernel is finite.
* {forward}`TauCeti.ContinuousRep.isUnramifiedAt_iff_notMem_ramifiedPrimes`,
  {forward}`TauCeti.ContinuousRep.ramificationSet_eq_ramifiedPrimes`: if the kernel of $`\rho` is
  the fixing subgroup of a finite normal $`E`, then $`\rho` is unramified at $`v` iff $`v` is
  unramified in $`E`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F] [NumberField F]
  {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}

/-- If the kernel of {lean}`ρ` contains the fixing subgroup of a finite normal subextension
{lean}`E` of $`F^{\mathrm{alg}} / F`, then {lean}`ρ` is unramified at every finite place of
{lean}`F` unramified in {lean}`E`. -/
theorem ramificationSet_subset_ramifiedPrimes (E : IntermediateField F (AlgebraicClosure F))
    [NumberField E] [Normal F E] (hE : E.fixingSubgroup ≤ ρ.toRepresentation.ker) :
    ρ.ramificationSet ⊆ (Chebotarev.ramifiedPrimes F E : Set (HeightOneSpectrum (𝓞 F))) := by
  intro v hv
  by_contra hvE
  rw [Finset.mem_coe] at hvE
  refine (mem_ramificationSet_iff.1 hv) (isUnramifiedAt_iff.2 fun Q hQ hQv σ hσ ↦ ?_)
  have := hQ.isPrime
  rw [← coe_toRepresentation, ← MonoidHom.mem_ker]
  exact hE (GaloisRep.inertiaGroup_le_fixingSubgroup E hQv hvE hσ)

/-- *A representation with open kernel has finite ramification set.* -/
theorem finite_ramificationSet_of_isOpen_ker
    (hρ : IsOpen (ρ.toRepresentation.ker : Set (Field.absoluteGaloisGroup F))) :
    ρ.ramificationSet.Finite :=
  (Filter.eventually_cofinite.1 (GaloisRep.eventually_inertiaGroup_le_of_isOpen hρ)).subset
    fun _ hv h ↦ mem_ramificationSet_iff.1 hv <| isUnramifiedAt_iff.2
      fun Q (hQ : Q.IsMaximal) hQv σ hσ ↦ by
        rw [← coe_toRepresentation, ← MonoidHom.mem_ker]
        exact h Q hQ.isPrime hQv hσ

/-- *Ramification of a representation and of its kernel field.* If the kernel of {lean}`ρ` is the
fixing subgroup of a finite normal subextension {lean}`E` of $`F^{\mathrm{alg}} / F`, then {lean}`ρ`
is unramified at a finite place {lean}`v` exactly when {lean}`v` is unramified in {lean}`E`. -/
theorem isUnramifiedAt_iff_notMem_ramifiedPrimes (E : IntermediateField F (AlgebraicClosure F))
    [NumberField E] [Normal F E] (hE : ρ.toRepresentation.ker = E.fixingSubgroup)
    (v : HeightOneSpectrum (𝓞 F)) :
    ρ.IsUnramifiedAt v ↔ v ∉ Chebotarev.ramifiedPrimes F E := by
  rw [← GaloisRep.forall_inertiaGroup_le_fixingSubgroup_iff E v, isUnramifiedAt_iff, ← hE]
  simp only [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, coe_toRepresentation]

/-- *The ramification set is that of the kernel field.* If the kernel of {lean}`ρ` is the fixing
subgroup of a finite normal subextension {lean}`E` of $`F^{\mathrm{alg}} / F`, then the ramification
set of {lean}`ρ` is the set of finite places of {lean}`F` ramified in {lean}`E`. -/
theorem ramificationSet_eq_ramifiedPrimes (E : IntermediateField F (AlgebraicClosure F))
    [NumberField E] [Normal F E] (hE : ρ.toRepresentation.ker = E.fixingSubgroup) :
    ρ.ramificationSet = (Chebotarev.ramifiedPrimes F E : Set (HeightOneSpectrum (𝓞 F))) := by
  ext v
  rw [mem_ramificationSet_iff, isUnramifiedAt_iff_notMem_ramifiedPrimes E hE, not_not,
    Finset.mem_coe]

end TauCeti.ContinuousRep
