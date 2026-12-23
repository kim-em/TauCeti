/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subfunctors are detected on residue fields

Let $`G` be an open subfunctor of a presheaf $`F` on the algebraic affine site
$`(\operatorname{CommAlgCat} R)^{\mathrm{op}}`. At a point with values in a field the ideal cutting
out $`G` is $`\bot` or $`\top`, so membership in $`G` is unchanged by restriction along maps of
fields. A point $`x \in F(A)` lies in $`G` iff its restrictions to all residue fields $`\kappa(p)`
of $`A` do, since an ideal of $`A` is the unit ideal iff it lies in no prime.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.primeResidueField`,
  {forward}`TauCeti.FunctorOfPoints.toPrimeResidueField`: the residue field $`\kappa(p)` of a prime
  $`p` of an $`R`-algebra $`A`, with the map $`A \longrightarrow \kappa(p)`.
* {forward}`TauCeti.FunctorOfPoints.mem_iff_eq_top_of_forall_map_mem_iff`: a point lies in an open
  subfunctor iff the ideal cutting it out there is the unit ideal.
* {forward}`TauCeti.FunctorOfPoints.IsOpenSubfunctor.map_mem_iff_of_field`: membership of a point
  with values in a field is unchanged by restriction along a map to a nonzero ring.
* {forward}`TauCeti.FunctorOfPoints.mem_iff_forall_map_toPrimeResidueField_mem`: membership in an
  open subfunctor is detected on residue fields.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F}

/-- The residue field $`\kappa(p)` of a prime {lean}`p` of an {lean}`R`-algebra {lean}`A`, as an
{lean}`R`-algebra. -/
noncomputable abbrev primeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    CommAlgCat.{u} R :=
  CommAlgCat.of R p.asIdeal.ResidueField

/-- The quotient map $`A \longrightarrow \kappa(p)` to the residue field of a prime {lean}`p` of
{lean}`A`. -/
noncomputable abbrev toPrimeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    A ⟶ primeResidueField p :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom R A p.asIdeal.ResidueField)

/-- Along the residue field $`\kappa(p)`, the condition $`\operatorname{map}(\varphi, I) = \top`
cutting out an open subfunctor says that {lean}`I` is not contained in {lean}`p`. -/
theorem map_toPrimeResidueField_eq_top_iff {A : CommAlgCat.{u} R} (I : Ideal A)
    (p : PrimeSpectrum A) :
    I.map ((toPrimeResidueField p).hom : A →+* p.asIdeal.ResidueField) = ⊤ ↔ ¬ I ≤ p.asIdeal :=
  Ideal.map_algebraMap_residueField_eq_top_iff I p.asIdeal

/-- If an ideal {lean}`I` cuts out {lean}`G` at a point {lean}`x`, then {lean}`x` lies in {lean}`G`
iff {lean}`I` is the unit ideal. -/
theorem mem_iff_eq_top_of_forall_map_mem_iff {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    {I : Ideal A} (hI : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤) :
    x ∈ G.obj _ ↔ I = ⊤ := by
  simpa using hI _ (𝟙 _)

/-- *Membership of field-valued points is invariant under field maps.* For an open subfunctor
{lean}`G`, a point {lean}`y` with values in a field {lean}`K` lies in {lean}`G` iff its restriction
along a map $`K \longrightarrow L` to a nonzero ring does. -/
theorem IsOpenSubfunctor.map_mem_iff_of_field (hG : IsOpenSubfunctor G) {K L : CommAlgCat.{u} R}
    (hK : IsField K) [Nontrivial L] (y : F.obj (op (op K))) (φ : K ⟶ L) :
    F.map φ.op.op y ∈ G.obj _ ↔ y ∈ G.obj _ := by
  let := hK.toField
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG K y
  rw [hI, mem_iff_eq_top_of_forall_map_mem_iff hI]
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · simp
  · exact iff_of_true (Ideal.map_top _) rfl

/-- *Points of an open subfunctor are detected on residue fields.* A point $`x \in F(A)` lies in an
open subfunctor {lean}`G` iff its restrictions to all residue fields $`\kappa(p)` of {lean}`A` do.
-/
theorem mem_iff_forall_map_toPrimeResidueField_mem (hG : IsOpenSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    x ∈ G.obj _ ↔ ∀ p : PrimeSpectrum A, F.map (toPrimeResidueField p).op.op x ∈ G.obj _ := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  simp only [hI, mem_iff_eq_top_of_forall_map_mem_iff hI]
  refine ⟨fun h p ↦ (map_toPrimeResidueField_eq_top_iff I p).2 fun hp ↦
    p.isPrime.ne_top (top_le_iff.1 (h ▸ hp)), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  exact (map_toPrimeResidueField_eq_top_iff I ⟨m, hm.isPrime⟩).1 (h ⟨m, hm.isPrime⟩) hIm

end TauCeti.FunctorOfPoints
