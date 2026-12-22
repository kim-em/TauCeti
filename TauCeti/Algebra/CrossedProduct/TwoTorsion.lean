/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.BrauerTorsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`2`-torsion of the Brauer group as $`H^2(G_K, \mathbb{F}_2)`

Let $`K` be a field in which $`2` is invertible. This file identifies the $`2`-torsion subgroup
$`\operatorname{Br}(K)[2]` of the Brauer group with continuous cohomology of the absolute Galois
group with trivial $`\mathbb{F}_2` coefficients,

```
brauer2EquivH2 K : Additive Br(K)[2] ≃+ H²_cont(G_K, 𝔽₂),
```

which in classical notation is $`\operatorname{Br}(K)[2] \simeq H^2(G_K, \mu_2)`.

The identification is assembled from two maps already available. The comparison
$`\operatorname{brauerCohomologyEquiv}(K) : \operatorname{Additive}(\operatorname{Br}(K)) \simeq_{+} H^2_{\mathrm{cont}}(G_K, (K^s)^\times)`
identifies the whole Brauer group with cohomology with multiplicative coefficients, and the Kummer
map
$`\operatorname{h2MuToUnits}(K) : H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2) \to H^2_{\mathrm{cont}}(G_K, (K^s)^\times)`
is injective with image the $`2`-torsion ({name}`TauCeti.h2MuToUnits_injective`,
{name}`TauCeti.h2MuToUnits_range`). An additive equivalence carries $`2`-torsion onto $`2`-torsion,
so the two $`2`-torsion subgroups match.

The identification has no normalization of its own: it is the unique additive equivalence making
the square

```
Br(K)[2]  ─────── brauer2EquivH2 ──────→  H²_cont(G_K, 𝔽₂)
   │                                            │
   │ inclusion                                  │ h2MuToUnits
   ↓                                            ↓
 Br(K)  ─────── brauerCohomologyEquiv ───→  H²_cont(G_K, (Kˢ)ˣ)
```

commute ({forward}`TauCeti.brauer2EquivH2_h2MuToUnits`, {forward}`TauCeti.brauer2EquivH2_unique`),
so every statement about it is a statement about {name}`TauCeti.brauerCohomologyEquiv` read through
the injective map {name}`TauCeti.h2MuToUnits`.

## Main definitions

* {forward}`TauCeti.BrauerGroup.twoTorsion` $`K`: the subgroup $`\operatorname{Br}(K)[2]` of classes
  whose square is trivial.
* {forward}`TauCeti.brauer2EquivH2` $`K`: the identification
  $`\operatorname{Additive}(\operatorname{Br}(K)[2]) \simeq_{+} H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2)`.

## Main results

* {forward}`TauCeti.brauer2EquivH2_h2MuToUnits`: the square above commutes.
* {forward}`TauCeti.brauer2EquivH2_unique`: the commuting square determines the identification.
* {forward}`TauCeti.brauer2EquivH2_symm_apply`: the inverse identification sends a class $`y` to the
  Brauer class corresponding to $`\operatorname{h2MuToUnits}(K, y)` under the comparison.

## References

* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006), §4.4.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition,
  (6.2.1) and the exact sequence following it.
-/

public section

noncomputable section

namespace TauCeti

universe u

namespace BrauerGroup

variable (K : Type u) [Field K]

/-- *The $`2`-torsion of the Brauer group*, $`\operatorname{Br}(K)[2]`: the classes whose square is
trivial, as the kernel of squaring. -/
def twoTorsion : Subgroup (BrauerGroup.{u, u} K) :=
  (powMonoidHom 2 : BrauerGroup.{u, u} K →* BrauerGroup.{u, u} K).ker

variable {K} in
/-- A Brauer class is $`2`-torsion exactly when its square is trivial. -/
@[simp]
theorem mem_twoTorsion {x : BrauerGroup.{u, u} K} : x ∈ twoTorsion K ↔ x ^ 2 = 1 :=
  MonoidHom.mem_ker

end BrauerGroup

variable (K : Type u) [Field K]

open BrauerGroup

/-- A Brauer class is $`2`-torsion exactly when its image under the comparison
{lean}`brauerCohomologyEquiv K` is, written additively. -/
private theorem mem_twoTorsion_iff_brauerCohomologyEquiv_add_self (x : BrauerGroup K) :
    x ∈ twoTorsion K ↔
      brauerCohomologyEquiv K (Additive.ofMul x) + brauerCohomologyEquiv K (Additive.ofMul x) =
        0 := by
  simp [← map_add, ← ofMul_mul, sq]

variable [Invertible (2 : K)]

/-- The Brauer class corresponding to {lean}`h2MuToUnits K y` under the comparison
{lean}`brauerCohomologyEquiv K` is $`2`-torsion, because {lean}`h2MuToUnits K y` is. -/
private theorem toMul_brauerCohomologyEquiv_symm_h2MuToUnits_mem_twoTorsion
    (y : continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K))) :
    ((brauerCohomologyEquiv K).symm ((h2MuToUnits K).hom y)).toMul ∈ twoTorsion K :=
  (mem_twoTorsion_iff_brauerCohomologyEquiv_add_self K _).2 <| by
    simpa using (h2MuToUnits_range K _).1 ⟨y, rfl⟩

/-- The inverse direction of {forward}`brauer2EquivH2`: a class of
$`H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2)` goes to the $`2`-torsion Brauer class corresponding to its
image under {lean}`h2MuToUnits K`. -/
private def h2ToTwoTorsion :
    continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)) →+ Additive (twoTorsion K) where
  toFun y := Additive.ofMul
    ⟨_, toMul_brauerCohomologyEquiv_symm_h2MuToUnits_mem_twoTorsion K y⟩
  map_zero' := by
    ext
    simp
  map_add' y z := by
    ext
    simp

/-- The image of a class under {name}`h2ToTwoTorsion`, read in the Brauer group. -/
private theorem coe_toMul_h2ToTwoTorsion
    (y : continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K))) :
    ((h2ToTwoTorsion K y).toMul : BrauerGroup K) =
      ((brauerCohomologyEquiv K).symm ((h2MuToUnits K).hom y)).toMul :=
  rfl

/-- {name}`h2ToTwoTorsion` is bijective: it is injective because {lean}`h2MuToUnits K` and the
comparison are, and surjective because every $`2`-torsion class of
$`H^2_{\mathrm{cont}}(G_K, (K^s)^\times)` is in the image of {lean}`h2MuToUnits K`. -/
private theorem h2ToTwoTorsion_bijective : Function.Bijective (h2ToTwoTorsion K) := by
  refine ⟨fun y z h ↦ h2MuToUnits_injective K ((brauerCohomologyEquiv K).symm.injective ?_), ?_⟩
  · have h' := congrArg (fun x ↦ ((Additive.toMul x : twoTorsion K) : BrauerGroup K)) h
    simpa only [coe_toMul_h2ToTwoTorsion, EmbeddingLike.apply_eq_iff_eq] using h'
  · intro x
    obtain ⟨y, hy⟩ := (h2MuToUnits_range K _).2
      ((mem_twoTorsion_iff_brauerCohomologyEquiv_add_self K _).1 x.toMul.property)
    refine ⟨y, ?_⟩
    apply Additive.toMul.injective
    ext
    simp [coe_toMul_h2ToTwoTorsion, hy]

/-- *The $`2`-torsion of the Brauer group is $`H^2(G_K, \mathbb{F}_2)`.* The identification
$`\operatorname{Br}(K)[2] \simeq H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2)`, with multiplication of
Brauer classes going to addition of cohomology classes; classically
$`\operatorname{Br}(K)[2] \simeq H^2(G_K, \mu_2)`. It is characterized by
{forward}`brauer2EquivH2_h2MuToUnits`: followed by {lean}`h2MuToUnits K`, it is the comparison
{lean}`brauerCohomologyEquiv K` on $`2`-torsion classes; see {forward}`brauer2EquivH2_unique`. -/
def brauer2EquivH2 :
    Additive (twoTorsion K) ≃+ continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)) :=
  (AddEquiv.ofBijective (h2ToTwoTorsion K) (h2ToTwoTorsion_bijective K)).symm

/-- The inverse identification sends a class {lean}`y` of $`H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2)`
to the Brauer class that the comparison {lean}`brauerCohomologyEquiv K` matches with
{lean}`h2MuToUnits K y`. -/
@[simp]
theorem brauer2EquivH2_symm_apply
    (y : continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K))) :
    (((brauer2EquivH2 K).symm y).toMul : BrauerGroup K) =
      ((brauerCohomologyEquiv K).symm ((h2MuToUnits K).hom y)).toMul :=
  coe_toMul_h2ToTwoTorsion K y

variable {K}

/-- *The normalization of the $`2`-torsion comparison.* On a $`2`-torsion Brauer class,
{lean}`brauer2EquivH2 K` followed by {lean}`h2MuToUnits K` is the comparison
{lean}`brauerCohomologyEquiv K`. -/
@[simp]
theorem brauer2EquivH2_h2MuToUnits (x : twoTorsion K) :
    (h2MuToUnits K).hom (brauer2EquivH2 K (Additive.ofMul x)) =
      brauerCohomologyEquiv K (Additive.ofMul (x : BrauerGroup K)) := by
  have h := brauer2EquivH2_symm_apply K (brauer2EquivH2 K (Additive.ofMul x))
  rw [AddEquiv.symm_apply_apply, toMul_ofMul] at h
  rw [h, ofMul_toMul, AddEquiv.apply_symm_apply]

/-- *The $`2`-torsion comparison is determined by its normalization.* Any additive equivalence
$`\operatorname{Br}(K)[2] \simeq H^2_{\mathrm{cont}}(G_K, \mathbb{F}_2)` which, followed by
{lean}`h2MuToUnits K`, is the comparison {lean}`brauerCohomologyEquiv K` on $`2`-torsion classes is
{lean}`brauer2EquivH2 K`, because {lean}`h2MuToUnits K` is injective. -/
theorem brauer2EquivH2_unique
    (e : Additive (twoTorsion K) ≃+ continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)))
    (h : ∀ x : twoTorsion K, (h2MuToUnits K).hom (e (Additive.ofMul x)) =
      brauerCohomologyEquiv K (Additive.ofMul (x : BrauerGroup K))) :
    e = brauer2EquivH2 K :=
  AddEquiv.ext fun x ↦ h2MuToUnits_injective K
    ((h x.toMul).trans (brauer2EquivH2_h2MuToUnits x.toMul).symm)

end TauCeti
