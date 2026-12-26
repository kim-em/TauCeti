/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Projective.Syzygy
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic projective resolutions along degree-one edges of a zigzag graph

Let $`d` be a dart in a finite graph without isolated vertices, with both endpoints of degree one.
The dart spans an $`A_2` connected component, and the simple head at its tail has the explicit
projective resolution

$$`\cdots \to P_i \xrightarrow{x_i} P_i \xrightarrow{a_{\operatorname{symm}(d)}} P_j
\xrightarrow{x_j} P_j \xrightarrow{a_d} P_i \to S_i \to 0,`

The resolution is periodic of period four.  Each map is right multiplication by the displayed
arrow or volume class.  At every vertex the image of each map is the kernel of the next
by the computations of {module}`TauCeti.RepresentationTheory.Quiver.Zigzag.Projective.Syzygy`:

* $`x_j : P_j \to P_j` has image $`J^2 P_j` and kernel $`J P_j`;
* the arrow $`P_{\operatorname{snd}(d)} \to P_{\operatorname{fst}(d)}` has image
  $`J P_{\operatorname{fst}(d)}` and kernel $`J^2 P_{\operatorname{snd}(d)}`.

The resolution is used through its characterising API: the $`n`-th term is
$`P_{\operatorname{zigzagPeriodicVertex}(d, n)}` via
{forward}`TauCeti.zigzagPeriodicProjectiveResolutionXIso`, while the {attr}`simp` lemmas
{forward}`TauCeti.zigzagPeriodicProjectiveResolution_complex_d` and
{forward}`TauCeti.zigzagPeriodicProjectiveResolution_π_f_zero` identify the differentials and
augmentation.

## Main definitions

* {forward}`TauCeti.zigzagPeriodicVertex`: the vertices
  $`\operatorname{fst}(d), \operatorname{snd}(d), \operatorname{snd}(d), \operatorname{fst}(d), \ldots`
  of the terms.
* {forward}`TauCeti.zigzagPeriodicDifferential`: the differentials, alternating arrows and volumes.
* {forward}`TauCeti.zigzagPeriodicProjectiveResolution`: the periodic projective resolution of the
  simple head at the tail of an edge whose endpoints have degree one, with its terms identified by
  {forward}`TauCeti.zigzagPeriodicProjectiveResolutionXIso`.

## Main results

* {forward}`TauCeti.range_zigzagPeriodicDifferential_succ_eq_ker`: exactness of the periodic
  complex.
* {forward}`TauCeti.zigzagPeriodicProjectiveResolution_complex_d` and
  {forward}`TauCeti.zigzagPeriodicProjectiveResolution_π_f_zero`: the differentials and the
  augmentation.

## References

* Ruth Stella Huerfano and Mikhail Khovanov, _A category for the adjoint representation_,
  Journal of Algebra 246 (2001), Section 3, for the low-rank zigzag algebras.
* Yuxuan Liu and Ruidong Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg
  algebras*, Section 2, for the $`A_2` convention.
* The construction follows
  {name (scope := "TauCeti.Algebra.Homology.Ext.DualNumbers")}`TauCeti.dualNumberProjectiveResolution`
  in {module -checked}`TauCeti.Algebra.Homology.Ext.DualNumbers`, the analogous periodic resolution
  of the residue module of the dual numbers.
-/

open CategoryTheory

public section

namespace TauCeti

open PathAlgebra DoubledQuiver

universe u w

variable {V : Type u} {G : SimpleGraph V}

/-! ### The periodic complex -/

/-- The vertices of the terms of the periodic resolution along a dart {lean}`d`: the sequence
{lean}`d.fst`, {lean}`d.snd`, {lean}`d.snd`, {lean}`d.fst`, repeated with period four. -/
@[expose]
def zigzagPeriodicVertex (d : G.Dart) : ℕ → V
  | 0 => d.fst
  | 1 => d.snd
  | 2 => d.snd
  | 3 => d.fst
  | n + 4 => zigzagPeriodicVertex d n

@[simp]
theorem zigzagPeriodicVertex_zero (d : G.Dart) : zigzagPeriodicVertex d 0 = d.fst := (rfl)

@[simp]
theorem zigzagPeriodicVertex_one (d : G.Dart) : zigzagPeriodicVertex d 1 = d.snd := (rfl)

@[simp]
theorem zigzagPeriodicVertex_two (d : G.Dart) : zigzagPeriodicVertex d 2 = d.snd := (rfl)

@[simp]
theorem zigzagPeriodicVertex_three (d : G.Dart) : zigzagPeriodicVertex d 3 = d.fst := (rfl)

@[simp]
theorem zigzagPeriodicVertex_add_four (d : G.Dart) (n : ℕ) :
    zigzagPeriodicVertex d (n + 4) = zigzagPeriodicVertex d n := (rfl)

variable (k : Type w) [Field k]

local notation "Z" => nonisolatedZigzagQuotient k G

section Finite

variable [Finite V]

/-- The differentials of the periodic resolution along a dart {lean}`d`: right multiplication by the
arrow of {lean}`d`, the volume at {lean}`d.snd`, the arrow of the reverse dart and the volume at
{lean}`d.fst`, repeated with period four. -/
noncomputable def zigzagPeriodicDifferential (d : G.Dart) : ∀ n : ℕ,
    zigzagProjective k G (zigzagPeriodicVertex d (n + 1)) →ₗ[Z]
      zigzagProjective k G (zigzagPeriodicVertex d n)
  | 0 => zigzagProjectiveArrowMul k G d
  | 1 => zigzagProjectiveVolumeMul k G d.snd
  | 2 => zigzagProjectiveArrowMul k G d.symm
  | 3 => zigzagProjectiveVolumeMul k G d.fst
  | n + 4 => zigzagPeriodicDifferential d n

@[simp]
theorem zigzagPeriodicDifferential_zero (d : G.Dart) :
    zigzagPeriodicDifferential k d 0 = zigzagProjectiveArrowMul k G d := (rfl)

@[simp]
theorem zigzagPeriodicDifferential_one (d : G.Dart) :
    zigzagPeriodicDifferential k d 1 = zigzagProjectiveVolumeMul k G d.snd := (rfl)

@[simp]
theorem zigzagPeriodicDifferential_two (d : G.Dart) :
    zigzagPeriodicDifferential k d 2 = zigzagProjectiveArrowMul k G d.symm := (rfl)

@[simp]
theorem zigzagPeriodicDifferential_three (d : G.Dart) :
    zigzagPeriodicDifferential k d 3 = zigzagProjectiveVolumeMul k G d.fst := (rfl)

@[simp]
theorem zigzagPeriodicDifferential_add_four (d : G.Dart) (n : ℕ) :
    zigzagPeriodicDifferential k d (n + 4) = zigzagPeriodicDifferential k d n := (rfl)

/-- Consecutive differentials compose to zero: a volume class times an arrow, and an arrow
times a volume class, have path length three. -/
@[simp]
theorem zigzagPeriodicDifferential_comp_succ (d : G.Dart) : ∀ n : ℕ,
    zigzagPeriodicDifferential k d n ∘ₗ zigzagPeriodicDifferential k d (n + 1) = 0
  | 0 => zigzagProjectiveArrowMul_comp_zigzagProjectiveVolumeMul k G d
  | 1 => zigzagProjectiveVolumeMul_comp_zigzagProjectiveArrowMul k G d.symm
  | 2 => zigzagProjectiveArrowMul_comp_zigzagProjectiveVolumeMul k G d.symm
  | 3 => zigzagProjectiveVolumeMul_comp_zigzagProjectiveArrowMul k G d
  | n + 4 => zigzagPeriodicDifferential_comp_succ d n

/-- The periodic complex of vertex projectives along a dart {lean}`d`, before augmentation. -/
private noncomputable def zigzagPeriodicComplex (d : G.Dart) : ChainComplex (ModuleCat Z) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of Z (zigzagProjective k G (zigzagPeriodicVertex d n)))
    (fun n => ModuleCat.ofHom (zigzagPeriodicDifferential k d n))
    (fun n => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        zigzagPeriodicDifferential_comp_succ, ModuleCat.hom_zero]))

private theorem zigzagPeriodicComplex_d (d : G.Dart) (n : ℕ) :
    (zigzagPeriodicComplex k d).d (n + 1) n =
      ModuleCat.ofHom (zigzagPeriodicDifferential k d n) :=
  ChainComplex.of_d (fun n => ModuleCat.of Z (zigzagProjective k G (zigzagPeriodicVertex d n)))
    (fun n => ModuleCat.ofHom (zigzagPeriodicDifferential k d n)) n

/-! ### The augmentation and the resolution -/

/-- The augmentation of the periodic complex onto the simple head
$`P_{\operatorname{fst}(d)} / J P_{\operatorname{fst}(d)}`. -/
private noncomputable def zigzagPeriodicComplexπ (d : G.Dart) :
    zigzagPeriodicComplex k d ⟶ (ChainComplex.single₀ (ModuleCat Z)).obj
      (ModuleCat.of Z (zigzagProjectiveRadicalLayer k G d.fst 0)) :=
  ((zigzagPeriodicComplex k d).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom (zigzagProjectiveToHead k G d.fst), by
      rw [zigzagPeriodicComplex_d]
      exact ModuleCat.hom_ext (zigzagProjectiveToHead_comp_zigzagProjectiveArrowMul d)⟩

private theorem zigzagPeriodicComplexπ_f_zero (d : G.Dart) :
    (zigzagPeriodicComplexπ k d).f 0 = ModuleCat.ofHom (zigzagProjectiveToHead k G d.fst) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end Finite

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

/-- *Exactness of the periodic complex.* If both endpoints of {lean}`d` have degree one, the image
of each differential is the kernel of the previous one. -/
theorem range_zigzagPeriodicDifferential_succ_eq_ker (hns : ∀ i : V, ∃ j, G.Adj i j)
    (d : G.Dart) (hfst : G.degree d.fst = 1) (hsnd : G.degree d.snd = 1) : ∀ n : ℕ,
    LinearMap.range (zigzagPeriodicDifferential k d (n + 1)) =
      LinearMap.ker (zigzagPeriodicDifferential k d n)
  | 0 => (range_zigzagProjectiveVolumeMul hns d.snd).trans
      (ker_zigzagProjectiveArrowMul hns d hsnd).symm
  | 1 => (range_zigzagProjectiveArrowMul hns d.symm hsnd).trans
      (ker_zigzagProjectiveVolumeMul hns d.snd).symm
  | 2 => (range_zigzagProjectiveVolumeMul hns d.fst).trans
      (ker_zigzagProjectiveArrowMul hns d.symm hfst).symm
  | 3 => (range_zigzagProjectiveArrowMul hns d hfst).trans
      (ker_zigzagProjectiveVolumeMul hns d.fst).symm
  | n + 4 => range_zigzagPeriodicDifferential_succ_eq_ker hns d hfst hsnd n

/-- *The periodic projective resolution along an $`A_2` component.* Let {lean}`d` be a dart of a
finite graph without isolated vertices whose two endpoints both have degree one. Then the simple
head $`S = P_{\operatorname{fst}(d)} / J P_{\operatorname{fst}(d)}` has the projective resolution

$`\cdots \to P_{\operatorname{snd}(d)} \xrightarrow{x} P_{\operatorname{snd}(d)} \xrightarrow{a_d} P_{\operatorname{fst}(d)} \to S \to 0`

with terms
$`P_{\operatorname{fst}(d)}, P_{\operatorname{snd}(d)}, P_{\operatorname{snd}(d)}, P_{\operatorname{fst}(d)}, \ldots`
and differentials right multiplication by $`a_d`, $`x_{\operatorname{snd}(d)}`,
$`a_{\operatorname{symm}(d)}` and $`x_{\operatorname{fst}(d)}`, repeated with period four. -/
noncomputable def zigzagPeriodicProjectiveResolution (hns : ∀ i : V, ∃ j, G.Adj i j)
    (d : G.Dart) (hfst : G.degree d.fst = 1) (hsnd : G.degree d.snd = 1) :
    ProjectiveResolution (ModuleCat.of Z (zigzagProjectiveRadicalLayer k G d.fst 0)) where
  complex := zigzagPeriodicComplex k d
  projective n :=
    have := zigzagProjective_projective k G (zigzagPeriodicVertex d n)
    inferInstanceAs (Projective (ModuleCat.of Z (zigzagProjective k G (zigzagPeriodicVertex d n))))
  π := zigzagPeriodicComplexπ k d
  quasiIso := by
    constructor
    intro m
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        simp only [zigzagPeriodicComplex_d, HomologicalComplex.shortComplexFunctor'_obj_f]
        -- the remaining map is the augmentation in degree zero, the head quotient by definition
        exact (range_zigzagProjectiveArrowMul (k := k) hns d hfst).trans
          (ker_zigzagProjectiveToHead d.fst).symm
      · rw [ModuleCat.epi_iff_surjective]
        exact zigzagProjectiveToHead_surjective k G d.fst
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      simp only [zigzagPeriodicComplex_d, HomologicalComplex.shortComplexFunctor'_obj_f,
        HomologicalComplex.shortComplexFunctor'_obj_g]
      exact range_zigzagPeriodicDifferential_succ_eq_ker k hns d hfst hsnd m

/-- The {lean}`n`-th term of the periodic resolution is the vertex projective at
{lean}`zigzagPeriodicVertex d n`. -/
noncomputable def zigzagPeriodicProjectiveResolutionXIso (hns : ∀ i : V, ∃ j, G.Adj i j)
    (d : G.Dart) (hfst : G.degree d.fst = 1) (hsnd : G.degree d.snd = 1) (n : ℕ) :
    (zigzagPeriodicProjectiveResolution k hns d hfst hsnd).complex.X n ≅
      ModuleCat.of Z (zigzagProjective k G (zigzagPeriodicVertex d n)) :=
  Iso.refl _

/-- The differentials of the periodic resolution are the maps {name}`zigzagPeriodicDifferential`,
read through {name}`TauCeti.zigzagPeriodicProjectiveResolutionXIso`. -/
@[simp]
theorem zigzagPeriodicProjectiveResolution_complex_d (hns : ∀ i : V, ∃ j, G.Adj i j)
    (d : G.Dart) (hfst : G.degree d.fst = 1) (hsnd : G.degree d.snd = 1) (n : ℕ) :
    (zigzagPeriodicProjectiveResolution k hns d hfst hsnd).complex.d (n + 1) n =
      (zigzagPeriodicProjectiveResolutionXIso k hns d hfst hsnd (n + 1)).hom ≫
        ModuleCat.ofHom (zigzagPeriodicDifferential k d n) ≫
          (zigzagPeriodicProjectiveResolutionXIso k hns d hfst hsnd n).inv :=
  -- the two isomorphisms are identities, so the right-hand side is the differential itself
  zigzagPeriodicComplex_d k d n

/-- The augmentation of the periodic resolution is the head quotient of
$`P_{\operatorname{fst}(d)}`, read through {name}`TauCeti.zigzagPeriodicProjectiveResolutionXIso`.
-/
@[simp]
theorem zigzagPeriodicProjectiveResolution_π_f_zero (hns : ∀ i : V, ∃ j, G.Adj i j)
    (d : G.Dart) (hfst : G.degree d.fst = 1) (hsnd : G.degree d.snd = 1) :
    (zigzagPeriodicProjectiveResolutionXIso k hns d hfst hsnd 0).inv ≫
        (zigzagPeriodicProjectiveResolution k hns d hfst hsnd).π.f 0 =
      ModuleCat.ofHom (zigzagProjectiveToHead k G d.fst) :=
  -- the isomorphism is an identity, so the left-hand side is the augmentation itself
  zigzagPeriodicComplexπ_f_zero k d

end Fintype

end TauCeti
