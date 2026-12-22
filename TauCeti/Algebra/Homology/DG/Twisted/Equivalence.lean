/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Homotopy
public import TauCeti.Algebra.Homology.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Homologous twisting cocycles give homotopy equivalent twisted complexes

This file bundles the continuation maps and the chain homotopies of
{module}`TauCeti.Algebra.Homology.DG.Twisted.Continuation` and
{module}`TauCeti.Algebra.Homology.DG.Twisted.Homotopy` as morphisms and homotopies of the cochain
complexes
{name (full := TauCeti.TwistingCocycle.twistedCochainComplex)}`TwistingCocycle.twistedCochainComplex`,
and deduces that homologous twisting cocycles (the source's §1.4, Definitions 1.10 and 1.11) give
homotopy equivalent twisted complexes.

Fix a differential graded algebra $`(\mathcal{A}, d)`, a differential graded right module
$`(\mathcal{M}, dM)` and twisting cocycles $`mP` on $`(P, \mathit{ind})` and $`mQ` on
$`(Q, \mathit{indQ})`.

## Main definitions

* {forward}`TauCeti.ContinuationCocycle.continuationHom` applied to $`\nu` and $`hM`: the
  continuation map of a continuation cocycle $`\nu : mP \to mQ` as a morphism of cochain
  complexes.
* {forward}`TauCeti.ParametrizedCocycle.homotopy` applied to $`\eta` and $`hM`: the homotopy
  between the morphisms of two continuation cocycles induced by a parametrized cocycle $`\eta`.
* {forward}`TauCeti.Homologous` applied to $`h`, $`mP` and $`mQ`: continuation cocycles
  $`\nu : mP \to mQ`, $`\nu' : mQ \to mP` whose two composites are joined to the Kronecker cocycles
  by parametrized cocycles.
* {forward}`TauCeti.Homologous.homotopyEquiv`: the homotopy equivalence of the twisted complexes of
  any differential graded right module induced by homologous twisting cocycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definitions 1.10 and 1.11.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q S : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ} [Fintype P] [Fintype Q]
  [Fintype S] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS}

/-! ### Morphisms between terms of the twisted complexes -/

section Components

variable (mP mQ) in
/-- A linear map $`\Phi : (P \to M) \to (Q \to M)` which sends total degree {lean}`i` into total
degree {lean}`j`, as a morphism between the degree-{lean}`i` term of the twisted complex of
{lean}`mP` and the degree-{lean}`j` term of the twisted complex of {lean}`mQ`. -/
noncomputable def termHom (hM : IsDGRightModule h ℳ dM) (Φ : (P → M) →ₗ[R] (Q → M)) (i j : ℤ)
    (hΦ : ∀ f ∈ twistedTotalGrading ℳ ind i, Φ f ∈ twistedTotalGrading ℳ indQ j) :
    (mP.twistedCochainComplex dM hM).X i ⟶ (mQ.twistedCochainComplex dM hM).X j :=
  ModuleCat.ofHom
    ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j).symm.toLinearMap ∘ₗ
      Φ.restrict hΦ ∘ₗ (twistedCochainComplexXEquiv mP.mem_graded mP.twisting hM i).toLinearMap)

variable (mP mQ) in
@[simp]
theorem termHom_apply (hM : IsDGRightModule h ℳ dM) (Φ : (P → M) →ₗ[R] (Q → M)) (i j : ℤ)
    (hΦ : ∀ f ∈ twistedTotalGrading ℳ ind i, Φ f ∈ twistedTotalGrading ℳ indQ j)
    (x : (mP.twistedCochainComplex dM hM).X i) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j
        ((termHom mP mQ hM Φ i j hΦ).hom x) : Q → M) =
      Φ (twistedCochainComplexXEquiv mP.mem_graded mP.twisting hM i x : P → M) := by
  simp [termHom]

/-- Two morphisms between terms of twisted complexes are equal when they agree on the underlying
functions. -/
theorem termHom_ext {hM : IsDGRightModule h ℳ dM} {i j : ℤ}
    {a b : (mP.twistedCochainComplex dM hM).X i ⟶ (mQ.twistedCochainComplex dM hM).X j}
    (hab : ∀ x, (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j (a.hom x) : Q → M) =
      twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j (b.hom x)) : a = b := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j).injective
    (Subtype.ext (hab x))

end Components

/-! ### The morphism of a continuation cocycle -/

namespace ContinuationCocycle

/-- The continuation map of a continuation cocycle $`\nu : mP \to mQ`, as a morphism of cochain
complexes between the twisted complexes of a differential graded right module. -/
noncomputable def continuationHom (ν : ContinuationCocycle mP mQ) (hM : IsDGRightModule h ℳ dM) :
    mP.twistedCochainComplex dM hM ⟶ mQ.twistedCochainComplex dM hM where
  f n := termHom mP mQ hM (continuationMap R M ν.ν) n n fun _ hf ↦
    ν.continuationMap_mem_twistedTotalGrading hf
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine termHom_ext fun x ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, twistedCochainComplexXEquiv_d,
      termHom_apply]
    exact (ν.continuationMap_twistedDifferential hM _).symm

@[simp]
theorem continuationHom_f_apply (ν : ContinuationCocycle mP mQ) (hM : IsDGRightModule h ℳ dM)
    (n : ℤ) (x : (mP.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM n
        (((ν.continuationHom hM).f n).hom x) : Q → M) =
      continuationMap R M ν.ν
        (twistedCochainComplexXEquiv mP.mem_graded mP.twisting hM n x : P → M) :=
  termHom_apply mP mQ hM _ n n _ x

/-- *A continuation cocycle into generators of strictly larger index induces the zero continuation
map*, over an algebra concentrated in degrees $`\le 0`. -/
theorem continuationHom_eq_zero_of_forall_lt (ν : ContinuationCocycle mP mQ)
    (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (hind : ∀ x y, ind x < indQ y) :
    ν.continuationHom hM = 0 := by
  ext n : 1
  refine termHom_ext fun f ↦ ?_
  rw [continuationHom_f_apply]
  ext y
  simp [continuationMap_apply, ν.ν_eq_zero_of_lt_of_nonpos h𝒜 (hind _ y)]

/-- The zero continuation cocycle induces the zero morphism. -/
@[simp]
theorem continuationHom_zero (hM : IsDGRightModule h ℳ dM) :
    (0 : ContinuationCocycle mP mQ).continuationHom hM = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
  rw [continuationHom_f_apply]
  ext y
  simp [continuationMap_apply]

/-- The Kronecker continuation cocycle induces the identity morphism. -/
@[simp]
theorem continuationHom_refl [DecidableEq P] (hM : IsDGRightModule h ℳ dM) :
    (refl h.map_one_eq_zero mP).continuationHom hM = 𝟙 (mP.twistedCochainComplex dM hM) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
  rw [continuationHom_f_apply, continuationMap_refl]
  rfl

/-- The composite of continuation cocycles induces the composite of the morphisms. -/
@[simp]
theorem continuationHom_comp (ν₁ : ContinuationCocycle mP mQ) (ν₂ : ContinuationCocycle mQ mS)
    (hM : IsDGRightModule h ℳ dM) :
    (ν₁.comp h ν₂).continuationHom hM = ν₁.continuationHom hM ≫ ν₂.continuationHom hM := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
  rw [continuationHom_f_apply, continuationMap_comp]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply]

/-- A continuation cocycle with no entries strictly increasing the index sends each piece of the
index filtration into the corresponding piece. -/
theorem factors_twistedIndexSubobject (ν : ContinuationCocycle mP mQ)
    (hM : IsDGRightModule h ℳ dM) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (p : ℤ) :
    (mQ.twistedIndexSubobject hM p).Factors
      ((mP.twistedIndexSubobject hM p).arrow ≫ ν.continuationHom hM) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [mQ.mem_range_twistedIndexSubobject_arrow_f_iff, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, continuationHom_f_apply]
  refine (mem_twistedIndexFiltration_iff _).1
    (continuationMap_mem_twistedIndexFiltration ν.ν hν ((mem_twistedIndexFiltration_iff _).2 ?_))
  exact (mP.mem_range_twistedIndexSubobject_arrow_f_iff hM p n _).1 ⟨x, rfl⟩

end ContinuationCocycle

/-! ### The homotopy of a parametrized cocycle -/

namespace ParametrizedCocycle

variable {ν₀ ν₁ : ContinuationCocycle mP mQ}

/-- A parametrized cocycle {lean}`η` between continuation cocycles {lean}`ν₀` and {lean}`ν₁` is a
homotopy between their morphisms of twisted complexes, whose component
$`X i \longrightarrow X (i - 1)` is the homotopy map. -/
noncomputable def homotopy (η : ParametrizedCocycle ν₀ ν₁) (hM : IsDGRightModule h ℳ dM) :
    Homotopy (ν₁.continuationHom hM) (ν₀.continuationHom hM) where
  hom i j :=
    if hij : j + 1 = i then
      termHom mP mQ hM (homotopyMap η.h ℳ) i j fun f hf ↦ by
        have hj : i - 1 = j := by omega
        have := η.homotopyMap_mem_twistedTotalGrading hf
        rwa [hj] at this
    else 0
  zero i j hij := by
    have hij' : ¬ j + 1 = i := by simpa using hij
    simp only [hij', dite_false]
  comm i := by
    -- Write `i = n + 1`, so that both differentials are in the form `d n (n + 1)`.
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hnext : (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) := rfl
    have hprev : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    simp only [dite_true]
    refine termHom_ext fun x ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      map_add, Submodule.coe_add, termHom_apply, twistedCochainComplexXEquiv_d,
      ContinuationCocycle.continuationHom_f_apply]
    exact (sub_eq_iff_eq_add.mp (η.homotopyMap_twistedDifferential hM _)).trans (by abel)

/-- The component $`X (j + 1) \longrightarrow X j` of the homotopy of a parametrized cocycle is its
homotopy map. -/
@[simp]
theorem homotopy_hom_apply (η : ParametrizedCocycle ν₀ ν₁) (hM : IsDGRightModule h ℳ dM) (j : ℤ)
    (x : (mP.twistedCochainComplex dM hM).X (j + 1)) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting hM j
        (((η.homotopy hM).hom (j + 1) j).hom x) : Q → M) =
      homotopyMap η.h ℳ (twistedCochainComplexXEquiv mP.mem_graded mP.twisting hM (j + 1) x :
        P → M) := by
  simp only [homotopy, dite_true, termHom_apply]

/-- The components of the homotopy of a parametrized cocycle vanish outside adjacent degrees. -/
theorem homotopy_hom_eq_zero (η : ParametrizedCocycle ν₀ ν₁) (hM : IsDGRightModule h ℳ dM)
    {i j : ℤ} (hij : j + 1 ≠ i) : (η.homotopy hM).hom i j = 0 := by
  simp only [homotopy, hij, dite_false]

end ParametrizedCocycle

/-! ### Homologous twisting cocycles -/

/-- Two twisting cocycles {lean}`mP` and {lean}`mQ` are *homologous* when there are continuation
cocycles $`\nu : mP \to mQ` and $`\nu' : mQ \to mP` whose two composites are joined to the Kronecker
cocycles by parametrized cocycles. -/
structure Homologous [DecidableEq P] [DecidableEq Q] (h : IsDGAlgebra 𝒜 d)
    (mP : TwistingCocycle 𝒜 d P ind) (mQ : TwistingCocycle 𝒜 d Q indQ) where
  /-- The continuation cocycle from {lean}`mP` to {lean}`mQ`. -/
  ν : ContinuationCocycle mP mQ
  /-- The continuation cocycle from {lean}`mQ` to {lean}`mP`. -/
  ν' : ContinuationCocycle mQ mP
  /-- The composite $`\nu \nu'` is homotopic to the Kronecker cocycle of {lean}`mP`. -/
  homP : ParametrizedCocycle (ContinuationCocycle.refl h.map_one_eq_zero mP) (ν.comp h ν')
  /-- The composite $`\nu' \nu` is homotopic to the Kronecker cocycle of {lean}`mQ`. -/
  homQ : ParametrizedCocycle (ContinuationCocycle.refl h.map_one_eq_zero mQ) (ν'.comp h ν)

namespace Homologous

variable [DecidableEq P] [DecidableEq Q]

/-- *Homologous twisting cocycles give homotopy equivalent twisted complexes*: for every
differential graded right module {lean}`(ℳ, dM)`, the twisted complexes of {lean}`mP` and {lean}`mQ`
are homotopy equivalent. -/
noncomputable def homotopyEquiv (H : Homologous h mP mQ) (hM : IsDGRightModule h ℳ dM) :
    HomotopyEquiv (mP.twistedCochainComplex dM hM) (mQ.twistedCochainComplex dM hM) where
  hom := H.ν.continuationHom hM
  inv := H.ν'.continuationHom hM
  homotopyHomInvId := by
    have := H.homP.homotopy hM
    rwa [ContinuationCocycle.continuationHom_refl,
      ContinuationCocycle.continuationHom_comp] at this
  homotopyInvHomId := by
    have := H.homQ.homotopy hM
    rwa [ContinuationCocycle.continuationHom_refl,
      ContinuationCocycle.continuationHom_comp] at this

@[simp]
theorem homotopyEquiv_hom (H : Homologous h mP mQ) (hM : IsDGRightModule h ℳ dM) :
    (H.homotopyEquiv hM).hom = H.ν.continuationHom hM :=
  (rfl)

@[simp]
theorem homotopyEquiv_inv (H : Homologous h mP mQ) (hM : IsDGRightModule h ℳ dM) :
    (H.homotopyEquiv hM).inv = H.ν'.continuationHom hM :=
  (rfl)

end Homologous

end TauCeti
