/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the action exact sequence under continuation maps

Let $`m` be a twisting cocycle on a finite set $`P` of generators, and $`S \subseteq P` a set of
generators which the twisted differential never leaves, with complement $`T`. The twisted complex of
$`m` is an extension of the twisted complex on $`T` by the twisted complex on $`S`
({name}`TauCeti.TwistingCocycle.restrictShortComplex_shortExact`), so it has a long exact sequence
in cohomology. In Floer theory $`S` is the set of generators of action $`< a`, and this is the long
exact sequence $`H(< a) \to H \to H(\ge a) \to H(< a)[1]` between the parts of action below and
above $`a` ({name}`TauCeti.TwistingCocycle.actionShortComplex_shortExact`), the algebraic content of
Proposition 3.45 of the reference. This file shows that the sequence is natural for continuation
maps.

Let $`\nu : mP \to mQ` be a continuation cocycle which never leaves the subcomplexes, $`\nu x y = 0`
for $`x \in S` and $`y \notin S'`. Then $`\nu` also restricts to the quotient complexes, the twisted
complexes on the complements $`T` and $`T'` ({name}`TauCeti.ContinuationCocycle.restrictQuotient`),
and the projections onto them commute with the continuation maps
({name}`TauCeti.ContinuationCocycle.toRestrict_continuationHom_comp`). Together with the inclusions
of the subcomplexes ({name}`TauCeti.ContinuationCocycle.ofRestrict_continuationHom_comp`) this gives
a morphism of short exact sequences
({forward}`TauCeti.ContinuationCocycle.restrictShortComplexMap`), so the connecting morphisms of the
two long exact sequences commute with the maps induced by $`\nu`
({forward}`TauCeti.ContinuationCocycle.restrictShortComplexMap_δ`). These morphisms are functorial:
the Kronecker cocycle induces the identity
({forward}`TauCeti.ContinuationCocycle.restrictShortComplexMap_refl`) and composites induce
composites ({forward}`TauCeti.ContinuationCocycle.restrictShortComplexMap_comp`). The restrictions
themselves, and their functoriality, are in {module}`TauCeti.Algebra.Homology.DG.Twisted.Restrict`.

For action windows: if the twisted differentials do not raise the actions and $`\nu` raises the
action by at most $`\delta`, then $`\nu` maps the sequence at level $`a` to the sequence at level
$`a + \delta` ({forward}`TauCeti.ContinuationCocycle.actionShortComplexMap`), through its
restrictions to the generators of action $`< a` ({name}`TauCeti.ContinuationCocycle.actionSublevel`)
and of action $`\ge a` ({name}`TauCeti.ContinuationCocycle.actionSuperlevel`), and the connecting
morphisms commute with these maps ({forward}`TauCeti.ContinuationCocycle.actionShortComplexMap_δ`).
The morphism of a composite at levels $`a` and $`a + \delta_1 + \delta_2` is the composite of the
morphisms at levels $`a` and $`a + \delta_1`
({forward}`TauCeti.ContinuationCocycle.actionShortComplexMap_comp`). For $`\delta = 0`, the case of
monotone homotopies of Hamiltonians, the long exact sequence between the zero-energy and
positive-energy parts is therefore natural in the continuation maps along which symplectic homology
is the direct limit over the slopes. A parametrized cocycle which raises the action by at most
$`\delta` makes the maps on the parts below and above the action level homotopic
({forward}`TauCeti.ParametrizedCocycle.homologyMap_actionSublevel_eq`,
{forward}`TauCeti.ParametrizedCocycle.homologyMap_actionSuperlevel_eq`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, Propositions 3.22 and 3.45.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

/-! ### The morphism of short exact sequences -/

section ShortComplexMap

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  (ν : ContinuationCocycle mP mQ)

namespace ContinuationCocycle

variable (S T : Set P) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
  (hS : ∀ x y, x ∈ S → y ∉ S → mP.m x y = 0) (hST : ∀ x, x ∈ T ↔ x ∉ S)
  (S' T' : Set Q) [DecidablePred (· ∈ S')] [DecidablePred (· ∈ T')]
  (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0) (hST' : ∀ x, x ∈ T' ↔ x ∉ S')
  (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0)

/-- *The morphism of short exact sequences of a continuation cocycle.* If {name}`ν` never leaves the
subcomplexes of {lean}`S` and {lean}`S'`, its restriction to them, its continuation morphism and its
restriction to the quotient complexes of their complements form a morphism from the short exact
sequence of the subcomplex of {lean}`S` to that of the subcomplex of {lean}`S'`. -/
noncomputable def restrictShortComplexMap :
    mP.restrictShortComplex hM S T hS hST ⟶ mQ.restrictShortComplex hM S' T' hS' hST' where
  τ₁ := (ν.restrictSubcomplex S hS S' hS' hν).continuationHom hM
  τ₂ := ν.continuationHom hM
  τ₃ := (ν.restrictQuotient T (mP.forall_eq_zero_of_compl hS hST) T'
    (mQ.forall_eq_zero_of_compl hS' hST')
    (ν.forall_eq_zero_of_compl hν hST hST')).continuationHom hM
  comm₁₂ := (ν.ofRestrict_continuationHom_comp h S hS S' hS' hν hM).symm
  comm₂₃ := (ν.toRestrict_continuationHom_comp h hM T _ T' _ _).symm

@[simp]
theorem restrictShortComplexMap_τ₁ :
    (ν.restrictShortComplexMap h hM S T hS hST S' T' hS' hST' hν).τ₁ =
      (ν.restrictSubcomplex S hS S' hS' hν).continuationHom hM :=
  (rfl)

@[simp]
theorem restrictShortComplexMap_τ₂ :
    (ν.restrictShortComplexMap h hM S T hS hST S' T' hS' hST' hν).τ₂ = ν.continuationHom hM :=
  (rfl)

@[simp]
theorem restrictShortComplexMap_τ₃ :
    (ν.restrictShortComplexMap h hM S T hS hST S' T' hS' hST' hν).τ₃ =
      (ν.restrictQuotient T (mP.forall_eq_zero_of_compl hS hST) T'
        (mQ.forall_eq_zero_of_compl hS' hST')
        (ν.forall_eq_zero_of_compl hν hST hST')).continuationHom hM :=
  (rfl)

/-- *The connecting morphisms are natural in the continuation cocycle.* If {name}`ν` never leaves
the subcomplexes of {lean}`S` and {lean}`S'`, the connecting morphisms
$`H^i(T) \longrightarrow H^{i+1}(S)` and $`H^i(T') \longrightarrow H^{i+1}(S')` of the two long
exact sequences commute with the maps induced by the restrictions of {name}`ν`. -/
@[reassoc]
theorem restrictShortComplexMap_δ (i j : ℤ) (hij : i + 1 = j) :
    (mP.restrictShortComplex_shortExact hM S T hS hST).δ i j hij ≫
        HomologicalComplex.homologyMap ((ν.restrictSubcomplex S hS S' hS' hν).continuationHom hM)
          j =
      HomologicalComplex.homologyMap ((ν.restrictQuotient T (mP.forall_eq_zero_of_compl hS hST) T'
          (mQ.forall_eq_zero_of_compl hS' hST')
          (ν.forall_eq_zero_of_compl hν hST hST')).continuationHom hM) i ≫
        (mQ.restrictShortComplex_shortExact hM S' T' hS' hST').δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (ν.restrictShortComplexMap h hM S T hS hST S' T' hS' hST' hν) _ _ i j hij

end ContinuationCocycle

end ShortComplexMap

/-! ### Functoriality of the morphisms of short exact sequences -/

section ShortComplexMapFunctoriality

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q W : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} {indW : W → ℤ} [Fintype P] [Fintype Q]
  [Fintype W] [DecidableEq P] [DecidableEq Q] [DecidableEq W]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mW : TwistingCocycle 𝒜 d W indW}

namespace ContinuationCocycle

variable (S₁ T₁ : Set P) [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ T₁)]
  (hS₁ : ∀ x y, x ∈ S₁ → y ∉ S₁ → mP.m x y = 0) (hST₁ : ∀ x, x ∈ T₁ ↔ x ∉ S₁)
  (S₂ T₂ : Set Q) [DecidablePred (· ∈ S₂)] [DecidablePred (· ∈ T₂)]
  (hS₂ : ∀ x y, x ∈ S₂ → y ∉ S₂ → mQ.m x y = 0) (hST₂ : ∀ x, x ∈ T₂ ↔ x ∉ S₂)
  (S₃ T₃ : Set W) [DecidablePred (· ∈ S₃)] [DecidablePred (· ∈ T₃)]
  (hS₃ : ∀ x y, x ∈ S₃ → y ∉ S₃ → mW.m x y = 0) (hST₃ : ∀ x, x ∈ T₃ ↔ x ∉ S₃)

/-- The Kronecker cocycle induces the identity morphism of the short exact sequence of a
subcomplex. -/
@[simp]
theorem restrictShortComplexMap_refl
    (hν : ∀ x y, x ∈ S₁ → y ∉ S₁ → (refl h.map_one_eq_zero mP).ν x y = 0) :
    (refl h.map_one_eq_zero mP).restrictShortComplexMap h hM S₁ T₁ hS₁ hST₁ S₁ T₁ hS₁ hST₁ hν =
      𝟙 _ := by
  ext1
  · exact (congrArg (continuationHom · hM) (restrictSubcomplex_refl _ S₁ hS₁ hν)).trans
      (continuationHom_refl hM)
  · exact continuationHom_refl hM
  · exact (congrArg (continuationHom · hM) (restrictQuotient_refl _ T₁ _ _)).trans
      (continuationHom_refl hM)

/-- *The morphisms of short exact sequences are functorial*: the morphism induced by a
composite of continuation cocycles is the composite of the morphisms they induce. -/
theorem restrictShortComplexMap_comp (ν₁ : ContinuationCocycle mP mQ)
    (ν₂ : ContinuationCocycle mQ mW) (hν₁ : ∀ x y, x ∈ S₁ → y ∉ S₂ → ν₁.ν x y = 0)
    (hν₂ : ∀ x y, x ∈ S₂ → y ∉ S₃ → ν₂.ν x y = 0)
    (hν : ∀ x y, x ∈ S₁ → y ∉ S₃ → (ν₁.comp h ν₂).ν x y = 0) :
    (ν₁.comp h ν₂).restrictShortComplexMap h hM S₁ T₁ hS₁ hST₁ S₃ T₃ hS₃ hST₃ hν =
      ν₁.restrictShortComplexMap h hM S₁ T₁ hS₁ hST₁ S₂ T₂ hS₂ hST₂ hν₁ ≫
        ν₂.restrictShortComplexMap h hM S₂ T₂ hS₂ hST₂ S₃ T₃ hS₃ hST₃ hν₂ := by
  ext1
  · exact (congrArg (continuationHom · hM)
      (restrictSubcomplex_comp h ν₁ ν₂ S₁ hS₁ S₂ hS₂ S₃ hS₃ hν₁ hν₂ hν)).trans
      (continuationHom_comp _ _ hM)
  · exact continuationHom_comp _ _ hM
  · exact (congrArg (continuationHom · hM) (restrictQuotient_comp h ν₁ ν₂ T₁ _ T₂ _ T₃ _
      (ν₁.forall_eq_zero_of_compl hν₁ hST₁ hST₂) (ν₂.forall_eq_zero_of_compl hν₂ hST₂ hST₃)
      _)).trans (continuationHom_comp _ _ hM)

end ContinuationCocycle

end ShortComplexMapFunctoriality

/-! ### Action windows -/

section ActionShortComplexMap

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
  {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {actP : P → Γ} {actQ : Q → Γ}
  (hmP : ∀ x y, actP x < actP y → mP.m x y = 0) (hmQ : ∀ x y, actQ x < actQ y → mQ.m x y = 0)
  {δ : Γ} (a : Γ)

namespace ContinuationCocycle

variable (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, actP x + δ < actQ y → ν.ν x y = 0)

/-- *The morphism of action exact sequences of a continuation map.* If the twisted differentials of
{lean}`mP` and {lean}`mQ` do not raise the actions and the continuation cocycle {name}`ν` raises the
action by at most {lean}`δ`, then its action sublevel, its continuation morphism and its action
superlevel form a morphism from the action short exact sequence of {lean}`mP` at level {lean}`a` to
that of {lean}`mQ` at level $`a + \delta`. -/
noncomputable def actionShortComplexMap :
    mP.actionShortComplex hmP hM a ⟶ mQ.actionShortComplex hmQ hM (a + δ) :=
  ν.restrictShortComplexMap h hM _ _ _ _ _ _ _ _ (ν.ν_eq_zero_of_mem_setOf_lt hν)

@[simp]
theorem actionShortComplexMap_τ₁ :
    (ν.actionShortComplexMap h hM hmP hmQ a hν).τ₁ =
      (ν.actionSublevel hmP hmQ hν a).continuationHom hM := by
  rw [actionSublevel_eq_restrictSubcomplex]
  rfl

@[simp]
theorem actionShortComplexMap_τ₂ :
    (ν.actionShortComplexMap h hM hmP hmQ a hν).τ₂ = ν.continuationHom hM :=
  (rfl)

@[simp]
theorem actionShortComplexMap_τ₃ :
    (ν.actionShortComplexMap h hM hmP hmQ a hν).τ₃ =
      (ν.actionSuperlevel hmP hmQ hν a).continuationHom hM := by
  rw [actionSuperlevel_eq_restrictQuotient]
  rfl

/-- *The morphisms of action exact sequences compose.* If {name}`ν` raises the action by at most
{lean}`δ` and {lean}`ν₂` by at most {lean}`δ₂`, the morphism of {name}`ν` from level {lean}`a`
followed by that of {lean}`ν₂` from level $`a + \delta` is the morphism of short exact sequences
induced by their composite, from the generators of action $`< a` to those of action
$`< a + \delta + \delta_2`. -/
theorem actionShortComplexMap_comp {W : Type uP} {indW : W → ℤ} [Fintype W] [DecidableEq W]
    {mW : TwistingCocycle 𝒜 d W indW} {actW : W → Γ}
    (hmW : ∀ x y, actW x < actW y → mW.m x y = 0) (ν₂ : ContinuationCocycle mQ mW) {δ₂ : Γ}
    (hν₂ : ∀ x y, actQ x + δ₂ < actW y → ν₂.ν x y = 0)
    (hνν₂ : ∀ x y, x ∈ {x | actP x < a} → y ∉ {x | actW x < a + δ + δ₂} →
      (ν.comp h ν₂).ν x y = 0) :
    ν.actionShortComplexMap h hM hmP hmQ a hν ≫
        ν₂.actionShortComplexMap h hM hmQ hmW (a + δ) hν₂ =
      (ν.comp h ν₂).restrictShortComplexMap h hM {x | actP x < a} {x | a ≤ actP x}
        (mP.m_eq_zero_of_mem_setOf_lt hmP) (fun _ ↦ not_lt.symm) {x | actW x < a + δ + δ₂}
        {x | a + δ + δ₂ ≤ actW x} (mW.m_eq_zero_of_mem_setOf_lt hmW) (fun _ ↦ not_lt.symm) hνν₂ :=
  (restrictShortComplexMap_comp h hM _ _ _ _ _ _ _ _ _ _ _ _ ν ν₂ (ν.ν_eq_zero_of_mem_setOf_lt hν)
    (ν₂.ν_eq_zero_of_mem_setOf_lt hν₂) hνν₂).symm

/-- *Naturality of the action long exact sequence.* If the twisted differentials do not raise the
actions and the continuation cocycle {name}`ν` raises the action by at most {lean}`δ`, the
connecting morphisms $`H^i(\ge a) \longrightarrow H^{i+1}(< a)` of {lean}`mP` and
$`H^i(\ge a + \delta) \longrightarrow H^{i+1}(< a + \delta)` of {lean}`mQ` commute with the maps
induced by the action superlevel and the action sublevel of {name}`ν`. -/
@[reassoc]
theorem actionShortComplexMap_δ (i j : ℤ) (hij : i + 1 = j) :
    (mP.actionShortComplex_shortExact hmP hM a).δ i j hij ≫
        HomologicalComplex.homologyMap ((ν.actionSublevel hmP hmQ hν a).continuationHom hM) j =
      HomologicalComplex.homologyMap ((ν.actionSuperlevel hmP hmQ hν a).continuationHom hM) i ≫
        (mQ.actionShortComplex_shortExact hmQ hM (a + δ)).δ i j hij := by
  rw [← actionShortComplexMap_τ₁ h, ← actionShortComplexMap_τ₃ h]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (ν.actionShortComplexMap h hM hmP hmQ a hν) _ _ i j hij

end ContinuationCocycle

namespace ParametrizedCocycle

variable {ν₀ ν₁ : ContinuationCocycle mP mQ}
  (hν₀ : ∀ x y, actP x + δ < actQ y → ν₀.ν x y = 0)
  (hν₁ : ∀ x y, actP x + δ < actQ y → ν₁.ν x y = 0) (η : ParametrizedCocycle ν₀ ν₁)
  (hη : ∀ x y, actP x + δ < actQ y → η.h x y = 0)
include η hη

omit [DecidableEq P] [DecidableEq Q] in
/-- *Homotopic continuation maps agree below the action level.* A parametrized cocycle between
{lean}`ν₀` and {lean}`ν₁` which raises the action by at most {lean}`δ` makes their action sublevels
induce the same map from the cohomology of the generators of action $`< a` to that of the generators
of action $`< a + \delta`. -/
theorem homologyMap_actionSublevel_eq (n : ℤ) :
    HomologicalComplex.homologyMap ((ν₀.actionSublevel hmP hmQ hν₀ a).continuationHom hM) n =
      HomologicalComplex.homologyMap ((ν₁.actionSublevel hmP hmQ hν₁ a).continuationHom hM) n :=
  (((η.actionSublevel hmP hmQ hν₀ hν₁ hη a).homotopy hM).homologyMap_eq n).symm

omit [DecidableEq P] [DecidableEq Q] in
/-- *Homotopic continuation maps agree above the action level.* A parametrized cocycle between
{lean}`ν₀` and {lean}`ν₁` which raises the action by at most {lean}`δ` makes their action
superlevels induce the same map from the cohomology of the generators of action $`\ge a` to that of
the generators of action $`\ge a + \delta`. -/
theorem homologyMap_actionSuperlevel_eq (n : ℤ) :
    HomologicalComplex.homologyMap ((ν₀.actionSuperlevel hmP hmQ hν₀ a).continuationHom hM) n =
      HomologicalComplex.homologyMap
        ((ν₁.actionSuperlevel hmP hmQ hν₁ a).continuationHom hM) n :=
  (((η.actionSuperlevel hmP hmQ hν₀ hν₁ hη a).homotopy hM).homologyMap_eq n).symm

end ParametrizedCocycle

end ActionShortComplexMap

end TauCeti
