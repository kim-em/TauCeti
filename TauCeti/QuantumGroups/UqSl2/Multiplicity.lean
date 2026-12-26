/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LocallyFinite
import scripts.DocRoles

set_option doc.verso true


/-!
# Hom spaces and endomorphism algebras of $`U_q(sl_2)`-modules

At a generic parameter $`q` (nonzero and not a root of unity), a locally finite
{forward_lean (ns := TauCeti.UqSl2)}`UqSl2 q`-module $`V` is canonically
$`\bigoplus_{(m,\varepsilon)} L_m^{\varepsilon} \otimes \operatorname{Hom}_U(L_m^{\varepsilon}, V)`,
by evaluation ({name}`TauCeti.UqSl2.ladderModuleTensorHomEquiv`). The multiplicity space
$`\operatorname{Hom}_U(L_m^{\varepsilon}, V)` of the signed ladder module $`L_m^{\varepsilon}`
carries all the information about maps out of $`V`: a
{forward_lean (ns := TauCeti.UqSl2)}`UqSl2 q`-linear map $`g : V \to W` is determined by, and can be
prescribed through, the linear maps $`\varphi \mapsto g \circ \varphi` it induces between
multiplicity spaces. This file records the two classical consequences.

* The commutant of {forward_lean (ns := TauCeti.UqSl2)}`UqSl2 q` on $`V` is a product of full
  endomorphism algebras,
  $`\operatorname{End}_U(V) \simeq \prod_{m,\varepsilon} \operatorname{End}_{\mathbb{C}}(\operatorname{Hom}_U(L_m^{\varepsilon}, V))`,
  for any locally finite $`V`, with no finite-dimensionality assumption on $`V` or its multiplicity
  spaces. When the multiplicity spaces are finite-dimensional, for instance when $`V` is, this reads
  $`\operatorname{End}_U(V) \simeq \prod_{m,\varepsilon} M_a(\mathbb{C})`, where
  $`a = \dim \operatorname{Hom}_U(L_m^{\varepsilon}, V)` is the multiplicity of $`L_m^{\varepsilon}`
  in $`V`; for finite-dimensional $`V` only finitely many factors are nonzero.
* For finite-dimensional $`V`, and $`W` finite-dimensional or more generally with finite-dimensional
  multiplicity spaces where the source multiplicity is nonzero,
  $`\dim \operatorname{Hom}_U(V, W) = \sum_{m,\varepsilon} \dim \operatorname{Hom}_U(L_m^{\varepsilon}, V) \cdot \dim \operatorname{Hom}_U(L_m^{\varepsilon}, W)`.

Both are the specializations of the general statements for a semisimple module over an algebraically
closed field, {name}`TauCeti.endAlgEquivPiEnd`, {name}`TauCeti.nonempty_end_algEquiv_pi_matrix` and
{name}`TauCeti.finrank_linearMap_eq_finsum`, to the complete list of finite-dimensional simple
{forward_lean (ns := TauCeti.UqSl2)}`UqSl2 q`-modules supplied by the classification.

## Main results

* {forward}`TauCeti.UqSl2.linearMapEquivPiLinearMapLadderModule`: maps out of a locally finite
  module are families of linear maps between signed ladder multiplicity spaces.
* {forward}`TauCeti.UqSl2.endAlgEquivPiEndLadderModule`: at a generic parameter, the endomorphism
  algebra of a locally finite module is the product of the endomorphism algebras of its
  multiplicity spaces.
* {forward}`TauCeti.UqSl2.nonempty_end_algEquiv_pi_matrix_ladderModule`: at a generic parameter, the
  endomorphism algebra of a locally finite module with finite-dimensional multiplicity spaces is a
  product of full matrix algebras whose sizes are the multiplicities.
* {forward}`TauCeti.UqSl2.finrank_linearMap_eq_finsum_ladderModule`: at a generic parameter and for
  finite-dimensional $`V`, the Hom dimension is the sum over $`(m, \varepsilon)` of the products of
  the multiplicities of the signed ladder module $`L_m^{\varepsilon}` in $`V` and in $`W`; target
  multiplicities need only be finite where the source multiplicity is nonzero.

## References

* A. Virelizier, _Quantum groups_, Section 3, for the finite-dimensional representation theory of
  $`U_q(sl_2)` at a generic parameter.
* C. W. Curtis and I. Reiner, _Representation Theory of Finite Groups and Associative Algebras_,
  §25, for the endomorphism algebra of a semisimple module.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (UqSl2 q) W] [IsScalarTower ℂ (UqSl2 q) W]

/-- At a generic parameter, postcomposition identifies maps out of a locally finite module
with families of linear maps between its signed ladder multiplicity spaces. The target {lean}`W` is
arbitrary, and the multiplicity spaces may be infinite-dimensional. -/
noncomputable def linearMapEquivPiLinearMapLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    (V →ₗ[UqSl2 q] W) ≃ₗ[ℂ] Π p : ℕ × ℤˣ,
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
        (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) :=
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  linearMapEquivPiLinearMap ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- {name}`linearMapEquivPiLinearMapLadderModule` acts by postcomposition on each multiplicity
space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem linearMapEquivPiLinearMapLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : V →ₗ[UqSl2 q] W) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (linearMapEquivPiLinearMapLadderModule hq g p) φ = g ∘ₗ φ := by
  simp [linearMapEquivPiLinearMapLadderModule]

/-- The map prescribed by {lean}`T` on multiplicity spaces sends {lean}`φ v` to
{lean}`T (m, ε) φ v`. -/
@[simp]
theorem linearMapEquivPiLinearMapLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (linearMapEquivPiLinearMapLadderModule hq).symm T (φ v) = T (m, ε) φ v := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact linearMapEquivPiLinearMap_symm_apply_apply ℂ
    (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N)) T
    (j := (m, ε)) φ v

/-- *The commutant of a locally finite module.* At a generic parameter, postcomposition identifies
the endomorphism algebra of a locally finite {lean}`UqSl2 q`-module {lean}`V` with the product over
$`(m, \varepsilon)` of the full endomorphism algebras of the multiplicity spaces
$`\operatorname{Hom}_U(L_m^{\varepsilon}, V)`. These may be infinite-dimensional. -/
noncomputable def endAlgEquivPiEndLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    Module.End (UqSl2 q) V ≃ₐ[ℂ]
      Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
  .ofLinearEquiv (linearMapEquivPiLinearMapLadderModule (V := V) (W := V) hq)
    fun _ _ => by ext; simp

/-- {name}`endAlgEquivPiEndLadderModule` sends an endomorphism {lean}`g` to postcomposition by
{lean}`g` on every multiplicity space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem endAlgEquivPiEndLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : Module.End (UqSl2 q) V) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (endAlgEquivPiEndLadderModule hq g p) φ = g ∘ₗ φ := by
  simpa only [endAlgEquivPiEndLadderModule, AlgEquiv.ofLinearEquiv_apply] using
    linearMapEquivPiLinearMapLadderModule_apply hq g p φ

/-- The endomorphism with prescribed action {lean}`T` on the multiplicity spaces sends the value
{lean}`φ v` of $`\varphi : L_m^{\varepsilon} \to V` to {lean}`T (m, ε) φ v`. -/
@[simp]
theorem endAlgEquivPiEndLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (endAlgEquivPiEndLadderModule hq).symm T (φ v) = T (m, ε) φ v :=
  linearMapEquivPiLinearMapLadderModule_symm_apply_apply hq T φ v

/-- *The endomorphism algebra with finite multiplicities.* At a generic parameter, the endomorphism
algebra of a locally finite {lean}`UqSl2 q`-module {lean}`V` with finite-dimensional multiplicity
spaces, for instance a finite-dimensional one, is the product over $`(m, \varepsilon)` of the full
matrix algebras $`M_a(\mathbb{C})`, where $`a = \dim \operatorname{Hom}_U(L_m^{\varepsilon}, V)` is
the multiplicity of $`L_m^{\varepsilon}` in {lean}`V`. If {lean}`V` is finite-dimensional, all but
finitely many factors are the zero ring. -/
theorem nonempty_end_algEquiv_pi_matrix_ladderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    [∀ p : ℕ × ℤˣ, FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)] :
    Nonempty (Module.End (UqSl2 q) V ≃ₐ[ℂ] Π p : ℕ × ℤˣ,
      Matrix (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)))
        (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V))) ℂ) := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact nonempty_end_algEquiv_pi_matrix ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- At a generic parameter and for finite-dimensional {lean}`V`, the dimension of
$`\operatorname{Hom}_U(V, W)` is the finite-support sum of the products of signed ladder
multiplicities. Target multiplicities need be finite-dimensional only where the source multiplicity
is nonzero; {lean}`W` may be infinite. -/
theorem finrank_linearMap_eq_finsum_ladderModule (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (hW : ∀ p : ℕ × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) :
    Module.finrank ℂ (V →ₗ[UqSl2 q] W) =
      ∑ᶠ p : ℕ × ℤˣ, Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  have := isSemisimpleModule_of_finiteDimensional hq (V := V)
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule (m := p.1) (ε := p.2) hq
  exact finrank_linearMap_eq_finsum ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N)) hW

end TauCeti.UqSl2
