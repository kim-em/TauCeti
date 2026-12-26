/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.BaseChange
-- Non-public: the semisimplicity of base change for modules over an algebra, and the action of
-- `L ⊗[k] B` on `L ⊗[k] V`, are used only inside the proof.
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RepresentationTheory.Semisimple.Range
import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.RingTheory.SimpleModule.Basic
-- Non-public: absolute irreducibility in dimension two and its invariance under base change, and
-- the splitting of a representation along complementary subrepresentations, are used only in the
-- proof for planes.
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.RankOne
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# Semisimple representations under base change

Let $`k` be a perfect field and $`\rho` a finite-dimensional semisimple representation of a monoid
$`G` over $`k`. Then for every field extension $`L / k` the base change $`L \otimes_{k} \rho` is
semisimple ({forward}`Representation.isSemisimpleRepresentation_baseChange`). The continuous version
is in {module -checked}`TauCeti.RepresentationTheory.Continuous.BaseChangeSemisimple`.

The proof applies {name}`TauCeti.isSemisimpleModule_tensorProduct_of_perfectField` to the image $`B`
of $`k[G]` in $`\operatorname{End}_k(V)`, with $`V` as a $`B`-module: $`L \otimes_{k} V` is a
semisimple module over $`L \otimes_{k} B`, and $`L[G]` acts on it through a surjection onto
$`L \otimes_{k} B`.

This fails for imperfect $`k`: for $`k = \mathbb{F}_p(s)`, $`L = k(s^{1/p})` and $`G = L^x` acting
on $`V = L` by multiplication, $`V` is simple, but $`L \otimes_{k} V` is the regular module of the
non-reduced ring $`L \otimes_{k} L`, which is not semisimple.

Over an arbitrary field $`k`, a semisimple representation on a plane in which some operator
$`\rho g` has an eigenvalue in $`k` without being a scalar also stays semisimple under every base
change
({forward}`Representation.isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two`).
Such a plane is either a sum of two lines or absolutely irreducible. This applies to a
two-dimensional Galois representation over a field of characteristic other than $`2` in which a
complex conjugation acts with trace $`0`.
-/

public section

open scoped TensorProduct MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (L : Type*) [Field L] [Algebra k L]

/-- The {lean}`k`-algebra map $`L[G] \to L \otimes_{k} B` sending $`c \cdot g` to
$`c \otimes \psi g`, for a {lean}`k`-algebra map $`\psi : k[G] \to B`: the identification
$`L[G] \simeq k[G] \otimes_{k} L \simeq L \otimes_{k} k[G]` followed by the tensor map of {lean}`ψ`.
-/
private noncomputable abbrev liftBaseChange {B : Type*} [Ring B] [Algebra k B]
    (ψ : k[G] →ₐ[k] B) : L[G] →ₐ[k] L ⊗[k] B :=
  (Algebra.TensorProduct.map (AlgHom.id k L) ψ).comp
    ((Algebra.TensorProduct.comm k k[G] L).toAlgHom.comp
      (MonoidAlgebra.tensorAlgEquiv k L G).symm.toAlgHom)

/-- $`r \in L[G]` acts on $`L \otimes_{k} V` through $`L \otimes_{k} B`, for $`B` the image of
$`k[G]` in $`\operatorname{End}_k(V)`, as it does through the base-changed representation. -/
private theorem tensorPairAction_liftBaseChange_apply (ρ : Representation k G V) (r : L[G])
    (x : L ⊗[k] V) :
    TauCeti.BialgebraModule.tensorPairAction k L V (A := L) (B := ρ.asAlgebraHom.range)
      (liftBaseChange L ρ.asAlgebraHom.rangeRestrict r) x =
      (ρ.baseChange L).asAlgebraHom r x := by
  induction r using MonoidAlgebra.induction_linear generalizing x with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g c =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul l v => simp [Subalgebra.smul_def, TensorProduct.smul_tmul']

/-- *Semisimplicity is preserved by base change over a perfect field.* A finite-dimensional
semisimple representation of a monoid over a perfect field {lean}`k` remains semisimple after
extending scalars to any field extension $`L / k`. -/
instance isSemisimpleRepresentation_baseChange [PerfectField k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  set ψ := ρ.asAlgebraHom.rangeRestrict
  have := ρ.isSemisimpleModule_range_asAlgebraHom
  let act := TauCeti.BialgebraModule.tensorPairAction k L V (A := L) (B := ρ.asAlgebraHom.range)
  let : Module (L ⊗[k] ρ.asAlgebraHom.range) (L ⊗[k] V) := Module.compHom _ act.toRingHom
  have hss := TauCeti.isSemisimpleModule_tensorProduct_of_perfectField (k := k)
    (A := ρ.asAlgebraHom.range) (M := V) L fun l l' a m ↦ by
      -- The action on `L ⊗[k] V` is `act` through `Module.compHom`.
      change act (l ⊗ₜ a) (l' ⊗ₜ m) = _
      simp [act]
  let : Module (L ⊗[k] ρ.asAlgebraHom.range) (ρ.baseChange L).asModule :=
    (inferInstance : Module (L ⊗[k] ρ.asAlgebraHom.range) (L ⊗[k] V))
  exact (RingHom.isSemisimpleModule_iff_of_surjective (M := (ρ.baseChange L).asModule)
    (liftBaseChange L ψ).toRingHom
    ((Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (AlgHom.rangeRestrict_surjective _)).comp
        ((Algebra.TensorProduct.comm k k[G] L).surjective.comp
          (MonoidAlgebra.tensorAlgEquiv k L G).symm.surjective))
    fun r x ↦ tensorPairAction_liftBaseChange_apply L ρ r x).mpr hss

/-- *Semisimplicity of a plane survives base change in the presence of a nonscalar operator with an
eigenvalue.* Let {lean}`ρ` be a semisimple representation of a monoid over any field {lean}`k` on a
plane, and suppose some operator {lean}`ρ g` has an eigenvalue $`a \in k` without being the scalar
{lean}`a`. Then the extension of scalars of {lean}`ρ` to every field {lean}`L` is semisimple;
{lean}`k` need not be perfect.

The operator {lean}`ρ g` cannot be dropped: for $`k = \mathbb{F}_2(s)`, the field $`k(\sqrt{s})`, on
which its group of units acts by multiplication, is an irreducible plane over {lean}`k`, while its
extension of scalars to $`k(\sqrt{s})` is the regular module of the non-reduced ring
$`k(\sqrt{s}) \otimes_{k} k(\sqrt{s})`. -/
theorem isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] (hdim : Module.finrank k V = 2)
    {g : G} {a : k} (ha : Module.End.HasEigenvalue (ρ g) a)
    (hne : ρ g ≠ algebraMap k (Module.End k V) a) :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  -- An irreducible `ρ` is absolutely irreducible, and stays so after extension of scalars.
  by_cases hρ : ρ.IsIrreducible
  · have := (isAbsolutelyIrreducible_baseChange_iff (K := L).mpr
      (isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two hρ hdim ha hne)).isIrreducible
    infer_instance
  -- Otherwise `ρ` is the sum of a proper nonzero subrepresentation `W` and a complement `W'`.
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨W, hWbot, hWtop⟩ : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! h
    exact hρ ⟨fun W ↦ (eq_or_ne W ⊥).imp_right (h W)⟩
  obtain ⟨W', hWW'⟩ := exists_isCompl W
  have hW'bot : W' ≠ ⊥ := fun h ↦ hWtop (by simpa [h] using hWW'.sup_eq_top)
  -- Both are lines, so their extensions of scalars are lines, hence irreducible.
  have hsum := Submodule.finrank_add_eq_of_isCompl (Subrepresentation.isCompl_toSubmodule.mpr hWW')
  have hpos (U : Subrepresentation ρ) (hU : U ≠ ⊥) : 0 < Module.finrank k U.toSubmodule :=
    Submodule.one_le_finrank_iff.mpr fun h ↦ hU (Subrepresentation.toSubmodule_injective
      (h.trans Subrepresentation.toSubmodule_bot.symm))
  have h₁ := hpos W hWbot
  have h₂ := hpos W' hW'bot
  have := isIrreducible_of_finrank_eq_one (W.toRepresentation.baseChange L)
    (by rw [Module.finrank_baseChange]; omega)
  have := isIrreducible_of_finrank_eq_one (W'.toRepresentation.baseChange L)
    (by rw [Module.finrank_baseChange]; omega)
  exact (((Subrepresentation.equivProdOfIsCompl hWW').baseChange L).trans
    (baseChangeProdEquiv _ _)).isSemisimpleRepresentation_iff.mpr inferInstance

end Representation
