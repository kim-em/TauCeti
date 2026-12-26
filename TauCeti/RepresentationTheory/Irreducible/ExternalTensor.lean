/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.Algebra.TensorProduct.SimpleModule
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Simple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Irreducible representations of a product of monoids

Let $`G` and $`H` be monoids and $`k` a field. The external tensor product $`\rho \boxtimes \sigma`
of irreducible representations $`\rho` of $`G` and $`\sigma` of $`H` is an irreducible
representation of $`G \times H` when $`k` is algebraically closed and $`\rho` is finite-dimensional
({name}`Representation.isIrreducible_externalTensor`). This file proves the converse classification:

* over an algebraically closed field, every finite-dimensional irreducible representation of
  $`G \times H` is equivalent to such an external tensor product of finite-dimensional irreducible
  representations ({forward}`Representation.exists_isIrreducible_nonempty_equiv_externalTensor`);
* over any field, $`\rho \boxtimes \sigma` and $`\rho' \boxtimes \sigma'`, with all four factors
  irreducible, are equivalent exactly when $`\rho \cong \rho'` and $`\sigma \cong \sigma'`
  ({forward}`Representation.nonempty_equiv_externalTensor_iff`).

Over an algebraically closed field, where each $`V \boxtimes W` of finite-dimensional simple factors
is simple by {name}`Representation.isIrreducible_externalTensor`, these say that
$`(V, W) \mapsto V \boxtimes W` is a bijection from pairs of isomorphism classes of simple objects
of {name}`FDRep` $`k` $`G` and {name}`FDRep` $`k` $`H` onto the isomorphism classes of simple
objects of {name}`FDRep` $`k` $`(G \times H)`; the existence and uniqueness of the factors is
{forward}`FDRep.externalTensor_classification`. No finiteness, compactness or semisimplicity of the
monoids is assumed. For topological monoids the factors of a continuous representation are again
continuous
({name (scope := "TauCeti.RepresentationTheory.FDRep.Continuous.External")}`FDRep.exists_isContinuous_iso_externalTensor`),
so for compact groups this describes the irreducible classes of the representation ring
$`R(G \times H)` through those of $`R(G)` and $`R(H)`.

## The argument

A representation $`\tau` of $`G \times H` on $`U` is a module over $`k[G \times H]`, hence over
$`k[G] \otimes_{k} k[H]` through {name}`TauCeti.MonoidAlgebra.prodTensorBialgEquiv`; there
$`a \otimes b` acts by $`a` through $`G \times 1` and by $`b` through $`1 \times H`. A subspace
stable under this algebra is stable under every $`\tau (g, h)`, so $`U` is a simple module when
$`\tau` is irreducible. Flath's factorization of simple modules over a tensor product of algebras
({name}`TauCeti.exists_tensorProduct_equiv_of_isSimpleModule`) writes such a finite-dimensional
module as $`V \otimes_{k} W` for simple modules $`V` over $`k[G]` and $`W` over $`k[H]`, which are
irreducible representations of $`G` and $`H`
({name}`TauCeti.Representation.isIrreducible_ofModule'_iff`). Conversely, on $`V \otimes_{k} W` the
algebra $`k[G] \otimes_{k} k[H]` acts through $`\rho \boxtimes \sigma`, and an equivalence of
representations of $`G \times H` commutes with this action, so the uniqueness of the factors of a
tensor product of simple modules ({name}`TauCeti.nonempty_linearEquiv_of_tensorPairAction_equiv`)
gives the uniqueness statement.

## Main results

* {forward}`Representation.exists_isIrreducible_nonempty_equiv_externalTensor`: every
  finite-dimensional irreducible representation of $`G \times H` over an algebraically closed field
  is an external tensor product of finite-dimensional irreducible representations.
* {forward}`Representation.nonempty_equiv_externalTensor_iff`: external tensor products of
  irreducible representations are equivalent exactly when their factors are.
* {forward}`FDRep.externalTensor_classification`: every simple object of
  {forward_lean}`FDRep k (G × H)` is an external tensor product of simple objects, with factors
  unique up to isomorphism.

## References

* D. Flath, _Decomposition of representations into tensor products_, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183,
  Theorem 1.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, Springer GTM 129 (1991),
  Exercise 2.36.
-/

public section

open scoped MonoidAlgebra TensorProduct
open TauCeti.MonoidAlgebra (prodTensorBialgEquiv)
open TauCeti.Representation (isIrreducible_ofModule'_iff)

namespace Representation

universe u

variable {k G H : Type*} [Field k] [Monoid G] [Monoid H]

section OfModule

variable {V : Type*} [AddCommGroup V] [Module k V] [Module k[G] V]

/-- If $`k[G]` acts on {lean}`V` through a representation {lean}`ρ`, as it does for
{lean}`Module.compHom V ρ.asAlgebraHom.toRingHom`, then this action is compatible with that of
{lean}`k`, {name (full := Representation.ofModule')}`ofModule'` applied to {lean}`V` recovers
{lean}`ρ`, and {lean}`V` is a simple $`k[G]`-module exactly when {lean}`ρ` is irreducible. -/
private theorem exists_isScalarTower_ofModule'_eq (ρ : Representation k G V)
    (hV : ∀ (a : k[G]) (v : V), a • v = ρ.asAlgebraHom a v) :
    ∃ _ : IsScalarTower k k[G] V,
      ofModule' V = ρ ∧ (IsSimpleModule k[G] V ↔ ρ.IsIrreducible) := by
  have : IsScalarTower k k[G] V := ⟨fun c a v ↦ by simp [hV]⟩
  have hρ : ofModule' V = ρ := by ext g v; simp [hV]
  exact ⟨this, hρ, by rw [← isIrreducible_ofModule'_iff, hρ]⟩

end OfModule

section TensorAlgebra

variable {V W : Type*} [AddCommGroup V] [Module k V] [Module k[G] V] [IsScalarTower k k[G] V]
  [AddCommGroup W] [Module k W] [Module k[H] W] [IsScalarTower k k[H] W]

/-- On a tensor product $`V \otimes_{k} W` of modules over $`k[G]` and $`k[H]`, the algebra
$`k[G] \otimes_{k} k[H]` acts through the external tensor product of the representations they carry,
transported along {lean}`k[G × H] ≃ₐ[k] k[G] ⊗[k] k[H]`. -/
private theorem tensorPairAction_eq_asAlgebraHom_comp :
    TauCeti.BialgebraModule.tensorPairAction k V W (A := k[G]) (B := k[H]) =
      ((ofModule' V).externalTensor (ofModule' W)).asAlgebraHom.comp
        (prodTensorBialgEquiv k (G := G) (H := H)).symm.toAlgEquiv.toAlgHom := by
  refine Algebra.TensorProduct.ext (MonoidAlgebra.algHom_ext (fun g ↦ ?_) (Subsingleton.elim _ _))
    (MonoidAlgebra.algHom_ext (fun h ↦ ?_) (Subsingleton.elim _ _)) <;>
  · ext v w
    -- Once the action on `V ⊗[k] W` is evaluated, write the remaining `1` as `single 1 1` to
    -- evaluate `prodTensorBialgEquiv` on a pure tensor of basis elements.
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
      TensorProduct.curry_apply, TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul]
    simp [MonoidAlgebra.one_def (R := k) (M := G), MonoidAlgebra.one_def (R := k) (M := H)]

end TensorAlgebra

variable {V W V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- *External tensor products of irreducibles are equivalent exactly when their factors are.* For
representations {lean}`ρ`, {lean}`ρ'` of a monoid {lean}`G` and {lean}`σ`, {lean}`σ'` of a monoid
{lean}`H`, all irreducible, $`\rho \boxtimes \sigma \cong \rho' \boxtimes \sigma'` if and only if
$`\rho \cong \rho'` and $`\sigma \cong \sigma'`. No finiteness or algebraic closedness is needed. -/
@[simp]
theorem nonempty_equiv_externalTensor_iff (ρ : Representation k G V) (σ : Representation k H W)
    (ρ' : Representation k G V') (σ' : Representation k H W') [ρ.IsIrreducible] [σ.IsIrreducible]
    [ρ'.IsIrreducible] [σ'.IsIrreducible] :
    Nonempty ((ρ.externalTensor σ).Equiv (ρ'.externalTensor σ')) ↔
      Nonempty (ρ.Equiv ρ') ∧ Nonempty (σ.Equiv σ') := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨⟨e⟩, ⟨f⟩⟩ ↦ ⟨e.externalTensor f⟩⟩
  -- Make the group algebras act on the four carriers through the four representations.
  let _ : Module k[G] V := Module.compHom V ρ.asAlgebraHom.toRingHom
  let _ : Module k[H] W := Module.compHom W σ.asAlgebraHom.toRingHom
  let _ : Module k[G] V' := Module.compHom V' ρ'.asAlgebraHom.toRingHom
  let _ : Module k[H] W' := Module.compHom W' σ'.asAlgebraHom.toRingHom
  -- `Module.compHom` acts through the algebra map; these equations hold by definition.
  have hV (a : k[G]) (v : V) : a • v = ρ.asAlgebraHom a v := rfl
  have hW (b : k[H]) (w : W) : b • w = σ.asAlgebraHom b w := rfl
  have hV' (a : k[G]) (v : V') : a • v = ρ'.asAlgebraHom a v := rfl
  have hW' (b : k[H]) (w : W') : b • w = σ'.asAlgebraHom b w := rfl
  obtain ⟨_, hρ, hsV⟩ := exists_isScalarTower_ofModule'_eq ρ hV
  obtain ⟨_, hσ, hsW⟩ := exists_isScalarTower_ofModule'_eq σ hW
  obtain ⟨_, hρ', hsV'⟩ := exists_isScalarTower_ofModule'_eq ρ' hV'
  obtain ⟨_, hσ', hsW'⟩ := exists_isScalarTower_ofModule'_eq σ' hW'
  have := hsV.2 ‹_›
  have := hsW.2 ‹_›
  have := hsV'.2 ‹_›
  have := hsW'.2 ‹_›
  -- `e` commutes with the action of `k[G × H]`, hence with that of `k[G] ⊗[k] k[H]`.
  obtain ⟨⟨f⟩, ⟨f'⟩⟩ := TauCeti.nonempty_linearEquiv_of_tensorPairAction_equiv
    (A := k[G]) (B := k[H]) e.toLinearEquiv fun t x ↦ by
      rw [tensorPairAction_eq_asAlgebraHom_comp, tensorPairAction_eq_asAlgebraHom_comp,
        hρ, hσ, hρ', hσ']
      exact e.toIntertwiningMap.apply_asAlgebraHom _ x
  refine ⟨⟨.mk (f.restrictScalars k) fun g ↦ LinearMap.ext fun v ↦ ?_⟩,
    ⟨.mk (f'.restrictScalars k) fun h ↦ LinearMap.ext fun w ↦ ?_⟩⟩
  · simpa [hV, hV'] using f.map_smul (MonoidAlgebra.single g 1) v
  · simpa [hW, hW'] using f'.map_smul (MonoidAlgebra.single h 1) w

/-- *Every irreducible representation of a product of monoids is an external tensor product.* Over
an algebraically closed field {lean}`k`, a finite-dimensional irreducible representation {lean}`τ`
of $`G \times H` is equivalent to $`\rho \boxtimes \sigma` for finite-dimensional irreducible
representations $`\rho` of {lean}`G` and $`\sigma` of {lean}`H`, whose carriers lie in the universe
of the carrier of {lean}`τ`. The factors are unique up to equivalence
({name}`Representation.nonempty_equiv_externalTensor_iff`). -/
theorem exists_isIrreducible_nonempty_equiv_externalTensor [IsAlgClosed k] {U : Type u}
    [AddCommGroup U] [Module k U] [FiniteDimensional k U] (τ : Representation k (G × H) U)
    [τ.IsIrreducible] :
    ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : AddCommGroup W) (_ : Module k W)
      (ρ : Representation k G V) (σ : Representation k H W),
      FiniteDimensional k V ∧ FiniteDimensional k W ∧ ρ.IsIrreducible ∧ σ.IsIrreducible ∧
        Nonempty (τ.Equiv (ρ.externalTensor σ)) := by
  -- `U` is a module over `k[G] ⊗[k] k[H] ≃ₐ[k] k[G × H]`, and it is simple.
  let φ :=
    τ.asAlgebraHom.comp (prodTensorBialgEquiv k (G := G) (H := H)).symm.toAlgEquiv.toAlgHom
  let _ : Module (k[G] ⊗[k] k[H]) U := Module.compHom U φ.toRingHom
  -- `Module.compHom` acts through the algebra map; this equation holds by definition.
  have hU (t : k[G] ⊗[k] k[H]) (u : U) : t • u = φ t u := rfl
  have : IsScalarTower k (k[G] ⊗[k] k[H]) U := ⟨fun c t u ↦ by simp [hU, φ]⟩
  have : IsSimpleModule (k[G] ⊗[k] k[H]) U := by
    have : Nontrivial U := IsIrreducible.nontrivial ‹_›
    refine { eq_bot_or_eq_top := fun N ↦ ?_ }
    -- A submodule is a subrepresentation, since `(g, h)` acts as `single g 1 ⊗ single h 1`.
    let S : Subrepresentation τ :=
      ⟨N.restrictScalars k, fun p u hu ↦ by
        simpa [hU, φ] using
          N.smul_mem (MonoidAlgebra.single p.1 1 ⊗ₜ MonoidAlgebra.single p.2 1) hu⟩
    refine (eq_bot_or_eq_top S).imp (fun h ↦ ?_) (fun h ↦ ?_)
    · exact (Submodule.restrictScalars_eq_bot_iff k (k[G] ⊗[k] k[H]) U).1
        ((congrArg Subrepresentation.toSubmodule h).trans Subrepresentation.toSubmodule_bot)
    · exact (Submodule.restrictScalars_eq_top_iff k (k[G] ⊗[k] k[H]) U).1
        ((congrArg Subrepresentation.toSubmodule h).trans Subrepresentation.toSubmodule_top)
  -- Flath's factorization of the simple module `U`.
  obtain ⟨V, W, _, _, _, _, _, _, _, _, hV, hW, _, _, e, he⟩ :=
    TauCeti.exists_tensorProduct_equiv_of_isSimpleModule k k[G] k[H] U
  refine ⟨V, W, _, _, _, _, ofModule' V, ofModule' W, ‹_›, ‹_›,
    (isIrreducible_ofModule'_iff V).2 hV, (isIrreducible_ofModule'_iff W).2 hW,
    ⟨(Equiv.mk e fun p ↦ LinearMap.ext fun x ↦ ?_).symm⟩⟩
  simpa [tensorPairAction_eq_asAlgebraHom_comp, hU, φ] using
    he (MonoidAlgebra.single p.1 1 ⊗ₜ MonoidAlgebra.single p.2 1) x

end Representation

namespace FDRep

open CategoryTheory TauCeti

universe u v w

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G] [Monoid H]

/-- *Every simple representation of a product of monoids is an external tensor product of simple
representations*, over an algebraically closed field. The factors are unique up to
isomorphism. -/
theorem externalTensor_classification [IsAlgClosed k] (X : FDRep k (G × H)) [Simple X] :
    ∃ (V : FDRep k G) (W : FDRep k H), Simple V ∧ Simple W ∧
      Nonempty (X ≅ FDRep.of (Representation.externalTensor V.ρ W.ρ)) ∧
      ∀ (V' : FDRep k G) (W' : FDRep k H), Simple V' → Simple W' →
        Nonempty (X ≅ FDRep.of (Representation.externalTensor V'.ρ W'.ρ)) →
          Nonempty (V ≅ V') ∧ Nonempty (W ≅ W') := by
  have := isIrreducible_of_simple X
  obtain ⟨V, W, _, _, _, _, ρ, σ, _, _, hρ, hσ, he⟩ :=
    Representation.exists_isIrreducible_nonempty_equiv_externalTensor X.ρ
  let V₀ := FDRep.of ρ
  let W₀ := FDRep.of σ
  have hV₀ : Simple V₀ := (simple_iff_isIrreducible V₀).mpr (by simpa only [V₀, of_ρ'] using hρ)
  have hW₀ : Simple W₀ := (simple_iff_isIrreducible W₀).mpr (by simpa only [W₀, of_ρ'] using hσ)
  obtain ⟨i⟩ : Nonempty (X ≅ FDRep.of (Representation.externalTensor V₀.ρ W₀.ρ)) :=
    nonempty_fdRepIso_iff.2 he
  refine ⟨V₀, W₀, hV₀, hW₀, ⟨i⟩, fun V' W' hV' hW' ⟨j⟩ ↦ ?_⟩
  have := isIrreducible_of_simple V₀
  have := isIrreducible_of_simple W₀
  have := isIrreducible_of_simple V'
  have := isIrreducible_of_simple W'
  obtain ⟨hf, hg⟩ := (Representation.nonempty_equiv_externalTensor_iff V₀.ρ W₀.ρ V'.ρ W'.ρ).mp
    (nonempty_fdRepIso_iff.1 ⟨i.symm ≪≫ j⟩)
  exact ⟨nonempty_fdRepIso_iff.2 hf, nonempty_fdRepIso_iff.2 hg⟩

end FDRep
