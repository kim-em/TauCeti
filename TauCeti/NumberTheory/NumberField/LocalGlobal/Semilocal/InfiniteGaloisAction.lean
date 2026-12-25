/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup

import Mathlib.Algebra.Group.Pi.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the semi-local algebra at an infinite place

Let $`L/K` be an extension of number fields and $`v` an infinite place of $`K`. An automorphism
$`\sigma` of $`L/K` acts on the semi-local algebra $`K_v \otimes_{K} L` through the second factor,
by $`id \otimes \sigma`; this is the base change
{name}`TauCeti.Algebra.TensorProduct.baseChangeAutHom` of $`\sigma` to $`K_v`. Under the semi-local
decomposition $`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` it permutes the factors: the
component at $`\sigma \cdot w` of $`(id \otimes \sigma) z` is the component of $`z` at $`w`,
transported along the isomorphism of completions $`L_w \simeq L_{\sigma \cdot w}` induced by
$`\sigma`
({forward (full := TauCeti.GlobalNumberFields.infiniteSemilocalEquiv_baseChangeAutHom)}`infiniteSemilocalEquiv_baseChangeAutHom`).

When $`L/K` is Galois, the Galois group permutes the places above $`v` transitively, and the
stabilizer of one place $`w` — its decomposition group — acts on $`L_w`. The units of the
semi-local algebra are then *coinduced* from the decomposition group: as integral
representations of $`\operatorname{Gal}(L/K)`,

```
(K_v ⊗[K] L)ˣ ≅ Coind_{D_w}^{Gal(L/K)} L_wˣ,
```

the map sending $`y` to the function $`g \mapsto ((id \otimes g) y)_w`
({forward (full := TauCeti.GlobalNumberFields.infiniteSemilocalUnitsCoindIso)}`infiniteSemilocalUnitsCoindIso`);
as at the finite places, its bijectivity is an instance of
{name}`TauCeti.resCoindToHom_bijective_of_transport`. Shapiro's lemma therefore computes the
cohomology of $`\prod_{w \mid v} L_w^x` from the Galois cohomology of the archimedean local field
$`L_w`. This is the archimedean counterpart of
{name (scope := "TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction")}`TauCeti.semilocalUnitsCoindIso`
at the finite places.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.infiniteSemilocalUnitsRep`: the units of
  $`K_v \otimes_{K} L`, as an integral representation of $`\operatorname{Aut}(L/K)`.
* {forward}`TauCeti.GlobalNumberFields.infiniteDecompositionUnitsRep`: the units of $`L_w`, as an
  integral representation of the decomposition group of $`w`.
* {forward}`TauCeti.GlobalNumberFields.infiniteSemilocalUnitsToCoind`: the map
  $`y \mapsto (g \mapsto ((id \otimes g) y)_w)` into the coinduced representation.
* {forward}`TauCeti.GlobalNumberFields.infiniteSemilocalUnitsCoindIso`: for $`L/K` Galois, that map
  as an isomorphism of representations.

## Main results

* {forward}`TauCeti.GlobalNumberFields.infiniteSemilocalEquiv_baseChangeAutHom`: under the
  semi-local decomposition, $`id \otimes \sigma` carries the factor at $`w` to the factor at
  $`\sigma \cdot w` by the isomorphism of completions.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, §2 (the cohomology of $`\prod_{w \mid v} L_w^x`).
* J. Neukirch, _Algebraic Number Theory_, Chapter II, Proposition (8.3) and Chapter VI, §2.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace CategoryTheory
open scoped TensorProduct
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

section GaloisHom

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  {v : InfinitePlace K}

/-- *The Galois action permutes the semi-local factors.* If {lean}`σ` carries the place {lean}`w`
above {lean}`v` to {lean}`w'`, then the component at {lean}`w'` of $`(id \otimes \sigma) z` is the
component of {lean}`z` at {lean}`w`, transported along the isomorphism of completions
$`L_w \simeq L_{w'}` induced by {lean}`σ`. -/
theorem infiniteSemilocalEquiv_baseChangeAutHom (σ : L ≃ₐ[K] L)
    {w w' : {w : InfinitePlace L // w.LiesOver v}} (h : w'.val = σ • w.val)
    (z : v.Completion ⊗[K] L) :
    infiniteSemilocalEquiv L v (Algebra.TensorProduct.baseChangeAutHom v.Completion L σ z) w' =
      completionCongr v σ h (infiniteSemilocalEquiv L v z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Algebra.TensorProduct.baseChangeAutHom_tmul, infiniteSemilocalEquiv_tmul,
      infiniteSemilocalEquiv_tmul, map_mul, AlgEquiv.commutes,
      NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe,
      NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe, completionCongr_algebraMap]
  | add x y hx hy => simp [map_add, hx, hy]

end GaloisHom

section Coinduction

universe u

variable {K : Type u} [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] (v : InfinitePlace K)

/-- The units of the semi-local algebra $`K_v \otimes_{K} L` at an infinite place {lean}`v`, as an
integral representation of $`\operatorname{Aut}(L/K)` acting through
{name}`Algebra.TensorProduct.baseChangeAutHom`. -/
abbrev infiniteSemilocalUnitsRep : Rep ℤ (L ≃ₐ[K] L) :=
  Rep.res (Algebra.TensorProduct.baseChangeAutHom v.Completion L)
    (Rep.ofAlgebraAutOnUnits v.Completion (v.Completion ⊗[K] L))

variable {L} (w : InfinitePlace L) [w.LiesOver v]

/-- The units of the completion $`L_w` at an infinite place, as an integral representation of the
decomposition group of {lean}`w` acting through {name}`decompositionHom`. -/
abbrev infiniteDecompositionUnitsRep : Rep ℤ (MulAction.stabilizer (L ≃ₐ[K] L) w) :=
  Rep.res (decompositionHom v w) (Rep.ofAlgebraAutOnUnits v.Completion w.Completion)

/-- The component at {lean}`w` of the semi-local units, an equivariant map for the decomposition
group of {lean}`w`. -/
private def infiniteSemilocalUnitsComponent :
    Rep.res (MulAction.stabilizer (L ≃ₐ[K] L) w).subtype (infiniteSemilocalUnitsRep L v) ⟶
      infiniteDecompositionUnitsRep v w :=
  Rep.ofHom ⟨(Units.map ((Pi.evalMonoidHom
      (fun w' : {w : InfinitePlace L // w.LiesOver v} ↦ w'.val.Completion) ⟨w, ‹_›⟩).comp
      (infiniteSemilocalEquiv L v : v.Completion ⊗[K] L →* _))).toAdditive.toIntLinearMap,
    fun d ↦ LinearMap.ext fun y : Additive (v.Completion ⊗[K] L)ˣ ↦
      Additive.toMul.injective <| Units.ext <|
        -- an element of the decomposition group fixes `w`, so it acts on the factor at `w`
        (infiniteSemilocalEquiv_baseChangeAutHom (w := ⟨w, ‹_›⟩) (w' := ⟨w, ‹_›⟩)
          (d : L ≃ₐ[K] L) (MulAction.mem_stabilizer_iff.mp d.property).symm _).trans
            (DFunLike.congr_fun (decompositionHom_apply d) _).symm⟩

/-- The map $`y \mapsto (g \mapsto ((id \otimes g) y)_w)` from the semi-local units at an infinite
place to the representation coinduced from the units of $`L_w`. It is the morphism adjoint to the
projection to the factor at {lean}`w`, which is equivariant for the decomposition group of
{lean}`w`. -/
def infiniteSemilocalUnitsToCoind :
    infiniteSemilocalUnitsRep L v ⟶
      Rep.coind (MulAction.stabilizer (L ≃ₐ[K] L) w).subtype
        (infiniteDecompositionUnitsRep v w) :=
  Rep.resCoindToHom _ _ _ (infiniteSemilocalUnitsComponent v w)

/-- The value of {name}`infiniteSemilocalUnitsToCoind` at {lean}`g` is the component at {lean}`w` of
$`(id \otimes g) y`. -/
theorem infiniteSemilocalUnitsToCoind_apply (y : (v.Completion ⊗[K] L)ˣ) (g : L ≃ₐ[K] L) :
    ((Additive.toMul (α := w.Completionˣ)
      (((infiniteSemilocalUnitsToCoind v w).hom (Additive.ofMul y)).val g) : w.Completionˣ) :
        w.Completion) =
      infiniteSemilocalEquiv L v (Algebra.TensorProduct.baseChangeAutHom v.Completion L g y)
        ⟨w, ‹_›⟩ :=
  (rfl)

omit [NumberField K] [NumberField L] in
/-- For $`L/K` Galois, every place above {lean}`v` is carried to {lean}`w` by some automorphism. -/
private theorem exists_eq_smul [IsGalois K L] (w' : {w' : InfinitePlace L // w'.LiesOver v}) :
    ∃ g : L ≃ₐ[K] L, w = g • w'.val := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) (w := w'.val) (w' := w)
    (by rw [LiesOver.comap_eq w'.val v, LiesOver.comap_eq w v])
  exact ⟨g, hg.symm⟩

omit [NumberField K] [NumberField L] in
/-- Every automorphism carries some place above {lean}`v` to {lean}`w`, namely the translate of
{lean}`w` by its inverse. -/
private theorem exists_place_eq_smul (g : L ≃ₐ[K] L) :
    ∃ w' : {w' : InfinitePlace L // w'.LiesOver v}, w = g • w'.val :=
  ⟨⟨g⁻¹ • w, inferInstance⟩, (smul_inv_smul g w).symm⟩

/-- For $`L/K` Galois, {name}`infiniteSemilocalUnitsToCoind` is bijective: the semi-local units are
the product of the units of the completions above {lean}`v`, which $`id \otimes g` permutes through
{name}`completionCongr`. -/
private theorem infiniteSemilocalUnitsToCoind_bijective [IsGalois K L] :
    Function.Bijective (infiniteSemilocalUnitsToCoind v w).hom :=
  resCoindToHom_bijective_of_transport (p := fun i : {w : InfinitePlace L // w.LiesOver v} ↦ i.val)
    (w := ⟨w, ‹_›⟩) (M := fun i ↦ i.val.Completionˣ)
    (T := fun g _ _ h ↦ (Units.mapEquiv (completionCongr v g h).toMulEquiv).toEquiv)
    (infiniteSemilocalUnitsComponent v w)
    (Additive.toMul.trans
      ((Units.mapEquiv (infiniteSemilocalEquiv L v).toMulEquiv).trans MulEquiv.piUnits).toEquiv)
    (fun g y _ _ h ↦ Units.ext (infiniteSemilocalEquiv_baseChangeAutHom g h
      (Additive.toMul (α := (v.Completion ⊗[K] L)ˣ) y).val)) Additive.toMul (fun _ ↦ rfl)
    (exists_eq_smul v w) (exists_place_eq_smul v w)

/-- *The semi-local units at an infinite place are coinduced.* For $`L/K` Galois and {lean}`w` a
place above the infinite place {lean}`v`, the units of $`K_v \otimes_{K} L` are, as an integral
representation of $`\operatorname{Gal}(L/K)`, coinduced from the units of $`L_w` as a representation
of the decomposition group of {lean}`w`. -/
def infiniteSemilocalUnitsCoindIso [IsGalois K L] :
    infiniteSemilocalUnitsRep L v ≅
      Rep.coind (MulAction.stabilizer (L ≃ₐ[K] L) w).subtype
        (infiniteDecompositionUnitsRep v w) :=
  Rep.mkIso ((infiniteSemilocalUnitsToCoind v w).hom.ofBijective
    (infiniteSemilocalUnitsToCoind_bijective v w))

/-- The coinduction isomorphism is {name}`infiniteSemilocalUnitsToCoind`. -/
@[simp]
theorem infiniteSemilocalUnitsCoindIso_hom [IsGalois K L] :
    (infiniteSemilocalUnitsCoindIso v w).hom = infiniteSemilocalUnitsToCoind v w :=
  (rfl)

end Coinduction

end TauCeti.GlobalNumberFields
