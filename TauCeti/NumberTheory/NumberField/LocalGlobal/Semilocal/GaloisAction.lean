/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.NumberTheory.RamificationInertia.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the semi-local algebra

Let $`L/K` be an extension of number fields and $`v` a finite place of $`K`. An automorphism
$`\sigma` of $`L/K` acts on the semi-local algebra $`K_v \otimes_{K} L` through the second factor,
by $`id \otimes \sigma`; this is the base change
{name}`TauCeti.Algebra.TensorProduct.baseChangeAutHom` of $`\sigma` to $`K_v`. Under the semi-local
decomposition $`K_v \otimes_{K} L \simeq \prod_{w \mid v} L_w` it permutes the factors: the
component at $`\sigma \cdot w` of $`(id \otimes \sigma) z` is the component of $`z` at $`w`,
transported along the isomorphism of completions $`L_w \simeq L_{\sigma \cdot w}` induced by
$`\sigma`
({forward (full := TauCeti.semilocalEquiv_baseChangeAutHom)}`semilocalEquiv_baseChangeAutHom`). This
is the action under which the adelic Galois action of $`L/K` restricts to the components above $`v`
({name (scope := "TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele")}`TauCeti.finiteAdeleSemilocalHom_finiteAdeleEquiv`).

When $`L/K` is Galois, the Galois group permutes the places above $`v` transitively, and the
stabilizer of one place $`w` — its decomposition group — acts on $`L_w`. The units of the
semi-local algebra are then *coinduced* from the decomposition group: as integral
representations of $`\operatorname{Gal}(L/K)`,

```
(K_v ⊗[K] L)ˣ ≅ Coind_{D_w}^{Gal(L/K)} L_wˣ,
```

the map sending $`y` to the function $`g \mapsto ((id \otimes g) y)_w`
({forward (full := TauCeti.semilocalUnitsCoindIso)}`semilocalUnitsCoindIso`); its bijectivity is an
instance of {name}`TauCeti.resCoindToHom_bijective_of_transport`. Shapiro's lemma therefore computes
the cohomology of the semi-local units from the local Galois cohomology of $`L_w^x`.

## Main definitions

* {forward}`TauCeti.semilocalUnitsRep`: the units of $`K_v \otimes_{K} L`, as an integral
  representation of $`\operatorname{Aut}(L/K)`.
* {forward}`TauCeti.decompositionUnitsRep`: the units of $`L_w`, as an integral representation of
  the decomposition group of $`w`.
* {forward}`TauCeti.semilocalUnitsToCoind`: the map $`y \mapsto (g \mapsto ((id \otimes g) y)_w)`
  into the coinduced representation.
* {forward}`TauCeti.semilocalUnitsCoindIso`: for $`L/K` Galois, that map as an isomorphism of
  representations.

## Main results

* {forward}`TauCeti.semilocalEquiv_baseChangeAutHom`: under the semi-local decomposition,
  $`id \otimes \sigma` carries the factor at $`w` to the factor at $`\sigma \cdot w` by the
  isomorphism of completions.
* {forward}`TauCeti.semilocalUnitsCoindIso`: the semi-local units are coinduced from one completion.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, §2 (the cohomology of $`\prod_{w \mid v} L_w^x`).
* J. Neukirch, _Algebraic Number Theory_, Chapter II, Proposition (8.3) and Chapter VI, §2.
-/

public section
noncomputable section

open IsDedekindDomain NumberField CategoryTheory
open scoped TensorProduct NumberField AdicCompletionExtension Pointwise

namespace TauCeti

open IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

section GaloisHom

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝒪 K)}

/-- *The Galois action permutes the semi-local factors.* If {lean}`σ` carries the place {lean}`w`
above {lean}`v` to {lean}`w'`, then the component at {lean}`w'` of $`(id \otimes \sigma) z` is the
component of {lean}`z` at {lean}`w`, transported along the isomorphism of completions
$`L_w \simeq L_{w'}` induced by {lean}`σ`. -/
theorem semilocalEquiv_baseChangeAutHom (σ : L ≃ₐ[K] L)
    {w w' : {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.asIdeal}}
    (h : w'.val.asIdeal = σ • w.val.asIdeal) (z : v.adicCompletion K ⊗[K] L) :
    v.adicCompletionSemilocalEquiv K (𝒪 L) L
        (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion K) L σ z) w' =
      completionCongr v σ h (v.adicCompletionSemilocalEquiv K (𝒪 L) L z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Algebra.TensorProduct.baseChangeAutHom_tmul, adicCompletionSemilocalEquiv_tmul,
      adicCompletionSemilocalEquiv_tmul, map_mul, AlgEquiv.commutes, completionCongr_algebraMap]
  | add x y hx hy => simp [map_add, hx, hy]

end GaloisHom

section Coinduction

universe u

variable {K : Type u} [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] (v : HeightOneSpectrum (𝒪 K))

/-- The units of the semi-local algebra $`K_v \otimes_{K} L`, as an integral representation of
$`\operatorname{Aut}(L/K)` acting through {name}`Algebra.TensorProduct.baseChangeAutHom`. -/
abbrev semilocalUnitsRep : Rep ℤ (L ≃ₐ[K] L) :=
  Rep.res (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion K) L)
    (Rep.ofAlgebraAutOnUnits (v.adicCompletion K) (v.adicCompletion K ⊗[K] L))

variable {L} (w : HeightOneSpectrum (𝒪 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- The units of the completion $`L_w`, as an integral representation of the decomposition group
of {lean}`w` acting through {name}`decompositionHom`. -/
abbrev decompositionUnitsRep : Rep ℤ (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :=
  Rep.res (decompositionHom v w)
    (Rep.ofAlgebraAutOnUnits (v.adicCompletion K) (w.adicCompletion L))

/-- The component at {lean}`w` of the semi-local units, an equivariant map for the decomposition
group of {lean}`w`. -/
private def semilocalUnitsComponent :
    Rep.res (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal).subtype (semilocalUnitsRep L v) ⟶
      decompositionUnitsRep v w :=
  Rep.ofHom ⟨(Units.map ((Pi.evalMonoidHom
      (fun w' : {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.asIdeal} ↦
        w'.val.adicCompletion L) ⟨w, ‹_›⟩).comp
      (v.adicCompletionSemilocalEquiv K (𝒪 L) L :
        v.adicCompletion K ⊗[K] L →* _))).toAdditive.toIntLinearMap,
    fun d ↦ LinearMap.ext fun y : Additive (v.adicCompletion K ⊗[K] L)ˣ ↦
      Additive.toMul.injective <| Units.ext <|
        -- an element of the decomposition group fixes `w`, so it acts on the factor at `w`
        (semilocalEquiv_baseChangeAutHom (w := ⟨w, ‹_›⟩) (w' := ⟨w, ‹_›⟩) (d : L ≃ₐ[K] L)
          (MulAction.mem_stabilizer_iff.mp d.property).symm _).trans
            (DFunLike.congr_fun (decompositionHom_apply d) _).symm⟩

/-- The map $`y \mapsto (g \mapsto ((id \otimes g) y)_w)` from the semi-local units to the
representation coinduced from the units of $`L_w`. It is the morphism adjoint to the projection to
the factor at {lean}`w`, which is equivariant for the decomposition group of {lean}`w`. -/
def semilocalUnitsToCoind :
    semilocalUnitsRep L v ⟶
      Rep.coind (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal).subtype (decompositionUnitsRep v w) :=
  Rep.resCoindToHom _ _ _ (semilocalUnitsComponent v w)

/-- The value of {name}`semilocalUnitsToCoind` at {lean}`g` is the component at {lean}`w` of
$`(id \otimes g) y`. -/
theorem semilocalUnitsToCoind_apply (y : (v.adicCompletion K ⊗[K] L)ˣ) (g : L ≃ₐ[K] L) :
    ((Additive.toMul (α := (w.adicCompletion L)ˣ)
      (((semilocalUnitsToCoind v w).hom (Additive.ofMul y)).val g) : (w.adicCompletion L)ˣ) :
        w.adicCompletion L) =
      v.adicCompletionSemilocalEquiv K (𝒪 L) L
        (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion K) L g y)
        ⟨w, ‹_›⟩ :=
  (rfl)

/-- For $`L/K` Galois, every place above {lean}`v` is carried to {lean}`w` by some automorphism. -/
private theorem exists_asIdeal_eq_smul [IsGalois K L]
    (w' : {w' : HeightOneSpectrum (𝒪 L) // w'.asIdeal.LiesOver v.asIdeal}) :
    ∃ g : L ≃ₐ[K] L, w.asIdeal = g • w'.val.asIdeal := by
  have := w'.property
  obtain ⟨g, hg⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w'.val.asIdeal w.asIdeal (L ≃ₐ[K] L)
  exact ⟨g, hg.symm⟩

/-- Every automorphism carries some place above {lean}`v` to {lean}`w`, namely the translate of
{lean}`w` by its inverse. -/
private theorem exists_place_asIdeal_eq_smul (g : L ≃ₐ[K] L) :
    ∃ w' : {w' : HeightOneSpectrum (𝒪 L) // w'.asIdeal.LiesOver v.asIdeal},
      w.asIdeal = g • w'.val.asIdeal :=
  ⟨(liesOverEquivPrimesOver (𝒪 L) v).symm (g⁻¹ • liesOverEquivPrimesOver (𝒪 L) v ⟨w, ‹_›⟩), by
    rw [liesOverEquivPrimesOver_symm_apply, coe_smul_primesOver_ringOfIntegers,
      liesOverEquivPrimesOver_apply, smul_inv_smul]⟩

/-- For $`L/K` Galois, {name}`semilocalUnitsToCoind` is bijective: the semi-local units are the
product of the units of the completions above {lean}`v`, which $`id \otimes g` permutes through
{name}`completionCongr`. -/
private theorem semilocalUnitsToCoind_bijective [IsGalois K L] :
    Function.Bijective (semilocalUnitsToCoind v w).hom :=
  resCoindToHom_bijective_of_transport
    (p := fun i : {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.asIdeal} ↦ i.val.asIdeal)
    (w := ⟨w, ‹_›⟩) (M := fun i ↦ (i.val.adicCompletion L)ˣ)
    (T := fun g _ _ h ↦ (Units.mapEquiv (completionCongr v g h).toMulEquiv).toEquiv)
    (semilocalUnitsComponent v w)
    (Additive.toMul.trans
      ((Units.mapEquiv (v.adicCompletionSemilocalEquiv K (𝒪 L) L).toMulEquiv).trans
        MulEquiv.piUnits).toEquiv)
    (fun g y _ _ h ↦ Units.ext (semilocalEquiv_baseChangeAutHom g h
      (Additive.toMul (α := (v.adicCompletion K ⊗[K] L)ˣ) y).val)) Additive.toMul (fun _ ↦ rfl)
    (exists_asIdeal_eq_smul v w) (exists_place_asIdeal_eq_smul v w)

/-- *The semi-local units are coinduced.* For $`L/K` Galois and {lean}`w` a place above {lean}`v`,
the units of $`K_v \otimes_{K} L` are, as an integral representation of $`\operatorname{Gal}(L/K)`,
coinduced from the units of $`L_w` as a representation of the decomposition group of {lean}`w`. -/
def semilocalUnitsCoindIso [IsGalois K L] :
    semilocalUnitsRep L v ≅
      Rep.coind (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal).subtype (decompositionUnitsRep v w) :=
  Rep.mkIso ((semilocalUnitsToCoind v w).hom.ofBijective
    (semilocalUnitsToCoind_bijective v w))

/-- The coinduction isomorphism is {name}`semilocalUnitsToCoind`. -/
@[simp]
theorem semilocalUnitsCoindIso_hom [IsGalois K L] :
    (semilocalUnitsCoindIso v w).hom = semilocalUnitsToCoind v w :=
  (rfl)

end Coinduction

end TauCeti
