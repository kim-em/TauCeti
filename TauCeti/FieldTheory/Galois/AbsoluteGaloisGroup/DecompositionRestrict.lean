/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the abelianized absolute Galois group of an extension to a finite normal layer

Let $`F/K` be a field extension, not necessarily algebraic, and $`L/K` a finite normal extension.
Every $`K`-embedding $`j \colon L \to_K F^{alg}` into an algebraic closure of $`F` has a
$`G_F`-stable image, because $`L/K` is normal, so an automorphism
$`\tau \in G_F = \operatorname{Gal}(F^{alg}/F)` induces the automorphism $`\sigma` of $`L/K` with
$`j \circ \sigma = \tau \circ j`
({name}`AlgHom.restrictNormalHom`). The map $`\tau \mapsto \sigma` depends on $`j`, but two
embeddings differ by an automorphism of $`L/K` and the two maps by conjugation by it
({name}`AlgHom.restrictNormalHom_comp`), which $`\operatorname{Gal}(L/K)^{ab}` does not see. The
kernel is open, since $`\tau` fixes $`j(L)` once it fixes the images of a $`K`-basis of $`L`; so the
map factors through the topological abelianization $`G_F^{ab}`, and gives a homomorphism

```
decompositionRestrict K F L : G_F^ab →* Gal(L/K)^ab,   [τ] ↦ [σ]   whenever j ∘ σ = τ ∘ j,
```

for every $`j` ({forward (full := TauCeti.decompositionRestrict_mk)}`decompositionRestrict_mk`).
When $`K` is a number field and $`F = K_v` a completion, a $`K`-embedding $`j` of $`L` into
$`K_v^{alg}` is a place of $`L` above $`v`, and the image of $`G_{K_v}` in
$`\operatorname{Gal}(L/K)` is the decomposition group of that place. The absolute local Artin map of
$`K_v` takes values in $`G_{K_v}^{ab}`, so
{forward (full := TauCeti.decompositionRestrict)}`decompositionRestrict` is the map that reads a
local Artin symbol in $`\operatorname{Gal}(L/K)^{ab}`, as the local–global compatibility of a global
reciprocity map requires; the same construction serves the finite and the infinite places.

The global theory works with the separable closure $`K^s`, through the maps
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_F \to G_K` attached to embeddings $`\tau` from
$`K^s` to $`F^s` over $`K`. Read along any such $`\tau` and any embedding $`\iota` of $`L` into
$`K^s`, {forward (full := TauCeti.decompositionRestrict)}`decompositionRestrict` is restriction to
$`L`
({forward (full := TauCeti.decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap)}`decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap`).
For $`F = K`, the separable-closure representative rule is
{forward (full := TauCeti.decompositionRestrict_mk_eq_restrictNormalHom_separableClosure)}`decompositionRestrict_mk_eq_restrictNormalHom_separableClosure`.

## Main definitions

* {forward}`TauCeti.decompositionRestrict` applied to $`K`, $`F`, $`L`: the homomorphism from
  $`G_F^{ab}` to $`\operatorname{Gal}(L/K)^{ab}`.

## Main results

* {forward}`AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom`: restriction of
  $`\operatorname{Gal}(\Omega/F)` to $`\operatorname{Gal}(L/K)` along an embedding of $`L` into an
  extension $`\Omega` of $`F` has open kernel.
* {forward}`TauCeti.decompositionRestrict_mk`: the class of $`\tau` goes to the class of the
  automorphism $`\sigma` of $`L` with $`j \circ \sigma = \tau \circ j`, for every $`K`-embedding
  $`j` of $`L` into $`F^{alg}`.
* {forward}`TauCeti.decompositionRestrict_mk_eq_restrictNormalHom`: the value on the class of
  $`\tau`, as the class of the restriction of $`\tau` along a chosen $`j`.
* {forward}`TauCeti.decompositionRestrict_mk_mapOfAlgebra`: the comparison with the homomorphism
  on absolute Galois groups defined using algebraic closures.
* {forward}`TauCeti.decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap`: the
  comparison with restriction along the separable closures.
* {forward}`TauCeti.decompositionRestrict_topologicalAbelianizationCongr_algAutCongr`:
  {forward (full := TauCeti.decompositionRestrict)}`decompositionRestrict` intertwines conjugation
  by compatible ring automorphisms on $`G_K^{ab}` and on finite normal layers.
* {forward}`TauCeti.decompositionRestrict_comp`: compatibility with restriction to a normal
  subextension.
* {forward}`TauCeti.isOpen_ker_decompositionRestrict`: the restriction has open kernel.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, §9 (decomposition groups and completions)
  and Chapter VI, §5 (local–global compatibility of the reciprocity map).
* J. S. Milne, _Class Field Theory_, Chapter V, §5, and Chapter VII, §5.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Openness of the kernel of restriction -/

/-- Let $`F/K` be an extension, {lean}`Ω` an extension of {lean}`F` and {lean}`K`, and $`L/K` finite
normal. Restriction of $`\operatorname{Gal}(\Omega/F)` to $`\operatorname{Gal}(L/K)` along a
{lean}`K`-embedding {lean}`j : L →ₐ[K] Ω` has open kernel: an automorphism of $`\Omega/F` fixing the
images under {lean}`j` of a {lean}`K`-basis of {lean}`L` fixes $`j(L)`, and those images generate a
finite extension of {lean}`F`. -/
theorem _root_.AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom
    {K F L Ω : Type*} [Field K] [Field F] [Field L] [Field Ω] [Algebra K F] [Algebra K L]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [FiniteDimensional K L] [Normal K L] (j : L →ₐ[K] Ω) :
    IsOpen ((j.restrictNormalHom.comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))).ker : Set Gal(Ω/F)) := by
  let b := Module.finBasis K L
  let E := IntermediateField.adjoin F (Set.range fun i ↦ j (b i))
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun _ ⟨i, hi⟩ ↦ by
      subst hi
      exact ((Algebra.IsIntegral.isIntegral (R := K) (b i)).map j).tower_top
  refine Subgroup.isOpen_mono (fun τ hτ ↦ ?_) E.fixingSubgroup_isOpen
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, AlgHom.restrictNormalHom_eq_iff]
  -- `τ ∘ j` and `j` are `K`-linear maps agreeing on the basis `b`.
  have h : ((AlgEquiv.restrictScalars K τ : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω).toLinearMap ∘ₗ
      j.toLinearMap = j.toLinearMap :=
    b.ext fun i ↦ hτ ⟨j (b i), IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  exact fun x ↦ (LinearMap.congr_fun h x).trans (by simp)

/-! ### The restriction map -/

variable (K F L : Type*) [Field K] [Field F] [Algebra K F] [Field L] [Algebra K L] [Normal K L]

variable {K F L} in
/-- Restriction of $`G_F` to $`\operatorname{Gal}(L/K)` along $`j` of $`L` into $`F^{alg}`, with
source Mathlib's {lean}`Field.absoluteGaloisGroup F`. That type carries its own group instance,
which is not reducibly the one of $`\operatorname{Gal}(F^{alg}/F)`, so
{name}`AlgHom.restrictNormalHom_commutes` and {name}`AlgHom.restrictNormalHom_eq_iff` are restated
below for this source; rewriting with the originals would have to cross the two instances. -/
private def restrictAlong (j : L →ₐ[K] AlgebraicClosure F) :
    Field.absoluteGaloisGroup F →* Gal(L/K) :=
  j.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)

variable {K F L} in
/-- {lean}`restrictAlong j τ` is the automorphism of {lean}`L` intertwined with {lean}`τ` by
{lean}`j`. -/
private theorem restrictAlong_commutes (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) (y : L) :
    j (restrictAlong j τ y) = τ.toRingEquiv (j y) :=
  j.restrictNormalHom_commutes _ y

variable {K F L} in
/-- {lean}`restrictAlong j τ` is the unique automorphism of {lean}`L` intertwined with {lean}`τ` by
{lean}`j`. -/
private theorem restrictAlong_eq_iff (j : L →ₐ[K] AlgebraicClosure F)
    {τ : Field.absoluteGaloisGroup F} {σ : Gal(L/K)} :
    restrictAlong j τ = σ ↔ ∀ y, j (σ y) = τ.toRingEquiv (j y) :=
  ⟨fun h y ↦ h ▸ restrictAlong_commutes j τ y, fun h ↦ AlgEquiv.ext fun y ↦
    j.injective ((restrictAlong_commutes j τ y).trans (h y).symm)⟩

variable {K F L} in
/-- Precomposing {lean}`j` with an automorphism {lean}`ρ` of $`L/K` conjugates
{lean}`restrictAlong j` by {lean}`ρ`. -/
private theorem restrictAlong_comp (j : L →ₐ[K] AlgebraicClosure F) (ρ : Gal(L/K))
    (τ : Field.absoluteGaloisGroup F) :
    restrictAlong (j.comp (ρ : L →ₐ[K] L)) τ = ρ⁻¹ * restrictAlong j τ * ρ := by
  rw [restrictAlong_eq_iff]
  intro y
  simp [AlgEquiv.mul_apply, restrictAlong_commutes]

variable {K F L} in
/-- Restriction of $`G_F` to $`\operatorname{Gal}(L/K)` along {lean}`j` has open kernel. -/
private theorem isOpen_ker_restrictAlong [FiniteDimensional K L]
    (j : L →ₐ[K] AlgebraicClosure F) :
    IsOpen ((restrictAlong j).ker : Set (Field.absoluteGaloisGroup F)) :=
  AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom j

/-- *Restriction of $`G_F^{ab}` to a finite normal layer $`L/K`*, for an extension $`F/K`: the class
of $`\tau \in G_F` goes to the class of the automorphism $`\sigma` of $`L/K` with
$`j \circ \sigma = \tau \circ j`, for any {lean}`K`-embedding $`j` of $`L` into $`F^{alg}`
({forward}`decompositionRestrict_mk`). The value does not depend on $`j`. For a completion
$`F = K_v` of a number field the image of $`G_F` in $`\operatorname{Gal}(L/K)` is the decomposition
group of the place of {lean}`L` above $`v` given by $`j`. -/
def decompositionRestrict [FiniteDimensional K L] :
    Field.absoluteGaloisGroupAbelianization F →* Group.Abelianization Gal(L/K) :=
  -- With the discrete topology on `Gal(L/K)^ab`, the restriction is continuous because its
  -- kernel is open, so it factors through the topological abelianization.
  letI : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  haveI : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  (TopologicalAbelianization.lift
    ⟨Group.Abelianization.of.comp (restrictAlong IsAlgClosed.lift),
      (Group.Abelianization.of.comp (restrictAlong IsAlgClosed.lift)).continuous_of_isOpen_ker
        (Subgroup.isOpen_mono (fun τ hτ ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hτ, map_one])
          (isOpen_ker_restrictAlong IsAlgClosed.lift))⟩).toMonoidHom

variable {K F L} in
/-- {name}`decompositionRestrict` on the class of {lean}`τ`, along the embedding used to define it.
-/
private theorem decompositionRestrict_mk_lift [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (restrictAlong IsAlgClosed.lift τ) := by
  let : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  have : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  rw [decompositionRestrict]
  exact TopologicalAbelianization.lift_mk _ τ

variable {K F L} [FiniteDimensional K L]

/-- The restriction of $`G_F^{ab}` to a finite normal layer $`L/K` has open kernel. -/
theorem isOpen_ker_decompositionRestrict :
    IsOpen ((decompositionRestrict K F L).ker :
      Set (Field.absoluteGaloisGroupAbelianization F)) := by
  -- In `G_F` the preimage of the kernel contains the open kernel of the restriction along `j`.
  have h : (restrictAlong (K := K) (F := F) (L := L) IsAlgClosed.lift).ker ≤
      (decompositionRestrict K F L).ker.comap (QuotientGroup.mk' _) := fun τ hτ ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, MonoidHom.mem_ker,
      decompositionRestrict_mk_lift, MonoidHom.mem_ker.1 hτ, map_one]
  have ho := Subgroup.isOpen_mono h (isOpen_ker_restrictAlong IsAlgClosed.lift)
  rw [Subgroup.coe_comap, QuotientGroup.coe_mk'] at ho
  exact (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.mp ho

/-- *The characterizing equation of {name}`decompositionRestrict`.* For every {lean}`K`-embedding
$`j` of $`L` into $`F^{alg}`, the class of $`\tau \in G_F` goes to the class of the automorphism
{lean}`σ` of $`L/K` with $`j \circ \sigma = \tau \circ j`. -/
theorem decompositionRestrict_mk (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) (σ : Gal(L/K)) (hσ : ∀ y : L, j (σ y) = τ.toRingEquiv (j y)) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of σ := by
  -- Two embeddings differ by an automorphism `ρ`, and the restrictions by conjugation by `ρ`.
  obtain ⟨ρ, rfl⟩ := (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure F).exists_comp_eq_of_normal j
  rw [← (restrictAlong_eq_iff _).2 hσ, restrictAlong_comp]
  simp [decompositionRestrict_mk_lift]

/-- {name}`decompositionRestrict` on the class of {lean}`τ`, computed along any {lean}`K`-embedding
$`j` of $`L` into $`F^{alg}` as the class of the restriction of {lean}`τ` to $`j(L)`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (j.restrictNormalHom (AlgEquiv.restrictScalarsHom K τ)) :=
  decompositionRestrict_mk j τ _ (restrictAlong_commutes j τ)

/-- For {lean}`σ` in the absolute Galois group of the extension field {lean}`F`, restriction
to a finite normal layer $`L/K` gives the same class whether we restrict directly
or first map {lean}`σ` to the absolute Galois group of {lean}`K`. -/
theorem decompositionRestrict_mk_mapOfAlgebra
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (σ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K K L
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ : Field.absoluteGaloisGroupAbelianization K) =
      decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F) := by
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure F)
  rw [decompositionRestrict_mk_eq_restrictNormalHom i]
  refine (decompositionRestrict_mk (j.comp i) σ _ fun x ↦ ?_).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictNormalHom_commutes]
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K F σ (i x)


/-- On a finite normal extension $`L/K` embedded in the separable closure, the restriction
of the class of {lean}`σ` is the class of the restriction of {lean}`σ` along {lean}`ι`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom_separableClosure
    (ι : L →ₐ[K] SeparableClosure K) (σ : Field.absoluteGaloisGroup K) :
    decompositionRestrict K K L (σ : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ)) := by
  refine decompositionRestrict_mk ((separableClosure K (AlgebraicClosure K)).val.comp ι) σ _
    fun y ↦ ?_
  simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgHom.restrictNormalHom_commutes]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι y)

/-- *Compatibility with restriction to a normal subextension.* For a {lean}`K`-embedding
{lean}`f : M →ₐ[K] L` of a finite normal extension $`M/K`, restricting $`G_F^{ab}` to
$`\operatorname{Gal}(L/K)^{ab}` and then to $`\operatorname{Gal}(M/K)^{ab}` along {lean}`f` is
restricting $`G_F^{ab}` to $`\operatorname{Gal}(M/K)^{ab}`. -/
theorem decompositionRestrict_comp {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Normal K M] (f : M →ₐ[K] L) :
    (Group.Abelianization.map f.restrictNormalHom).comp (decompositionRestrict K F L) =
      decompositionRestrict K F M := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun τ ↦ ?_)
  let j : L →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  have hσ := restrictAlong_commutes j τ
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [decompositionRestrict_mk j τ _ hσ, Group.Abelianization.map_of,
    decompositionRestrict_mk (j.comp f) τ (f.restrictNormalHom (restrictAlong j τ)) fun y ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, f.restrictNormalHom_commutes, hσ]]

/-! ### Comparison with restriction along the separable closures -/

/-- *{name}`decompositionRestrict` along the separable closures.* Let $`\iota` from $`L` to $`K^s`
over $`K` embed {lean}`L` in the separable closure of {lean}`K` and $`\tau` from $`K^s` to $`F^s`
over $`K` be an embedding of separable closures. Then the class of $`\sigma \in G_F` goes to the
class of the restriction to {lean}`L`, along {lean}`iota`, of the image of {lean}`σ` under
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_F \to G_K`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap
    (iota : L →ₐ[K] SeparableClosure K) (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (σ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (iota.restrictNormalHom
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F σ))) := by
  refine decompositionRestrict_mk
    ((((separableClosure F (AlgebraicClosure F)).val.restrictScalars K).comp τ).comp iota) σ _
    fun y ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.restrictNormalHom_commutes,
    absoluteGaloisGroupMap_commutes, AlgHom.restrictScalars_apply]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply F σ (τ (iota y))

/-! ### Compatibility with conjugation by ring automorphisms -/

/-- *{name}`decompositionRestrict` intertwines conjugation on $`G_K^{ab}` with conjugation on a
finite normal layer.* Given compatible ring automorphisms {lean}`σ` of {lean}`K` and {lean}`ρ` of
{lean}`AlgebraicClosure K`, and a compatible ring isomorphism {lean}`eL : L₀ ≃+* L` of finite normal
extensions of {lean}`K`, restricting after conjugating by {lean}`ρ` agrees with conjugating along
{lean}`eL` after restricting. -/
theorem decompositionRestrict_topologicalAbelianizationCongr_algAutCongr
    {K : Type*} [Field K]
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (L₀ L : Type*) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [FiniteDimensional K L₀] [FiniteDimensional K L] [Normal K L₀] [Normal K L]
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (z : Field.absoluteGaloisGroupAbelianization K) :
    decompositionRestrict K K L
        ((RingEquiv.algAutCongrContinuousMulEquiv σ ρ hρ).topologicalAbelianizationCongr z) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr (decompositionRestrict K K L₀ z) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  let j₀ : L₀ →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : L →ₐ[K] AlgebraicClosure K :=
    { toRingHom := (ρ.toRingHom.comp j₀.toRingHom).comp eL.symm.toRingHom
      commutes' := fun c ↦ by
        simp [RingEquiv.symm_apply_algebraMap_of_compat heL, j₀.commutes, hρ] }
  have hj (x : L₀) : j (eL x) = ρ (j₀ x) := by simp [j]
  -- `Field.absoluteGaloisGroup K` is definitionally `Gal(AlgebraicClosure K/K)`; this
  -- identification is intended so `AlgHom.restrictNormalHom` and `RingEquiv.algAutCongr` apply.
  let g' : Gal(AlgebraicClosure K/K) := g
  let τ₀ : Gal(L₀/K) := j₀.restrictNormalHom g'
  have hτ₀ : ∀ y : L₀, j₀ (τ₀ y) = g'.toRingEquiv (j₀ y) := fun y ↦
    j₀.restrictNormalHom_commutes g' y
  have hL₀ : decompositionRestrict K K L₀ (g : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of τ₀ :=
    decompositionRestrict_mk j₀ g τ₀ hτ₀
  have hL : decompositionRestrict K K L
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀) := by
    refine decompositionRestrict_mk j (RingEquiv.algAutCongr σ ρ hρ g')
      (RingEquiv.algAutCongr σ eL heL τ₀) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eL.surjective y
    simp [RingEquiv.algAutCongr_apply, hj, hτ₀]
  have hmk : (RingEquiv.algAutCongrContinuousMulEquiv σ ρ hρ).topologicalAbelianizationCongr
        (g : Field.absoluteGaloisGroupAbelianization K) =
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) :=
    RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk σ ρ hρ g'
  rw [hmk, hL, hL₀, Group.abelianizationCongr_of]

end TauCeti
