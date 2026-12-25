/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of Frobenius elements under continuous maps out of $`G_F`

Let $`F` be a number field, $`G_F` its absolute Galois group and $`\mathrm{Pl}` a set of finite
places of $`F` of Dirichlet density one. The arithmetic Frobenius lifts above the places of
$`\mathrm{Pl}` are dense in $`G_F` ({name}`TauCeti.GaloisRep.dense_frobeniusSet`). This file reads
that density through a continuous map $`\varphi` out of $`G_F`.

For any continuous $`\varphi : G_F \to X`, the images of the Frobenius lifts are dense in the image
of $`\varphi`, which is all of their closure when $`X` is Hausdorff ($`G_F` is compact); a closed
condition holding at the images of the Frobenius lifts holds on the image of $`\varphi`, and two
continuous maps on $`X` to a Hausdorff space agreeing at the images of the Frobenius lifts agree on
the image of $`\varphi`. For $`X` discrete every condition is closed, so a property of
$`\varphi(\operatorname{Frob}_w)` for all $`w` above all places outside a finite set holds on all of
$`\varphi(G_F)`.

For a continuous homomorphism $`\varphi : G_F \to H` to a discrete group, the kernel is open, so
$`\varphi` factors through $`\operatorname{Gal}(E/F)` for the finite Galois extension $`E` fixed by
the kernel, and Chebotarev for $`E/F` gives the quantitative form: for every $`g \in G_F`, the
places $`v \in \mathrm{Pl}` with a maximal ideal $`Q` of $`O` above them at which every arithmetic
Frobenius lift $`\sigma` has $`\varphi \sigma = \varphi g` have Dirichlet density
$`\#C / \#\varphi(G_F)`, where $`C` is the conjugacy class of $`\varphi g` in $`\varphi(G_F)`. In
particular there are infinitely many of them.

## Main results

* {forward}`TauCeti.GaloisRep.closure_image_frobeniusSet`:
  $`\overline{\varphi(\operatorname{frobeniusSet}(\mathrm{Pl}))} = \operatorname{range}(\varphi)`
  for continuous $`\varphi` to a Hausdorff space.
* {forward}`TauCeti.GaloisRep.range_subset_of_forall_mem_frobeniusSet`: a closed condition at the
  images of the Frobenius lifts holds on the image of $`\varphi`.
* {forward}`TauCeti.GaloisRep.eqOn_range_of_forall_mem_frobeniusSet`: continuous maps agreeing at
  the images of the Frobenius lifts agree on the image of $`\varphi`.
* {forward}`TauCeti.GaloisRep.forall_apply_of_forall_mem_frobeniusSet_compl`: for discrete $`X`, a
  property of the images of all Frobenius lifts outside a finite set of places holds on
  $`\varphi(G_F)`.
* {forward}`TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_apply_eq`: the Chebotarev density of
  the places whose Frobenius lifts map to $`\varphi g`, for $`\varphi` to a discrete group.
* {forward}`TauCeti.GaloisRep.infinite_setOf_forall_apply_eq`: there are infinitely many such
  places.

## References

* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. ENS 7 (1974), 6.12.
* J.-P. Serre, _Quelques applications du théorème de densité de Chebotarev_, Publ. Math. IHÉS 54
  (1981), §2.1, Théorème 1.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] {Pl : Set (HeightOneSpectrum (𝓞 F))}

section Topological

variable {X : Type*} [TopologicalSpace X] {φ : Field.absoluteGaloisGroup F → X}

/-- *The images of Frobenius lifts are dense in the compact image.* For a continuous map {lean}`φ`
out of $`G_F` to a Hausdorff space and a set {lean}`Pl` of places of Dirichlet density one, the
closure of the images of the Frobenius lifts above {lean}`Pl` is the image of {lean}`φ`. -/
theorem closure_image_frobeniusSet [T2Space X] (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    closure (φ '' frobeniusSet Pl) = Set.range φ :=
  (closure_minimal (Set.image_subset_range _ _) (isCompact_range hφ).isClosed).antisymm
    (hφ.range_subset_closure_image_dense (dense_frobeniusSet hPl))

/-- A closed condition holding at the images of the Frobenius lifts above a set of places of
Dirichlet density one holds on the image of {lean}`φ`. -/
theorem range_subset_of_forall_mem_frobeniusSet {C : Set X} (hC : IsClosed C)
    (hφ : Continuous φ) (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ frobeniusSet Pl, φ Φ ∈ C) : Set.range φ ⊆ C :=
  (hφ.range_subset_closure_image_dense (dense_frobeniusSet hPl)).trans
    (closure_minimal (Set.image_subset_iff.2 h) hC)

/-- *Agreement at Frobenius images.* Two continuous maps on {lean}`X` to a Hausdorff space that
agree at the images of the Frobenius lifts above a set of places of Dirichlet density one agree on
the image of {lean}`φ`. -/
theorem eqOn_range_of_forall_mem_frobeniusSet {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g) (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ frobeniusSet Pl, f (φ Φ) = g (φ Φ)) : Set.EqOn f g (Set.range φ) := by
  rintro _ ⟨σ, rfl⟩
  exact congrFun ((hf.comp hφ).ext_on (dense_frobeniusSet hPl) (hg.comp hφ) h) σ

/-- *Properties of Frobenius images outside a finite set.* For a continuous map {lean}`φ` out of
$`G_F` to a discrete space, a property of $`\varphi \Phi` for all arithmetic Frobenius lifts $`\Phi`
above all places outside a finite set {lean}`S` holds at {lean}`φ σ` for every $`\sigma \in G_F`. -/
theorem forall_apply_of_forall_mem_frobeniusSet_compl [DiscreteTopology X] (hφ : Continuous φ)
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) {p : X → Prop}
    (h : ∀ Φ ∈ frobeniusSet Sᶜ, p (φ Φ)) (σ : Field.absoluteGaloisGroup F) : p (φ σ) :=
  range_subset_of_forall_mem_frobeniusSet (isClosed_discrete {x | p x}) hφ
    (by simpa using (NumberField.Set.hasDirichletDensity_of_finite hS).compl) h ⟨σ, rfl⟩

end Topological

section Discrete

variable {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
  {φ : Field.absoluteGaloisGroup F →* H}

/-- *Chebotarev density for the images of Frobenius lifts.* Let $`\varphi : G_F \to H` be a
continuous homomorphism to a discrete group, {lean}`Pl` a set of finite places of Dirichlet density
one and $`g \in G_F`. The places $`v \in \mathrm{Pl}` with a maximal ideal $`Q` of $`O` above them
at which every arithmetic Frobenius lift $`\sigma` has $`\varphi \sigma = \varphi g` have Dirichlet
density $`\#C / \#\varphi(G_F)`, where $`C` is the conjugacy class of {lean}`φ g` in
$`\varphi(G_F)`. -/
theorem hasDirichletDensity_setOf_forall_apply_eq (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (g : Field.absoluteGaloisGroup F) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
        Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
          IsArithFrobAtIntegralPrime σ Q → φ σ = φ g}
      ((Nat.card (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier : ℝ) /
        (Nat.card φ.range : ℝ)) := by
  -- `φ` factors through `Gal(E/F)`, for `E` the finite Galois extension fixed by its open kernel
  set E := IntermediateField.fixedField φ.ker
  have : IsGalois F (AlgebraicClosure F) := {}
  have hopen : IsOpen (φ.ker : Set (Field.absoluteGaloisGroup F)) :=
    (isOpen_discrete {1}).preimage hφ
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_fixedField_of_isOpen hopen
  have : Normal F E := IntermediateField.normal_fixedField (hH := φ.normal_ker) _
  have : IsGalois F E := IsGalois.mk
  have : NumberField E := NumberField.of_module_finite F E
  have hker : (AlgEquiv.restrictNormalHom E).ker = φ.ker :=
    (IntermediateField.restrictNormalHom_ker E).trans
      (IntermediateField.fixingSubgroup_fixedField_of_isOpen hopen)
  have hφE (σ : Field.absoluteGaloisGroup F) :
      φ σ = φ g ↔ AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E g := by
    rw [φ.eq_iff, ← hker]
    exact (MonoidHom.eq_iff _).symm
  -- `Gal(E/F) ≃* φ(G_F)`, sending `σ|_E` to `φ σ`
  let e : Gal(E/F) ≃* φ.range :=
    MonoidHom.equivRangeOfSurjective (AlgEquiv.restrictNormalHom_surjective _) hker
  have he : e (AlgEquiv.restrictNormalHom E g) = ⟨φ g, g, rfl⟩ :=
    (MonoidHom.equivRangeOfSurjective_apply _ hker g).trans (Subtype.ext (φ.coe_rangeRestrict g))
  have hD := hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime E hPl g
  have hcard : ((Nat.card (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier : ℝ) /
      (Nat.card (E ≃ₐ[F] E) : ℝ)) =
      ((Nat.card (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier : ℝ) /
        (Nat.card φ.range : ℝ)) := by
    rw [← he, MulEquiv.card_carrier_mk_apply, Nat.card_congr e.toEquiv]
  rw [hcard] at hD
  refine hD.of_finite_symmDiff ((Chebotarev.ramifiedPrimes F E).finite_toSet.subset ?_)
  intro v hv
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Finset.mem_coe, hφE] at hv ⊢
  grind

/-- *Every element of the image is a Frobenius image infinitely often.* For a continuous
homomorphism $`\varphi : G_F \to H` to a discrete group, a set {lean}`Pl` of finite places of
Dirichlet density one and $`g \in G_F`, infinitely many places $`v \in \mathrm{Pl}` have a maximal
ideal $`Q` of $`O` above them at which every arithmetic Frobenius lift $`\sigma` has
$`\varphi \sigma = \varphi g`. -/
theorem infinite_setOf_forall_apply_eq (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (g : Field.absoluteGaloisGroup F) :
    {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
        IsArithFrobAtIntegralPrime σ Q → φ σ = φ g}.Infinite := by
  have : Finite φ.range := by
    have := ((isCompact_range hφ).finite_of_discrete).to_subtype
    rwa [← MonoidHom.coe_range] at this
  have : Nonempty (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier :=
    ⟨⟨_, ConjClasses.mem_carrier_mk⟩⟩
  exact (hasDirichletDensity_setOf_forall_apply_eq hφ hPl g).infinite
    (div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

end Discrete

end TauCeti.GaloisRep
