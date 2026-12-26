/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Extension
public import TauCeti.Topology.Algebra.GroupAction.TypeTags
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous $`1`-cocycles on a free pro-$`p` group

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a type
$`X`, and let $`M` be a profinite abelian pro-$`p` group with a continuous action of $`F`. A
continuous $`1`-cocycle $`c : F \to M`, that is a continuous crossed homomorphism
$`c(g \cdot h) = g \cdot c(h) + c(g)`, is the same thing as a continuous homomorphic section
$`g \mapsto \langle c g, g\rangle` of the semidirect product $`M \rtimes F \to F`. The semidirect
product is the extension attached to the trivial factor set, it is profinite and pro-$`p`, and such
an extension of $`F` has a continuous homomorphic section with any prescribed values on the
generators ({name}`GroupExtension.exists_splitting_continuous_freeProP_forall_apply_of_eq`). Since a
cocycle is determined by its values on a topological generating set, this identifies the continuous
$`1`-cocycles of $`F` with the functions on the generators:

$`Z^1(F, M) \simeq_{+} (X \to M)`, by evaluation at the generators
({forward}`TauCeti.freeProP.Z1Equiv`).

Consequently a surjective continuous equivariant map $`M \to N` of coefficient modules induces a
surjection $`Z^1(F, M) \to Z^1(F, N)`, hence $`H^1(F, M) \to H^1(F, N)`: a cocycle into $`N` lifts
to a cocycle into $`M` by lifting its values on the generators.

No finiteness of $`X` is needed, and $`M` need not be discrete: any profinite abelian pro-$`p`
coefficient module with a continuous action is allowed, exactly as for the vanishing of $`H^2` in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Free.Cohomology`. The coefficient module
is written additively; the pro-$`p` hypothesis is on {forward_lean}`Multiplicative M`.

## Main results

* {forward}`TauCeti.freeProP.eq_of_mem_Z1_of_forall_of`: continuous $`1`-cocycles on $`F` agreeing
  on the generators are equal.
* {forward}`TauCeti.freeProP.exists_mem_Z1_forall_apply_of_eq`: every function on the generators
  extends to a continuous $`1`-cocycle on $`F`.
* {forward}`TauCeti.freeProP.Z1Equiv`: evaluation at the generators is an additive equivalence
  $`Z^1(F, M) \simeq_{+} (X \to M)`.
* {forward}`TauCeti.freeProP.cocyclesMap1_surjective`,
  {forward}`TauCeti.freeProP.explicitCoeff1_surjective`: a surjective coefficient map induces
  surjections on $`Z^1` and $`H^1` of $`F`.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §3.4 and §4.2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. III, §9.
-/

public section

namespace TauCeti

universe u

open ContCohomology

variable {p : ℕ} {X : Type u}

namespace freeProP

variable {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (freeProP p X) M] [ContinuousSMul (freeProP p X) M]

section Uniqueness

variable [T1Space M]

omit [ContinuousSMul (freeProP p X) M] in
/-- Two continuous $`1`-cocycles on a free pro-{lean}`p` group that agree on the generators are
equal. -/
theorem eq_of_mem_Z1_of_forall_of {c₁ c₂ : freeProP p X → M} (h₁ : c₁ ∈ Z1 (freeProP p X) M)
    (h₂ : c₂ ∈ Z1 (freeProP p X) M) (h : ∀ x : X, c₁ (of x) = c₂ (of x)) : c₁ = c₂ :=
  eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top h₁ h₂
    (topologicalClosure_closure_range_of_eq_top p X) (by rintro _ ⟨x, rfl⟩; exact h x)

end Uniqueness

section Existence

variable [CompactSpace M] [TotallyDisconnectedSpace M]

/-- *Continuous $`1`-cocycles on a free pro-{lean}`p` group take prescribed values on the
generators.* For {forward_lean}`F = freeProP p X` and {lean}`M` a profinite abelian pro-{lean}`p`
group with a continuous action of $`F`, every function $`X \to M` is the restriction to the
generators of a continuous $`1`-cocycle $`F \to M`. The cocycle is read off a continuous homomorphic
section $`F \to M \rtimes F` of the semidirect product, which the universal property of $`F`
supplies with the prescribed values. -/
theorem exists_mem_Z1_forall_apply_of_eq (hM : IsProP p (Multiplicative M)) (v : X → M) :
    ∃ c ∈ Z1 (freeProP p X) M, ∀ x : X, c (of x) = v x := by
  -- The semidirect product `M ⋊ F` is the extension attached to the trivial factor set. It is
  -- profinite, and it has a continuous homomorphic section with the prescribed values on the
  -- generators because `M` and `F` are pro-`p`.
  have _ : IsTopologicalGroup (FactorSet.trivial (freeProP p X) (Multiplicative M)).Extension :=
    FactorSet.Extension.isTopologicalGroup FactorSet.continuous_trivial
  obtain ⟨s, hs, hsv⟩ :=
    GroupExtension.exists_splitting_continuous_freeProP_forall_apply_of_eq
      (FactorSet.trivial (freeProP p X) (Multiplicative M)).groupExtension
      (by rw [FactorSet.groupExtension_inl]; exact FactorSet.continuous_inl _)
      (by rw [FactorSet.groupExtension_rightHom]; exact FactorSet.continuous_rightHom _) hM
      (fun x ↦ ⟨Multiplicative.ofAdd (v x), of x⟩) fun x ↦ by
        rw [FactorSet.groupExtension_rightHom, FactorSet.rightHom_apply]
  exact ⟨_, FactorSet.mem_Z1_of_splitting s hs,
    fun x ↦ congrArg (fun z ↦ Multiplicative.toAdd z.left) (hsv x)⟩

variable (hM : IsProP p (Multiplicative M))

/-- *Evaluation at the generators identifies the continuous $`1`-cocycles of a free pro-{lean}`p`
group with the functions on the generators*, $`Z^1(F, M) \simeq_{+} (X \to M)`. -/
noncomputable def Z1Equiv : Z1 (freeProP p X) M ≃+ (X → M) where
  toFun c x := (c : freeProP p X → M) (of x)
  invFun v := ⟨(exists_mem_Z1_forall_apply_of_eq hM v).choose,
    (exists_mem_Z1_forall_apply_of_eq hM v).choose_spec.1⟩
  left_inv c := Subtype.ext (eq_of_mem_Z1_of_forall_of
    (exists_mem_Z1_forall_apply_of_eq hM _).choose_spec.1 c.property
    (exists_mem_Z1_forall_apply_of_eq hM _).choose_spec.2)
  right_inv v := funext (exists_mem_Z1_forall_apply_of_eq hM v).choose_spec.2
  map_add' _ _ := rfl

@[simp]
theorem Z1Equiv_apply (c : Z1 (freeProP p X) M) (x : X) :
    Z1Equiv hM c x = (c : freeProP p X → M) (of x) :=
  (rfl)

@[simp]
theorem Z1Equiv_symm_apply_of (v : X → M) (x : X) :
    ((Z1Equiv hM).symm v : freeProP p X → M) (of x) = v x :=
  (exists_mem_Z1_forall_apply_of_eq hM v).choose_spec.2 x

section Surjective

variable {N : Type u} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction (freeProP p X) N] [ContinuousSMul (freeProP p X) N] [T1Space N]

include hM in
omit [ContinuousSMul (freeProP p X) N] in
/-- *A surjective coefficient map induces a surjection on the continuous $`1`-cocycles of a free
pro-{lean}`p` group.* For $`f : M \to N` continuous, equivariant and surjective, every continuous
$`1`-cocycle $`c : F \to N` is $`f \circ c'` for a continuous $`1`-cocycle $`c' : F \to M`: lift the
values of $`c` on the generators through {lean}`f`, take the cocycle $`c'` with those values, and
compare $`f \circ c'` with $`c` on the generators. -/
theorem cocyclesMap1_surjective (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (g : freeProP p X) (m : M), f (ContinuousMonoidHom.id (freeProP p X) g • m) =
      g • f m) (hsurj : Function.Surjective f) :
    Function.Surjective (cocyclesMap1 (freeProP p X) M (freeProP p X) N
      (ContinuousMonoidHom.id (freeProP p X)) f hf hequiv) := by
  intro c
  choose v hv using fun x : X ↦ hsurj ((c : freeProP p X → N) (of x))
  obtain ⟨c', hc', hc'v⟩ := exists_mem_Z1_forall_apply_of_eq hM v
  refine ⟨⟨c', hc'⟩, Subtype.ext (eq_of_mem_Z1_of_forall_of (Subtype.property _) c.property fun x ↦
      ?_)⟩
  simp [cocyclesMap1_apply, hc'v, hv]

include hM in
/-- *A surjective coefficient map induces a surjection on $`H^1` of a free pro-{lean}`p` group*: the
coefficient map $`H^1(F, M) \to H^1(F, N)` induced by a continuous surjective equivariant
homomorphism {lean}`f` of $`F`-modules from $`M` to $`N` is surjective, because it already is on
cocycles ({name}`TauCeti.freeProP.cocyclesMap1_surjective`). -/
theorem explicitCoeff1_surjective (f : M →+[freeProP p X] N) (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    Function.Surjective (explicitCoeff1 (freeProP p X) M f hf) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    obtain ⟨c', hc'⟩ := cocyclesMap1_surjective hM (f : M →+ N) hf (fun g m ↦ f.map_smul g m)
      hsurj c
    exact ⟨c', by rw [explicitCoeff1_mk, hc']⟩

end Surjective

end Existence

end freeProP

end TauCeti
