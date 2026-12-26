/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Map
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Corestriction is invariant under conjugation

Let $`U` be a subgroup of finite index in a group $`G`, $`A` a $`G`-representation and $`g : G`.
Conjugation $`c_g : H^n(U, A) \to H^n(gUg^{-1}, A)` ({name}`Subgroup.groupCohomologyConj`) is not
seen by corestriction to $`G`, in every degree:

```
cor_{gUg⁻¹} ∘ c_g = cor_U : Hⁿ(U, A) ⟶ Hⁿ(G, A)
```

({forward}`Subgroup.groupCohomologyConj_comp_corestriction`). So corestriction from a subgroup
depends on that subgroup only through its conjugacy class, once the subgroups in the class are
identified by conjugation. Applied inside a subgroup $`K` to an element $`k \in K`, it moves $`c_k`
past corestriction to $`K`; this is how the terms of the double coset formula are seen to depend
only on the double coset of their representative.

The proof combines the naturality of corestriction in the group
({name}`TauCeti.groupCohomology.map_comp_corestriction_of_surjective_quotient`), applied to the
inner automorphism $`x \mapsto g^{-1} x g` of $`G`, with the triviality of inner automorphisms on
$`H^n(G, A)` ({name}`TauCeti.groupCohomology.map_eq_id_of_inner`).

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §§8–9.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), Chapter I, §5, for the conjugation
  maps $`g_*` and their compatibility with corestriction.
* The profinite analogue is
  {name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation")}`TauCeti.ContinuousCohomology.map_comp_corestriction_of_conj`.
-/

public section

open CategoryTheory Rep
open scoped Pointwise

universe u

namespace Subgroup

variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) [U.FiniteIndex] (A : Rep.{u} k G)

/-- *Corestriction is invariant under conjugation.* For a subgroup {lean}`U` of finite index and
$`g : G`, corestriction from $`gUg^{-1}` after the conjugation
$`c_g : H^n(U, A) \to H^n(gUg^{-1}, A)` is corestriction from {lean}`U`, in every degree {lean}`n`.
-/
@[reassoc (attr := simp)]
theorem groupCohomologyConj_comp_corestriction (g : G) (n : ℕ) :
    groupCohomologyConj U A g n ≫ TauCeti.groupCohomology.corestriction (MulAut.conj g • U) A n =
      TauCeti.groupCohomology.corestriction U A n := by
  have hf (x : G) : (MulAut.conj g⁻¹).toMonoidHom x = g⁻¹ * x * g := by simp
  have hf' (x : ↥(MulAut.conj g • U)) :
      ((equivSMul (MulAut.conj g) U).symm.toMonoidHom x : G) =
        (MulAut.conj g⁻¹).toMonoidHom x := by
    have hx : ((equivSMul (MulAut.conj g) U).symm x : G) = (MulAut.conj g)⁻¹ • (x : G) :=
      equivSMul_symm_apply_coe _ _ _
    rw [MulEquiv.coe_toMonoidHom, hx, hf, MulAut.smul_def, MulAut.conj_inv_apply]
  have hS : U.comap (MulAut.conj g⁻¹).toMonoidHom ≤ MulAut.conj g • U := fun x hx ↦ by
    rw [mem_comap] at hx
    rw [mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv]
    exact hx
  have hsurj : Function.Surjective fun x : G ↦ ((MulAut.conj g⁻¹).toMonoidHom x : G ⧸ U) :=
    fun q ↦ ⟨g * q.out * g⁻¹, by simp [mul_assoc]⟩
  have hφ : (groupCohomologyConjCoeff U A g).hom.toLinearMap =
      (TauCeti.groupCohomology.innerConjCoeff g _ hf A).hom.toLinearMap := by
    rw [groupCohomologyConjCoeff_hom_toLinearMap]
    ext a
    exact (TauCeti.groupCohomology.innerConjCoeff_hom_apply g _ hf A a).symm
  rw [groupCohomologyConj_eq_map,
    TauCeti.groupCohomology.map_comp_corestriction_of_surjective_quotient hf' hS hsurj _ _ hφ,
    TauCeti.groupCohomology.map_eq_id_of_inner g _ hf A _
      (TauCeti.groupCohomology.innerConjCoeff_hom_apply g _ hf A), Category.comp_id]

end Subgroup
