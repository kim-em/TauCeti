/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The subspaces stable under the Mumford–Tate group

Let $`G` be an affine group over $`\mathbb{Q}` with coordinate Hopf algebra $`H`, let $`M` be a
representation of $`G` (a right $`H`-comodule), and let $`h : S \to G_{\mathbb{R}}` be a
homomorphism from the Deligne torus. Through $`h`, the real representation
$`\mathbb{R} \otimes_{\mathbb{Q}} M` of $`G_{\mathbb{R}}` becomes a representation of $`S`
({forward}`TauCeti.DeligneTorus.realComodule`), whose complexification splits into the Hodge
components $`V^{p,q}` ({name}`TauCeti.DeligneTorus.hodgeComponent`), the weight spaces of
$`S_{\mathbb{C}}`. No condition on $`h` is imposed here. When $`G = \operatorname{GL}(V)` for a
finite-dimensional $`\mathbb{Q}`-vector space $`V`, $`M = V`, and the weight cocharacter of $`h` is
defined over $`\mathbb{Q}`, this decomposition is the rational Hodge structure on $`V` defined by
$`h`.

This file proves that a rational subspace $`W \le M` is stable under the Mumford–Tate group
$`\operatorname{MT}(h)` (its stabilizer in $`G` contains $`\operatorname{MT}(h)`, that is, its
stabilizer Hopf ideal lies below the Mumford–Tate ideal) exactly when $`\mathbb{C} \otimes W` is the
sum of its intersections with the $`V^{p,q}`. In the $`\operatorname{GL}(V)` setting above the
latter says that $`W` is a sub-Hodge structure, so the sub-Hodge structures are exactly the
subspaces stable under $`\operatorname{MT}(h)`.

The proof goes through the real subrepresentations of $`S`. If $`W` is a sub-Hodge structure, then
$`W_{\mathbb{R}}` is a subrepresentation of $`S`, so $`h` factors through the real extension of the
stabilizer of $`W`, a closed $`\mathbb{Q}`-subgroup; by minimality it contains
$`\operatorname{MT}(h)`. Conversely, if $`\operatorname{MT}(h)` stabilizes $`W`, so does $`h(S)`,
which factors through the real extension of $`\operatorname{MT}(h)`.

## Main declarations

* {forward}`TauCeti.DeligneTorus.realComodule` applied to $`M` and $`h`: the representation of $`S`
  on $`\mathbb{R} \otimes_{\mathbb{Q}} M` through $`h`.
* {forward}`TauCeti.DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff`:
  $`\operatorname{MT}(h)` stabilizes $`W` exactly when $`W_{\mathbb{R}}` is a subrepresentation of
  $`S`.
* {forward}`TauCeti.DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_eq_iSup_inf_hodgeComponent`:
  *$`\operatorname{MT}(h)` stabilizes $`W` exactly when $`\mathbb{C} \otimes W` is the sum of its
  intersections with the $`V^{p,q}`*, that is, in the $`\operatorname{GL}(V)` setting above, when
  $`W` is a sub-Hodge structure.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16).
* P. Deligne, _Hodge cycles on abelian varieties_ (notes by J. S. Milne), §3, pp. 24–25.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.DeligneTorus

section Representation

variable {H : _root_.CommHopfAlgCat.{0} ℚ} (M : Type*) [AddCommMonoid M] [Module ℚ M]
  [Comodule ℚ H M]

/-- *The real representation of {name}`S` defined by {lean}`h`*: the real extension
$`\mathbb{R} \otimes_{\mathbb{Q}} M` of a representation {lean}`M` of $`G`, a representation of
$`G_{\mathbb{R}}`, restricted to the Deligne torus along $`h : S \to G_{\mathbb{R}}`. For
$`G = \operatorname{GL}(V)` with $`V` finite-dimensional, $`M = V`, and the weight cocharacter of
{lean}`h` defined over $`\mathbb{Q}`, its Hodge components are those of the rational Hodge structure
on $`V` defined by {lean}`h`. -/
@[instance_reducible]
noncomputable def realComodule (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    Comodule ℝ S (ℝ ⊗[ℚ] M) :=
  letI := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
  Comodule.Corestrict h.hom.toCoalgHom

/-- {lean}`realComodule M h` is the real extension of {lean}`M` corestricted along {lean}`h`. -/
theorem realComodule_def (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    realComodule M h =
      letI := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
      Comodule.Corestrict h.hom.toCoalgHom :=
  (rfl)

end Representation

variable {H : _root_.CommHopfAlgCat.{0} ℚ} {M : Type*} [AddCommGroup M] [Module ℚ M]
  [Comodule ℚ H M]

/-- *$`\operatorname{MT}(h)` stabilizes {lean}`W` exactly when $`W_{\mathbb{R}}` is stable under
{name}`S`.* The stabilizer in $`G` of a rational subspace $`W \le M` contains the Mumford–Tate group
of {lean}`h` exactly when $`\mathbb{R} \otimes_{\mathbb{Q}} W` is a subrepresentation of the
representation of {name}`S` defined by {lean}`h`, that is, when its stabilizer in {name}`S` is all
of {name}`S`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) (W : Submodule ℚ M) :
    letI := realComodule M h
    W.stabilizerHopfIdeal H ≤ mumfordTateHopfIdeal h ↔
      (W.baseChange ℝ).stabilizerHopfIdeal S = ⊥ := by
  let _ := Comodule.baseChange (R := ℚ) (H := H) (M := M) ℝ
  -- `S` is a `ℚ`-algebra through `ℝ`, to read points of `G_ℝ` with values in `S` as points of `G`
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)
  have _ : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [le_mumfordTateHopfIdeal_iff, baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
    realComodule, Submodule.stabilizerHopfIdeal_corestrict_eq_bot_iff,
    Submodule.stabilizerHopfIdeal_baseChange_le_ker_iff, ← AlgHom.comap_ker]
  -- the kernels of `h` and of its restriction of scalars to `ℚ` are the same ideal
  have hker : RingHom.ker (AlgHom.restrictScalars ℚ (h.hom : ℝ ⊗[ℚ] H →ₐ[ℝ] S) : ℝ ⊗[ℚ] H →+* S) =
      RingHom.ker (h.hom : ℝ ⊗[ℚ] H →ₐ[ℝ] S).toRingHom := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.restrictScalars_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  rw [hker]

/-- *The subspaces stable under the Mumford–Tate group.* The stabilizer in $`G` of a rational
subspace $`W \le M` contains $`\operatorname{MT}(h)` exactly when the complexification
$`\mathbb{C} \otimes_{\mathbb{R}} (\mathbb{R} \otimes_{\mathbb{Q}} W)` is the sum of its
intersections with the Hodge components $`V^{p,q}` of the representation of {name}`S` defined by
{lean}`h`. When $`G = \operatorname{GL}(V)` with $`V` finite-dimensional, $`M = V`, and the weight
cocharacter of {lean}`h` is defined over $`\mathbb{Q}`, so that {lean}`h` defines a rational Hodge
structure on $`V`, this says that the sub-Hodge structures of $`V` are exactly the subspaces stable
under $`\operatorname{MT}(h)`. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_eq_iSup_inf_hodgeComponent
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) (W : Submodule ℚ M) :
    letI := realComodule M h
    W.stabilizerHopfIdeal H ≤ mumfordTateHopfIdeal h ↔
      (W.baseChange ℝ).baseChange ℂ =
        ⨆ pq : ℤ × ℤ, (W.baseChange ℝ).baseChange ℂ ⊓ hodgeComponent (ℝ ⊗[ℚ] M) pq.1 pq.2 := by
  let _ := realComodule M h
  rw [stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff,
    Submodule.stabilizerHopfIdeal_eq_bot_iff_eq_iSup_inf_hodgeComponent]

end TauCeti.DeligneTorus
