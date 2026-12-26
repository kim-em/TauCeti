/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth representations as modules over the completed group algebra

Let $`\Gamma` be a compact topological group and $`\rho` a smooth representation of $`\Gamma` on a
module $`V` over a commutative ring $`R`, with no topology on $`V`. This file extends the action of
$`\Gamma` to an action of the completed group algebra $`R[[\Gamma]] = \lim R[\Gamma / N]`, making
$`V` an $`R[[\Gamma]]`-module in which the group elements act as they do through $`\rho`. For
$`R = \mathcal{O}` the ring of integers of a finite extension of $`\mathbb{Q}_p` this is the action
of the Iwasawa algebra $`\mathcal{O}[[U]]` of a compact open subgroup $`U` on a smooth
representation of $`U`. It is the input from which a smooth torsion representation of a $`p`-adic
Lie group $`H \supseteq U` acquires a module structure over the augmented Iwasawa algebra
$`\mathcal{O}[H] \otimes_{\mathcal{O}[U]} \mathcal{O}[[U]]`, the algebra over which Shotton and
Colmez–Dospinescu–Nizioł characterise finite presentation in the smooth category.

The module $`V` need not be compact or finitely generated, so the inverse-limit construction of
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module")}`TauCeti.IsCompactModule.completedGroupAlgebraModule`
does not apply. Instead the action is assembled from finite levels.

*The level actions.* For an open normal subgroup $`N` of $`\Gamma`, the invariants $`V^N` carry a
representation of the group $`\Gamma / N` ({name}`Representation.quotientToInvariants`), hence an
action of the group algebra $`R[\Gamma / N]`, and $`R[[\Gamma]]` acts on $`V^N` through its
projection onto $`R[\Gamma / N]`. This is {forward}`Representation.completedAsAlgebraHom`, applied
to $`\rho` and $`N`. For $`N \le N'` the actions on $`V^{N'} \subseteq V^N` agree, because the
projections of $`R[[\Gamma]]` are compatible.

*The assembled action.* When $`\rho` is smooth and $`\Gamma` compact, every vector $`v` lies in some
$`V^N`: its stabilizer is open, hence of finite index, and its normal core is open
({name}`Representation.exists_openNormalSubgroup_mem_invariants`). Then $`x \cdot v` is the level
action of $`x` on $`v` in $`V^N`, independent of $`N`. Each element of $`R[[\Gamma]]` acts on each
vector through a finite quotient $`R[\Gamma / N]`, and this property together with the action of the
group elements characterises the module structure ({forward}`Representation.completedSMul_unique`).

The module structure is a definition depending on $`\rho` rather than an instance, as for
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module")}`TauCeti.IsCompactModule.completedGroupAlgebraModule`;
consumers introduce it with {tactic}`letI := ρ.completedGroupAlgebraModule`.

## Main definitions

* {forward}`Representation.completedAsAlgebraHom` of $`\rho` and $`N`: the action of
  $`R[[\Gamma]]` on the invariants $`V^N` of an open normal subgroup $`N`, through $`R[\Gamma / N]`.
* {forward}`Representation.completedSMul` of $`\rho`: the scalar action of $`R[[\Gamma]]` on a
  smooth representation of a compact group.
* {forward}`Representation.completedGroupAlgebraModule` of $`\rho`: the resulting
  $`R[[\Gamma]]`-module structure.

## Main results

* {forward}`Representation.coe_completedAsAlgebraHom_of_le`: the level actions are compatible.
* {forward}`Representation.completedSMul_eq_completedAsAlgebraHom`: on $`V^N` the scalar action is
  the level action at $`N`, for every open normal subgroup $`N` fixing the vector.
* {forward}`Representation.completedSMul_of`, {forward}`Representation.completedSMul_algebraMap`:
  group elements act through $`\rho`, and scalars of $`R` act as scalars.
* {forward}`Representation.completedSMul_eq_zero_of_proj_eq_zero`: an element acts on $`V^N` through
  its projection onto $`R[\Gamma / N]`.
* {forward}`Representation.completedSMul_unique`: uniqueness, any action of $`R[[\Gamma]]` that is
  $`R`-linear in the algebra variable, extends $`\rho`, and acts on each vector through a finite
  level is {forward (full := Representation.completedSMul)}`completedSMul`.
* {forward}`Representation.IntertwiningMap.map_completedSMul`: intertwining maps between smooth
  representations are $`R[[\Gamma]]`-linear, and {forward}`Subrepresentation.completedSMul_mem`
  shows that subrepresentations are $`R[[\Gamma]]`-submodules.
* {forward}`Representation.completedSMul_of_isTrivial`: on a trivial representation, $`R[[\Gamma]]`
  acts through the augmentation.

## References

* J. Shotton, _The category of finitely presented smooth mod p representations of GL₂(F)_,
  Doc. Math. 25 (2020), 143–157, §3, Lemma 3.5.
* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

open TauCeti

namespace Representation

variable {R Γ V W : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (ρ : Representation R Γ V) (σ : Representation R Γ W)

/-! ### The level actions -/

section Level

/-- *The level action.* For an open normal subgroup {lean}`N` of {lean}`Γ`, the completed group
algebra $`R[[\Gamma]]` acts on the invariants $`V^N` through its projection onto $`R[\Gamma / N]`
and the action of $`R[\Gamma / N]` induced by the representation
{name}`Representation.quotientToInvariants` of $`\Gamma / N` on $`V^N`. -/
noncomputable def completedAsAlgebraHom (N : OpenNormalSubgroup Γ) :
    completedGroupAlgebra R Γ →ₐ[R] Module.End R (invariants (ρ.comp N.toSubgroup.subtype)) :=
  (asAlgebraHom (quotientToInvariants ρ N.toSubgroup)).comp (completedGroupAlgebra.proj R Γ N)

/-- The level action, unfolded: the projection to $`R[\Gamma / N]` followed by the action of the
group algebra on $`V^N`. -/
theorem completedAsAlgebraHom_apply (N : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ) :
    ρ.completedAsAlgebraHom N x =
      asAlgebraHom (quotientToInvariants ρ N.toSubgroup) (completedGroupAlgebra.proj R Γ N x) :=
  (rfl)

/-- A group element of $`R[[\Gamma]]` acts on $`V^N` as it does through {lean}`ρ`. -/
@[simp]
theorem coe_completedAsAlgebraHom_of (N : OpenNormalSubgroup Γ) (γ : Γ)
    (v : invariants (ρ.comp N.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N (completedGroupAlgebra.of R Γ γ) v : V) = ρ γ v := by
  simp [completedAsAlgebraHom_apply, completedGroupAlgebra.proj_of]

/-- *Compatibility of the level actions.* For open normal subgroups $`N \le N'`, the level actions
at {lean}`N` and at {lean}`N'` agree on $`V^{N'} \subseteq V^N`. -/
theorem coe_completedAsAlgebraHom_of_le {N N' : OpenNormalSubgroup Γ} (h : N ≤ N')
    (x : completedGroupAlgebra R Γ) (v : invariants (ρ.comp N'.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N x ⟨v, invariants_comp_subtype_antitone (ρ := ρ) h v.property⟩ : V) =
      ρ.completedAsAlgebraHom N' x v := by
  -- The inclusion `V^{N'} ⊆ V^N` intertwines the actions of `Γ ⧸ N`, where `Γ ⧸ N` acts on
  -- `V^{N'}` through `Γ ⧸ N → Γ ⧸ N'`.
  let i : IntertwiningMap ((quotientToInvariants ρ N'.toSubgroup).comp (QuotientGroup.mapOfLE h))
      (quotientToInvariants ρ N.toSubgroup) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (Submodule.inclusion (invariants_comp_subtype_antitone (ρ := ρ) h)) fun q w ↦ by
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
        exact Subtype.ext (by simp)
  rw [completedAsAlgebraHom_apply, completedAsAlgebraHom_apply,
    ← completedGroupAlgebra.mapDomain_mapOfLE_proj h x, asAlgebraHom_mapDomain]
  exact congrArg Subtype.val (i.apply_asAlgebraHom (completedGroupAlgebra.proj R Γ N x) v).symm

/-- *Independence of the level.* Two open normal subgroups fixing a vector give the same level
action on it. -/
theorem coe_completedAsAlgebraHom_eq {N N' : OpenNormalSubgroup Γ} (x : completedGroupAlgebra R Γ)
    {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype))
    (hv' : v ∈ invariants (ρ.comp N'.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N x ⟨v, hv⟩ : V) = ρ.completedAsAlgebraHom N' x ⟨v, hv'⟩ :=
  (ρ.coe_completedAsAlgebraHom_of_le (inf_le_left : N ⊓ N' ≤ N) x ⟨v, hv⟩).symm.trans
    (ρ.coe_completedAsAlgebraHom_of_le (inf_le_right : N ⊓ N' ≤ N') x ⟨v, hv'⟩)

/-- Intertwining maps commute with the level actions. -/
theorem IntertwiningMap.map_coe_completedAsAlgebraHom (f : ρ.IntertwiningMap σ)
    (N : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ)
    (v : invariants (ρ.comp N.toSubgroup.subtype)) :
    f (ρ.completedAsAlgebraHom N x v : V) =
      σ.completedAsAlgebraHom N x ⟨f v, mem_invariants_comp_subtype_iff.2
        ((mem_invariants_comp_subtype_iff.1 v.property).trans (f.stabilizer_le v))⟩ := by
  -- `f` restricts to an intertwining map between the representations of `Γ ⧸ N` on `V^N` and
  -- on `W^N`.
  let g : (quotientToInvariants ρ N.toSubgroup).IntertwiningMap
      (quotientToInvariants σ N.toSubgroup) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (f.toLinearMap.restrict fun w hw ↦ mem_invariants_comp_subtype_iff.2
        ((mem_invariants_comp_subtype_iff.1 hw).trans (f.stabilizer_le w))) fun q w ↦ by
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
        exact Subtype.ext (by simp [f.isIntertwining])
  rw [completedAsAlgebraHom_apply, completedAsAlgebraHom_apply]
  exact congrArg Subtype.val (g.apply_asAlgebraHom (completedGroupAlgebra.proj R Γ N x) v)

end Level

/-! ### The assembled action on a smooth representation of a compact group -/

section Smooth

variable [CompactSpace Γ] [SeparatelyContinuousMul Γ] [IsSmooth ρ]

/-- *The scalar action of the completed group algebra* on a smooth representation of a compact
group: {lean}`ρ.completedSMul x v` is the level action of {lean}`x` on {lean}`v`, computed in $`V^N`
for any open normal subgroup $`N` fixing {lean}`v`
({forward}`Representation.completedSMul_eq_completedAsAlgebraHom`). -/
noncomputable def completedSMul (x : completedGroupAlgebra R Γ) (v : V) : V :=
  ρ.completedAsAlgebraHom (ρ.exists_openNormalSubgroup_mem_invariants v).choose x
    ⟨v, (ρ.exists_openNormalSubgroup_mem_invariants v).choose_spec⟩

/-- *The defining property of the scalar action*: on a vector fixed by an open normal subgroup
{lean}`N`, the scalar action is the level action at {lean}`N`. -/
theorem completedSMul_eq_completedAsAlgebraHom {N : OpenNormalSubgroup Γ}
    (x : completedGroupAlgebra R Γ) {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) :
    ρ.completedSMul x v = ρ.completedAsAlgebraHom N x ⟨v, hv⟩ :=
  ρ.coe_completedAsAlgebraHom_eq x _ hv

/-- The scalar action preserves the invariants of every open normal subgroup. -/
theorem completedSMul_mem_invariants {N : OpenNormalSubgroup Γ} (x : completedGroupAlgebra R Γ)
    {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) :
    ρ.completedSMul x v ∈ invariants (ρ.comp N.toSubgroup.subtype) := by
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv]
  exact Submodule.coe_mem _

/-- *An element acts through its finite levels*: if {lean}`x` projects to zero in $`R[\Gamma / N]`,
it kills every vector fixed by {lean}`N`. -/
theorem completedSMul_eq_zero_of_proj_eq_zero {N : OpenNormalSubgroup Γ}
    {x : completedGroupAlgebra R Γ} (hx : completedGroupAlgebra.proj R Γ N x = 0) {v : V}
    (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) : ρ.completedSMul x v = 0 := by
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv, completedAsAlgebraHom_apply, hx, map_zero,
    LinearMap.zero_apply, Submodule.coe_zero]

/-- *A group element acts through {lean}`ρ`*: $`of R \Gamma \gamma \cdot v = \rho \gamma v`. -/
@[simp]
theorem completedSMul_of (γ : Γ) (v : V) :
    ρ.completedSMul (completedGroupAlgebra.of R Γ γ) v = ρ γ v :=
  ρ.coe_completedAsAlgebraHom_of _ γ _

/-- *A scalar of {lean}`R` acts as a scalar*:
{lean}`ρ.completedSMul (algebraMap R (completedGroupAlgebra R Γ) r) v = r • v`. -/
@[simp]
theorem completedSMul_algebraMap (r : R) (v : V) :
    ρ.completedSMul (algebraMap R (completedGroupAlgebra R Γ) r) v = r • v := by
  simp [completedSMul, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The unit of $`R[[\Gamma]]` acts as the identity. -/
@[simp]
theorem one_completedSMul (v : V) : ρ.completedSMul (1 : completedGroupAlgebra R Γ) v = v := by
  simp [completedSMul]

/-- The zero element of $`R[[\Gamma]]` acts as zero. -/
@[simp]
theorem zero_completedSMul (v : V) : ρ.completedSMul (0 : completedGroupAlgebra R Γ) v = 0 := by
  simp [completedSMul]

/-- Multiplication in $`R[[\Gamma]]` acts by successive scalar actions. -/
theorem mul_completedSMul (x y : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (x * y) v = ρ.completedSMul x (ρ.completedSMul y v) := by
  obtain ⟨N, hv⟩ := ρ.exists_openNormalSubgroup_mem_invariants v
  have hy : (⟨ρ.completedSMul y v, ρ.completedSMul_mem_invariants y hv⟩ :
      invariants (ρ.comp N.toSubgroup.subtype)) = ρ.completedAsAlgebraHom N y ⟨v, hv⟩ :=
    Subtype.ext (ρ.completedSMul_eq_completedAsAlgebraHom y hv)
  rw [ρ.completedSMul_eq_completedAsAlgebraHom _ hv,
    ρ.completedSMul_eq_completedAsAlgebraHom _ (ρ.completedSMul_mem_invariants y hv), hy, map_mul,
    mul_apply_eq_comp]

/-- The sum of two elements of $`R[[\Gamma]]` acts as the sum of their actions. -/
theorem add_completedSMul (x y : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (x + y) v = ρ.completedSMul x v + ρ.completedSMul y v := by
  simp [completedSMul]

/-- Scaling an element of $`R[[\Gamma]]` by $`r : R` scales its action by {lean}`r`. -/
theorem smul_completedSMul (r : R) (x : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (r • x) v = r • ρ.completedSMul x v := by
  simp [completedSMul]

/-- Every element of $`R[[\Gamma]]` sends zero to zero. -/
@[simp]
theorem completedSMul_zero (x : completedGroupAlgebra R Γ) : ρ.completedSMul x 0 = 0 := by
  obtain ⟨N, -⟩ := ρ.exists_openNormalSubgroup_mem_invariants 0
  rw [ρ.completedSMul_eq_completedAsAlgebraHom (N := N) x (zero_mem _)]
  exact congrArg Subtype.val (map_zero (ρ.completedAsAlgebraHom N x))

/-- The action of $`R[[\Gamma]]` distributes over addition. -/
theorem completedSMul_add (x : completedGroupAlgebra R Γ) (v w : V) :
    ρ.completedSMul x (v + w) = ρ.completedSMul x v + ρ.completedSMul x w := by
  obtain ⟨N, hv⟩ := ρ.exists_openNormalSubgroup_mem_invariants v
  obtain ⟨N', hw⟩ := ρ.exists_openNormalSubgroup_mem_invariants w
  have hv' : v ∈ invariants (ρ.comp (N ⊓ N').toSubgroup.subtype) :=
    invariants_comp_subtype_antitone (ρ := ρ) (inf_le_left : N ⊓ N' ≤ N) hv
  have hw' : w ∈ invariants (ρ.comp (N ⊓ N').toSubgroup.subtype) :=
    invariants_comp_subtype_antitone (ρ := ρ) (inf_le_right : N ⊓ N' ≤ N') hw
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x (add_mem hv' hw'),
    ρ.completedSMul_eq_completedAsAlgebraHom x hv', ρ.completedSMul_eq_completedAsAlgebraHom x hw',
    ← Submodule.coe_add, ← map_add, AddMemClass.mk_add_mk]

/-- *A smooth representation of a compact group is a module over the completed group algebra.* The
scalar action is {name}`Representation.completedSMul`, so the group elements act through {lean}`ρ`.
The structure depends on {lean}`ρ` and is not an instance; consumers introduce it with
{tactic}`letI := ρ.completedGroupAlgebraModule`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule : Module (completedGroupAlgebra R Γ) V where
  smul := ρ.completedSMul
  one_smul := ρ.one_completedSMul
  mul_smul := ρ.mul_completedSMul
  smul_zero := ρ.completedSMul_zero
  smul_add := ρ.completedSMul_add
  add_smul := ρ.add_completedSMul
  zero_smul := ρ.zero_completedSMul

/-- The scalar action of {name}`Representation.completedGroupAlgebraModule` is
{name}`Representation.completedSMul`. -/
@[simp]
theorem completedGroupAlgebraModule_smul (x : completedGroupAlgebra R Γ) (v : V) :
    letI := ρ.completedGroupAlgebraModule
    x • v = ρ.completedSMul x v :=
  (rfl)

/-- The $`R[[\Gamma]]`-module structure is compatible with the {lean}`R`-module structure. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := ρ.completedGroupAlgebraModule
    IsScalarTower R (completedGroupAlgebra R Γ) V :=
  letI := ρ.completedGroupAlgebraModule
  ⟨ρ.smul_completedSMul⟩

/-- *Uniqueness of the action.* Let {lean}`s` be an action of $`R[[\Gamma]]` on {lean}`V` that is
additive and {lean}`R`-linear in the algebra variable, in which every group element acts through
{lean}`ρ`, and in which every element acts on each vector through a finite level: for each {lean}`v`
there is an open normal subgroup $`N` such that elements with zero projection to $`R[\Gamma / N]`
kill {lean}`v`. Then {lean}`s` is {name}`Representation.completedSMul`. -/
theorem completedSMul_unique (s : completedGroupAlgebra R Γ → V → V)
    (hadd : ∀ x y v, s (x + y) v = s x v + s y v) (hsmul : ∀ (r : R) x v, s (r • x) v = r • s x v)
    (hof : ∀ γ v, s (completedGroupAlgebra.of R Γ γ) v = ρ γ v)
    (hlevel : ∀ v, ∃ N : OpenNormalSubgroup Γ,
      ∀ x, completedGroupAlgebra.proj R Γ N x = 0 → s x v = 0)
    (x : completedGroupAlgebra R Γ) (v : V) : s x v = ρ.completedSMul x v := by
  obtain ⟨N, hN⟩ := hlevel v
  obtain ⟨N', hv⟩ := ρ.exists_openNormalSubgroup_mem_invariants v
  obtain ⟨y, hy, hyx⟩ := completedGroupAlgebra.exists_mem_span_range_of_proj_eq _ _ x (N ⊓ N')
  -- `x` and `y` have the same projections to `R[Γ ⧸ N]` and to `R[Γ ⧸ N']`.
  have hproj {M : OpenNormalSubgroup Γ} (hM : N ⊓ N' ≤ M) :
      completedGroupAlgebra.proj R Γ M (x - y) = 0 := by
    rw [map_sub, ← completedGroupAlgebra.mapDomain_mapOfLE_proj hM x,
      ← completedGroupAlgebra.mapDomain_mapOfLE_proj hM y, hyx, sub_self]
  have hs : s x v = s y v := by
    have := hadd (x - y) y v
    rwa [sub_add_cancel, hN _ (hproj inf_le_left), zero_add] at this
  have hc : ρ.completedSMul x v = ρ.completedSMul y v := by
    rw [← sub_add_cancel x y, add_completedSMul,
      ρ.completedSMul_eq_zero_of_proj_eq_zero (hproj inf_le_right) hv, zero_add]
  rw [hs, hc]
  clear hs hc hproj hyx
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨γ, rfl⟩ := hz
    rw [hof, completedSMul_of]
  | zero =>
    have := hsmul 0 0 v
    rw [zero_smul, zero_smul] at this
    rw [this, zero_completedSMul]
  | add a b _ _ ha hb => rw [hadd, add_completedSMul, ha, hb]
  | smul r a _ ha => rw [hsmul, smul_completedSMul, ha]

/-- On a trivial representation, $`R[[\Gamma]]` acts through the augmentation $`R[[\Gamma]] \to R`.
-/
theorem completedSMul_of_isTrivial [ρ.IsTrivial] (x : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul x v = completedGroupAlgebra.augmentation R Γ x • v :=
  (ρ.completedSMul_unique (fun x v ↦ completedGroupAlgebra.augmentation R Γ x • v)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [Algebra.smul_def, map_mul, completedGroupAlgebra.augmentation_algebraMap,
      mul_smul])
    (fun _ _ ↦ by rw [completedGroupAlgebra.augmentation_of, one_smul, isTrivial_apply])
    (fun _ ↦ ⟨⊤, fun _ hx ↦ by
      rw [← completedGroupAlgebra.augmentation_proj ⊤, hx, map_zero, zero_smul]⟩) x v).symm

/-! ### Functoriality -/

variable {ρ σ}

/-- *Intertwining maps are $`R[[\Gamma]]`-linear.* An intertwining map between smooth
representations of a compact group commutes with the actions of the completed group algebra. -/
theorem IntertwiningMap.map_completedSMul [IsSmooth σ] (f : ρ.IntertwiningMap σ)
    (x : completedGroupAlgebra R Γ) (v : V) :
    f (ρ.completedSMul x v) = σ.completedSMul x (f v) := by
  obtain ⟨N, hv⟩ := ρ.exists_openNormalSubgroup_mem_invariants v
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv, f.map_coe_completedAsAlgebraHom,
    σ.completedSMul_eq_completedAsAlgebraHom]

/-- *Subrepresentations are $`R[[\Gamma]]`-submodules.* A subrepresentation of a smooth
representation of a compact group is stable under the action of the completed group algebra. -/
theorem _root_.Subrepresentation.completedSMul_mem (S : Subrepresentation ρ)
    (x : completedGroupAlgebra R Γ) {v : V} (hv : v ∈ S) : ρ.completedSMul x v ∈ S := by
  have h := S.subtype.map_completedSMul x ⟨v, hv⟩
  simp only [Subrepresentation.coe_subtype] at h
  exact h ▸ Submodule.coe_mem _

end Smooth

end Representation
