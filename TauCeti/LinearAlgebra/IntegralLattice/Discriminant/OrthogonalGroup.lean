/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of the isometry group on the discriminant form

A self-isometry $`g` of an integral lattice $`L` maps the dual lattice $`L^v` onto itself, so it
acts on the discriminant group $`A_L = L^v / L`. This action is a group homomorphism
$`O(L) \to \operatorname{Aut}(A_L)`, and when $`L` is even and nondegenerate it takes values in the
orthogonal group $`O(q_L)` of the discriminant quadratic module. Nikulin's surjectivity theorem for
$`O(L) \to O(q_L)` and his description of primitive embeddings through isometries of discriminant
forms are statements about this homomorphism.

Its kernel, the _discriminant kernel_ $`\widetilde{O}(L)`, consists of the self-isometries acting
trivially on $`A_L`, that is, moving every dual vector by a lattice vector. For nondegenerate $`L`
it has finite index in $`O(L)`, since $`A_L` is finite. It contains the principal congruence
subgroup of every level $`d` with $`d \cdot A_L = 0`; it contains $`-1` exactly when $`A_L` is
$`2`-elementary; it is all of $`O(L)` when $`L` is unimodular; and conjugation by an isometry
$`L \cong M` carries $`\widetilde{O}(L)` onto $`\widetilde{O}(M)`.

An orthogonal sum $`f \bot g` lies in $`\widetilde{O}(L \bot M)` exactly when
$`f \in \widetilde{O}(L)` and $`g \in \widetilde{O}(M)`. When $`L` is even unimodular, $`A_L = 0`
and the discriminant form of $`L \bot M` is that of $`M`, so surjectivity of $`O(M) \to O(q_M)`
passes to $`O(L \bot M) \to O(q_{L \bot M})` through the isometries $`1 \bot g`.

## Main definitions

* {forward}`TauCeti.IntegralLattice.Isometry.discriminantGroupHom`: the action
  $`O(L) \to \operatorname{Aut}(A_L)`.
* {forward}`TauCeti.IntegralLattice.Isometry.discriminantKernel`: its kernel $`\widetilde{O}(L)`.
* {forward}`TauCeti.IntegralLattice.Isometry.discriminantOrthogonalHom`: for even nondegenerate
  $`L`, the homomorphism $`O(L) \to O(q_L)`.

## Main results

* {forward}`TauCeti.IntegralLattice.Isometry.mem_discriminantKernel_iff`: $`g \in \widetilde{O}(L)`
  exactly when $`g x - x \in L` for every $`x \in L^v`.
* {forward}`TauCeti.IntegralLattice.Isometry.instFiniteIndexDiscriminantKernel`: $`\widetilde{O}(L)`
  has finite index for nondegenerate $`L`.
* {forward}`TauCeti.IntegralLattice.Isometry.congruenceSubgroup_le_discriminantKernel`: the
  congruence subgroup of level $`d` lies in $`\widetilde{O}(L)` when $`d` kills $`A_L`.
* {forward}`TauCeti.IntegralLattice.Isometry.discriminantGroupEquiv_unitsSMul_apply`: multiplication
  by a unit $`u` of $`\mathbb{Z}` acts on $`A_L` as multiplication by $`u`.
* {forward}`TauCeti.IntegralLattice.Isometry.neg_mem_discriminantKernel_iff`:
  $`-1 \in \widetilde{O}(L)` exactly when $`2 \cdot A_L = 0`.
* {forward}`TauCeti.IntegralLattice.Isometry.rootReflection_mem_discriminantKernel` and
  {forward}`TauCeti.IntegralLattice.Isometry.negRootReflection_mem_discriminantKernel`: reflections
  in lattice vectors of norm $`2` and $`-2` lie in $`\widetilde{O}(L)`.
* {forward}`TauCeti.IntegralLattice.IsUnimodular.discriminantKernel_eq_top`:
  $`\widetilde{O}(L) = O(L)` for unimodular $`L`.
* {forward}`TauCeti.IntegralLattice.Isometry.map_conjMulEquiv_discriminantKernel`: conjugation by an
  isometry $`L \cong M` maps $`\widetilde{O}(L)` onto $`\widetilde{O}(M)`.
* {forward}`TauCeti.IntegralLattice.Isometry.ker_discriminantOrthogonalHom`: the kernel of
  $`O(L) \to O(q_L)` is $`\widetilde{O}(L)`.
* {forward}`TauCeti.IntegralLattice.Isometry.discriminantOrthogonalHom_conjMulEquiv` and
  {forward}`TauCeti.IntegralLattice.Isometry.discriminantOrthogonalHom_surjective_iff`: an isometry
  $`L \cong M` intertwines $`O(L) \to O(q_L)` and $`O(M) \to O(q_M)`, so one is surjective exactly
  when the other is.
* {forward}`TauCeti.IntegralLattice.Isometry.orthogonalSum_mem_discriminantKernel_iff`:
  $`f \bot g \in \widetilde{O}(L \bot M)` exactly when $`f \in \widetilde{O}(L)` and
  $`g \in \widetilde{O}(M)`.
* {forward}`TauCeti.IntegralLattice.IsUnimodular.discriminantOrthogonalHom_orthogonalSum_surjective`:
  for $`L` even unimodular, if $`O(M) \to O(q_M)` is surjective then so is
  $`O(L \bot M) \to O(q_{L \bot M})`.

## References

* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_, §1.14 and
  §1.15.
* W. Ebeling, _Lattices and Codes_, Chapter 1.
-/

public section

namespace TauCeti

namespace IntegralLattice

namespace Isometry

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-! ### The action on the discriminant group -/

/-- The action of the isometry group $`O(L)` on the discriminant group $`A_L = L^v / L`, as a group
homomorphism into the automorphism group of $`A_L`. -/
def discriminantGroupHom (L : IntegralLattice V) :
    Isometry L L →* (L.DiscriminantGroup ≃ₗ[ℤ] L.DiscriminantGroup) where
  toFun g := g.discriminantGroupEquiv
  map_one' := discriminantGroupEquiv_refl L
  map_mul' g h := by rw [mul_def, discriminantGroupEquiv_trans, LinearEquiv.mul_eq_trans]

@[simp]
theorem discriminantGroupHom_apply (g : Isometry L L) :
    discriminantGroupHom L g = g.discriminantGroupEquiv :=
  (rfl)

/-- A self-isometry acts on the class of a dual vector through its image. -/
theorem discriminantGroupHom_apply_mk (g : Isometry L L) (x : L.dualCarrier) :
    discriminantGroupHom L g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (g.dualCarrierEquiv x) := by
  simp

/-- Negation acts on the discriminant group as negation. -/
@[simp]
theorem discriminantGroupEquiv_neg (L : IntegralLattice V) :
    (neg L).discriminantGroupEquiv = LinearEquiv.neg ℤ := by
  ext a
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    rw [discriminantGroupEquiv_mk, LinearEquiv.neg_apply, ← Submodule.Quotient.mk_neg]
    congr 1
    ext
    simp

/-- Multiplication by a unit {lean}`u` of $`\mathbb{Z}` acts on the discriminant group as
multiplication by {lean}`u`. -/
@[simp]
theorem discriminantGroupEquiv_unitsSMul_apply (u : ℤˣ) (L : IntegralLattice V)
    (a : L.DiscriminantGroup) : (unitsSMul u L).discriminantGroupEquiv a = (u : ℤ) • a := by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    rw [discriminantGroupEquiv_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    ext
    simp

/-! ### The discriminant kernel -/

/-- The discriminant kernel $`\widetilde{O}(L)`: the self-isometries of {lean}`L` acting trivially
on the discriminant group $`A_L`. -/
def discriminantKernel (L : IntegralLattice V) : Subgroup (Isometry L L) :=
  (discriminantGroupHom L).ker

/-- The discriminant kernel is the kernel of the action $`O(L) \to \operatorname{Aut}(A_L)`. -/
@[simp]
theorem ker_discriminantGroupHom (L : IntegralLattice V) :
    (discriminantGroupHom L).ker = discriminantKernel L :=
  (rfl)

instance (L : IntegralLattice V) : (discriminantKernel L).Normal :=
  MonoidHom.normal_ker _

/-- A self-isometry lies in the discriminant kernel exactly when it moves every vector of the dual
lattice by a vector of the lattice. -/
theorem mem_discriminantKernel_iff {g : Isometry L L} :
    g ∈ discriminantKernel L ↔ ∀ x ∈ L.dualCarrier, g x - x ∈ L.carrier := by
  rw [discriminantKernel, MonoidHom.mem_ker]
  refine ⟨fun hg x hx ↦ ?_, fun hg ↦ LinearEquiv.ext fun a ↦ ?_⟩
  · have h := LinearEquiv.congr_fun hg (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [discriminantGroupHom_apply_mk, FunLike.coe_one_eq_id, id_eq,
      L.discriminantGroup_mk_eq_iff] at h
    simpa using h
  · induction a using Submodule.Quotient.induction_on with
    | _ x =>
      rw [discriminantGroupHom_apply_mk, FunLike.coe_one_eq_id, id_eq,
        L.discriminantGroup_mk_eq_iff]
      simpa using hg x x.property

/-- For a nondegenerate lattice the discriminant kernel has finite index in $`O(L)`, because the
discriminant group is finite. -/
instance instFiniteIndexDiscriminantKernel (L : IntegralLattice V) [L.IsNondegenerate] :
    (discriminantKernel L).FiniteIndex := by
  have : Finite (L.DiscriminantGroup ≃ₗ[ℤ] L.DiscriminantGroup) := FunLike.finite _
  rw [discriminantKernel]
  infer_instance

/-- The principal congruence subgroup of any level {lean}`d` that kills the discriminant group lies
in the discriminant kernel: if $`g x \equiv x` modulo $`d L` for $`x \in L` and
$`d L^v \subseteq L`, then $`g x \equiv x` modulo {lean}`L` for $`x \in L^v`. -/
theorem congruenceSubgroup_le_discriminantKernel {d : ℤ}
    (hd : ∀ a : L.DiscriminantGroup, d • a = 0) :
    congruenceSubgroup L d ≤ discriminantKernel L := by
  intro g hg
  rcases eq_or_ne d 0 with rfl | hd0
  · -- At level zero the congruence subgroup is trivial.
    have h1 : g = 1 := carrierEquivHom_injective L <| LinearEquiv.ext fun x ↦ by
      obtain ⟨y, hy⟩ := mem_congruenceSubgroup_iff.mp hg x
      rw [zero_smul, sub_eq_zero] at hy
      rw [carrierEquivHom_apply, hy, map_one, FunLike.coe_one_eq_id, id_eq]
    rw [h1]
    exact one_mem _
  rw [mem_discriminantKernel_iff]
  intro x hx
  have hdx : d • x ∈ L.carrier := by
    have h := hd (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [← Submodule.Quotient.mk_smul, L.discriminantGroup_mk_eq_zero_iff] at h
    simpa using h
  obtain ⟨y, hy⟩ := mem_congruenceSubgroup_iff.mp hg ⟨d • x, hdx⟩
  have hy' : d • (g x - x) = d • (y : V) := by
    have := congrArg (fun z : L ↦ (z : V)) hy
    simpa [coe_carrierEquiv_apply, smul_sub] using this
  have hinj : g x - x = (y : V) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ d (y : V)] at hy'
    exact smul_right_injective V (Int.cast_ne_zero.mpr hd0) hy'
  rw [hinj]
  exact y.property

/-- Negation lies in the discriminant kernel exactly when the discriminant group is
$`2`-elementary, that is, killed by $`2`. -/
theorem neg_mem_discriminantKernel_iff :
    neg L ∈ discriminantKernel L ↔ ∀ a : L.DiscriminantGroup, (2 : ℤ) • a = 0 := by
  rw [discriminantKernel, MonoidHom.mem_ker, discriminantGroupHom_apply, discriminantGroupEquiv_neg]
  refine ⟨fun h a ↦ ?_, fun h ↦ LinearEquiv.ext fun a ↦ ?_⟩
  · have ha := LinearEquiv.congr_fun h a
    rw [LinearEquiv.neg_apply, FunLike.coe_one_eq_id, id_eq, neg_eq_iff_add_eq_zero] at ha
    rw [two_zsmul, ha]
  · rw [LinearEquiv.neg_apply, FunLike.coe_one_eq_id, id_eq, neg_eq_iff_add_eq_zero, ← two_zsmul]
    exact h a

/-- The reflection in a lattice vector of norm $`2` lies in the discriminant kernel: it moves a dual
vector $`y` by $`-B(x, y) \cdot x`, an integral multiple of the lattice vector {lean}`x`. -/
theorem rootReflection_mem_discriminantKernel (x : L) (hx : L.integralNorm x = 2) :
    rootReflection x hx ∈ discriminantKernel L := by
  refine mem_discriminantKernel_iff.mpr fun y hy ↦ ?_
  rw [rootReflection_apply, sub_sub_cancel_left, L.isSymm.eq, ← L.dualPairing_cast ⟨y, hy⟩ x,
    Int.cast_smul_eq_zsmul]
  exact neg_mem (Submodule.smul_mem _ _ x.property)

/-- The reflection in a lattice vector of norm $`-2` lies in the discriminant kernel: it moves a
dual vector $`y` by $`B(x, y) \cdot x`, an integral multiple of the lattice vector {lean}`x`. -/
theorem negRootReflection_mem_discriminantKernel (x : L) (hx : L.integralNorm x = -2) :
    negRootReflection x hx ∈ discriminantKernel L := by
  refine mem_discriminantKernel_iff.mpr fun y hy ↦ ?_
  rw [negRootReflection_apply, add_sub_cancel_left, L.isSymm.eq, ← L.dualPairing_cast ⟨y, hy⟩ x,
    Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ x.property

/-! ### Conjugation -/

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- Conjugation by an isometry $`e : L \cong M` corresponds, on discriminant groups, to conjugation
by the induced equivalence $`A_L \simeq A_M`. -/
theorem discriminantGroupHom_conjMulEquiv (e : Isometry L M) (g : Isometry L L) :
    discriminantGroupHom M (e.conjMulEquiv g) =
      (e.discriminantGroupEquiv.symm.trans (discriminantGroupHom L g)).trans
        e.discriminantGroupEquiv := by
  have h : e.conjMulEquiv g = (e.symm.trans g).trans e :=
    Isometry.ext fun y ↦ by rw [conjMulEquiv_apply, trans_apply, trans_apply]
  rw [discriminantGroupHom_apply, discriminantGroupHom_apply, h, discriminantGroupEquiv_trans,
    discriminantGroupEquiv_trans, discriminantGroupEquiv_symm]

/-- Pointwise form of {name}`discriminantGroupHom_conjMulEquiv`: the conjugate of {lean}`g` by
$`e : L \cong M` acts on the image under {lean}`e` of a discriminant class as {lean}`e` applied to
the action of {lean}`g`. -/
@[simp]
theorem discriminantGroupEquiv_conjMulEquiv_apply (e : Isometry L M) (g : Isometry L L)
    (z : L.DiscriminantGroup) :
    (e.conjMulEquiv g).discriminantGroupEquiv (e.discriminantGroupEquiv z) =
      e.discriminantGroupEquiv (g.discriminantGroupEquiv z) := by
  rw [← discriminantGroupHom_apply, discriminantGroupHom_conjMulEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, discriminantGroupHom_apply]

/-- Conjugation by an isometry preserves membership in the discriminant kernel. -/
@[simp]
theorem conjMulEquiv_mem_discriminantKernel_iff (e : Isometry L M) {g : Isometry L L} :
    e.conjMulEquiv g ∈ discriminantKernel M ↔ g ∈ discriminantKernel L := by
  simp only [discriminantKernel, MonoidHom.mem_ker, discriminantGroupHom_conjMulEquiv]
  constructor
  · intro h
    ext a
    simpa using congrArg e.discriminantGroupEquiv.symm
      (LinearEquiv.congr_fun h (e.discriminantGroupEquiv a))
  · intro h
    ext b
    simp [h]

/-- Conjugation by an isometry $`L \cong M` maps the discriminant kernel of {lean}`L` onto that of
{lean}`M`. -/
theorem map_conjMulEquiv_discriminantKernel (e : Isometry L M) :
    (discriminantKernel L).map e.conjMulEquiv.toMonoidHom = discriminantKernel M := by
  ext g
  rw [Subgroup.mem_map_equiv, ← conjMulEquiv_mem_discriminantKernel_iff e,
    MulEquiv.apply_symm_apply]

/-! ### The action on the discriminant quadratic module -/

/-- For an even nondegenerate lattice {lean}`L`, the action of $`O(L)` on the discriminant group
preserves the discriminant quadratic form $`q_L`, giving a homomorphism $`O(L) \to O(q_L)`. -/
noncomputable def discriminantOrthogonalHom (L : IntegralLattice V) [L.IsNondegenerate]
    (hL : L.IsEven) :
    Isometry L L →* FiniteQuadraticModule.orthogonalGroup (L.discriminantQuadraticModule hL) :=
  (discriminantGroupHom L).codRestrict _ fun g ↦
    QuadraticMap.mem_orthogonalGroup_iff.mpr fun a ↦
      (congrArg (L.discriminantQuadraticModule hL).quadratic
        (g.discriminantQuadraticIsometry_apply hL a)).symm.trans
          ((g.discriminantQuadraticIsometry hL).map_app a)

/-- The homomorphism $`O(L) \to O(q_L)` acts through the discriminant-group action. -/
@[simp]
theorem coe_discriminantOrthogonalHom [L.IsNondegenerate] (hL : L.IsEven) (g : Isometry L L) :
    (discriminantOrthogonalHom L hL g :
        L.discriminantQuadraticModule hL ≃ₗ[ℤ] L.discriminantQuadraticModule hL) =
      discriminantGroupHom L g :=
  (rfl)

/-- Negation is sent to the negation element of $`O(q_L)`. -/
@[simp]
theorem discriminantOrthogonalHom_neg [L.IsNondegenerate] (hL : L.IsEven) :
    discriminantOrthogonalHom L hL (neg L) =
      QuadraticMap.negOrthogonal (L.discriminantQuadraticModule hL).quadratic :=
  Subtype.ext <| LinearEquiv.ext fun a ↦ by
    simp only [coe_discriminantOrthogonalHom, discriminantGroupHom_apply,
      discriminantGroupEquiv_neg, QuadraticMap.coe_negOrthogonal]
    exact LinearEquiv.neg_apply a

/-- The kernel of $`O(L) \to O(q_L)` is the discriminant kernel. -/
@[simp]
theorem ker_discriminantOrthogonalHom [L.IsNondegenerate] (hL : L.IsEven) :
    (discriminantOrthogonalHom L hL).ker = discriminantKernel L :=
  MonoidHom.ker_codRestrict _ _ _

/-- Conjugation by an isometry $`e : L \cong M` corresponds, in the orthogonal groups of the
discriminant forms, to conjugation by the induced isometry $`q_L \cong q_M`. -/
theorem discriminantOrthogonalHom_conjMulEquiv [L.IsNondegenerate] [M.IsNondegenerate]
    (hL : L.IsEven) (hM : M.IsEven) (e : Isometry L M) (g : Isometry L L) :
    discriminantOrthogonalHom M hM (e.conjMulEquiv g) =
      (e.discriminantQuadraticIsometry hL).orthogonalGroupCongr
        (discriminantOrthogonalHom L hL g) :=
  Subtype.ext <| LinearEquiv.ext fun a ↦ by
    obtain ⟨b, rfl⟩ := EquivLike.surjective (e.discriminantQuadraticIsometry hL) a
    rw [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
      QuadraticMap.IsometryEquiv.symm_apply_apply, coe_discriminantOrthogonalHom,
      coe_discriminantOrthogonalHom, discriminantGroupHom_apply, discriminantGroupHom_apply]
    -- Rewrite the discriminant-group statement into the quadratic-module one: the goal's carrier
    -- is that of the discriminant quadratic module, where `rw` cannot reach the arguments.
    have h := discriminantGroupEquiv_conjMulEquiv_apply e g b
    rwa [← discriminantQuadraticIsometry_apply e hL,
      ← discriminantQuadraticIsometry_apply e hL b] at h

/-- The surjectivity of $`O(L) \to O(q_L)` is invariant under isometries of lattices. -/
theorem discriminantOrthogonalHom_surjective_iff [L.IsNondegenerate] [M.IsNondegenerate]
    (hL : L.IsEven) (hM : M.IsEven) (e : Isometry L M) :
    Function.Surjective (discriminantOrthogonalHom L hL) ↔
      Function.Surjective (discriminantOrthogonalHom M hM) := by
  have h : ⇑(discriminantOrthogonalHom M hM) ∘ e.conjMulEquiv =
      (e.discriminantQuadraticIsometry hL).orthogonalGroupCongr ∘
        discriminantOrthogonalHom L hL :=
    funext (discriminantOrthogonalHom_conjMulEquiv hL hM e)
  rw [← e.conjMulEquiv.surjective.of_comp_iff, h, EquivLike.comp_surjective]

/-! ### Orthogonal sums -/

/-- An orthogonal sum of self-isometries acts trivially on the discriminant group of $`L \bot M`
exactly when each summand acts trivially on its own discriminant group. -/
@[simp]
theorem orthogonalSum_mem_discriminantKernel_iff {f : Isometry L L} {g : Isometry M M} :
    f.orthogonalSum g ∈ discriminantKernel (L.orthogonalSum M) ↔
      f ∈ discriminantKernel L ∧ g ∈ discriminantKernel M := by
  simp only [discriminantKernel, MonoidHom.mem_ker, discriminantGroupHom_apply]
  refine ⟨fun h ↦ ⟨LinearEquiv.ext fun a ↦ ?_, LinearEquiv.ext fun b ↦ ?_⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  · simpa [h] using (congrArg Prod.fst (discriminantGroupOrthogonalSumEquiv_orthogonalSum
      f g ((L.discriminantGroupOrthogonalSumEquiv M).symm (a, 0)))).symm
  · simpa [h] using (congrArg Prod.snd (discriminantGroupOrthogonalSumEquiv_orthogonalSum
      f g ((L.discriminantGroupOrthogonalSumEquiv M).symm (0, b)))).symm
  · refine LinearEquiv.ext fun c ↦ (L.discriminantGroupOrthogonalSumEquiv M).injective ?_
    rw [discriminantGroupOrthogonalSumEquiv_orthogonalSum, hf, hg]
    simp only [FunLike.coe_one_eq_id, id_eq]

end Isometry

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A unimodular lattice has trivial discriminant group, so every self-isometry lies in its
discriminant kernel. -/
theorem IsUnimodular.discriminantKernel_eq_top {L : IntegralLattice V} (hL : L.IsUnimodular) :
    Isometry.discriminantKernel L = ⊤ := by
  have := L.isUnimodular_iff_subsingleton_discriminantGroup.mp hL
  rw [eq_top_iff]
  intro g _
  rw [Isometry.discriminantKernel, MonoidHom.mem_ker]
  exact LinearEquiv.ext fun a ↦ Subsingleton.elim _ _

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {L : IntegralLattice V} {M : IntegralLattice W}

/-- *Adding an even unimodular summand preserves discriminant surjectivity.* Let {lean}`L` be even
unimodular and {lean}`M` even nondegenerate. If every isometry of the discriminant form of {lean}`M`
is induced by an isometry of {lean}`M`, then every isometry of the discriminant form of $`L \bot M`
is induced by an isometry of $`L \bot M`. -/
theorem IsUnimodular.discriminantOrthogonalHom_orthogonalSum_surjective (hLu : L.IsUnimodular)
    (hL : L.IsEven) (hM : M.IsEven) [M.IsNondegenerate] [(L.orthogonalSum M).IsNondegenerate]
    (h : Function.Surjective (Isometry.discriminantOrthogonalHom M hM)) :
    Function.Surjective (Isometry.discriminantOrthogonalHom (L.orthogonalSum M)
      ((L.isEven_orthogonalSum_iff M).mpr ⟨hL, hM⟩)) := by
  have : L.IsNondegenerate := ⟨hLu.nondegenerate⟩
  let : Unique (L.discriminantQuadraticModule hL) :=
    @uniqueOfSubsingleton _ (L.isUnimodular_iff_subsingleton_discriminantGroup.mp hLu) 0
  -- The discriminant form of `L ⊥ M` is that of `M`, by deleting the trivial factor `A_L`.
  let ψ := (discriminantQuadraticIsometryOrthogonalSum L M hL hM).trans
    (QuadraticMap.IsometryEquiv.uniqueProd _ _)
  -- Since `A_L = 0`, a preimage of `σ` is `1 ⊥ g`, where `g ∈ O(M)` induces `σ` read on `A_M`.
  intro σ
  obtain ⟨g, hg⟩ := h (ψ.orthogonalGroupCongr σ)
  refine ⟨(1 : Isometry L L).orthogonalSum g, ψ.orthogonalGroupCongr.injective ?_⟩
  rw [← hg]
  refine Subtype.ext <| LinearEquiv.ext fun a ↦ ?_
  simp only [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
    Isometry.coe_discriminantOrthogonalHom, Isometry.discriminantGroupHom_apply]
  -- `ψ` reads off the `A_M`-component of the canonical splitting `A_(L ⊥ M) ≃ A_L × A_M`.
  have hψ (x) : ψ x = (L.discriminantGroupOrthogonalSumEquiv M x).2 :=
    (QuadraticMap.IsometryEquiv.uniqueProd_apply _ _ _).trans
      (congrArg Prod.snd (discriminantQuadraticIsometryOrthogonalSum_apply L M hL hM x))
  obtain ⟨c, rfl⟩ := EquivLike.surjective ψ a
  rw [QuadraticMap.IsometryEquiv.symm_apply_apply, hψ, hψ]
  -- The carrier of the discriminant quadratic module is definitionally the discriminant group,
  -- which `rw` cannot see through; the naturality statement applies up to this unfolding.
  exact congrArg Prod.snd (discriminantGroupOrthogonalSumEquiv_orthogonalSum 1 g c)

end IntegralLattice

end TauCeti
