/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a summand of fixed vectors off an orbit space

Let a group $`K` act on a finite-dimensional vector space $`V` over a complete nontrivially normed
field by additive homeomorphisms, and let $`V = A \oplus W` be a direct sum decomposition in which
every vector of $`A` is fixed by $`K`. Let $`S \subseteq V` be a $`K`-invariant set which is
invariant under the translations by $`A`, that is $`a + v \in S` for $`a \in A` and $`v \in S`, and
let $`T = S \cap W`, which we assume $`K`-invariant as well. Every point of $`S` is $`a + w` for
unique $`a \in A` and $`w \in T`, and $`k \cdot (a + w) = a + k \cdot w`. So the orbit space of $`S`
is the product of $`A` and the orbit space of $`T`:

$`S / K \simeq_{t} A \times T / K`,  $`[a + w] \mapsto (a, [w])`

({forward}`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl`). No compactness of $`K`,
freeness, or separation of the orbit spaces is needed: the inverse is continuous because the product
of the identity of $`A` and the open orbit projection of $`T` is a quotient map. Translating by a
fixed vector also leaves stabilizers unchanged
({name (scope := "TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction")}`MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`),
so the homeomorphism preserves orbit types: the stabilizer of $`a + w` is that of $`w`.

The main example is the local model of singular symplectic reduction: a compact group $`K` acting
linearly on a symplectic vector space $`V` with quadratic moment map $`\mu`, the fixed vectors
$`A = V^K`, their symplectic complement $`W`, and the zero level $`S = \mu^{-1}(0)`, which is
invariant under translation by fixed vectors. This is how the reduced space $`\mu^{-1}(0) / K`
splits as $`V^K` times the reduced space of the representation on $`W`, in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Splitting`.

## Main definitions

* {forward}`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl`: the homeomorphism
  $`S / K \simeq_{t} A \times T / K`.

## Main results

* {forward}`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk`,
  {forward}`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_mk_add`: the homeomorphism and
  its inverse on orbits, $`[a + w] \leftrightarrow (a, [w])`.

## References

* L. Bates and E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 and the proof of Corollary 14 (the reduced space of the
  symplectic slice is the product of the fixed vectors and the reduced space of their symplectic
  complement).
-/

public section

noncomputable section

open Submodule

namespace TauCeti

namespace MulAction

open _root_.MulAction

variable {K V : Type*} [AddCommGroup V] [Group K] [DistribMulAction K V] {S T : SubMulAction K V}

/-! ### The decomposition of the points of $`S` -/

section Decomposition

variable {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 V] {A W : Submodule 𝕜 V} (hAW : IsCompl A W)
include hAW

variable (hS : ∀ a ∈ A, ∀ v ∈ S, a + v ∈ S) (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ v ∈ W)
include hS hT

/-- The {lean}`W`-component of a point of {lean}`S` lies in {lean}`T`. -/
private theorem projection_mem_of_mem {v : V} (hv : v ∈ S) : W.projection A hAW.symm v ∈ T := by
  refine (hT _).2 ⟨?_, projection_apply_mem hAW.symm v⟩
  rw [eq_neg_add_iff_add_eq.2 (projection_add_projection_eq_self hAW v)]
  exact hS _ (A.neg_mem (projection_apply_mem hAW v)) v hv

omit hAW in
/-- A point of {lean}`A` plus a point of {lean}`T` lies in {lean}`S`. -/
private theorem add_mem_of_mem_of_mem {a w : V} (ha : a ∈ A) (hw : w ∈ T) : a + w ∈ S :=
  hS a ha w ((hT w).1 hw).1

variable (hA : (A : Set V) ⊆ fixedPoints K V)
include hA

/-- The group acts on a point $`a + w` of {lean}`S` through its {lean}`W`-component:
$`k \cdot (a + w) = a + k \cdot w`, and $`k \cdot w` lies in {lean}`W`. -/
private theorem projection_smul {v : V} (hv : v ∈ S) (k : K) :
    A.projection W hAW (k • v) = A.projection W hAW v ∧
      W.projection A hAW.symm (k • v) = k • W.projection A hAW.symm v := by
  have hw := ((hT _).1 (T.smul_mem k (projection_mem_of_mem hAW hS hT hv))).2
  have hkv : k • v = A.projection W hAW v + k • W.projection A hAW.symm v := by
    conv_lhs => rw [← projection_add_projection_eq_self hAW v]
    rw [smul_add, mem_fixedPoints.1 (hA (projection_apply_mem hAW v)) k]
  rw [hkv]
  exact ⟨projection_apply_eq_of_mem_of_sub_mem hAW (projection_apply_mem hAW v) (by simpa using hw),
    projection_apply_eq_of_mem_of_sub_mem hAW.symm hw (by simp)⟩

end Decomposition

/-! ### The orbit space -/

section Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Module 𝕜 V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] [ContinuousConstSMul K V] {A W : Submodule 𝕜 V}
  (hAW : IsCompl A W) (hA : (A : Set V) ⊆ fixedPoints K V)
  (hS : ∀ a ∈ A, ∀ v ∈ S, a + v ∈ S) (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ v ∈ W)
include hAW hA hS hT

/-- *Splitting the fixed summand off an orbit space.* Let $`V = A \oplus W` with {lean}`A` fixed by
{lean}`K`, let $`S \subseteq V` be invariant under {lean}`K` and under translation by {lean}`A`, and
let $`T = S \cap W` be {lean}`K`-invariant. Then the orbit space of {lean}`S` is homeomorphic to
{lean}`A` times the orbit space of {lean}`T`, by $`[a + w] \mapsto (a, [w])`
({forward}`TauCeti.MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_mk_add`). -/
def orbitRelQuotientHomeomorphProdOfIsCompl :
    orbitRel.Quotient K S ≃ₜ A × orbitRel.Quotient K T where
  toFun := Quotient.lift (fun v : S ↦ (A.projectionOnto W hAW v,
      (Quotient.mk _ ⟨_, projection_mem_of_mem hAW hS hT v.property⟩ : orbitRel.Quotient K T)))
    fun _ v ⟨k, hk⟩ ↦ by
      subst hk
      obtain ⟨h₁, h₂⟩ := projection_smul hAW hS hT hA v.property k
      refine Prod.ext (Subtype.ext ?_) (Quotient.sound ⟨k, Subtype.ext ?_⟩)
      · simpa using h₁
      · exact h₂.symm
  invFun p := Quotient.lift (s := orbitRel K T) (fun w : T ↦
      (Quotient.mk _ ⟨_, add_mem_of_mem_of_mem hS hT p.1.property w.property⟩ :
        orbitRel.Quotient K S))
    (fun _ w h ↦ by
      obtain ⟨k, rfl⟩ := h
      refine Quotient.sound ⟨k, Subtype.ext ?_⟩
      simp [smul_add, mem_fixedPoints.1 (hA p.1.property) k]) p.2
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk _) (Subtype.ext (projection_add_projection_eq_self hAW v))
  right_inv := by
    rintro ⟨a, q⟩
    induction q using Quotient.inductionOn with
    | h w =>
      have hw := ((hT w).1 w.property).2
      exact Prod.ext (Subtype.ext
          (projection_apply_eq_of_mem_of_sub_mem hAW a.property (by simpa using hw)))
        (congrArg (Quotient.mk _) (Subtype.ext
          (projection_apply_eq_of_mem_of_sub_mem hAW.symm hw (by simp))))
  continuous_toFun := by
    refine continuous_quot_lift _ (Continuous.prodMk ?_ (continuous_quot_mk.comp ?_))
    · exact (LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal
    · exact ((LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    rw [(IsOpenQuotientMap.id.prodMap
      (_root_.MulAction.isOpenQuotientMap_quotientMk (Γ := K)
        (T := T))).isQuotientMap.continuous_iff]
    exact continuous_quot_mk.comp (((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

/-- The inverse homeomorphism sends $`(a, [w])` to $`[a + w]`. -/
@[simp]
theorem orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk (a : A) (w : T) (h : (a : V) + w ∈ S) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT).symm (a, Quotient.mk _ w) =
      Quotient.mk _ ⟨_, h⟩ :=
  (rfl)

/-- The homeomorphism sends $`[a + w]` to $`(a, [w])`. -/
@[simp]
theorem orbitRelQuotientHomeomorphProdOfIsCompl_mk_add (a : A) (w : T) (h : (a : V) + w ∈ S) :
    orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ ⟨_, h⟩) =
      (a, Quotient.mk _ w) := by
  rw [← orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk hAW hA hS hT a w h,
    Homeomorph.apply_symm_apply]

/-- The {lean}`A`-component of the orbit of {lean}`v` is the {lean}`A`-component of {lean}`v`. -/
@[simp]
theorem fst_orbitRelQuotientHomeomorphProdOfIsCompl_mk (v : S) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ v)).1 =
      A.projectionOnto W hAW v :=
  (rfl)

/-- The second component of the orbit of {lean}`v` is the orbit of the {lean}`W`-component of
{lean}`v`. -/
theorem snd_orbitRelQuotientHomeomorphProdOfIsCompl_mk (v : S)
    (h : W.projection A hAW.symm v ∈ T) :
    (orbitRelQuotientHomeomorphProdOfIsCompl hAW hA hS hT (Quotient.mk _ v)).2 =
      Quotient.mk _ ⟨_, h⟩ :=
  (rfl)

end Homeomorph

end MulAction

end TauCeti
