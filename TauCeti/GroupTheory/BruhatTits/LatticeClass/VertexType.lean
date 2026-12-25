/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.KrullDimension.PID
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# The type of a lattice class

Let $`O` be a Noetherian domain of dimension at most one with fraction field $`K`, and let $`V` be a
finite-dimensional $`K`-vector space of dimension $`n`. The index
$`\operatorname{idx}(L_0, L) \in \mathbb{Z}` of two full lattices ({name}`Submodule.lengthIndex`)
changes by $`v(a) \cdot n` when $`L` is replaced by a homothetic multiple $`a L`, so its residue
modulo $`n` is a function of the class of $`L`. This is the *type*
{forward_lean}`TauCeti.LatticeClass.type L₀` of a lattice class relative to a reference full lattice
$`L_0`. In a basis of $`L_0`, the class of the lattice spanned by the columns of a matrix $`g` has
type $`v(\det g) \bmod n`
({forward}`TauCeti.LatticeClass.type_smul_mk_self`).

A linear automorphism $`g` of $`V` shifts all types by $`v(\det g)`, the valuation of its
determinant ({forward}`TauCeti.LatticeClass.type_smul`), so the special linear group preserves
types. When $`O` is a discrete valuation ring, two adjacent classes in the graph of lattice classes
have different types ({forward}`TauCeti.LatticeClass.type_ne_of_adj`): representatives with
$`\mathfrak{m} L \subsetneq M \subsetneq L` have
$`0 < \operatorname{idx}(L, M) < \operatorname{idx}(L, \mathfrak{m}(L)) = n`. Consequently an
automorphism whose determinant has valuation divisible by $`n`, for instance an element of
$`\operatorname{SL}(V)`, moves no class to a neighbour; in particular it inverts no edge
({forward}`TauCeti.LatticeClass.not_adj_smul_of_det_eq_one`). Over a discrete valuation ring
$`\operatorname{GL}(V)` acts transitively on lattice classes, and the orbits of the special linear
group are exactly the classes of a given type
({forward}`TauCeti.LatticeClass.exists_det_eq_one_smul_eq_iff`).

For $`V = K^2` this is the bipartition of the tree of $`\operatorname{SL}_2(K)`: types are $`0` or
$`1`, $`\operatorname{SL}_2(K)` preserves them and acts without inversion with two orbits on
vertices, while the matrix $`\begin{pmatrix} 0 & 1 \\ \varpi & 0 \end{pmatrix}`, whose determinant
has valuation $`1`, exchanges the two types.

## Main definitions

* {forward_lean}`TauCeti.LatticeClass.type L₀`: the type of a lattice class relative to a full
  lattice $`L_0`, with values in {name}`ZMod` $`(\operatorname{finrank}(K, V))`, with
  {name}`Module.finrank` of $`K` and $`V`.

## Main results

* {forward}`TauCeti.LatticeClass.type_mk`: the type of the class of $`L` is
  $`\operatorname{idx}(L_0, L)` modulo $`\dim V`.
* {forward}`TauCeti.LatticeClass.type_mk_add_type`: changing the reference lattice shifts types by a
  constant.
* {forward}`TauCeti.LatticeClass.type_smul`: a linear automorphism $`g` shifts types by
  $`v(\det g)`.
* {forward}`TauCeti.LatticeClass.type_smul_mk_self`: the class of $`g L_0` has type $`v(\det g)`.
* {forward}`TauCeti.LatticeClass.type_ne_of_adj`: adjacent classes have different types.
* {forward}`TauCeti.LatticeClass.not_adj_smul_of_det_eq_one`: an automorphism of determinant one
  moves no class to an adjacent class, so it acts without inversion.
* {forward}`TauCeti.LatticeClass.exists_det_eq_one_smul_eq_iff`: two classes lie in one orbit of the
  special linear group exactly when they have the same type.
* {forward}`TauCeti.LatticeClass.type_toLin'_smul`,
  {forward}`TauCeti.LatticeClass.not_adj_toLin'_smul`: the same statements for the action of
  $`\operatorname{SL}_{\iota}(K)` on $`\iota \to K`.

## References

* J.-P. Serre, _Trees_, Springer (1980), Chapter II, §1.2–1.3.
* P. Garrett, _Buildings and Classical Groups_, Chapman & Hall (1997), §19.1–19.3.
-/

public section

open Module Submodule
open scoped Pointwise
open IsLocalRing (maximalIdeal)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V]

section VertexType

variable [IsDomain O] [IsFractionRing O K] [IsNoetherianRing O] [Ring.KrullDimLE 1 O]

/-- *The type of a lattice class* relative to a full lattice {lean}`L₀`: the index
$`\operatorname{idx}(L_0, L)` of a representative $`L` ({name}`Submodule.lengthIndex`), modulo the
dimension of {lean}`V`. It does not depend on the representative, since
$`\operatorname{idx}(L, a(L)) = v(a) \cdot \dim V` for $`a \in K^x`. -/
noncomputable def type (L₀ : fullLattices O K V) : LatticeClass O K V → ZMod (finrank K V) :=
  lift (fun L => (lengthIndex (L₀ : Submodule O V) L : ZMod (finrank K V))) fun a L => by
    rw [SubMulAction.val_smul, ← lengthIndex_add_lengthIndex K _ (L : Submodule O V),
      lengthIndex_smul_right_self K, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, add_zero]

/-- The type of the class of {lean}`L` relative to {lean}`L₀` is the index
$`\operatorname{idx}(L_0, L)` modulo $`\dim V`. -/
@[simp]
theorem type_mk (L₀ L : fullLattices O K V) :
    type L₀ (mk L) = (lengthIndex (L₀ : Submodule O V) L : ZMod (finrank K V)) :=
  lift_mk _ _ _

/-- The reference lattice has type $`0`. -/
theorem type_mk_self (L₀ : fullLattices O K V) : type L₀ (mk L₀) = 0 := by
  simp

/-- *Change of reference lattice.* Types relative to {lean}`L₁` are types relative to {lean}`L₀`
shifted by the type of the class of {lean}`L₁`. -/
theorem type_mk_add_type (L₀ L₁ : fullLattices O K V) (x : LatticeClass O K V) :
    type L₀ (mk L₁) + type L₁ x = type L₀ x := by
  induction x using ind with | h L => ?_
  simp only [type_mk, ← Int.cast_add, lengthIndex_add_lengthIndex K]

/-- *A linear automorphism shifts types by the valuation of its determinant*: {lean}`g` moves a
class of type $`t` to a class of type $`t + v(\det g)`, with $`v` = {name}`WithZero.log` ∘
{name}`Ring.ordFrac` $`O`. -/
@[simp]
theorem type_smul (L₀ : fullLattices O K V) (g : V ≃ₗ[K] V) (x : LatticeClass O K V) :
    type L₀ (g • x) = type L₀ x +
      ((WithZero.log (Ring.ordFrac O (LinearMap.det (g : V →ₗ[K] V))) : ℤ) :
        ZMod (finrank K V)) := by
  induction x using ind with | h L => ?_
  rw [smul_mk, type_mk, type_mk, fullLattices.val_linearEquiv_smul_eq_map,
    ← lengthIndex_add_lengthIndex K _ (L : Submodule O V),
    lengthIndex_map_right_self_eq_log_ordFrac_det K (L : Submodule O V) g.isUnit_det'.ne_zero,
    Int.cast_add]

/-- *The determinant description of the type*: the class of the translate $`g L_0` of the reference
lattice has type $`v(\det g)`. In a basis of {lean}`L₀`, $`g L_0` is the lattice spanned by the
columns of the matrix of {lean}`g`. -/
theorem type_smul_mk_self (L₀ : fullLattices O K V) (g : V ≃ₗ[K] V) :
    type L₀ (g • mk L₀) =
      ((WithZero.log (Ring.ordFrac O (LinearMap.det (g : V →ₗ[K] V))) : ℤ) :
        ZMod (finrank K V)) := by
  rw [type_smul, type_mk_self, zero_add]

/-- A linear automorphism preserves types exactly when the valuation of its determinant is
divisible by the dimension. -/
theorem type_smul_eq_iff (L₀ : fullLattices O K V) (g : V ≃ₗ[K] V) (x : LatticeClass O K V) :
    type L₀ (g • x) = type L₀ x ↔
      ((WithZero.log (Ring.ordFrac O (LinearMap.det (g : V →ₗ[K] V))) : ℤ) :
        ZMod (finrank K V)) = 0 := by
  rw [type_smul, add_eq_left]

/-- *The special linear group preserves types.* -/
theorem type_smul_of_det_eq_one (L₀ : fullLattices O K V) {g : V ≃ₗ[K] V}
    (hg : LinearMap.det (g : V →ₗ[K] V) = 1) (x : LatticeClass O K V) :
    type L₀ (g • x) = type L₀ x := by
  rw [type_smul_eq_iff, hg, map_one, WithZero.log_one, Int.cast_zero]

/-- *$`\operatorname{SL}_{\iota}(K)` preserves types* of lattice classes in $`\iota \to K`. -/
theorem type_toLin'_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (L₀ : fullLattices O K (ι → K))
    (g : Matrix.SpecialLinearGroup ι K) (x : LatticeClass O K (ι → K)) :
    type L₀ (Matrix.SpecialLinearGroup.toLin' g • x) = type L₀ x :=
  type_smul_of_det_eq_one L₀ (by
    rw [Matrix.SpecialLinearGroup.toLin'_to_linearMap, Matrix.det_mulVecLin, g.det_coe]) x

end VertexType

section Graph

variable [IsDomain O] [IsFractionRing O K] [IsDiscreteValuationRing O]

/-- *Adjacent classes have different types.* If $`\mathfrak{m} L \subsetneq M \subsetneq L`, then
$`0 < \operatorname{idx}(L, M) < \operatorname{idx}(L, \mathfrak{m}(L)) = \dim V`, so the types of
$`[L]` and $`[M]` differ. -/
theorem type_ne_of_adj (L₀ : fullLattices O K V) {x y : LatticeClass O K V}
    (h : (graph O K V).Adj x y) : type L₀ x ≠ type L₀ y := by
  obtain ⟨L, M, rfl, rfl, h₁, h₂⟩ := graph_adj_iff.1 h
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
  rw [h𝔪] at h₁
  -- `idx(L, M) + idx(M, ϖ L) = idx(L, ϖ L) = dim V`, with both summands positive.
  have hsum := lengthIndex_add_lengthIndex K (L : Submodule O V) M (π • (L : Submodule O V))
  rw [lengthIndex_smul_right_self K, hπ, Ring.ordFrac_irreducible hϖ, WithZero.log_exp,
    one_mul] at hsum
  have hLM := lengthIndex_pos_of_lt K (IsLattice.fg K (L : Submodule O V)) h₂
  have hMπ := lengthIndex_pos_of_lt K (IsLattice.fg K (M : Submodule O V)) h₁
  rw [← type_mk_add_type L₀ L (mk M), left_ne_add, type_mk, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hdvd => (Int.le_of_dvd hLM hdvd).not_gt (by omega)

/-- *An automorphism whose determinant has valuation divisible by $`\dim V` moves no class to an
adjacent class.* In particular it acts on the graph of lattice classes without inversion: it
swaps the ends of no edge. -/
theorem not_adj_smul {g : V ≃ₗ[K] V}
    (hg : ((WithZero.log (Ring.ordFrac O (LinearMap.det (g : V →ₗ[K] V))) : ℤ) :
      ZMod (finrank K V)) = 0) (x : LatticeClass O K V) : ¬(graph O K V).Adj x (g • x) := by
  induction x using ind with | h L => ?_
  exact fun h => type_ne_of_adj L h ((type_smul_eq_iff L g (mk L)).2 hg).symm

/-- *The special linear group acts without inversion*: an automorphism of determinant one moves
no lattice class to an adjacent class. -/
theorem not_adj_smul_of_det_eq_one {g : V ≃ₗ[K] V} (hg : LinearMap.det (g : V →ₗ[K] V) = 1)
    (x : LatticeClass O K V) : ¬(graph O K V).Adj x (g • x) :=
  not_adj_smul (by rw [hg, map_one, WithZero.log_one, Int.cast_zero]) x

/-- *$`\operatorname{SL}_{\iota}(K)` acts without inversion* on the graph of lattice classes in
$`\iota \to K`. -/
theorem not_adj_toLin'_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι K) (x : LatticeClass O K (ι → K)) :
    ¬(graph O K (ι → K)).Adj x (Matrix.SpecialLinearGroup.toLin' g • x) := by
  induction x using ind with | h L => ?_
  exact fun h => type_ne_of_adj L h (type_toLin'_smul L g (mk L)).symm

/-- *The orbits of the special linear group are the types.* Two lattice classes are moved to one
another by an automorphism of determinant one exactly when they have the same type. For $`V = K^2`,
$`\operatorname{SL}_2(K)` has two orbits on the vertices of the tree. -/
theorem exists_det_eq_one_smul_eq_iff (L₀ : fullLattices O K V) {x y : LatticeClass O K V} :
    (∃ g : V ≃ₗ[K] V, LinearMap.det (g : V →ₗ[K] V) = 1 ∧ g • x = y) ↔
      type L₀ x = type L₀ y := by
  refine ⟨fun ⟨g, hg, hgx⟩ => hgx ▸ (type_smul_of_det_eq_one L₀ hg x).symm, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (V ≃ₗ[K] V) x y
  obtain ⟨a, u, hu⟩ := LinearEquiv.exists_det_smulOfUnit_mul_eq_algebraMap
    ((type_smul_eq_iff L₀ g x).1 h.symm)
  induction x using ind with | h L => ?_
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨g, LinearMap.det_eq_one_of_subsingleton _, rfl⟩
  -- Correct the determinant `u` of `a g` by an automorphism `s` with `s L = L` and `det s = u⁻¹`.
  have := Submodule.IsLattice.free K (L : Submodule O V)
  have := Submodule.IsLattice.finite K (L : Submodule O V)
  have := Submodule.IsFullLattice.finiteDimensional K (L : Submodule O V)
  have : Nonempty (Fin (finrank K V)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  obtain ⟨s, hs, hsdet⟩ := (Module.finBasisOfFinrankEq O (L : Submodule O V)
    (Submodule.IsFullLattice.finrank_eq K _)).exists_mem_stabilizer_det_eq (K := K) u⁻¹
  have hsL : s • mk L = mk L := by
    rw [smul_mk]
    refine congrArg mk (Subtype.ext (SetLike.coe_injective ?_))
    rw [fullLattices.val_linearEquiv_smul, Submodule.coe_pointwise_smul]
    exact MulAction.mem_stabilizer_iff.1 hs
  refine ⟨LinearEquiv.smulOfUnit a * g * s, ?_, ?_⟩
  · rw [LinearEquiv.coe_toLinearMap_mul, map_mul, hu, hsdet, ← map_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, map_one]
  · rw [mul_smul, hsL, mul_smul, smulOfUnit_smul]

end Graph

end TauCeti.LatticeClass
