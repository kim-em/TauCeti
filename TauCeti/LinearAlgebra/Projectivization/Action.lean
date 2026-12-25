/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear group actions on projective space

For a group $`G` acting $`K`-linearly on a module $`V` over a division ring $`K`, an element sending
a nonzero vector $`x` to a scalar multiple of a nonzero vector $`y` sends $`[x]` to $`[y]`
({forward}`TauCeti.Projectivization.smul_mk_eq_mk_of_smul_eq_smul`, and
{forward}`TauCeti.Projectivization.smul_eq_of_smul_rep_eq_smul` for the chosen representatives of
two points).

Over a field, an element of a group acting linearly on a vector space fixes every projective point
iff its linear action is scalar
({forward}`TauCeti.Projectivization.forall_smul_eq_iff_exists_smul`). This criterion identifies the
kernel of projective actions of matrix subgroups without any finite-dimensionality assumption.

The argument generalizes the scalarity step in Mathlib's {name}`Projectivization.SL_mulAction_ker`,
using {name}`LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`.

Moving a line by a group element and then by a semilinear equivalence $`f` is moving it by the
composite of the linear action of that element with $`f`
({forward}`LinearEquiv.mapProjectivization_smul`), and likewise for the map induced by an injective
semilinear map ({forward}`Projectivization.map_smul_eq_map_comp`).
-/

public section

open scoped LinearAlgebra.Projectivization

open Projectivization

namespace LinearEquiv

variable {G K L V W : Type*} [Group G] [DivisionRing K] [DivisionRing L] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module L W] [DistribMulAction G V] [SMulCommClass G K V]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Moving a line by {lean}`g` and then by a semilinear equivalence {lean}`f` is moving it by the
composite of the linear action of {lean}`g` with {lean}`f`. -/
theorem mapProjectivization_smul (f : V ≃ₛₗ[σ] W) (g : G) (x : ℙ K V) :
    mapProjectivization f (g • x) =
      mapProjectivization ((DistribMulAction.toLinearEquiv K V g).trans f) x := by
  induction x using ind with | h v hv => simp [smul_mk]

end LinearEquiv

namespace Projectivization

variable {G K L V W : Type*} [Group G] [DivisionRing K] [DivisionRing L] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module L W] [DistribMulAction G V] [SMulCommClass G K V]
  {σ : K →+* L}

/-- Moving a line by {lean}`g` and then mapping it by an injective semilinear map {lean}`f` is
mapping it by the composite of the linear action of {lean}`g` with {lean}`f`. -/
theorem map_smul_eq_map_comp (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (g : G) (x : ℙ K V) :
    map f hf (g • x) = map (f.comp (DistribMulAction.toLinearEquiv K V g).toLinearMap)
      (hf.comp (DistribMulAction.toLinearEquiv K V g).injective) x := by
  induction x using ind with | h v hv => simp [smul_mk, map_mk]

end Projectivization

namespace TauCeti.Projectivization

/-- A linear group element sending {lean}`x` to a scalar multiple of {lean}`y` sends the projective
point of {lean}`x` to that of {lean}`y`. Because {lean}`g` is invertible and $`x \ne 0`,
$`g \cdot x = c \cdot y` already forces $`c \ne 0`. -/
theorem smul_mk_eq_mk_of_smul_eq_smul {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [DistribMulAction G V] [SMulCommClass G K V] {g : G}
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) {c : K} (h : g • x = c • y) :
    g • mk K x hx = mk K y hy := by
  rw [smul_mk, mk_eq_mk_iff']
  exact ⟨c, h.symm⟩

/-- A linear group element sending the chosen representative of a point {lean}`p` to a scalar
multiple of the chosen representative of a point {lean}`q` sends {lean}`p` to {lean}`q`. -/
theorem smul_eq_of_smul_rep_eq_smul {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [DistribMulAction G V] [SMulCommClass G K V] {g : G}
    {p q : ℙ K V} {c : K} (h : g • p.rep = c • q.rep) : g • p = q := by
  rw [← p.mk_rep, ← q.mk_rep]
  exact smul_mk_eq_mk_of_smul_eq_smul _ _ h

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [DistribMulAction G V] [SMulCommClass G K V]

/-- A linear group element fixes every line if and only if it acts by a single scalar on the
whole vector space. The statement also allows the zero vector space. -/
theorem forall_smul_eq_iff_exists_smul (g : G) :
    (∀ p : ℙ K V, g • p = p) ↔ ∃ c : K, ∀ v : V, g • v = c • v := by
  constructor
  · intro hg
    let f : V →ₗ[K] V := DistribMulAction.toModuleEnd K V g
    obtain ⟨c, hc⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v ↦ by
      by_cases hv : v = 0
      · simp [hv, linearIndependent_fin2]
      · simpa [LinearIndependent.pair_iff' hv, mk_eq_mk_iff'] using! hg (mk K v hv)
    exact ⟨c, fun v ↦ by simpa [f] using DFunLike.congr_fun hc v⟩
  · rintro ⟨c, hc⟩ p
    induction p using Projectivization.ind with | _ v hv =>
    rw [smul_mk, mk_eq_mk_iff']
    exact ⟨c, (hc v).symm⟩

end TauCeti.Projectivization
