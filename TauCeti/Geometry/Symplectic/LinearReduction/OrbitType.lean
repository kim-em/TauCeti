/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.LinearReduction

import TauCeti.Geometry.Symplectic.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear reduction along orbit-type subspaces

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space with a semisimple
representation $`\pi` of a group $`H` by linear symplectic maps, and let $`W` be an $`H`-stable
subspace. Write $`V^H` for the fixed vectors, which form a symplectic subspace
({name}`TauCeti.SymplecticForm.isSymplectic_invariants_of_isSemisimpleRepresentation`). This file
studies the two subspaces

$`S = W^{\omega} \cap (W + V^H)`  and  $`S_H = W^{\omega} \cap V^H`

and their reductions. They are the pointwise model of the orbit-type pieces of the level set of a
moment map. At a point $`x` with compact stabilizer $`H`, the tangent space
$`W = \mathfrak{g} \cdot x` of the orbit is $`H`-stable and $`\ker d\mu_x = W^\omega`. The points
with stabilizer exactly $`H` form a submanifold, open in the fixed-point set of $`H`, with tangent
space $`(T_x M)^H`, and the points with stabilizer conjugate to $`H` one with tangent space
$`\mathfrak{g} \cdot x + (T_x M)^H`. In the local normal form of Bates and Lerman, the corresponding
pieces of the level $`\mu^{-1}(\mu(x))` have the tangent spaces $`S_H` and $`S` at $`x`.

The kernel of $`\omega` on these subspaces does not depend on $`V^H`:

* $`S \cap S^{\omega} = W \cap W^{\omega}`
  ({forward}`TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_inf_orthogonal`);
* $`S_H \cap S_H^{\omega} = W \cap W^{\omega} \cap V^H`
  ({forward}`TauCeti.SymplecticForm.orthogonal_inf_invariants_inf_orthogonal`).

For the level of a moment map, $`W \cap W^{\omega}` is the tangent space
$`\mathfrak{g}_{\mu(x)} \cdot x` of the orbit of the coadjoint stabilizer, so the null directions of
the form on an orbit-type piece are the same as on a regular level.

The proofs split everything along $`V = V^H \oplus (V^H)^{\omega}`. A stable subspace splits along
it as well, $`W = W^H + (W \cap (V^H)^{\omega})`
({name}`TauCeti.SymplecticForm.inf_invariants_sup_inf_orthogonal_invariants_eq`), so the fixed
vectors $`\omega`-orthogonal to $`W` are those $`\omega`-orthogonal to $`W^H`
({forward}`TauCeti.SymplecticForm.orthogonal_inf_invariants_eq`), and $`S` is the sum of
$`W \cap W^{\omega}` and $`S_H`
({forward}`TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_eq`). Inside the symplectic space
$`V^H` the subspace $`S_H` is the symplectic complement of $`W^H`, whose double complement is $`W^H`
again.

The reduced spaces of $`S` and $`S_H` are both the fixed part of the symplectic slice
$`W^{\omega} / (W \cap W^{\omega})`. The inclusion $`S_H \le S` induces a linear symplectomorphism
of reduced spaces ({forward}`TauCeti.SymplecticForm.reducedSpaceInvariantsEquiv`), and the inclusion
$`S_H \le W^{\omega}` induces an injective map of reduced spaces preserving the reduced forms whose
image is the subspace of the slice fixed by $`H`
({forward}`TauCeti.SymplecticForm.range_reducedSpaceMap_orthogonal_inf_invariants`). Hence
$`\dim (S / (S \cap S^{\omega}))` is the dimension of the fixed part of the slice
({forward}`TauCeti.SymplecticForm.finrank_reducedSpace_orthogonal_inf_sup_invariants`).

## Main results

* {forward}`TauCeti.SymplecticForm.orthogonal_inf_sup_invariants_inf_orthogonal`:
  $`S \cap S^{\omega} = W \cap W^{\omega}`.
* {forward}`TauCeti.SymplecticForm.orthogonal_inf_invariants_inf_orthogonal`:
  $`S_H \cap S_H^{\omega} = W \cap W^{\omega} \cap V^H`.
* {forward}`TauCeti.SymplecticForm.reducedSpaceInvariantsEquiv`,
  {forward}`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceInvariantsEquiv`: the reduced
  spaces of $`S_H` and $`S` are symplectomorphic through $`[u] \mapsto [u]`.
* {forward}`TauCeti.SymplecticForm.range_reducedSpaceMap_orthogonal_inf_invariants`: the reduced
  space of $`S_H` is the fixed part of the symplectic slice.

## References

* L. Bates and E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12 (the splitting of the tangent space).
* R. Sjamaar and E. Lerman, _Stratified symplectic spaces and reduction_, Ann. of Math. 134
  (1991), 375–422, Section 2 (orbit-type pieces of the zero level).
* J.-P. Ortega and T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 8.1 (the symplectic slice and orbit-type strata).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {H : Type*} [Group H] {π : Representation ℝ H V} [π.IsSemisimpleRepresentation]
  {W : Submodule ℝ V}

/-! ### The orbit-type subspaces -/

/-- *Fixed vectors orthogonal to a stable subspace.* For a semisimple representation {lean}`π`
preserving {lean}`ω` and an {lean}`H`-stable subspace {lean}`W`, a fixed vector is
{lean}`ω`-orthogonal to {lean}`W` exactly when it is {lean}`ω`-orthogonal to the fixed vectors of
{lean}`W`: $`W^{\omega} \cap V^H = (W^H)^{\omega} \cap V^H`. -/
theorem orthogonal_inf_invariants_eq (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants = ω.orthogonal (W ⊓ π.invariants) ⊓ π.invariants := by
  refine le_antisymm (inf_le_inf_right _ (ω.orthogonal_le inf_le_left))
    fun v ⟨hv, hvinv⟩ ↦ ⟨?_, hvinv⟩
  rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW, orthogonal_sup]
  exact ⟨hv, ω.orthogonal_le inf_le_right (le_orthogonal_orthogonal hvinv)⟩

/-- *The orbit-type subspace splits.* For a semisimple representation {lean}`π` preserving {lean}`ω`
and an {lean}`H`-stable subspace {lean}`W`,
$`W^{\omega} \cap (W + V^H) = (W \cap W^{\omega}) + (W^{\omega} \cap V^H)`. -/
theorem orthogonal_inf_sup_invariants_eq (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ (W ⊔ π.invariants) =
      W ⊓ ω.orthogonal W ⊔ ω.orthogonal W ⊓ π.invariants := by
  refine le_antisymm (fun v ⟨hv, hvs⟩ ↦ ?_)
    (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (inf_le_inf_left _ le_sup_right))
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hvs
  rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  -- The component `b ∈ W ∩ (V^H)^ω` is `ω`-orthogonal to `W`, since `v = a + b + u` is and `a + u`
  -- is a fixed vector.
  have hbW : b ∈ ω.orthogonal W := by
    rw [← inf_invariants_sup_inf_orthogonal_invariants_eq hπ hW, orthogonal_sup]
    refine ⟨ω.orthogonal_le inf_le_right hb.2, ?_⟩
    have hau : a + u ∈ ω.orthogonal (W ⊓ ω.orthogonal π.invariants) :=
      ω.orthogonal_le inf_le_right (le_orthogonal_orthogonal (add_mem ha.2 hu))
    have := sub_mem (ω.orthogonal_le inf_le_left hv) hau
    rwa [add_right_comm, add_sub_cancel_left] at this
  have hau : a + u ∈ ω.orthogonal W := by
    have := sub_mem hv hbW
    rwa [add_right_comm, add_sub_cancel_right] at this
  rw [show a + b + u = b + (a + u) by abel]
  exact Submodule.add_mem_sup ⟨hb.1, hbW⟩ ⟨hau, add_mem ha.2 hu⟩

variable [FiniteDimensional ℝ V]

/-- *The kernel of {lean}`ω` on the fixed orbit-type subspace.* For a semisimple representation
{lean}`π` preserving {lean}`ω` on a finite-dimensional space and an {lean}`H`-stable subspace
{lean}`W`, the kernel of {lean}`ω` on $`S_H = W^{\omega} \cap V^H` is $`W \cap W^{\omega} \cap V^H`.
-/
theorem orthogonal_inf_invariants_inf_orthogonal (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) =
      W ⊓ ω.orthogonal W ⊓ π.invariants := by
  refine le_antisymm (fun t ⟨⟨htW, htinv⟩, ht⟩ ↦ ?_)
    fun r ⟨⟨hrW, hrW'⟩, hrinv⟩ ↦ ⟨⟨hrW', hrinv⟩, mem_orthogonal_iff.2 fun y hy ↦
      mem_orthogonal_iff'.1 hy.1 r hrW⟩
  -- A fixed vector `ω`-orthogonal to `S_H = (W^H)^ω ∩ V^H` is `ω`-orthogonal to `(W^H)^ω`, since
  -- `(V^H)^ω ≤ (W^H)^ω`, so it lies in `W^H`.
  refine ⟨⟨?_, htW⟩, htinv⟩
  have htop := (isSymplectic_iff_isCompl.1
    (isSymplectic_invariants_of_isSemisimpleRepresentation hπ)).sup_eq_top
  suffices t ∈ ω.orthogonal (ω.orthogonal (W ⊓ π.invariants)) by
    rw [ω.orthogonal_orthogonal] at this
    exact this.1
  -- Splitting along `V = V^H ⊕ (V^H)^ω`, `(W^H)^ω` lies in `S_H + (V^H)^ω`, and `t` is
  -- `ω`-orthogonal to both summands.
  refine ω.orthogonal_le (fun y hy ↦ ?_)
    ((ω.orthogonal_sup _ _).ge ⟨ht, le_orthogonal_orthogonal htinv⟩)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : y ∈ _)
  have hb' : b ∈ ω.orthogonal (W ⊓ π.invariants) := ω.orthogonal_le inf_le_right hb
  refine Submodule.add_mem_sup ?_ hb
  rw [orthogonal_inf_invariants_eq hπ hW]
  refine ⟨?_, ha⟩
  have := sub_mem hy hb'
  rwa [add_sub_cancel_right] at this

omit [π.IsSemisimpleRepresentation] [FiniteDimensional ℝ V] in
/-- The radical $`W \cap W^{\omega}` of {lean}`W` is {lean}`ω`-orthogonal to the orbit-type subspace
$`S = W^{\omega} \cap (W + V^H)`, since $`S \le W^{\omega}`. -/
private theorem inf_orthogonal_le_orthogonal_orthogonal_inf_sup :
    W ⊓ ω.orthogonal W ≤ ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) :=
  fun r hr ↦ mem_orthogonal_iff.2 fun _ hy ↦ mem_orthogonal_iff'.1 hy.1 r hr.1

/-- *The kernel of {lean}`ω` on the orbit-type subspace.* For a semisimple representation {lean}`π`
preserving {lean}`ω` on a finite-dimensional space and an {lean}`H`-stable subspace {lean}`W`, the
kernel of {lean}`ω` on $`S = W^{\omega} \cap (W + V^H)` is the radical $`W \cap W^{\omega}` of
{lean}`W`, as for $`W^{\omega}` itself. -/
theorem orthogonal_inf_sup_invariants_inf_orthogonal (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ (W ⊔ π.invariants) ⊓ ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) =
      W ⊓ ω.orthogonal W := by
  refine le_antisymm (fun v ⟨hv, hv'⟩ ↦ ?_) fun r hr ↦
    ⟨⟨hr.2, Submodule.mem_sup_left hr.1⟩, inf_orthogonal_le_orthogonal_orthogonal_inf_sup hr⟩
  rw [orthogonal_inf_sup_invariants_eq hπ hW] at hv
  obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
  -- The component `t ∈ S_H` is `ω`-orthogonal to `S ≥ S_H`, so it lies in the kernel on `S_H`.
  have ht' : t ∈ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) := by
    have := sub_mem hv' (inf_orthogonal_le_orthogonal_orthogonal_inf_sup (π := π) hr)
    rw [add_sub_cancel_left] at this
    exact ω.orthogonal_le (inf_le_inf_left _ le_sup_right) this
  have ht'' := (orthogonal_inf_invariants_inf_orthogonal hπ hW).le ⟨ht, ht'⟩
  exact add_mem hr ht''.1

/-! ### The reduced spaces -/

/-- The radical of $`S_H = W^{\omega} \cap V^H` is {lean}`ω`-orthogonal to
$`S = W^{\omega} \cap (W + V^H)`. -/
private theorem orthogonal_inf_invariants_inf_orthogonal_le
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) ≤
      ω.orthogonal (ω.orthogonal W ⊓ (W ⊔ π.invariants)) := by
  rw [orthogonal_inf_invariants_inf_orthogonal hπ hW]
  exact inf_le_left.trans inf_orthogonal_le_orthogonal_orthogonal_inf_sup

/-- The radical of $`S_H = W^{\omega} \cap V^H` is {lean}`ω`-orthogonal to $`W^{\omega}`, as it lies
in {lean}`W`. This is the condition for $`[u] \mapsto [u]` to map the reduced space of $`S_H` to the
symplectic slice $`W^{\omega} / (W \cap W^{\omega})`
({name}`TauCeti.SymplecticForm.reducedSpaceMap`). -/
theorem orthogonal_inf_invariants_inf_orthogonal_le_orthogonal_orthogonal
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.orthogonal W ⊓ π.invariants ⊓ ω.orthogonal (ω.orthogonal W ⊓ π.invariants) ≤
      ω.orthogonal (ω.orthogonal W) := by
  rw [orthogonal_inf_invariants_inf_orthogonal hπ hW, ω.orthogonal_orthogonal]
  exact inf_le_left.trans inf_le_left

variable (ω π W) in
/-- *The reduced spaces of the two orbit-type subspaces agree.* For a semisimple representation
{lean}`π` preserving {lean}`ω` on a finite-dimensional space and an {lean}`H`-stable subspace
{lean}`W`, the inclusion of $`S_H = W^{\omega} \cap V^H` into $`S = W^{\omega} \cap (W + V^H)`
induces the linear isomorphism $`[u] \mapsto [u]` of their reduced spaces, a symplectomorphism
({forward}`TauCeti.SymplecticForm.isSymplectomorphism_reducedSpaceInvariantsEquiv`). -/
noncomputable def reducedSpaceInvariantsEquiv (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    ω.ReducedSpace (ω.orthogonal W ⊓ π.invariants) ≃ₗ[ℝ]
      ω.ReducedSpace (ω.orthogonal W ⊓ (W ⊔ π.invariants)) :=
  LinearEquiv.ofBijective
    (ω.reducedSpaceMap (inf_le_inf_left _ le_sup_right)
      (orthogonal_inf_invariants_inf_orthogonal_le hπ hW))
    ⟨injective_reducedSpaceMap _ _, surjective_reducedSpaceMap _ _ <|
      (orthogonal_inf_sup_invariants_eq hπ hW).le.trans
        (sup_le (le_sup_of_le_right inf_orthogonal_le_orthogonal_orthogonal_inf_sup) le_sup_left)⟩

@[simp]
theorem reducedSpaceInvariantsEquiv_mk (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v)
    (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) (u : ↥(ω.orthogonal W ⊓ π.invariants)) :
    reducedSpaceInvariantsEquiv ω π W hπ hW (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (Submodule.inclusion (inf_le_inf_left _ le_sup_right) u) :=
  reducedSpaceMap_mk _ _ u

/-- The identification $`[u] \mapsto [u]` of the reduced spaces of $`W^{\omega} \cap V^H` and
$`W^{\omega} \cap (W + V^H)` is a linear symplectomorphism. -/
theorem isSymplectomorphism_reducedSpaceInvariantsEquiv
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W) :
    IsSymplectomorphism (ω.reduction _) (ω.reduction _)
      (reducedSpaceInvariantsEquiv ω π W hπ hW) :=
  isSymplectomorphism_iff.2 fun a b ↦ reduction_reducedSpaceMap _ _ a b

/-- *The reduced space of $`S_H` is the fixed part of the symplectic slice.* For a semisimple
representation {lean}`π` preserving {lean}`ω` on a finite-dimensional space, an {lean}`H`-stable
subspace {lean}`W`, and the representation {lean}`πV` induced on the symplectic slice
$`W^{\omega} / (W \cap W^{\omega})` by $`[u] \mapsto [\pi h u]`, the map $`[u] \mapsto [u]` from the
reduced space of $`S_H = W^{\omega} \cap V^H` to the slice, which is injective and preserves the
reduced forms, has image the vectors of the slice fixed by {lean}`πV`. -/
theorem range_reducedSpaceMap_orthogonal_inf_invariants
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W)
    {πV : Representation ℝ H (ω.ReducedSpace (ω.orthogonal W))}
    (hπV : ∀ h (u u' : ω.orthogonal W), (u' : V) = π h u →
      πV h (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    LinearMap.range (ω.reducedSpaceMap inf_le_left
        (orthogonal_inf_invariants_inf_orthogonal_le_orthogonal_orthogonal hπ hW)) =
      πV.invariants := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨a, rfl⟩ h
    induction a using Submodule.Quotient.induction_on with | H u => ?_
    rw [reducedSpaceMap_mk]
    exact hπV h _ _ ((Representation.mem_invariants π _).1 u.property.2 h).symm
  · -- An equivariant lift of the slice sends fixed vectors of `πV` to fixed vectors of `π`.
    obtain ⟨s, hs, hsπ⟩ := exists_equivariant_lift_reducedSpace hπ
      (fun h _ hu ↦ apply_mem_orthogonal hπ hW h hu) hπV
    have hsv : (s v : V) ∈ ω.orthogonal W ⊓ π.invariants := ⟨(s v).property, fun h ↦ by
      rw [← hsπ, (Representation.mem_invariants πV v).1 hv h]⟩
    refine ⟨Submodule.Quotient.mk ⟨s v, hsv⟩, ?_⟩
    rw [reducedSpaceMap_mk]
    exact (congrArg Submodule.Quotient.mk (Subtype.ext rfl)).trans (hs v)

/-- *The dimension of the reduced orbit-type subspace.* For a semisimple representation {lean}`π`
preserving {lean}`ω` on a finite-dimensional space and an {lean}`H`-stable subspace {lean}`W`, the
reduced space of $`S = W^{\omega} \cap (W + V^H)` has the dimension of the fixed part of the
symplectic slice $`W^{\omega} / (W \cap W^{\omega})`, for the representation {lean}`πV` induced by
$`[u] \mapsto [\pi h u]`. -/
theorem finrank_reducedSpace_orthogonal_inf_sup_invariants
    (hπ : ∀ h u v, ω (π h u) (π h v) = ω u v) (hW : ∀ h, ∀ w ∈ W, π h w ∈ W)
    {πV : Representation ℝ H (ω.ReducedSpace (ω.orthogonal W))}
    (hπV : ∀ h (u u' : ω.orthogonal W), (u' : V) = π h u →
      πV h (Submodule.Quotient.mk u) = Submodule.Quotient.mk u') :
    Module.finrank ℝ (ω.ReducedSpace (ω.orthogonal W ⊓ (W ⊔ π.invariants))) =
      Module.finrank ℝ πV.invariants := by
  rw [← (reducedSpaceInvariantsEquiv ω π W hπ hW).finrank_eq,
    ← range_reducedSpaceMap_orthogonal_inf_invariants hπ hW hπV,
    LinearMap.finrank_range_of_inj (injective_reducedSpaceMap _ _)]

end TauCeti.SymplecticForm
