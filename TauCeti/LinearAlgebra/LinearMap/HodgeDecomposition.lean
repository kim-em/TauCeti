/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.GroupInverse
import TauCeti.LinearAlgebra.Submodule.Compl
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Hodge decomposition of a complex with a Laplacian

Let $`M_1 --P-\to M_2 --Q-\to M_3` be linear maps, with maps $`P' : M_2 \to M_1` and
$`Q' : M_3 \to M_2` going back, and let $`\Delta = P P' + Q' Q` be the Laplacian at $`M_2`. This
file isolates the linear algebra behind the Hodge theory of an elliptic complex, where $`P'` and
$`Q'` are formal adjoints of $`P` and $`Q`: the analytic input is that every element of $`M_2` is
$`\Delta w + h` for some $`w` and some harmonic $`h \in \ker P' \sqcap \ker Q`, that the range of
$`P` meets $`\ker P'` trivially and that the range of $`Q'` meets $`\ker Q` trivially.

From the first assumption alone, expanding $`\Delta(w) = P(P'(w)) + Q'(Q(w))` gives the Hodge
splitting $`M_2 = \operatorname{range} P + (\ker P' \sqcap \ker Q) + \operatorname{range} Q'`
({forward}`LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`). When moreover
$`Q \circ P = 0`, the summand $`Q'(Q(w))` of an element killed by $`Q` lies in
$`\operatorname{range} Q' \sqcap \ker Q`, so it vanishes:
$`\ker Q = \operatorname{range} P \sqcup (\ker P' \sqcap \ker Q)`
({forward}`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`), and inside $`\ker Q` this sum is
direct ({forward}`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`). Hence the
cohomology $`\ker Q / \operatorname{range} P` is isomorphic to the space of harmonic elements
({forward}`LinearMap.kerQuotientRangeEquivOfCodisjoint`).

If the range and the kernel of $`\Delta` are complementary, its group inverse $`G = \Delta^{\#}`
({name}`LinearMap.groupInverse`) chooses primitives. Write $`\Pi` for the projection onto
$`\ker \Delta` along $`\operatorname{range} \Delta`. When $`Q \circ P = 0`, the range of $`Q'` meets
$`\ker Q` trivially and $`\ker \Delta \le \ker Q`, every $`x \in \ker Q` satisfies
$`P(P'(G(x))) = x - \Pi(x)`
({forward}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`). If moreover the range of
$`P` meets $`\ker P'` trivially and $`\ker \Delta \le \ker P'`, then $`\Pi` vanishes on the range of
$`P`, so $`P'(G(x))` is a primitive of every $`x` in the range of $`P`
({forward}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`); when also the range of
$`P'` meets $`\ker P` trivially, it is the only primitive in the range of $`P'`
({forward}`LinearMap.apply_groupInverse_comp_add_comp_apply_of_mem_range`).

## Main results

* {forward}`LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`: the Hodge splitting.
* {forward}`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`: closed elements are exact up to
  harmonic ones.
* {forward}`LinearMap.kerQuotientRangeEquivOfCodisjoint`: the cohomology
  $`\ker Q / \operatorname{range} P` is isomorphic to the space of harmonic elements, with
  {forward}`LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply` and
  {forward}`LinearMap.sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range`.
* {forward}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`,
  {forward}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`,
  {forward}`LinearMap.apply_groupInverse_comp_add_comp_apply_of_mem_range`: the primitives chosen by
  the group inverse of the Laplacian.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94, §6.10
  (the Green operator).
-/

public section

namespace LinearMap

variable {R M₁ M₂ M₃ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] {P : M₁ →ₗ[R] M₂} {P' : M₂ →ₗ[R] M₁}
  {Q : M₂ →ₗ[R] M₃} {Q' : M₃ →ₗ[R] M₂}

/-- *The Hodge splitting.* If every element of {lean}`M₂` is $`(P P' + Q' Q)(w) + h` with
$`h \in \ker P' \sqcap \ker Q`, then {lean}`M₂ = range P + (ker P' ⊓ ker Q) + range Q'`. -/
theorem range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q)) :
    range P ⊔ (ker P' ⊓ ker Q) ⊔ range Q' = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- Write `f = Δ w + h` with `h` harmonic and expand `Δ w = P (P' w) + Q' (Q w)`.
  obtain ⟨_, ⟨w, rfl⟩, h, hh, rfl⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  rw [LinearMap.add_apply, add_right_comm]
  exact add_mem (Submodule.mem_sup_left (Submodule.add_mem_sup ⟨_, rfl⟩ hh))
    (Submodule.mem_sup_right ⟨_, rfl⟩)

/-- *Closed elements are exact up to harmonic ones.* If every element of {lean}`M₂` is
$`(P P' + Q' Q)(w) + h` with $`h \in \ker P' \sqcap \ker Q`, the range of {lean}`Q'` meets
{lean}`ker Q` trivially and $`Q \circ P = 0`, then {lean}`ker Q = range P ⊔ (ker P' ⊓ ker Q)`. -/
theorem ker_eq_range_sup_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    ker Q = range P ⊔ (ker P' ⊓ ker Q) := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (range_le_ker_iff.2 hQP) inf_le_right)
  obtain ⟨_, ⟨w, rfl⟩, h, hh, hwh⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  -- `Q' (Q w) = f - P (P' w) - h` lies in the range of `Q'` and in `ker Q`, so it vanishes.
  have hQw : Q' (Q w) = 0 := by
    refine Submodule.disjoint_def.1 hQ _ ⟨_, rfl⟩ ?_
    have hQPw : Q (P (P' w)) = 0 := by simpa using LinearMap.congr_fun hQP (P' w)
    have hf' : Q f = 0 := mem_ker.1 hf
    rw [← hwh] at hf'
    simpa [mem_ker, hQPw, mem_ker.1 (Submodule.mem_inf.1 hh).2] using hf'
  rw [← hwh, LinearMap.add_apply, comp_apply, comp_apply, hQw, add_zero]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ hh

/-- Under the hypotheses of {name}`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`, if
moreover the range of {lean}`P` meets {lean}`ker P'` trivially, then inside {lean}`ker Q` the range
of {lean}`P` and the harmonic elements {lean}`ker P' ⊓ ker Q` are complementary. -/
theorem isCompl_comap_range_comap_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    IsCompl ((range P).comap (ker Q).subtype) ((ker P' ⊓ ker Q).comap (ker Q).subtype) := by
  refine Submodule.isCompl_comap_subtype_iff.2
    ⟨hP.mono inf_le_right (inf_le_right.trans inf_le_left), ?_⟩
  rw [inf_eq_right.2 (range_le_ker_iff.2 hQP), inf_eq_right.2 inf_le_right]
  exact (ker_eq_range_sup_ker_inf_ker_of_codisjoint hΔ hQ hQP).le

/-- *The cohomology is represented by harmonic elements.* Under the hypotheses of
{name}`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`, the cohomology
$`\ker Q / \operatorname{range} P` is isomorphic to the space {lean}`ker P' ⊓ ker Q` of harmonic
elements. The inverse sends a harmonic element to its class
({forward}`LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply`). -/
noncomputable def kerQuotientRangeEquivOfCodisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    (ker Q ⧸ (range P).comap (ker Q).subtype) ≃ₗ[R] ↥(ker P' ⊓ ker Q) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_comap_range_comap_ker_inf_ker_of_codisjoint hΔ hP hQ hQP)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism {name}`LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of a
harmonic element to itself: its inverse sends $`h \in \ker P' \sqcap \ker Q` to the class of
{lean}`h` in $`\ker Q / \operatorname{range} P`. -/
@[simp]
theorem kerQuotientRangeEquivOfCodisjoint_symm_apply
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (h : ↥(ker P' ⊓ ker Q)) :
    (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquivOfCodisjoint, LinearEquiv.symm_trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- *The harmonic representative of a cohomology class.* The isomorphism
{name}`LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of $`f \in \ker Q` to a harmonic
element differing from {lean}`f` by an element of the range of {lean}`P`. -/
theorem sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (f : ker Q) :
    (f : M₂) - (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP (Submodule.Quotient.mk f) : M₂) ∈
      range P := by
  have h := (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm_apply_apply
    (Submodule.Quotient.mk f)
  rw [kerQuotientRangeEquivOfCodisjoint_symm_apply, eq_comm, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at h
  exact h

/-! ### The group inverse of the Laplacian -/

/-- *The group inverse of the Laplacian of a complex chooses primitives.* Let the range and the
kernel of the Laplacian $`\Delta = P P' + Q' Q` be complementary, and let $`Q \circ P = 0`. If the
range of {lean}`Q'` meets the kernel of {lean}`Q` trivially and the kernel of $`\Delta` is killed by
{lean}`Q`, then every {lean}`x` with {lean}`Q x = 0` satisfies
$`P(P'(\Delta^{\#}(x))) = x - \Pi(x)`, for the group inverse $`\Delta^{\#}`
({name}`LinearMap.groupInverse`) and the projection $`\Pi` onto $`\ker \Delta` along
$`\operatorname{range} \Delta`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_ker
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hQ' : Disjoint (range Q') (ker Q)) (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker Q) {x : M₂}
    (hx : x ∈ ker Q) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x)) =
      x - (ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection (range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm x := by
  set y := (P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x
  have hy := apply_groupInverse_apply h x
  rw [LinearMap.add_apply, comp_apply, comp_apply] at hy
  -- `Q' (Q y) = x - Π x - P (P' y)` is killed by `Q`, so it vanishes.
  have hQy : Q' (Q y) = 0 := by
    refine Submodule.disjoint_def.1 hQ' _ (mem_range_self Q' _) ?_
    rw [eq_sub_of_add_eq' hy, mem_ker, map_sub, map_sub, mem_ker.1 hx,
      mem_ker.1 (hker (Submodule.projection_apply_mem h.symm x)), ← comp_apply Q P, hQP,
      LinearMap.zero_apply, sub_self, sub_zero]
  rw [← hy, hQy, add_zero]

/-- *The group inverse of the Laplacian chooses primitives of exact elements.* Under the hypotheses
of {name}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`, if moreover the range of
{lean}`P` meets the kernel of {lean}`P'` trivially and the kernel of $`\Delta = P P' + Q' Q` is
killed by {lean}`P'`, then every {lean}`x` in the range of {lean}`P` satisfies
$`P(P'(\Delta^{\#}(x))) = x`: $`P'(\Delta^{\#}(x))` is a primitive of {lean}`x`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_range
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hP : Disjoint (range P) (ker P')) (hQ' : Disjoint (range Q') (ker Q))
    (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker P' ⊓ ker Q) {x : M₂} (hx : x ∈ range P) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x)) = x := by
  obtain ⟨u, rfl⟩ := hx
  have hprim := apply_apply_groupInverse_comp_add_comp_of_mem_ker h hQP hQ'
    (hker.trans inf_le_right) (range_le_ker_iff.2 hQP (mem_range_self P u))
  -- The harmonic part `Π (P u) = P (u - P' (Δ^# (P u)))` lies in the range of `P` and is killed by
  -- `P'`, so it vanishes.
  have hharm :
      (ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection (range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm (P u) = 0 := by
    refine Submodule.disjoint_def.1 hP _ ⟨u - P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h (P u)), ?_⟩
      (hker (Submodule.projection_apply_mem h.symm (P u))).1
    rw [map_sub, hprim, sub_sub_cancel]
  rw [hprim, hharm, sub_zero]

/-- *Uniqueness of the primitive.* Under the hypotheses of
{name}`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`, if moreover the range of
{lean}`P'` meets the kernel of {lean}`P` trivially, then $`P'(\Delta^{\#}(P(u)))` is the only
primitive of {lean}`P u` in the range of {lean}`P'`: every {lean}`u` in the range of {lean}`P'`
satisfies $`P'(\Delta^{\#}(P(u))) = u`. -/
theorem apply_groupInverse_comp_add_comp_apply_of_mem_range
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hP : Disjoint (range P) (ker P')) (hP' : Disjoint (range P') (ker P))
    (hQ' : Disjoint (range Q') (ker Q)) (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker P' ⊓ ker Q) {u : M₁}
    (hu : u ∈ range P') :
    P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h (P u)) = u := by
  have hprim := apply_apply_groupInverse_comp_add_comp_of_mem_range h hQP hP hQ' hker
    (mem_range_self P u)
  -- The difference of the two primitives lies in the range of `P'` and is killed by `P`.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 hP' _ (sub_mem (mem_range_self P' _) hu) ?_
  rw [mem_ker, map_sub, hprim, sub_self]

end LinearMap
