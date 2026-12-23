/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Acyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Chain homotopies from cone carriers

Let $`K` and $`L` be simplicial complexes with linearly ordered vertices, and let $`\varphi` and
$`\psi` be chain maps between their ordered chain complexes, given degreewise by linear maps of
ordered chains, which agree after augmentation. A _cone carrier_ for $`\varphi` and $`\psi` assigns
to every face $`\sigma` of $`K` a vertex $`v \sigma` of $`L` and a collection $`P \sigma` of faces
of $`L` such that

* every face in $`P \sigma` lies in the closed cone at $`v \sigma`: its vertices are at most
  $`v \sigma`, and adjoining $`v \sigma` to it gives a face of $`L`;
* $`P \sigma` is closed under adjoining $`v \sigma`;
* $`P` is monotone: $`P \tau \subseteq P \sigma` whenever $`\tau \le \sigma`;
* $`\varphi \sigma` and $`\psi \sigma` are supported on $`P \sigma`.

The chain complex of $`P \sigma` is then acyclic, being a cone, and the classical acyclic carrier
theorem says that $`\varphi` and $`\psi` are chain homotopic. Here the homotopy is explicit: coning
off at $`v \sigma` contracts the chains supported on $`P \sigma`, and the operator
{forward}`TauCeti.OrderedSimplicialChain.carrierHomotopy` is defined by induction on the degree as

$`D(\sigma) = -(\varphi(\sigma) - \psi(\sigma)) \cdot v(\sigma)` for a vertex $`\sigma`,
$`D(\sigma) = (-1)^n (\varphi(\sigma) - \psi(\sigma) - D(\partial\sigma)) \cdot v(\sigma)` for an
$`(n + 1)`-cell $`\sigma`,

where $`z \cdot w` is the cone operator {name}`TauCeti.OrderedSimplicialChain.cone`. It is supported
on the carrier ({forward}`TauCeti.OrderedSimplicialChain.carrier_of_mem_support_carrierHomotopy`),
and it satisfies $`\partial D = \varphi - \psi` in degree $`0` and
$`\partial D + D \partial = \varphi - \psi` in positive degrees, which gives the chain homotopy
{forward}`TauCeti.orderedSimplicialChainComplexHomotopyOfCarrier`.

The faces in $`P \sigma` may contain the cone vertex $`v \sigma` itself: when $`\psi` is the
identity, $`P \sigma` contains $`\sigma`. Their cones vanish, and the cone identities
{name}`TauCeti.OrderedSimplicialChain.boundary_cone_zero` and
{name}`TauCeti.OrderedSimplicialChain.boundary_cone_succ` hold on the whole closed cone.

## Main definitions

* {forward}`TauCeti.OrderedSimplicialChain.carrierHomotopy`: the homotopy operator of a cone
  carrier.
* {forward}`TauCeti.orderedSimplicialChainComplexHomotopyOfCarrier`: the chain homotopy between two
  chain maps with a common cone carrier.

## Main results

* {forward}`TauCeti.OrderedSimplicialChain.carrier_of_mem_support_carrierHomotopy`: the homotopy
  operator is supported on the carrier.
* {forward}`TauCeti.OrderedSimplicialChain.boundary_comp_carrierHomotopy_zero`,
  {forward}`TauCeti.OrderedSimplicialChain.boundary_comp_carrierHomotopy_succ`: the homotopy
  identities.

## References

* J. R. Munkres, _Elements of Algebraic Topology_, Addison-Wesley, 1984, §13, the acyclic carrier
  theorem.
* A. Hatcher, _Algebraic Topology_, Section 2.1, the proof that the subdivision operator is chain
  homotopic to the identity.
-/

public section

noncomputable section

open CategoryTheory Finsupp

open AbstractSimplicialComplex

namespace TauCeti

namespace OrderedSimplicialChain

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex ι}

section Def

variable (R : Type*) [Ring R]
  (φ ψ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n)
  (v : TauCeti.SetLike.Face K → ι)

/-- The *homotopy operator of a cone carrier* with cone vertices {lean}`v` between the degreewise
maps {lean}`φ` and {lean}`ψ` of ordered chains. A vertex $`\sigma` goes to
$`-(\varphi(\sigma) - \psi(\sigma)) \cdot v(\sigma)`, and an $`(n + 1)`-cell $`\sigma` goes to
$`(-1)^n (\varphi(\sigma) - \psi(\sigma) - D(\partial\sigma)) \cdot v(\sigma)`, where $`z \cdot w`
is the cone operator. When {lean}`v` is part of a cone carrier for chain maps {lean}`φ` and
{lean}`ψ` agreeing after augmentation, this is a chain homotopy between them
({forward}`boundary_comp_carrierHomotopy_zero`, {forward}`boundary_comp_carrierHomotopy_succ`). -/
def carrierHomotopy :
    (n : ℕ) → OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R (n + 1)
  | 0 => linearCombination R fun c ↦ -cone R (v c.val) 0 (φ 0 (single c 1) - ψ 0 (single c 1))
  | n + 1 => linearCombination R fun c ↦ (-1 : R) ^ n • cone R (v c.val) (n + 1)
      (φ (n + 1) (single c 1) - ψ (n + 1) (single c 1) -
        carrierHomotopy n (boundary R n (single c 1)))

variable {R φ ψ v}

/-- The homotopy operator of a cone carrier on a vertex $`\sigma` is
$`-(\varphi(\sigma) - \psi(\sigma)) \cdot v(\sigma)`. -/
theorem carrierHomotopy_zero_single (c : RealizationCell K 0) :
    carrierHomotopy R φ ψ v 0 (single c 1) =
      -cone R (v c.val) 0 (φ 0 (single c 1) - ψ 0 (single c 1)) := by
  simp [carrierHomotopy]

/-- The homotopy operator of a cone carrier on an $`(n + 1)`-cell $`\sigma` is
$`(-1)^n (\varphi(\sigma) - \psi(\sigma) - D(\partial\sigma)) \cdot v(\sigma)`. -/
theorem carrierHomotopy_succ_single {n : ℕ} (c : RealizationCell K (n + 1)) :
    carrierHomotopy R φ ψ v (n + 1) (single c 1) =
      (-1 : R) ^ n • cone R (v c.val) (n + 1)
        (φ (n + 1) (single c 1) - ψ (n + 1) (single c 1) -
          carrierHomotopy R φ ψ v n (boundary R n (single c 1))) := by
  simp [carrierHomotopy]

end Def

variable {R : Type*} [Ring R]
  {φ ψ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n}
  {v : TauCeti.SetLike.Face K → ι} {P : TauCeti.SetLike.Face K → Finset ι → Prop}

section Support

variable (hinsert : ∀ σ, ∀ s ∈ L, P σ s → P σ (insert (v σ) s))
  (hmono : ∀ ⦃τ σ : TauCeti.SetLike.Face K⦄, τ ≤ σ → ∀ s ∈ L, P τ s → P σ s)
  (hφ : ∀ n (c : RealizationCell K n), ∀ d ∈ (φ n (single c 1)).support, P c.val d.val.val)
  (hψ : ∀ n (c : RealizationCell K n), ∀ d ∈ (ψ n (single c 1)).support, P c.val d.val.val)

omit [LinearOrder α] in
include hφ hψ in
/-- The difference $`\varphi \sigma - \psi \sigma` is supported on the carrier $`P \sigma`. -/
private theorem carrier_of_mem_support_sub {n : ℕ} (c : RealizationCell K n)
    {e : RealizationCell L n} (he : e ∈ (φ n (single c 1) - ψ n (single c 1)).support) :
    P c.val e.val.val := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub he) with he | he
  exacts [hφ n c e he, hψ n c e he]

omit [LinearOrder α] in
include hinsert in
/-- Coning off at {lean}`v σ` keeps a chain supported on the carrier {lean}`P σ`. -/
private theorem carrier_of_mem_support_cone {σ : TauCeti.SetLike.Face K} {n : ℕ}
    {z : OrderedSimplicialChain L R n} (hz : ∀ e ∈ z.support, P σ e.val.val)
    {d : RealizationCell L (n + 1)} (hd : d ∈ (cone R (v σ) n z).support) : P σ d.val.val := by
  obtain ⟨e, he, -, -, rfl⟩ := exists_eq_cone_of_mem_support_cone hd
  rw [RealizationCell.cone_val]
  exact hinsert σ _ e.val.property (hz e he)

include hmono hφ hψ in
/-- The chain $`\varphi \sigma - \psi \sigma - D \partial\sigma`, coned off in the homotopy operator
on an $`(n + 1)`-cell $`\sigma`, is supported on the carrier $`P \sigma`. -/
private theorem carrier_of_mem_support_sub_carrierHomotopy_boundary {n : ℕ}
    (hD : ∀ (c : RealizationCell K n) (d : RealizationCell L (n + 1)),
      d ∈ (carrierHomotopy R φ ψ v n (single c 1)).support → P c.val d.val.val)
    (c : RealizationCell K (n + 1)) {e : RealizationCell L (n + 1)}
    (he : e ∈ (φ (n + 1) (single c 1) - ψ (n + 1) (single c 1) -
      carrierHomotopy R φ ψ v n (boundary R n (single c 1))).support) :
    P c.val e.val.val := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub he) with he | he
  · exact carrier_of_mem_support_sub hφ hψ c he
  · -- The cells of `D ∂σ` lie in the carriers of the faces of `σ`, hence in that of `σ`.
    obtain ⟨j, he⟩ := exists_mem_support_face_of_mem_support_boundary _ c he
    exact hmono (SetLike.face_le_iff.mpr (c.face_val_subset j)) _ e.val.property (hD _ _ he)

include hinsert hmono hφ hψ in
/-- *The homotopy operator of a cone carrier is supported on the carrier*: every cell in the
support of $`D \sigma` lies in $`P \sigma`. -/
theorem carrier_of_mem_support_carrierHomotopy (n : ℕ) (c : RealizationCell K n)
    {d : RealizationCell L (n + 1)} (hd : d ∈ (carrierHomotopy R φ ψ v n (single c 1)).support) :
    P c.val d.val.val := by
  induction n with
  | zero =>
    rw [carrierHomotopy_zero_single, Finsupp.support_neg] at hd
    exact carrier_of_mem_support_cone hinsert (fun _ ↦ carrier_of_mem_support_sub hφ hψ c) hd
  | succ n ih =>
    rw [carrierHomotopy_succ_single] at hd
    exact carrier_of_mem_support_cone hinsert
      (fun _ ↦ carrier_of_mem_support_sub_carrierHomotopy_boundary hmono hφ hψ
        (fun c _ ↦ ih c) c) (Finsupp.support_smul hd)

end Support

section Identities

variable (hcone : ∀ σ, ∀ s ∈ L, P σ s → (∀ w ∈ s, w ≤ v σ) ∧ insert (v σ) s ∈ L)
  (hinsert : ∀ σ, ∀ s ∈ L, P σ s → P σ (insert (v σ) s))
  (hmono : ∀ ⦃τ σ : TauCeti.SetLike.Face K⦄, τ ≤ σ → ∀ s ∈ L, P τ s → P σ s)
  (hφ : ∀ n (c : RealizationCell K n), ∀ d ∈ (φ n (single c 1)).support, P c.val d.val.val)
  (hψ : ∀ n (c : RealizationCell K n), ∀ d ∈ (ψ n (single c 1)).support, P c.val d.val.val)
  (hε : linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ φ 0 =
      linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ ψ 0)
  (hφd : ∀ n, boundary R n ∘ₗ φ (n + 1) = φ n ∘ₗ boundary R n)
  (hψd : ∀ n, boundary R n ∘ₗ ψ (n + 1) = ψ n ∘ₗ boundary R n)

include hcone hφ hψ hε in
/-- *The homotopy identity in degree $`0`*: if every $`P \sigma` lies in the closed cone at
$`v \sigma` and supports $`\varphi \sigma` and $`\psi \sigma`, and {lean}`φ` and {lean}`ψ` agree
after augmentation, then $`\partial D = \varphi - \psi` on $`0`-chains. -/
theorem boundary_comp_carrierHomotopy_zero :
    boundary R 0 ∘ₗ carrierHomotopy R φ ψ v 0 = φ 0 - ψ 0 := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hε' := congrArg (fun f ↦ f (single c 1)) hε
  simp only [LinearMap.coe_comp, Function.comp_apply] at hε'
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.sub_apply]
  rw [carrierHomotopy_zero_single, map_neg, boundary_cone_zero fun e he ↦
      hcone c.val _ e.val.property (carrier_of_mem_support_sub hφ hψ c he),
    map_sub, hε', sub_self, single_zero, zero_sub, neg_neg]

include hcone hinsert hmono hφ hψ in
/-- The homotopy identity in degree $`n + 1`, given that $`\partial D = \varphi - \psi` on the
{lean}`n`-boundaries. -/
private theorem boundary_comp_carrierHomotopy_succ_of_boundary {n : ℕ}
    (hφd : boundary R n ∘ₗ φ (n + 1) = φ n ∘ₗ boundary R n)
    (hψd : boundary R n ∘ₗ ψ (n + 1) = ψ n ∘ₗ boundary R n)
    (hprev : ∀ y, boundary R n (carrierHomotopy R φ ψ v n (boundary R n y)) =
      φ n (boundary R n y) - ψ n (boundary R n y)) :
    boundary R (n + 1) ∘ₗ carrierHomotopy R φ ψ v (n + 1) +
        carrierHomotopy R φ ψ v n ∘ₗ boundary R n = φ (n + 1) - ψ (n + 1) := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
    LinearMap.sub_apply]
  -- The chain `z` coned off in `D σ` lies in the closed cone at `v σ`, and it is a cycle.
  obtain ⟨z, hz⟩ : ∃ z, z = φ (n + 1) (single c 1) - ψ (n + 1) (single c 1) -
      carrierHomotopy R φ ψ v n (boundary R n (single c 1)) := ⟨_, rfl⟩
  have hzP : ∀ e ∈ z.support, (∀ w ∈ e.val.val, w ≤ v c.val) ∧ insert (v c.val) e.val.val ∈ L :=
    fun e he ↦ hcone c.val _ e.val.property <| by
      rw [hz] at he
      exact carrier_of_mem_support_sub_carrierHomotopy_boundary hmono hφ hψ
        (fun c _ hd ↦ carrier_of_mem_support_carrierHomotopy hinsert hmono hφ hψ n c hd) c he
  have hbz : boundary R n z = 0 := by
    rw [hz, map_sub, map_sub, ← LinearMap.comp_apply (boundary R n) (φ (n + 1)), hφd,
      ← LinearMap.comp_apply (boundary R n) (ψ (n + 1)), hψd, LinearMap.comp_apply,
      LinearMap.comp_apply, hprev, sub_self]
  rw [carrierHomotopy_succ_single, ← hz, map_smul, boundary_cone_succ hzP, hbz, map_zero,
    zero_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨n + 1, by ring⟩, one_smul, hz,
    sub_add_cancel]

include hcone hinsert hmono hφ hψ hε hφd hψd in
/-- *The homotopy identity in positive degrees*: if {lean}`v` and {lean}`P` form a cone carrier for
{lean}`φ` and {lean}`ψ` (every $`P \sigma` lies in the closed cone at $`v \sigma`, is closed under
adjoining $`v \sigma`, increases with $`\sigma`, and supports $`\varphi \sigma` and $`\psi \sigma`),
and {lean}`φ` and {lean}`ψ` are chain maps agreeing after augmentation, then
$`\partial D + D \partial = \varphi - \psi` on $`(n + 1)`-chains. -/
theorem boundary_comp_carrierHomotopy_succ (n : ℕ) :
    boundary R (n + 1) ∘ₗ carrierHomotopy R φ ψ v (n + 1) +
        carrierHomotopy R φ ψ v n ∘ₗ boundary R n = φ (n + 1) - ψ (n + 1) := by
  induction n with
  | zero =>
    refine boundary_comp_carrierHomotopy_succ_of_boundary hcone hinsert hmono hφ hψ (hφd 0)
      (hψd 0) fun y ↦ ?_
    rw [← LinearMap.comp_apply (boundary R 0),
      boundary_comp_carrierHomotopy_zero hcone hφ hψ hε, LinearMap.sub_apply]
  | succ n ih =>
    refine boundary_comp_carrierHomotopy_succ_of_boundary hcone hinsert hmono hφ hψ (hφd _)
      (hψd _) fun y ↦ ?_
    have h := congrArg (fun f ↦ f (boundary R (n + 1) y)) ih
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.sub_apply] at h
    rwa [← LinearMap.comp_apply (boundary R n) (boundary R (n + 1)), boundary_boundary,
      LinearMap.zero_apply, map_zero, add_zero] at h

end Identities

end OrderedSimplicialChain

open OrderedSimplicialChain

section Homotopy

universe u v

variable {α ι : Type u} [LinearOrder α] [LinearOrder ι]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex ι} {R : Type v} [Ring R]

variable {φ ψ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n}
  (hφd : ∀ n, boundary R n ∘ₗ φ (n + 1) = φ n ∘ₗ boundary R n)
  (hψd : ∀ n, boundary R n ∘ₗ ψ (n + 1) = ψ n ∘ₗ boundary R n)
  {v : TauCeti.SetLike.Face K → ι} {P : TauCeti.SetLike.Face K → Finset ι → Prop}
  (hcone : ∀ σ, ∀ s ∈ L, P σ s → (∀ w ∈ s, w ≤ v σ) ∧ insert (v σ) s ∈ L)
  (hinsert : ∀ σ, ∀ s ∈ L, P σ s → P σ (insert (v σ) s))
  (hmono : ∀ ⦃τ σ : TauCeti.SetLike.Face K⦄, τ ≤ σ → ∀ s ∈ L, P τ s → P σ s)
  (hφ : ∀ n (c : RealizationCell K n), ∀ d ∈ (φ n (single c 1)).support, P c.val d.val.val)
  (hψ : ∀ n (c : RealizationCell K n), ∀ d ∈ (ψ n (single c 1)).support, P c.val d.val.val)
  (hε : linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ φ 0 =
      linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ ψ 0)

/-- *The acyclic carrier theorem for cone carriers.* Two chain maps of ordered chain complexes,
given by linear maps {lean}`φ` and {lean}`ψ` of ordered chains that agree after augmentation, are
chain homotopic as soon as they have a common cone carrier: a vertex $`v \sigma` of {lean}`L` and a
collection $`P \sigma` of faces of {lean}`L` for each face $`\sigma` of {lean}`K`, such that
$`P \sigma` lies in the closed cone at $`v \sigma`, is closed under adjoining $`v \sigma` and
increases with $`\sigma`, and supports $`\varphi \sigma` and $`\psi \sigma`. The homotopy is the
operator {name}`carrierHomotopy`. -/
def orderedSimplicialChainComplexHomotopyOfCarrier :
    Homotopy (orderedSimplicialChainComplexHomOfLinear R φ hφd)
      (orderedSimplicialChainComplexHomOfLinear R ψ hψd) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (fun n ↦ orderedSimplicialChainComplexXHomOfLinearMap R (carrierHomotopy R φ ψ v n))
    (by
      rw [HomologicalComplex.sub_f_apply, orderedSimplicialChainComplexHomOfLinear_f,
        orderedSimplicialChainComplexHomOfLinear_f,
        orderedSimplicialChainComplex_d_eq_xHomOfLinearMap,
        orderedSimplicialChainComplexXHomOfLinearMap_sub,
        orderedSimplicialChainComplexXHomOfLinearMap_comp,
        boundary_comp_carrierHomotopy_zero hcone hφ hψ hε])
    fun n ↦ by
      rw [HomologicalComplex.sub_f_apply, orderedSimplicialChainComplexHomOfLinear_f,
        orderedSimplicialChainComplexHomOfLinear_f,
        orderedSimplicialChainComplex_d_eq_xHomOfLinearMap,
        orderedSimplicialChainComplex_d_eq_xHomOfLinearMap,
        orderedSimplicialChainComplexXHomOfLinearMap_sub,
        orderedSimplicialChainComplexXHomOfLinearMap_comp,
        orderedSimplicialChainComplexXHomOfLinearMap_comp,
        orderedSimplicialChainComplexXHomOfLinearMap_add]
      exact congrArg (orderedSimplicialChainComplexXHomOfLinearMap R)
        ((boundary_comp_carrierHomotopy_succ hcone hinsert hmono hφ hψ hε hφd hψd n).symm.trans
          (add_comm _ _))

/-- The components of the chain homotopy of a cone carrier are the homotopy operator. -/
@[simp]
theorem orderedSimplicialChainComplexHomotopyOfCarrier_hom (n : ℕ) :
    (orderedSimplicialChainComplexHomotopyOfCarrier hφd hψd hcone hinsert hmono hφ hψ hε).hom n
      (n + 1) = orderedSimplicialChainComplexXHomOfLinearMap R (carrierHomotopy R φ ψ v n) := by
  simp [orderedSimplicialChainComplexHomotopyOfCarrier, Homotopy.equivSubZero]

end Homotopy

end TauCeti
