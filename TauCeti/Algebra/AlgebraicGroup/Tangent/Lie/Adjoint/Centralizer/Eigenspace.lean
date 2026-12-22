/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of $`\operatorname{ad}(x)` as representations of the centralizer of $`x`

Let $`G = \operatorname{Spec} H` be an affine group over a field $`k` with Lie algebra
$`\mathfrak{g}`, let $`x \in \mathfrak{g}`, and let $`K \subseteq C_G(x)` be a closed subgroup of
the centralizer of $`x`, cut out by a Hopf ideal $`J` containing the centralizer ideal
{name}`TauCeti.centralizerHopfIdeal` of $`H` and $`x`. Restrict the adjoint representation of $`G`
to $`K`, that is, corestrict the adjoint coaction along $`H \to H / J`. Every point of $`K` acts on
$`\mathfrak{g}` by a Lie algebra automorphism fixing $`x`, so it commutes with
$`\operatorname{ad}(x)`. Hence $`\operatorname{ad}(x)` is an endomorphism of this representation of
$`K` ({forward}`TauCeti.centralizerAdHom`), and each eigenspace
$`\mathfrak{g}(\mu) = \ker(ad(x) - \mu)` is a subrepresentation of $`K`, with the scheme-theoretic
restricted coaction ({name (full := TauCeti.Comodule.Hom.eigenspace)}`Comodule.Hom.eigenspace`). The
equivariance holds over every commutative value algebra, including nonreduced ones.

The differentiated action of the Lie algebra of $`K` on $`\mathfrak{g}` is the bracket: a tangent
vector $`d` of $`K` acts by $`[d, -]`, where $`d` is viewed in $`\mathfrak{g}` through the
differential of the inclusion $`K \hookrightarrow G`
({name}`TauCeti.differential_corestrict_adjointComodule`).

For an $`sl_2` triple $`(h, e, f)` in $`\mathfrak{g}` over a field of characteristic zero take any
closed subgroup $`K \subseteq C_G(h)` whose Lie algebra still contains
$`\mathfrak{g}(0) = \ker(ad(h))` (such as $`C_G(h)` itself, or its identity component
$`C_G(h)^\circ`). It acts on the grade-two space $`\mathfrak{g}(2)`, and the differential at $`e` of
the orbit map of this action is $`y \mapsto [y, e]`. The identity
$`[\mathfrak{g}(0), e] = \mathfrak{g}(2)` ({name}`IsSl2Triple.map_ad_e_eigenspace_zero`) says that
this differential is onto
({forward}`IsSl2Triple.range_differential_flip_eigenspace_two_eq_top_of_lieSubalgebra_le` and
{forward}`IsSl2Triple.range_differential_flip_eigenspace_two_eq_top`). Over an algebraically closed
field of characteristic zero, the grade-two orbit module of the centralizer development uses this to
prove openness of the $`K`-orbit of $`e` in $`\mathfrak{g}(2)` and $`K(k)`-conjugacy of $`sl_2`
triples sharing $`h`.

## Main declarations

* {forward}`TauCeti.centralizerAdHom`: $`\operatorname{ad}(x)` as an endomorphism of the adjoint
  representation restricted to a closed subgroup of $`C_G(x)`.
* {forward}`TauCeti.differential_centralizerAdHom_eigenspace`: the same on an eigenspace of
  $`\operatorname{ad}(x)`.
* {forward}`IsSl2Triple.range_differential_flip_eigenspace_two_eq_top_of_lieSubalgebra_le` and
  {forward}`IsSl2Triple.range_differential_flip_eigenspace_two_eq_top`: the orbit differential of
  $`e` for the action on $`\mathfrak{g}(2)` of any closed subgroup $`K \subseteq C_G(h)` with Lie
  algebra $`\mathfrak{g}(0)` (in particular $`C_G(h)`) is onto.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van Nostrand
  Reinhold, 1993, §3.4 and §3.5: the action of the centralizer of $`h` on $`\mathfrak{g}(2)`.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 10.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

attribute [local instance] Derivation.adjointComodule

section Corestrict

variable (J : HopfIdeal k H)

/-- The adjoint coaction corestricted to the closed subgroup cut out by {lean}`J` is the flipped
point action of the quotient map $`H \to H / J`. -/
private theorem corestrictCoact_adjointComodule_eq
    (y : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    Comodule.corestrictCoact (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom y =
      TensorProduct.comm k (H ⧸ J.toIdeal) _
        (Comodule.endOfPoint (Module.Dual k (Bialgebra.CotangentSpace k H))
          (Ideal.Quotient.mkₐ k J.toIdeal) (1 ⊗ₜ[k] y)) := by
  rw [Comodule.endOfPoint_tmul, one_smul, TensorProduct.comm_comm, Comodule.corestrictCoact_apply,
    LinearMap.lTensor_def]
  -- The quotient bialgebra map is `Ideal.Quotient.mkₐ` with its coalgebra structure recorded.
  congr 2

variable {J} (x : Module.Dual k (Bialgebra.CotangentSpace k H))

/-- *$`\operatorname{ad}(x)` is equivariant for the centralizer of {lean}`x`.* On the adjoint
representation restricted to a closed subgroup of the centralizer $`C_G(x)`, cut out by a Hopf ideal
{lean}`J` containing the centralizer ideal, the endomorphism $`\operatorname{ad}(x)` is a morphism
of representations. -/
noncomputable def centralizerAdHom (hJ : centralizerHopfIdeal H x ≤ J) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    Comodule.Hom k (H ⧸ J.toIdeal) (Module.Dual k (Bialgebra.CotangentSpace k H))
      (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
  letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  { toLinearMap := LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x
    map_coact := by
      -- The quotient point lies in `C_G(x)`, so its adjoint action fixes `1 ⊗ x` and hence
      -- commutes with `ad x`.
      let g : HopfAlgebra.points (H := H) (CommAlgCat.of k (H ⧸ J.toIdeal)) :=
        toConv (Ideal.Quotient.mkₐ k J.toIdeal)
      have hfix : Comodule.endOfPoint (Module.Dual k (Bialgebra.CotangentSpace k H)) g.ofConv
          (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
        rw [← Comodule.stabilizerHopfIdeal_le_ker_iff, ← centralizerHopfIdeal_def]
        intro a ha
        rw [RingHom.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ha)
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.corestrict_coact,
        corestrictCoact_adjointComodule_eq, corestrictCoact_adjointComodule_eq,
        ← LinearMap.rTensor_def, LinearMap.rTensor_comm]
      congr 1
      rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_tmul]
      exact (LinearMap.congr_fun
        (Derivation.endOfPoint_adjointComodule_comp_baseChange_ad _ g x hfix) _).symm }

/-- {name}`TauCeti.centralizerAdHom` acts by the bracket with {lean}`x`. -/
@[simp]
theorem centralizerAdHom_apply (hJ : centralizerHopfIdeal H x ≤ J)
    (y : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    centralizerAdHom x hJ y = ⁅x, y⁆ :=
  (rfl)

/-- The underlying linear map of {name}`TauCeti.centralizerAdHom` is $`\operatorname{ad}(x)`. -/
@[simp]
theorem centralizerAdHom_toLinearMap (hJ : centralizerHopfIdeal H x ≤ J) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    (centralizerAdHom x hJ).toLinearMap =
      LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x :=
  (rfl)

/-- A tangent vector {lean}`d` of a closed subgroup of $`C_G(x)` acts on an eigenspace of
$`\operatorname{ad}(x)` by the bracket with its image in $`\mathfrak{g}`. -/
theorem differential_centralizerAdHom_eigenspace (hJ : centralizerHopfIdeal H x ≤ J) (μ : k)
    (d : Derivation k (H ⧸ J.toIdeal) (Bialgebra.CounitAlgebra k (H ⧸ J.toIdeal) k))
    (y : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    ∀ hy : y ∈ (centralizerAdHom x hJ).eigenspace μ,
      (Comodule.differential (R := k) (H := H ⧸ J.toIdeal)
          (M := (centralizerAdHom x hJ).eigenspace μ) d ⟨y, hy⟩ :
          Module.Dual k (Bialgebra.CotangentSpace k H)) =
        ⁅(Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (J.quotientLieHom d), y⁆ := by
  let := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  intro hy
  rw [← differential_corestrict_adjointComodule, ← Subcomodule.subtype_apply,
    Comodule.Hom.map_differential, Subcomodule.subtype_apply]

end Corestrict

end TauCeti

namespace IsSl2Triple

open TauCeti

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {h e f : Module.Dual k (Bialgebra.CotangentSpace k H)}

/-- The nilpositive element {lean}`e` of an $`sl_2` triple lies in the grade-two eigenspace of
$`\operatorname{ad}(h)`, regarded as a representation of any closed subgroup of $`C_G(h)`. -/
theorem e_mem_eigenspace_two_of_le (t : IsSl2Triple h e f) {J : HopfIdeal k H}
    (hJ : centralizerHopfIdeal H h ≤ J) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    e ∈ (centralizerAdHom h hJ).eigenspace 2 := by
  let := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  rw [Comodule.Hom.mem_eigenspace_iff, centralizerAdHom_apply]
  exact t.lie_h_e_smul k

/-- The nilpositive element {lean}`e` of an $`sl_2` triple lies in the grade-two eigenspace of
$`\operatorname{ad}(h)`, regarded as a representation of $`C_G(h)`. -/
theorem e_mem_eigenspace_two (t : IsSl2Triple h e f) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal H h).toIdeal).toCoalgHom
    e ∈ (centralizerAdHom h le_rfl).eigenspace 2 :=
  t.e_mem_eigenspace_two_of_le le_rfl

/-- *The orbit differential on the grade-two space is onto for any closed subgroup of $`C_G(h)` with
Lie algebra $`\mathfrak{g}(0)`.* If $`K = \operatorname{Spec} (H / J)` is contained in $`C_G(h)` and
its Lie algebra contains that of $`C_G(h)`, then the differential at {lean}`e` of its orbit map on
$`\mathfrak{g}(2)` is surjective. -/
theorem range_differential_flip_eigenspace_two_eq_top_of_lieSubalgebra_le [CharZero k]
    (t : IsSl2Triple h e f) {J : HopfIdeal k H} (hJ : centralizerHopfIdeal H h ≤ J)
    (hlie : (centralizerHopfIdeal H h).lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k)) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
    LinearMap.range ((Comodule.differential (R := k) (H := H ⧸ J.toIdeal)
        (M := (centralizerAdHom h hJ).eigenspace 2)).toLinearMap.flip
        ⟨e, t.e_mem_eigenspace_two_of_le hJ⟩) = ⊤ := by
  let := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  -- Write `z = ⁅e, y⁆` with `y ∈ 𝔤(0)`, and realize `-y` as a tangent vector of `K`.
  rw [Comodule.Hom.mem_eigenspace_iff, centralizerAdHom_apply] at hz
  have hz' : z ∈ (LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) h).eigenspace 2 :=
    Module.End.mem_eigenspace_iff.mpr hz
  rw [← t.map_ad_e_eigenspace_zero] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  have hy' : ⁅h, -y⁆ = 0 := by
    have hy0 := Module.End.mem_eigenspace_iff.mp hy
    rw [LieAlgebra.ad_apply, zero_smul] at hy0
    rw [lie_neg, hy0, neg_zero]
  have hmem : Derivation.cotangentDualLieEquiv (R := k) (H := H) (-y) ∈
      J.lieSubalgebra (B := k) :=
    hlie <| by
      rw [mem_lieSubalgebra_centralizerHopfIdeal_iff,
        ← (Derivation.cotangentDualLieEquiv (R := k) (H := H)).map_lie, hy', map_zero]
  let d := (HopfIdeal.quotientLieEquiv (B := k) J).symm ⟨_, hmem⟩
  have hd : J.quotientLieHom d =
      Derivation.cotangentDualLieEquiv (R := k) (H := H) (-y) := by
    rw [← HopfIdeal.quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]
  refine ⟨d, Subtype.ext ?_⟩
  rw [LinearMap.flip_apply, LieHom.coe_toLinearMap, differential_centralizerAdHom_eigenspace,
    hd, LieEquiv.symm_apply_apply, neg_lie, ← lie_skew, neg_neg]
  exact (LieAlgebra.ad_apply (R := k) (L := Module.Dual k (Bialgebra.CotangentSpace k H)) e y).symm

/-- *The orbit differential on the grade-two space is onto.* For an $`sl_2` triple $`(h, e, f)` in
the Lie algebra $`\mathfrak{g}` of an affine group $`G` over a field of characteristic zero,
consider the centralizer $`C_G(h)` acting on the eigenspace $`\mathfrak{g}(2)` of
$`\operatorname{ad}(h)`. The differential at {lean}`e` of its orbit map, $`d \mapsto d \cdot e`, is
onto $`\mathfrak{g}(2)`, because $`[\mathfrak{g}(0), e] = \mathfrak{g}(2)` and the Lie algebra of
$`C_G(h)` is $`\mathfrak{g}(0) = \ker(ad(h))`. -/
theorem range_differential_flip_eigenspace_two_eq_top [CharZero k] (t : IsSl2Triple h e f) :
    letI := Comodule.Corestrict (M := Module.Dual k (Bialgebra.CotangentSpace k H))
      (Bialgebra.Quotient.mkBialgHom (R := k) (centralizerHopfIdeal H h).toIdeal).toCoalgHom
    LinearMap.range ((Comodule.differential (R := k) (H := H ⧸ (centralizerHopfIdeal H h).toIdeal)
        (M := (centralizerAdHom h le_rfl).eigenspace 2)).toLinearMap.flip
        ⟨e, t.e_mem_eigenspace_two⟩) = ⊤ :=
  t.range_differential_flip_eigenspace_two_eq_top_of_lieSubalgebra_le le_rfl le_rfl

end IsSl2Triple
