/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict fibres and mapping-path fibres of Serre fibrations

Every map $`p : E \to B` factors through its mapping-path replacement
$`\operatorname{MappingPathSpace}(p)` as the homotopy equivalence
{name (full := TauCeti.MappingPathSpace.incl)}`MappingPathSpace.incl` of $`p` followed by the
Hurewicz fibration {name (full := TauCeti.MappingPathSpace.endpoint)}`MappingPathSpace.endpoint` of
$`p`. When $`p` is a Serre fibration in {name}`TopCat`, this factorization is a commutative square
of Serre fibrations over the identity of $`B` whose map of total spaces is a weak homotopy
equivalence. By {name}`TauCeti.TopCat.isWeakHomotopyEquivalence_fiberMap`, the induced map on every
fibre is a weak homotopy equivalence; identifying the endpoint fibre with
$`\operatorname{MappingPathFiber}(p, b)` shows that the map
{name (full := TauCeti.MappingPathFiber.ofFiber)}`MappingPathFiber.ofFiber` of $`p` and $`b`, from
$`p^{-1}(b)` to $`\operatorname{MappingPathFiber}(p, b)`, is a weak homotopy equivalence for every
$`b : B`, including when $`p^{-1}(b)` is empty.

## Main results

* {forward}`TauCeti.TopCat.isWeakHomotopyEquivalence_ofFiber`: for a Serre fibration
  $`p : E \longrightarrow B`, the constant-path inclusion $`p^{-1}(b)` to
  {forward_lean (ns := TauCeti)}`MappingPathFiber p.hom b` is a weak homotopy equivalence for every
  $`b : B`.

## References

* A. Hatcher, _Algebraic Topology_, Proposition 4.65.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapters I.7 and IV.8.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.TopCat

/-- *Strict-to-homotopy fibre comparison for Serre fibrations.* For a Serre fibration
$`p : E \longrightarrow B` and any point $`b : B` (including when the fibre over {lean}`b` is
empty), the constant-path inclusion {lean}`MappingPathFiber.ofFiber p.hom b` from the strict fibre
{lean}`p ⁻¹' {b}` to the mapping-path fibre {lean}`MappingPathFiber p.hom b` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_ofFiber {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : serreFibrations p) (b : B) :
    (MappingPathFiber.ofFiber p.hom b).IsWeakHomotopyEquivalence := by
  let sq : CommSq (_root_.TopCat.ofHom (MappingPathSpace.incl p.hom)) p
      (_root_.TopCat.ofHom (MappingPathSpace.endpoint p.hom)) (𝟙 B) :=
    ⟨_root_.TopCat.ext fun x ↦
      ContinuousMap.congr_fun (MappingPathSpace.endpoint_comp_incl p.hom) x⟩
  have hp' : serreFibrations (_root_.TopCat.ofHom (MappingPathSpace.endpoint p.hom)) :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} p.hom).mem_serreFibrations
  let eEnd : MappingPathFiber p.hom b ≃ₜ
      (_root_.TopCat.ofHom (MappingPathSpace.endpoint p.hom)).fiber ((𝟙 B) b) :=
    (MappingPathFiber.endpointHomeomorph p.hom b).trans ((Homeomorph.refl _).subtype (by simp))
  have hcomp :
      eEnd.toContinuousMap.comp
        (MappingPathFiber.ofFiber p.hom b) = (sq.fiberMap b).hom := by
    ext x : 1; apply Subtype.ext
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, eEnd,
      Homeomorph.trans_apply, Homeomorph.subtype_apply_coe, Homeomorph.refl_apply,
      MappingPathFiber.endpointHomeomorph_ofFiber_val]
    exact (sq.fiberMap_apply_coe b x).symm
  exact eEnd.isWeakHomotopyEquivalence.of_postcomp
    (hcomp ▸ isWeakHomotopyEquivalence_fiberMap hp hp' sq
      (MappingPathSpace.isWeakHomotopyEquivalence_incl p.hom) .id b)

end TauCeti.TopCat
