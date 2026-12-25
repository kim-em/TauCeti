/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Datum.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.RootDatumAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# The root-datum Steinberg map of a graph-twisted index

The Steinberg endomorphism attached to a Lie-type index that is not of Suzuki--Ree type is
$`\gamma \circ \operatorname{Frob}_q`, the $`q`-power Frobenius of the pinned Chevalley--Demazure
group followed by the graph automorphism realizing the pinned diagram permutation. This file builds
the shadow that composite casts on the pinned simply connected root datum, where both factors are
already available: {name}`TauCeti.ValidLieTypeIndex.datumFrobenius` is the isogeny induced by
$`\operatorname{Frob}_q`, and the isogeny induced by $`\gamma` is built from
{lean}`TauCeti.GraphTwistedIndex.datumGraphAut⁻¹`, for the reason the next section gives.

Two things are worth being precise about. First, this is the root-datum layer and not the group
layer: nothing here mentions a group scheme, its points, or a finite group, and the equations below
record on the root datum what the Steinberg map does to root subgroups, rather than being those
equations themselves. Second, the composite is _defined_ in the order
$`\gamma \circ \operatorname{Frob}_q` and then proved to agree with
$`\operatorname{Frob}_q \circ \gamma`. That agreement,
{forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_comp`, is the root-datum form
of the relation "$`\gamma` commutes with $`\operatorname{Frob}_q`" of the graph-twisted families,
and it comes from the general naturality of scaling among isogenies,
{name}`TauCeti.RootPairingIsogeny.comp_smulId`, at the endo-isogenies of a single datum.

## The orientation of the graph factor

A {name}`TauCeti.RootPairingIsogeny` carries its two lattice maps in the directions a homomorphism
of group schemes carries characters and cocharacters:
{name (full := TauCeti.RootPairingIsogeny.weightMap)}`weightMap` is the pullback
$`\chi \mapsto \chi \circ f` and
{name (full := TauCeti.RootPairingIsogeny.coweightMap)}`coweightMap`, its transpose, is the
pushforward. So the isogeny induced by a pinned automorphism $`\gamma` acting on root subgroups by
$`\gamma(x_{\alpha_i}(t)) = x_{\alpha_{\sigma i}}(t)` moves the root enumeration by $`\sigma^{-1}`
and not by $`\sigma`: the displayed equation gives $`\alpha_{\sigma i} \circ \gamma = \alpha_i` on
the pinned torus, so $`\gamma` pulls $`\alpha_i` back to $`\alpha_{\sigma^{-1} i}`.

{name}`TauCeti.DynkinType.diagramAut` is oriented the other way in $`\sigma`. It is a homomorphism
in the node permutation, {name}`TauCeti.DynkinType.diagramAutHom`, and its root enumeration moves by
$`\sigma`, which is {name}`TauCeti.DynkinType.diagramRootPerm_simpleIndex`. Passing to pullbacks is
an antihomomorphism, so the two orientations differ by an inverse, and
{name}`TauCeti.GraphTwistedIndex.datumGraphAut` is the inverse of the isogeny the pinned $`\gamma`
induces. The graph factor here is therefore
{forward_lean (ns := TauCeti.GraphTwistedIndex)}`datumGraphAut⁻¹`, and
{forward}`TauCeti.GraphTwistedIndex.datumSteinberg_root_weightMap_simpleIndex` carries the root at a
Bourbaki-numbered simple index to $`q` times the root at the image of that index under
$`\sigma^{-1}`, which is what the pullback of $`\gamma \circ \operatorname{Frob}_q` does.

Taking the inverse costs nothing that
{forward_lean (ns := TauCeti.GraphTwistedIndex)}`datumGraphAut` was carrying. Its order relation
{name}`TauCeti.GraphTwistedIndex.datumGraphAut_pow_twistOrder` is the $`\gamma^2 = 1` and
$`\gamma^3 = 1` of the graph factor, and an inverse has the same order, so the graph factor used
here satisfies it too. The distinction is invisible on $`{}^2A_n`, $`{}^2D_n` and $`{}^2E_6`, whose
diagram permutation is an involution, and is visible only on $`{}^3D_4`, where the two orientations
name the two trialities.

The construction separates the families in the way the classification list needs: by
{forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_iff` the Steinberg map of an
index degenerates to its Frobenius exactly on the nine untwisted families, so $`{}^2A_n(q)`,
$`{}^2D_n(q)`, $`{}^2E_6(q)` and $`{}^3D_4(q)` receive maps that no untwisted index receives.

## Main definitions

* {forward}`TauCeti.GraphTwistedIndex.datumSteinberg`: the root-datum shadow of the Steinberg map
  $`\gamma \circ \operatorname{Frob}_q`.

## Main results

* {name}`TauCeti.RootPairingIsogeny.comp_smulId` and
  {name}`TauCeti.RootPairingIsogeny.comp_ofEquiv_smulId_eq_iff` (in the isogeny file): every isogeny
  intertwines scaling on its source with scaling on its target, which is the general form of the
  required relation, and an automorphism factor survives that scaling unless it is trivial.
* {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_comp`:
  $`\gamma \circ \operatorname{Frob}_q = \operatorname{Frob}_q \circ \gamma`.
* {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_root_weightMap` and
  {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_root_weightMap_simpleIndex`: the Steinberg map
  multiplies the root at each index by $`q` and moves it along the inverse of
  {name}`TauCeti.DynkinType.diagramRootPerm`, which on a Bourbaki-numbered simple root is the
  inverse of the index's own pinned diagram permutation.
* {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_iff` and
  {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_iff_twistOrder`: it is the
  plain Frobenius exactly on the untwisted families, equivalently exactly when the twist order is
  one.
* {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_pow_twistOrder_eq_smulId`: its twist-order
  power is the Frobenius $`\operatorname{Frob}_{q^e}`, which is the order relation of the graph
  factor read on the Steinberg map.

## Related declarations and references

The Steinberg map of the untwisted families is $`\operatorname{Frob}_q`, and that of $`{}^2A`,
$`{}^2D`, $`{}^2E_6` and $`{}^3D_4` is $`\gamma \circ \operatorname{Frob}_q`, with relations
$`\gamma^2 = 1`, $`\gamma^3 = 1` and "$`\gamma` commutes with $`\operatorname{Frob}_q`". The order
relations are already {name}`TauCeti.GraphTwistedIndex.datumGraphAut_pow_twistOrder`; the
commutation is proved here. The group layer,
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Unimodular")}`TauCeti.ValidLieTypeIndex.steinberg`
and the equations $`\gamma (x_{\alpha}(t)) = x_{\gamma \alpha}(t)` and
$`\operatorname{Frob}_q(x_{\alpha}(t)) = x_{\alpha}(t^q)` on the root subgroups of the pinned
ambient group, is not built here, and nothing in this file uses a group scheme or its points: the
pinned diagram permutations and their root-datum shadows are convention material that needs no
carrier. This file stands to the graph-twisted families as
{module}`TauCeti.GroupTheory.SpecificGroups.CFSG.RootDatumAutomorphism` stands to the graph
automorphism alone.

The conventions follow R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS 80
(1968), §11, and R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex
Characters*, §1.17.
-/

public section

namespace TauCeti

namespace GraphTwistedIndex

variable (d : GraphTwistedIndex)

noncomputable section

/-- *The root-datum Steinberg map of a graph-twisted index*: the isogeny induced by
$`\gamma \circ \operatorname{Frob}_q`, the pinned graph automorphism after the $`q`-power Frobenius.
The graph factor is {lean}`TauCeti.GraphTwistedIndex.datumGraphAut⁻¹` and not {name}`datumGraphAut`
itself, because an isogeny carries its weight map contravariantly, as the pullback on characters,
while {name}`datumGraphAut` is covariant in the diagram permutation; the module docstring sets that
out. On the nine untwisted families the graph automorphism is trivial and this is the Frobenius
itself, by {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_iff`. -/
def datumSteinberg :
    RootPairingIsogeny (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid)
      (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid) :=
  (RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹).comp d.val.datumFrobenius

/-- *The defining equation of the root-datum Steinberg map.* The body of {name}`datumSteinberg` is
not exposed, so this is what exhibits it as the graph automorphism after the Frobenius, in that
order; {forward}`TauCeti.GraphTwistedIndex.datumSteinberg_eq_datumFrobenius_comp` is the same map in
the other order. -/
theorem datumSteinberg_def : d.datumSteinberg =
    (RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹).comp d.val.datumFrobenius := by
  rw [datumSteinberg]

/-- *The graph automorphism commutes with the Frobenius.* This is the second relation of the graph
factor of a graph-twisted Steinberg map, read on the pinned root datum: the composite is the
same whichever order the two factors are taken in. -/
theorem datumSteinberg_eq_datumFrobenius_comp :
    d.datumSteinberg =
      d.val.datumFrobenius.comp (RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹) := by
  rw [datumSteinberg_def, ValidLieTypeIndex.datumFrobenius_def]
  exact RootPairingIsogeny.comp_smulId (RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹) _

/-- The Steinberg map acts on the character lattice as multiplication by $`q` followed by the weight
map of the graph automorphism. -/
@[simp] theorem datumSteinberg_weightMap :
    d.datumSteinberg.weightMap =
      (d.datumGraphAut⁻¹).toHom.weightMap ∘ₗ (d.val.fieldOrder • LinearMap.id) := by
  rw [datumSteinberg_def, RootPairingIsogeny.comp_weightMap,
    RootPairingIsogeny.ofEquiv_weightMap, ValidLieTypeIndex.datumFrobenius_weightMap]

/-- The Steinberg map acts on the cocharacter lattice as the coweight map of the graph automorphism
followed by multiplication by $`q`. -/
@[simp] theorem datumSteinberg_coweightMap :
    d.datumSteinberg.coweightMap =
      (d.val.fieldOrder • LinearMap.id) ∘ₗ (d.datumGraphAut⁻¹).toHom.coweightMap := by
  rw [datumSteinberg_def, RootPairingIsogeny.comp_coweightMap,
    RootPairingIsogeny.ofEquiv_coweightMap, ValidLieTypeIndex.datumFrobenius_coweightMap]

/-- The Steinberg map permutes the pinned root enumeration by the inverse of the permutation
{name}`TauCeti.DynkinType.diagramRootPerm` that the index's diagram permutation induces, the inverse
being the pullback orientation the module docstring fixes. -/
@[simp] theorem datumSteinberg_indexEquiv :
    d.datumSteinberg.indexEquiv =
      (DynkinType.diagramRootPerm d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry)⁻¹ := by
  rw [datumSteinberg_def, RootPairingIsogeny.comp_indexEquiv, RootPairingIsogeny.ofEquiv_indexEquiv,
    ValidLieTypeIndex.datumFrobenius_indexEquiv, Equiv.refl_trans,
    datumGraphAut_def]
  simp only [RootPairing.Equiv.indexEquiv_inv, RootPairing.Equiv.indexHom_apply,
    DynkinType.diagramAut_indexEquiv]

/-- Every root is rescaled by the Frobenius parameter, uniformly: the graph automorphism moves
roots without rescaling them, so the composite has the constant exponent of the Frobenius. -/
@[simp] theorem datumSteinberg_exponent (k : Fin d.val.dynkinType.numRoots) :
    d.datumSteinberg.exponent k = (d.val.fieldOrder : ℤ) := by
  rw [datumSteinberg_def, RootPairingIsogeny.comp_exponent,
    ValidLieTypeIndex.datumFrobenius_exponent, RootPairingIsogeny.ofEquiv_exponent, mul_one]

/-- *The Steinberg map on roots*: it sends the root at {lean}`k` to $`q` times the root at the image
of {lean}`k` under the induced permutation of the root enumeration. That permutation is the motion
of the pinned root indices under the pullback of $`\gamma \circ \operatorname{Frob}_q`, which is why
the inverse appears. -/
theorem datumSteinberg_root_weightMap (k : Fin d.val.dynkinType.numRoots) :
    d.datumSteinberg.weightMap
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).root k) =
      (d.val.fieldOrder : ℤ) •
        (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).root
          ((DynkinType.diagramRootPerm d.val.dynkinType_valid
            d.diagramPerm_mem_diagramSymmetry)⁻¹ k) := by
  rw [d.datumSteinberg.root_weightMap, datumSteinberg_exponent, datumSteinberg_indexEquiv,
    Int.cast_id]

/-- *The Steinberg map on the Bourbaki-numbered simple roots*, where the induced permutation of the
root enumeration is the inverse of the index's own pinned diagram permutation. The graph-twisted
convention is the motion $`\alpha_i \mapsto \alpha_{\sigma i}` of the pinned simple root subgroups;
pulling back along $`\gamma` turns that into $`\sigma^{-1}` here. -/
theorem datumSteinberg_root_weightMap_simpleIndex (i : Fin d.val.rank) :
    d.datumSteinberg.weightMap
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).root
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) =
      (d.val.fieldOrder : ℤ) •
        (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).root
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.diagramPerm⁻¹ i)) := by
  have h : (DynkinType.diagramRootPerm d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry)⁻¹
      (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) =
      d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.diagramPerm⁻¹ i) := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, DynkinType.diagramRootPerm_simpleIndex,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [datumSteinberg_root_weightMap, h]

/-- *The Steinberg map is the plain Frobenius exactly on the untwisted families.* The forward
direction is what makes the four graph-twisted families genuinely twisted: no untwisted index
receives the same root-datum map. -/
@[simp] theorem datumSteinberg_eq_datumFrobenius_iff :
    d.datumSteinberg = d.val.datumFrobenius ↔ d.diagramPerm = 1 := by
  rw [datumSteinberg_def, ValidLieTypeIndex.datumFrobenius_def,
    RootPairingIsogeny.comp_ofEquiv_smulId_eq_iff, inv_eq_one, datumGraphAut_def]
  exact DynkinType.diagramAut_eq_one_iff _ _

/-- *The Steinberg map is the plain Frobenius exactly when the family name carries no
superscript*, since the twist order of a graph-twisted index is the order of its diagram
permutation. -/
theorem datumSteinberg_eq_datumFrobenius_iff_twistOrder :
    d.datumSteinberg = d.val.datumFrobenius ↔ d.twistOrder = 1 := by
  rw [datumSteinberg_eq_datumFrobenius_iff, ← orderOf_diagramPerm d, orderOf_eq_one_iff]

/-- *The order relation of the graph-twisted Steinberg map*: raising
$`\gamma \circ \operatorname{Frob}_q` to the twist order returns the Frobenius of the field of that
degree, $`\operatorname{Frob}_{q^e}`. It is the analogue of $`\gamma^2 = 1` and $`\gamma^3 = 1` read
on the Steinberg map itself rather than on its graph factor. On an untwisted family the twist order
is $`1` and this is the definition of the Frobenius.
-/
theorem datumSteinberg_pow_twistOrder_eq_smulId :
    d.datumSteinberg ^ d.twistOrder =
      RootPairingIsogeny.smulId _ (d.val.val.fieldOrderPNat ^ d.twistOrder) := by
  -- the power splits over the two factors because a scaling is central,
  have hcomm : Commute (RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹)
      (RootPairingIsogeny.smulId
        (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid) d.val.val.fieldOrderPNat)
            :=
    (RootPairingIsogeny.commute_smulId _ _ _).symm
  -- and the graph factor is annihilated by the twist order.
  have hgraph : RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹ ^ d.twistOrder = 1 := by
    rw [← RootPairingIsogeny.ofEquiv_pow, inv_pow, datumGraphAut_pow_twistOrder, inv_one,
      RootPairingIsogeny.ofEquiv_one, ← RootPairingIsogeny.one_def]
  calc d.datumSteinberg ^ d.twistOrder
      = RootPairingIsogeny.ofEquiv d.datumGraphAut⁻¹ ^ d.twistOrder *
          RootPairingIsogeny.smulId _ d.val.val.fieldOrderPNat ^ d.twistOrder := by
        rw [datumSteinberg_def, ValidLieTypeIndex.datumFrobenius_def, ← RootPairingIsogeny.mul_def,
          hcomm.mul_pow]
    _ = RootPairingIsogeny.smulId _ (d.val.val.fieldOrderPNat ^ d.twistOrder) := by
        rw [hgraph, one_mul, RootPairingIsogeny.smulId_pow]

end

end GraphTwistedIndex

end TauCeti
