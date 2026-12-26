/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RepresentationRing.Restriction
public import TauCeti.RepresentationTheory.FDRep.External
import scripts.DocRoles

set_option doc.verso true

/-!
# The external tensor product of representation rings

For monoids $`G` and $`H` over a field $`k`, the external tensor product $`V \boxtimes W` of a
finite-dimensional representation $`V` of $`G` and a representation $`W` of $`H` is the
representation of $`G \times H` on $`V \otimes W` in which $`(g, h)` acts by
$`\rho_V g \otimes \rho_W h` ({name}`Representation.externalTensor`). It is the tensor product, over
$`G \times H`, of the pullbacks of $`V` and $`W` along the two projections. This file passes it to
the representation rings of {module}`TauCeti.RepresentationTheory.RepresentationRing.Basic`, as the
biadditive map

{forward}`TauCeti.repRingExternalTensor` $`k` $`G` $`H`, an additive map from $`R(G)` to additive
maps from $`R(H)` to $`R(G \times H)`,

$`x \boxtimes y = \operatorname{res}_{\mathrm{pr}_1}(x) \cdot \operatorname{res}_{\mathrm{pr}_2}(y)`,
the product in $`R(G \times H)` of the restrictions along the two projections
({name}`TauCeti.repRingRes`). On classes it is the class of the external tensor product of
representations ({forward}`TauCeti.repRingExternalTensor_of_of`), through the comparison
{name}`FDRep.externalTensorIso` of {module}`TauCeti.RepresentationTheory.FDRep.External`. Since
restrictions are ring homomorphisms, it is compatible with the ring structures,
$`(x \cdot x') \boxtimes (y \cdot y') = (x \boxtimes y) \cdot (x' \boxtimes y')` and
$`1 \boxtimes 1 = 1`, with restriction along products of homomorphisms,
$`\operatorname{res}_{\varphi \times \psi}(x \boxtimes y) = \operatorname{res}_\varphi(x) \boxtimes \operatorname{res}_\psi(y)`,
and it recovers the product of $`R(G)` along the diagonal,
$`\operatorname{res}_\Delta(x \boxtimes y) = x \cdot y`. Its character at $`(g, h)` is the product
of the characters at $`g` and at $`h`.

The external tensor product of representation rings is the coefficient map of the external product
of equivariant K-theory and of the multiplicativity of the equivariant index, where the index of
the external product of a $`G`-equivariant and an $`H`-equivariant elliptic operator is the external
product of their indices in $`R(G \times H)`.

## Main definitions

* {forward}`TauCeti.repRingExternalTensor`: the external tensor product from $`R(G)` and $`R(H)` to
  $`R(G \times H)`.

## Main statements

* {forward}`TauCeti.repRingExternalTensor_of_of`: $`[V] \boxtimes [W]` is the class of the external
  tensor product.
* {forward}`TauCeti.repRingExternalTensor_mul_mul` and
  {forward}`TauCeti.repRingExternalTensor_one_one`: compatibility with the ring structures.
* {forward}`TauCeti.repRingRes_prodMap_repRingExternalTensor`: restriction along
  $`\varphi \times \psi`.
* {forward}`TauCeti.repRingRes_prod_id_id_repRingExternalTensor`: restriction along the diagonal is
  the product of $`R(G)`.
* {forward}`TauCeti.repRingCharacter_repRingExternalTensor_apply`: the character at $`(g, h)` is
  $`\chi_x(g) \chi_y(h)`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Springer GTM 42 (1977), §3.2, for the
  external tensor product of representations of a product group and its character.
* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §2, for the representation ring
  $`R(G)` as the coefficient ring of equivariant K-theory.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v v' w w'

variable {k : Type u} [Field k] {G : Type v} {H : Type v'} [Monoid G] [Monoid H]

variable (k G H) in
/-- *The external tensor product of representation rings*, the biadditive map from $`R(G)` and
$`R(H)` to $`R(G \times H)` sending $`(x, y)` to the product in $`R(G \times H)` of the restrictions
of $`x` and $`y` along the two projections. On classes of representations it is the class of their
external tensor product ({forward}`TauCeti.repRingExternalTensor_of_of`). -/
noncomputable def repRingExternalTensor : repRing k G →+ repRing k H →+ repRing k (G × H) :=
  (AddMonoidHom.mul.comp (repRingRes k (MonoidHom.fst G H)).toAddMonoidHom).compl₂
    (repRingRes k (MonoidHom.snd G H)).toAddMonoidHom

/-- The external tensor product is the product of the restrictions along the two projections. -/
theorem repRingExternalTensor_apply (x : repRing k G) (y : repRing k H) :
    repRingExternalTensor k G H x y =
      repRingRes k (MonoidHom.fst G H) x * repRingRes k (MonoidHom.snd G H) y :=
  (rfl)

/-- The external tensor product of the classes of two representations is the class of their external
tensor product: the pullbacks of {lean}`V` and {lean}`W` along the two projections, tensored over
$`G \times H`, are the representation $`(g, h) \mapsto \rho_V g \otimes \rho_W h` on $`V \otimes W`.
-/
@[simp]
theorem repRingExternalTensor_of_of (V : FDRep k G) (W : FDRep k H) :
    repRingExternalTensor k G H (SplitK0.of V) (SplitK0.of W) =
      SplitK0.of (FDRep.of (Representation.externalTensor V.ρ W.ρ)) := by
  rw [repRingExternalTensor_apply, repRingRes_of, repRingRes_of, SplitK0.of_mul_of]
  exact SplitK0.of_congr (FDRep.externalTensorIso V W)

/-- *The external tensor product is multiplicative* in both variables at once:
$`(x \cdot x') \boxtimes (y \cdot y') = (x \boxtimes y) \cdot (x' \boxtimes y')`. -/
theorem repRingExternalTensor_mul_mul (x x' : repRing k G) (y y' : repRing k H) :
    repRingExternalTensor k G H (x * x') (y * y') =
      repRingExternalTensor k G H x y * repRingExternalTensor k G H x' y' := by
  simp only [repRingExternalTensor_apply, map_mul]
  ring

/-- The external tensor product of the units is the unit: the external tensor product of two
trivial lines is the trivial line. -/
@[simp]
theorem repRingExternalTensor_one_one : repRingExternalTensor k G H 1 1 = 1 := by
  simp [repRingExternalTensor_apply]

/-- *Restriction along a product of homomorphisms*: restricting $`x \boxtimes y` along
$`\varphi \times \psi` is the external tensor product of the restrictions of {lean}`x` along
{lean}`φ` and of {lean}`y` along {lean}`ψ`. -/
theorem repRingRes_prodMap_repRingExternalTensor {G' : Type w} {H' : Type w'} [Monoid G']
    [Monoid H'] (φ : G' →* G) (ψ : H' →* H) (x : repRing k G) (y : repRing k H) :
    repRingRes k (φ.prodMap ψ) (repRingExternalTensor k G H x y) =
      repRingExternalTensor k G' H' (repRingRes k φ x) (repRingRes k ψ y) := by
  have hfst : (MonoidHom.fst G H).comp (φ.prodMap ψ) = φ.comp (MonoidHom.fst G' H') :=
    MonoidHom.ext fun _ ↦ rfl
  have hsnd : (MonoidHom.snd G H).comp (φ.prodMap ψ) = ψ.comp (MonoidHom.snd G' H') :=
    MonoidHom.ext fun _ ↦ rfl
  simp only [repRingExternalTensor_apply, map_mul, ← RingHom.comp_apply, ← repRingRes_comp, hfst,
    hsnd]

/-- *Along the diagonal the external tensor product is the product*: restricting $`x \boxtimes y`
along $`g \mapsto (g, g)` gives $`x \cdot y`, as the internal tensor product of two representations
of {lean}`G` is the restriction of their external tensor product to the diagonal. -/
@[simp]
theorem repRingRes_prod_id_id_repRingExternalTensor (x y : repRing k G) :
    repRingRes k ((MonoidHom.id G).prod (MonoidHom.id G)) (repRingExternalTensor k G G x y) =
      x * y := by
  simp only [repRingExternalTensor_apply, map_mul, ← RingHom.comp_apply, ← repRingRes_comp,
    MonoidHom.fst_comp_prod, MonoidHom.snd_comp_prod, repRingRes_id, RingHom.id_apply]

/-- *The character of an external tensor product* at $`(g, h)` is the product of the characters
at $`g` and at $`h`. -/
@[simp]
theorem repRingCharacter_repRingExternalTensor_apply (x : repRing k G) (y : repRing k H)
    (p : G × H) :
    repRingCharacter k (G × H) (repRingExternalTensor k G H x y) p =
      repRingCharacter k G x p.1 * repRingCharacter k H y p.2 := by
  simp [repRingExternalTensor_apply]

end TauCeti
