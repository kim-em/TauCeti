/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Ample classes in the kernel of the Mumford correspondence

Let $`G` be a group scheme proper over $`S`. A class $`c` in the kernel of the normalized Mumford
correspondence $`\operatorname{mumfordClass}(G)` satisfies $`[-1]^*c = c^{-1} \cdot \pi^*(e^*c)^2`
({name}`TauCeti.GroupScheme.pullback_zpow_id_of_mem_ker_mumfordClass`), so $`c \cdot [-1]^*c` is
pulled back from $`S`. If $`c` is ample, so is $`[-1]^*c`, inversion being an isomorphism, and hence
so is their product. A proper morphism along which some class of the target pulls back to an ample
class is finite ({name}`AlgebraicGeometry.Scheme.Hom.isFinite_of_isAmple_pullback`). Therefore $`G`
is finite over $`S`
({forward}`TauCeti.GroupScheme.isFinite_hom_of_isAmple_of_mem_ker_mumfordClass`), so a proper group
scheme that is not finite over $`S` carries no ample class in the kernel of the Mumford
correspondence.

The same holds for subgroups of the kernel $`K(c)` of the Mumford map $`\varphi_c`. If
$`f : H \longrightarrow G` is an affine homomorphism from a proper group scheme $`H`, for instance a
closed immersion, and $`f` lies in $`K(c)(H)`, then $`f^*c` lies in the kernel of the Mumford
correspondence of $`H`; if $`c` is ample, so is $`f^*c`, and so $`H` is finite over $`S`
({forward}`TauCeti.GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel`). This is the step of
Mumford's proof that $`K(L)` is finite for ample $`L`, so that $`\varphi_L` is an isogeny: a
positive-dimensional abelian subvariety inside $`K(L)` would carry the restriction of $`L`, which is
ample and algebraically trivial on it.

## Main results

* {forward}`TauCeti.GroupScheme.isFinite_hom_of_isAmple_of_mem_ker_mumfordClass`: a proper group
  scheme with an ample class in the kernel of the Mumford correspondence is finite over the base.
* {forward}`TauCeti.GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel`: a proper group scheme
  with an affine homomorphism into the kernel $`K(c)` of an ample class $`c` is finite over the
  base.

## References

* D. Mumford, _Abelian Varieties_, §6, Application 1 ($`K(L)` is finite for ample $`L`), and §8,
  (iv) ($`[-1]^*L \cong L^{-1}` for $`L \in \operatorname{Pic}^0`).
* J. S. Milne, _Abelian Varieties_ (2008), I, Proposition 8.1.
* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG), for the finiteness
  criterion through an ample pullback.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- *Ample classes in the kernel of the Mumford correspondence.* A group scheme {lean}`G` proper
over {lean}`S` that carries an ample line-bundle class {lean}`c` with
$`m^*c \cdot \pi^*e^*c = p_1^*c \cdot p_2^*c` is finite over {lean}`S`. Over a field, the trivial
class of a positive-dimensional abelian variety shows that ampleness cannot be dropped. -/
theorem isFinite_hom_of_isAmple_of_mem_ker_mumfordClass [IsProper G.hom]
    {c : LineBundleClass G.left} (ha : c.IsAmple) (hc : c ∈ (mumfordClass G).ker) :
    IsFinite G.hom := by
  have hinv := pullback_zpow_id_of_mem_ker_mumfordClass hc (-1)
  rw [zpow_neg_one, ← GrpObj.inv_eq_inv] at hinv
  have : IsIso ι[G].left := (Over.forget S).map_isIso ι[G]
  -- `c · [-1]^*c` is ample, and it is the class `π^*(e^*c)²` pulled back from `S`.
  have hmul := ha.mul ((LineBundleClass.isAmple_pullback_iff_of_isIso ι[G].left c).mpr ha)
  rw [hinv, zpow_neg_one, mul_inv_cancel_left, ← LineBundleClass.pullback_zpow] at hmul
  exact G.hom.isFinite_of_isAmple_pullback hmul

/-- *Subgroups of $`K(c)` for an ample class {lean}`c` are finite.* Let $`f : H \longrightarrow G`
be a homomorphism of group schemes over {lean}`S` whose underlying morphism is affine, for instance
a closed immersion, with {lean}`H` proper over {lean}`S`. If {lean}`f`, as an {lean}`H`-point of
{lean}`G`, lies in the kernel $`K(c)(H)` of the pairing of an ample class {lean}`c`, then {lean}`H`
is finite over {lean}`S`. -/
theorem isFinite_hom_of_isAmple_of_mem_pairingKernel {H : Over S} [GrpObj H] [IsProper H.hom]
    (f : H ⟶ G) [IsMonHom f] [IsAffineHom f.left] {c : LineBundleClass G.left}
    (ha : c.IsAmple) (hf : f ∈ LineBundleClass.pairingKernel c H) : IsFinite H.hom := by
  have hid : 𝟙 H ∈ LineBundleClass.pairingKernel (LineBundleClass.pullback f.left c) H :=
    comap_pairingKernel_le_pairingKernel_pullback f c H (by
      rwa [Subgroup.mem_comap, IsMonHom.monoidHom_apply, Category.id_comp])
  rw [mem_pairingKernel_iff_pullback_mumfordClass, id_whiskerRight, Over.id_left,
    LineBundleClass.pullback_id] at hid
  exact isFinite_hom_of_isAmple_of_mem_ker_mumfordClass (ha.pullback f.left) hid

end TauCeti.GroupScheme
