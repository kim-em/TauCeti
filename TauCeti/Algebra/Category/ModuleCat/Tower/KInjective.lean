/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of towers of complexes of modules as K-injective replacements

Let $`C_0 \leftarrow C_1 \leftarrow C_2 \leftarrow \cdots` be a tower of cochain complexes of
$`R`-modules indexed by $`\mathbb{Z}`. If every $`C_n` is K-injective and every transition chain map
$`C_{n+1} \to C_n` is a split epimorphism in each degree, then the limit complex $`\lim C` is
K-injective ({forward}`TauCeti.ComplexTower.isKInjective_limComplex`). The proof uses the sequence
$`0 \to \lim C \to \prod_n C_n \to \prod_n C_n \to 0` formed by the inclusion and the shift
$`\delta(x)_n = x_n - \varphi_n(x_{n+1})` ({name}`TauCeti.ComplexTower.shortComplex`). The product
complex is K-injective as a product of K-injective complexes, and when the transitions are split in
each degree, so is the shift, so this sequence is split short exact in every degree. The first term
of such a sequence with K-injective second and third terms is K-injective.

On the homology side, the matching statement that a cone whose legs are eventually isomorphisms on
homology in each degree induces a quasi-isomorphism into the limit complex is
{name}`TauCeti.ComplexTower.quasiIso_isLimitLimComplexCone_lift`, next to the Milnor sequence.

Together these are the limit step of Spaltenstein's construction of K-injective replacements of
unbounded complexes of modules: a replacement of a complex $`K` is the limit of a tower of
K-injective replacements of the truncations $`\tau^{\ge -n} K`, chosen with degreewise split
surjective transitions. In degree $`j`, the truncation map $`K \to \tau^{\ge -n} K` induces an
isomorphism on homology as soon as $`-n \le j`.

## Main declarations

* {forward}`TauCeti.ComplexTower.isKInjective_productComplex`: the product complex of a tower of
  K-injective complexes is K-injective.
* {forward}`TauCeti.ComplexTower.isKInjective_limComplex`: the limit complex of a tower of
  K-injective complexes with degreewise split epimorphic transitions is K-injective.

## References

* N. Spaltenstein, _Resolutions of unbounded complexes_, Compositio Math. 65 (1988), 121–154.
* Stacks Project, _Derived Categories_, the section on K-injective complexes.
-/

public section

namespace TauCeti

namespace ComplexTower

open CategoryTheory Limits Opposite

universe v u

variable {R : Type u} [Ring R] (C : ComplexTower.{v} R (ComplexShape.up ℤ))

/-- The product complex of a tower of K-injective cochain complexes of modules is K-injective. -/
theorem isKInjective_productComplex [∀ n, CochainComplex.IsKInjective (C.obj (op n))] :
    CochainComplex.IsKInjective C.productComplex :=
  CochainComplex.isKInjective_of_isLimit_fan C.isLimitProductComplexFan

/-- *Limits of towers of K-injective complexes.* If every complex of a tower of cochain
complexes of modules is K-injective, and every transition chain map $`C_{n+1} \to C_n` is a split
epimorphism in each degree, then the limit complex of the tower is K-injective. -/
theorem isKInjective_limComplex [∀ n, CochainComplex.IsKInjective (C.obj (op n))]
    (hC : ∀ (n : ℕ) (p : ℤ), IsSplitEpi ((C.map (homOfLE (Nat.le_succ n)).op).f p)) :
    CochainComplex.IsKInjective C.limComplex := by
  have : CochainComplex.IsKInjective C.shortComplex.X₂ := C.isKInjective_productComplex
  have : CochainComplex.IsKInjective C.shortComplex.X₃ := C.isKInjective_productComplex
  have hδ (p : ℤ) : IsSplitEpi (ModuleCat.ofHom (C.term p).shift) :=
    (C.term p).isSplitEpi_shift fun n ↦ hC n p
  -- The shift is surjective, so `lim → ∏ → ∏` is short exact, hence short exact in each degree;
  -- since the shift has a section in each degree, it splits there.
  have hS := C.shortComplex_shortExact fun p ↦
    (ModuleCat.epi_iff_surjective (ModuleCat.ofHom (C.term p).shift)).1 inferInstance
  let S (p : ℤ) := C.shortComplex.map (HomologicalComplex.eval _ _ p)
  have hSp (p : ℤ) : (S p).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS p
  have hg (p : ℤ) : (S p).g = ModuleCat.ofHom (C.term p).shift := by
    ext : 1
    rw [ShortComplex.map_g, shortComplex_g]
    -- `eval p` sends a chain map to its component in degree `p`.
    exact C.productComplexShift_f_hom p
  exact CochainComplex.isKInjective_X₁_of_degreewiseSplit C.shortComplex fun p ↦
    ShortComplex.Splitting.ofExactOfSection (S p) (hSp p).exact
      (hδ p).exists_splitEpi.some.section_ (by rw [hg]; exact (hδ p).exists_splitEpi.some.id)
      (hSp p).mono_f

end ComplexTower

end TauCeti
