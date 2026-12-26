/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.ProjectiveResolution
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Average
import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The finiteness types $`\mathrm{FP}_n`, $`\mathrm{FP}` and $`\mathrm{FL}` of a group

Let $`G` be a group and $`R` a commutative ring. How economically the trivial module $`R` can be
resolved over the group ring $`R[G]` measures the finiteness of $`G`:

* $`G` is _of type $`\mathrm{FP}_n` over $`R`_, for $`n \in \mathbb{N}_\infty`, when $`R` is
  $`n`-pseudocoherent over $`R[G]`: it has a resolution $`\cdots \to F_1 \to F_0 \to R \to 0` by
  finitely generated free $`R[G]`-modules which is exact at $`R, F_0, \ldots, F_{n-1}`. Type
  $`\mathrm{FP}_\infty` is type $`\mathrm{FP}_\top`.
* $`G` is _of type $`\mathrm{FP}` over $`R`_ when $`R` has a resolution of finite length by finitely
  generated projective $`R[G]`-modules.
* $`G` is _of type $`\mathrm{FL}` over $`R`_ when $`R` has a resolution of finite length by finitely
  generated free $`R[G]`-modules.

The index of $`\mathrm{FP}_n` is that of pseudocoherence: every group is of type $`\mathrm{FP}_0`,
since $`R` is a cyclic $`R[G]`-module, and type $`\mathrm{FP}_1` says that $`R` is finitely
presented over $`R[G]`. These types are the finiteness conditions of the homological theory of
groups, in which $`H^k(G, M)` is $`\operatorname{Ext}^k_{R[G]}(R, M)`: finiteness of a resolution of
$`R` is finiteness of the complexes computing group cohomology.

This file defines the three types, proves the implications
$`\mathrm{FL} \Rightarrow \mathrm{FP} \Rightarrow \mathrm{FP}_\infty \Rightarrow \mathrm{FP}_n \Rightarrow \mathrm{FP}_m`
for $`m \le n`, their invariance under isomorphisms of groups, and the characterization of type
$`\mathrm{FP}` by type $`\mathrm{FP}_\infty` and finite projective dimension. It also gives the
basic examples: the trivial group, every group over the zero ring, and an infinite cyclic group are
of type $`\mathrm{FL}`; a finite group is of type $`\mathrm{FP}_\infty` over every noetherian ring,
and of type $`\mathrm{FP}` over every ring in which its order is invertible.

## Main definitions

* {forward}`TauCeti.IsOfTypeFPn` applied to $`R`, $`G` and $`n`: $`G` is of type $`\mathrm{FP}_n`
  over $`R`.
* {forward}`TauCeti.IsOfTypeFP` applied to $`R` and $`G`: $`G` is of type $`\mathrm{FP}` over $`R`.
* {forward}`TauCeti.IsOfTypeFL` applied to $`R` and $`G`: $`G` is of type $`\mathrm{FL}` over $`R`.

## Main results

* {forward}`TauCeti.isOfTypeFPn_zero`: every group is of type $`\mathrm{FP}_0`.
* {forward}`TauCeti.isOfTypeFPn_one_iff_fg`: over a nontrivial ring, type $`\mathrm{FP}_1` is finite
  generation, using {name}`TauCeti.MonoidAlgebra.ker_augmentation_fg_iff`.
* {forward}`TauCeti.isOfTypeFPn_top_iff`: type $`\mathrm{FP}_\infty` is type $`\mathrm{FP}_n` for
  every $`n : \mathbb{N}`.
* {forward}`TauCeti.IsOfTypeFL.isOfTypeFP`, {forward}`TauCeti.IsOfTypeFP.isOfTypeFPn`: type
  $`\mathrm{FL}` implies type $`\mathrm{FP}`, which implies type $`\mathrm{FP}_n` for every $`n`.
* {forward}`TauCeti.isOfTypeFP_iff_isOfTypeFPn_top_and_hasProjectiveDimensionLE`: type
  $`\mathrm{FP}` is type $`\mathrm{FP}_\infty` together with finite projective dimension of the
  trivial module.
* {forward}`CategoryTheory.ProjectiveResolution.isOfTypeFPn`: a projective resolution of the trivial
  representation whose terms in degrees at most $`n` are finitely generated over the group ring
  makes $`G` of type $`\mathrm{FP}_n`.
* {forward}`TauCeti.IsOfTypeFPn.of_mulEquiv`, {forward}`TauCeti.IsOfTypeFP.of_mulEquiv`,
  {forward}`TauCeti.IsOfTypeFL.of_mulEquiv`: the types are invariant under isomorphisms of groups.
* {forward}`TauCeti.isOfTypeFL_of_subsingleton`, {forward}`TauCeti.isOfTypeFL_of_subsingleton_ring`,
  {forward}`TauCeti.isOfTypeFL_of_forall_mem_zpowers`: the trivial group, every group over the zero
  ring, and an infinite cyclic group are of type $`\mathrm{FL}`; in particular $`\mathbb{Z}` is,
  over every ring $`R` in {lean}`Type` ({forward}`TauCeti.isOfTypeFL_multiplicative_int`).
* {forward}`TauCeti.isOfTypeFPn_top_of_finite`: a finite group is of type $`\mathrm{FP}_\infty` over
  a noetherian ring.
* {forward}`TauCeti.isOfTypeFP_of_invertible`: a finite group whose order is invertible in $`R` is
  of type $`\mathrm{FP}` over $`R`.

## References

* R. Bieri and B. Eckmann, _Finiteness properties of duality groups_, Comment. Math. Helv. 49
  (1974), §3.3.
* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter I, §4 and Chapter VIII, §§4–6.
-/

public section

open LinearMap

namespace TauCeti

universe u

section Definitions

variable (R G : Type u) [CommRing R] [Group G]

/-- {lean}`G` is _of type $`\mathrm{FP}_n` over {lean}`R`_, for $`n \in \mathbb{N}_\infty`: the
trivial module {lean}`R` is {lean}`n`-pseudocoherent over the group ring $`R[G]`. For
$`n : \mathbb{N}` this says that {lean}`R` has a resolution $`\cdots \to F_1 \to F_0 \to R \to 0` by
finitely generated free $`R[G]`-modules which is exact at $`R, F_0, \ldots, F_{n-1}`. So type
$`\mathrm{FP}_0` holds for every group ({forward}`TauCeti.isOfTypeFPn_zero`), type $`\mathrm{FP}_1`
says that {lean}`R` is finitely presented over $`R[G]`, and type $`\mathrm{FP}_\infty`, which is
type $`\mathrm{FP}_\top`, asks for a resolution by finitely generated free modules that is exact
everywhere (Bieri–Eckmann 1974, §3.3; Brown, _Cohomology of Groups_, VIII.5).
-/
def IsOfTypeFPn (n : ℕ∞) : Prop :=
  Huber.IsPseudoCoherentOver (MonoidAlgebra R G) (Representation.trivial R G R).asModule n

/-- {lean}`G` is _of type $`\mathrm{FP}` over {lean}`R`_: the trivial module {lean}`R` has a
resolution $`0 \to P_m \to \cdots \to P_0 \to R \to 0` of finite length by finitely generated
projective $`R[G]`-modules (Brown, _Cohomology of Groups_, VIII.6). -/
def IsOfTypeFP : Prop :=
  ∃ m : ℕ, Module.IsFPD (MonoidAlgebra R G) (Representation.trivial R G R).asModule m

/-- {lean}`G` is _of type $`\mathrm{FL}` over {lean}`R`_: the trivial module {lean}`R` has a
resolution $`0 \to F_m \to \cdots \to F_0 \to R \to 0` of finite length by finitely generated free
$`R[G]`-modules (Brown, _Cohomology of Groups_, VIII.6). -/
def IsOfTypeFL : Prop :=
  Module.HasFiniteFreeResolution (MonoidAlgebra R G) (Representation.trivial R G R).asModule

/-- Type $`\mathrm{FP}_n` unfolded: the trivial module is {lean}`n`-pseudocoherent over the group
ring. -/
theorem isOfTypeFPn_iff (n : ℕ∞) :
    IsOfTypeFPn R G n ↔
      Huber.IsPseudoCoherentOver (MonoidAlgebra R G) (Representation.trivial R G R).asModule n :=
  Iff.rfl

/-- Type $`\mathrm{FP}` unfolded: the trivial module is $`m`-fpd over the group ring for some $`m`.
-/
theorem isOfTypeFP_iff :
    IsOfTypeFP R G ↔
      ∃ m : ℕ, Module.IsFPD (MonoidAlgebra R G) (Representation.trivial R G R).asModule m :=
  Iff.rfl

/-- Type $`\mathrm{FL}` unfolded: the trivial module has a finite free resolution over the group
ring. -/
theorem isOfTypeFL_iff :
    IsOfTypeFL R G ↔
      Module.HasFiniteFreeResolution (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
  Iff.rfl

end Definitions

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞}

/-! ### Implications between the types -/

variable (R G) in
/-- *Every group is of type $`\mathrm{FP}_0`*: the trivial module is a cyclic $`R[G]`-module. -/
@[simp]
theorem isOfTypeFPn_zero : IsOfTypeFPn R G 0 :=
  Huber.IsPseudoCoherentOver.zero_iff.mpr
    (Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R G) _)

variable (R G) in
/-- Over a nontrivial coefficient ring, a group is of type $`\mathrm{FP}_1` if and only if it is
finitely generated (Brown, _Cohomology of Groups_, VIII.5). -/
theorem isOfTypeFPn_one_iff_fg [Nontrivial R] : IsOfTypeFPn R G 1 ↔ Group.FG G := by
  have hfp := Module.FinitePresentation.fg_ker_iff (Representation.augmentationToTrivial R G)
    (Representation.augmentationToTrivial_surjective R G)
  rw [isOfTypeFPn_iff, Huber.IsPseudoCoherentOver.one_iff, ← hfp,
    Representation.ker_augmentationToTrivial]
  exact MonoidAlgebra.ker_augmentation_fg_iff R

/-- A group of type $`\mathrm{FP}_n` is of type $`\mathrm{FP}_m` for every $`m \le n`. -/
theorem IsOfTypeFPn.mono {m : ℕ∞} (h : IsOfTypeFPn R G n) (hm : m ≤ n) : IsOfTypeFPn R G m :=
  Huber.IsPseudoCoherentOver.mono h hm

/-- *Type $`\mathrm{FP}_\infty` is type $`\mathrm{FP}_n` for every $`n : \mathbb{N}`.* -/
theorem isOfTypeFPn_top_iff : IsOfTypeFPn R G ⊤ ↔ ∀ n : ℕ, IsOfTypeFPn R G n :=
  Huber.IsPseudoCoherentOver.top_iff

/-- A group of type $`\mathrm{FP}` is of type $`\mathrm{FP}_n` for every $`n \in \mathbb{N}_\infty`,
in particular of type $`\mathrm{FP}_\infty`. -/
theorem IsOfTypeFP.isOfTypeFPn (h : IsOfTypeFP R G) (n : ℕ∞) : IsOfTypeFPn R G n :=
  have ⟨_, hm⟩ := h
  hm.isPseudoCoherentOver.mono le_top

/-- *A group of type $`\mathrm{FL}` is of type $`\mathrm{FP}`*: a finite free resolution is a finite
projective resolution. -/
theorem IsOfTypeFL.isOfTypeFP (h : IsOfTypeFL R G) : IsOfTypeFP R G :=
  have ⟨m, hm⟩ := (Module.hasFiniteFreeResolution_iff).mp h
  ⟨m, hm.isFPD⟩

/-- *Type $`\mathrm{FP}` is type $`\mathrm{FP}_\infty` with finite projective dimension.* {lean}`G`
is of type $`\mathrm{FP}` over {lean}`R` exactly when it is of type $`\mathrm{FP}_\infty` and the
trivial module has finite projective dimension over $`R[G]` (Bieri–Eckmann 1974, Proposition 3.2).
-/
theorem isOfTypeFP_iff_isOfTypeFPn_top_and_hasProjectiveDimensionLE :
    IsOfTypeFP R G ↔ IsOfTypeFPn R G ⊤ ∧
      ∃ m : ℕ, CategoryTheory.HasProjectiveDimensionLE
        (ModuleCat.of (MonoidAlgebra R G) (Representation.trivial R G R).asModule) m := by
  simp only [IsOfTypeFP, IsOfTypeFPn, Module.isFPD_iff_hasProjectiveDimensionLE]
  exact ⟨fun ⟨m, h, hm⟩ ↦ ⟨h, m, hm⟩, fun ⟨h, m, hm⟩ ↦ ⟨m, h, hm⟩⟩

/-! ### Invariance under isomorphisms of groups -/

section MulEquiv

variable {H : Type u} [Group H]

/-- *Type $`\mathrm{FP}_n` is invariant under isomorphisms of groups.* -/
theorem IsOfTypeFPn.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFPn R G n) : IsOfTypeFPn R H n :=
  Huber.IsPseudoCoherentOver.of_ringEquiv _ (Representation.trivialAsModuleSemilinearEquiv R R e) h

/-- *Type $`\mathrm{FP}` is invariant under isomorphisms of groups.* -/
theorem IsOfTypeFP.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFP R G) : IsOfTypeFP R H :=
  have ⟨m, hm⟩ := h
  ⟨m, hm.of_ringEquiv _ (Representation.trivialAsModuleSemilinearEquiv R R e)⟩

/-- *Type $`\mathrm{FL}` is invariant under isomorphisms of groups.* -/
theorem IsOfTypeFL.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFL R G) : IsOfTypeFL R H :=
  have ⟨m, hm⟩ := (Module.hasFiniteFreeResolution_iff).mp h
  (Module.hasFiniteFreeResolution_iff).mpr
    ⟨m, hm.of_ringEquiv _ (Representation.trivialAsModuleSemilinearEquiv R R e)⟩

end MulEquiv

/-! ### Examples -/

section Examples

variable (R G)

/-- *The trivial group is of type $`\mathrm{FL}`*: the trivial module is the group ring itself. -/
theorem isOfTypeFL_of_subsingleton [Subsingleton G] : IsOfTypeFL R G := by
  have hker : ker (Representation.augmentationToTrivial R G) = ⊥ := by
    simp [Representation.ker_augmentationToTrivial,
      TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one R (g := (1 : G))
        (Subsingleton.elim _ _), ← MonoidAlgebra.one_def]
  let e := LinearEquiv.ofBijective (Representation.augmentationToTrivial R G)
    ⟨ker_eq_bot.mp hker, Representation.augmentationToTrivial_surjective R G⟩
  exact (Module.hasFiniteFreeResolution_iff).mpr
    ⟨0, Module.hasFiniteFreeResolutionLE_zero.of_equiv e⟩

/-- *Over the zero ring every group is of type $`\mathrm{FL}`*: the trivial module is zero. -/
theorem isOfTypeFL_of_subsingleton_ring [Subsingleton R] : IsOfTypeFL R G :=
  have := (Representation.trivial R G R).asModuleEquiv.toEquiv.subsingleton
  have : Module.Finite (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
    Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  (Module.hasFiniteFreeResolution_iff).mpr ⟨0, Module.hasFiniteFreeResolutionLE_zero⟩

variable {R G}

/-- *An infinite cyclic group is of type $`\mathrm{FL}`*, with the resolution
$`0 \to R[G] \to R[G] \to R \to 0` whose first map is right multiplication by $`g - 1` for a
generator {lean}`g` (Brown, _Cohomology of Groups_, I.4, Example 1). -/
theorem isOfTypeFL_of_forall_mem_zpowers {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hg' : ¬IsOfFinOrder g) : IsOfTypeFL R G := by
  -- Right multiplication by `g - 1` is injective, with range the augmentation ideal.
  let μ := toSpanSingleton (MonoidAlgebra R G) (MonoidAlgebra R G) (MonoidAlgebra.single g 1 - 1)
  have hμ : Function.Injective μ :=
    (TauCeti.isRegular_single_sub_one_of_not_isOfFinOrder (R := R) hg').right
  have hrange : range μ = ker (Representation.augmentationToTrivial R G) := by
    rw [Representation.ker_augmentationToTrivial,
      TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one R
        ((Subgroup.eq_top_iff' _).2 hg), range_toSpanSingleton]
  have hK : Module.HasFiniteFreeResolutionLE (MonoidAlgebra R G) 0
      (ker (Representation.augmentationToTrivial R G)) :=
    Module.hasFiniteFreeResolutionLE_zero.of_equiv
      ((LinearEquiv.ofInjective μ hμ).trans (.ofEq _ _ hrange))
  exact (Module.hasFiniteFreeResolution_iff).mpr
    ⟨1, .succ_of_surjective (Representation.augmentationToTrivial_surjective R G) hK⟩

/-- *The integers are of type $`\mathrm{FL}` over every ring {lean}`R : Type`*, generated by $`1` of
infinite order. -/
theorem isOfTypeFL_multiplicative_int (R : Type) [CommRing R] : IsOfTypeFL R (Multiplicative ℤ) :=
  isOfTypeFL_of_forall_mem_zpowers (g := Multiplicative.ofAdd 1)
    (fun x ↦ ⟨x.toAdd, by simp [← ofAdd_zsmul]⟩)
    (by simp [isOfFinOrder_iff_pow_eq_one, ← ofAdd_nsmul])

/-- *A finite group is of type $`\mathrm{FP}_\infty` over a noetherian ring*, since its group ring
is then noetherian. -/
theorem isOfTypeFPn_top_of_finite [IsNoetherianRing R] [Finite G] : IsOfTypeFPn R G ⊤ :=
  have : IsNoetherianRing (MonoidAlgebra R G) := .of_finite R _
  have := Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  Huber.IsPseudoCoherentOver.of_isNoetherianRing

/-- *A finite group whose order is invertible in {lean}`R` is of type $`\mathrm{FP}` over
{lean}`R`*: the trivial module is a direct summand of $`R[G]`, split by
$`r \mapsto r \cdot \operatorname{average}`, where $`\operatorname{average} = |G|^{-1} \sum_g g` is
{name}`GroupAlgebra.average`. So it is finitely generated projective, with a resolution of length
$`0`. -/
theorem isOfTypeFP_of_invertible [Fintype G] [Invertible (Fintype.card G : R)] :
    IsOfTypeFP R G := by
  let e := (Representation.trivial R G R).asModuleEquiv
  -- `R[G]` acts on `average` through the augmentation, as it does on the trivial module.
  let s : (Representation.trivial R G R).asModule →ₗ[MonoidAlgebra R G] MonoidAlgebra R G :=
    { toFun := fun v ↦ e v • GroupAlgebra.average R G
      map_add' := fun v w ↦ by rw [map_add, add_smul]
      map_smul' := fun x v ↦ by
        simp [Representation.trivial_asModule_smul, GroupAlgebra.mul_average, smul_smul,
          mul_comm] }
  have hs : Representation.augmentationToTrivial R G ∘ₗ s = .id := by
    ext v
    exact e.injective (by simp [s, e, Representation.asModuleEquiv_augmentationToTrivial])
  have : Module.Projective (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
    .of_split s (Representation.augmentationToTrivial R G) hs
  have := Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  exact ⟨0, .of_projective⟩

end Examples

end TauCeti

/-! ### Type $`\mathrm{FP}_n` from a projective resolution -/

namespace CategoryTheory.ProjectiveResolution

open TauCeti

universe u

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞}

/-- *Type $`\mathrm{FP}_n` from a projective resolution.* If the trivial representation has a
projective resolution {lean}`P` whose terms $`P_0, \ldots, P_n` are finitely generated over $`R[G]`,
then {lean}`G` is of type $`\mathrm{FP}_n` over {lean}`R` (Brown, _Cohomology of Groups_, VIII.4).
-/
theorem isOfTypeFPn (P : ProjectiveResolution (Rep.trivial R G R))
    (hP : ∀ i : ℕ, (i : ℕ∞) ≤ n →
      Module.Finite (MonoidAlgebra R G) (Rep.toModuleMonoidAlgebra.obj (P.complex.X i))) :
    IsOfTypeFPn R G n :=
  -- The equivalence `Rep.toModuleMonoidAlgebra` preserves binary products, hence is additive, and
  -- so carries `P` to a projective resolution of the trivial module over `R[G]`.
  have := Functor.additive_of_preserves_binary_products
    (Rep.toModuleMonoidAlgebra.{u} (k := R) (G := G))
  -- The module `Rep.toModuleMonoidAlgebra.obj (Rep.trivial R G R)` is by definition
  -- `(Representation.trivial R G R).asModule`, so its pseudocoherence is type `FP_n` unfolded.
  (isOfTypeFPn_iff R G n).mpr <|
    show Huber.IsPseudoCoherentOver (MonoidAlgebra R G)
      (Rep.toModuleMonoidAlgebra.obj (Rep.trivial R G R)) n from
    (Rep.toModuleMonoidAlgebra.mapProjectiveResolution P).isPseudoCoherentOver hP

end CategoryTheory.ProjectiveResolution
