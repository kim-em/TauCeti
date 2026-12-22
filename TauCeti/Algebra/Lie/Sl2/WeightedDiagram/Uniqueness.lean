/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.SymmetricInvariants
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Dominant
import Mathlib.Data.Set.Card
import TauCeti.Algebra.Lie.AdjointAction.ExpAdSubgroup
import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of dominant neutral elements and weighted Dynkin diagrams

Let $`L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field $`K` of characteristic zero, let $`H` be a Cartan subalgebra, and let $`b` be a base of
the root system {name}`LieAlgebra.IsKilling.rootSystem` of $`H`.

Every $`sl_2` triple over an algebraically closed field can be conjugated by
$`\operatorname{Int}(L)` so that its neutral element lies in
{name}`RootPairing.Base.dominantNeutralElements` of $`b`
({name}`IsSl2Triple.exists_mem_intLieAlgebra_smul_mem_dominantNeutralElements_of_isAlgClosed`). This
file proves the complementary uniqueness statements:

1. *Separation by $`S(L^*)^L`.* Chevalley's restriction theorem and Weyl-chamber uniqueness
   ({name}`RootPairing.Base.eq_of_forall_mem_lieInvariants_lift_eval_eq_of_dominant`)
   show that at most one element of $`H` where every simple root of $`b` takes a natural value
   realizes a given invariant character on $`S(L^*)^L`.
2. *Passage from the nilpositive element to the neutral element.* For $`sl_2` triples
   $`(h_1, e_1, f_1)` and $`(h_2, e_2, f_2)` whose neutral elements lie in
   {name}`RootPairing.Base.dominantNeutralElements` of $`b`, any Lie algebra automorphism
   $`\varphi \colon L \to L` carrying $`e_1` to $`e_2` and fixing every invariant polynomial in
   $`S(L^*)^L` under pullback forces $`h_1 = h_2`
   ({forward}`IsSl2Triple.eq_of_mem_dominantNeutralElements_of_lieEquiv_apply_eq`): Kostant's
   conjugacy theorem conjugates $`(\varphi h_1, e_2, \varphi f_1)` to $`(h_2, e_2, f_2)` by an
   element of $`\operatorname{expAdSubgroup}(K, e_2) \le \operatorname{Int}(L)`, which also fixes
   every invariant polynomial in $`S(L^*)^L` under pullback, so $`h_1` and $`h_2` agree on
   $`S(L^*)^L`. In particular, each $`\operatorname{Int}(L)`-orbit of neutral elements meets
   {name}`RootPairing.Base.dominantNeutralElements` of $`b` in a unique point
   ({forward}`RootPairing.Base.injOn_orbit_dominantNeutralElements`), so these orbits are exactly as
   many as the dominant neutral elements, and the weighted Dynkin diagram depends only on the
   $`\operatorname{Int}(L)`-orbit of the nilpositive element. Combined with Jacobson–Morozov, every
   nonzero {name}`LieAlgebra.ad`-nilpotent element has exactly one dominant neutral element
   ({forward}`RootPairing.Base.existsUnique_mem_dominantNeutralElements_isSl2Triple_smul`).

## Main results

* {forward}`RootPairing.Base.eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq`,
  {forward}`RootPairing.Base.injOn_orbit_dominantNeutralElements`,
  {forward}`IsSl2Triple.existsUnique_mem_dominantNeutralElements_mem_orbit_intLieAlgebra`, and
  {forward}`RootPairing.Base.ncard_image_orbit_setOf_exists_isSl2Triple_eq`: distinct dominant
  neutral elements have disjoint $`\operatorname{Int}(L)`-orbits, so the number of
  $`\operatorname{Int}(L)`-orbits of neutral elements equals the cardinality ({name}`Set.ncard`) of
  {name}`RootPairing.Base.dominantNeutralElements` of $`b`.
* {forward}`IsSl2Triple.eq_of_mem_dominantNeutralElements_of_lieEquiv_apply_eq`: a Lie automorphism
  carrying $`e_1` to $`e_2` and fixing every invariant polynomial in $`S(L^*)^L` under pullback
  identifies the dominant neutral elements $`h_1` and $`h_2`.
* {forward}`IsSl2Triple.eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq` and
  {forward}`IsSl2Triple.weightedDynkinDiagram_eq_of_mem_intLieAlgebra_smul_eq`:
  $`\operatorname{Int}(L)`-conjugate nilpositive elements share the same dominant neutral element
  and weighted Dynkin diagram.
* {forward}`RootPairing.Base.existsUnique_mem_dominantNeutralElements_isSl2Triple_smul`: a nonzero
  {name}`LieAlgebra.ad`-nilpotent element has exactly one dominant neutral element.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van
  Nostrand Reinhold, 1993, §3.5.
* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, Wiley,
  1985, §5.6.
* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapters 7–9, Chapter VIII, §11, no. 2, Proposition 3.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule Module _root_.SymmetricAlgebra
open TauCeti.SymmetricAlgebra

namespace RootPairing.Base

open TauCeti

section IntOrbits

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra]

/-- *Each $`\operatorname{Int}(L)`-orbit meets {name}`dominantNeutralElements` in at most one
point.* -/
theorem eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq (b : (rootSystem H).Base)
    {h₁ h₂ : H} (hh₁ : h₁ ∈ b.dominantNeutralElements) (hh₂ : h₂ ∈ b.dominantNeutralElements)
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L)
    (hgh : g • (h₁ : L) = (h₂ : L)) :
    h₁ = h₂ :=
  b.eq_of_forall_mem_lieInvariants_lift_eval_eq_of_dominant
    ((b.mem_dominantNeutralElements_iff h₁).mp hh₁).2
    ((b.mem_dominantNeutralElements_iff h₂).mp hh₂).2
    fun _ hp ↦ hgh ▸ (lift_eval_smul_of_mem_intLieAlgebra hg hp (h₁ : L)).symm

/-- *Distinct dominant neutral elements have distinct $`\operatorname{Int}(L)`-orbits.* Together
with {name}`RootPairing.Base.image_orbit_dominantNeutralElements`, this identifies
{lean}`b.dominantNeutralElements` with the set of $`\operatorname{Int}(L)`-orbits of neutral
elements of $`sl_2` triples. -/
theorem injOn_orbit_dominantNeutralElements (b : (rootSystem H).Base) :
    Set.InjOn (fun h : H ↦ MulAction.orbit (intLieAlgebra K L) (h : L))
      b.dominantNeutralElements := by
  intro h₁ hh₁ h₂ hh₂ horb
  dsimp only at horb
  obtain ⟨⟨g, hg⟩, hgh⟩ := MulAction.orbit_eq_iff.mp horb.symm
  exact b.eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq hh₁ hh₂ hg hgh

/-- *Counting orbits of neutral elements exactly.* The $`\operatorname{Int}(L)`-orbits of neutral
elements of $`sl_2` triples are exactly as many as the dominant neutral elements for any base
{lean}`b`. -/
theorem ncard_image_orbit_setOf_exists_isSl2Triple_eq (b : (rootSystem H).Base) :
    (MulAction.orbit (intLieAlgebra K L) '' {h : L | ∃ e f, IsSl2Triple h e f}).ncard =
      b.dominantNeutralElements.ncard := by
  rw [← b.image_orbit_dominantNeutralElements, b.injOn_orbit_dominantNeutralElements.ncard_image]

end IntOrbits

end RootPairing.Base

namespace IsSl2Triple

open TauCeti

section LieEquiv

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-- *Uniqueness of dominant neutral elements along conjugate nilpositive elements.* Let
$`(h_1, e_1, f_1)` and $`(h_2, e_2, f_2)` be $`sl_2` triples with
{lean}`h₁ ∈ b.dominantNeutralElements` and {lean}`h₂ ∈ b.dominantNeutralElements`. If a Lie algebra
automorphism {lean}`φ : L ≃ₗ⁅K⁆ L` carries {lean}`e₁` to {lean}`e₂` and preserves evaluation on
$`S(L^*)^L`, then $`h_1 = h_2`. -/
theorem eq_of_mem_dominantNeutralElements_of_lieEquiv_apply_eq (b : (rootSystem H).Base)
    {h₁ h₂ : H} {e₁ f₁ e₂ f₂ : L}
    (t₁ : IsSl2Triple (h₁ : L) e₁ f₁) (t₂ : IsSl2Triple (h₂ : L) e₂ f₂)
    (hh₁ : h₁ ∈ b.dominantNeutralElements) (hh₂ : h₂ ∈ b.dominantNeutralElements)
    (φ : L ≃ₗ⁅K⁆ L) (hφe : φ e₁ = e₂)
    (hφinv : ∀ p ∈ lieInvariants K L (Dual K L), ∀ z : L,
      lift (Dual.eval K L (φ z)) p = lift (Dual.eval K L z) p) :
    h₁ = h₂ := by
  let := ratLieAlgebra K L
  have t₁' : IsSl2Triple (φ h₁) e₂ (φ f₁) :=
    hφe ▸ t₁.map φ.toLieHom ((map_ne_zero_iff φ.toLieHom φ.injective).mpr t₁.h_ne_zero)
  -- Kostant's conjugacy theorem moves `(φ h₁, e₂, φ f₁)` to `(h₂, e₂, f₂)` inside `Int(L)`.
  obtain ⟨ψ, hψ, -, hψh, -⟩ := t₁'.exists_lieEquiv_apply_eq (K := K) t₂
  let g := LinearMap.GeneralLinearGroup.ofLinearEquiv ψ.toLinearEquiv
  have hg : g ∈ intLieAlgebra K L :=
    map_expAdSubgroup_le_intLieAlgebra e₂ ⟨ψ.toLinearEquiv, hψ, rfl⟩
  have hgh : g • φ (h₁ : L) = (h₂ : L) :=
    (LinearMap.GeneralLinearGroup.ofLinearEquiv_smul _ _).trans hψh
  refine b.eq_of_forall_mem_lieInvariants_lift_eval_eq_of_dominant
    ((b.mem_dominantNeutralElements_iff h₁).mp hh₁).2
    ((b.mem_dominantNeutralElements_iff h₂).mp hh₂).2 fun p hp ↦ ?_
  rw [← hφinv p hp (h₁ : L), ← hgh, lift_eval_smul_of_mem_intLieAlgebra hg hp]

end LieEquiv

section IntConjugacy

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra]

/-- *Every $`sl_2` triple has a unique dominant neutral element in the
$`\operatorname{Int}(L)`-orbit of {lean}`h`.*
-/
theorem existsUnique_mem_dominantNeutralElements_mem_orbit_intLieAlgebra
    (b : (rootSystem H).Base) {h e f : L} (t : IsSl2Triple h e f) :
    ∃! h' : H, h' ∈ b.dominantNeutralElements ∧
      (h' : L) ∈ MulAction.orbit (intLieAlgebra K L) h := by
  obtain ⟨g, hg, h', hh', hgh, -⟩ :=
    t.exists_mem_intLieAlgebra_smul_mem_dominantNeutralElements_of_isAlgClosed b
  have hm₁ : (h' : L) ∈ MulAction.orbit (intLieAlgebra K L) h := ⟨⟨g, hg⟩, hgh⟩
  refine ⟨h', ⟨hh', hm₁⟩, ?_⟩
  rintro h'' ⟨hh'', hm₂⟩
  exact b.injOn_orbit_dominantNeutralElements hh'' hh'
    ((MulAction.orbit_eq_iff.mpr hm₂).trans (MulAction.orbit_eq_iff.mpr hm₁).symm)

/-- *Conjugate nilpositive elements under $`\operatorname{Int}(L)` share the same dominant neutral
element.* -/
theorem eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq (b : (rootSystem H).Base)
    {h₁ h₂ : H} {e₁ f₁ e₂ f₂ : L}
    (t₁ : IsSl2Triple (h₁ : L) e₁ f₁) (t₂ : IsSl2Triple (h₂ : L) e₂ f₂)
    (hh₁ : h₁ ∈ b.dominantNeutralElements) (hh₂ : h₂ ∈ b.dominantNeutralElements)
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L) (hge : g • e₁ = e₂) :
    h₁ = h₂ :=
  t₁.eq_of_mem_dominantNeutralElements_of_lieEquiv_apply_eq b t₂ hh₁ hh₂
    (intLieAlgebraLieEquiv ⟨g, hg⟩) (by simpa [intLieAlgebraLieEquiv_apply] using hge)
    fun _ hp z ↦ by
      simpa [intLieAlgebraLieEquiv_apply] using lift_eval_smul_of_mem_intLieAlgebra hg hp z

/-- *Conjugate nilpositive elements under $`\operatorname{Int}(L)` have equal weighted Dynkin
diagrams.* -/
theorem weightedDynkinDiagram_eq_of_mem_intLieAlgebra_smul_eq (b : (rootSystem H).Base)
    {h₁ h₂ : H} {e₁ f₁ e₂ f₂ : L}
    (t₁ : IsSl2Triple (h₁ : L) e₁ f₁) (t₂ : IsSl2Triple (h₂ : L) e₂ f₂)
    (hh₁ : h₁ ∈ b.dominantNeutralElements) (hh₂ : h₂ ∈ b.dominantNeutralElements)
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L) (hge : g • e₁ = e₂) :
    b.weightedDynkinDiagram ⟨h₁, hh₁⟩ = b.weightedDynkinDiagram ⟨h₂, hh₂⟩ := by
  congr 1
  exact Subtype.ext (t₁.eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq b t₂
    hh₁ hh₂ hg hge)

end IntConjugacy

end IsSl2Triple

namespace RootPairing.Base

open TauCeti

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra]

/-- *The dominant neutral element of a nilpotent element.* For any base {lean}`b`, a nonzero
{name}`ad`-nilpotent element {lean}`e` has exactly one dominant neutral element $`h`: the neutral
element of an $`sl_2` triple whose nilpositive element is an $`\operatorname{Int}(L)`-conjugate of
{lean}`e`. -/
theorem existsUnique_mem_dominantNeutralElements_isSl2Triple_smul (b : (rootSystem H).Base)
    {e : L} (he : IsNilpotent (ad K L e)) (he0 : e ≠ 0) :
    ∃! h : H, h ∈ b.dominantNeutralElements ∧
      ∃ g ∈ intLieAlgebra K L, ∃ f : L, IsSl2Triple (h : L) (g • e) f := by
  obtain ⟨g, hg, h, hh, f, t⟩ :=
    exists_mem_intLieAlgebra_isSl2Triple_smul_of_isNilpotent_ad b he he0
  refine ⟨h, ⟨hh, g, hg, f, t⟩, fun h' ⟨hh', g', hg', f', t'⟩ ↦
    (t.eq_of_mem_dominantNeutralElements_of_mem_intLieAlgebra_smul_eq b t' hh hh'
      (mul_mem hg' (inv_mem hg)) ?_).symm⟩
  rw [mul_smul, inv_smul_smul]

end RootPairing.Base
