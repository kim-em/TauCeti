/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.CategoryTheory.ObjectProperty.Syzygy
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective cycles and contractible complexes

This file collects the facts about cycles of complexes that are needed to show that complexes of
projectives are homotopically projective in finite global dimension. The complexes may have any
shape, possibly unbounded in both directions or cyclic.

* The cycles of a contractible complex are retracts of its terms; so they are projective when the
  terms are. This only needs a preadditive category. (A contractible complex is acyclic,
  {name}`Homotopy.acyclic`; conversely, an acyclic complex whose cycles are projective is
  contractible,
  {name (scope := "TauCeti.Algebra.Homology.Split")}`HomologicalComplex.Acyclic.nonempty_homotopy_id_zero_of_projective_cycles`
  in {module -checked}`TauCeti.Algebra.Homology.Split`.)
* In an abelian category, a short exact sequence
  $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of complexes
  with $`X_3` exact at a degree $`j` induces a short exact sequence of cycles in degree $`j`. When
  the cycles of $`X_2` in degree $`j` have projective dimension $`< n`, those of $`X_1` do as soon
  as those of $`X_3` have projective dimension $`< n + 1`. In particular, when the cycles of $`X_2`
  are projective, those of $`X_1` are syzygies of those of $`X_3`, and their projective dimension
  drops by one. Likewise, along an exact range of projectives the projective dimension of the cycles
  drops by one in each degree.
* With enough projectives, and when every index is both the source and the target of a relation
  of the shape, every complex receives a degreewise epimorphism from a contractible complex with
  projective terms, the mapping cone of the identity of a complex with zero differential made of
  projective presentations of the terms.

Iterating the last two points replaces an acyclic complex by acyclic complexes whose cycles have
smaller and smaller projective dimension, until the cycles are projective.

The same dimension shifting, along the syzygies $`\operatorname{opcycles}(K, k)` of an
$`\mathbb{N}`-indexed chain complex $`K` of projectives exact in positive degrees, such as a
projective resolution, characterizes projective dimension: an object $`X` with a projective
resolution $`P` has projective dimension $`\le n` exactly when the $`n`-th syzygy
{name}`HomologicalComplex.opcycles` $`n` of {name}`CategoryTheory.ProjectiveResolution.complex` of
$`P` is projective.

Dually, the cycle sequences
$`0 \longrightarrow Z^j \longrightarrow K^j \longrightarrow Z^{j+1} \longrightarrow 0` with
projective middle terms show that the cycles of a complex of projectives exact in degrees
$`j + 1, \ldots, j + d` are $`d`-th syzygies; in particular they have no higher extensions into
objects of injective dimension at most $`d`
({name (scope := "TauCeti.Algebra.Homology.Ext.Syzygy")}`CategoryTheory.ObjectProperty.IsSyzygy.ext_eq_zero_of_hasInjectiveDimensionLE`).

## Main results

* {forward}`Homotopy.projective_cycles`: the cycles of a contractible complex of projectives are
  projective.
* {forward}`CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_cycles_X₁`: dimension
  shifting for the cycles of a short exact sequence of complexes.
* {forward}`HomologicalComplex.exists_projective_contractible_epi_f`: when every index is both the
  source and the target of a relation, every complex is the target of a degreewise epimorphism from
  a contractible complex with projective terms.
* {forward}`CochainComplex.hasProjectiveDimensionLT_cycles_of_add`: dimension shifting for the
  projective dimension of the cycles along an exact range of projectives.
* {forward}`CochainComplex.isSyzygy_cycles`: the cycles of an exact range of projectives are
  syzygies.
* {forward}`ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff`: dimension shifting along the
  syzygies $`\operatorname{opcycles}(K, k)` of a chain complex $`K` of projectives exact in positive
  degrees.
* {forward}`CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLE_iff_projective_opcycles`:
  an object has projective dimension $`\le n` exactly when the $`n`-th syzygy of a projective
  resolution is projective.

## References

* C. Weibel, _An Introduction to Homological Algebra_, Section 4.1 (dimension shifting).
* H. Cartan and S. Eilenberg, _Homological algebra_, Princeton University Press, 1956,
  Chapter VI, Proposition 2.1, p. 110, for the syzygy characterization of projective dimension.
-/

public section

open CategoryTheory Limits Abelian

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

namespace Homotopy

variable [Preadditive C] {K : HomologicalComplex C c} (h : Homotopy (𝟙 K) 0)
include h

/-- In a contractible complex, the cycles in degree {lean}`j` are a retract of the term in degree
{lean}`i` for every relation $`i \to j`; in particular they are projective when that term is. -/
lemma projective_cycles {i j : ι} (hij : c.Rel i j) [K.HasHomology j] [Projective (K.X i)] :
    Projective (K.cycles j) :=
  Retract.projective (Y := K.X i) ⟨K.iCycles j ≫ h.hom j i, K.toCycles i j, by
    have H := h.comm j
    rw [prevD_eq _ hij] at H
    rw [← cancel_mono (K.iCycles j)]
    simpa [dNext] using congr(K.iCycles j ≫ $H).symm⟩

end Homotopy

variable [Abelian C]

/-- Let $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` be a
short exact sequence of complexes where $`X_3` is exact at the degree {lean}`j`. It gives a short
exact sequence
$`0 \longrightarrow Z(X_1) \longrightarrow Z(X_2) \longrightarrow Z(X_3) \longrightarrow 0` of
cycles in degree {lean}`j`, so the cycles of $`X_1` have projective dimension $`< n` when those of
$`X_2` have projective dimension $`< n` and those of $`X_3` have projective dimension $`< n + 1`. -/
lemma CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_cycles_X₁
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) {j : ι}
    (h₃ : S.X₃.ExactAt j) (n : ℕ) (h₂ : HasProjectiveDimensionLT (S.X₂.cycles j) n)
    (hZ : HasProjectiveDimensionLT (S.X₃.cycles j) (n + 1)) :
    HasProjectiveDimensionLT (S.X₁.cycles j) n := by
  have := hS.mono_f
  have : Epi (S.g.f (c.prev j)) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (c.prev j)).epi_g
  have := HomologicalComplex.epi_cyclesMap_of_exactAt S.g rfl h₃
  have hT : (ShortComplex.mk _ _ (by rw [← HomologicalComplex.cyclesMap_comp, S.zero,
      HomologicalComplex.cyclesMap_zero] : HomologicalComplex.cyclesMap S.f j ≫
        HomologicalComplex.cyclesMap S.g j = 0)).ShortExact :=
    { exact := HomologicalComplex.cycles_left_exact S hS.exact j }
  exact hT.hasProjectiveDimensionLT_X₁ n h₂ hZ

/-- In an abelian category with enough projectives, every complex is the target of a morphism
which is an epimorphism in every degree, from a contractible complex with projective terms. The
source is the mapping cone of the identity of a complex with zero differential, whose term in
degree $`j` is a projective presentation of $`L_i` for the relation $`i \to j`. Every index must be
both the source and the target of a relation of the shape. -/
theorem HomologicalComplex.exists_projective_contractible_epi_f [EnoughProjectives C]
    (hc : ∀ i, ∃ j, c.Rel i j) (hc' : ∀ j, ∃ i, c.Rel i j) (L : HomologicalComplex C c) :
    ∃ (Q : HomologicalComplex C c) (π : Q ⟶ L), (∀ i, Projective (Q.X i)) ∧
      (∀ i, Epi (π.f i)) ∧ Nonempty (Homotopy (𝟙 Q) 0) := by
  classical
  let G : HomologicalComplex C c :=
    { X j := Projective.over (L.X (c.prev j))
      d _ _ := 0 }
  let h (j i : ι) (hij : c.Rel i j) : G.X j ⟶ L.X i :=
    Projective.π _ ≫ (L.XIsoOfEq (c.prev_eq' hij)).hom
  let hα : Homotopy (𝟙 G ≫ Homotopy.nullHomotopicMap' h) 0 :=
    (Homotopy.ofEq (Category.id_comp _)).trans (Homotopy.nullHomotopy' h)
  refine ⟨homotopyCofiber (𝟙 G), homotopyCofiber.desc _ _ hα, fun i ↦ ?_, fun i ↦ ?_,
    ⟨homotopyCofiber.homotopyToZeroOfId G hc'⟩⟩
  · obtain ⟨j, hij⟩ := hc i
    exact Projective.of_iso (homotopyCofiber.XIsoBiprod (𝟙 G) i j hij).symm inferInstance
  · obtain ⟨j, hij⟩ := hc i
    -- On the summand `G.X j`, the morphism is the projective presentation of `L.X i`.
    refine epi_of_epi_fac (f := homotopyCofiber.inlX (𝟙 G) j i hij) (h := h j i hij) ?_
    simp [hα, h, dite_eq_left hij]

/-- *Dimension shifting for the cycles*: if {lean}`K` has projective terms in degrees
$`j, \ldots, j + k - 1` and is exact in degrees $`j + 1, \ldots, j + k`, then the cycles of
{lean}`K` in degree {lean}`j` have projective dimension $`< p + 1` whenever those in degree $`j + k`
have projective dimension $`< p + 1 + k`, along the short exact sequences
$`0 \longrightarrow Z^i \longrightarrow K^i \longrightarrow Z^{i+1} \longrightarrow 0`. -/
theorem CochainComplex.hasProjectiveDimensionLT_cycles_of_add {K : CochainComplex C ℤ} (j : ℤ)
    (k : ℕ) (hproj : ∀ l : ℕ, l < k → Projective (K.X (j + l)))
    (hexact : ∀ l : ℕ, l < k → K.ExactAt (j + l + 1)) (p : ℕ)
    (h : HasProjectiveDimensionLT (K.cycles (j + k)) (p + 1 + k)) :
    HasProjectiveDimensionLT (K.cycles j) (p + 1) := by
  induction k generalizing j p with
  | zero => simpa using h
  | succ k ih =>
    have hj (l : ℕ) : j + 1 + (l : ℤ) = j + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    have : Projective (K.X j) := by simpa using hproj 0 (by lia)
    have hS := K.cyclesShortComplex_shortExact_of_iso (j := j + 1) rfl
      (by simpa using hexact 0 (by lia)) (Iso.refl _) (Iso.refl _)
    refine hS.hasProjectiveDimensionLT_X₁ (p + 1)
      (hasProjectiveDimensionLT_of_ge _ 1 (p + 1) (by lia)) ?_
    refine ih (j + 1) (fun l hl ↦ ?_) (fun l hl ↦ ?_) (p + 1) ?_
    · rw [hj]
      exact hproj (l + 1) (by lia)
    · rw [hj]
      exact hexact (l + 1) (by lia)
    · rw [hj, show p + 1 + 1 + k = p + 1 + (k + 1) by lia]
      exact h

/-- *Cycles of an exact range of projectives are syzygies*: if {lean}`K` has projective terms in
degrees $`j, \ldots, j + d - 1` and is exact in degrees $`j + 1, \ldots, j + d`, then $`Z^j` is a
{lean}`d`-th syzygy relative to the projective objects, along the short exact sequences
$`0 \longrightarrow Z^l \longrightarrow K^l \longrightarrow Z^{l+1} \longrightarrow 0`. -/
theorem CochainComplex.isSyzygy_cycles {K : CochainComplex C ℤ} (j : ℤ) (d : ℕ)
    (hproj : ∀ l : ℕ, l < d → Projective (K.X (j + l)))
    (hexact : ∀ l : ℕ, l < d → K.ExactAt (j + l + 1)) :
    (isProjective C).IsSyzygy d (K.cycles j) := by
  induction d generalizing j with
  | zero => exact ObjectProperty.isSyzygy_zero _ _
  | succ d ih =>
    have hj (l : ℕ) : j + 1 + (l : ℤ) = j + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    -- The short exact sequence `0 ⟶ Zʲ ⟶ Kʲ ⟶ Zʲ⁺¹ ⟶ 0`.
    refine ((isProjective C).isSyzygy_succ_iff d _).2 ⟨_,
      K.cyclesShortComplex_shortExact_of_iso rfl (by simpa using hexact 0 (by lia)) (Iso.refl _)
        (Iso.refl (K.cycles (j + 1))),
      ⟨Iso.refl _⟩, by simpa using hproj 0 (by lia), ih (j + 1) (fun l hl ↦ ?_) (fun l hl ↦ ?_)⟩
    · rw [hj]
      exact hproj (l + 1) (by lia)
    · rw [hj]
      exact hexact (l + 1) (by lia)

/-- *Dimension shifting along syzygies*: let {lean}`K` be a chain complex of projective objects
which is exact in every positive degree. Then its cokernel in degree $`0`, {lean}`K.opcycles 0`, has
projective dimension $`< i + k + 1` exactly when its {lean}`k`-th syzygy {lean}`K.opcycles k` has
projective dimension $`< i + 1`, along the short exact sequences
$`0 \longrightarrow \operatorname{opcycles}(K, l + 1) \longrightarrow K_l \longrightarrow \operatorname{opcycles}(K, l) \longrightarrow 0`.
-/
theorem ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff {K : ChainComplex C ℕ}
    (hproj : ∀ l, Projective (K.X l)) (hexact : ∀ l, K.ExactAt (l + 1)) (i k : ℕ) :
    HasProjectiveDimensionLT (K.opcycles 0) (i + k + 1) ↔
      HasProjectiveDimensionLT (K.opcycles k) (i + 1) := by
  induction k generalizing i with
  -- `i + 0 + 1` is `i + 1` by definition of addition.
  | zero => exact Iff.rfl
  | succ k ih =>
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (k + 1) k rfl (hexact k)
    -- Shift the index so that the induction hypothesis applies with `i + 1` in place of `i`.
    have hidx : i + (k + 1) + 1 = i + 1 + k + 1 := by lia
    rw [hidx, ih (i + 1)]
    exact hS.hasProjectiveDimensionLT_X₃_iff i (hproj k)

/-- *Syzygy characterization of projective dimension*: for a projective resolution {lean}`P` of
{lean}`X`, the object {lean}`X` has projective dimension at most {lean}`n` exactly when the
{lean}`n`-th syzygy {lean}`P.complex.opcycles n` of {lean}`P` is projective. -/
theorem CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLE_iff_projective_opcycles
    {X : C} (P : ProjectiveResolution X) (n : ℕ) :
    HasProjectiveDimensionLE X n ↔ Projective (P.complex.opcycles n) := by
  -- The cokernel of the first differential of `P` is `X`.
  let e : P.complex.opcycles 0 ≅ X := IsColimit.coconePointUniqueUpToIso
    (P.complex.opcyclesIsCokernel 1 0 (by simp)) P.isColimitCokernelCofork
  -- Dimension shifting with `i = 0` and `k = n`, with its indices normalised.
  have hshift : HasProjectiveDimensionLT (P.complex.opcycles 0) (n + 1) ↔
      HasProjectiveDimensionLT (P.complex.opcycles n) 1 := by
    simpa using ChainComplex.hasProjectiveDimensionLT_opcycles_zero_iff P.projective
      P.complex_exactAt_succ 0 n
  rw [HasProjectiveDimensionLE, projective_iff_hasProjectiveDimensionLT_one, ← hshift]
  exact ⟨fun _ ↦ hasProjectiveDimensionLT_of_iso e.symm (n + 1),
    fun _ ↦ hasProjectiveDimensionLT_of_iso e (n + 1)⟩
