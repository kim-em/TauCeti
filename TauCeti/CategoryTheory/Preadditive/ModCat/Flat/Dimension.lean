/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Noetherian
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import TauCeti.Algebra.Homology.Embedding.DownFin
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Cycles
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Factorization
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Restriction
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.DimensionShift
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Swap
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat dimension of modules over a preadditive category

Let $`C` be an essentially small preadditive category. A left module $`F` in
{name (scope := "TauCeti.CategoryTheory.Preadditive.ModCat.Basic")}`TauCeti.ModCat` $`C` has flat
dimension $`< n` ({forward}`TauCeti.ModCat.HasFlatDimensionLT` $`F` $`n`) if
$`\operatorname{Tor}_i(\operatorname{Hom}(X, -) / I, F)` vanishes for every $`i \ge n`, every object
$`X` and every finitely generated right ideal $`I` = {name}`TauCeti.ModCat.coyonedaSpan` $`\beta` of
the right representable $`\operatorname{Hom}(X, -)`. Its flat dimension
{forward}`TauCeti.ModCat.flatDimension` $`F`, valued in {name}`WithBot` {lean}`ℕ∞` is the infimum of
the $`d` such that $`F` has flat dimension $`< i` for all $`i > d`, following Mathlib's
{name}`CategoryTheory.projectiveDimension`.

Testing on cyclic right modules suffices: {forward}`TauCeti.ModCat.hasFlatDimensionLE_tfae` shows
that for $`n : \mathbb{N}` the following are equivalent:

1. $`F` has flat dimension $`\le n`;
2. $`\operatorname{Tor}_i(G, F) = 0` for every right module $`G` and every $`i > n`;
3. $`\operatorname{Tor}_{n+1}(G, F) = 0` for every right module $`G`;
4. $`F` has a flat resolution of length $`\le n`;
5. the $`n`-th syzygy of every projective resolution $`P` of $`F` (the
   {name}`HomologicalComplex.opcycles` in degree $`n` of its
   {name}`CategoryTheory.ProjectiveResolution.complex`) is flat;
6. the $`n`-th syzygy of some projective resolution of $`F` is flat.

Consequently $`F` has flat dimension $`\le 0` exactly when it is flat
({forward}`TauCeti.ModCat.flatDimension_le_zero_iff`), its flat dimension is
{lean}`(⊥ : WithBot ℕ∞)` exactly when it is zero
({forward}`TauCeti.ModCat.flatDimension_eq_bot_iff`), the flat dimension is bounded by the
projective dimension ({forward}`TauCeti.ModCat.flatDimension_le_projectiveDimension`), and it shifts
along short exact sequences with flat middle term
({forward}`CategoryTheory.ShortComplex.ShortExact.hasFlatDimensionLT_X₃_iff`). Since
$`\operatorname{Tor}` commutes with filtered colimits and direct sums, having flat dimension $`< n`
passes to them ({forward}`TauCeti.ModCat.HasFlatDimensionLT.of_isColimit`).

An equivalence of module categories that preserves and reflects flatness also preserves flat
dimension ({forward}`CategoryTheory.Equivalence.flatDimension_functor_obj`), since it carries flat
resolutions to flat resolutions. In particular, restriction along an additive equivalence
$`e : S \simeq C` of essentially small preadditive categories preserves flat dimension
({forward}`CategoryTheory.Equivalence.flatDimension_restrictModCat_functor_obj`).

Since $`\operatorname{Tor}` over $`C^{\mathrm{op}}` swaps to $`\operatorname{Tor}` over $`C`
({name}`TauCeti.ModCat.forall_isZero_tor_op_iff`), a right module $`G` has flat dimension $`\le n`
exactly when $`\operatorname{Tor}_{n+1}(G, F) = 0` for every left module $`F`
({forward}`TauCeti.ModCat.hasFlatDimensionLE_iff_forall_isZero_tor_obj`).

*The $`\mathrm{FP}_\infty` lemma*: if $`F` has a projective resolution whose terms are finitely
generated projective modules ({name}`TauCeti.ModCat.proj`), then the flat and projective dimensions
of $`F` agree
({forward}`TauCeti.ModCat.flatDimension_eq_projectiveDimension_of_projectiveResolution`). Indeed, if
$`F` has flat dimension $`\le n`, the $`n`-th syzygy is flat and finitely presented, being the
cokernel of a morphism between finitely generated projectives, hence projective. When every
representable module $`\operatorname{Hom}(-, X)` is Noetherian, every finitely generated module has
such a resolution, so its flat and projective dimensions agree
({forward}`TauCeti.ModCat.flatDimension_eq_projectiveDimension_of_isFinitelyGeneratedFunctor`).

## Proof

The implications between (1), (2), (3), (5) and (6) are dimension shifting: along the syzygies of a
projective or flat resolution $`K` of $`F`, $`\operatorname{Tor}_{n+1}(G, F)` vanishes exactly when
$`\operatorname{Tor}_1(G, -)` of {name}`HomologicalComplex.opcycles` of $`K` in degree $`n` does
({name}`TauCeti.ModCat.isZero_tor_succ_iff_isZero_tor_one_opcycles`, and
{name}`CategoryTheory.ProjectiveResolution.isZero_tor_succ_iff_isZero_tor_one_opcycles` for a
projective resolution), and the vanishing of $`\operatorname{Tor}_1(-, M)` on cyclic right modules,
or on all right modules, characterizes flatness of $`M` ({name}`TauCeti.ModCat.flat_tfae`). A flat
resolution of length $`\le n` is obtained from a projective resolution by Mathlib's canonical
truncation along {forward_lean}`ComplexShape.embeddingDownFin n`, which replaces the term of degree
$`n` by the $`n`-th syzygy.

The order-theoretic API of {forward}`TauCeti.ModCat.flatDimension` is adapted from Mathlib's API for
{name}`CategoryTheory.projectiveDimension`: the proofs of
{forward (full := TauCeti.ModCat.flatDimension_lt_iff)}`flatDimension_lt_iff`,
{forward (full := TauCeti.ModCat.flatDimension_le_iff)}`flatDimension_le_iff`,
{forward (full := TauCeti.ModCat.flatDimension_ge_iff)}`flatDimension_ge_iff`,
{forward (full := TauCeti.ModCat.flatDimension_eq_of_iso)}`flatDimension_eq_of_iso`,
{forward (full := TauCeti.ModCat.flatDimension_eq_bot_iff)}`flatDimension_eq_bot_iff`,
{forward (full := TauCeti.ModCat.flatDimension_ne_top_iff)}`flatDimension_ne_top_iff`,
{forward (full := TauCeti.ModCat.flatDimension_eq_zero_iff)}`flatDimension_eq_zero_iff` and
{forward (full := TauCeti.ModCat.flatDimension_ge_zero_iff)}`flatDimension_ge_zero_iff` follow those
of {name}`CategoryTheory.projectiveDimension_lt_iff`,
{name (full := CategoryTheory.projectiveDimension_le_iff)}`projectiveDimension_le_iff`,
{name (full := CategoryTheory.projectiveDimension_ge_iff)}`projectiveDimension_ge_iff`,
{name (full := CategoryTheory.projectiveDimension_eq_of_iso)}`projectiveDimension_eq_of_iso`,
{name (full := CategoryTheory.projectiveDimension_eq_bot_iff)}`projectiveDimension_eq_bot_iff`,
{name (full := CategoryTheory.projectiveDimension_ne_top_iff)}`projectiveDimension_ne_top_iff`,
{name (full := CategoryTheory.projectiveDimension_eq_zero_iff)}`projectiveDimension_eq_zero_iff` and
{name (full := CategoryTheory.projectiveDimension_ge_zero_iff)}`projectiveDimension_ge_zero_iff`,
and
{forward (full := CategoryTheory.ShortComplex.ShortExact.hasFlatDimensionLT_X₃_iff)}`hasFlatDimensionLT_X₃_iff`
mirrors {name}`CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃_iff`.

## References

* H. Cartan and S. Eilenberg, _Homological algebra_, Princeton University Press, 1956, Chapter VI:
  Proposition 2.1, p. 110, for the projective analogue of the syzygy characterization, and Exercise
  3, p. 122, for the weak (flat) dimension of a module through $`\operatorname{Tor}` and its bound
  by the projective dimension; Proposition 5.3 and the Remark after it, pp. 120–121, and Exercise 3
  (b), p. 122, for the equality of weak and projective dimension of a module with a projective
  resolution by finitely generated modules.
* T. Y. Lam, _Lectures on modules and rings_, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, Definition (5.55), p. 183, for flat dimension through flat syzygies.
* U. Oberst and H. Röhrl, _Flat and coherent functors_, J. Algebra 14 (1970), 91–105, §4,
  p. 103, for $`\operatorname{Tor}` over a small preadditive category and its weak global dimension.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe v u u'

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- A left module {lean}`F` has flat dimension $`< n` if
$`\operatorname{Tor}_i(\operatorname{Hom}(X, -) / I, F)` vanishes for every $`i \ge n`, every object
{name}`X` and every finitely generated right ideal $`I = \operatorname{coyonedaSpan}(\beta)` of the
right representable $`\operatorname{Hom}(X, -)`. -/
class HasFlatDimensionLT (F : ModCat.{v} C) (n : ℕ) : Prop where
  isZero_tor_cokernel_coyonedaSpan ⦃i : ℕ⦄ (hi : n ≤ i) ⦃X : C⦄ ⦃m : ℕ⦄ ⦃Y : Fin m → C⦄
    (β : ∀ j, X ⟶ Y j) : IsZero (((tor i).obj (cokernel (coyonedaSpan β).arrow)).obj F)

/-- A left module {lean}`F` has flat dimension $`\le n` if it has flat dimension $`< n + 1`. -/
abbrev HasFlatDimensionLE (F : ModCat.{v} C) (n : ℕ) : Prop :=
  F.HasFlatDimensionLT (n + 1)

/-- Having flat dimension $`< n` is preserved when {lean}`n` increases. -/
theorem hasFlatDimensionLT_of_ge (F : ModCat.{v} C) (n m : ℕ) (h : n ≤ m)
    [F.HasFlatDimensionLT n] : F.HasFlatDimensionLT m where
  isZero_tor_cokernel_coyonedaSpan _ hi _ _ _ β :=
    HasFlatDimensionLT.isZero_tor_cokernel_coyonedaSpan (h.trans hi) β

instance (F : ModCat.{v} C) (n k : ℕ) [F.HasFlatDimensionLT n] : F.HasFlatDimensionLT (n + k) :=
  F.hasFlatDimensionLT_of_ge n (n + k) (by omega)

instance (F : ModCat.{v} C) (n k : ℕ) [F.HasFlatDimensionLT n] : F.HasFlatDimensionLT (k + n) :=
  F.hasFlatDimensionLT_of_ge n (k + n) (by omega)

instance (F : ModCat.{v} C) (n : ℕ) [F.HasFlatDimensionLT n] : F.HasFlatDimensionLT n.succ :=
  inferInstanceAs (F.HasFlatDimensionLT (n + 1))

/-- A zero module has flat dimension $`< 0`. -/
theorem _root_.CategoryTheory.Limits.IsZero.hasFlatDimensionLT_zero {F : ModCat.{v} C}
    (hF : IsZero F) : F.HasFlatDimensionLT 0 :=
  ⟨fun i _ _ _ _ _ ↦ ((tor i).obj _).map_isZero hF⟩

open ZeroObject in
instance : HasFlatDimensionLT (0 : ModCat.{v} C) 0 :=
  (isZero_zero _).hasFlatDimensionLT_zero

/-- A module has flat dimension $`< 0` exactly when it is zero. -/
theorem hasFlatDimensionLT_zero_iff_isZero (F : ModCat.{v} C) :
    F.HasFlatDimensionLT 0 ↔ IsZero F := by
  refine ⟨fun h ↦ ?_, fun hF ↦ hF.hasFlatDimensionLT_zero⟩
  by_contra hF
  obtain ⟨X, x, hx⟩ := exists_ne_zero_of_not_isZero F hF
  -- The empty family spans the zero ideal, so the cyclic module is the representable itself.
  let β (j : Fin 0) : X.unop ⟶ X.unop := j.elim0
  have harrow : (coyonedaSpan β).arrow = 0 := by
    rw [coyonedaSpan_eq, yonedaSpan_eq,
      show biproduct.desc _ = 0 from biproduct.hom_ext' _ _ fun j ↦ j.elim0,
      imageSubobject_zero_arrow]
  let e : ((tor 0).obj (cokernel (coyonedaSpan β).arrow)).obj F ≅ F.obj.obj X :=
    ((tor 0).mapIso (cokernelIsoOfEq harrow ≪≫ cokernelZeroIsoTarget)).app F ≪≫
      (yonedaTorZeroIso X.unop).app F
  have hz := (h.isZero_tor_cokernel_coyonedaSpan le_rfl β).of_iso e.symm
  exact hx ((AddCommGrpCat.subsingleton_of_isZero hz).elim x 0)

/-- {lean}`F` has flat dimension $`\le n` exactly when $`\operatorname{Tor}_{n+1}(G, F)` vanishes
for every right module $`G`. -/
theorem hasFlatDimensionLE_iff_forall_isZero_tor (F : ModCat.{v} C) (n : ℕ) :
    F.HasFlatDimensionLE n ↔ ∀ G : ModCat.{v} Cᵒᵖ, IsZero (((tor (n + 1)).obj G).obj F) := by
  refine ⟨fun h G ↦ ?_, fun h ↦ ⟨fun i hi _ _ _ _ ↦ ?_⟩⟩
  · let P := CategoryTheory.projectiveResolution F
    -- The `n`-th syzygy of `P` passes the cyclic `Tor₁` test, hence is flat.
    have : (P.complex.opcycles n).Flat :=
      flat_of_isZero_tor_one_cokernel_coyonedaSpan fun _ _ _ β ↦
        (P.isZero_tor_succ_iff_isZero_tor_one_opcycles _ n).1
          (h.isZero_tor_cokernel_coyonedaSpan le_rfl β)
    exact (P.isZero_tor_succ_iff_isZero_tor_one_opcycles G n).2 (Flat.isZero_tor_one G)
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact isZero_tor_succ_of_le h (by omega) _

/-- If {lean}`F` has flat dimension $`< n`, then $`\operatorname{Tor}_i(G, F)` vanishes for every
right module {lean}`G` and every $`i \ge n`. -/
theorem HasFlatDimensionLT.isZero_tor {F : ModCat.{v} C} {n : ℕ} [h : F.HasFlatDimensionLT n]
    {i : ℕ} (hi : n ≤ i) (G : ModCat.{v} Cᵒᵖ) : IsZero (((tor i).obj G).obj F) := by
  cases n with
  | zero => exact ((tor i).obj G).map_isZero ((hasFlatDimensionLT_zero_iff_isZero F).1 h)
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact isZero_tor_succ_of_le ((hasFlatDimensionLE_iff_forall_isZero_tor F n).1 h) (by omega) G

/-- {lean}`F` has flat dimension $`< n` exactly when $`\operatorname{Tor}_i(G, F)` vanishes for
every right module $`G` and every $`i \ge n`. -/
theorem hasFlatDimensionLT_iff (F : ModCat.{v} C) (n : ℕ) :
    F.HasFlatDimensionLT n ↔ ∀ i, n ≤ i → ∀ G : ModCat.{v} Cᵒᵖ, IsZero (((tor i).obj G).obj F) :=
  ⟨fun _ _ hi G ↦ HasFlatDimensionLT.isZero_tor hi G, fun h ↦ ⟨fun _ hi _ _ _ _ ↦ h _ hi _⟩⟩

/-- A right module {lean}`G` has flat dimension $`< n` exactly when $`\operatorname{Tor}_i(G, F)`
vanishes for every left module $`F` and every $`i \ge n`. -/
theorem hasFlatDimensionLT_iff_forall_isZero_tor_obj (G : ModCat.{v} Cᵒᵖ) (n : ℕ) :
    G.HasFlatDimensionLT n ↔
      ∀ i, n ≤ i → ∀ F : ModCat.{v} C, IsZero (((tor i).obj G).obj F) :=
  (hasFlatDimensionLT_iff G n).trans <| forall₂_congr fun i _ ↦ forall_isZero_tor_op_iff i G

/-- A right module {lean}`G` has flat dimension $`\le n` exactly when
$`\operatorname{Tor}_{n+1}(G, F)` vanishes for every left module $`F`. -/
theorem hasFlatDimensionLE_iff_forall_isZero_tor_obj (G : ModCat.{v} Cᵒᵖ) (n : ℕ) :
    G.HasFlatDimensionLE n ↔ ∀ F : ModCat.{v} C, IsZero (((tor (n + 1)).obj G).obj F) :=
  (hasFlatDimensionLE_iff_forall_isZero_tor G n).trans (forall_isZero_tor_op_iff _ G)

/-- Having flat dimension $`< n` is invariant under isomorphism. -/
theorem hasFlatDimensionLT_of_iso {F F' : ModCat.{v} C} (e : F ≅ F') (n : ℕ)
    [F.HasFlatDimensionLT n] : F'.HasFlatDimensionLT n :=
  (hasFlatDimensionLT_iff F' n).2 fun _ hi G ↦
    (HasFlatDimensionLT.isZero_tor (F := F) hi G).of_iso (((tor _).obj G).mapIso e).symm

/-- Having flat dimension $`< n` passes to colimits of every small shape whose colimits of
abelian groups are exact, for instance to filtered colimits and to direct sums. -/
theorem HasFlatDimensionLT.of_isColimit {J : Type v} [Category.{v} J]
    [HasExactColimitsOfShape J AddCommGrpCat.{v}] {D : J ⥤ ModCat.{v} C} {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) [∀ j, (D.obj j).HasFlatDimensionLT n] :
    c.pt.HasFlatDimensionLT n :=
  (hasFlatDimensionLT_iff c.pt n).2 fun _ hi G ↦
    isZero_tor_obj_of_isColimit hc G _ fun _ ↦ HasFlatDimensionLT.isZero_tor hi G

/-- A module is flat exactly when it has flat dimension $`\le 0`. -/
theorem flat_iff_hasFlatDimensionLE_zero (F : ModCat.{v} C) :
    F.Flat ↔ F.HasFlatDimensionLE 0 := by
  rw [hasFlatDimensionLE_iff_forall_isZero_tor, flat_iff_forall_isZero_tor_one]

instance (F : ModCat.{v} C) [F.Flat] : F.HasFlatDimensionLT 1 :=
  (flat_iff_hasFlatDimensionLE_zero F).1 inferInstance

/-- A module of flat dimension $`\le 0` is flat. -/
instance (priority := low) (F : ModCat.{v} C) [F.HasFlatDimensionLT 1] : F.Flat :=
  (flat_iff_hasFlatDimensionLE_zero F).2 inferInstance

/-- A flat resolution of length at most {lean}`n` of a module whose projective resolution has a flat
{lean}`n`-th syzygy: the canonical truncation of the resolution in degrees $`0, \ldots, n`. -/
private theorem exists_flat_resolution_of_flat_opcycles {F : ModCat.{v} C}
    (P : ProjectiveResolution F) (n : ℕ) (hP : (P.complex.opcycles n).Flat) :
    ∃ (K : ChainComplex (ModCat.{v} C) ℕ) (π : K ⟶ (ChainComplex.single₀ _).obj F),
      QuasiIso π ∧ (∀ i, (K.X i).Flat) ∧ ∀ i, n < i → IsZero (K.X i) := by
  let e := ComplexShape.embeddingDownFin n
  let K := P.complex.truncGE e
  have hK (i : ℕ) (hi : n < i) : IsZero (K.X i) :=
    K.isZero_X_of_isStrictlySupported e i fun j hj ↦ by
      have := j.isLt
      simp only [e, ComplexShape.embeddingDownFin_f] at hj
      omega
  have : ((ChainComplex.single₀ (ModCat.{v} C)).obj F).IsStrictlySupported e :=
    ⟨fun i hi ↦ isZero_single_obj_X _ _ _ _ fun h ↦ hi 0 (by simp [e, h])⟩
  have : QuasiIso (truncGEMap P.π e) := (quasiIso_truncGEMap_iff _ _).2 fun _ _ _ ↦ inferInstance
  refine ⟨K, truncGEMap P.π e ≫ inv (((ChainComplex.single₀ _).obj F).πTruncGE e),
    inferInstance, fun i ↦ ?_, hK⟩
  by_cases hi : i ≤ n
  · let j : Fin (n + 1) := ⟨i, by omega⟩
    by_cases hb : e.BoundaryGE j
    · -- In the top degree `n` the truncation is the `n`-th syzygy.
      obtain rfl : i = n := by
        simpa [j, Fin.ext_iff] using (ComplexShape.boundaryGE_embeddingDownFin_iff n j).1 hb
      -- `e.f j` is `i` by definition (`ComplexShape.embeddingDownFin_f`).
      have : (P.complex.opcycles (e.f j)).Flat := hP
      exact Flat.of_iso (P.complex.truncGEXIsoOpcycles e (i := j) rfl hb).symm
    · -- Below the top degree the truncation agrees with the projective resolution.
      have : (P.complex.X (e.f j)).Flat :=
        flat_iff_forall_isZero_tor_one.2 fun G ↦ isZero_tor_succ_of_projective G _ 0
      exact Flat.of_iso (P.complex.truncGEXIso e (i := j) rfl hb).symm
  · exact Flat.of_isZero (hK i (by omega))

/-- Tor, flat resolution and syzygy characterizations of flat dimension $`\le n`:
1. {lean}`F` has flat dimension $`\le n`;
2. $`\operatorname{Tor}_i(G, F) = 0` for every right module $`G` and every $`i > n`;
3. $`\operatorname{Tor}_{n+1}(G, F) = 0` for every right module $`G`;
4. {lean}`F` has a flat resolution of length $`\le n`;
5. the {lean}`n`-th syzygy of every projective resolution of {lean}`F` is flat;
6. the {lean}`n`-th syzygy of some projective resolution of {lean}`F` is flat. -/
theorem hasFlatDimensionLE_tfae (F : ModCat.{v} C) (n : ℕ) :
    List.TFAE
      [F.HasFlatDimensionLE n,
        ∀ (G : ModCat.{v} Cᵒᵖ) (i : ℕ), n < i → IsZero (((tor i).obj G).obj F),
        ∀ G : ModCat.{v} Cᵒᵖ, IsZero (((tor (n + 1)).obj G).obj F),
        ∃ (K : ChainComplex (ModCat.{v} C) ℕ) (π : K ⟶ (ChainComplex.single₀ _).obj F),
          QuasiIso π ∧ (∀ i, (K.X i).Flat) ∧ ∀ i, n < i → IsZero (K.X i),
        ∀ P : ProjectiveResolution F, (P.complex.opcycles n).Flat,
        ∃ P : ProjectiveResolution F, (P.complex.opcycles n).Flat] := by
  tfae_have 1 ↔ 2 := (hasFlatDimensionLT_iff F (n + 1)).trans
    ⟨fun h G i hi ↦ h i hi G, fun h i hi G ↦ h G i hi⟩
  tfae_have 1 ↔ 3 := hasFlatDimensionLE_iff_forall_isZero_tor F n
  tfae_have 3 → 5 := fun h P ↦
    flat_iff_forall_isZero_tor_one.2 fun G ↦
      (P.isZero_tor_succ_iff_isZero_tor_one_opcycles G n).1 (h G)
  tfae_have 5 → 6 := fun h ↦ ⟨_, h (CategoryTheory.projectiveResolution F)⟩
  tfae_have 6 → 4 := fun ⟨P, hP⟩ ↦ exists_flat_resolution_of_flat_opcycles P n hP
  tfae_have 4 → 3 := fun ⟨K, π, _, hflat, hzero⟩ G ↦ by
    have hX (k m : ℕ) (G : ModCat.{v} Cᵒᵖ) : IsZero (((tor (m + 1)).obj G).obj (K.X k)) :=
      have := hflat k
      Flat.isZero_tor_succ m G
    -- As `K` vanishes in degree `n + 1`, its `n`-th syzygy is its flat term in degree `n`.
    have : (K.opcycles n).Flat :=
      have := hflat n
      Flat.of_iso (K.pOpcyclesIso (n + 1) n (by simp) ((hzero (n + 1) (by omega)).eq_of_src _ _))
    exact (isZero_tor_succ_iff_isZero_tor_one_opcycles π hX G n).2 (Flat.isZero_tor_one G)
  tfae_finish

/-- A module of projective dimension $`< n` has flat dimension $`< n`. -/
theorem hasFlatDimensionLT_of_hasProjectiveDimensionLT (F : ModCat.{v} C) (n : ℕ)
    [HasProjectiveDimensionLT F n] : F.HasFlatDimensionLT n := by
  induction n generalizing F with
  | zero =>
    exact (hasFlatDimensionLT_zero_iff_isZero F).2 (isZero_of_hasProjectiveDimensionLT_zero F)
  | succ n ih =>
    refine (hasFlatDimensionLE_iff_forall_isZero_tor F n).2 fun G ↦ ?_
    cases n with
    | zero => exact isZero_tor_succ_of_projective G F 0
    | succ n =>
      -- Shift along `0 → K → P → F → 0` with `P` projective.
      have hS := Projective.kernelShortComplex_shortExact F
      have : HasProjectiveDimensionLT (Projective.kernelShortComplex F).X₁ (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 inferInstance
      exact (hS.isZero_tor_add_two_X₃_iff G n (isZero_tor_succ_of_projective G _ n)
        (isZero_tor_succ_of_projective G _ (n + 1))).2
          (HasFlatDimensionLT.isZero_tor (F := (Projective.kernelShortComplex F).X₁) le_rfl G)

/-- The flat dimension of a left module {lean}`F`, the infimum of the $`d` in {name}`WithBot`
{lean}`ℕ∞` such that {lean}`F` has flat dimension $`< i` for every natural number $`i > d`. -/
def flatDimension (F : ModCat.{v} C) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → F.HasFlatDimensionLT i}

/-- The flat dimension of {lean}`F` unfolded: the infimum of the {name}`d` such that {lean}`F` has
flat dimension $`< i` for every natural number $`i > d`. -/
theorem flatDimension_def (F : ModCat.{v} C) :
    F.flatDimension = sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → F.HasFlatDimensionLT i} :=
  (rfl)

/-- The flat dimension of {lean}`F` is $`< n` exactly when {lean}`F` has flat dimension $`< n`. -/
theorem flatDimension_lt_iff {F : ModCat.{v} C} {n : ℕ} :
    F.flatDimension < n ↔ F.HasFlatDimensionLT n := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_lt_iff.2 ?_⟩
  · have : F.flatDimension ∈ _ := csInf_mem ⟨⊤, by simp⟩
    simp only [Set.mem_ofPred_eq] at this
    exact this _ h
  · obtain _ | n := n
    · exact ⟨⊥, fun _ _ ↦ F.hasFlatDimensionLT_of_ge 0 _ (by simp), by decide⟩
    · exact ⟨n, fun i hi ↦ F.hasFlatDimensionLT_of_ge (n + 1) _ (by simpa using hi),
        by simp [ENat.WithBot.lt_add_one_iff]⟩

/-- The flat dimension of {lean}`F` is $`\le n` exactly when {lean}`F` has flat dimension $`\le n`.
-/
theorem flatDimension_le_iff (F : ModCat.{v} C) (n : ℕ) :
    F.flatDimension ≤ n ↔ F.HasFlatDimensionLE n := by
  simp [← flatDimension_lt_iff, ← ENat.WithBot.lt_add_one_iff]

/-- The flat dimension of {lean}`F` is $`\ge n` exactly when {lean}`F` does not have flat dimension
$`< n`. -/
theorem flatDimension_ge_iff (F : ModCat.{v} C) (n : ℕ) :
    n ≤ F.flatDimension ↔ ¬ F.HasFlatDimensionLT n := by
  contrapose!; exact flatDimension_lt_iff

/-- Isomorphic modules have the same flat dimension. -/
theorem flatDimension_eq_of_iso {F F' : ModCat.{v} C} (e : F ≅ F') :
    F.flatDimension = F'.flatDimension := by
  simp only [flatDimension]
  congr! 5
  exact ⟨fun _ ↦ hasFlatDimensionLT_of_iso e _, fun _ ↦ hasFlatDimensionLT_of_iso e.symm _⟩

/-- The flat dimension of a module is {lean}`(⊥ : WithBot ℕ∞)` exactly when the module is zero. -/
theorem flatDimension_eq_bot_iff (F : ModCat.{v} C) : F.flatDimension = ⊥ ↔ IsZero F := by
  rw [← hasFlatDimensionLT_zero_iff_isZero, ← flatDimension_lt_iff, Nat.cast_zero,
    ← WithBot.lt_coe_bot, bot_eq_zero', WithBot.coe_zero]

/-- The flat dimension of a module is finite exactly when the module has flat dimension $`\le n`
for some natural number $`n`. -/
theorem flatDimension_ne_top_iff (F : ModCat.{v} C) :
    F.flatDimension ≠ ⊤ ↔ ∃ n, F.HasFlatDimensionLE n := by
  generalize hd : F.flatDimension = d
  induction d with
  | bot =>
    simp only [ne_eq, bot_ne_top, not_false_eq_true, true_iff]
    exact ⟨0, by simp [← flatDimension_le_iff, hd]⟩
  | coe d =>
    induction d with
    | top =>
      by_contra!
      simp only [WithBot.coe_top, ne_eq, not_true_eq_false, false_and, true_and, false_or] at this
      obtain ⟨n, hn⟩ := this
      rw [← flatDimension_le_iff, hd, WithBot.coe_top, top_le_iff] at hn
      exact ENat.natCast_ne_top _ ((WithBot.coe_eq_coe).1 hn)
    | coe d =>
      simp only [ne_eq, WithBot.coe_eq_top, ENat.natCast_ne_top, not_false_eq_true, true_iff]
      exact ⟨d, by simpa only [← flatDimension_le_iff] using! hd.le⟩

/-- A module has flat dimension $`\le 0` exactly when it is flat. -/
theorem flatDimension_le_zero_iff (F : ModCat.{v} C) : F.flatDimension ≤ 0 ↔ F.Flat := by
  rw [flat_iff_hasFlatDimensionLE_zero, ← flatDimension_le_iff, Nat.cast_zero]

/-- A flat module has flat dimension at most zero. -/
theorem Flat.flatDimension_le_zero (F : ModCat.{v} C) [F.Flat] : F.flatDimension ≤ 0 :=
  (flatDimension_le_zero_iff F).2 ‹_›

/-- A module has flat dimension zero exactly when it is flat and nonzero. -/
theorem flatDimension_eq_zero_iff (F : ModCat.{v} C) :
    F.flatDimension = 0 ↔ F.Flat ∧ ¬ IsZero F := by
  rw [← flatDimension_eq_bot_iff, flat_iff_hasFlatDimensionLE_zero, ← flatDimension_le_iff,
    ← WithBot.lt_zero_iff_eq_bot, not_lt, Nat.cast_zero, le_antisymm_iff]

/-- A module has flat dimension $`\ge 0` exactly when it is nonzero. -/
theorem flatDimension_ge_zero_iff (F : ModCat.{v} C) :
    0 ≤ F.flatDimension ↔ ¬ IsZero F := by
  rw [← Nat.cast_zero, flatDimension_ge_iff, hasFlatDimensionLT_zero_iff_isZero]

/-- The flat dimension of a module is at most its projective dimension. -/
theorem flatDimension_le_projectiveDimension (F : ModCat.{v} C) :
    F.flatDimension ≤ projectiveDimension F :=
  sInf_le_sInf fun _ hd i hi ↦
    have := hd i hi
    F.hasFlatDimensionLT_of_hasProjectiveDimensionLT i

/-- The projective dimension of {lean}`F` is at most its flat dimension exactly when every strict
bound on the flat dimension of {lean}`F` also bounds its projective dimension. -/
theorem projectiveDimension_le_flatDimension_iff (F : ModCat.{v} C) :
    projectiveDimension F ≤ F.flatDimension ↔
      ∀ n : ℕ, F.HasFlatDimensionLT n → HasProjectiveDimensionLT F n :=
  ⟨fun h _ hF ↦ projectiveDimension_lt_iff.1 (h.trans_lt (flatDimension_lt_iff.2 hF)),
    fun h ↦ sInf_le_sInf fun _ hd i hi ↦ h i (hd i hi)⟩

/-- *The $`\mathrm{FP}_\infty` lemma*, degreewise: if every term of a projective resolution
{lean}`P` of {lean}`F` is a finitely generated projective module, then {lean}`F` has flat dimension
$`< n` exactly when it has projective dimension $`< n`. -/
theorem hasFlatDimensionLT_iff_hasProjectiveDimensionLT_of_projectiveResolution
    {F : ModCat.{v} C} (P : ProjectiveResolution F) (hP : ∀ i, proj C (P.complex.X i)) (n : ℕ) :
    F.HasFlatDimensionLT n ↔ HasProjectiveDimensionLT F n := by
  refine ⟨fun h ↦ ?_, fun _ ↦ F.hasFlatDimensionLT_of_hasProjectiveDimensionLT n⟩
  cases n with
  | zero =>
    exact ((hasFlatDimensionLT_zero_iff_isZero F).1 h).hasProjectiveDimensionLT_zero
  | succ n =>
    -- The `n`-th syzygy is flat, and it is finitely presented as the cokernel of a morphism
    -- between finitely generated projectives, hence it is projective.
    have : (P.complex.opcycles n).Flat := by
      have := (hasFlatDimensionLE_tfae F n).out 1 5
      exact this.1 h P
    refine (P.hasProjectiveDimensionLE_iff_projective_opcycles n).2
      (Flat.projective_of_isFinitelyPresentedFunctor ?_)
    exact isFinitelyPresentedFunctor_of_isColimit_cokernelCofork
      (P.complex.opcyclesIsCokernel (n + 1) n (by simp))
      (proj_iff.1 (hP (n + 1))).2 (proj_iff_projective_and_isFinitelyPresentedFunctor.1 (hP n)).2

/-- *The $`\mathrm{FP}_\infty` lemma*: a module admitting a projective resolution by finitely
generated projective modules has equal flat and projective dimensions. -/
theorem flatDimension_eq_projectiveDimension_of_projectiveResolution (F : ModCat.{v} C)
    (P : ProjectiveResolution F) (hP : ∀ i, proj C (P.complex.X i)) :
    F.flatDimension = projectiveDimension F :=
  (flatDimension_le_projectiveDimension F).antisymm <|
    (projectiveDimension_le_flatDimension_iff F).2 fun n ↦
      (hasFlatDimensionLT_iff_hasProjectiveDimensionLT_of_projectiveResolution P hP n).1

/-- If every representable module is Noetherian, then a finitely generated module has equal flat
and projective dimensions, since it has a projective resolution by finite free modules. -/
theorem flatDimension_eq_projectiveDimension_of_isFinitelyGeneratedFunctor
    [∀ X : C, IsNoetherianObject ((yoneda C).obj X)] (F : ModCat.{v} C)
    (hF : IsFinitelyGeneratedFunctor F.obj) : F.flatDimension = projectiveDimension F := by
  obtain ⟨P, hP⟩ := exists_projectiveResolution_isFiniteFree F hF
  exact flatDimension_eq_projectiveDimension_of_projectiveResolution F P
    fun i ↦ proj_of_isFiniteFree (hP i)

end TauCeti.ModCat

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti (ModCat)
open TauCeti.ModCat (HasFlatDimensionLT hasFlatDimensionLE_iff_forall_isZero_tor)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- Dimension shifting for flat dimension: in a short exact sequence
$`0 \to F_1 \to F_2 \to F_3 \to 0` of left modules with $`F_2` flat, $`F_3` has flat dimension
$`\le n + 1` exactly when $`F_1` has flat dimension $`\le n`. -/
theorem hasFlatDimensionLT_X₃_iff {S : ShortComplex (ModCat.{v} C)} (hS : S.ShortExact) (n : ℕ)
    [S.X₂.Flat] : HasFlatDimensionLT S.X₃ (n + 2) ↔ HasFlatDimensionLT S.X₁ (n + 1) := by
  refine (hasFlatDimensionLE_iff_forall_isZero_tor S.X₃ (n + 1)).trans
    (Iff.trans ?_ (hasFlatDimensionLE_iff_forall_isZero_tor S.X₁ n).symm)
  exact forall_congr' fun G ↦ hS.isZero_tor_add_two_X₃_iff G n
    (TauCeti.ModCat.Flat.isZero_tor_succ n G) (TauCeti.ModCat.Flat.isZero_tor_succ (n + 1) G)

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Equivalence

open TauCeti (ModCat)
open TauCeti.ModCat (HasFlatDimensionLT HasFlatDimensionLE)

variable {S : Type u'} [Category.{v} S] [Preadditive S] [EssentiallySmall.{v} S]
  {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- An equivalence of module categories which preserves flatness preserves flat dimension $`\le n`,
as it carries flat resolutions of length $`\le n` to flat resolutions of length $`\le n`. -/
private theorem hasFlatDimensionLE_functor_obj (E : ModCat.{v} C ≌ ModCat.{v} S)
    (hE : ∀ F : ModCat.{v} C, F.Flat → (E.functor.obj F).Flat) (F : ModCat.{v} C) (n : ℕ)
    (hF : HasFlatDimensionLE F n) : HasFlatDimensionLE (E.functor.obj F) n := by
  obtain ⟨K, π, _, hflat, hzero⟩ := ((TauCeti.ModCat.hasFlatDimensionLE_tfae F n).out 1 4).1 hF
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have h := (TauCeti.ModCat.hasFlatDimensionLE_tfae (E.functor.obj F) n).out 1 4
  exact h.2 ⟨(E.functor.mapHomologicalComplex _).obj K,
      (E.functor.mapHomologicalComplex _).map π ≫
        (HomologicalComplex.singleMapHomologicalComplex E.functor _ 0).hom.app F,
      inferInstance, fun i ↦ hE _ (hflat i), fun i hi ↦ E.functor.map_isZero (hzero i hi)⟩

/-- An equivalence of module categories which preserves flatness preserves flat dimension
$`< n`. -/
private theorem hasFlatDimensionLT_functor_obj (E : ModCat.{v} C ≌ ModCat.{v} S)
    (hE : ∀ F : ModCat.{v} C, F.Flat → (E.functor.obj F).Flat) (F : ModCat.{v} C) (n : ℕ)
    (hF : HasFlatDimensionLT F n) : HasFlatDimensionLT (E.functor.obj F) n := by
  cases n with
  | zero =>
    exact (TauCeti.ModCat.hasFlatDimensionLT_zero_iff_isZero _).2
      (E.functor.map_isZero ((TauCeti.ModCat.hasFlatDimensionLT_zero_iff_isZero F).1 hF))
  | succ n => exact hasFlatDimensionLE_functor_obj E hE F n hF

/-- An equivalence of module categories which preserves and reflects flatness preserves and
reflects flat dimension $`< n`. -/
theorem hasFlatDimensionLT_functor_obj_iff (E : ModCat.{v} C ≌ ModCat.{v} S)
    (hE : ∀ F : ModCat.{v} C, (E.functor.obj F).Flat ↔ F.Flat) (F : ModCat.{v} C) (n : ℕ) :
    HasFlatDimensionLT (E.functor.obj F) n ↔ HasFlatDimensionLT F n := by
  refine ⟨fun h ↦ ?_, hasFlatDimensionLT_functor_obj E (fun F ↦ (hE F).2) F n⟩
  have : HasFlatDimensionLT (E.inverse.obj (E.functor.obj F)) n :=
    hasFlatDimensionLT_functor_obj E.symm (fun G hG ↦ (hE _).1
      (TauCeti.ModCat.Flat.of_iso (F := G) (E.counitIso.app G).symm)) _ n h
  exact TauCeti.ModCat.hasFlatDimensionLT_of_iso (F := E.inverse.obj (E.functor.obj F))
    (E.unitIso.symm.app F) n

/-- An equivalence of module categories which preserves and reflects flatness preserves flat
dimension. -/
theorem flatDimension_functor_obj (E : ModCat.{v} C ≌ ModCat.{v} S)
    (hE : ∀ F : ModCat.{v} C, (E.functor.obj F).Flat ↔ F.Flat) (F : ModCat.{v} C) :
    (E.functor.obj F).flatDimension = F.flatDimension := by
  simp only [TauCeti.ModCat.flatDimension_def, E.hasFlatDimensionLT_functor_obj_iff hE]

variable (e : S ≌ C) [e.functor.Additive]

/-- Restriction of a module along an additive equivalence preserves and reflects flat dimension
$`< n`. -/
theorem hasFlatDimensionLT_restrictModCat_functor_obj_iff (F : ModCat.{v} C) (n : ℕ) :
    HasFlatDimensionLT (e.restrictModCat.functor.obj F) n ↔ HasFlatDimensionLT F n :=
  e.restrictModCat.hasFlatDimensionLT_functor_obj_iff e.flat_restrictModCat_functor_iff F n

/-- Restriction of a module along an additive equivalence preserves flat dimension. -/
@[simp]
theorem flatDimension_restrictModCat_functor_obj (F : ModCat.{v} C) :
    (e.restrictModCat.functor.obj F).flatDimension = F.flatDimension :=
  e.restrictModCat.flatDimension_functor_obj e.flat_restrictModCat_functor_iff F

end CategoryTheory.Equivalence
