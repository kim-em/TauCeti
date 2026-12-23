/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Semistable and stable families of curves

Let $`X` be a prestable curve over an algebraically closed field $`K`
({name}`TauCeti.AlgebraicGeometry.PrestableFamily`): a proper connected curve with at worst nodes.
Its arithmetic genus is $`\dim_K H^1(X, \mathcal{O}_X)`. Its irreducible components and their nodes
are recorded by the dual graph {name}`AlgebraicGeometry.Scheme.dualGraph`, whose vertices are the
components of the normalization, of genus the genus of the normalized component. A rational tail is
a vertex of genus zero carrying one branch of a node, and a rational bridge one of genus zero
carrying two branches, neither from a self-node ({name}`TauCeti.DualGraph.IsRationalTail` and
{name}`TauCeti.DualGraph.IsRationalBridge`). Following the Stacks Project, $`X` is

* *semistable* ({forward}`AlgebraicGeometry.Scheme.IsSemistableCurve`) when its arithmetic genus is
  at least one and it has no rational tails;
* *stable* ({forward}`AlgebraicGeometry.Scheme.IsStableCurve`) when its arithmetic genus is at least
  two and it has neither rational tails nor rational bridges.

A prestable family $`f : X \longrightarrow S` is a *semistable family*
({forward}`TauCeti.AlgebraicGeometry.SemistableFamily`), respectively a *stable family*
({forward}`TauCeti.AlgebraicGeometry.StableFamily`), when the fibre
$`X \times_S \operatorname{Spec} \Omega` at every geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`, with $`\Omega` algebraically closed, is a
semistable, respectively stable, curve over $`\Omega`. Genus and components are thus tested after
extending the residue field to an algebraic closure, never on the components visible over a residue
field that is not algebraically closed.

The curve predicates are stated over algebraically closed fields only. The dual graph is defined
over any separably closed field, but over one that is not perfect a regular component of the
normalization can acquire a singularity after extension to the algebraic closure, so the genera of
its vertices need not be the geometric ones.

Both curve predicates are invariant under isomorphism over $`K` and under extension of algebraically
closed fields: the dual graph does not change ({name}`AlgebraicGeometry.Scheme.dualGraphIsoOfIso`
and {name}`CategoryTheory.IsPullback.dualGraphIso`), and neither does the dimension of
$`H^1(X, \mathcal{O}_X)`. The family results use only these two invariance properties, and are
proved once for any curve predicate that has them. Hence the family predicates are stable under base
change, invariant under isomorphism, and descend along surjective base change. Descent follows the
lifting argument of
{name (scope := "TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent")}`TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap.of_pullback`,
through the shared lemma
{name}`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective`: a geometric point of
the base lifts along a surjective morphism after an extension of algebraically closed fields. Over
an algebraically closed field $`K`, a prestable curve is a semistable or stable family over
$`\operatorname{Spec} K` exactly when it is a semistable or stable curve. A smooth curve has no
nodes, so it has neither rational tails nor bridges: a smooth prestable family is semistable or
stable exactly when its geometric fibres have arithmetic genus at least one or at least two.

The arithmetic genus is written $`\operatorname{finrank}_K H^1(X, \mathcal{O}_X)` rather than
{name (full := AlgebraicGeometry.Scheme.genus)}`Scheme.genus`, which needs $`H^1(X, \mathcal{O}_X)`
to be finite-dimensional as an instance; the two agree whenever it is
({name}`AlgebraicGeometry.Scheme.genus_def`). The lower bounds on the genus imply
finite-dimensionality, since {name}`Module.finrank` vanishes on infinite-dimensional spaces.
Comparing these predicates with the log-canonical degrees of the dual graph
({name}`TauCeti.DualGraph.IsSemistable` and {name}`TauCeti.DualGraph.IsStable`) goes through the
genus formula $`p_a(X) = \Sigma_v g_v + b_1`
({name (scope := "TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus")}`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus_dualGraph`);
that comparison is not carried out in this file.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.IsSemistableCurve` and
  {forward}`AlgebraicGeometry.Scheme.IsStableCurve`: semistable and stable prestable curves over an
  algebraically closed field.
* {forward}`TauCeti.AlgebraicGeometry.SemistableFamily` and
  {forward}`TauCeti.AlgebraicGeometry.StableFamily`: prestable families whose geometric fibres are
  semistable, respectively stable, curves.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isPullback_fiber`: the fibre of a prestable family along a
  morphism is the pullback of the family.
* {forward}`AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_iso`,
  {forward}`AlgebraicGeometry.Scheme.isStableCurve_iff_of_iso`,
  {forward}`AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_isPullback` and
  {forward}`AlgebraicGeometry.Scheme.isStableCurve_iff_of_isPullback`: invariance under isomorphism
  and under extension of algebraically closed fields.
* {forward}`AlgebraicGeometry.Scheme.isSemistableCurve_iff_of_smoothLocus_eq_top` and
  {forward}`AlgebraicGeometry.Scheme.isStableCurve_iff_of_smoothLocus_eq_top`: a smooth curve is
  semistable, respectively stable, exactly when its genus is at least one, respectively two.
* {forward}`TauCeti.AlgebraicGeometry.SemistableFamily.isStableUnderBaseChange` and
  {forward}`TauCeti.AlgebraicGeometry.StableFamily.isStableUnderBaseChange`: stability under base
  change.
* {forward}`TauCeti.AlgebraicGeometry.SemistableFamily.of_isPullback_of_surjective` and
  {forward}`TauCeti.AlgebraicGeometry.StableFamily.of_isPullback_of_surjective`: descent along a
  surjective base change.
* {forward}`TauCeti.AlgebraicGeometry.semistableFamily_iff_isSemistableCurve` and
  {forward}`TauCeti.AlgebraicGeometry.stableFamily_iff_isStableCurve`: over an algebraically closed
  field, the family predicates are the curve predicates.
* {forward}`TauCeti.AlgebraicGeometry.semistableFamily_iff_of_smooth` and
  {forward}`TauCeti.AlgebraicGeometry.stableFamily_iff_of_smooth`: smooth families.

## References

* [The Stacks Project, Section 109.21, Semistable curves](https://stacks.math.columbia.edu/tag/0E6X)
* [The Stacks Project, Section 109.22, Stable curves](https://stacks.math.columbia.edu/tag/0E73)
* P. Deligne and D. Mumford, _The irreducibility of the space of curves of given genus_,
  Publ. Math. IHÉS 36 (1969), 75–109, Definition 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Semistable and stable curves over an algebraically closed field -/

section Curve

variable (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- A prestable curve {lean}`X` over an algebraically closed field {lean}`K` is *semistable* when
its arithmetic genus $`\dim_K H^1(X, \mathcal{O}_X)` is at least one and its dual graph has no
rational tails, that is, no smooth rational component meets the rest of the curve in a single point.
-/
def IsSemistableCurve : Prop :=
  1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
    ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v

/-- A prestable curve {lean}`X` over an algebraically closed field {lean}`K` is *stable* when its
arithmetic genus $`\dim_K H^1(X, \mathcal{O}_X)` is at least two and its dual graph has neither
rational tails nor rational bridges, that is, no smooth rational component meets the rest of the
curve in one point or in two. -/
def IsStableCurve : Prop :=
  2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
    ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v ∧
      ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalBridge v

/-- Restatement of the definition of a semistable curve. -/
theorem isSemistableCurve_iff :
    X.IsSemistableCurve K ↔
      1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
        ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v :=
  Iff.rfl

/-- Restatement of the definition of a stable curve. -/
theorem isStableCurve_iff :
    X.IsStableCurve K ↔
      2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) ∧
        ∀ v, ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalTail v ∧
          ¬ (X.dualGraph (K := K) (ι := Empty) Empty.elim).IsRationalBridge v :=
  Iff.rfl

variable {X K}

/-- A stable curve is semistable. -/
theorem IsStableCurve.isSemistableCurve (h : X.IsStableCurve K) : X.IsSemistableCurve K :=
  ⟨one_le_two.trans h.1, fun v ↦ (h.2 v).1⟩

/-! ### Invariance under isomorphism -/

variable {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of K))]
  (e : X ≅ Y) (he : e.hom ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K))

include he in
/-- *Semistability is invariant under isomorphism* of prestable curves over {lean}`K`. -/
theorem isSemistableCurve_iff_of_iso : X.IsSemistableCurve K ↔ Y.IsSemistableCurve K := by
  have : e.hom.IsOver (Spec (.of K)) := ⟨he⟩
  let I := dualGraphIsoOfIso (K := K) e he (ι := Empty) Empty.elim Empty.elim (fun i ↦ i.elim)
  rw [isSemistableCurve_iff, isSemistableCurve_iff, e.hom.finrank_cohomology_trivial_of_isIso K 1]
  exact and_congr_right' <| I.vertexEquiv.forall_congr fun _ ↦
    not_congr I.isRationalTail_vertexEquiv_iff.symm

include he in
/-- *Stability is invariant under isomorphism* of prestable curves over {lean}`K`. -/
theorem isStableCurve_iff_of_iso : X.IsStableCurve K ↔ Y.IsStableCurve K := by
  have : e.hom.IsOver (Spec (.of K)) := ⟨he⟩
  let I := dualGraphIsoOfIso (K := K) e he (ι := Empty) Empty.elim Empty.elim (fun i ↦ i.elim)
  rw [isStableCurve_iff, isStableCurve_iff, e.hom.finrank_cohomology_trivial_of_isIso K 1]
  exact and_congr_right' <| I.vertexEquiv.forall_congr fun _ ↦
    and_congr (not_congr I.isRationalTail_vertexEquiv_iff.symm)
      (not_congr I.isRationalBridge_vertexEquiv_iff.symm)

end Curve

/-! ### Invariance under extension of algebraically closed fields -/

section FieldExtension

variable {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra K L]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
  [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of L))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))

include H in
/-- *Semistability is invariant under extension of algebraically closed fields.* If {lean}`Y` is the
base change of a prestable curve {lean}`X` over {lean}`K` to an algebraically closed extension
{lean}`L`, then {lean}`Y` is semistable exactly when {lean}`X` is. -/
theorem isSemistableCurve_iff_of_isPullback : Y.IsSemistableCurve L ↔ X.IsSemistableCurve K := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  rw [isSemistableCurve_iff, isSemistableCurve_iff, finrank_cohomology_trivial_eq_of_isPullback H]
  exact and_congr_right' <| H.dualGraphIso.vertexEquiv.forall_congr fun _ ↦
    not_congr H.dualGraphIso.isRationalTail_vertexEquiv_iff.symm

include H in
/-- *Stability is invariant under extension of algebraically closed fields.* If {lean}`Y` is the
base change of a prestable curve {lean}`X` over {lean}`K` to an algebraically closed extension
{lean}`L`, then {lean}`Y` is stable exactly when {lean}`X` is. -/
theorem isStableCurve_iff_of_isPullback : Y.IsStableCurve L ↔ X.IsStableCurve K := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  rw [isStableCurve_iff, isStableCurve_iff, finrank_cohomology_trivial_eq_of_isPullback H]
  exact and_congr_right' <| H.dualGraphIso.vertexEquiv.forall_congr fun _ ↦
    and_congr (not_congr H.dualGraphIso.isRationalTail_vertexEquiv_iff.symm)
      (not_congr H.dualGraphIso.isRationalBridge_vertexEquiv_iff.symm)

end FieldExtension

/-! ### Smooth curves -/

section Smooth

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- *A smooth curve is semistable exactly when its genus is at least one*: it has no rational
tails. -/
theorem isSemistableCurve_iff_of_smoothLocus_eq_top (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    X.IsSemistableCurve K ↔
      1 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  refine (isSemistableCurve_iff X K).trans (and_iff_left fun v hv ↦ ?_)
  have := X.valence_dualGraph_eq_zero_of_smoothLocus_eq_top Empty.elim hs v
  rw [DualGraph.isRationalTail_iff] at hv
  omega

/-- *A smooth curve is stable exactly when its genus is at least two*: it has neither rational
tails nor rational bridges. -/
theorem isStableCurve_iff_of_smoothLocus_eq_top (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    X.IsStableCurve K ↔
      2 ≤ Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  refine (isStableCurve_iff X K).trans (and_iff_left fun v ↦ ?_)
  have := X.valence_dualGraph_eq_zero_of_smoothLocus_eq_top Empty.elim hs v
  rw [DualGraph.isRationalTail_iff, DualGraph.isRationalBridge_iff]
  omega

end Smooth

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable {X S T P : Scheme.{u}}

/-! ### Semistable and stable families -/

/-- A *semistable family* is a prestable family $`f : X \longrightarrow S` whose geometric fibres
are semistable curves: for every algebraically closed field $`\Omega` and every geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`, the fibre
$`X \times_S \operatorname{Spec} \Omega` has arithmetic genus at least one and no rational tails. -/
class SemistableFamily (f : X ⟶ S) : Prop extends PrestableFamily f where
  /-- Every geometric fibre is a semistable curve. -/
  isSemistableCurve_fiber (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω

/-- A *stable family* is a prestable family $`f : X \longrightarrow S` whose geometric fibres are
stable curves: for every algebraically closed field $`\Omega` and every geometric point
$`x : \operatorname{Spec} \Omega \longrightarrow S`, the fibre
$`X \times_S \operatorname{Spec} \Omega` has arithmetic genus at least two and neither rational
tails nor rational bridges. -/
class StableFamily (f : X ⟶ S) : Prop extends PrestableFamily f where
  /-- Every geometric fibre is a stable curve. -/
  isStableCurve_fiber (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω

/-- A prestable family is semistable exactly when its geometric fibres are semistable curves. -/
theorem semistableFamily_iff (f : X ⟶ S) [PrestableFamily f] :
    SemistableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω :=
  ⟨fun h ↦ h.isSemistableCurve_fiber, fun h ↦ ⟨h⟩⟩

/-- A prestable family is stable exactly when its geometric fibres are stable curves. -/
theorem stableFamily_iff (f : X ⟶ S) [PrestableFamily f] :
    StableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω :=
  ⟨fun h ↦ h.isStableCurve_fiber, fun h ↦ ⟨h⟩⟩

/-- A stable family is semistable. -/
instance StableFamily.semistableFamily (f : X ⟶ S) [StableFamily f] : SemistableFamily f :=
  ⟨fun Ω _ _ x ↦ (StableFamily.isStableCurve_fiber Ω x).isSemistableCurve⟩

/-- The fibre of a prestable family {lean}`f` along $`x : T \longrightarrow S` is the pullback of
{lean}`f` along {lean}`x`, with the first projection to {lean}`X` and its structure morphism to
{lean}`T`. -/
theorem isPullback_fiber (f : X ⟶ S) [PrestableFamily f] (x : T ⟶ S) :
    IsPullback (P := ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total)
      (Limits.pullback.fst f x)
      (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ T) f x :=
  -- The total space of the fibre is `Limits.pullback f x` and its structure morphism is the
  -- second projection (`PointedPrestableFamily.pullback_total`,
  -- `PointedPrestableFamily.pullback_toBase` and
  -- `PointedPrestableFamily.ofPrestableFamily_toBase`).
  IsPullback.of_hasPullback f x

/-! ### Predicates on geometric fibres

The family results below use only two properties of the curve predicates: invariance under
isomorphism over $`K` and under extension of algebraically closed fields. They are proved once here,
for any predicate $`C` on prestable curves with these properties, and applied to
{forward}`AlgebraicGeometry.Scheme.IsSemistableCurve` and
{forward}`AlgebraicGeometry.Scheme.IsStableCurve` below. -/

section FiberPredicate

variable (C : ∀ (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
    [PrestableFamily (X ↘ Spec (.of K))], Prop)
  (hiso : ∀ {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
    [PrestableFamily (X ↘ Spec (.of K))] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [PrestableFamily (Y ↘ Spec (.of K))] (e : X ≅ Y),
    e.hom ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K) → (C X K ↔ C Y K))
  (hext : ∀ {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
    [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of L))] {g : Y ⟶ X},
    IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) → (C Y L ↔ C X K))

include hiso in
/-- A predicate invariant under isomorphism holds for the fibre of a prestable family at a
geometric point exactly when it holds for any pullback of the family along the point. -/
private theorem fiber_iff_of_isPullback {f : X ⟶ S} [PrestableFamily f] {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ S} {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
    [PrestableFamily (Y ↘ Spec (.of Ω))] {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) :
    C ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total Ω ↔ C Y Ω :=
  (hiso (H.isoIsPullback _ _ (isPullback_fiber f x))
    (H.isoIsPullback_hom_snd _ _ (isPullback_fiber f x))).symm

include hiso in
/-- A predicate invariant under isomorphism that holds on the geometric fibres of a prestable family
holds on the geometric fibres of its base change: the fibre of {lean}`snd` at {lean}`y` is the fibre
of {lean}`f` at $`y \gg g`. -/
private theorem fiber_of_isPullback {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [PrestableFamily f] [PrestableFamily snd] (h : IsPullback fst snd f g)
    (hf : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      C ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total Ω)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ T) :
    C ((PointedPrestableFamily.ofPrestableFamily snd).pullback y).total Ω :=
  (fiber_iff_of_isPullback C hiso ((isPullback_fiber snd y).paste_horiz h)).1 (hf Ω _)

include hext in
/-- A predicate invariant under extension of algebraically closed fields descends from the geometric
fibres of the base change of a prestable family along a surjective {lean}`g` to the geometric fibres
of the family. A geometric point {lean}`x` of {lean}`S` lifts to a geometric point $`y` of {lean}`T`
after an extension $`\Omega \longrightarrow \Omega'`
({name}`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective`), and the fibre of
{lean}`snd` at $`y` is the extension to $`\Omega'` of the fibre of {lean}`f` at {lean}`x`. -/
private theorem fiber_of_isPullback_of_surjective {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S}
    {g : T ⟶ S} [PrestableFamily f] [PrestableFamily snd] (h : IsPullback fst snd f g)
    [Surjective g]
    (hs : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ T),
      C ((PointedPrestableFamily.ofPrestableFamily snd).pullback y).total Ω)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    C ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total Ω := by
  obtain ⟨Ω', _, _, _, y, hy⟩ := g.exists_comp_eq_specMap_comp_of_surjective x
  -- The fibre of `snd` at `y` maps to the fibre of `f` at `x`; the outer square over `y ≫ g` and
  -- the square of the fibre at `x` are pullbacks, hence so is the square between the fibres.
  have outer := (isPullback_fiber snd y).paste_horiz h
  rw [hy] at outer
  have hx := isPullback_fiber f x
  let b := hx.lift (Limits.pullback.fst snd y ≫ fst)
    ((((PointedPrestableFamily.ofPrestableFamily snd).pullback y).total ↘ Spec (.of Ω')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')))
    (outer.w.trans (Category.assoc _ _ _).symm)
  have hb : b ≫ Limits.pullback.fst f x = Limits.pullback.fst snd y ≫ fst := hx.lift_fst _ _ _
  exact (hext (IsPullback.of_right (hb ▸ outer) (hx.lift_snd _ _ _) hx)).1 (hs Ω' y)

/-- Every geometric point of $`\operatorname{Spec} K` is the scalar extension to an extension field
{lean}`Ω`: the fibre of {lean}`X` at it is a pullback of {lean}`X` along
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K`. -/
private theorem exists_isPullback_fiber (X : Scheme.{u}) (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] (Ω : Type u) [Field Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of K)) :
    ∃ _ : Algebra K Ω,
      IsPullback
        (P := ((PointedPrestableFamily.ofPrestableFamily (X ↘ Spec (.of K))).pullback x).total)
        (Limits.pullback.fst (X ↘ Spec (.of K)) x)
        (((PointedPrestableFamily.ofPrestableFamily (X ↘ Spec (.of K))).pullback x).total ↘
          Spec (.of Ω))
        (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = x := ⟨Spec.preimage x, Spec.map_preimage x⟩
  -- For the algebra structure `φ.hom.toAlgebra`, `algebraMap K Ω` is `φ.hom` by definition, so
  -- the fibre square of `Spec.map φ` is the required square.
  exact ⟨φ.hom.toAlgebra, isPullback_fiber _ _⟩

include hiso hext in
/-- Over an algebraically closed field {lean}`K`, a predicate invariant under isomorphism and under
extension of algebraically closed fields holds on the geometric fibres of a prestable curve
{lean}`X` exactly when it holds for {lean}`X`. -/
private theorem forall_fiber_iff (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K]
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of K)),
      C ((PointedPrestableFamily.ofPrestableFamily (X ↘ Spec (.of K))).pullback x).total Ω) ↔
      C X K := by
  refine ⟨fun h ↦ (fiber_iff_of_isPullback C hiso (IsPullback.id_horiz _)).1 (h K (𝟙 _)),
    fun h Ω _ _ x ↦ ?_⟩
  obtain ⟨_, H⟩ := exists_isPullback_fiber X K Ω x
  exact (hext H).2 h

end FiberPredicate

section Fiber

variable {f : X ⟶ S} [PrestableFamily f] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  {x : Spec (.of Ω) ⟶ S} {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
  [PrestableFamily (Y ↘ Spec (.of Ω))] {g : Y ⟶ X}

/-- The fibre of a prestable family at a geometric point is semistable exactly when any pullback
of the family along the point is. -/
theorem isSemistableCurve_fiber_iff_of_isPullback (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsSemistableCurve Ω ↔
      Y.IsSemistableCurve Ω :=
  fiber_iff_of_isPullback _ Scheme.isSemistableCurve_iff_of_iso H

/-- The fibre of a prestable family at a geometric point is stable exactly when any pullback of
the family along the point is. -/
theorem isStableCurve_fiber_iff_of_isPullback (H : IsPullback g (Y ↘ Spec (.of Ω)) f x) :
    ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total.IsStableCurve Ω ↔
      Y.IsStableCurve Ω :=
  fiber_iff_of_isPullback _ Scheme.isStableCurve_iff_of_iso H

end Fiber

/-! ### Base change -/

section BaseChange

variable {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- *Semistable families are stable under base change.* -/
theorem SemistableFamily.of_isPullback (h : IsPullback fst snd f g) [SemistableFamily f] :
    SemistableFamily snd := by
  have := PrestableFamily.of_isPullback h
  exact ⟨fiber_of_isPullback _ Scheme.isSemistableCurve_iff_of_iso h
    SemistableFamily.isSemistableCurve_fiber⟩

/-- *Stable families are stable under base change.* -/
theorem StableFamily.of_isPullback (h : IsPullback fst snd f g) [StableFamily f] :
    StableFamily snd := by
  have := PrestableFamily.of_isPullback h
  exact ⟨fiber_of_isPullback _ Scheme.isStableCurve_iff_of_iso h
    StableFamily.isStableCurve_fiber⟩

/-- Semistable families are stable under base change. -/
instance SemistableFamily.isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @SemistableFamily.{u} where
  of_isPullback h hf := by
    have := hf
    exact SemistableFamily.of_isPullback h

/-- Stable families are stable under base change. -/
instance StableFamily.isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @StableFamily.{u} where
  of_isPullback h hf := by
    have := hf
    exact StableFamily.of_isPullback h

/-- Semistable families are invariant under isomorphisms of arrows. -/
instance SemistableFamily.respectsIso : MorphismProperty.RespectsIso @SemistableFamily.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Stable families are invariant under isomorphisms of arrows. -/
instance StableFamily.respectsIso : MorphismProperty.RespectsIso @StableFamily.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- The base change of a semistable family along any morphism is semistable. -/
instance SemistableFamily.pullback_snd (f : X ⟶ S) (g : T ⟶ S) [SemistableFamily f] :
    SemistableFamily (Limits.pullback.snd f g) :=
  of_isPullback (.of_hasPullback f g)

/-- The base change of a semistable family along any morphism is semistable. -/
instance SemistableFamily.pullback_fst (f : X ⟶ S) (g : T ⟶ S) [SemistableFamily g] :
    SemistableFamily (Limits.pullback.fst f g) :=
  of_isPullback (IsPullback.of_hasPullback f g).flip

/-- The base change of a stable family along any morphism is stable. -/
instance StableFamily.pullback_snd (f : X ⟶ S) (g : T ⟶ S) [StableFamily f] :
    StableFamily (Limits.pullback.snd f g) :=
  of_isPullback (.of_hasPullback f g)

/-- The base change of a stable family along any morphism is stable. -/
instance StableFamily.pullback_fst (f : X ⟶ S) (g : T ⟶ S) [StableFamily g] :
    StableFamily (Limits.pullback.fst f g) :=
  of_isPullback (IsPullback.of_hasPullback f g).flip

end BaseChange

/-! ### Descent along surjective base change -/

section Descent

variable {fst : P ⟶ X} {snd : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- *Semistability descends along surjective base change.* If the base change {lean}`snd` of a
prestable family {lean}`f` along a surjective morphism {lean}`g` is a semistable family, so is
{lean}`f`. -/
theorem SemistableFamily.of_isPullback_of_surjective [PrestableFamily f]
    (h : IsPullback fst snd f g) [Surjective g] [SemistableFamily snd] : SemistableFamily f :=
  ⟨fiber_of_isPullback_of_surjective _ Scheme.isSemistableCurve_iff_of_isPullback h
    SemistableFamily.isSemistableCurve_fiber⟩

/-- *Stability descends along surjective base change.* If the base change {lean}`snd` of a prestable
family {lean}`f` along a surjective morphism {lean}`g` is a stable family, so is {lean}`f`. -/
theorem StableFamily.of_isPullback_of_surjective [PrestableFamily f]
    (h : IsPullback fst snd f g) [Surjective g] [StableFamily snd] : StableFamily f :=
  ⟨fiber_of_isPullback_of_surjective _ Scheme.isStableCurve_iff_of_isPullback h
    StableFamily.isStableCurve_fiber⟩

/-- A prestable family is semistable exactly when its base change along a surjective morphism
is. -/
theorem semistableFamily_pullback_snd_iff (f : X ⟶ S) [PrestableFamily f] (g : T ⟶ S)
    [Surjective g] : SemistableFamily (Limits.pullback.snd f g) ↔ SemistableFamily f :=
  ⟨fun _ ↦ .of_isPullback_of_surjective (.of_hasPullback f g), fun _ ↦ inferInstance⟩

/-- A prestable family is stable exactly when its base change along a surjective morphism is. -/
theorem stableFamily_pullback_snd_iff (f : X ⟶ S) [PrestableFamily f] (g : T ⟶ S)
    [Surjective g] : StableFamily (Limits.pullback.snd f g) ↔ StableFamily f :=
  ⟨fun _ ↦ .of_isPullback_of_surjective (.of_hasPullback f g), fun _ ↦ inferInstance⟩

end Descent

/-! ### Families over an algebraically closed field -/

section Field

variable (X) (K : Type u) [Field K] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- *Over an algebraically closed field, a semistable family is a semistable curve.* -/
theorem semistableFamily_iff_isSemistableCurve :
    SemistableFamily (X ↘ Spec (.of K)) ↔ X.IsSemistableCurve K :=
  (semistableFamily_iff _).trans <| forall_fiber_iff _ Scheme.isSemistableCurve_iff_of_iso
    Scheme.isSemistableCurve_iff_of_isPullback X K

/-- *Over an algebraically closed field, a stable family is a stable curve.* -/
theorem stableFamily_iff_isStableCurve :
    StableFamily (X ↘ Spec (.of K)) ↔ X.IsStableCurve K :=
  (stableFamily_iff _).trans <| forall_fiber_iff _ Scheme.isStableCurve_iff_of_iso
    Scheme.isStableCurve_iff_of_isPullback X K

end Field

/-! ### Smooth families -/

section Smooth

variable (f : X ⟶ S) [PrestableFamily f] [Smooth f]

/-- The geometric fibres of a smooth family are smooth. -/
private theorem smoothLocus_fiber_eq_top (Ω : Type u) [Field Ω] (x : Spec (.of Ω) ⟶ S) :
    (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ Spec (.of Ω)).smoothLocus =
      ⊤ :=
  have : Smooth (((PointedPrestableFamily.ofPrestableFamily f).pullback x).total ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_fiber f x) inferInstance
  Scheme.Hom.smoothLocus_eq_top _

/-- *A smooth prestable family is semistable exactly when its geometric fibres have arithmetic
genus at least one.* -/
theorem semistableFamily_iff_of_smooth :
    SemistableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      1 ≤ Module.finrank Ω (Cohomology (InvertibleSheaf.trivial
        ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total).obj 1) := by
  rw [semistableFamily_iff]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦
    Scheme.isSemistableCurve_iff_of_smoothLocus_eq_top (smoothLocus_fiber_eq_top f Ω x)

/-- *A smooth prestable family is stable exactly when its geometric fibres have arithmetic genus
at least two.* -/
theorem stableFamily_iff_of_smooth :
    StableFamily f ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      2 ≤ Module.finrank Ω (Cohomology (InvertibleSheaf.trivial
        ((PointedPrestableFamily.ofPrestableFamily f).pullback x).total).obj 1) := by
  rw [stableFamily_iff]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦
    Scheme.isStableCurve_iff_of_smoothLocus_eq_top (smoothLocus_fiber_eq_top f Ω x)

end Smooth

end TauCeti.AlgebraicGeometry
