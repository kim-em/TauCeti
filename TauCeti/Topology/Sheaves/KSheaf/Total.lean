/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import TauCeti.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Algebra.Homology.TotalComplex.Functor
public import TauCeti.Algebra.Homology.TotalComplex.ObjectProperty
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Total complexes of finite sequences of homotopy K-sheaves

A finite sequence $`F_a \longrightarrow F_{a+1} \longrightarrow \cdots \longrightarrow F_b` of
K-presheaves of cochain complexes whose adjacent maps compose to zero is a K-presheaf $`F` of double
complexes indexed by $`\mathbb{Z} \times \mathbb{Z}` whose columns $`K \mapsto F(K)_p` vanish for
$`p \notin [a, b]`. Its total complex $`K \mapsto \operatorname{Tot}(F(K))`, in degree $`n` the sum
of the $`F(K)_p` in degree $`n - p`, is the K-presheaf
{name (full := CategoryTheory.Functor.totalComplex)}`totalComplex` of $`F` at
{lean}`ComplexShape.up ℤ` ({name}`CategoryTheory.Functor.totalComplex`).

*Pardon's Lemma A.2.11* ({forward}`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`). If every column
of $`F` is a homotopy K-sheaf, then so is the total complex. For two columns this is the case of
mapping cones ({name}`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`). Virtual cochain
complexes of implicit atlases are assembled from homotopy K-sheaves by such finite totals, for
instance the flag totals of interval diagrams, and this lemma is what keeps them homotopy K-sheaves.

The proof applies the general statement for a property of functors closed under isomorphisms,
extensions and shifts and containing zero ({name}`CategoryTheory.ObjectProperty.prop_totalComplex`):
homotopy K-sheaves are closed under extensions
({name}`CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₂`) and shifts
({name}`TopCat.KPresheaf.IsHomotopyKSheaf.comp_shiftFunctor`). The same statement for the
Mayer–Vietoris axiom alone ({forward}`TopCat.KPresheaf.mayerVietorisProperty_totalComplex`) needs no
colimit assumptions; it is used for the total Čech complexes of finite compact covers. The same
statement for the colimit axiom alone
({forward}`TopCat.KPresheaf.colimitAxiomProperty_totalComplex`) applies to totals of complexes of
K-presheaves which are not homotopy K-sheaves, such as the degree $`0` cohomology of pure homotopy
K-sheaves in Pardon's Proposition A.5.4.

*First-quadrant bicomplexes.* The flag totals of interval diagrams are total complexes of
bicomplexes indexed by $`\mathbb{N} \times \mathbb{N}` with homological differentials, read in
cochain degrees $`N - \cdot` through the embedding $`n \mapsto N - n`
({forward_lean}`ComplexShape.embeddingUpIntLE N`). For a K-presheaf $`G` of such bicomplexes with
finitely many nonzero rows, the total complex read in cochain degrees $`N - \cdot` is a homotopy
K-sheaf as soon as each row $`q`, read in cochain degrees $`N - q - \cdot`, is one
({forward}`TopCat.KPresheaf.isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor`).
The proof is the same induction, splitting off the row $`0` by the degreewise split short exact
sequence
$`\operatorname{row}_0 \longrightarrow \operatorname{Tot} \longrightarrow \operatorname{Tot}(\text{rows} \ge 1)[1]`
({name}`HomologicalComplex₂.rowZeroShortComplex`); the rows $`\ge 1` placed one degree higher and
read in cochain degrees $`N - \cdot` are read in cochain degrees $`N - 1 - \cdot`
({name}`ComplexShape.Embedding.extendFunctorCompExtendFunctorIso`).

## Main results

* {forward}`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`: the total complex of a K-presheaf of
  double complexes with finitely many nonzero columns, all homotopy K-sheaves, is a homotopy
  K-sheaf.
* {forward}`TopCat.KPresheaf.mayerVietorisProperty_totalComplex`: the same for the Mayer–Vietoris
  axiom.
* {forward}`TopCat.KPresheaf.colimitAxiomProperty_totalComplex`: the same for the colimit axiom.
* {forward}`TopCat.KPresheaf.isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor`:
  the same for first-quadrant bicomplexes with finitely many nonzero rows, read in cochain degrees.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.2, Definition A.2.5 and
  Lemma A.2.11.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]

/-- *Pardon's Lemma A.2.11 for the Mayer–Vietoris axiom.* Let {lean}`F` be a K-presheaf of double
complexes indexed by $`\mathbb{Z} \times \mathbb{Z}` with $`F_p = F(-)_p = 0` for
$`p \notin [a, b]`. If every $`F_p` with $`a \le p \le b` satisfies the Mayer–Vietoris axiom, then
so does the total complex $`K \mapsto \operatorname{Tot}(F(K))`. -/
theorem mayerVietorisProperty_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b →
      mayerVietorisProperty X C (F ⋙ HomologicalComplex.eval _ _ p)) :
    mayerVietorisProperty X C (F.totalComplex (ComplexShape.up ℤ)) :=
  (mayerVietorisProperty X C).prop_totalComplex
    (fun _ n h ↦ mayerVietorisProperty_comp_shiftFunctor h n) F a b hF hcol

variable [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]

/-- *Pardon, Lemma A.2.11.* Let {lean}`F` be a K-presheaf of double complexes indexed by
$`\mathbb{Z} \times \mathbb{Z}`, that is a sequence
$`\cdots \longrightarrow F_p \longrightarrow F_{p+1} \longrightarrow \cdots` of K-presheaves of
cochain complexes $`F_p = F(-)_p` whose adjacent maps compose to zero, and suppose that $`F_p = 0`
for $`p \notin [a, b]`. If every $`F_p` with $`a \le p \le b` is a homotopy K-sheaf, then the total
complex $`K \mapsto \operatorname{Tot}(F(K))` is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b → IsHomotopyKSheaf (F ⋙ HomologicalComplex.eval _ _ p)) :
    IsHomotopyKSheaf (F.totalComplex (ComplexShape.up ℤ)) :=
  (isHomotopyKSheafProperty_iff _).1 <| (isHomotopyKSheafProperty X C).prop_totalComplex
    (fun _ n h ↦ (isHomotopyKSheafProperty_iff _).2
      (((isHomotopyKSheafProperty_iff _).1 h).comp_shiftFunctor n)) F a b hF
    fun p hp hp' ↦ (isHomotopyKSheafProperty_iff _).2 (hcol p hp hp')

/-- *Pardon's Lemma A.2.11 for the colimit axiom.* Let {lean}`F` be a K-presheaf of double complexes
indexed by $`\mathbb{Z} \times \mathbb{Z}` with $`F_p = F(-)_p = 0` for $`p \notin [a, b]`. If every
$`F_p` with $`a \le p \le b` satisfies the colimit axiom, then so does the total complex
$`K \mapsto \operatorname{Tot}(F(K))`: for every compact set {lean}`K`, the map to
$`\operatorname{Tot}(F(K))` from a colimit over the compact neighbourhoods of {lean}`K` is a
quasi-isomorphism. -/
theorem colimitAxiomProperty_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b →
      colimitAxiomProperty X C (F ⋙ HomologicalComplex.eval _ _ p)) :
    colimitAxiomProperty X C (F.totalComplex (ComplexShape.up ℤ)) :=
  (colimitAxiomProperty X C).prop_totalComplex
    (fun _ n h ↦ colimitAxiomProperty_comp_shiftFunctor h n) F a b hF hcol

/-! ### First-quadrant bicomplexes read in cochain degrees -/

section FirstQuadrant

open ComplexShape HomologicalComplex₂

variable (G : KPresheaf (HomologicalComplex₂ C (down ℕ) (down ℕ)) X)

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The short complex
$`\operatorname{row}_0 \longrightarrow \operatorname{Tot} \longrightarrow \operatorname{Tot}(\text{rows} \ge 1)[1]`
of the values of {lean}`G`, as a short complex of K-presheaves of chain complexes. -/
private noncomputable def rowZeroKShortComplex : ShortComplex (KPresheaf (ChainComplex C ℕ) X) where
  X₁ := G ⋙ (HomologicalComplex.eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)
  X₂ := G ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ)
  X₃ := G ⋙ rowsSuccFunctor C ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ) ⋙
    (embeddingDownNatAdd 1).extendFunctor C
  f := { app K := rowZeroι (G.obj K), naturality _ _ h := rowZeroι_naturality (G.map h) }
  g := { app K := dropRowZero (G.obj K), naturality _ _ h := dropRowZero_naturality (G.map h) }
  zero := by
    ext K : 2
    exact rowZeroι_dropRowZero (G.obj K)

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The short complex
$`\operatorname{row}_0 \longrightarrow \operatorname{Tot} \longrightarrow \operatorname{Tot}(\text{rows} \ge 1)[1]`,
read in cochain degrees $`N - \cdot`, is short exact: it is split in each degree. -/
private lemma shortExact_rowZeroKShortComplex_map (N : ℤ) :
    ((rowZeroKShortComplex G).map
      ((Functor.whiskeringRight _ _ _).obj ((embeddingUpIntLE N).extendFunctor C))).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun K ↦
    -- at `K` it is the short complex `rowZeroShortComplex (G.obj K)` read in degrees `N - •`
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
      ((rowZeroShortComplex_shortExact (G.obj K)).extend (embeddingUpIntLE N))

/-- *Pardon's Lemma A.2.11 for first-quadrant bicomplexes.* Let {lean}`G` be a K-presheaf of
bicomplexes indexed by $`\mathbb{N} \times \mathbb{N}`, with homological differentials, whose rows
$`q \ge n` vanish, and let {lean}`N` be an integer. If every row $`q < n`, the complex
$`p \mapsto (G(K)_p)_q` read in cochain degrees $`N - q - \cdot`, is a homotopy K-sheaf, then the
total complex $`K \mapsto \operatorname{Tot}(G(K))` read in cochain degrees $`N - \cdot` is a
homotopy K-sheaf. -/
theorem isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor
    (n : ℕ) (N : ℤ) (hG : ∀ K p q, n ≤ q → IsZero (((G.obj K).X p).X q))
    (hrow : ∀ q < n, IsHomotopyKSheaf (G ⋙
      (HomologicalComplex.eval C (down ℕ) q).mapHomologicalComplex (down ℕ) ⋙
        (embeddingUpIntLE (N - q)).extendFunctor C)) :
    IsHomotopyKSheaf (G ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ) ⋙
      (embeddingUpIntLE N).extendFunctor C) := by
  induction n generalizing G N with
  | zero =>
    -- all terms vanish, so the total complex vanishes in every degree
    refine isHomotopyKSheaf_of_acyclic fun K k ↦ HomologicalComplex.ExactAt.of_isZero ?_
    by_cases hk : ∃ m, (embeddingUpIntLE N).f m = k
    · obtain ⟨m, rfl⟩ := hk
      exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (total.hom_ext _ fun p q _ ↦
        (hG (op K) p q q.zero_le).eq_of_src _ _)) (((G.obj (op K)).total _).extendXIso _ rfl)
    · exact ((G.obj (op K)).total _).isZero_extend_X _ k (not_exists.1 hk)
  | succ n ih =>
    -- The rows `≥ 1`, placed one degree higher and read in degrees `N - •`, are read in degrees
    -- `N - 1 - •`, where the induction hypothesis applies to them.
    have he : ∀ m : ℕ, (embeddingUpIntLE N).f ((embeddingDownNatAdd 1).f m) =
        (embeddingUpIntLE (N - 1)).f m := fun m ↦ by
      simp only [embeddingDownNatAdd_f, embeddingUpIntLE_f]
      push_cast
      ring
    have h₃ := ih (G ⋙ rowsSuccFunctor C) (N - 1)
      (fun K p q hq ↦ hG K p (q + 1) (by omega)) fun q hq ↦ by
        have hN : N - 1 - (q : ℤ) = N - ((q + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hN]
        -- the row `q` of `rowsSucc K` is, up to reducible unfolding of the abbreviation
        -- `rowsSucc`, the row `q + 1` of `K`
        exact hrow (q + 1) (by omega)
    have h₁ := hrow 0 n.succ_pos
    rw [Nat.cast_zero, sub_zero] at h₁
    refine (shortExact_rowZeroKShortComplex_map G N).isHomotopyKSheaf_X₂ h₁ (h₃.of_iso ?_)
    exact Functor.isoWhiskerLeft (G ⋙ rowsSuccFunctor C ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ))
      (Embedding.extendFunctorCompExtendFunctorIso C he).symm

end FirstQuadrant

end TopCat.KPresheaf
