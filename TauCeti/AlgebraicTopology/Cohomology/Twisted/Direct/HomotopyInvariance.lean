/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.CosimplicialObject.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Basic
import TauCeti.CategoryTheory.EpiMono
import TauCeti.CategoryTheory.Iso.HEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of singular cohomology with values in a local system

Let $`H` be a homotopy from $`f : X \longrightarrow Y` to $`g : X \longrightarrow Y` and let $`L` be
a local coefficient system on $`Y`. Pulling back singular cochains with values in $`L`
({name (full := TauCeti.LocalCoefficientSystem.cochains)}`LocalCoefficientSystem.cochains`, whose
value on a simplex lies in the fibre of $`L` at its initial vertex) along $`f` and along $`g` gives
cochains with values in the two pullback systems $`f^{*}L` and $`g^{*}L`, which
{name (full := TauCeti.LocalCoefficientSystem.pullbackHomotopyIso)}`LocalCoefficientSystem.pullbackHomotopyIso`
identifies by transport along the paths $`t \mapsto H (t, x)`. This file shows that after this
identification the two cochain maps are cochain homotopic
({forward}`TopCat.Homotopy.cochainComplexHomotopy`), so that they agree on cohomology with values in
$`L` ({forward}`TopCat.Homotopy.cohomologyPullback_eq_comp`). Consequently a homotopy equivalence
$`e : X \simeq_{h} Y` induces isomorphisms $`H^{n}(Y; L) \cong H^{n}(X; e^{*}L)` for every local
coefficient system $`L` on $`Y` ({forward}`ContinuousMap.HomotopyEquiv.isIso_cohomologyPullback`).
No hypothesis is made on the fibres of $`L`: unlike
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Twisted.HomotopyInvariance")}`TopCat.Homotopy.twistedCochainComplexHomotopy`,
which applies a $`\operatorname{Hom}` functor to twisted chains and so concerns the dual system,
these are cochains with values in $`L` itself.

## Main declarations

* {forward}`TopCat.Homotopy.cochainsHomotopy`: the simplicial homotopy of cosimplicial cochains with
  values in a local system, in the opposite category of modules.
* {forward}`TopCat.Homotopy.cochainComplexHomotopy`: the cochain homotopy of cochain complexes with
  values in a local system.
* {forward}`TopCat.Homotopy.cohomologyPullback_eq_comp`: homotopic maps induce the same map on
  cohomology with values in a local system, up to the identification of the two pullback systems.
* {forward}`ContinuousMap.HomotopyEquiv.isIso_cohomologyPullback`: a homotopy equivalence induces
  isomorphisms on cohomology with values in a local system.
* {forward}`ContinuousMap.HomotopyEquiv.quasiIso_cochainComplexPullback`: the same on cochains, as a
  quasi-isomorphism.

## Implementation notes

The cochain homotopy is dual to the chain homotopy of twisted chains
{name}`TopCat.Homotopy.twistedChainComplexHomotopy` and is built from the same combinatorial
homotopy of singular simplicial sets, obtained from {name}`TopCat.Homotopy.toSSet` by Mathlib's
{name}`SSet.Homotopy.toSimplicialObjectHomotopy` (J. Riou). Its simplices $`h i \sigma` start at
the image under $`f` of the initial vertex of $`\sigma`,
so the value of a cochain on $`h i \sigma` lies in the fibre of $`f^{*}L` at the initial vertex of
$`\sigma` without transport. These maps form a simplicial homotopy of the cosimplicial cochains,
read as simplicial objects of the opposite category, and
{name}`CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy` turns it into a cochain homotopy,
through Mathlib's {name}`CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` (F. Odermatt).
The simplicial identities reduce to those of the combinatorial homotopy, except where the zeroth
face moves the initial vertex. There the values are transported back along the first edge of
$`h i \sigma`, which for $`i \ge 1` is the image under $`f` of the first edge of $`\sigma`
({name}`TopCat.Homotopy.vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_succ_heq`) and for
$`i = 0` is the path traced by $`H`
({name}`TopCat.Homotopy.vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_zero_heq`), whose
reversal defines the identification of $`g^{*}L` with $`f^{*}L`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homotopy invariance of cohomology with local coefficients.
* J. P. May, _Simplicial Objects in Algebraic Topology_, Chapter I, for simplicial homotopies.
-/

public section

noncomputable section

open CategoryTheory SimplexCategory Opposite TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w

namespace TopCat.Homotopy

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
  (L : TauCeti.LocalCoefficientSystem.{u, v, w} R Y)

/-- A cochain value transported along a path class depends only on the simplex and on the path
class, up to heterogeneous equality of the classes. -/
private lemma map_cochainsEval_eq_of_heq {n : SimplexCategory} (c : (cochains L).obj n)
    {τ τ' : (TopCat.toSSet.obj Y).obj (op n)} (hτ : τ = τ') {a : FundamentalGroupoid Y}
    {p : initialVertex τ ⟶ a} {q : initialVertex τ' ⟶ a} (hpq : p ≍ q) :
    L.map p (cochainsEval L τ c) = L.map q (cochainsEval L τ' c) := by
  subst hτ
  obtain rfl := eq_of_heq hpq
  rfl

/-- Inverses of heterogeneously equal path classes are heterogeneously equal: the case of a single
groupoid of {name}`CategoryTheory.Iso.inv_heq_of_hom_heq`. -/
private lemma inv_heq_inv {a b a' b' : FundamentalGroupoid Y} {p : a ⟶ b} {q : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : p ≍ q) : inv p ≍ inv q :=
  Iso.inv_heq_of_hom_heq (D := fun _ : Unit ↦ FundamentalGroupoid Y) (i := ()) (asIso p) (asIso q)
    rfl (heq_of_eq ha) (heq_of_eq hb) h

/-- Transporting back along a reindexing which fixes $`0`, followed by an identification of
fibres, is an identity up to heterogeneous equality. -/
private lemma inv_vertexTransport_comp_eqToHom_heq_id {Z : TopCat.{v}} {m k : SimplexCategoryᵒᵖ}
    (α : m ⟶ k) (τ : (TopCat.toSSet.obj Z).obj m) (hα : α.unop.toOrderHom 0 = 0)
    {b : FundamentalGroupoid Z} (e : initialVertex τ = b) :
    inv (vertexTransport α τ) ≫ eqToHom e ≍ 𝟙 b := by
  rw [vertexTransport_eq_eqToHom α τ hα, inv_eqToHom, eqToHom_trans]
  exact eqToHom_heq_id_cod _ _ _

/-- The image under {lean}`f` of the transport back along a reindexing which fixes $`0`, preceded by
an identification of fibres, is an identity up to heterogeneous equality. -/
private lemma eqToHom_comp_map_inv_vertexTransport_heq_id {m k : SimplexCategoryᵒᵖ} (α : m ⟶ k)
    (σ : (TopCat.toSSet.obj X).obj m) (hα : α.unop.toOrderHom 0 = 0) {a : FundamentalGroupoid Y}
    (e : a = (FundamentalGroupoid.map f.hom).obj (initialVertex ((TopCat.toSSet.obj X).map α σ))) :
    eqToHom e ≫ (FundamentalGroupoid.map f.hom).map (inv (vertexTransport α σ)) ≍
      𝟙 ((FundamentalGroupoid.map f.hom).obj (initialVertex σ)) := by
  rw [vertexTransport_eq_eqToHom α σ hα, inv_eqToHom, eqToHom_map, eqToHom_trans]
  exact eqToHom_heq_id_cod _ _ _

/-- The components of the simplicial homotopy of direct cochains induced by a homotopy: the value on
a simplex {name}`σ` is the value on the simplex $`h i \sigma` of the combinatorial homotopy, which
starts at the image under {lean}`f` of the initial vertex of {name}`σ`. -/
private def cochainsHomotopyApp {n : ℕ} (i : Fin (n + 1)) :
    (cochains L).obj ⦋n + 1⦌ ⟶ (cochains ((pullback f.hom).obj L)).obj ⦋n⦌ :=
  ModuleCat.ofHom (R := R) (Y := cochainsAt ((pullback f.hom).obj L) ⦋n⦌) (LinearMap.pi fun σ ↦
    (L.map (eqToHom (initialVertex_toSimplicialObjectHomotopy_h H i σ))).hom.comp
      (cochainsEval L (H.toSSet.toSimplicialObjectHomotopy.h i σ))) ≫
    eqToHom (cochains_obj ((pullback f.hom).obj L) ⦋n⦌).symm

/-- The components of the simplicial homotopy of cochains evaluate on $`h i \sigma`. -/
private lemma cochainsEval_cochainsHomotopyApp {n : ℕ} (i : Fin (n + 1))
    (c : (cochains L).obj ⦋n + 1⦌) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainsEval ((pullback f.hom).obj L) σ (cochainsHomotopyApp H L i c) =
      L.map (eqToHom (initialVertex_toSimplicialObjectHomotopy_h H i σ))
        (cochainsEval L (H.toSSet.toSimplicialObjectHomotopy.h i σ) c) :=
  cochainsEval_eqToHom_cochains_obj_symm _ _ σ

/-- The identity $`h 0 \gg \delta 0 = g` of the simplicial homotopy of cochains: the zeroth face of
$`h 0 \sigma` is $`g \circ \sigma`, and the transport along its first edge is the path traced by
{lean}`H`. -/
private lemma δ_zero_comp_cochainsHomotopyApp_zero (n : ℕ) :
    (cochains L).δ 0 ≫ cochainsHomotopyApp H L (n := n) 0 =
      (cochainsPullback g L ≫
        cochainsCoefficientMap ((pullbackHomotopyIso (R := R) H).inv.app L)).app ⦋n⦌ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  simp only [CosimplicialObject.δ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, NatTrans.comp_app, cochainsCoefficientMap_eval, cochainsPullback_eval,
    pullbackHomotopyIso_inv_app_app]
  rw [← L.map_comp_apply]
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_zero_comp_δ_zero n) σ)
  -- The transport along the zeroth face of `h 0 σ` is the class of the path traced by `H`, so its
  -- inverse is the class of the reversed path.
  exact map_cochainsEval_eq_of_heq L c hτ ((comp_eqToHom_heq _ _).trans
    ((inv_heq_inv (initialVertex_toSimplicialObjectHomotopy_h H 0 σ) (congrArg initialVertex hτ)
      (vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_zero_heq H σ)).trans
        (heq_of_eq (Groupoid.inv_eq_inv _).symm)))

/-- The identity $`h n \gg \delta (n + 1) = f` of the simplicial homotopy of cochains: the last face
of $`h n \sigma` is $`f \circ \sigma`. -/
private lemma δ_last_comp_cochainsHomotopyApp_last (n : ℕ) :
    (cochains L).δ (Fin.last (n + 1)) ≫ cochainsHomotopyApp H L (Fin.last n) =
      (cochainsPullback f L).app ⦋n⦌ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_last_comp_δ_last n) σ)
  simp only [CosimplicialObject.δ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, cochainsPullback_eval, ← L.map_comp_apply]
  exact (map_cochainsEval_eq_of_heq L c hτ (inv_vertexTransport_comp_eqToHom_heq_id _ _
    (δ_toOrderHom_zero Fin.last_pos.ne') _)).trans (by simp)

/-- The identity of the simplicial homotopy of cochains for a face $`i \le j` and $`h(j + 1)`;
the zeroth face transports along the image under {lean}`f` of the first edge of {name}`σ`. -/
private lemma δ_castSucc_comp_cochainsHomotopyApp_succ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i ≤ j.castSucc) :
    (cochains L).δ i.castSucc ≫ cochainsHomotopyApp H L j.succ =
      cochainsHomotopyApp H L j ≫ (cochains ((pullback f.hom).obj L)).δ i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_succ_comp_δ_castSucc_of_lt i j hij) σ)
  simp only [SimplicialObject.δ, ConcreteCategory.comp_apply] at hτ
  simp only [CosimplicialObject.δ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, pullback_obj_map, ← L.map_comp_apply]
  refine (map_cochainsEval_eq_of_heq L c hτ ?_).trans (L.map_comp_apply _ _ _)
  obtain rfl | hi := eq_or_ne i 0
  · -- The zeroth face moves the initial vertex: the transport along the first edge of
    -- `h (j + 1) σ` is the image under `f` of the transport along the first edge of `σ`.
    exact (comp_eqToHom_heq _ _).trans
      ((inv_heq_inv (initialVertex_toSimplicialObjectHomotopy_h H j.succ σ)
        ((congrArg initialVertex hτ).trans (initialVertex_toSimplicialObjectHomotopy_h H j _))
        (vertexTransport_δ_zero_toSimplicialObjectHomotopy_h_succ_heq H j σ)).trans
          ((heq_of_eq (Functor.map_inv (FundamentalGroupoid.map f.hom) _).symm).trans
            (eqToHom_comp_heq _ _).symm))
  · exact (inv_vertexTransport_comp_eqToHom_heq_id _ _
      (δ_toOrderHom_zero (Fin.castSucc_ne_zero_iff.mpr hi)) _).trans
        (eqToHom_comp_map_inv_vertexTransport_heq_id _ _ (δ_toOrderHom_zero hi) _).symm

/-- The identity of the simplicial homotopy of cochains comparing $`h(j + 1)` and
{forward_lean}`h j` on the face $`j + 1`. -/
private lemma δ_castSucc_succ_comp_cochainsHomotopyApp_succ {n : ℕ} (j : Fin (n + 1)) :
    (cochains L).δ j.castSucc.succ ≫ cochainsHomotopyApp H L j.succ =
      (cochains L).δ j.castSucc.succ ≫ cochainsHomotopyApp H L j.castSucc := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_succ_comp_δ_castSucc_succ j) σ)
  simp only [SimplicialObject.δ, ConcreteCategory.comp_apply] at hτ
  simp only [CosimplicialObject.δ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, ← L.map_comp_apply]
  exact map_cochainsEval_eq_of_heq L c hτ
    ((inv_vertexTransport_comp_eqToHom_heq_id _ _ (δ_toOrderHom_zero (Fin.succ_ne_zero _)) _).trans
      (inv_vertexTransport_comp_eqToHom_heq_id _ _ (δ_toOrderHom_zero (Fin.succ_ne_zero _)) _).symm)

/-- The identity of the simplicial homotopy of cochains for a face $`i > j` and {forward_lean}`h j`.
-/
private lemma δ_succ_comp_cochainsHomotopyApp_castSucc {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hji : j.castSucc < i) :
    (cochains L).δ i.succ ≫ cochainsHomotopyApp H L j.castSucc =
      cochainsHomotopyApp H L j ≫ (cochains ((pullback f.hom).obj L)).δ i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_castSucc_comp_δ_succ_of_lt i j hji) σ)
  simp only [SimplicialObject.δ, ConcreteCategory.comp_apply] at hτ
  simp only [CosimplicialObject.δ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, pullback_obj_map, ← L.map_comp_apply]
  exact (map_cochainsEval_eq_of_heq L c hτ
    ((inv_vertexTransport_comp_eqToHom_heq_id _ _ (δ_toOrderHom_zero (Fin.succ_ne_zero _)) _).trans
      (eqToHom_comp_map_inv_vertexTransport_heq_id _ _
        (δ_toOrderHom_zero (Fin.ne_zero_of_lt hji)) _).symm)).trans (L.map_comp_apply _ _ _)

/-- The identity of the simplicial homotopy of cochains for a degeneracy $`i \le j`. -/
private lemma σ_castSucc_comp_cochainsHomotopyApp {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    (cochains L).σ i.castSucc ≫ cochainsHomotopyApp H L j =
      cochainsHomotopyApp H L j.succ ≫ (cochains ((pullback f.hom).obj L)).σ i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_comp_σ_castSucc_of_le i j hij) σ)
  simp only [SimplicialObject.σ, ConcreteCategory.comp_apply] at hτ
  simp only [CosimplicialObject.σ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, pullback_obj_map, ← L.map_comp_apply]
  exact (map_cochainsEval_eq_of_heq L c hτ
    ((inv_vertexTransport_comp_eqToHom_heq_id _ _ (σ_toOrderHom_zero _) _).trans
      (eqToHom_comp_map_inv_vertexTransport_heq_id _ _ (σ_toOrderHom_zero _) _).symm)).trans
        (L.map_comp_apply _ _ _)

/-- The identity of the simplicial homotopy of cochains for a degeneracy $`j \le i`. -/
private lemma σ_succ_comp_cochainsHomotopyApp {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) :
    (cochains L).σ i.succ ≫ cochainsHomotopyApp H L j =
      cochainsHomotopyApp H L j.castSucc ≫ (cochains ((pullback f.hom).obj L)).σ i := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ cochains_ext _ fun σ ↦ ?_)
  have hτ := congr($(H.toSSet.toSimplicialObjectHomotopy.h_comp_σ_succ_of_lt i j hji) σ)
  simp only [SimplicialObject.σ, ConcreteCategory.comp_apply] at hτ
  simp only [CosimplicialObject.σ, ConcreteCategory.comp_apply, cochainsEval_cochainsHomotopyApp,
    cochains_map_eval, pullback_obj_map, ← L.map_comp_apply]
  exact (map_cochainsEval_eq_of_heq L c hτ
    ((inv_vertexTransport_comp_eqToHom_heq_id _ _ (σ_toOrderHom_zero _) _).trans
      (eqToHom_comp_map_inv_vertexTransport_heq_id _ _ (σ_toOrderHom_zero _) _).symm)).trans
        (L.map_comp_apply _ _ _)

/-- A homotopy {lean}`H` from {lean}`f` to {lean}`g` induces a simplicial homotopy, in the opposite
category of modules, between the morphisms of cosimplicial cochains with values in {lean}`L` induced
by {lean}`f` and by {lean}`g`, the latter followed by the identification of $`g^{*}L` with $`f^{*}L`
along {lean}`H`. Its components send a cochain to its values on the simplices $`h i \sigma` of the
combinatorial homotopy, which start at the image under {lean}`f` of the initial vertex of {name}`σ`
({forward}`TopCat.Homotopy.cochainsEval_cochainsHomotopy_h`). -/
def cochainsHomotopy :
    SimplicialObject.Homotopy (NatTrans.op (cochainsPullback f L))
      (NatTrans.op (cochainsPullback g L ≫
        cochainsCoefficientMap ((pullbackHomotopyIso (R := R) H).inv.app L))) where
  h i := (cochainsHomotopyApp H L i).op
  -- Every face and degeneracy other than the zeroth face fixes the initial vertex, so those
  -- identities reduce to the identities of the combinatorial homotopy; the two identities
  -- involving the zeroth face transport the values along the first edge.
  h_zero_comp_δ_zero n := Quiver.Hom.unop_inj (δ_zero_comp_cochainsHomotopyApp_zero H L n)
  h_last_comp_δ_last n := Quiver.Hom.unop_inj (δ_last_comp_cochainsHomotopyApp_last H L n)
  h_succ_comp_δ_castSucc_of_lt i j hij :=
    Quiver.Hom.unop_inj (δ_castSucc_comp_cochainsHomotopyApp_succ H L i j hij)
  h_succ_comp_δ_castSucc_succ j :=
    Quiver.Hom.unop_inj (δ_castSucc_succ_comp_cochainsHomotopyApp_succ H L j)
  h_castSucc_comp_δ_succ_of_lt i j hji :=
    Quiver.Hom.unop_inj (δ_succ_comp_cochainsHomotopyApp_castSucc H L i j hji)
  h_comp_σ_castSucc_of_le i j hij :=
    Quiver.Hom.unop_inj (σ_castSucc_comp_cochainsHomotopyApp H L i j hij)
  h_comp_σ_succ_of_lt i j hji := Quiver.Hom.unop_inj (σ_succ_comp_cochainsHomotopyApp H L i j hji)

/-- The components of the simplicial homotopy of direct cochains evaluate a cochain on the simplex
$`h i \sigma` of the combinatorial homotopy and identify the fibre at its initial vertex with the
fibre of $`f^{*}L` at the initial vertex of {name}`σ`. -/
@[simp↓]
lemma cochainsEval_cochainsHomotopy_h {n : ℕ} (i : Fin (n + 1)) (c : (cochains L).obj ⦋n + 1⦌)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainsEval ((pullback f.hom).obj L) σ (((H.cochainsHomotopy L).h i).unop c) =
      L.map (eqToHom (initialVertex_toSimplicialObjectHomotopy_h H i σ))
        (cochainsEval L (H.toSSet.toSimplicialObjectHomotopy.h i σ) c) :=
  cochainsEval_cochainsHomotopyApp H L i c σ

/-- A homotopy {lean}`H` from {lean}`f` to {lean}`g` induces a cochain homotopy from the pullback of
cochains with values in {lean}`L` along {lean}`f` to the pullback along {lean}`g`, followed by the
identification of $`g^{*}L` with $`f^{*}L` by transport along {lean}`H`. -/
def cochainComplexHomotopy :
    _root_.Homotopy (cochainComplexPullback f L)
      (cochainComplexPullback g L ≫
        cochainComplexCoefficientMap ((pullbackHomotopyIso (R := R) H).inv.app L)) :=
  (_root_.Homotopy.ofEq (cochainComplexPullback_eq f L)).trans
    ((((H.cochainsHomotopy L).toCochainHomotopy.compRight
      (eqToHom (cochainComplex_eq ((pullback f.hom).obj L)).symm)).compLeft
        (eqToHom (cochainComplex_eq L))).trans
      (.ofEq (by
        rw [cochainComplexPullback_eq, cochainComplexCoefficientMap_eq, Functor.map_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])))

/-- The cochain homotopy of direct cochains is the cochain homotopy
{name}`CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy` of the simplicial homotopy
{name}`TopCat.Homotopy.cochainsHomotopy`, read on the alternating coface map complexes. -/
lemma cochainComplexHomotopy_hom (i j : ℕ) :
    (H.cochainComplexHomotopy L).hom i j =
      eqToHom (congrArg (·.X i) (cochainComplex_eq L)) ≫
        (H.cochainsHomotopy L).toCochainHomotopy.hom i j ≫
          eqToHom (congrArg (·.X j) (cochainComplex_eq ((pullback f.hom).obj L))).symm := by
  simp [cochainComplexHomotopy]

/-- *Homotopy invariance of cohomology with values in a local system*: homotopic maps induce the
same map on singular cohomology with values in {lean}`L`, after the identification of the two
pullback systems by transport along the homotopy. -/
lemma cohomologyPullback_eq_comp (n : ℕ) :
    cohomologyPullback f L n =
      cohomologyPullback g L n ≫
        cohomologyCoefficientMap ((pullbackHomotopyIso (R := R) H).inv.app L) n := by
  rw [cohomologyPullback_eq, cohomologyPullback_eq, cohomologyCoefficientMap_eq]
  exact ((H.cochainComplexHomotopy L).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

end TopCat.Homotopy

namespace TopCat.Homotopy

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} {a : X ⟶ Y} {b : Y ⟶ X}

/-- If $`a \gg b` is homotopic to the identity, then the composite of the maps induced by {lean}`b`
and {lean}`a` on cohomology with values in a local system is an isomorphism. -/
private lemma isIso_cohomologyPullback_comp (H : TopCat.Homotopy (a ≫ b) (𝟙 X))
    (L : TauCeti.LocalCoefficientSystem.{u, v, w} R X) (n : ℕ) :
    IsIso (cohomologyPullback b L n ≫ cohomologyPullback a ((pullback b.hom).obj L) n) := by
  rw [← cohomologyPullback_comp, H.cohomologyPullback_eq_comp, cohomologyPullback_id,
    ← cohomologyCoefficientMap_comp, ← cohomologyCoefficientMap_comp]
  infer_instance

end TopCat.Homotopy

namespace ContinuousMap.HomotopyEquiv

variable {R : Type u} [Ring R] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- *A homotopy equivalence induces isomorphisms on cohomology with values in a local system*: for a
homotopy equivalence {lean}`e : X ≃ₕ Y` and a local coefficient system {lean}`L` on {lean}`Y`, the
pullback $`H^{n}(Y; L) \longrightarrow H^{n}(X; e^{*}L)` is an isomorphism. -/
theorem isIso_cohomologyPullback (e : X ≃ₕ Y)
    (L : TauCeti.LocalCoefficientSystem.{u, v, w} R (TopCat.of Y)) (n : ℕ) :
    IsIso (cohomologyPullback (TopCat.ofHom e.toFun) L n) := by
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  -- `g ≫ f ≃ 𝟙` and `f ≫ g ≃ 𝟙` make the composites of the pullback along `g` on `Hⁿ(X; f⁎L)`
  -- with the pullbacks along `f` on either side isomorphisms. So it is an isomorphism, and then so
  -- is the pullback along `f`.
  have h₁ := TopCat.Homotopy.isIso_cohomologyPullback_comp (a := g) (b := f) e.right_inv.some L n
  have h₂ := TopCat.Homotopy.isIso_cohomologyPullback_comp (a := f) (b := g) e.left_inv.some
    ((pullback f.hom).obj L) n
  have := IsIso.of_isIso_comp_of_isIso_comp h₁ h₂
  exact IsIso.of_isIso_comp_right _ (cohomologyPullback g ((pullback f.hom).obj L) n)

/-- *A homotopy equivalence induces a quasi-isomorphism of cochains with values in a local system*:
for a homotopy equivalence {lean}`e : X ≃ₕ Y` and a local coefficient system {lean}`L` on {lean}`Y`,
the pullback of cochains with values in {lean}`L` along {lean}`e` is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexPullback (e : X ≃ₕ Y)
    (L : TauCeti.LocalCoefficientSystem.{u, v, w} R (TopCat.of Y)) :
    QuasiIso (cochainComplexPullback (TopCat.ofHom e.toFun) L) :=
  quasiIso_cochainComplexPullback_of_isIso _ _ (e.isIso_cohomologyPullback L)

end ContinuousMap.HomotopyEquiv
