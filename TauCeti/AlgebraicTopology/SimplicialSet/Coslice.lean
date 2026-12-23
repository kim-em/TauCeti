/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coslices of simplicial sets

For a simplicial set $`C` and a diagram $`p : K \longrightarrow C`, the coslice $`C_{p/}` is the
simplicial set whose $`n`-simplices are the maps $`K \star \Delta[n] \longrightarrow C` from the
join that restrict to $`p` on $`K`. Its vertices are the cocones under $`p`, with cone point the
image of $`\Delta[0]`, and its edges are morphisms of cocones. A colimit of $`p` in a quasicategory
is an initial object of $`C_{p/}`, and for a vertex $`y` of $`C` the coslice under
$`y : \Delta[0] \longrightarrow C` is the quasicategory of objects under $`y`, through which
finality of maps into $`C` is tested.

The coslice is dual to the slice $`C_{/p}` of {name}`SSet.slice`: it is defined as the opposite
$`(C^{\mathrm{op}}_{/p^{\mathrm{op}}})^{\mathrm{op}}`, and its universal property
({forward}`SSet.coslice.homEquiv`), maps $`X \longrightarrow C_{p/}` correspond to maps
$`K \star X \longrightarrow C` extending $`p`, naturally in $`X`, is deduced from that of the slice
through the isomorphism $`(K \star X)^{\mathrm{op}} \cong X^{\mathrm{op}} \star K^{\mathrm{op}}`
({name}`SSet.join.opIso`).

For the inclusion of a vertex $`x : \Delta[0] \longrightarrow C`, the fibre $`\{x\} \times_C C_{y/}`
over a vertex $`y` of the projection from the coslice under $`y` is the left mapping space
$`\operatorname{Hom}^L_C(y, x)`: maps to it are the maps $`\Delta[0] \star Z \longrightarrow C`
sending the cone point to $`y` and $`Z` to $`x`, and its vertices are the edges from $`y` to $`x`.
If $`C` is strict Segal, for instance the nerve of a category, it is the discrete simplicial set on
these edges.

## Main definitions

* {forward_lean}`SSet.coslice.functor p`: the maps $`K \star X \longrightarrow C` extending $`p`, as
  a presheaf in $`X`.
* {forward_lean}`SSet.coslice p`: the coslice $`C_{p/}`, whose simplices are described by
  {forward}`SSet.coslice.objEquiv`.
* {forward_lean}`SSet.coslice.π p`: the projection $`C_{p/} \longrightarrow C`, restricting a
  simplex $`K \star \Delta[n] \longrightarrow C` to $`\Delta[n]`.
* {forward_lean}`SSet.coslice.map i g h`: the map of coslices $`C_{p/} \longrightarrow D_{q/}`
  induced by $`i : L \longrightarrow K` and $`g : C \longrightarrow D` with $`i \gg p \gg g = q`,
  restricting along $`i` and composing with $`g`; it is functorial ({forward}`SSet.coslice.map_id`,
  {forward}`SSet.coslice.map_comp`), and depends only on the underlying maps
  ({forward}`SSet.coslice.map_eq_map`, {forward}`SSet.coslice.map_comp_map_eq`). The restriction to
  a diagram equal to $`i \gg p` has the properties of the restriction to $`i \gg p`
  ({forward}`SSet.coslice.map_mem_iff`).
* {forward_lean}`SSet.coslice.restrictionMap i p σ`: for $`p : X \longrightarrow S` and
  $`\sigma : K \longrightarrow X`, the map
  $`X_{\sigma/} \longrightarrow X_{i \gg \sigma/} \times_{S_{i \gg \sigma \gg p/}} S_{\sigma \gg p/}`,
  dual to {name}`SSet.slice.restrictionMap`.
* {forward_lean}`SSet.coslice.pullbackConstHomEquiv x y`: maps to the fibre $`\{x\} \times_C C_{y/}`
  are the maps $`\Delta[0] \star Z \longrightarrow C` sending the cone point to $`y` and $`Z` to
  $`x`.
* {forward_lean}`SSet.coslice.pullbackConstObj₀Equiv x y`: the vertices of this fibre are the edges
  from $`y` to $`x`.
* {forward}`SSet.coslice.constEdgeIso` of $`x` and $`y`: for a strict Segal $`C`, this fibre is the
  discrete simplicial set on the edges from $`y` to $`x`.
* {forward_lean}`SSet.coslice.opSliceIso p`: the identification of $`C_{p/}` with
  $`(C^{\mathrm{op}}_{/p^{\mathrm{op}}})^{\mathrm{op}}`.
* {forward_lean}`SSet.coslice.edge c k`: for a cocone $`c` under $`p` and a vertex $`k` of $`K`, the
  edge from $`p(k)` to the cone point of $`c`.

## Main results

* {forward}`SSet.coslice.homEquiv`: *the universal property of the coslice*, maps
  $`X \longrightarrow C_{p/}` correspond to maps $`K \star X \longrightarrow C` extending $`p`,
  naturally in $`X` ({forward}`SSet.coslice.homEquiv_comp_coe`); that is, $`C_{p/}` represents
  {forward_lean}`SSet.coslice.functor p` ({forward}`SSet.coslice.representableBy`).
* {forward}`SSet.coslice.objEquiv_app_coe`: the simplices of the image of a map
  $`F : X \longrightarrow C_{p/}` are the restrictions of the corresponding map
  $`K \star X \longrightarrow C`.
* {forward}`SSet.coslice.comp_π`: under the universal property, the projection to $`C` is the
  restriction to $`X`.
* {forward}`SSet.coslice.isIso_π`: the coslice under the empty diagram is the whole simplicial set.
* {forward}`SSet.coslice.isTerminal`: the coslice of a terminal simplicial set is terminal.
* {forward}`SSet.coslice.opSliceIso_inv_comp_π`: through {forward}`SSet.coslice.opSliceIso`, the
  projection $`C_{p/} \longrightarrow C` is the opposite of the projection
  $`C^{\mathrm{op}}_{/p^{\mathrm{op}}} \longrightarrow C^{\mathrm{op}}`.
* {forward}`SSet.coslice.opSliceIso_inv_comp_map`: through {forward}`SSet.coslice.opSliceIso`, a map
  of coslices is the image under the reversal functor {name}`SSet.opFunctor` of a map of slices.
* {forward}`SSet.coslice.opSliceIsoOfEq` of $`p` and a proof $`hp` of the equation: for a diagram
  $`p'` equal to $`p^{\mathrm{op}}`, the identification of the opposite of the slice
  $`C^{\mathrm{op}}_{/p'}` with the coslice $`C_{p/}`; it is natural in maps of slices
  ({forward}`SSet.coslice.opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom`).
* {forward_lean}`SSet.coslice.opSliceRestrictionMapArrowIso j p τ`: applying the reversal functor
  {name}`SSet.opFunctor` to the relative slice map for $`j^{\mathrm{op}}`, $`p^{\mathrm{op}}` and
  $`\tau^{\mathrm{op}}` gives an arrow isomorphic to the relative coslice map for $`j`, $`p` and
  $`\tau`.
* {forward}`SSet.coslice.hasLiftingProperty_restrictionMap_iff_slice`: a map $`i` lifts against the
  relative coslice map for $`j`, $`p` and $`\tau` exactly when $`i^{\mathrm{op}}` lifts against the
  relative slice map for $`j^{\mathrm{op}}`, $`p^{\mathrm{op}}` and $`\tau^{\mathrm{op}}`.
* {forward}`SSet.coslice.isIso_restrictionMap`: for an isomorphism $`p`, the relative coslice map is
  an isomorphism.
* {forward}`SSet.coslice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout`: for maps
  $`j : A \longrightarrow B`, $`i : L \longrightarrow K` and $`p : X \longrightarrow S`, the map
  $`i` lifts against every relative coslice map for $`j` exactly when the map
  $`(A \star K) \amalg_{A \star L} (B \star L) \longrightarrow B \star K` from the pushout-join of
  $`j` and $`i` lifts against $`p`. It is deduced from the slice criterion
  {name}`SSet.slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout` by passing to
  opposites. Hence $`j` lifts against every relative slice map for $`i` exactly when $`i` lifts
  against every relative coslice map for $`j`
  ({forward}`SSet.slice.forall_hasLiftingProperty_restrictionMap_iff`).
* {forward}`SSet.coslice.forall_hasLiftingProperty_map_id_iff`: the map $`i` lifts against
  $`X_{\tau/} \longrightarrow S_{\tau \gg p/}` for every $`\tau : K \longrightarrow X` exactly when
  $`K \star i` lifts against $`p`.
* {forward}`SSet.coslice.rlp_map_of_rlp_monomorphisms`: postcomposition with a trivial fibration
  induces a trivial fibration of coslices.

## References

* J. Lurie, _Higher Topos Theory_, §1.2.2 (left mapping spaces) and §1.2.9.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X Y K C : SSet.{u}}

variable (p : K ⟶ C)

namespace coslice

/-- The maps $`K \star X \longrightarrow C` extending $`p : K \longrightarrow C` along the inclusion
$`K \longrightarrow K \star X`, as a presheaf on simplicial sets, acting by precomposition with
$`K \star g`. -/
@[expose]
def functor : SSet.{u}ᵒᵖ ⥤ Type u where
  obj X := {τ : join K X.unop ⟶ C // join.inl K X.unop ≫ τ = p}
  map g := ↾fun τ ↦ ⟨join.map (𝟙 K) g.unop ≫ τ.val, by rw [join.inl_map_assoc, Category.id_comp,
      τ.property]⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun τ ↦ Subtype.ext ?_
    exact (congrArg (· ≫ τ.val) join.map_id).trans (Category.id_comp _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun τ ↦ Subtype.ext ?_
    refine (congrArg (· ≫ τ.val) ?_).trans (Category.assoc _ _ _)
    simpa using join.map_comp (𝟙 K) g.unop (𝟙 K) f.unop

@[simp]
lemma functor_map_coe {X Y : SSet.{u}ᵒᵖ} (g : X ⟶ Y) (τ : (functor p).obj X) :
    ((functor p).map g τ).val = join.map (𝟙 K) g.unop ≫ τ.val :=
  (rfl)

end coslice

/-- The coslice $`C_{p/}` of a simplicial set {lean}`C` under a diagram $`p : K \longrightarrow C`.
Its $`n`-simplices are the maps $`K \star \Delta[n] \longrightarrow C` extending {lean}`p` along the
inclusion of {lean}`K` ({forward}`SSet.coslice.objEquiv`); in particular its vertices are the
cocones $`K \star \Delta[0] \longrightarrow C` under {lean}`p`. It is defined as the opposite of the
slice $`C^{\mathrm{op}}_{/p^{\mathrm{op}}}`. -/
def coslice : SSet.{u} :=
  (slice (opFunctor.map p)).op

namespace coslice

/-- The coslice $`C_{p/}` is the opposite of the slice $`C^{\mathrm{op}}_{/p^{\mathrm{op}}}`.
Through this isomorphism, statements about the coslice are deduced from the dual statements about
slices. -/
def opSliceIso : coslice p ≅ (slice (opFunctor.map p)).op :=
  Iso.refl _

variable {p}

/-- Maps $`K \star X \longrightarrow C` extending {lean}`p` correspond to maps
$`X^{\mathrm{op}} \star K^{\mathrm{op}} \longrightarrow C^{\mathrm{op}}` extending
$`p^{\mathrm{op}}`, through the opposite of maps and the isomorphism
$`(K \star X)^{\mathrm{op}} \cong X^{\mathrm{op}} \star K^{\mathrm{op}}`. -/
private noncomputable def opEquiv :
    {τ : join K X ⟶ C // join.inl K X ≫ τ = p} ≃
      {τ : join X.op K.op ⟶ C.op // join.inr X.op K.op ≫ τ = opFunctor.map p} where
  toFun τ := ⟨(join.opIso K X).inv ≫ opFunctor.map τ.val, by
    rw [← join.opFunctor_map_inl_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      τ.property]⟩
  invFun τ := ⟨opFunctor.preimage ((join.opIso K X).hom ≫ τ.val), by
    apply opFunctor.map_injective
    simp [τ.property]⟩
  left_inv τ := by simp
  right_inv τ := by simp

/-- Maps $`X \longrightarrow C_{p/}` correspond to maps
$`X^{\mathrm{op}} \longrightarrow C^{\mathrm{op}}_{/p^{\mathrm{op}}}` by taking opposites, since the
coslice is the opposite of this slice. -/
private def opHomEquiv : (X ⟶ coslice p) ≃ (X.op ⟶ slice (opFunctor.map p)) :=
  (opSliceIso p).homToEquiv.trans
    (opEquivalence.toAdjunction.homEquiv X (slice (opFunctor.map p))).symm

private lemma opHomEquiv_comp (f : Y ⟶ X) (F : X ⟶ coslice p) :
    opHomEquiv (f ≫ F) = opFunctor.map f ≫ opHomEquiv F := by
  -- `opHomEquiv` postcomposes with `(opSliceIso p).hom` before the adjunction bijection.
  have h : (f ≫ F) ≫ (opSliceIso p).hom = f ≫ F ≫ (opSliceIso p).hom := Category.assoc _ _ _
  exact (congrArg (opEquivalence.toAdjunction.homEquiv Y (slice (opFunctor.map p))).symm h).trans
    (opEquivalence.toAdjunction.homEquiv_naturality_left_symm f (F ≫ (opSliceIso p).hom))

/-- *The universal property of the coslice*: maps $`X \longrightarrow C_{p/}` correspond to maps
$`K \star X \longrightarrow C` extending {lean}`p`. -/
noncomputable def homEquiv : (X ⟶ coslice p) ≃ {τ : join K X ⟶ C // join.inl K X ≫ τ = p} :=
  opHomEquiv.trans (slice.homEquiv.trans opEquiv.symm)

/-- Under the opposite, the map $`K \star X \longrightarrow C` corresponding to
$`F : X \longrightarrow C_{p/}` is the map
$`X^{\mathrm{op}} \star K^{\mathrm{op}} \longrightarrow C^{\mathrm{op}}` corresponding to the map
$`X^{\mathrm{op}} \longrightarrow C^{\mathrm{op}}_{/p^{\mathrm{op}}}` opposite to {lean}`F`. -/
private lemma opIso_inv_comp_opFunctor_map_homEquiv_coe (F : X ⟶ coslice p) :
    (join.opIso K X).inv ≫ opFunctor.map (homEquiv F).val = (slice.homEquiv (opHomEquiv F)).val :=
  congrArg Subtype.val (opEquiv.apply_symm_apply _)

/-- The universal property of the coslice is natural in {lean}`X`: precomposing with
$`f : Y \longrightarrow X` corresponds to precomposing with $`K \star f`. -/
@[simp]
lemma homEquiv_comp_coe (f : Y ⟶ X) (F : X ⟶ coslice p) :
    (homEquiv (f ≫ F)).val = join.map (𝟙 K) f ≫ (homEquiv F).val := by
  -- Pass to opposites, where the claim is the naturality of the universal property of the slice
  -- (`SSet.slice.homEquiv_comp_coe`) transported along the natural isomorphism `SSet.join.opIso`.
  apply opFunctor.map_injective
  rw [← cancel_epi (join.opIso K Y).inv, opIso_inv_comp_opFunctor_map_homEquiv_coe,
    opHomEquiv_comp, slice.homEquiv_comp_coe, Functor.map_comp,
    ← opIso_inv_comp_opFunctor_map_homEquiv_coe, join.opIso_inv_comp_opFunctor_map_map_assoc,
    CategoryTheory.Functor.map_id]

variable (p) in
/-- The coslice $`C_{p/}` represents the presheaf of maps $`K \star X \longrightarrow C` extending
{lean}`p`. -/
noncomputable def representableBy : (functor p).RepresentableBy (coslice p) where
  homEquiv := homEquiv
  homEquiv_comp f g := Subtype.ext (homEquiv_comp_coe f g)

/-- Maps to the coslice are equal when the corresponding maps $`K \star X \longrightarrow C` are
equal. -/
lemma hom_ext {F G : X ⟶ coslice p} (h : (homEquiv F).val = (homEquiv G).val) : F = G :=
  homEquiv.injective (Subtype.ext h)

variable (p) in
/-- The coslice of a terminal simplicial set is terminal: over the point there is exactly one
cocone under every diagram. -/
noncomputable def isTerminal (hC : Limits.IsTerminal C) : Limits.IsTerminal (coslice p) :=
  Limits.IsTerminal.ofUniqueHom (fun _ ↦ homEquiv.symm ⟨hC.from _, hC.hom_ext _ _⟩)
    fun _ _ ↦ hom_ext (hC.hom_ext _ _)

/-- The {lean}`n`-simplices of the coslice $`C_{p/}` are the maps
$`K \star \Delta[n] \longrightarrow C` extending {lean}`p`. -/
noncomputable def objEquiv {n : SimplexCategoryᵒᵖ} :
    (coslice p).obj n ≃ {σ : join K (stdSimplex.obj n.unop) ⟶ C // join.inl K _ ≫ σ = p} :=
  yonedaEquiv.symm.trans homEquiv

/-- The simplex of $`C_{p/}` given by {lean}`σ` corresponds to the map
$`\Delta[n] \longrightarrow C_{p/}` given by {lean}`σ`. -/
lemma objEquiv_apply {n : SimplexCategory} (σ : (coslice p).obj (op n)) :
    objEquiv σ = homEquiv (yonedaEquiv.symm σ) :=
  (rfl)

/-- The simplex of the coslice that a map $`F : X \longrightarrow C_{p/}` assigns to a simplex
{lean}`x` of {lean}`X` is the restriction along $`K \star x` of the map
$`K \star X \longrightarrow C` corresponding to {lean}`F`. -/
lemma objEquiv_app_coe {n : SimplexCategory} (F : X ⟶ coslice p) (x : X.obj (op n)) :
    (objEquiv (F.app _ x)).val = join.map (𝟙 K) (yonedaEquiv.symm x) ≫ (homEquiv F).val := by
  rw [objEquiv_apply, ← yonedaEquiv_symm_comp, homEquiv_comp_coe]

/-- The map to the coslice given by $`\tau : K \star X \longrightarrow C` sends a simplex {lean}`x`
of {lean}`X` to the simplex $`(K \star x) \gg \tau`. -/
@[simp]
lemma homEquiv_symm_app_coe {n : SimplexCategory}
    (τ : {τ : join K X ⟶ C // join.inl K X ≫ τ = p}) (x : X.obj (op n)) :
    (objEquiv ((homEquiv.symm τ).app _ x)).val = join.map (𝟙 K) (yonedaEquiv.symm x) ≫ τ.val := by
  rw [objEquiv_app_coe, Equiv.apply_symm_apply]

/-- The faces and degeneracies of the coslice act on a simplex
$`\sigma : K \star \Delta[n] \longrightarrow C` by precomposition with the induced maps of joins. -/
@[simp]
lemma objEquiv_map_coe {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (σ : (coslice p).obj n) :
    (objEquiv ((coslice p).map f σ)).val =
      join.map (𝟙 K) (stdSimplex.map f.unop) ≫ (objEquiv σ).val := by
  have h := yonedaEquiv_symm_naturality_left (X := coslice p) f.unop σ
  rw [Quiver.Hom.op_unop] at h
  rw [objEquiv_apply, objEquiv_apply, ← h, homEquiv_comp_coe]

variable (p) in
/-- The projection $`C_{p/} \longrightarrow C`, restricting a simplex
$`K \star \Delta[n] \longrightarrow C` of the coslice to $`\Delta[n]`
({forward}`SSet.coslice.π_app`). -/
noncomputable def π : coslice p ⟶ C :=
  join.inr K (coslice p) ≫ (homEquiv (𝟙 (coslice p))).val

/-- The projection of the coslice to {lean}`C` corresponds, under the universal property, to
restricting along the inclusion $`X \longrightarrow K \star X`. -/
@[reassoc (attr := simp)]
lemma comp_π (F : X ⟶ coslice p) : F ≫ π p = join.inr K X ≫ (homEquiv F).val := by
  rw [π, ← join.inr_map_assoc (𝟙 K) F, ← homEquiv_comp_coe, Category.comp_id]

variable (p) in
/-- *The projection of the coslice is opposite to the projection of the slice*: through the
identification of $`C_{p/}` with $`(C^{\mathrm{op}}_{/p^{\mathrm{op}}})^{\mathrm{op}}`
({name}`SSet.coslice.opSliceIso`), the projection $`C_{p/} \longrightarrow C` is the opposite of the
projection $`C^{\mathrm{op}}_{/p^{\mathrm{op}}} \longrightarrow C^{\mathrm{op}}`, followed by
$`C^{opop} \cong C`. -/
lemma opSliceIso_inv_comp_π :
    (opSliceIso p).inv ≫ π p =
      opFunctor.map (slice.π (opFunctor.map p)) ≫ opFunctorCompOpFunctorIso.hom.app C := by
  have h : opFunctor.map (π p) = opHomEquiv (𝟙 _) ≫ slice.π (opFunctor.map p) := by
    rw [slice.comp_π, ← opIso_inv_comp_opFunctor_map_homEquiv_coe, π, Functor.map_comp,
      ← join.opFunctor_map_inr_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc]
  let adj : opFunctor.{u} ⊣ opFunctor := opEquivalence.toAdjunction
  have hi : (adj.homEquiv (coslice p) (slice (opFunctor.map p)))
      (opHomEquiv (𝟙 _)) = (opSliceIso p).hom :=
    (adj.homEquiv _ _).apply_symm_apply _
  have h' := congrArg (adj.homEquiv (coslice p) C.op) h
  rw [adj.homEquiv_naturality_right, hi, Adjunction.homEquiv_unit] at h'
  have hu : adj.unit = opFunctorCompOpFunctorIso.inv := opEquivalence.toAdjunction_unit
  rw [hu] at h'
  apply (Iso.inv_comp_eq _).2
  -- Naturality moves the unit past the projection; its inverse then cancels it.
  simpa only [Category.assoc, ← Functor.comp_map,
    ← opFunctorCompOpFunctorIso.inv.naturality_assoc, Functor.id_map,
    Iso.inv_hom_id_app, Category.comp_id] using
    congrArg (· ≫ opFunctorCompOpFunctorIso.hom.app C) h'

variable (p) in
/-- The coslice under the empty diagram is the whole simplicial set: when {lean}`K` is empty, the
projection $`C_{p/} \longrightarrow C` is an isomorphism. -/
lemma isIso_π (hK : ¬ K.Nonempty) : IsIso (π p) := by
  refine isIso_of_yoneda_map_bijective _ fun X ↦ ⟨fun F G h ↦ hom_ext ?_, fun g ↦ ?_⟩
  · have := join.isIso_inr (L := X) hK
    simpa only [comp_π, cancel_epi] using h
  · have := join.isIso_inr (L := X) hK
    refine ⟨homEquiv.symm ⟨inv (join.inr K X) ≫ g, (isInitialOfNotNonempty hK).hom_ext _ _⟩, ?_⟩
    simp

/-- The projection to {lean}`C` sends a simplex $`\sigma : K \star \Delta[n] \longrightarrow C` of
the coslice to its restriction to $`\Delta[n]`. -/
@[simp]
lemma π_app {n : SimplexCategoryᵒᵖ} (σ : (coslice p).obj n) :
    (π p).app n σ = yonedaEquiv (join.inr K _ ≫ (objEquiv σ).val) := by
  rw [objEquiv_apply, ← comp_π, yonedaEquiv_comp, Equiv.apply_symm_apply]

variable {L D : SSet.{u}} {q : L ⟶ D}

/-- The map of coslices $`C_{p/} \longrightarrow D_{q/}` induced by maps $`i : L \longrightarrow K`
and $`g : C \longrightarrow D` with $`i \gg p \gg g = q`: it restricts a simplex
$`K \star \Delta[n] \longrightarrow C` of $`C_{p/}` along $`i \star \Delta[n]` and composes with
{lean}`g`. For $`g = \mathbb{1}_C` this is the restriction of cocones along {lean}`i`. -/
noncomputable def map (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q) : coslice p ⟶ coslice q :=
  homEquiv.symm ⟨join.map i (𝟙 _) ≫ (homEquiv (𝟙 (coslice p))).val ≫ g, by
    rw [join.inl_map_assoc, reassoc_of% (homEquiv (𝟙 (coslice p))).property, h]⟩

/-- Under the universal property, the map of coslices induced by {lean}`i` and {lean}`g` is
restriction along $`i \star X` followed by composition with {lean}`g`. -/
@[simp high]
lemma homEquiv_comp_map_coe (F : X ⟶ coslice p) (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q) :
    (homEquiv (F ≫ map i g h)).val = join.map i (𝟙 X) ≫ (homEquiv F).val ≫ g := by
  have hF := homEquiv_comp_coe F (𝟙 (coslice p))
  rw [Category.comp_id] at hF
  rw [map, homEquiv_comp_coe, Equiv.apply_symm_apply, hF, Category.assoc,
    ← join.map_comp_assoc, ← join.map_comp_assoc]
  simp

/-- The map of coslices induced by {lean}`i` and {lean}`g` sends a simplex
$`\sigma : K \star \Delta[n] \longrightarrow C` to its restriction along $`i \star \Delta[n]`,
composed with {lean}`g`. -/
@[simp]
lemma objEquiv_map_app_coe {n : SimplexCategory} (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q)
    (σ : (coslice p).obj (op n)) :
    (objEquiv ((map i g h).app _ σ)).val = join.map i (𝟙 _) ≫ (objEquiv σ).val ≫ g := by
  rw [objEquiv_apply, ← yonedaEquiv_symm_comp, homEquiv_comp_map_coe, ← objEquiv_apply]

/-- The map of coslices induced by identities is the identity. -/
@[simp]
lemma map_id (h : 𝟙 K ≫ p ≫ 𝟙 C = p) : map (𝟙 K) (𝟙 C) h = 𝟙 (coslice p) :=
  hom_ext (by rw [← Category.id_comp (map _ _ h), homEquiv_comp_map_coe]; simp)

/-- The restriction of cocones along {lean}`i` to a diagram {lean}`r` equal to $`i \gg p` is a copy
of the restriction to $`i \gg p`, so the two have the same properties. -/
lemma map_mem_iff (W : MorphismProperty SSet.{u}) (i : L ⟶ K) {r : L ⟶ C}
    (h : i ≫ p ≫ 𝟙 C = r) :
    W (map i (𝟙 C) h) ↔
      W (map i (𝟙 C) (by rw [Category.comp_id]) : coslice p ⟶ coslice (i ≫ p)) := by
  obtain rfl : i ≫ p = r := by simpa using h
  rfl

/-- Maps of coslices compose by composing the restrictions and the postcompositions. -/
@[reassoc]
lemma map_comp {M E : SSet.{u}} {r : M ⟶ E} (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q)
    (i' : M ⟶ L) (g' : D ⟶ E) (h' : i' ≫ q ≫ g' = r) :
    map i g h ≫ map i' g' h' = map (i' ≫ i) (g ≫ g') (by simp [← h', ← h]) := by
  refine hom_ext ?_
  rw [← Category.id_comp (map i g h ≫ _), ← Category.assoc, homEquiv_comp_map_coe,
    homEquiv_comp_map_coe, ← Category.id_comp (map (i' ≫ i) _ _), homEquiv_comp_map_coe]
  simp [← join.map_comp_assoc]

/-- Maps of coslices with equal underlying maps are equal. -/
lemma map_eq_map {i i' : L ⟶ K} {g g' : C ⟶ D} (hi : i = i') (hg : g = g')
    (h : i ≫ p ≫ g = q) (h' : i' ≫ p ≫ g' = q) :
    map i g h = map i' g' h' := by
  subst hi hg
  rfl

/-- A composite of maps of coslices is the map of coslices induced by any maps equal to the
composites of the underlying maps. -/
lemma map_comp_map_eq {M E : SSet.{u}} {r : M ⟶ E} {i : L ⟶ K} {g : C ⟶ D}
    (h : i ≫ p ≫ g = q) {i' : M ⟶ L} {g' : D ⟶ E} (h' : i' ≫ q ≫ g' = r) {j : M ⟶ K}
    {k : C ⟶ E} (hj : i' ≫ i = j) (hk : g ≫ g' = k) (hjk : j ≫ p ≫ k = r) :
    map i g h ≫ map i' g' h' = map j k hjk := by
  rw [map_comp]
  exact map_eq_map hj hk _ _

/-- The map of coslices induced by {lean}`i` and {lean}`g` lies over {lean}`g`. -/
-- Not `@[simp]`: `SSet.coslice.comp_π` rewrites the left-hand side.
@[reassoc]
lemma map_π (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q) : map i g h ≫ π q = π p ≫ g := by
  rw [comp_π, ← Category.id_comp (map i g h), homEquiv_comp_map_coe, join.inr_map_assoc,
    Category.id_comp, π, Category.assoc]

/-- Composing a map $`F : X \longrightarrow C_{p/}` with the opposite of a map of slices
$`M : C^{\mathrm{op}}_{/p^{\mathrm{op}}} \longrightarrow D^{\mathrm{op}}_{/q^{\mathrm{op}}}`
corresponds, on opposites, to composing with {lean}`M`. -/
private lemma opHomEquiv_comp_opFunctor_map (F : X ⟶ coslice p)
    (M : slice (opFunctor.map p) ⟶ slice (opFunctor.map q)) :
    opHomEquiv (F ≫ (opSliceIso p).hom ≫ opFunctor.map M ≫ (opSliceIso q).inv) =
      opHomEquiv F ≫ M := by
  have h : (F ≫ (opSliceIso p).hom ≫ opFunctor.map M ≫ (opSliceIso q).inv) ≫
      (opSliceIso q).hom = (F ≫ (opSliceIso p).hom) ≫ opFunctor.map M := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (opEquivalence.toAdjunction.homEquiv X (slice (opFunctor.map q))).symm h).trans
    (opEquivalence.toAdjunction.homEquiv_naturality_right_symm (F ≫ (opSliceIso p).hom) M)

/-- *Maps of coslices are opposite to maps of slices*: through the identification of coslices with
opposite slices ({name}`SSet.coslice.opSliceIso`), the map of coslices induced by {lean}`i` and
{lean}`g` corresponds to the opposite of the map of slices induced by $`i^{\mathrm{op}}` and
$`g^{\mathrm{op}}`. The maps {lean}`i'` and {lean}`g'` are any maps equal to $`i^{\mathrm{op}}` and
$`g^{\mathrm{op}}`, such as $`𝟙 L^{\mathrm{op}}` for $`i = \mathbb{1}_L`. -/
lemma opSliceIso_inv_comp_map (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q)
    {i' : L.op ⟶ K.op} {g' : C.op ⟶ D.op} (hi : opFunctor.map i = i')
    (hg : opFunctor.map g = g') :
    (opSliceIso p).inv ≫ map i g h = opFunctor.map
      (slice.map i' g' (by simp [← hi, ← hg, ← h]) :
        slice (opFunctor.map p) ⟶ slice (opFunctor.map q)) ≫ (opSliceIso q).inv := by
  subst hi hg
  rw [Iso.inv_comp_eq]
  -- Compare the corresponding maps `L ⋆ C_{p/} ⟶ D` after passing to opposites and precomposing
  -- with the join comparison `C_{p/}ᵒᵖ ⋆ Lᵒᵖ ≅ (L ⋆ C_{p/})ᵒᵖ`.
  refine hom_ext (opFunctor.map_injective ((cancel_epi (join.opIso L (coslice p)).inv).1 ?_))
  calc (join.opIso L (coslice p)).inv ≫ opFunctor.map (homEquiv (map i g h)).val
      = (join.opIso L (coslice p)).inv ≫ opFunctor.map (join.map i (𝟙 _)) ≫
          opFunctor.map ((homEquiv (𝟙 (coslice p))).val ≫ g) := by
        rw [← Functor.map_comp, ← homEquiv_comp_map_coe, Category.id_comp]
    _ = join.map (opFunctor.map (𝟙 _)) (opFunctor.map i) ≫ (join.opIso K (coslice p)).inv ≫
          opFunctor.map ((homEquiv (𝟙 (coslice p))).val ≫ g) := by
        rw [join.opIso_inv_comp_opFunctor_map_map_assoc]
    _ = (slice.homEquiv (opHomEquiv (𝟙 (coslice p)) ≫ slice.map (opFunctor.map i)
          (opFunctor.map g) (by simp [← h]) :
            (coslice p).op ⟶ slice (opFunctor.map q))).val := by
        rw [slice.homEquiv_comp_map_coe, CategoryTheory.Functor.map_id, Functor.map_comp,
          ← Category.assoc ((join.opIso K (coslice p)).inv),
          opIso_inv_comp_opFunctor_map_homEquiv_coe]
    _ = (join.opIso L (coslice p)).inv ≫ opFunctor.map (homEquiv ((opSliceIso p).hom ≫
          opFunctor.map (slice.map (opFunctor.map i) (opFunctor.map g) (by simp [← h]) :
            slice (opFunctor.map p) ⟶ slice (opFunctor.map q)) ≫ (opSliceIso q).inv)).val := by
        rw [opIso_inv_comp_opFunctor_map_homEquiv_coe, ← opHomEquiv_comp_opFunctor_map,
          Category.id_comp]

variable (p) in
/-- For a diagram {lean}`p'` equal to $`p^{\mathrm{op}}`, the identification of the opposite of the
slice $`C^{\mathrm{op}}_{/p'}` with the coslice $`C_{p/}`: the image under {name}`SSet.opFunctor` of
the isomorphism of slices $`C^{\mathrm{op}}_{/p'} \cong C^{\mathrm{op}}_{/p^{\mathrm{op}}}` induced
by identities, followed by the inverse of {name}`SSet.coslice.opSliceIso`. It identifies, for
instance, the opposite of the slice indexed by the composite
$`j^{\mathrm{op}} \gg \tau^{\mathrm{op}}` with the coslice under $`j \gg \tau`. -/
noncomputable def opSliceIsoOfEq {p' : K.op ⟶ C.op} (hp : p' = opFunctor.map p) :
    (slice p').op ≅ coslice p :=
  opFunctor.mapIso (asIso (slice.map (𝟙 _) (𝟙 _) (by simp [hp]) :
    slice p' ⟶ slice (opFunctor.map p))) ≪≫ (opSliceIso p).symm

/-- The isomorphism {name}`SSet.coslice.opSliceIsoOfEq` is the image under {name}`SSet.opFunctor` of
the map of slices induced by identities, followed by the inverse of {name}`SSet.coslice.opSliceIso`.
-/
lemma opSliceIsoOfEq_hom {p' : K.op ⟶ C.op} (hp : p' = opFunctor.map p) :
    (opSliceIsoOfEq p hp).hom = opFunctor.map (slice.map (𝟙 _) (𝟙 _) (by simp [hp]) :
      slice p' ⟶ slice (opFunctor.map p)) ≫ (opSliceIso p).inv :=
  (rfl)

variable (p) in
/-- For the diagram $`p^{\mathrm{op}}` itself, {name}`SSet.coslice.opSliceIsoOfEq` is the inverse of
{name}`SSet.coslice.opSliceIso`. -/
@[simp]
lemma opSliceIsoOfEq_rfl : opSliceIsoOfEq p rfl = (opSliceIso p).symm := by
  ext1
  simp [opSliceIsoOfEq_hom]

/-- *Naturality of {name}`SSet.coslice.opSliceIsoOfEq`*: through these identifications, the opposite
of the map of slices induced by $`i^{\mathrm{op}}` and $`g^{\mathrm{op}}` is the map of coslices
induced by {lean}`i` and {lean}`g`. The maps {lean}`i'` and {lean}`g'` are any maps equal to
$`i^{\mathrm{op}}` and $`g^{\mathrm{op}}`. -/
@[reassoc]
lemma opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom {p' : K.op ⟶ C.op} {q' : L.op ⟶ D.op}
    (hp : p' = opFunctor.map p) (hq : q' = opFunctor.map q) (i : L ⟶ K) (g : C ⟶ D)
    (h : i ≫ p ≫ g = q) {i' : L.op ⟶ K.op} {g' : C.op ⟶ D.op} (hi : opFunctor.map i = i')
    (hg : opFunctor.map g = g') (h' : i' ≫ p' ≫ g' = q') :
    opFunctor.map (slice.map i' g' h') ≫ (opSliceIsoOfEq q hq).hom =
      (opSliceIsoOfEq p hp).hom ≫ map i g h := by
  rw [opSliceIsoOfEq_hom, opSliceIsoOfEq_hom, Category.assoc, opSliceIso_inv_comp_map i g h hi hg,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, slice.map_comp, slice.map_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- Restricting cocones along an isomorphism and pushing them forward along an isomorphism is an
isomorphism of coslices: through {name}`SSet.coslice.opSliceIso`, it is the image under
{name}`SSet.opFunctor` of the map of slices pushing cones forward along $`g^{\mathrm{op}}` and
restricting along $`i^{\mathrm{op}}` ({name}`SSet.coslice.opSliceIso_inv_comp_map`), which is an
isomorphism ({name}`SSet.slice.isIso_map`). -/
instance isIso_map (i : L ⟶ K) [IsIso i] (g : C ⟶ D) [IsIso g] (h : i ≫ p ≫ g = q) :
    IsIso (map i g h) := by
  rw [(Iso.inv_comp_eq _).1 (opSliceIso_inv_comp_map i g h rfl rfl)]
  infer_instance

section restrictionMap

variable {S : SSet.{u}}

/-- For maps $`i : L \longrightarrow K`, $`p : X \longrightarrow S` and a diagram
$`\sigma : K \longrightarrow X`, the map
$`X_{\sigma/} \longrightarrow X_{i \gg \sigma/} \times_{S_{i \gg \sigma \gg p/}} S_{\sigma \gg p/}`
which restricts a cocone under {lean}`σ` along {lean}`i` and pushes it forward along {lean}`p`. It
is dual to {name}`SSet.slice.restrictionMap`. -/
noncomputable def restrictionMap (i : L ⟶ K) (p : X ⟶ S) (σ : K ⟶ X) :
    coslice σ ⟶ Limits.pullback (map (𝟙 L) p (by simp) : coslice (i ≫ σ) ⟶ coslice (i ≫ σ ≫ p))
      (map i (𝟙 S) (by simp) : coslice (σ ≫ p) ⟶ coslice (i ≫ σ ≫ p)) :=
  Limits.pullback.lift (map i (𝟙 X) (by simp)) (map (𝟙 K) p (by simp)) (by simp [map_comp])

/-- The first component of the relative coslice map restricts a cocone under {lean}`σ` along
{lean}`i`, to a cocone under $`i \gg \sigma`. -/
@[reassoc (attr := simp)]
lemma restrictionMap_fst (i : L ⟶ K) (p : X ⟶ S) (σ : K ⟶ X) :
    restrictionMap i p σ ≫ Limits.pullback.fst _ _ = map i (𝟙 X) (by simp) :=
  Limits.pullback.lift_fst _ _ _

/-- The second component of the relative coslice map pushes a cocone under {lean}`σ` forward along
{lean}`p`, to a cocone under $`\sigma \gg p`. -/
@[reassoc (attr := simp)]
lemma restrictionMap_snd (i : L ⟶ K) (p : X ⟶ S) (σ : K ⟶ X) :
    restrictionMap i p σ ≫ Limits.pullback.snd _ _ = map (𝟙 K) p (by simp) :=
  Limits.pullback.lift_snd _ _ _

end restrictionMap

end coslice

/-! ### Lifting problems for relative slices and coslices -/

section lifting

open Limits

variable {A B L P S : SSet.{u}}

namespace coslice

/-- *Relative coslice maps are isomorphic to opposites of relative slice maps*: for maps
$`j : A \longrightarrow B`, $`p : X \longrightarrow S` and $`\tau : B \longrightarrow X`, applying
the reversal functor {name}`SSet.opFunctor` to the relative slice map for $`j^{\mathrm{op}}`,
$`p^{\mathrm{op}}` and $`\tau^{\mathrm{op}}` gives an arrow isomorphic to the relative coslice map
$`X_{\tau/} \longrightarrow X_{j \gg \tau/} \times_{S_{j \gg \tau \gg p/}} S_{\tau \gg p/}`. On
sources the isomorphism is the identification of coslices with opposite slices
({name}`SSet.coslice.opSliceIso`). On targets it is the comparison of pullbacks, since
{name}`SSet.opFunctor` preserves pullbacks; the opposites of the slices indexed by the composites
$`j^{\mathrm{op}} \gg \tau^{\mathrm{op}}`, $`\tau^{\mathrm{op}} \gg p^{\mathrm{op}}` and
$`j^{\mathrm{op}} \gg \tau^{\mathrm{op}} \gg p^{\mathrm{op}}` are identified with the coslices under
$`j \gg \tau`, $`\tau \gg p` and $`j \gg \tau \gg p` by {name}`SSet.coslice.opSliceIsoOfEq`, which
is natural in maps of slices ({name}`SSet.coslice.opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom`).
-/
noncomputable def opSliceRestrictionMapArrowIso (j : A ⟶ B) (p : X ⟶ S) (τ : B ⟶ X) :
    Arrow.mk (opFunctor.map
      (slice.restrictionMap (opFunctor.map j) (opFunctor.map p) (opFunctor.map τ))) ≅
        Arrow.mk (restrictionMap j p τ) := by
  -- The opposite of the target of the relative slice map is a pullback of coslices.
  have hP := ((IsPullback.of_hasPullback
      (slice.map (𝟙 _) (opFunctor.map p) (by simp) :
        slice (opFunctor.map j ≫ opFunctor.map τ) ⟶
          slice (opFunctor.map j ≫ opFunctor.map τ ≫ opFunctor.map p))
      (slice.map (opFunctor.map j) (𝟙 _) (by simp) :
        slice (opFunctor.map τ ≫ opFunctor.map p) ⟶ _)).map opFunctor).of_iso (Iso.refl _)
    (opSliceIsoOfEq (j ≫ τ) (Functor.map_comp _ _ _).symm)
    (opSliceIsoOfEq (τ ≫ p) (Functor.map_comp _ _ _).symm)
    (opSliceIsoOfEq (j ≫ τ ≫ p) (by simp)) (f' := map (𝟙 A) p (by simp))
    (g' := map j (𝟙 S) (by simp)) (Category.id_comp _).symm (Category.id_comp _).symm
    (opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom _ _ (𝟙 A) p _
      (CategoryTheory.Functor.map_id _ _) rfl _)
    (opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom _ _ j (𝟙 S) _ rfl
      (CategoryTheory.Functor.map_id _ _) _)
  refine Arrow.isoMk (opSliceIso τ).symm hP.isoPullback (pullback.hom_ext ?_ ?_)
  · simp only [Arrow.mk_hom, Iso.symm_hom, Category.assoc]
    simp only [restrictionMap_fst, hP.isoPullback_hom_fst, ← Functor.map_comp_assoc,
      slice.restrictionMap_fst]
    rw [opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom rfl _ j (𝟙 X) _ rfl
        (CategoryTheory.Functor.map_id _ _), opSliceIsoOfEq_rfl, Iso.symm_hom]
  · simp only [Arrow.mk_hom, Iso.symm_hom, Category.assoc]
    simp only [restrictionMap_snd, hP.isoPullback_hom_snd, ← Functor.map_comp_assoc,
      slice.restrictionMap_snd]
    rw [opFunctor_map_slice_map_comp_opSliceIsoOfEq_hom rfl _ (𝟙 B) p _
        (CategoryTheory.Functor.map_id _ _) rfl, opSliceIsoOfEq_rfl, Iso.symm_hom]

/-- On sources, the isomorphism {name}`SSet.coslice.opSliceRestrictionMapArrowIso` is the
identification $`(X^{\mathrm{op}}_{/\tau^{\mathrm{op}}})^{\mathrm{op}} \cong X_{\tau/}` of
{name}`SSet.coslice.opSliceIso`. -/
@[simp]
lemma opSliceRestrictionMapArrowIso_hom_left (j : A ⟶ B) (p : X ⟶ S) (τ : B ⟶ X) :
    (opSliceRestrictionMapArrowIso j p τ).hom.left = (opSliceIso τ).inv :=
  (rfl)

/-- On targets, the first component of the isomorphism
{name}`SSet.coslice.opSliceRestrictionMapArrowIso` is the opposite of the first projection of the
pullback of slices, to $`X^{\mathrm{op}}_{/j^{\mathrm{op}} \gg \tau^{\mathrm{op}}}`, followed by the
identification {name}`SSet.coslice.opSliceIsoOfEq` of the opposite of this slice with the coslice
$`X_{j \gg \tau/}`. -/
@[reassoc (attr := simp)]
lemma opSliceRestrictionMapArrowIso_hom_right_fst (j : A ⟶ B) (p : X ⟶ S) (τ : B ⟶ X) :
    (opSliceRestrictionMapArrowIso j p τ).hom.right ≫ pullback.fst _ _ =
      opFunctor.map (pullback.fst _ _) ≫
        (opSliceIsoOfEq (j ≫ τ) (Functor.map_comp _ _ _).symm).hom :=
  IsPullback.isoPullback_hom_fst _

/-- On targets, the second component of the isomorphism
{name}`SSet.coslice.opSliceRestrictionMapArrowIso` is the opposite of the second projection of the
pullback of slices, to $`S^{\mathrm{op}}_{/\tau^{\mathrm{op}} \gg p^{\mathrm{op}}}`, followed by the
identification {name}`SSet.coslice.opSliceIsoOfEq` of the opposite of this slice with the coslice
$`S_{\tau \gg p/}`. -/
@[reassoc (attr := simp)]
lemma opSliceRestrictionMapArrowIso_hom_right_snd (j : A ⟶ B) (p : X ⟶ S) (τ : B ⟶ X) :
    (opSliceRestrictionMapArrowIso j p τ).hom.right ≫ pullback.snd _ _ =
      opFunctor.map (pullback.snd _ _) ≫
        (opSliceIsoOfEq (τ ≫ p) (Functor.map_comp _ _ _).symm).hom :=
  IsPullback.isoPullback_hom_snd _

/-- For an isomorphism {lean}`p`, the map {lean}`SSet.coslice.restrictionMap j p τ` is an
isomorphism: through {name}`SSet.coslice.opSliceRestrictionMapArrowIso`, it is isomorphic to the
opposite of a relative slice map, which is an isomorphism ({name}`SSet.slice.isIso_restrictionMap`).
-/
instance isIso_restrictionMap (j : A ⟶ B) (p : X ⟶ S) [IsIso p] (τ : B ⟶ X) :
    IsIso (restrictionMap j p τ) :=
  (Arrow.isIso_iff_isIso_of_isIso (opSliceRestrictionMapArrowIso j p τ).hom).1 inferInstance

/-- *Lifting against relative coslice maps is lifting against relative slice maps*: for maps
$`i : L \longrightarrow K`, $`j : A \longrightarrow B`, $`p : X \longrightarrow S` and
$`\tau : B \longrightarrow X`, the map {lean}`i` lifts against the relative coslice map
$`X_{\tau/} \longrightarrow X_{j \gg \tau/} \times_{S_{j \gg \tau \gg p/}} S_{\tau \gg p/}` exactly
when $`i^{\mathrm{op}}` lifts against the relative slice map for $`j^{\mathrm{op}}`,
$`p^{\mathrm{op}}` and $`\tau^{\mathrm{op}}`: applying the reversal functor {name}`SSet.opFunctor`
to the second map gives an arrow isomorphic to the first
({name}`SSet.coslice.opSliceRestrictionMapArrowIso`), and {name}`SSet.opFunctor` is an equivalence.
-/
theorem hasLiftingProperty_restrictionMap_iff_slice (i : L ⟶ K) (j : A ⟶ B) (p : X ⟶ S)
    (τ : B ⟶ X) :
    HasLiftingProperty i (restrictionMap j p τ) ↔
      HasLiftingProperty (opFunctor.map i)
        (slice.restrictionMap (opFunctor.map j) (opFunctor.map p) (opFunctor.map τ)) :=
  (HasLiftingProperty.iff_of_arrow_iso_right i (opSliceRestrictionMapArrowIso j p τ).symm).trans
    (opEquivalence.toAdjunction.hasLiftingProperty_iff i _).symm

/-- *Lifting problems for relative coslices are extension problems along a pushout-join.* Let
$`j : A \longrightarrow B`, $`i : L \longrightarrow K` and $`p : X \longrightarrow S`, and let
$`u : P \longrightarrow B \star K` be the map induced on a pushout {lean}`P` of
$`A \star K \leftarrow A \star L \rightarrow B \star L`. Then {lean}`i` lifts against every relative
coslice map
$`X_{\tau/} \longrightarrow X_{j \gg \tau/} \times_{S_{j \gg \tau \gg p/}} S_{\tau \gg p/}` exactly
when {lean}`u` lifts against {lean}`p`: through the universal property of the coslice, a lifting
problem, ranging over all diagrams $`\tau`, is a pair of maps $`A \star K \longrightarrow X` and
$`B \star L \longrightarrow X` agreeing on $`A \star L`, together with a map
$`B \star K \longrightarrow S` restricting to their composites with {lean}`p`, and a solution is a
map $`B \star K \longrightarrow X` over {name}`S` extending both. For a fixed $`\tau`, the map
$`B \star L \longrightarrow X` must restrict to $`\tau` on {lean}`B`. The criterion is deduced from
its slice counterpart {name}`SSet.slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout`
by passing to opposites ({name}`SSet.coslice.hasLiftingProperty_restrictionMap_iff_slice`). -/
theorem forall_hasLiftingProperty_restrictionMap_iff_of_isPushout (j : A ⟶ B) (i : L ⟶ K)
    (p : X ⟶ S) {f : join A K ⟶ P} {g : join B L ⟶ P}
    (h : IsPushout (join.map (𝟙 A) i) (join.map j (𝟙 L)) f g) {u : P ⟶ join B K}
    (hf : f ≫ u = join.map j (𝟙 K)) (hg : g ≫ u = join.map (𝟙 B) i) :
    (∀ τ : B ⟶ X, HasLiftingProperty i (restrictionMap j p τ)) ↔ HasLiftingProperty u p := by
  -- Pass to opposites, where the claim is the slice criterion for `iᵒᵖ`, `jᵒᵖ` and `pᵒᵖ` along
  -- the opposite pushout square, whose corners are joins of opposites (`SSet.join.opIso`).
  have h' : IsPushout (join.map (𝟙 L.op) (opFunctor.map j)) (join.map (opFunctor.map i) (𝟙 A.op))
      ((join.opIso B L).inv ≫ opFunctor.map g) ((join.opIso A K).inv ≫ opFunctor.map f) :=
    (h.map opFunctor).flip.of_iso (join.opIso A L) (join.opIso B L) (join.opIso A K) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have hu := slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout (opFunctor.map i)
    (opFunctor.map j) (opFunctor.map p) h' (u := opFunctor.map u ≫ (join.opIso B K).hom)
    (by simp [← Functor.map_comp_assoc, hg]) (by simp [← Functor.map_comp_assoc, hf])
  rw [← HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk (Iso.refl _) (join.opIso B K) :
      Arrow.mk (opFunctor.map u) ≅ Arrow.mk (opFunctor.map u ≫ (join.opIso B K).hom)),
    opFunctor.hasLiftingProperty_iff_of_isEquivalence] at hu
  rw [← hu]
  refine ⟨fun H σ ↦ ?_, fun H τ ↦ (hasLiftingProperty_restrictionMap_iff_slice i j p τ).2 (H _)⟩
  rw [← opFunctor.map_preimage σ, ← hasLiftingProperty_restrictionMap_iff_slice]
  exact H _

/-- *Lifting problems for maps of coslices are lifting problems along a join.* A map
$`i : A \longrightarrow B` lifts against $`X_{\tau/} \longrightarrow S_{\tau \gg p/}` for every
diagram $`\tau : K \longrightarrow X` exactly when
$`K \star i : K \star A \longrightarrow K \star B` lifts against $`p : X \longrightarrow S`. -/
theorem forall_hasLiftingProperty_map_id_iff (i : A ⟶ B) (p : X ⟶ S) :
    (∀ τ : K ⟶ X, HasLiftingProperty i
      (map (𝟙 K) p (Category.id_comp _) : coslice τ ⟶ coslice (τ ≫ p))) ↔
      HasLiftingProperty (join.map (𝟙 K) i) p := by
  refine ⟨fun H ↦ ⟨fun {t b} sq ↦ ?_⟩, fun H τ ↦ ⟨fun {a b} sq ↦ ?_⟩⟩
  · have hb : join.inl K B ≫ b = (join.inl K A ≫ t) ≫ p := by
      rw [Category.assoc, sq.w, join.inl_map_assoc, Category.id_comp]
    have sq' : CommSq (homEquiv.symm ⟨t, rfl⟩) i
        (map (𝟙 K) p (Category.id_comp _) : coslice (join.inl K A ≫ t) ⟶ _)
        (homEquiv.symm ⟨b, hb⟩) :=
      ⟨hom_ext (by simp [sq.w])⟩
    have := H (join.inl K A ≫ t)
    exact ⟨⟨⟨(homEquiv sq'.lift).val, by rw [← homEquiv_comp_coe, sq'.fac_left]; simp,
      by simpa only [homEquiv_comp_map_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply]
        using congrArg (fun F ↦ (homEquiv F).val) sq'.fac_right⟩⟩⟩
  · have sq' : CommSq (homEquiv a).val (join.map (𝟙 K) i) p (homEquiv b).val :=
      ⟨by simpa using congrArg (fun F ↦ (homEquiv F).val) sq.w⟩
    refine ⟨⟨⟨homEquiv.symm ⟨sq'.lift, ?_⟩, hom_ext (by simp), hom_ext (by simp)⟩⟩⟩
    calc join.inl K B ≫ sq'.lift = join.inl K A ≫ join.map (𝟙 K) i ≫ sq'.lift := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = τ := by rw [sq'.fac_left, (homEquiv a).property]

open MorphismProperty in
/-- Postcomposition with a trivial fibration induces a trivial fibration of coslices,
for arbitrary simplicial sets and any fixed diagram shape. -/
lemma rlp_map_of_rlp_monomorphisms {X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ Y} (h : 𝟙 K ≫ p ≫ f = q) :
    (monomorphisms SSet.{u}).rlp
      (map (𝟙 K) f h : coslice p ⟶ coslice q) := by
  rw [Category.id_comp] at h
  subst q
  intro A B i hi
  have : Mono i := hi
  exact (forall_hasLiftingProperty_map_id_iff i f).mpr
    (hf _ (monomorphisms.infer_property _)) p

end coslice

namespace slice

/-- *Lifting problems for relative slices and relative coslices correspond.* For maps
$`j : A \longrightarrow B`, $`i : L \longrightarrow K` and $`p : X \longrightarrow S`, the map
{lean}`j` lifts against every relative slice map
$`X_{/\sigma} \longrightarrow X_{/i \gg \sigma} \times_{S_{/i \gg \sigma \gg p}} S_{/\sigma \gg p}`
exactly when {lean}`i` lifts against every relative coslice map
$`X_{\tau/} \longrightarrow X_{j \gg \tau/} \times_{S_{j \gg \tau \gg p/}} S_{\tau \gg p/}`: both
say that the pushout-join of {lean}`j` and {lean}`i` lifts against {lean}`p`. -/
theorem forall_hasLiftingProperty_restrictionMap_iff (j : A ⟶ B) (i : L ⟶ K) (p : X ⟶ S) :
    (∀ σ : K ⟶ X, HasLiftingProperty j (restrictionMap i p σ)) ↔
      ∀ τ : B ⟶ X, HasLiftingProperty i (coslice.restrictionMap j p τ) := by
  have h := IsPushout.of_hasPushout (join.map (𝟙 A) i) (join.map j (𝟙 L))
  have hw : join.map (𝟙 A) i ≫ join.map j (𝟙 K) = join.map j (𝟙 L) ≫ join.map (𝟙 B) i := by
    simp [← join.map_comp]
  rw [forall_hasLiftingProperty_restrictionMap_iff_of_isPushout j i p h (pushout.inl_desc _ _ hw)
    (pushout.inr_desc _ _ hw), coslice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout
    j i p h (pushout.inl_desc _ _ hw) (pushout.inr_desc _ _ hw)]

end slice

end lifting

/-! ### Fibres of the inclusion of a vertex -/

namespace coslice

open Limits

variable {L Z : SSet.{u}} (x y : L _⦋0⦌)

/-- Maps from {lean}`Z` to the fibre $`\{x\} \times_L L_{y/}` over {lean}`y` of the inclusion of the
vertex {lean}`x` are the maps $`\Delta[0] \star Z \longrightarrow L` sending the cone point to
{lean}`y` and {lean}`Z` to {lean}`x`. This is the universal property of the left mapping space
$`\operatorname{Hom}^L_L(y, x)`.
-/
noncomputable def pullbackConstHomEquiv :
    (Z ⟶ pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) ≃
      {τ : join Δ[0] Z ⟶ L // join.inl _ _ ≫ τ = const y ∧ join.inr _ _ ≫ τ = const x} where
  toFun g := ⟨(homEquiv (g ≫ pullback.snd _ _)).val, (homEquiv _).property, by
    rw [← comp_π, Category.assoc, ← pullback.condition, comp_const, comp_const]⟩
  invFun τ := pullback.lift (stdSimplex.isTerminalObj₀.from Z) (homEquiv.symm ⟨τ.val, τ.property.1⟩)
      (by
    rw [comp_π, Equiv.apply_symm_apply, τ.property.2, comp_const])
  left_inv g := pullback.hom_ext stdSimplex.ext₀ (by
    rw [pullback.lift_snd]
    exact homEquiv.symm_apply_apply _)
  right_inv τ := Subtype.ext (by simp)

/-- The universal property of the fibre $`\{x\} \times_L L_{y/}` is natural: precomposing with
$`g : Z' \longrightarrow Z` corresponds to precomposing with $`\Delta[0] \star g`. -/
@[simp]
lemma pullbackConstHomEquiv_comp_coe {Z' : SSet.{u}} (g : Z' ⟶ Z)
    (h : Z ⟶ pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) :
    (pullbackConstHomEquiv x y (g ≫ h)).val = join.map (𝟙 _) g ≫ (pullbackConstHomEquiv x y h).val
        := by
  simp only [pullbackConstHomEquiv, Equiv.coe_fn_mk, homEquiv_comp_coe]
  rw [← join.map_comp_assoc, Category.comp_id]

/-- The map $`\Delta[0] \star Z \longrightarrow L` attached to
$`g : Z \longrightarrow \{x\} \times_L L_{y/}` is the map attached by the universal property of the
coslice to the projection {lean}`g ≫ pullback.snd _ _` of {lean}`g` to $`L_{y/}`. -/
lemma pullbackConstHomEquiv_apply_coe
    (g : Z ⟶ pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) :
    (pullbackConstHomEquiv x y g).val = (homEquiv (g ≫ pullback.snd _ _)).val :=
  (rfl)

/-- The projection to the coslice $`L_{y/}` of the map to the fibre $`\{x\} \times_L L_{y/}`
attached to $`\tau : \Delta[0] \star Z \longrightarrow L` is the map attached to {lean}`τ` by the
universal property of the coslice. -/
@[simp]
lemma pullbackConstHomEquiv_symm_comp_snd
    (τ : {τ : join Δ[0] Z ⟶ L // join.inl _ _ ≫ τ = const y ∧ join.inr _ _ ≫ τ = const x}) :
    (pullbackConstHomEquiv x y).symm τ ≫ pullback.snd _ _ = homEquiv.symm ⟨τ.val, τ.property.1⟩ :=
  pullback.lift_snd _ _ _

/-- The vertices of the fibre $`\{x\} \times_L L_{y/}` over {lean}`y` of the inclusion of the vertex
{lean}`x` are the edges from {lean}`y` to {lean}`x`. -/
noncomputable def pullbackConstObj₀Equiv :
    (pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) _⦋0⦌ ≃ Edge y x :=
  yonedaEquiv.symm.trans ((pullbackConstHomEquiv x y).trans (join.coneEdgeEquiv x y))

/-- The edge attached to a vertex {lean}`s` of the fibre $`\{x\} \times_L L_{y/}` is the map
$`\Delta[1] \cong \Delta[0] \star \Delta[0] \longrightarrow L` corresponding to {lean}`s`. -/
@[simp]
lemma pullbackConstObj₀Equiv_apply_edge
    (s : (pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) _⦋0⦌) :
    (pullbackConstObj₀Equiv x y s).edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
        (pullbackConstHomEquiv x y (yonedaEquiv.symm s)).val) :=
  join.coneEdgeEquiv_apply_edge x y _

/-- The map $`\Delta[0] \star \Delta[0] \longrightarrow L` attached to the vertex of the fibre
$`\{x\} \times_L L_{y/}` corresponding to an edge {lean}`e` from {lean}`y` to {lean}`x` is the map
attached to {lean}`e` by {name}`SSet.join.coneEdgeEquiv`. -/
@[simp]
lemma pullbackConstHomEquiv_const_pullbackConstObj₀Equiv_symm (e : Edge y x) :
    pullbackConstHomEquiv x y (const ((pullbackConstObj₀Equiv x y).symm e)) =
      (join.coneEdgeEquiv x y).symm e := by
  simpa [pullbackConstObj₀Equiv] using congrArg (pullbackConstHomEquiv x y)
    (yonedaEquiv_symm_zero ((pullbackConstObj₀Equiv x y).symm e)).symm

/-- If {lean}`L` is strict Segal, every simplex of the fibre $`\{x\} \times_L L_{y/}` is totally
degenerate: a map $`\Delta[0] \star \Delta[n] \longrightarrow L` sending $`\Delta[n]` to {lean}`x`
is determined by its edge from the cone point to the vertex $`0`. -/
private lemma surjective_pullback_map_const [L.IsStrictSegal] (n : ℕ) :
    Function.Surjective ((pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))).map
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
  intro s
  refine ⟨(pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))).map
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s, ?_⟩
  apply yonedaEquiv.symm.injective
  rw [← (pullbackConstHomEquiv x y).apply_eq_iff_eq, Subtype.ext_iff]
  simp only [← yonedaEquiv_symm_naturality_left, pullbackConstHomEquiv_comp_coe]
  apply join.hom_ext_of_isStrictSegal
  · -- The vertex `0` is fixed by the operator collapsing `⦋n⦌` onto its vertex `0`.
    simp only [← join.map_comp_assoc, Category.comp_id, ← Functor.map_comp,
      SimplexCategory.const_comp, SimplexCategory.const_apply]
  · simp only [join.inr_map_assoc, (pullbackConstHomEquiv x y _).property.2, comp_const]

/-- If {lean}`L` is strict Segal, sending an edge from {lean}`y` to {lean}`x` to the totally
degenerate simplices at the corresponding vertex of the fibre $`\{x\} \times_L L_{y/}` is an
isomorphism from the discrete simplicial set on these edges. -/
instance isIso_constHomEquiv_symm [L.IsStrictSegal] :
    IsIso ((constHomEquiv (Edge y x)).symm (pullbackConstObj₀Equiv x y).symm) :=
  SSet.isIso_constHomEquiv_symm (pullbackConstObj₀Equiv x y).symm.bijective
    (surjective_pullback_map_const x y)

/-- If {lean}`L` is strict Segal, for instance the nerve of a category, the fibre
$`\{x\} \times_L L_{y/}` over {lean}`y` of the inclusion of the vertex {lean}`x` is the discrete
simplicial set on the edges from {lean}`y` to {lean}`x`. -/
noncomputable def constEdgeIso [L.IsStrictSegal] :
    (Functor.const SimplexCategoryᵒᵖ).obj (Edge y x) ≅
      pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L)) :=
  asIso ((constHomEquiv (Edge y x)).symm (pullbackConstObj₀Equiv x y).symm)

/-- On vertices, the discreteness isomorphism sends an edge from {lean}`y` to {lean}`x` to the
corresponding vertex of the fibre $`\{x\} \times_L L_{y/}`. -/
@[simp]
lemma constEdgeIso_hom_app_zero [L.IsStrictSegal] (e : Edge y x) :
    dsimp% (constEdgeIso x y).hom.app (op ⦋0⦌) e = (pullbackConstObj₀Equiv x y).symm e :=
  constHomEquiv_symm_app_zero (Edge y x) (pullbackConstObj₀Equiv x y).symm e

/-- On vertices, the inverse of the discreteness isomorphism sends a vertex of the fibre
$`\{x\} \times_L L_{y/}` to the corresponding edge from {lean}`y` to {lean}`x`. -/
@[simp]
lemma constEdgeIso_inv_app_zero [L.IsStrictSegal]
    (s : (pullback (const x : Δ[0] ⟶ L) (π (const y : Δ[0] ⟶ L))) _⦋0⦌) :
    dsimp% (constEdgeIso x y).inv.app (op ⦋0⦌) s = pullbackConstObj₀Equiv x y s := by
  apply (pullbackConstObj₀Equiv x y).symm.injective
  rw [Equiv.symm_apply_apply, ← constEdgeIso_hom_app_zero]
  simp

end coslice

section edge

variable {K L C : SSet.{u}} {p : K ⟶ C}

namespace coslice

/-- The edge from $`p(k)` to the cone point of a cocone {lean}`c` under a diagram
$`p : K \longrightarrow C`, for a vertex {lean}`k` of {lean}`K`. -/
noncomputable def edge (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    C.Edge (p.app _ k) ((π p).app _ c) :=
  join.coneEdgeEquiv _ _ ⟨join.map (const k) (𝟙 _) ≫ (objEquiv c).val, by
    rw [join.inl_map_assoc, (objEquiv c).property, const_comp], by
    rw [join.inr_map_assoc, Category.id_comp, π_app]
    exact (yonedaEquiv.symm_apply_apply _).symm.trans (yonedaEquiv_symm_zero _)⟩

@[simp]
lemma edge_edge (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    (edge c k).edge = yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (const k) (𝟙 _) ≫ (objEquiv c).val) := by
  rw [edge, join.coneEdgeEquiv_apply_edge]

/-- The edges of a restricted cocone are edges of the cocone: restricting a cocone {lean}`c` along
$`i : L \longrightarrow K` and pushing it forward along {lean}`g` sends the edge at $`i(l)` to the
edge at {lean}`l`. -/
lemma edge_map_app {D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q)
    (c : (coslice p) _⦋0⦌) (l : L _⦋0⦌) :
    (edge ((map i g h).app _ c) l).edge = g.app _ (edge c (i.app _ l)).edge := by
  rw [edge_edge, edge_edge, objEquiv_map_app_coe, ← yonedaEquiv_comp, ← join.map_comp_assoc,
    const_comp, Category.id_comp, Category.assoc, Category.assoc]

end coslice

end edge

end SSet
