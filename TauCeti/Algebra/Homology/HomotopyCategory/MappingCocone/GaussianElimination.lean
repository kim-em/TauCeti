/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian elimination for mapping cones

Let $`f : K_1 \boxplus K_2 \longrightarrow L_1 \boxplus L_2` be a morphism of cochain complexes
whose component $`K_1 \longrightarrow L_2` is an isomorphism $`e`. Writing $`f` as the matrix
$`(a, b) \mapsto (f_{11} a + f_{21} b, e a + f_{22} b)`, the mapping cone of $`f` contracts onto the
mapping cone of the _Schur complement_
$`g = f_{21} - f_{22} \gg e^{-1} \gg f_{11} : K_2 \longrightarrow L_1`, by a special contraction
({name}`TauCeti.SpecialContraction`, a strong deformation retraction) whose inclusion and projection
are maps of mapping cones induced by commutative squares:

* the projection $`\operatorname{mappingCone}(f) \longrightarrow \operatorname{mappingCone}(g)` is
  induced by the projection $`K_1 \boxplus K_2 \longrightarrow K_2` and by
  $`(x, y) \mapsto x - f_{11} e^{-1} y : L_1 \boxplus L_2 \longrightarrow L_1`;
* the inclusion $`\operatorname{mappingCone}(g) \longrightarrow \operatorname{mappingCone}(f)` is
  induced by $`b \mapsto (-e^{-1} f_{22} b, b) : K_2 \longrightarrow K_1 \boxplus K_2` and by the
  inclusion $`L_1 \longrightarrow L_1 \boxplus L_2`;
* the contracting homotopy sends the $`L_1 \boxplus L_2`-summand of the cone to its
  $`K_1 \boxplus K_2`-summand by $`(x, y) \mapsto (e^{-1} y, 0)`.

Shifting by $`-1` gives a homotopy equivalence of mapping cocones, compatible with their
projections. This is the mapping cone form of the Gaussian elimination lemma for complexes.

The main instance is the morphism
$`(a, b) \mapsto (u a, e a - s b) : A \boxplus F \longrightarrow A' \boxplus B` with
$`e : A \cong B`, whose Schur complement is $`s \gg e^{-1} \gg u : F \longrightarrow A'`. Its second
component imposes the relation $`e a = s b`, and eliminating $`a` shows that its fibre is homotopy
equivalent to the single fibre of $`s \gg e^{-1} \gg u`
({forward}`CochainComplex.mappingCocone.biprodLiftHomotopyEquiv`). Besser's rigid syntomic complex
of weight $`r` is the fibre of a morphism of this shape, with $`A` the rigid cohomology of the
special fibre over $`K_0`, $`u = 1 - p^{-r} \varphi`, $`e` the scalar extension from $`K_0` to $`K`,
$`F` the $`r`-th Hodge step of de Rham cohomology of the generic fibre and $`s` the specialization
map $`sp_r`. When $`K = K_0`, $`e` is an isomorphism, and the complex becomes the single fibre of
$`(1 - p^{-r} \varphi) \circ e^{-1} \circ sp_r`, with $`sp_r` retained as a map (Besser, Remark
8.7).

## Main definitions

* {forward}`CochainComplex.mappingCone.gaussianEliminationContraction`: the special contraction of
  $`\operatorname{mappingCone}(f)` onto $`\operatorname{mappingCone}(g)`, with homotopy
  {forward}`CochainComplex.mappingCone.gaussianEliminationHomotopy`.
* {forward}`CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv`: the homotopy equivalence
  $`\operatorname{mappingCocone}(f) \simeq \operatorname{mappingCocone}(g)`.
* {forward}`CochainComplex.mappingCocone.biprodLiftHomotopyEquiv`: the homotopy equivalence between
  the fibre of $`(a, b) \mapsto (u a, e a - s b)` and the fibre of $`s \gg e^{-1} \gg u`.

## Main results

* {forward}`CochainComplex.mappingCone.δ_gaussianEliminationHomotopy`: the differential of the
  contracting homotopy is the identity minus the projection onto $`\operatorname{mappingCone}(g)`
  followed by the inclusion.
* {forward}`CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_inv_hom_id`: the homotopy
  inverse is a section of the equivalence on the nose.
* {forward}`CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_hom_comp_fst`,
  {forward}`CochainComplex.mappingCocone.gaussianEliminationHomotopyEquiv_inv_comp_fst`:
  compatibility with the projections to $`K_1 \boxplus K_2` and to $`K_2`.
* {forward}`CochainComplex.mappingCocone.biprodLiftHomotopyEquiv_hom_comp_fst`,
  {forward}`CochainComplex.mappingCocone.biprodLiftHomotopyEquiv_inv_comp_fst`: the same for the
  fibre of $`(a, b) \mapsto (u a, e a - s b)`, whose homotopy inverse is
  $`b \mapsto (e^{-1} s b, b)` on the first component.

## References

* D. Bar-Natan, _Fast Khovanov homology computations_, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
* A. Besser, _Syntomic regulators and p-adic integration I: rigid syntomic regulators_, Israel J.
  Math. 120 (2000), Definition 6.1, Proposition 6.3 and Remark 8.7.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

section

variable {K₁ K₂ L₁ L₂ : CochainComplex C ℤ} (f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂) (e : K₁ ≅ L₂)
  (he : biprod.inl ≫ f ≫ biprod.snd = e.hom) (g : K₂ ⟶ L₁)
  (hg : biprod.inr ≫ f ≫ biprod.fst -
    biprod.inr ≫ f ≫ biprod.snd ≫ e.inv ≫ biprod.inl ≫ f ≫ biprod.fst = g)

namespace mappingCone

include he in
private lemma gaussianElimination_inl_snd_inv {Z : CochainComplex C ℤ} (h : K₁ ⟶ Z) :
    biprod.inl ≫ f ≫ biprod.snd ≫ e.inv ≫ h = h := by
  rw [reassoc_of% he, e.hom_inv_id_assoc]

include he hg in
/-- The square from {lean}`f` to its Schur complement {lean}`g` with vertical maps the projection
{lean}`K₁ ⊞ K₂ ⟶ K₂` and
$`(x, y) \mapsto x - f_{11} e^{-1} y : L_1 \boxplus L_2 \longrightarrow L_1` commutes. -/
lemma gaussianElimination_comm_hom :
    f ≫ biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)) = biprod.snd ≫ g := by
  apply biprod.hom_ext'
  · simp [biprod.desc_eq, gaussianElimination_inl_snd_inv f e he]
  · simp [biprod.desc_eq, ← hg, sub_eq_add_neg]

include he hg in
/-- The square from the Schur complement {lean}`g` to {lean}`f` with vertical maps
$`b \mapsto (-e^{-1} f_{22} b, b) : K_2 \longrightarrow K_1 \boxplus K_2` and the inclusion
{lean}`L₁ ⟶ L₁ ⊞ L₂` commutes. -/
lemma gaussianElimination_comm_inv :
    g ≫ biprod.inl = biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) ≫ f := by
  apply biprod.hom_ext
  · simp [biprod.lift_eq, ← hg, sub_eq_add_neg, add_comm]
  · simp [biprod.lift_eq, he]

include he in
/-- The decomposition of the identity of {lean}`K₁ ⊞ K₂` used by the contracting homotopy of
{forward}`gaussianEliminationContraction`. -/
private lemma gaussianElimination_id_source :
    f ≫ biprod.snd ≫ e.inv ≫ biprod.inl +
        biprod.snd ≫ biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) =
      𝟙 (K₁ ⊞ K₂) := by
  apply biprod.hom_ext'
  · simp [biprod.lift_eq, gaussianElimination_inl_snd_inv f e he]
  · simp [biprod.lift_eq]

include he in
/-- The decomposition of the identity of {lean}`L₁ ⊞ L₂` used by the contracting homotopy of
{forward}`gaussianEliminationContraction`. -/
private lemma gaussianElimination_id_target :
    biprod.snd ≫ e.inv ≫ biprod.inl ≫ f +
        biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)) ≫ biprod.inl =
      𝟙 (L₁ ⊞ L₂) := by
  apply biprod.hom_ext'
  · simp
  · apply biprod.hom_ext
    · simp
    · simp [he]

/-- The contracting homotopy of {forward}`gaussianEliminationContraction`: it sends the
{lean}`L₁ ⊞ L₂`-summand of {lean}`mappingCone f` to its {lean}`K₁ ⊞ K₂`-summand by
$`(x, y) \mapsto (e^{-1} y, 0)`, and vanishes on the {lean}`K₁ ⊞ K₂`-summand. -/
noncomputable def gaussianEliminationHomotopy : Cochain (mappingCone f) (mappingCone f) (-1) :=
  descCochain f (0 : Cochain _ _ (-2))
    ((Cochain.ofHom (biprod.snd ≫ e.inv ≫ biprod.inl)).comp (inl f) (zero_add _)) (by lia)

/-- {name}`gaussianEliminationHomotopy` vanishes on the {lean}`K₁ ⊞ K₂`-summand of
{lean}`mappingCone f`. -/
@[simp]
lemma inl_gaussianEliminationHomotopy :
    (inl f).comp (gaussianEliminationHomotopy f e) (show (-1 : ℤ) + -1 = -2 by lia) = 0 :=
  inl_descCochain ..

/-- {name}`gaussianEliminationHomotopy` sends the {lean}`L₁ ⊞ L₂`-summand of {lean}`mappingCone f`
to its {lean}`K₁ ⊞ K₂`-summand by $`(x, y) \mapsto (e^{-1} y, 0)`. -/
@[simp]
lemma inr_gaussianEliminationHomotopy :
    (Cochain.ofHom (inr f)).comp (gaussianEliminationHomotopy f e) (zero_add _) =
      (Cochain.ofHom (biprod.snd ≫ e.inv ≫ biprod.inl)).comp (inl f) (zero_add _) :=
  inr_descCochain ..

/-- The componentwise form of {name}`inl_gaussianEliminationHomotopy`. -/
@[reassoc (attr := simp)]
lemma inl_v_gaussianEliminationHomotopy_v (p₁ p₂ p₃ : ℤ) (h₁₂ : p₁ + (-1) = p₂)
    (h₂₃ : p₂ + (-1) = p₃) :
    (inl f).v p₁ p₂ h₁₂ ≫ (gaussianEliminationHomotopy f e).v p₂ p₃ h₂₃ = 0 := by
  rw [gaussianEliminationHomotopy, inl_v_descCochain_v, Cochain.zero_v]

/-- The componentwise form of {name}`inr_gaussianEliminationHomotopy`. -/
@[reassoc (attr := simp)]
lemma inr_f_gaussianEliminationHomotopy_v (p₁ p₂ : ℤ) (h₁₂ : p₁ + (-1) = p₂) :
    (inr f).f p₁ ≫ (gaussianEliminationHomotopy f e).v p₁ p₂ h₁₂ =
      (biprod.snd ≫ e.inv ≫ biprod.inl : L₁ ⊞ L₂ ⟶ K₁ ⊞ K₂).f p₁ ≫ (inl f).v p₁ p₂ h₁₂ := by
  rw [gaussianEliminationHomotopy, inr_f_descCochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v]

/-- {name}`gaussianEliminationHomotopy` is a contracting homotopy: its differential is the identity
of {lean}`mappingCone f` minus the projection onto {lean}`mappingCone g` followed by the inclusion
back. -/
lemma δ_gaussianEliminationHomotopy :
    δ (-1) 0 (gaussianEliminationHomotopy f e) = Cochain.ofHom (𝟙 _ -
      map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (gaussianElimination_comm_hom f e he g hg) ≫
      map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
        (gaussianElimination_comm_inv f e he g hg)) := by
  rw [ext_cochain_from_iff f (-1) 0 (neg_add_cancel 1), ← map_comp, gaussianEliminationHomotopy,
    δ_descCochain _ _ _ _ _ (neg_add_cancel 1)]
  constructor
  · simp only [δ_zero, Int.negOnePow_zero, Cochain.ofHom_comp,
      Cochain.comp_assoc_of_first_is_zero_cochain, one_smul, zero_add, δ_ofHom_comp, δ_inl,
      Cochain.comp_add, inl_fst_assoc, inl_snd_assoc, add_zero, Cochain.ofHom_sub,
      Cochain.comp_sub, Cochain.comp_id]
    rw [eq_sub_iff_add_eq]
    simp only [map, inl_desc, ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
      ← Cochain.add_comp, ← Cochain.ofHom_add, Category.assoc,
      gaussianElimination_id_source f e he, Cochain.id_comp]
  · simp only [δ_zero, Int.negOnePow_zero, one_smul, zero_add, δ_ofHom_comp, δ_inl,
      Cochain.comp_add, inr_fst_assoc, inr_snd_assoc, ← Cochain.ofHom_comp]
    congr 1
    rw [Preadditive.comp_sub, Category.comp_id, map, inr_desc, eq_sub_iff_add_eq]
    conv_rhs => rw [← Category.id_comp (inr f), ← gaussianElimination_id_target f e he]
    simp only [Preadditive.add_comp, Category.assoc]

/-- *Gaussian elimination for mapping cones.* If the component $`K_1 \longrightarrow L_2` of
{lean}`f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂` is an isomorphism {lean}`e`, then {lean}`mappingCone f` contracts onto
the mapping cone of the Schur complement
$`g = f_{21} - f_{22} \gg e^{-1} \gg f_{11} : K_2 \longrightarrow L_1`, by a special contraction (a
strong deformation retraction). Its inclusion is induced by $`b \mapsto (-e^{-1} f_{22} b, b)` and
the inclusion {lean}`L₁ ⟶ L₁ ⊞ L₂`, its projection by the projection {lean}`K₁ ⊞ K₂ ⟶ K₂` and
$`(x, y) \mapsto x - f_{11} e^{-1} y`, and its homotopy is {name}`gaussianEliminationHomotopy`. -/
noncomputable def gaussianEliminationContraction :
    TauCeti.SpecialContraction (mappingCone f) (mappingCone g) where
  incl := map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
    (gaussianElimination_comm_inv f e he g hg)
  proj := map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
    (gaussianElimination_comm_hom f e he g hg)
  homotopy := gaussianEliminationHomotopy f e
  incl_comp_proj := by rw [← map_comp]; simp [map_id]
  δ_homotopy := δ_gaussianEliminationHomotopy f e he g hg
  incl_comp_homotopy := by
    ext p q hpq
    simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v]
    apply ext_from g (p + 1) p rfl
    · simp
    · simp
  homotopy_comp_proj := by
    ext p q hpq
    simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v]
    apply ext_from f (p + 1) p rfl
    · simp
    · simp
  homotopy_comp_homotopy := by
    ext p q hpq
    simp only [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by lia) p (p + -1) q rfl (by lia),
      Cochain.zero_v]
    apply ext_from f (p + 1) p rfl
    · simp
    · simp
@[simp]
lemma gaussianEliminationContraction_incl :
    (gaussianEliminationContraction f e he g hg).incl =
      map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
        (gaussianElimination_comm_inv f e he g hg) :=
  (rfl)

@[simp]
lemma gaussianEliminationContraction_proj :
    (gaussianEliminationContraction f e he g hg).proj =
      map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (gaussianElimination_comm_hom f e he g hg) :=
  (rfl)

@[simp]
lemma gaussianEliminationContraction_homotopy :
    (gaussianEliminationContraction f e he g hg).homotopy = gaussianEliminationHomotopy f e :=
  (rfl)

end mappingCone

namespace mappingCocone

/-- *Gaussian elimination for mapping cocones.* If the component $`K_1 \longrightarrow L_2` of
{lean}`f : K₁ ⊞ K₂ ⟶ L₁ ⊞ L₂` is an isomorphism {lean}`e`, then the mapping cocone of {lean}`f` is
homotopy equivalent to the mapping cocone of the Schur complement
$`g = f_{21} - f_{22} \gg e^{-1} \gg f_{11} : K_2 \longrightarrow L_1`. Its map to
{lean}`mappingCocone g` is the shift by $`-1` of the projection of
{name}`CochainComplex.mappingCone.gaussianEliminationContraction`, and its homotopy inverse is the
shift of the inclusion. -/
noncomputable def gaussianEliminationHomotopyEquiv :
    HomotopyEquiv (mappingCocone f) (mappingCocone g) :=
  ((mappingCone.gaussianEliminationContraction f e he g hg).homotopyEquiv.shift (-1)).symm

/-- The map {lean}`mappingCocone f ⟶ mappingCocone g` of {name}`gaussianEliminationHomotopyEquiv` is
the map of mapping cocones induced by the square of the projection of
{name}`CochainComplex.mappingCone.gaussianEliminationContraction`. -/
lemma gaussianEliminationHomotopyEquiv_hom :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom =
      map f g biprod.snd (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst)))
        (mappingCone.gaussianElimination_comm_hom f e he g hg) := by
  rw [gaussianEliminationHomotopyEquiv, HomotopyEquiv.symm_hom, HomotopyEquiv.shift_inv,
    TauCeti.Contraction.homotopyEquiv_inv, mappingCone.gaussianEliminationContraction_proj,
    map_def]

/-- The homotopy inverse {lean}`mappingCocone g ⟶ mappingCocone f` of
{name}`gaussianEliminationHomotopyEquiv` is the map of mapping cocones induced by the square of the
inclusion of {name}`CochainComplex.mappingCone.gaussianEliminationContraction`. -/
lemma gaussianEliminationHomotopyEquiv_inv :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv =
      map g f (biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂)) biprod.inl
        (mappingCone.gaussianElimination_comm_inv f e he g hg) := by
  rw [gaussianEliminationHomotopyEquiv, HomotopyEquiv.symm_inv, HomotopyEquiv.shift_hom,
    TauCeti.Contraction.homotopyEquiv_hom, mappingCone.gaussianEliminationContraction_incl,
    map_def]

/-- The homotopy inverse of {name}`gaussianEliminationHomotopyEquiv` is a section of it on the nose.
-/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_hom_id :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv ≫
      (gaussianEliminationHomotopyEquiv f e he g hg).hom = 𝟙 _ := by
  have h := congrArg (fun φ ↦ φ⟦(-1 : ℤ)⟧')
    (mappingCone.gaussianEliminationContraction f e he g hg).incl_comp_proj
  rw [Functor.map_comp, CategoryTheory.Functor.map_id,
    mappingCone.gaussianEliminationContraction_incl,
    mappingCone.gaussianEliminationContraction_proj] at h
  rw [gaussianEliminationHomotopyEquiv_hom, gaussianEliminationHomotopyEquiv_inv, map_def,
    map_def]
  -- `h` is stated for `(mappingCone g)⟦-1⟧`, which is `mappingCocone g` by definition.
  exact h

/-- The equivalence {lean}`mappingCocone f ⟶ mappingCocone g` is compatible with the projections to
{lean}`K₁ ⊞ K₂` and {lean}`K₂`: on the first component it is the projection {lean}`K₁ ⊞ K₂ ⟶ K₂`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_hom_comp_fst :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom ≫ fst g = fst f ≫ biprod.snd := by
  rw [gaussianEliminationHomotopyEquiv_hom]
  exact map_fst _ _ _ _ _

/-- The homotopy inverse {lean}`mappingCocone g ⟶ mappingCocone f` is compatible with the
projections to {lean}`K₂` and {lean}`K₁ ⊞ K₂`: on the first component it is
$`b \mapsto (-e^{-1} f_{22} b, b)`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_comp_fst :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv ≫ fst f =
      fst g ≫ biprod.lift (-(biprod.inr ≫ f ≫ biprod.snd ≫ e.inv)) (𝟙 K₂) := by
  rw [gaussianEliminationHomotopyEquiv_inv]
  exact map_fst _ _ _ _ _

/-- On the second component, the equivalence {lean}`mappingCocone f ⟶ mappingCocone g` is
$`(x, y) \mapsto x - f_{11} e^{-1} y`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_hom_f_snd_v (p : ℤ) :
    (gaussianEliminationHomotopyEquiv f e he g hg).hom.f p ≫ (snd g).v p (p + -1) rfl =
      (snd f).v p (p + -1) rfl ≫
        (biprod.desc (𝟙 L₁) (-(e.inv ≫ biprod.inl ≫ f ≫ biprod.fst))).f (p + -1) := by
  rw [gaussianEliminationHomotopyEquiv_hom]
  exact map_f_snd_v _ _ _ _ _ p

/-- On the second component, the homotopy inverse {lean}`mappingCocone g ⟶ mappingCocone f` is the
inclusion {lean}`L₁ ⟶ L₁ ⊞ L₂`. -/
@[reassoc (attr := simp)]
lemma gaussianEliminationHomotopyEquiv_inv_f_snd_v (p : ℤ) :
    (gaussianEliminationHomotopyEquiv f e he g hg).inv.f p ≫ (snd f).v p (p + -1) rfl =
      (snd g).v p (p + -1) rfl ≫ (biprod.inl : L₁ ⟶ L₁ ⊞ L₂).f (p + -1) := by
  rw [gaussianEliminationHomotopyEquiv_inv]
  exact map_f_snd_v _ _ _ _ _ p

end mappingCocone

end

namespace mappingCocone

variable {A A' B F : CochainComplex C ℤ} (u : A ⟶ A') (e : A ≅ B) (s : F ⟶ B)

/-- The fibre of $`(a, b) \mapsto (u a, e a - s b) : A \boxplus F \longrightarrow A' \boxplus B`,
where $`e : A \cong B`, is homotopy equivalent to the fibre of
$`s \gg e^{-1} \gg u : F \longrightarrow A'`: the second component of the first morphism imposes the
relation $`e a = s b`, which eliminates $`a`. This is the case of
{name}`gaussianEliminationHomotopyEquiv` whose Schur complement is $`s \gg e^{-1} \gg u`. -/
noncomputable def biprodLiftHomotopyEquiv :
    HomotopyEquiv (mappingCocone (biprod.lift (biprod.fst ≫ u) (biprod.fst ≫ e.hom -
      biprod.snd ≫ s))) (mappingCocone (s ≫ e.inv ≫ u)) :=
  gaussianEliminationHomotopyEquiv _ e (by simp) _ (by simp)

/-- The homotopy inverse of {name}`biprodLiftHomotopyEquiv` is a section of it on the nose. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_hom_id :
    (biprodLiftHomotopyEquiv u e s).inv ≫ (biprodLiftHomotopyEquiv u e s).hom = 𝟙 _ :=
  gaussianEliminationHomotopyEquiv_inv_hom_id ..

/-- On the first component, the equivalence {name}`biprodLiftHomotopyEquiv` is the projection
{lean}`A ⊞ F ⟶ F`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_hom_comp_fst :
    (biprodLiftHomotopyEquiv u e s).hom ≫ fst (s ≫ e.inv ≫ u) = fst _ ≫ biprod.snd :=
  gaussianEliminationHomotopyEquiv_hom_comp_fst ..

/-- On the first component, the homotopy inverse of {name}`biprodLiftHomotopyEquiv` is
$`b \mapsto (e^{-1} s b, b) : F \longrightarrow A \boxplus F`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_comp_fst :
    (biprodLiftHomotopyEquiv u e s).inv ≫ fst _ =
      fst (s ≫ e.inv ≫ u) ≫ biprod.lift (s ≫ e.inv) (𝟙 F) := by
  simp [biprodLiftHomotopyEquiv]

/-- On the second component, the equivalence {name}`biprodLiftHomotopyEquiv` is
$`(x, y) \mapsto x - u e^{-1} y : A' \boxplus B \longrightarrow A'`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_hom_f_snd_v (p : ℤ) :
    (biprodLiftHomotopyEquiv u e s).hom.f p ≫ (snd (s ≫ e.inv ≫ u)).v p (p + -1) rfl =
      (snd _).v p (p + -1) rfl ≫ (biprod.desc (𝟙 A') (-(e.inv ≫ u))).f (p + -1) := by
  simp [biprodLiftHomotopyEquiv]

/-- On the second component, the homotopy inverse of {name}`biprodLiftHomotopyEquiv` is the
inclusion {lean}`A' ⟶ A' ⊞ B`. -/
@[reassoc (attr := simp)]
lemma biprodLiftHomotopyEquiv_inv_f_snd_v (p : ℤ) :
    (biprodLiftHomotopyEquiv u e s).inv.f p ≫ (snd _).v p (p + -1) rfl =
      (snd (s ≫ e.inv ≫ u)).v p (p + -1) rfl ≫ (biprod.inl : A' ⟶ A' ⊞ B).f (p + -1) :=
  gaussianEliminationHomotopyEquiv_inv_f_snd_v ..

end mappingCocone

end CochainComplex
