/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.CartanEilenbergResolution
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.Algebra.Homology.TotalComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Künneth bicomplex

Let $`K` and $`L` be chain complexes of modules over a commutative ring $`R`, indexed by
$`\mathbb{N}`, and let $`Q` be the Cartan–Eilenberg resolution of $`L`
({name}`ChainComplex.cartanEilenbergResolution`). Tensoring each complex $`Q_p` (the row $`p` in
{name}`ChainComplex.cartanEilenbergResolution`) with $`K` gives the first-quadrant bicomplex
{forward}`HomologicalComplex.kunnethBicomplex` of $`K` and $`L` whose column $`p` is
$`K \otimes Q_p`, and whose row $`n` is $`p \mapsto (K \otimes Q_p)_n`. The augmentation
$`Q_0 \longrightarrow L` induces an augmentation of its total complex to $`K \otimes L`
({forward}`HomologicalComplex.kunnethBicomplexAugmentation`). A chain map
$`f : K \longrightarrow K'` induces a morphism of Künneth bicomplexes
{forward}`HomologicalComplex.kunnethBicomplexMapLeft` of $`f` and $`L`, $`f \triangleright Q_p` on
column $`p`, compatible with the augmentations
({forward}`HomologicalComplex.total_map_kunnethBicomplexMapLeft_kunnethBicomplexAugmentation`). A
chain map $`g : L_1 \longrightarrow L_2` induces a morphism of Künneth bicomplexes
{forward}`HomologicalComplex.kunnethBicomplexMapRight` of $`K` and $`g`, $`K \triangleleft Q(g)_p`
on column $`p` for the lift $`Q(g)`, that is
{forward_lean}`ChainComplex.cartanEilenbergResolutionMap g` of $`g` to the Cartan–Eilenberg
resolutions, which depends on choices; it is compatible with the augmentations
({forward}`HomologicalComplex.total_map_kunnethBicomplexMapRight_kunnethBicomplexAugmentation`).
More generally, any morphism $`\psi` of the Cartan–Eilenberg resolutions induces a morphism of
Künneth bicomplexes {forward_lean}`HomologicalComplex.kunnethBicomplexMapRightOfLift K ψ`,
functorially in $`\psi`.

When every term of $`K` is flat, this augmentation is a quasi-isomorphism
({forward}`HomologicalComplex.quasiIso_kunnethBicomplexAugmentation`). Indeed, the row $`n` of the
bicomplex, augmented by $`(K \otimes L)_n`, is spliced from the degree $`n` parts of the sequences
$`0 \longrightarrow K \otimes \operatorname{kernels}(p + 1) \longrightarrow K \otimes Q_p \longrightarrow K \otimes \operatorname{kernels}(p) \longrightarrow 0`,
which are short exact because tensoring with a flat module is exact
({name}`HomologicalComplex.shortExact_tensorLeftShortComplex_of_preservesFiniteLimits`). Exact
augmented rows make the augmentation of the total complex a quasi-isomorphism
({name}`HomologicalComplex₂.quasiIso_totalAugmentation_of_rows`).

This bicomplex is the source of the Künneth spectral sequence. When every term of $`K` is flat, the
spectral sequence of its column filtration therefore converges to the homology of $`K \otimes L`.
Since the complexes $`Q_p` have projective terms and projective homology, the Künneth formula for
the columns $`K \otimes Q_p` identifies the page after the first (E² in Weibel's numbering,
$`\operatorname{page}(3)` in the numbering of
{name (scope := "TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Basic")}`HomologicalComplex₂.columnFiltrationSpectralSequence`)
with $`\operatorname{Tor}`; see
{module -checked}`TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.SpectralSequence`.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Section 5.7 and Theorem 5.6.4.
* H. Cartan, S. Eilenberg, _Homological Algebra_, Princeton University Press, 1956,
  Chapter XVII, §5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChainComplex cartanEilenbergResolution

universe u

variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

namespace ChainComplex.cartanEilenbergResolution

/-- Tensoring with a complex of flat modules keeps the sequences
$`0 \longrightarrow \operatorname{kernels}(p + 1) \longrightarrow Q_p \longrightarrow \operatorname{kernels}(p) \longrightarrow 0`
of the Cartan–Eilenberg resolution short exact. -/
lemma shortExact_whiskerLeft_row [∀ p, Module.Flat R (K.X p)] (p : ℕ) :
    (HomologicalComplex.tensorLeftShortComplex K
      (ShortComplex.mk _ _ (rowι_rowπ L p))).ShortExact :=
  HomologicalComplex.shortExact_tensorLeftShortComplex_of_preservesFiniteLimits K
    (shortExact_row L p)

end ChainComplex.cartanEilenbergResolution

namespace HomologicalComplex

-- The body is exposed so that the statements of `kunnethBicomplex_d` and of the lemmas below,
-- whose types mention `K ⊗ Q.X p` where the bicomplex has `(kunnethBicomplex K L).X p`, elaborate.
/-- *The Künneth bicomplex.* Its column $`p` is $`K \otimes Q_p`, where $`Q` is the Cartan–Eilenberg
resolution of {lean}`L`, and its horizontal differentials are induced by those of $`Q`: it is $`Q`
with {lean}`tensorLeft K` applied to every complex $`Q_p`. -/
@[expose]
def kunnethBicomplex : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) :=
  ((tensorLeft K).mapHomologicalComplex _).obj (cartanEilenbergResolution L)

/-- The column {lean}`p` of the Künneth bicomplex is $`K \otimes Q_p`. -/
@[simp]
lemma kunnethBicomplex_X (p : ℕ) :
    (kunnethBicomplex K L).X p = K ⊗ (cartanEilenbergResolution L).X p := (rfl)

-- Not `@[simp]`: together with the simp lemma `ChainComplex.cartanEilenbergResolution.d_succ` it
-- would rewrite the left-hand side of the simp lemma `kunnethBicomplex_d_comp_ε`.
/-- The horizontal differential of the Künneth bicomplex is {lean}`K` whiskered with that of $`Q`.
-/
lemma kunnethBicomplex_d (p p' : ℕ) :
    (kunnethBicomplex K L).d p p' = K ◁ (cartanEilenbergResolution L).d p p' := (rfl)

/-- The augmentation of the column $`0` of the Künneth bicomplex to $`K \otimes L`. -/
def kunnethBicomplexε : (kunnethBicomplex K L).X 0 ⟶ K ⊗ L :=
  K ◁ cartanEilenbergResolutionπ L

/-- The augmentation {lean}`kunnethBicomplexε K L` is {lean}`K` whiskered with the augmentation
$`Q_0 \longrightarrow L`. -/
lemma kunnethBicomplexε_def : kunnethBicomplexε K L = K ◁ cartanEilenbergResolutionπ L := (rfl)

@[reassoc (attr := simp)]
lemma kunnethBicomplex_d_comp_ε : (kunnethBicomplex K L).d 1 0 ≫ kunnethBicomplexε K L = 0 := by
  -- `(kunnethBicomplex K L).X 0` is `K ⊗ Q.X 0` only by definition, so the two whiskerings
  -- compose syntactically only after this `change`; rewriting with `kunnethBicomplex_d` and
  -- `kunnethBicomplexε_def` would leave a composite that `rw` cannot match
  change K ◁ _ ≫ K ◁ _ = 0
  rw [← MonoidalCategory.whiskerLeft_comp, cartanEilenbergResolution.d_comp_π, whiskerLeft_zero]

/-- The augmentation of the total complex of the Künneth bicomplex to $`K \otimes L`. -/
def kunnethBicomplexAugmentation :
    (kunnethBicomplex K L).total (ComplexShape.down ℕ) ⟶ K ⊗ L :=
  HomologicalComplex₂.totalAugmentation _ (kunnethBicomplexε K L)
    (kunnethBicomplex_d_comp_ε K L)

/-- The augmentation of the total complex is induced by {lean}`kunnethBicomplexε K L`. -/
lemma kunnethBicomplexAugmentation_def :
    kunnethBicomplexAugmentation K L = HomologicalComplex₂.totalAugmentation _
      (kunnethBicomplexε K L) (kunnethBicomplex_d_comp_ε K L) := (rfl)

section MapLeft

variable {K₁ K₂ K₃ : ChainComplex (ModuleCat.{u} R) ℕ} (f : K₁ ⟶ K₂) (f' : K₂ ⟶ K₃)
  (M : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The morphism of Künneth bicomplexes induced by a chain map $`f : K_1 \longrightarrow K_2`: on
column $`p` it is $`f \triangleright Q_p`, for the Cartan–Eilenberg resolution $`Q` of {lean}`M`. It
is the natural transformation {lean}`tensorLeft K₁ ⟶ tensorLeft K₂` induced by {lean}`f`, applied to
the complexes of $`Q`. -/
def kunnethBicomplexMapLeft : kunnethBicomplex K₁ M ⟶ kunnethBicomplex K₂ M :=
  (NatTrans.mapHomologicalComplex ((curriedTensor _).map f) _).app
    (ChainComplex.cartanEilenbergResolution M)

/-- The morphism {lean}`HomologicalComplex.kunnethBicomplexMapLeft f M` is $`f \triangleright Q_p`
on column {lean}`p`. -/
@[simp]
lemma kunnethBicomplexMapLeft_f (p : ℕ) :
    (kunnethBicomplexMapLeft f M).f p = f ▷ (ChainComplex.cartanEilenbergResolution M).X p :=
  (rfl)

@[simp]
lemma kunnethBicomplexMapLeft_id : kunnethBicomplexMapLeft (𝟙 K₁) M = 𝟙 _ := by
  rw [kunnethBicomplexMapLeft, CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id,
    NatTrans.id_app]
  -- `(tensorLeft K₁).mapHomologicalComplex _` applied to `Q` is `kunnethBicomplex K₁ M` by
  -- definition
  rfl

@[simp]
lemma kunnethBicomplexMapLeft_comp :
    kunnethBicomplexMapLeft (f ≫ f') M =
      kunnethBicomplexMapLeft f M ≫ kunnethBicomplexMapLeft f' M := by
  rw [kunnethBicomplexMapLeft, CategoryTheory.Functor.map_comp,
    NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]
  -- the composite is that of the morphisms of Künneth bicomplexes, which are morphisms out of
  -- `kunnethBicomplex K₁ M` only by definition
  rfl

/-- The morphism of Künneth bicomplexes induced by {lean}`f` is compatible with the augmentations of
the total complexes to $`K_1 \otimes M` and $`K_2 \otimes M`. -/
@[reassoc]
lemma total_map_kunnethBicomplexMapLeft_kunnethBicomplexAugmentation :
    HomologicalComplex₂.total.map (kunnethBicomplexMapLeft f M) (ComplexShape.down ℕ) ≫
        kunnethBicomplexAugmentation K₂ M =
      kunnethBicomplexAugmentation K₁ M ≫ f ▷ M := by
  have e : (kunnethBicomplexMapLeft f M).f 0 ≫ kunnethBicomplexε K₂ M =
      kunnethBicomplexε K₁ M ≫ f ▷ M := by
    rw [kunnethBicomplexε_def, kunnethBicomplexε_def, kunnethBicomplexMapLeft_f]
    -- the column `0` of the Künneth bicomplex is `K₁ ⊗ Q.X 0` only by definition
    change f ▷ _ ≫ K₂ ◁ _ = K₁ ◁ _ ≫ f ▷ _
    exact (whisker_exchange _ _).symm
  rw [kunnethBicomplexAugmentation_def, kunnethBicomplexAugmentation_def,
    HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp]
  simp only [e]

end MapLeft

section MapRight

variable {L₁ L₂ : ChainComplex (ModuleCat.{u} R) ℕ} (g : L₁ ⟶ L₂)

/-- A morphism of Künneth bicomplexes over a chain map $`g : L_1 \longrightarrow L_2`: on column
$`p` it is $`K \triangleleft Q(g)_p` for the lift $`Q(g)`, that is
{forward_lean}`ChainComplex.cartanEilenbergResolutionMap g` of {lean}`g` to the Cartan–Eilenberg
resolutions. It depends on the choice of that lift. -/
def kunnethBicomplexMapRight : kunnethBicomplex K L₁ ⟶ kunnethBicomplex K L₂ :=
  ((tensorLeft K).mapHomologicalComplex _).map (ChainComplex.cartanEilenbergResolutionMap g)

/-- The morphism {lean}`HomologicalComplex.kunnethBicomplexMapRight K g` is
$`K \triangleleft Q(g)_p` on column {lean}`p`. -/
@[simp]
lemma kunnethBicomplexMapRight_f (p : ℕ) :
    (kunnethBicomplexMapRight K g).f p = K ◁ (ChainComplex.cartanEilenbergResolutionMap g).f p :=
  (rfl)

/-- The morphism of Künneth bicomplexes over {lean}`g` is compatible with the augmentations of the
total complexes to $`K \otimes L_1` and $`K \otimes L_2`. -/
@[reassoc]
lemma total_map_kunnethBicomplexMapRight_kunnethBicomplexAugmentation :
    HomologicalComplex₂.total.map (kunnethBicomplexMapRight K g) (ComplexShape.down ℕ) ≫
        kunnethBicomplexAugmentation K L₂ =
      kunnethBicomplexAugmentation K L₁ ≫ K ◁ g := by
  have e : (kunnethBicomplexMapRight K g).f 0 ≫ kunnethBicomplexε K L₂ =
      kunnethBicomplexε K L₁ ≫ K ◁ g := by
    rw [kunnethBicomplexε_def, kunnethBicomplexε_def, kunnethBicomplexMapRight_f]
    -- the column `0` of the Künneth bicomplex is `K ⊗ Q.X 0` only by definition
    change K ◁ _ ≫ K ◁ _ = K ◁ _ ≫ K ◁ _
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ChainComplex.cartanEilenbergResolutionMap_π]
  rw [kunnethBicomplexAugmentation_def, kunnethBicomplexAugmentation_def,
    HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp]
  simp only [e]

end MapRight

section MapRightOfLift

variable {L₁ L₂ L₃ : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The morphism of Künneth bicomplexes induced by a morphism {lean}`ψ` of the Cartan–Eilenberg
resolutions of {lean}`L₁` and {lean}`L₂`: on column $`p` it is $`K \triangleleft \psi_p`. For the
lift of a chain map $`g` given by {name}`ChainComplex.cartanEilenbergResolutionMap`, it is
{forward}`HomologicalComplex.kunnethBicomplexMapRight` of $`K` and $`g`
({forward}`HomologicalComplex.kunnethBicomplexMapRight_eq`). -/
def kunnethBicomplexMapRightOfLift
    (ψ : cartanEilenbergResolution L₁ ⟶ cartanEilenbergResolution L₂) :
    kunnethBicomplex K L₁ ⟶ kunnethBicomplex K L₂ :=
  ((tensorLeft K).mapHomologicalComplex _).map ψ

/-- The morphism {lean}`HomologicalComplex.kunnethBicomplexMapRightOfLift K ψ` is {lean}`K ◁ ψ.f p`
on column {lean}`p`. -/
@[simp]
lemma kunnethBicomplexMapRightOfLift_f
    (ψ : cartanEilenbergResolution L₁ ⟶ cartanEilenbergResolution L₂) (p : ℕ) :
    (kunnethBicomplexMapRightOfLift K ψ).f p = K ◁ ψ.f p :=
  (rfl)

/-- The identity of the Cartan–Eilenberg resolution induces the identity of the Künneth
bicomplex. -/
@[simp]
lemma kunnethBicomplexMapRightOfLift_id :
    kunnethBicomplexMapRightOfLift K (𝟙 (cartanEilenbergResolution L₁)) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

/-- {name}`HomologicalComplex.kunnethBicomplexMapRightOfLift` is compatible with composition. -/
@[simp]
lemma kunnethBicomplexMapRightOfLift_comp
    (ψ : cartanEilenbergResolution L₁ ⟶ cartanEilenbergResolution L₂)
    (ψ' : cartanEilenbergResolution L₂ ⟶ cartanEilenbergResolution L₃) :
    kunnethBicomplexMapRightOfLift K (ψ ≫ ψ') =
      kunnethBicomplexMapRightOfLift K ψ ≫ kunnethBicomplexMapRightOfLift K ψ' :=
  CategoryTheory.Functor.map_comp _ _ _

/-- The morphism of Künneth bicomplexes over a chain map {lean}`g` is the one induced by the lift
{lean}`ChainComplex.cartanEilenbergResolutionMap g` of {lean}`g` to the Cartan–Eilenberg
resolutions. -/
lemma kunnethBicomplexMapRight_eq (g : L₁ ⟶ L₂) :
    kunnethBicomplexMapRight K g =
      kunnethBicomplexMapRightOfLift K (ChainComplex.cartanEilenbergResolutionMap g) :=
  (rfl)

end MapRightOfLift

/-- In degree {lean}`n`, the map $`K \otimes Q_0 \longrightarrow K \otimes L` vanishes on the image
of the differential of the row {lean}`n` of the Künneth bicomplex. -/
lemma kunnethBicomplex_row_d_comp_whiskerLeft_rowπ_f (n : ℕ) :
    (((HomologicalComplex.eval _ _ n).mapHomologicalComplex _).obj (kunnethBicomplex K L)).d 1 0 ≫
      (K ◁ rowπ L 0).f n = 0 := by
  have := congr_hom (kunnethBicomplex_d_comp_ε K L) n
  rw [comp_f, zero_f, kunnethBicomplexε_def, cartanEilenbergResolutionπ_eq] at this
  -- the row differential is by definition the degree `n` component of the bicomplex differential
  exact this

variable [∀ p, Module.Flat R (K.X p)]

/-- The row {lean}`n` of the Künneth bicomplex is spliced from the degree {lean}`n` parts of the
short exact sequences {name}`ChainComplex.cartanEilenbergResolution.shortExact_whiskerLeft_row`, so
its augmentation to {lean}`(K ⊗ L).X n` is a quasi-isomorphism. -/
lemma quasiIso_kunnethBicomplex_row (n : ℕ) :
    QuasiIso ((ChainComplex.toSingle₀Equiv
      (((HomologicalComplex.eval _ _ n).mapHomologicalComplex _).obj (kunnethBicomplex K L))
      ((K ⊗ L).X n)).symm ⟨(kunnethBicomplexε K L).f n,
        HomologicalComplex₂.row_d_comp_f_eq_zero _ _ (kunnethBicomplex_d_comp_ε K L) n⟩) := by
  simp only [kunnethBicomplexε_def, cartanEilenbergResolutionπ_eq]
  let X := ((HomologicalComplex.eval _ _ n).mapHomologicalComplex _).obj (kunnethBicomplex K L)
  let S (p : ℕ) :=
    HomologicalComplex.tensorLeftShortComplex K (ShortComplex.mk _ _ (rowι_rowπ L p))
  let ι (p : ℕ) : (K ⊗ kernels L (p + 1)).X n ⟶ X.X p := (S p).f.f n
  let ε (p : ℕ) : X.X p ⟶ (K ⊗ kernels L p).X n := (S p).g.f n
  have w (p : ℕ) : ι p ≫ ε p = 0 := by
    have := congr_hom (S p).zero n
    rw [comp_f, zero_f] at this
    exact this
  -- the short complex `ι p, ε p` is by definition the degree `n` part of
  -- `shortExact_whiskerLeft_row K L p`
  have hS (p : ℕ) : (ShortComplex.mk _ _ (w p)).ShortExact :=
    (shortExact_iff_degreewise_shortExact _).1 (shortExact_whiskerLeft_row K L p) n
  have hd (p : ℕ) : X.d (p + 1) p = ε (p + 1) ≫ ι p := by
    dsimp only [X, ι, ε, S]
    rw [Functor.mapHomologicalComplex_obj_d, eval_map, kunnethBicomplex_d, d_succ,
      MonoidalCategory.whiskerLeft_comp, comp_f]
    -- the two sides differ only in how the middle object `X.X p` is written
    rfl
  exact ChainComplex.quasiIso_toSingle₀Equiv_symm_of_shortExact ι ε w hS hd

/-- *The Künneth bicomplex computes $`K \otimes L`.* If every term of {lean}`K` is flat, the
augmentation of the total complex of the Künneth bicomplex to $`K \otimes L` is a quasi-isomorphism.
-/
theorem quasiIso_kunnethBicomplexAugmentation : QuasiIso (kunnethBicomplexAugmentation K L) := by
  rw [kunnethBicomplexAugmentation_def]
  exact HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _
    (quasiIso_kunnethBicomplex_row K L)

end HomologicalComplex
