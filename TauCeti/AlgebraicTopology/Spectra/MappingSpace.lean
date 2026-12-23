/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.AddBasepoint
public import TauCeti.AlgebraicTopology.Spectra.Free
public import TauCeti.AlgebraicTopology.Spectra.StructureMap
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Closed

import TauCeti.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import scripts.DocRoles

set_option doc.verso true

/-!
# Smashing symmetric spectra with pointed simplicial sets, and mapping spaces

For a symmetric spectrum $`X` and a pointed simplicial set $`K`, the symmetric spectrum $`X \land K`
has levels $`X_n \land K`, with $`\Sigma_n` acting on $`X_n` and the sphere acting through $`X`. Its
right adjoint in the spectrum variable $`Y` is the pointed mapping simplicial set
$`\operatorname{Map}(X, Y)`, whose $`m`-simplices are the spectrum maps
$`X \land \Delta[m]_+ \longrightarrow Y` and whose vertices are the spectrum maps
$`X \longrightarrow Y`. These are the tensors and mapping spaces of the simplicial structure of
symmetric spectra of Hovey, Shipley and Smith; the mapping spaces enter the definition of stable
equivalences through maps into Ω-spectra.

Both are obtained from the native module structure, without reconstructing a sphere action by hand.
Write $`G_0 K` for the free symmetric sequence
{forward_lean (ns := TauCeti.SymmetricSpectrum)}`(SymmetricSequence.free 0).obj K`, which is $`K` in
level zero and the point elsewhere. Then $`X \land K` is the module $`X \otimes G_0 K` given by
{name (full := CategoryTheory.Mod.tensorLeft)}`Mod.tensorLeft`, and $`\operatorname{Map}(X, Y)` is
level zero of the object $`\operatorname{Hom}_S(X, Y)` of $`S`-linear maps of
{name (full := CategoryTheory.Mod.ihom)}`Mod.ihom`. The adjunction is the composite of
$`G_0 \dashv \operatorname{ev}_0` with
{name (full := CategoryTheory.Mod.ihomAdjunction)}`Mod.ihomAdjunction`.

The level formula $`X_n \land K \cong (X \land K)_n` holds for the Day convolution
$`X \otimes G_0 K` of any symmetric sequence $`X`, and is an instance of the wedge formula for Day
convolution: in the wedge over the subsets $`S` of {forward_lean}`Fin n` of
$`X_{\#S} \land (G_0 K)_{\#S^c}`, every summand with {forward_lean}`S ≠ Fin n` is the point.
Together with the coproduct formula for free symmetric sequences, this yields the free
symmetric-sequence comparison $`G_n K \otimes G_0 L \cong G_n (K \land L)` and hence the free
spectrum smash comparisons $`(F_n K) \land L \cong F_n (K \land L)` and
$`F_n S^0 \land L \cong F_n L`. Uniqueness of right adjoints then yields the free mapping-space
identifications $`\operatorname{Map}(F_n K, E) \cong \operatorname{Map}_*(K, E_n)` and
$`\operatorname{Map}(F_n S^0, E) \cong E_n`.

## Main definitions

* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSequence.tensorFreeZeroι X K n`: the
  isomorphism $`X_n \land K \longrightarrow (X \otimes G_0 K)_n`, natural in $`X` and $`K` and
  $`\Sigma_n`-equivariant.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSequence.freeTensorFreeZeroIso n K`: the
  isomorphism $`G_n K \otimes G_0 L \cong G_n (K \land L)`, natural in $`L`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelSmash X`: the functor
  $`K \mapsto X \land K`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.mappingSpace X`: the functor
  $`Y \mapsto \operatorname{Map}(X, Y)`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelSmashMappingSpaceAdjunction X`:
  the adjunction $`X \land - \dashv \operatorname{Map}(X, -)`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelSmashUnitIso X`: the unit
  isomorphism $`X \land S^0 \cong X`.
* {forward (full := TauCeti.SymmetricSpectrum.mappingSpaceSimplexEquiv)}`SymmetricSpectrum.mappingSpaceSimplexEquiv`:
  the $`m`-simplices of $`\operatorname{Map}(X, Y)` are the maps
  $`X \land \Delta[m]_+ \longrightarrow Y`.
* {forward (full := TauCeti.SymmetricSpectrum.unitHomMappingSpaceEquiv)}`SymmetricSpectrum.unitHomMappingSpaceEquiv`:
  the vertices of $`\operatorname{Map}(X, Y)`, the based maps
  $`S^0 \longrightarrow \operatorname{Map}(X, Y)`, are the maps $`X \longrightarrow Y`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelSmashFreeIso n K`: the
  natural isomorphism $`(F_n K) \land L \cong F_n (K \land L)`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelSmashFreeZeroIso n`: the
  natural isomorphism $`F_n S^0 \land L \cong F_n L`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.mappingSpaceFreeIso n K`: the
  natural isomorphism $`\operatorname{Map}(F_n K, E) \cong \operatorname{Map}_*(K, E_n)`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.mappingSpaceFreeZeroIso n`: the
  natural isomorphism $`\operatorname{Map}(F_n S^0, E) \cong E_n`.

These are point-set constructions; deriving them requires the stable model structure.

## References

* M. Hovey, B. Shipley and J. Smith, _Symmetric spectra_, J. Amer. Math. Soc. 13 (2000),
  Sections 1 and 2.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

open scoped DayFunctor

/-! ### Day convolution with a symmetric sequence concentrated in level zero -/

namespace SymmetricSequence

/-- The inclusion $`X_n \land K \longrightarrow (X \otimes G_0 K)_n` of the summand of the identity
shuffle in the wedge formula for the Day convolution of a symmetric sequence {lean}`X` with the free
symmetric sequence $`G_0 K` on {lean}`K` in level zero. It is an isomorphism
({forward}`isIso_tensorFreeZeroι`). -/
noncomputable def tensorFreeZeroι (X : SymmetricSequence.{0}) (K : PointedSSet.{0}) (n : ℕ) :
    X.functor.obj (FiniteBijection.mk n) ⊗ K ⟶
      (X ⊗ (free 0).obj K).functor.obj (FiniteBijection.mk n) :=
  X.functor.obj (FiniteBijection.mk n) ◁ freeι 0 K ≫
    (DayFunctor.η X ((free 0).obj K)).app (FiniteBijection.mk n, FiniteBijection.mk 0) ≫
      (X ⊗ (free 0).obj K).functor.map (ρ_ (FiniteBijection.mk n)).hom

/-- The identity-shuffle inclusion inserts the level-zero generator and the right unitor. -/
lemma tensorFreeZeroι_def (X : SymmetricSequence.{0}) (K : PointedSSet.{0}) (n : ℕ) :
    tensorFreeZeroι X K n = X.functor.obj (FiniteBijection.mk n) ◁ freeι 0 K ≫
      (DayFunctor.η X ((free 0).obj K)).app (FiniteBijection.mk n, FiniteBijection.mk 0) ≫
        (X ⊗ (free 0).obj K).functor.map (ρ_ (FiniteBijection.mk n)).hom := (rfl)

/-- *The level formula* $`X_n \land K \cong (X \otimes G_0 K)_n`: in the wedge formula for
$`(X \otimes G_0 K)_n`, every summand other than $`X_n \land (G_0 K)_0 \cong X_n \land K` is the
point. -/
instance isIso_tensorFreeZeroι (X : SymmetricSequence.{0}) (K : PointedSSet.{0}) (n : ℕ) :
    IsIso (tensorFreeZeroι X K n) := by
  have : IsIso ((DayFunctor.η X ((free 0).obj K)).app
      (FiniteBijection.mk n, FiniteBijection.mk 0) ≫
      (X ⊗ (free 0).obj K).functor.map (ρ_ (FiniteBijection.mk n)).hom) := by
    rw [DayFunctor.η_app_comp_map_eq_tensorHom_comp_shuffleCofan_inj]
    -- The block image of the unitor is all of `Fin n`; every other subset has a nonempty
    -- complement, on which `G₀ K` is the point.
    have hb : FiniteBijection.blockImage (ρ_ (FiniteBijection.mk n)).hom = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff, ← Finset.card_eq_zero,
        FiniteBijection.card_compl_blockImage]
      rfl
    have : IsIso ((DayFunctor.shuffleCofan X ((free 0).obj K) (FiniteBijection.mk n)).inj
        (FiniteBijection.blockImage (ρ_ (FiniteBijection.mk n)).hom)) :=
      Cofan.IsColimit.isIso_inj_of_isInitial (DayFunctor.isColimitShuffleCofan _ _ _) _
        fun S hS ↦ IsInitial.isInitialObj (tensorLeft _) _ (isInitialFreeObj K (by
          rw [hb] at hS
          simpa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] using hS))
    exact IsIso.comp_isIso' inferInstance this
  exact IsIso.comp_isIso' inferInstance this

/-- The level isomorphism $`X_n \land K \longrightarrow (X \otimes G_0 K)_n` is natural in the
symmetric sequence {lean}`X`. -/
@[reassoc (attr := simp)]
lemma tensorFreeZeroι_naturality_left {X Y : SymmetricSequence.{0}} (f : X ⟶ Y)
    (K : PointedSSet.{0}) (n : ℕ) :
    f.natTrans.app (FiniteBijection.mk n) ▷ K ≫ tensorFreeZeroι Y K n =
      tensorFreeZeroι X K n ≫ (f ▷ (free 0).obj K).natTrans.app (FiniteBijection.mk n) := by
  simp only [tensorFreeZeroι, Category.assoc]
  rw [NatTrans.naturality]
  simp only [tensor_obj]
  rw [DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc, whisker_exchange_assoc]

/-- The level isomorphism $`X_n \land K \longrightarrow (X \otimes G_0 K)_n` is natural in the
pointed simplicial set {lean}`K`. -/
@[reassoc (attr := simp)]
lemma tensorFreeZeroι_naturality_right (X : SymmetricSequence.{0}) {K L : PointedSSet.{0}}
    (f : K ⟶ L) (n : ℕ) :
    X.functor.obj (FiniteBijection.mk n) ◁ f ≫ tensorFreeZeroι X L n =
      tensorFreeZeroι X K n ≫ (X ◁ (free 0).map f).natTrans.app (FiniteBijection.mk n) := by
  simp only [tensorFreeZeroι, Category.assoc]
  rw [NatTrans.naturality]
  simp only [tensor_obj]
  rw [DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, ← whiskerLeft_comp_assoc,
    freeι_naturality, whiskerLeft_comp_assoc]

/-- The level isomorphism $`X_n \land K \longrightarrow (X \otimes G_0 K)_n` is
$`\Sigma_n`-equivariant, for the action on $`X_n`. -/
@[reassoc (attr := simp)]
lemma map_whiskerRight_comp_tensorFreeZeroι (X : SymmetricSequence.{0}) (K : PointedSSet.{0})
    {n m : ℕ} (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk m) :
    X.functor.map σ ▷ K ≫ tensorFreeZeroι X K m =
      tensorFreeZeroι X K n ≫ (X ⊗ (free 0).obj K).functor.map σ := by
  simp only [tensorFreeZeroι, Category.assoc]
  have e : X.functor.map σ ▷ ((free 0).obj K).functor.obj (FiniteBijection.mk 0) ≫
      (DayFunctor.η X ((free 0).obj K)).app (FiniteBijection.mk m, FiniteBijection.mk 0) =
      (DayFunctor.η X ((free 0).obj K)).app (FiniteBijection.mk n, FiniteBijection.mk 0) ≫
        (X ⊗ (free 0).obj K).functor.map (σ ▷ FiniteBijection.mk 0) := by
    simpa using (DayFunctor.η X ((free 0).obj K)).naturality
      ((σ, 𝟙 _) : (FiniteBijection.mk n, FiniteBijection.mk 0) ⟶
        (FiniteBijection.mk m, FiniteBijection.mk 0))
  rw [← whisker_exchange_assoc]
  slice_lhs 2 3 => rw [e]
  simp only [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ _ ≫ (X ⊗ (free 0).obj K).functor.map g) (rightUnitor_naturality σ)

/-- In level {lean}`n`, $`X \otimes G_0 S^0 \cong X \otimes 𝟙 \cong X` is the right unitor
$`X_n \land S^0 \cong X_n`. -/
@[reassoc]
lemma tensorFreeZeroι_comp_whiskerLeft_freeZeroUnitIso_hom (X : SymmetricSequence.{0}) (n : ℕ) :
    tensorFreeZeroι X (𝟙_ _) n ≫
      (X ◁ freeZeroUnitIso.hom ≫ (ρ_ X).hom).natTrans.app (FiniteBijection.mk n) =
        (ρ_ _).hom := by
  simp only [tensorFreeZeroι, Category.assoc]
  rw [NatTrans.naturality, DayFunctor.comp_natTrans, NatTrans.comp_app]
  simp only [tensor_obj, Category.assoc]
  rw [DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, ← whiskerLeft_comp_assoc,
    freeι_comp_freeZeroUnitIso_hom]
  have h := DayFunctor.whiskerLeft_ν_comp_η_app_comp_rightUnitor_hom_natTrans_app X
    (FiniteBijection.mk n) =≫ X.functor.map (ρ_ (FiniteBijection.mk n)).hom
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id] at h
  refine h.trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The canonical comparison map $`G_n (K \land L) \longrightarrow G_n K \otimes G_0 L`, adjoint to
the generator inclusion
$`K \land L \longrightarrow (G_n K)_n \land L \cong (G_n K \otimes G_0 L)_n`. -/
private noncomputable def freeTensorFreeZeroHom (n : ℕ) (K L : PointedSSet.{0}) :
    (free n).obj (K ⊗ L) ⟶ (free n).obj K ⊗ (free 0).obj L :=
  ((freeEvaluationAdjunction n).homEquiv _ _).symm
    (freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n)

@[reassoc]
private lemma freeι_comp_freeTensorFreeZeroHom (n : ℕ) (K L : PointedSSet.{0}) :
    freeι n (K ⊗ L) ≫ (freeTensorFreeZeroHom n K L).natTrans.app (FiniteBijection.mk n) =
      freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n :=
  freeι_comp_homEquiv_symm n _

/-- Level {lean}`m` of $`G_n (K \land L)` is isomorphic to $`(G_n K)_m \land L`, since
{lean}`tensorRight L` preserves the defining coproduct. -/
private noncomputable def freeTensorLevelIso (n m : ℕ) (K L : PointedSSet.{0}) :
    ((free n).obj (K ⊗ L)).functor.obj (FiniteBijection.mk m) ≅
      ((free n).obj K).functor.obj (FiniteBijection.mk m) ⊗ L :=
  freeLevelIso n m (K ⊗ L) ≪≫
    (Limits.PreservesCoproduct.iso (tensorRight L)
      (fun _ : FiniteBijection.mk n ⟶ FiniteBijection.mk m ↦ K)).symm ≪≫
    (tensorRight L).mapIso (freeLevelIso n m K).symm

private lemma freeι_comp_map_comp_freeTensorLevelIso_hom (n m : ℕ) (K L : PointedSSet.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk m) :
    freeι n (K ⊗ L) ≫ ((free n).obj (K ⊗ L)).functor.map σ ≫
        (freeTensorLevelIso n m K L).hom =
      (freeι n K ≫ ((free n).obj K).functor.map σ) ▷ L := by
  calc
    freeι n (K ⊗ L) ≫ ((free n).obj (K ⊗ L)).functor.map σ ≫
        (freeTensorLevelIso n m K L).hom
      = (freeι n (K ⊗ L) ≫ ((free n).obj (K ⊗ L)).functor.map σ ≫
          (freeLevelIso n m (K ⊗ L)).hom) ≫
          (Limits.sigmaComparison (tensorRight L) fun _ ↦ K) ≫
          (tensorRight L).map (freeLevelIso n m K).inv := by
        simp only [freeTensorLevelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
          PreservesCoproduct.iso_inv, Category.assoc]
    _ = (Limits.Sigma.ι (fun _ : FiniteBijection.mk n ⟶ FiniteBijection.mk m ↦ K ⊗ L) σ ≫
          (Limits.sigmaComparison (tensorRight L) fun _ ↦ K)) ≫
          (tensorRight L).map (freeLevelIso n m K).inv := by
        rw [freeι_comp_map_comp_freeLevelIso_hom, Category.assoc]
    _ = _ := by
        have hσ := Limits.ι_comp_sigmaComparison (tensorRight L)
          (fun _ : FiniteBijection.mk n ⟶ FiniteBijection.mk m ↦ K) σ
        dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj,
          Functor.flip_obj_map, curriedTensor_map_app] at hσ ⊢
        rw [hσ, ← comp_whiskerRight, ι_comp_freeLevelIso_inv]

private lemma isIso_freeTensorFreeZeroHom_app (n m : ℕ) (K L : PointedSSet.{0}) :
    IsIso ((freeTensorFreeZeroHom n K L).natTrans.app (FiniteBijection.mk m)) := by
  have heq : (freeTensorFreeZeroHom n K L).natTrans.app (FiniteBijection.mk m) =
      (freeTensorLevelIso n m K L).hom ≫ tensorFreeZeroι ((free n).obj K) L m := by
    refine free_level_hom_ext fun σ ↦ ?_
    have hnat := map_whiskerRight_comp_tensorFreeZeroι ((free n).obj K) L σ
    have hstep := freeι_comp_map_comp_freeTensorLevelIso_hom n m K L σ
    rw [(freeTensorFreeZeroHom n K L).natTrans.naturality σ,
      freeι_comp_freeTensorFreeZeroHom_assoc]
    dsimp only [free, Functor.comp_obj] at hnat hstep ⊢
    rw [← hnat, ← comp_whiskerRight_assoc, ← hstep, Category.assoc, Category.assoc]
  rw [heq]
  infer_instance

private lemma isIso_freeTensorFreeZeroHom (n : ℕ) (K L : PointedSSet.{0}) :
    IsIso (freeTensorFreeZeroHom n K L) :=
  (DayFunctor.Hom.isIso_iff_isIso_app (freeTensorFreeZeroHom n K L)).2 fun ⟨m⟩ ↦
    isIso_freeTensorFreeZeroHom_app n m K L

private lemma freeTensorFreeZeroHom_naturality (n : ℕ) (K : PointedSSet.{0})
    {L L' : PointedSSet.{0}} (f : L ⟶ L') :
    (free n).map (K ◁ f) ≫ freeTensorFreeZeroHom n K L' =
      freeTensorFreeZeroHom n K L ≫ (free n).obj K ◁ (free 0).map f := by
  calc
    (free n).map (K ◁ f) ≫ freeTensorFreeZeroHom n K L'
      = ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
            ((free n).obj K ⊗ (free 0).obj L')).symm
          (K ◁ f ≫ (freeι n K ▷ L' ≫ tensorFreeZeroι ((free n).obj K) L' n)) :=
        ((freeEvaluationAdjunction n).homEquiv_naturality_left_symm (K ◁ f) _).symm
    _ = ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
            ((free n).obj K ⊗ (free 0).obj L')).symm
          ((freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n) ≫
            ((free n).obj K ◁ (free 0).map f).natTrans.app (FiniteBijection.mk n)) := by
        have hsq : K ◁ f ≫ freeι n K ▷ L' ≫ tensorFreeZeroι ((free n).obj K) L' n =
            (freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n) ≫
              ((free n).obj K ◁ (free 0).map f).natTrans.app (FiniteBijection.mk n) := by
          rw [whisker_exchange_assoc, tensorFreeZeroι_naturality_right, Category.assoc]
        exact congrArg ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
          ((free n).obj K ⊗ (free 0).obj L')).symm hsq
    _ = freeTensorFreeZeroHom n K L ≫ (free n).obj K ◁ (free 0).map f :=
        (freeEvaluationAdjunction n).homEquiv_naturality_right_symm _
          ((free n).obj K ◁ (free 0).map f)

/-- Smashing a free symmetric sequence $`G_n K` on the right with $`G_0 L` is naturally isomorphic
in $`L` to $`G_n (K \land L)`. -/
noncomputable def freeTensorFreeZeroIso (n : ℕ) (K : PointedSSet.{0}) :
    free 0 ⋙ tensorLeft ((free n).obj K) ≅ tensorLeft K ⋙ free n :=
  (NatIso.ofComponents
    (fun L ↦ have := isIso_freeTensorFreeZeroHom n K L; asIso (freeTensorFreeZeroHom n K L))
    (fun f ↦ freeTensorFreeZeroHom_naturality n K f)).symm

private lemma freeTensorFreeZeroIso_inv_app (n : ℕ) (K L : PointedSSet.{0}) :
    (freeTensorFreeZeroIso n K).inv.app L = freeTensorFreeZeroHom n K L := (rfl)

/-- On the generating level {lean}`n`, {lean}`(freeTensorFreeZeroIso n K).inv.app L` sends the
generator $`K \land L` to {lean}`(freeι n K ▷ L) ≫ tensorFreeZeroι ((free n).obj K) L n`. -/
@[reassoc (attr := simp)]
lemma freeι_comp_freeTensorFreeZeroIso_inv_app (n : ℕ) (K L : PointedSSet.{0}) :
    freeι n (K ⊗ L) ≫ ((freeTensorFreeZeroIso n K).inv.app L).natTrans.app (FiniteBijection.mk n) =
      freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n :=
  freeι_comp_freeTensorFreeZeroHom n K L

/-- The inverse free-tensor comparison {lean}`(freeTensorFreeZeroIso n K).inv.app L` is natural in
the generating pointed simplicial set {lean}`K`. -/
@[reassoc]
lemma freeTensorFreeZeroIso_inv_app_naturality (n : ℕ) {K K' : PointedSSet.{0}}
    (f : K ⟶ K') (L : PointedSSet.{0}) :
    (free n).map (f ▷ L) ≫ (freeTensorFreeZeroIso n K').inv.app L =
      (freeTensorFreeZeroIso n K).inv.app L ≫ (free n).map f ▷ (free 0).obj L := by
  rw [freeTensorFreeZeroIso_inv_app, freeTensorFreeZeroIso_inv_app]
  calc
    (free n).map (f ▷ L) ≫ freeTensorFreeZeroHom n K' L
      = ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
            ((free n).obj K' ⊗ (free 0).obj L)).symm
          (f ▷ L ≫ (freeι n K' ▷ L ≫ tensorFreeZeroι ((free n).obj K') L n)) :=
        ((freeEvaluationAdjunction n).homEquiv_naturality_left_symm (f ▷ L) _).symm
    _ = ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
            ((free n).obj K' ⊗ (free 0).obj L)).symm
          ((freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n) ≫
            ((free n).map f ▷ (free 0).obj L).natTrans.app (FiniteBijection.mk n)) := by
        have hsq : f ▷ L ≫ freeι n K' ▷ L ≫ tensorFreeZeroι ((free n).obj K') L n =
            (freeι n K ▷ L ≫ tensorFreeZeroι ((free n).obj K) L n) ≫
              ((free n).map f ▷ (free 0).obj L).natTrans.app (FiniteBijection.mk n) := by
          rw [← comp_whiskerRight_assoc, freeι_naturality, comp_whiskerRight_assoc,
            Category.assoc, tensorFreeZeroι_naturality_left]
        exact congrArg ((freeEvaluationAdjunction n).homEquiv (K ⊗ L)
          ((free n).obj K' ⊗ (free 0).obj L)).symm hsq
    _ = freeTensorFreeZeroHom n K L ≫ (free n).map f ▷ (free 0).obj L :=
        (freeEvaluationAdjunction n).homEquiv_naturality_right_symm _
          ((free n).map f ▷ (free 0).obj L)

/-- The free-tensor comparison {lean}`(freeTensorFreeZeroIso n K).hom.app L` is natural in the
generating pointed simplicial set {lean}`K`. -/
@[reassoc]
lemma freeTensorFreeZeroIso_hom_app_naturality (n : ℕ) {K K' : PointedSSet.{0}}
    (f : K ⟶ K') (L : PointedSSet.{0}) :
    (free n).map f ▷ (free 0).obj L ≫ (freeTensorFreeZeroIso n K').hom.app L =
      (freeTensorFreeZeroIso n K).hom.app L ≫ (free n).map (f ▷ L) :=
  (CommSq.mk (freeTensorFreeZeroIso_inv_app_naturality n f L) :
    CommSq ((free n).map (f ▷ L)) ((freeTensorFreeZeroIso n K).app L).symm.hom
      ((freeTensorFreeZeroIso n K').app L).symm.hom ((free n).map f ▷ (free 0).obj L)).vert_inv.w

end SymmetricSequence

namespace SymmetricSpectrum

/-- The symmetric spectrum $`X \land K` of a symmetric spectrum {lean}`X` and a pointed simplicial
set $`K`, as a functor of $`K`: the Day convolution $`X \otimes G_0 K` with the free symmetric
sequence on $`K` in level zero, with the sphere acting on {lean}`X`. Its levels are $`X_n \land K`
({name}`SymmetricSequence.tensorFreeZeroι`). -/
-- An abbreviation, so that the levels of `X ∧ K` are those of the Day convolution `X ⊗ G₀ K`
-- without transports.
noncomputable abbrev levelSmash (X : SymmetricSpectrum) : PointedSSet.{0} ⥤ SymmetricSpectrum where
  obj K := (Mod.tensorLeft X).obj ((SymmetricSequence.free 0).obj K)
  map f := (Mod.tensorLeft X).map ((SymmetricSequence.free 0).map f)

/-- The pointed mapping simplicial set $`\operatorname{Map}(X, Y)` of symmetric spectra, as a
functor of $`Y`: level zero of the object $`\operatorname{Hom}_S(X, Y)` of $`S`-linear maps. Its
$`m`-simplices are the spectrum maps $`X \land \Delta[m]_+ \longrightarrow Y`
({forward}`mappingSpaceSimplexEquiv`). -/
-- An abbreviation, so that maps into `Map(X, Y)` are maps into the level of `Hom_S(X, Y)`. It is
-- the composite that `levelSmashMappingSpaceAdjunction` produces: written out with its own `obj`
-- and `map`, the kernel needs far too long to match the two outside the module system, as it must
-- for the equation lemma `levelSmashMappingSpaceAdjunction.eq_1` (which doc-gen4 asks for).
noncomputable abbrev mappingSpace (X : SymmetricSpectrum) :
    SymmetricSpectrum ⥤ PointedSSet.{0} :=
  Mod.ihom X ⋙ (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor ⋙
    (CategoryTheory.evaluation FiniteBijection PointedSSet.{0}).obj (FiniteBijection.mk 0)

/-- Smashing a symmetric spectrum {lean}`X` with pointed simplicial sets is left adjoint to the
mapping space $`\operatorname{Map}(X, -)`: spectrum maps $`X \land K \longrightarrow Y` are based
maps $`K \longrightarrow \operatorname{Map}(X, Y)`. -/
noncomputable def levelSmashMappingSpaceAdjunction (X : SymmetricSpectrum) :
    levelSmash X ⊣ mappingSpace X :=
  (SymmetricSequence.freeEvaluationAdjunction 0).comp (Mod.ihomAdjunction X)

/-- Smashing a fixed symmetric spectrum {lean}`X` with pointed simplicial sets is a left adjoint,
hence preserves colimits of all sizes. -/
instance (X : SymmetricSpectrum) : (levelSmash X).IsLeftAdjoint :=
  (levelSmashMappingSpaceAdjunction X).isLeftAdjoint

/-- Taking the pointed mapping space out of a fixed symmetric spectrum {lean}`X` is a right adjoint,
hence preserves limits of all sizes. -/
instance (X : SymmetricSpectrum) : (mappingSpace X).IsRightAdjoint :=
  (levelSmashMappingSpaceAdjunction X).isRightAdjoint

/-- The adjunction $`X \land - \dashv \operatorname{Map}(X, -)` curries a spectrum map
$`X \land K \longrightarrow Y` into $`\operatorname{Hom}_S(X, Y)` and restricts it to the generator
$`K \longrightarrow (G_0 K)_0`. -/
lemma levelSmashMappingSpaceAdjunction_homEquiv_apply (X : SymmetricSpectrum)
    {K : PointedSSet.{0}} {Y : SymmetricSpectrum} (f : (levelSmash X).obj K ⟶ Y) :
    (levelSmashMappingSpaceAdjunction X).homEquiv K Y f =
      SymmetricSequence.freeι 0 K ≫
        (Mod.ihomHomEquiv X _ Y f).natTrans.app (FiniteBijection.mk 0) := by
  have h := congrFun (congrFun ((SymmetricSequence.freeEvaluationAdjunction 0).comp_homEquiv
    (Mod.ihomAdjunction X)) K) Y
  refine (congrFun (congrArg DFunLike.coe h) f).trans ?_
  rw [Mod.ihomAdjunction_homEquiv]
  refine ((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv_unit K _
    (Mod.ihomHomEquiv X _ Y f)).trans ?_
  rw [SymmetricSequence.freeEvaluationAdjunction_unit_app]
  -- The right adjoint evaluates a map of symmetric sequences at level zero.
  rfl

/-- The inverse of the adjunction $`X \land - \dashv \operatorname{Map}(X, -)` extends a based map
$`K \longrightarrow \operatorname{Map}(X, Y)` to a map of symmetric sequences
$`G_0 K \longrightarrow \operatorname{Hom}_S(X, Y)` and uncurries it. -/
lemma levelSmashMappingSpaceAdjunction_homEquiv_symm_apply (X : SymmetricSpectrum)
    {K : PointedSSet.{0}} {Y : SymmetricSpectrum} (g : K ⟶ (mappingSpace X).obj Y) :
    ((levelSmashMappingSpaceAdjunction X).homEquiv K Y).symm g =
      (Mod.ihomHomEquiv X _ Y).symm
        (((SymmetricSequence.freeEvaluationAdjunction 0).homEquiv K _).symm g) := by
  have h := congrFun (congrFun ((SymmetricSequence.freeEvaluationAdjunction 0).comp_homEquiv
    (Mod.ihomAdjunction X)) K) Y
  rw [Mod.ihomAdjunction_homEquiv] at h
  -- The inverse of a composite of bijections applies the inverses in turn.
  exact congrArg (fun e ↦ e.symm g) h

/-- The {lean}`m`-simplices of the mapping space $`\operatorname{Map}(X, Y)` are the spectrum maps
$`X \land \Delta[m]_+ \longrightarrow Y`. -/
noncomputable def mappingSpaceSimplexEquiv (X Y : SymmetricSpectrum) (m : SimplexCategory) :
    ((mappingSpace X).obj Y).right.obj (Opposite.op m) ≃
      ((levelSmash X).obj (PointedSSet.addBasepoint.obj (SSet.stdSimplex.obj m)) ⟶ Y) :=
  SSet.yonedaEquiv.symm.trans ((PointedSSet.addBasepointHomEquiv _ _).symm.trans
    ((levelSmashMappingSpaceAdjunction X).homEquiv _ _).symm)

/-- An {lean}`m`-simplex of $`\operatorname{Map}(X, Y)` gives the spectrum map
$`X \land \Delta[m]_+ \longrightarrow Y` adjoint to the based map
$`\Delta[m]_+ \longrightarrow \operatorname{Map}(X, Y)` that it classifies. -/
lemma mappingSpaceSimplexEquiv_apply (X Y : SymmetricSpectrum) (m : SimplexCategory)
    (x : ((mappingSpace X).obj Y).right.obj (Opposite.op m)) :
    mappingSpaceSimplexEquiv X Y m x =
      ((levelSmashMappingSpaceAdjunction X).homEquiv _ _).symm
        ((PointedSSet.addBasepointHomEquiv _ _).symm (SSet.yonedaEquiv.symm x)) :=
  (rfl)

/-- A spectrum map $`X \land \Delta[m]_+ \longrightarrow Y` gives the {lean}`m`-simplex of
$`\operatorname{Map}(X, Y)` classifying its adjoint
$`\Delta[m] \longrightarrow \operatorname{Map}(X, Y)`. -/
lemma mappingSpaceSimplexEquiv_symm_apply (X Y : SymmetricSpectrum) (m : SimplexCategory)
    (f : (levelSmash X).obj (PointedSSet.addBasepoint.obj (SSet.stdSimplex.obj m)) ⟶ Y) :
    (mappingSpaceSimplexEquiv X Y m).symm f =
      SSet.yonedaEquiv (PointedSSet.addBasepointHomEquiv _ _
        ((levelSmashMappingSpaceAdjunction X).homEquiv _ _ f)) :=
  (rfl)

/-- The unit isomorphism $`X \land S^0 \cong X`, through $`G_0 S^0 \cong 𝟙` and the right unitor. In
every level it is the right unitor $`X_n \land S^0 \cong X_n`
({forward}`tensorFreeZeroι_comp_levelSmashUnitIso_hom`). -/
noncomputable def levelSmashUnitIso (X : SymmetricSpectrum) : (levelSmash X).obj (𝟙_ _) ≅ X :=
  (Mod.tensorLeft X).mapIso SymmetricSequence.freeZeroUnitIso ≪≫ Mod.tensorLeftUnitIso X

/-- In level {lean}`n`, the unit isomorphism $`X \land S^0 \cong X` is the right unitor
$`X_n \land S^0 \cong X_n`. -/
@[reassoc (attr := simp)]
lemma tensorFreeZeroι_comp_levelSmashUnitIso_hom (X : SymmetricSpectrum) (n : ℕ) :
    SymmetricSequence.tensorFreeZeroι X.X (𝟙_ _) n ≫
      (evaluation n).map (levelSmashUnitIso X).hom = (ρ_ _).hom := by
  have h := SymmetricSequence.tensorFreeZeroι_comp_whiskerLeft_freeZeroUnitIso_hom X.X n
  simp only [levelSmashUnitIso, Iso.trans_hom, Functor.mapIso_hom, Mod.comp_hom',
    Mod.tensorLeftUnitIso_hom_hom]
  exact h

/-- The vertices of the mapping space $`\operatorname{Map}(X, Y)`, the based maps
$`S^0 \longrightarrow \operatorname{Map}(X, Y)`, are the spectrum maps $`X \longrightarrow Y`. -/
noncomputable def unitHomMappingSpaceEquiv (X Y : SymmetricSpectrum) :
    (𝟙_ PointedSSet.{0} ⟶ (mappingSpace X).obj Y) ≃ (X ⟶ Y) :=
  ((levelSmashMappingSpaceAdjunction X).homEquiv _ _).symm.trans
    ((levelSmashUnitIso X).homCongr (Iso.refl Y))

/-- A vertex of $`\operatorname{Map}(X, Y)` gives the spectrum map
$`X \cong X \land S^0 \longrightarrow Y` adjoint to it. -/
lemma unitHomMappingSpaceEquiv_apply (X Y : SymmetricSpectrum)
    (g : 𝟙_ PointedSSet.{0} ⟶ (mappingSpace X).obj Y) :
    unitHomMappingSpaceEquiv X Y g =
      (levelSmashUnitIso X).inv ≫ ((levelSmashMappingSpaceAdjunction X).homEquiv _ _).symm g := by
  simp [unitHomMappingSpaceEquiv]

/-- A spectrum map $`X \longrightarrow Y` gives the vertex of $`\operatorname{Map}(X, Y)` adjoint to
$`X \land S^0 \cong X \longrightarrow Y`. -/
lemma unitHomMappingSpaceEquiv_symm_apply (X Y : SymmetricSpectrum) (f : X ⟶ Y) :
    (unitHomMappingSpaceEquiv X Y).symm f =
      (levelSmashMappingSpaceAdjunction X).homEquiv _ _ ((levelSmashUnitIso X).hom ≫ f) := by
  simp [unitHomMappingSpaceEquiv]

/-! ### Naturality and structure maps of levelwise smash -/

/-- Passing across {name (full := TauCeti.SymmetricSequence.tensorFreeZeroι)}`tensorFreeZeroι` is
natural in the pointed simplicial set under {lean}`levelSmash X`. -/
@[reassoc]
lemma tensorFreeZeroι_comp_evaluation_map_levelSmash_map (X : SymmetricSpectrum)
    {K L : PointedSSet.{0}} (f : K ⟶ L) (n : ℕ) :
    SymmetricSequence.tensorFreeZeroι X.X K n ≫
        (evaluation n).map ((levelSmash X).map f) =
      (evaluation n).obj X ◁ f ≫ SymmetricSequence.tensorFreeZeroι X.X L n :=
  (SymmetricSequence.tensorFreeZeroι_naturality_right X.X f n).symm

/-- Passing across {name (full := TauCeti.SymmetricSequence.tensorFreeZeroι)}`tensorFreeZeroι`
intertwines the structure map of {lean}`X` with the structure map of $`X \land L`. -/
@[reassoc]
lemma tensorFreeZeroι_comp_levelSmash_smashPowStructureMap
    (X : SymmetricSpectrum) (L : PointedSSet.{0}) (n : ℕ) :
    X.smashPowStructureMap n ▷ L ≫
        SymmetricSequence.tensorFreeZeroι X.X L (1 + n) =
      (α_ PointedSSet.circle (X.X.functor.obj (FiniteBijection.mk n)) L).hom ≫
        PointedSSet.circle ◁ SymmetricSequence.tensorFreeZeroι X.X L n ≫
        ((levelSmash X).obj L).smashPowStructureMap n := by
  have hday : (α_ (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1))
          (X.X.functor.obj (FiniteBijection.mk n)) L).hom ≫
        SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1) ◁
          SymmetricSequence.tensorFreeZeroι X.X L n ≫
        ((levelSmash X).obj L).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) =
      X.dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) ▷ L ≫
        SymmetricSequence.tensorFreeZeroι X.X L (1 + n) := by
    simp only [SymmetricSequence.tensorFreeZeroι_def, Mod.dayStructureMap_def,
      Mod.tensorLeft_smul]
    exact
      DayFunctor.associator_hom_whiskerLeft_comp_rightUnitor_comp_whiskerRight_natTrans_app
        SymmetricSequence.sphere X.X ((SymmetricSequence.free 0).obj L)
        (ModObj.smul (M := SymmetricSequence.sphere) (X := X.X))
        (SymmetricSequence.freeι 0 L) (FiniteBijection.mk 1) (FiniteBijection.mk n)
  rw [Mod.smashPowStructureMap_def, Mod.smashPowStructureMap_def, comp_whiskerRight,
    Category.assoc, hday.symm, associator_naturality_left_assoc, whisker_exchange_assoc]

/-! ### Free smash comparisons and mapping spaces out of free spectra -/

/-- Smashing a free symmetric spectrum $`F_n K` on the right with $`L` is naturally isomorphic in
$`L` to $`F_n (K \land L)`. -/
noncomputable def levelSmashFreeIso (n : ℕ) (K : PointedSSet.{0}) :
    levelSmash ((free n).obj K) ≅ MonoidalCategory.tensorLeft K ⋙ free n :=
  Functor.isoWhiskerLeft (SymmetricSequence.free 0)
      (Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere) ((SymmetricSequence.free n).obj K)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerRight (SymmetricSequence.freeTensorFreeZeroIso n K)
      (freeMod SymmetricSequence.sphere) ≪≫
    Functor.associator _ _ _

/-- The underlying symmetric-sequence morphism of {lean}`(levelSmashFreeIso n K).inv.app L`. -/
lemma levelSmashFreeIso_inv_app_hom (n : ℕ) (K L : PointedSSet.{0}) :
    ((levelSmashFreeIso n K).inv.app L).hom =
      SymmetricSequence.sphere ◁ (SymmetricSequence.freeTensorFreeZeroIso n K).inv.app L ≫
        (α_ SymmetricSequence.sphere ((SymmetricSequence.free n).obj K)
          ((SymmetricSequence.free 0).obj L)).inv := by
  simp [levelSmashFreeIso]

/-- On the generating level {lean}`n`, {lean}`(levelSmashFreeIso n K).inv.app L` sends the generator
$`K \land L` into $`(F_n K)_n \land L \cong (F_n K \land L)_n`. -/
@[reassoc (attr := simp)]
lemma freeι_comp_evaluation_map_levelSmashFreeIso_inv_app (n : ℕ) (K L : PointedSSet.{0}) :
    freeι n (K ⊗ L) ≫ (evaluation n).map ((levelSmashFreeIso n K).inv.app L) =
      freeι n K ▷ L ≫ SymmetricSequence.tensorFreeZeroι ((free n).obj K).X L n := by
  have hcomp : ((levelSmashFreeIso n K).inv.app L).hom =
      ((freeMod SymmetricSequence.sphere).map
        ((SymmetricSequence.freeTensorFreeZeroIso n K).inv.app L)).hom ≫
      ((Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere)
        ((SymmetricSequence.free n).obj K)).inv.app ((SymmetricSequence.free 0).obj L)).hom := by
    simp [levelSmashFreeIso]
  dsimp only [evaluation]
  rw [hcomp, freeι_eq, DayFunctor.comp_natTrans, NatTrans.comp_app,
    Category.assoc, Mod.tensorLeftFreeIso_inv_app_hom]
  have hmod : (freeModι SymmetricSequence.sphere ((SymmetricSequence.free n).obj (K ⊗ L))) ≫
      ((freeMod SymmetricSequence.sphere).map
        ((SymmetricSequence.freeTensorFreeZeroIso n K).inv.app L)).hom ≫
      (α_ SymmetricSequence.sphere ((SymmetricSequence.free n).obj K)
        ((SymmetricSequence.free 0).obj L)).inv =
      ((SymmetricSequence.freeTensorFreeZeroIso n K).inv.app L) ≫
        (freeModι SymmetricSequence.sphere ((SymmetricSequence.free n).obj K) ▷
          (SymmetricSequence.free 0).obj L) := by
    rw [← freeModι_naturality_assoc]
    dsimp only [Functor.comp_obj, MonoidalCategory.curriedTensor_obj_obj]
    rw [freeModι_tensor]
  have hmodApp := congrArg (fun g : (SymmetricSequence.free n).obj (K ⊗ L) ⟶ _ ↦
    g.natTrans.app (FiniteBijection.mk n)) hmod
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at hmodApp
  rw [hmodApp, ← Category.assoc, SymmetricSequence.freeι_comp_freeTensorFreeZeroIso_inv_app,
    Category.assoc, ← SymmetricSequence.tensorFreeZeroι_naturality_left, ← comp_whiskerRight_assoc,
    ← freeι_eq]
  -- `((free n).obj K).X` is `SymmetricSequence.sphere ⊗ (SymmetricSequence.free n).obj K`.
  rfl

/-- Smashing $`F_n S^0` with $`L` is naturally isomorphic in $`L` to $`F_n L`. -/
noncomputable def levelSmashFreeZeroIso (n : ℕ) :
    levelSmash ((free n).obj (𝟙_ _)) ≅ free n :=
  levelSmashFreeIso n (𝟙_ _) ≪≫
    Functor.isoWhiskerRight (leftUnitorNatIso PointedSSet.{0}) (free n) ≪≫
    Functor.leftUnitor (free n)

/-- On the generating level {lean}`n`, {lean}`(levelSmashFreeZeroIso n).inv.app L` sends the
generator {lean}`L` through {lean}`(λ_ L).inv` into
$`(F_n S^0)_n \land L \cong (F_n S^0 \land L)_n`. -/
@[reassoc (attr := simp)]
lemma freeι_comp_evaluation_map_levelSmashFreeZeroIso_inv_app (n : ℕ) (L : PointedSSet.{0}) :
    freeι n L ≫ (evaluation n).map ((levelSmashFreeZeroIso n).inv.app L) =
      (λ_ L).inv ≫ freeι n (𝟙_ _) ▷ L ≫
        SymmetricSequence.tensorFreeZeroι ((free n).obj (𝟙_ _)).X L n := by
  have hinv : (levelSmashFreeZeroIso n).inv.app L =
      (free n).map (λ_ L).inv ≫ (levelSmashFreeIso n (𝟙_ _)).inv.app L := by
    simp [levelSmashFreeZeroIso]
  rw [hinv, Functor.map_comp, ← Category.assoc, ← freeι_naturality, Category.assoc,
    freeι_comp_evaluation_map_levelSmashFreeIso_inv_app]

/-- Mapping out of the free symmetric spectrum $`F_n K` into $`E` is naturally isomorphic to the
pointed mapping space $`\operatorname{Map}_*(K, E_n)`. -/
noncomputable def mappingSpaceFreeIso (n : ℕ) (K : PointedSSet.{0}) :
    mappingSpace ((free n).obj K) ≅ evaluation n ⋙ CategoryTheory.ihom K :=
  (levelSmashMappingSpaceAdjunction ((free n).obj K)).rightAdjointUniq
    (((CategoryTheory.ihom.adjunction K).comp (freeEvaluationAdjunction n)).ofNatIsoLeft
      (levelSmashFreeIso n K).symm)

/-- Under {lean}`mappingSpaceFreeIso n K`, the adjunction bijection of
$`f : F_n K \land L \longrightarrow E` takes the level-{lean}`n` component of {lean}`f`, restricts
it along the generator {lean}`freeι n K` and
{name (full := TauCeti.SymmetricSequence.tensorFreeZeroι)}`tensorFreeZeroι`, and curries the
resulting $`K \land L \longrightarrow E_n`. -/
@[reassoc]
lemma homEquiv_comp_mappingSpaceFreeIso_hom_app (n : ℕ) (K L : PointedSSet.{0})
    (E : SymmetricSpectrum) (f : (levelSmash ((free n).obj K)).obj L ⟶ E) :
    (levelSmashMappingSpaceAdjunction ((free n).obj K)).homEquiv L E f ≫
        (mappingSpaceFreeIso n K).hom.app E =
      MonoidalClosed.curry (freeι n K ▷ L ≫
        SymmetricSequence.tensorFreeZeroι ((free n).obj K).X L n ≫ (evaluation n).map f) := by
  let adj2 := ((CategoryTheory.ihom.adjunction K).comp (freeEvaluationAdjunction n)).ofNatIsoLeft
    (levelSmashFreeIso n K).symm
  rw [mappingSpaceFreeIso, Adjunction.homEquiv_comp_rightAdjointUniq_hom_app _ adj2]
  dsimp only [adj2]
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply, Iso.symm_hom]
  dsimp only [MonoidalCategory.curriedTensor_obj_obj]
  rw [Adjunction.homEquiv_unit (freeEvaluationAdjunction n), freeEvaluationAdjunction_unit_app,
    Functor.map_comp, ← Category.assoc, freeι_comp_evaluation_map_levelSmashFreeIso_inv_app,
    MonoidalClosed.homEquiv_apply_eq, Category.assoc]

/-- Uncurrying {lean}`(mappingSpaceFreeIso n K).hom.app E` yields restriction of the counit
evaluation along the generator {lean}`freeι n K` and
{name (full := TauCeti.SymmetricSequence.tensorFreeZeroι)}`tensorFreeZeroι`. -/
@[reassoc]
lemma uncurry_mappingSpaceFreeIso_hom_app (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    MonoidalClosed.uncurry ((mappingSpaceFreeIso n K).hom.app E) =
      freeι n K ▷ (mappingSpace ((free n).obj K)).obj E ≫
        SymmetricSequence.tensorFreeZeroι ((free n).obj K).X
          ((mappingSpace ((free n).obj K)).obj E) n ≫
        (evaluation n).map ((levelSmashMappingSpaceAdjunction ((free n).obj K)).counit.app E) := by
  rw [← Category.id_comp ((mappingSpaceFreeIso n K).hom.app E),
    ← Adjunction.right_triangle_components (levelSmashMappingSpaceAdjunction ((free n).obj K)),
    ← Adjunction.homEquiv_unit, homEquiv_comp_mappingSpaceFreeIso_hom_app,
    MonoidalClosed.uncurry_curry]

/-- Mapping out of $`F_n S^0` into $`E` is naturally isomorphic to level $`E_n`. -/
noncomputable def mappingSpaceFreeZeroIso (n : ℕ) :
    mappingSpace ((free n).obj (𝟙_ _)) ≅ evaluation n :=
  mappingSpaceFreeIso n (𝟙_ _) ≪≫
    Functor.isoWhiskerLeft (evaluation n) MonoidalClosed.unitNatIso.symm

/-- On components, {lean}`(mappingSpaceFreeZeroIso n).hom.app E` factors through
{lean}`mappingSpaceFreeIso n (𝟙_ _)` and the inverse of {name}`MonoidalClosed.unitNatIso`. -/
@[reassoc]
lemma mappingSpaceFreeZeroIso_hom_app (n : ℕ) (E : SymmetricSpectrum) :
    (mappingSpaceFreeZeroIso n).hom.app E =
      (mappingSpaceFreeIso n (𝟙_ _)).hom.app E ≫
        MonoidalClosed.unitNatIso.inv.app ((evaluation n).obj E) := by
  simp [mappingSpaceFreeZeroIso]

/-- Under {lean}`mappingSpaceFreeZeroIso n`, the adjunction bijection
$`F_n S^0 \land L \longrightarrow E` corresponds to restriction along the generator and
{name (full := TauCeti.SymmetricSequence.tensorFreeZeroι)}`tensorFreeZeroι`, precomposed with
{lean}`(λ_ L).inv`. -/
@[reassoc]
lemma homEquiv_comp_mappingSpaceFreeZeroIso_hom_app (n : ℕ) (L : PointedSSet.{0})
    (E : SymmetricSpectrum) (f : (levelSmash ((free n).obj (𝟙_ _))).obj L ⟶ E) :
    (levelSmashMappingSpaceAdjunction ((free n).obj (𝟙_ _))).homEquiv L E f ≫
        (mappingSpaceFreeZeroIso n).hom.app E =
      (λ_ L).inv ≫ freeι n (𝟙_ _) ▷ L ≫
        SymmetricSequence.tensorFreeZeroι ((free n).obj (𝟙_ _)).X L n ≫
        (evaluation n).map f := by
  rw [mappingSpaceFreeZeroIso_hom_app, ← Category.assoc,
    homEquiv_comp_mappingSpaceFreeIso_hom_app]
  simp only [MonoidalClosed.unitNatIso_inv_app, ← Category.assoc (MonoidalClosed.curry _),
    leftUnitor_inv_naturality, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

end SymmetricSpectrum

end TauCeti
