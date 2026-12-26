/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Attachment
import scripts.DocRoles

set_option doc.verso true

/-!
# Attaching a single disc bundle and its Thom-pair homology and cohomology

Let $`E \to B` be a real vector bundle equipped with a fibre gauge
$`\rho : \operatorname{TotalSpace}(F, E) \to \mathbb{R}` ({name}`TauCeti.IsFiberGauge`), with disc
bundle $`D_\rho(E) = \{\rho \le 1\}` and sphere bundle $`S_\rho(E) = \{\rho = 1\}`
({name}`TauCeti.gaugeDiscBundle`, {name}`TauCeti.gaugeSphereBundle`). Examples include the unit
fibre norm ({name}`TauCeti.isFiberGauge_norm`), any rescaling of a fibre gauge by a continuous
positive radius function $`r : B \to \mathbb{R}` on the base
({name}`TauCeti.IsFiberGauge.div_comp_proj`), and square roots of continuous positive-definite
quadratic forms such as Morse–Bott normal Hessians ({name}`TauCeti.isFiberGauge_sqrt`).

If a space $`Z` is obtained from a closed subset $`X` by attaching $`D_{\rho}(E)` along
$`S_{\rho}(E)` through a closed embedding $`f : (D_{\rho}(E), S_{\rho}(E)) \longrightarrow (Z, X)`,
then $`f` induces isomorphisms on relative singular homology and cohomology
({name}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle`,
{name}`TauCeti.isIso_singularCohomologyMap_of_attach_gaugeDiscBundle`). Composing with the
comparison $`(D_{\rho}(E), S_{\rho}(E)) \longrightarrow (E, E_0)`
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`,
{name}`TauCeti.isIso_singularCohomologyMap_gaugeDiscSpherePairMap`) yields the Thom-pair
identifications $`H_n(E, E_0) \cong H_n(Z, X)` and $`H^n(Z, X) \cong H^n(E, E_0)`
({forward}`TauCeti.singularHomologyIsoThomPairOfAttachGaugeDiscBundle`,
{forward}`TauCeti.singularCohomologyIsoThomPairOfAttachGaugeDiscBundle`).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology

universe uF w v u

namespace TauCeti

variable {B : Type w} {F : Type uF} {E : B → Type w} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)
  {Z : Type w} [TopologicalSpace Z] {X : Set Z}
  {f : gaugeDiscSpherePair ρ ⟶ TopPair.ofSubset (X := TopCat.of Z) X}
  (hf : IsClosedEmbedding (TopPair.Hom.fst f)) (hX : IsClosed X)
  (hfX : ∀ v : gaugeDiscBundle ρ,
    TopPair.Hom.fst f v ∈ X → (v : TotalSpace F E) ∈ gaugeSphereBundle ρ)
  (hfcover : X ∪ range (TopPair.Hom.fst f) = univ)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- *Thom-pair homology of a single gauge disc-bundle attachment*: $`H_n(E, E_0) \cong H_n(Z, X)`,
formed from the zig-zag $`(E, E_0) \leftarrow (D_{\rho}(E), S_{\rho}(E)) \to (Z, X)`. -/
def singularHomologyIsoThomPairOfAttachGaugeDiscBundle (R : C) (n : ℕ) :
    (thomPair F E).singularHomology R n ≅
      (TopPair.ofSubset (X := TopCat.of Z) X).singularHomology R n :=
  (@asIso _ _ _ _ (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n)
    (isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n)).symm ≪≫
  @asIso _ _ _ _ (TopPair.singularHomologyMap f R n)
    (isIso_singularHomologyMap_of_attach_gaugeDiscBundle hρ hX R n hf hfX hfcover)

@[reassoc (attr := simp)]
theorem singularHomologyMap_gaugeDiscSpherePairMap_comp_isoThomPair_hom (R : C) (n : ℕ) :
    TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
        (singularHomologyIsoThomPairOfAttachGaugeDiscBundle
          hρ hf hX hfX hfcover R n).hom =
      TopPair.singularHomologyMap f R n := by
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  have := isIso_singularHomologyMap_of_attach_gaugeDiscBundle hρ hX R n hf hfX hfcover
  simp [singularHomologyIsoThomPairOfAttachGaugeDiscBundle]

@[reassoc (attr := simp)]
theorem singularHomologyMap_attach_comp_isoThomPair_inv (R : C) (n : ℕ) :
    TopPair.singularHomologyMap f R n ≫
        (singularHomologyIsoThomPairOfAttachGaugeDiscBundle
          hρ hf hX hfX hfcover R n).inv =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n := by
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  have := isIso_singularHomologyMap_of_attach_gaugeDiscBundle hρ hX R n hf hfX hfcover
  simp [singularHomologyIsoThomPairOfAttachGaugeDiscBundle]

/-- *Thom-pair cohomology of a single gauge disc-bundle attachment*: $`H^n(Z, X) \cong H^n(E, E_0)`,
formed from the zig-zag $`(E, E_0) \leftarrow (D_{\rho}(E), S_{\rho}(E)) \to (Z, X)`. -/
def singularCohomologyIsoThomPairOfAttachGaugeDiscBundle
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of Z) X).singularCohomology R k M n ≅
      (thomPair F E).singularCohomology R k M n :=
  @asIso _ _ _ _ (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n)
    (isIso_singularCohomologyMap_of_attach_gaugeDiscBundle hρ hX R n k M hf hfX hfcover) ≪≫
  (@asIso _ _ _ _ (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (gaugeDiscSpherePairMap hρ) n)
    (isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R k M n)).symm

@[reassoc (attr := simp)]
theorem singularCohomologyIsoThomPairOfAttachGaugeDiscBundle_hom_comp
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (singularCohomologyIsoThomPairOfAttachGaugeDiscBundle
        hρ hf hX hfX hfcover R k M n).hom ≫
      TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) n =
      TopPair.singularCohomologyMap f n := by
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R k M n
  have := isIso_singularCohomologyMap_of_attach_gaugeDiscBundle hρ hX R n k M hf hfX hfcover
  simp [singularCohomologyIsoThomPairOfAttachGaugeDiscBundle]

@[reassoc (attr := simp)]
theorem singularCohomologyIsoThomPairOfAttachGaugeDiscBundle_inv_comp
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (singularCohomologyIsoThomPairOfAttachGaugeDiscBundle
        hρ hf hX hfX hfcover R k M n).inv ≫
      TopPair.singularCohomologyMap f n =
      TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) n := by
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R k M n
  have := isIso_singularCohomologyMap_of_attach_gaugeDiscBundle hρ hX R n k M hf hfX hfcover
  simp [singularCohomologyIsoThomPairOfAttachGaugeDiscBundle]

end TauCeti
