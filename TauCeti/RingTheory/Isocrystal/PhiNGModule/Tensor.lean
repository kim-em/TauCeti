/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import TauCeti.RingTheory.Isocrystal.PhiNGModule
import TauCeti.Algebra.Group.Submonoid.MulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of $`(\varphi, N, G)`-modules and the lax monoidal structure of coinduction

The tensor product of two $`(\varphi, N, G)`-modules $`D` and $`D'` ({name}`TauCeti.PhiNGModule`) is
the $`L`-vector space $`D \otimes_{L} D'` with

* the Frobenius $`\varphi \otimes \varphi'`, again bijective and $`\sigma`-semilinear;
* the monodromy $`N \otimes 1 + 1 \otimes N'`, which again satisfies $`N \varphi = c \varphi N`;
* the diagonal action $`g \cdot (x \otimes y) = (g \cdot x) \otimes (g \cdot y)` of $`G`, which is
  semilinear and commutes with both operators.

The diagonal action lives on the type synonym {name}`TauCeti.SemilinearTensor` $`L`, $`D`, $`D'` of
$`D \otimes_{L} D'`. The tensor product of two morphisms is a morphism, and the symmetry, the
unitors (for the unit module {name}`TauCeti.PhiNGModule.tensorUnit`) and the associator of
$`L`-vector spaces are morphisms. This is the tensor structure of Fontaine's category of
$`(\varphi, N, G_K)`-modules, on the $`D_{\mathrm{pst}}` component of the filtered discrete modules
of Betts and Stix.

Coinduction from a submonoid $`H` of $`G` ({name}`TauCeti.PhiNGModule.coind`) is right adjoint to
restriction, which is compatible with tensor products. Hence coinduction is lax monoidal: the
morphism {forward}`TauCeti.PhiNGModule.coindTensorHom`,
$`\operatorname{coind}(M) \otimes \operatorname{coind}(M') \to \operatorname{coind}(M \otimes M')`,
$`\psi \otimes \chi \mapsto (g \mapsto \psi g \otimes \chi g)`, corresponds under Frobenius
reciprocity to the tensor product of the two evaluations at $`1`, and the morphism
{forward}`TauCeti.PhiNGModule.coindUnitHom`, $`L \to \operatorname{coind}(L)`,
$`a \mapsto (g \mapsto g \cdot a)`, corresponds to the identity. These maps are natural, symmetric,
associative and unital. They are not isomorphisms in general: for $`H` of finite index $`r \ge 2` in
$`G`, $`\operatorname{coind}(L) \otimes \operatorname{coind}(L)` has dimension $`r^2` over $`L`
while $`\operatorname{coind}(L \otimes L)` has dimension $`r`. These dimension counts are not
formalized here.

## Main definitions

* {forward}`TauCeti.PhiNGModule.tensor` $`M` $`M'`: the tensor product of two
  $`(\varphi, N, G)`-modules.
* {forward}`TauCeti.PhiNGModule.coindTensorHom`: the morphism
  $`\operatorname{coind}(M) \otimes \operatorname{coind}(M') \to \operatorname{coind}(M \otimes M')`.
* {forward}`TauCeti.PhiNGModule.coindUnitHom`: the morphism from the unit to the coinduced unit.

## Main results

* {forward}`TauCeti.PhiNGModule.map_mem_homSubmodule_tensor`: the tensor product of two morphisms is
  a morphism.
* {forward}`TauCeti.PhiNGModule.comm_mem_homSubmodule`,
  {forward}`TauCeti.PhiNGModule.lid_mem_homSubmodule`,
  {forward}`TauCeti.PhiNGModule.rid_mem_homSubmodule`,
  {forward}`TauCeti.PhiNGModule.assoc_mem_homSubmodule`: the symmetry, unitors and associator are
  morphisms.
* {forward}`TauCeti.PhiNGModule.coindTensorHom_naturality`,
  {forward}`TauCeti.PhiNGModule.coindTensorHom_comm`,
  {forward}`TauCeti.PhiNGModule.coindTensorHom_assoc`,
  {forward}`TauCeti.PhiNGModule.coindTensorHom_lid`,
  {forward}`TauCeti.PhiNGModule.coindTensorHom_rid`: coinduction is a lax symmetric monoidal
  functor.

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223
  (1994), 321–347, §4.2.
* L. A. Betts and J. Stix, _Galois sections and p-adic period mappings_, Definition 2.7 and
  §2.2.3 (induction is a lax tensor functor right adjoint to restriction).
-/

public section

namespace TauCeti

open SemilinearCoind (evalOne)

namespace PhiNGModule

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L} {c : L} {G : Type*}
  [Monoid G] [MulSemiringAction G L]
  {D D' D'' : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']
  [AddCommGroup D''] [Module L D''] [DistribMulAction G D''] [SMulDistribClass G L D'']

section Tensor

/-- The *tensor product* of two $`(\varphi, N, G)`-modules: $`D \otimes_{L} D'` with the Frobenius
$`\varphi \otimes \varphi'`, the monodromy $`N \otimes 1 + 1 \otimes N'` and the diagonal action of
{lean}`G`. -/
def tensor (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') :
    PhiNGModule σ c G (SemilinearTensor L D D') where
  frobenius := SemilinearTensor.map L M.frobenius M'.frobenius
  frobenius_bijective :=
    haveI : RingHomInvPair (σ : L →+* L) (σ.symm : L →+* L) :=
      RingHomInvPair.of_ringEquiv σ.toRingEquiv
    haveI : RingHomInvPair (σ.symm : L →+* L) (σ : L →+* L) :=
      RingHomInvPair.of_ringEquiv_symm σ.toRingEquiv
    SemilinearTensor.map_bijective L M.frobenius_bijective M'.frobenius_bijective
  monodromy := SemilinearTensor.map L M.monodromy LinearMap.id +
    SemilinearTensor.map L LinearMap.id M'.monodromy
  monodromy_frobenius z := by
    induction z with
    | tmul x y => simp [M.monodromy_frobenius, M'.monodromy_frobenius, smul_add]
    | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]
  smul_frobenius g z := (SemilinearTensor.map_smul L (fun g x ↦ (M.smul_frobenius g x).symm)
    (fun g x ↦ (M'.smul_frobenius g x).symm) g z).symm
  smul_monodromy g z := by
    simp only [LinearMap.add_apply, smul_add]
    rw [SemilinearTensor.map_smul L (fun g x ↦ (M.smul_monodromy g x).symm) (fun _ _ ↦ rfl),
      SemilinearTensor.map_smul L (fun _ _ ↦ rfl) (fun g x ↦ (M'.smul_monodromy g x).symm)]

variable (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') (M'' : PhiNGModule σ c G D'')

@[simp]
theorem tensor_frobenius :
    (M.tensor M').frobenius = SemilinearTensor.map L M.frobenius M'.frobenius :=
  (rfl)

@[simp]
theorem tensor_monodromy :
    (M.tensor M').monodromy = SemilinearTensor.map L M.monodromy LinearMap.id +
      SemilinearTensor.map L LinearMap.id M'.monodromy :=
  (rfl)

/-- Restriction to a submonoid {lean}`H` of {lean}`G` is compatible with tensor products. -/
@[simp]
theorem restrictSubmonoid_tensor {S : Type*} [SetLike S G] [SubmonoidClass S G] (H : S) :
    (M.tensor M').restrictSubmonoid H =
      (M.restrictSubmonoid H).tensor (M'.restrictSubmonoid H) := by
  ext <;> simp

variable [SMulCommClass G F L] [Module F D] [IsScalarTower F L D] [Module F D']
  [IsScalarTower F L D'] [Module F D''] [IsScalarTower F L D'']

omit [Module F D] [IsScalarTower F L D] [Module F D'] [IsScalarTower F L D'] in
/-- The *tensor product of two morphisms* of $`(\varphi, N, G)`-modules is a morphism. -/
theorem map_mem_homSubmodule_tensor {E E' : Type*} [AddCommGroup E] [Module L E]
    [DistribMulAction G E] [SMulDistribClass G L E] [AddCommGroup E'] [Module L E']
    [DistribMulAction G E'] [SMulDistribClass G L E'] [Module F E] [IsScalarTower F L E]
    [Module F E'] [IsScalarTower F L E'] {N : PhiNGModule σ c G E} {N' : PhiNGModule σ c G E'}
    {f : D →ₗ[L] E} {f' : D' →ₗ[L] E'} (hf : f ∈ M.homSubmodule N) (hf' : f' ∈ M'.homSubmodule N') :
    SemilinearTensor.map L f f' ∈ (M.tensor M').homSubmodule (N.tensor N') := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := mem_homSubmodule_iff.1 hf
  obtain ⟨hf₁', hf₂', hf₃'⟩ := mem_homSubmodule_iff.1 hf'
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, SemilinearTensor.map_smul L hf₃ hf₃'⟩
  · induction z with
    | tmul x y => simp [hf₁, hf₁']
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x y => simp [hf₂, hf₂']
    | add z z' hz hz' => simp only [map_add, hz, hz']

omit [Module F D] [IsScalarTower F L D] in
/-- The *symmetry* $`x \otimes y \mapsto y \otimes x` is a morphism of $`(\varphi, N, G)`-modules.
-/
theorem comm_mem_homSubmodule :
    (SemilinearTensor.comm L D D').toLinearMap ∈ (M.tensor M').homSubmodule (M'.tensor M) := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.comm_smul g z⟩
  · induction z with
    | tmul x y => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x y => simp [add_comm]
    | add z z' hz hz' => simp only [map_add, hz, hz']

omit [Module F D'] [IsScalarTower F L D'] [Module F D''] [IsScalarTower F L D''] in
/-- The *associator* $`(x \otimes y) \otimes z \mapsto x \otimes (y \otimes z)` is a morphism of
$`(\varphi, N, G)`-modules. -/
theorem assoc_mem_homSubmodule :
    (SemilinearTensor.assoc L D D' D'').toLinearMap ∈
      ((M.tensor M').tensor M'').homSubmodule (M.tensor (M'.tensor M'')) := by
  refine mem_homSubmodule_iff.2 ⟨fun w ↦ ?_, fun w ↦ ?_, fun g w ↦ SemilinearTensor.assoc_smul g w⟩
  · induction w with
    | tmul u z =>
      induction u with
      | tmul x y => simp
      | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w with
    | tmul u z =>
      induction u with
      | tmul x y => simp [add_assoc]
      | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']
    | add w w' hw hw' => simp only [map_add, hw, hw']

variable (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

/-- The *left unitor* $`a \otimes x \mapsto a \cdot x` is a morphism of $`(\varphi, N, G)`-modules
from the tensor product with the unit module. -/
theorem lid_mem_homSubmodule :
    (SemilinearTensor.lid L D).toLinearMap ∈ ((tensorUnit c hσ).tensor M).homSubmodule M := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.lid_smul g z⟩
  · induction z with
    | tmul a x => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul a x => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The *right unitor* $`x \otimes a \mapsto a \cdot x` is a morphism of $`(\varphi, N, G)`-modules
from the tensor product with the unit module. -/
theorem rid_mem_homSubmodule :
    (SemilinearTensor.rid L D).toLinearMap ∈ (M.tensor (tensorUnit c hσ)).homSubmodule M := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun g z ↦ SemilinearTensor.rid_smul g z⟩
  · induction z with
    | tmul x a => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul x a => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']

end Tensor

section Coind

/-! ### Coinduction is lax monoidal -/

variable {S : Type*} [SetLike S G] [SubmonoidClass S G] {H : S} {W W' W'' : Type*}
  [AddCommGroup W] [Module L W] [DistribMulAction H W] [SMulDistribClass H L W]
  [AddCommGroup W'] [Module L W'] [DistribMulAction H W'] [SMulDistribClass H L W']
  [AddCommGroup W''] [Module L W''] [DistribMulAction H W''] [SMulDistribClass H L W'']
  [SMulCommClass G F L] [Module F W] [IsScalarTower F L W] [Module F W'] [IsScalarTower F L W']
  [Module F W''] [IsScalarTower F L W'']
  (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) (hc : ∀ g : G, g • c = c)
  (M : PhiNGModule σ c H W) (M' : PhiNGModule σ c H W') (M'' : PhiNGModule σ c H W'')

-- The statement typechecks because the two actions of `H` on `coind M ⊗ coind M'`, by
-- restriction of the diagonal action of `G` and diagonally through the restricted actions, agree
-- up to reducible and instance unfolding. This is checked by an `example` after the diagonal
-- action instances in `TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor`.
omit [Module F W'] [IsScalarTower F L W'] in
/-- The tensor product of the two evaluations at $`1` is a morphism from the restriction of
$`\operatorname{coind}(M) \otimes \operatorname{coind}(M')` to {lean}`H` to $`M \otimes M'`:
restriction to {lean}`H` is compatible with tensor products, and evaluation at $`1` is the counit of
coinduction. -/
theorem map_evalOne_mem_homSubmodule :
    SemilinearTensor.map L (evalOne L H W) (evalOne L H W') ∈
      (((M.coind hσ hc).tensor (M'.coind hσ hc)).restrictSubmonoid H).homSubmodule
        (M.tensor M') := by
  refine mem_homSubmodule_iff.2 ⟨fun z ↦ ?_, fun z ↦ ?_, fun h z ↦ ?_⟩
  · induction z with
    | tmul ψ χ => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul ψ χ => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z with
    | tmul ψ χ =>
      simp [setLike_smul_def H h, ← SemilinearCoind.map_mul_left]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

/-- The *lax monoidal structure map* of coinduction, the morphism
$`\operatorname{coind}(M) \otimes \operatorname{coind}(M') \to \operatorname{coind}(M \otimes M')`,
$`\psi \otimes \chi \mapsto (g \mapsto \psi g \otimes \chi g)`
({forward}`TauCeti.PhiNGModule.coindTensorHom_apply_tmul_apply`). Under Frobenius reciprocity it
corresponds to the tensor product of the two evaluations at $`1`. -/
def coindTensorHom :
    ((M.coind hσ hc).tensor (M'.coind hσ hc)).homSubmodule ((M.tensor M').coind hσ hc) :=
  homSubmoduleRestrictEquivCoind hσ hc (M.tensor M') _ ⟨_, map_evalOne_mem_homSubmodule hσ hc M M'⟩

omit [Module F W'] [IsScalarTower F L W'] in
@[simp]
theorem coindTensorHom_apply_tmul_apply (ψ : SemilinearCoind L H W) (χ : SemilinearCoind L H W')
    (g : G) :
    (coindTensorHom hσ hc M M').val
      (SemilinearTensor.tmul L ψ χ) g = SemilinearTensor.tmul L (ψ g) (χ g) := by
  simp [coindTensorHom, SemilinearCoind.monoid_smul_apply]

omit [Module F W] [IsScalarTower F L W] in
/-- The *unit map* of the lax monoidal structure of coinduction, the morphism from the unit module
to the coinduced unit module, $`a \mapsto (g \mapsto g \cdot a)`
({forward}`TauCeti.PhiNGModule.coindUnitHom_apply_apply`). Under Frobenius reciprocity it
corresponds to the identity of the unit module of {lean}`H`. -/
def coindUnitHom :
    (tensorUnit c hσ).homSubmodule ((tensorUnit c fun (h : H) a ↦ hσ h a).coind hσ hc) :=
  homSubmoduleRestrictEquivCoind hσ hc _ (tensorUnit c hσ)
    ⟨LinearMap.id, restrictSubmonoid_tensorUnit hσ H ▸ id_mem_homSubmodule _⟩

omit [Module F W] [IsScalarTower F L W] in
@[simp]
theorem coindUnitHom_apply_apply (a : L) (g : G) :
    (coindUnitHom (H := H) hσ hc).val a g = g • a := by
  simp [coindUnitHom]

variable {M M'} in
omit [Module F W'] [IsScalarTower F L W'] in
/-- *Naturality* of the lax monoidal structure map of coinduction. -/
theorem coindTensorHom_naturality {V V' : Type*} [AddCommGroup V] [Module L V]
    [DistribMulAction H V] [SMulDistribClass H L V] [AddCommGroup V'] [Module L V']
    [DistribMulAction H V'] [SMulDistribClass H L V'] [Module F V] [IsScalarTower F L V]
    [Module F V'] [IsScalarTower F L V'] {N : PhiNGModule σ c H V} {N' : PhiNGModule σ c H V'}
    (f : M.homSubmodule N) (f' : M'.homSubmodule N') :
    (coindTensorHom hσ hc N N').val ∘ₗ
        SemilinearTensor.map L (coindHom hσ hc M N f).val
          (coindHom hσ hc M' N' f').val =
      (coindHom hσ hc (M.tensor M') (N.tensor N')
          ⟨_, map_mem_homSubmodule_tensor M M' f.property f'.property⟩).val ∘ₗ
        (coindTensorHom hσ hc M M').val := by
  ext ψ χ g; simp

/-- The lax monoidal structure map of coinduction is *symmetric*: it commutes with the
symmetries. -/
theorem coindTensorHom_comm :
    (coindTensorHom hσ hc M' M).val ∘ₗ
        (SemilinearTensor.comm L _ _).toLinearMap =
      (coindHom hσ hc (M.tensor M') (M'.tensor M) ⟨_, comm_mem_homSubmodule M M'⟩).val ∘ₗ
        (coindTensorHom hσ hc M M').val := by
  ext ψ χ g; simp

omit [Module F W''] [IsScalarTower F L W''] in
/-- The lax monoidal structure map of coinduction is *associative*: it commutes with the
associators. -/
theorem coindTensorHom_assoc :
    (coindTensorHom hσ hc M (M'.tensor M'')).val ∘ₗ
        SemilinearTensor.map L LinearMap.id
          (coindTensorHom hσ hc M' M'').val ∘ₗ
        (SemilinearTensor.assoc L _ _ _).toLinearMap =
      (coindHom hσ hc ((M.tensor M').tensor M'') (M.tensor (M'.tensor M''))
          ⟨_, assoc_mem_homSubmodule M M' M''⟩).val ∘ₗ
        (coindTensorHom hσ hc (M.tensor M') M'').val ∘ₗ
        SemilinearTensor.map L
          (coindTensorHom hσ hc M M').val
          LinearMap.id := by
  ext u χ : 1
  induction u with
  | tmul ψ φ => ext g; simp
  | add u u' hu hu' => simp only [SemilinearTensor.add_tmul, map_add, hu, hu']

/-- The lax monoidal structure map of coinduction is *left unital*: composed with the unit map
it is the left unitor. -/
theorem coindTensorHom_lid :
    (coindHom hσ hc ((tensorUnit c fun (h : H) a ↦ hσ h a).tensor M) M
          ⟨_, lid_mem_homSubmodule M fun (h : H) a ↦ hσ h a⟩).val ∘ₗ
        (coindTensorHom hσ hc (tensorUnit c fun (h : H) a ↦ hσ h a) M).val ∘ₗ
        SemilinearTensor.map L (coindUnitHom (H := H) hσ hc).val
          LinearMap.id =
      (SemilinearTensor.lid L _).toLinearMap := by
  ext a ψ g; simp

/-- The lax monoidal structure map of coinduction is *right unital*: composed with the unit map
it is the right unitor. -/
theorem coindTensorHom_rid :
    (coindHom hσ hc (M.tensor (tensorUnit c fun (h : H) a ↦ hσ h a)) M
          ⟨_, rid_mem_homSubmodule M fun (h : H) a ↦ hσ h a⟩).val ∘ₗ
        (coindTensorHom hσ hc M (tensorUnit c fun (h : H) a ↦ hσ h a)).val ∘ₗ
        SemilinearTensor.map L LinearMap.id
          (coindUnitHom (H := H) hσ hc).val =
      (SemilinearTensor.rid L _).toLinearMap := by
  ext ψ a g; simp

end Coind

end PhiNGModule

end TauCeti
