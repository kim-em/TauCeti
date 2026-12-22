/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Algebra.Lie.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius reciprocity for Lie modules

Let $`H` be a Lie subalgebra of a Lie algebra $`L` over a commutative ring $`R`. The module induced
from a Lie module $`W` over $`H` is $`U(L) \otimes_{U(H)} W`, the extension of scalars
{name}`TauCeti.BalancedExtension` of $`W` along the algebra map $`U(H) \to U(L)` induced by the
inclusion $`H \to L`. It is a left $`U(L)`-module, hence a Lie module over $`L`: $`x \in L` acts by
left multiplication, $`[x, u \otimes w] = x u \otimes w`. This file proves its universal property,
*Frobenius reciprocity*: for a Lie module $`M` over $`L`, restricting to $`1 \otimes W` identifies
the homomorphisms of Lie $`L`-modules $`U(L) \otimes_{U(H)} W \to M` with the homomorphisms of Lie
$`H`-modules $`W \to M` ({forward}`LieSubalgebra.balancedExtensionLieHomEquiv`). It holds over every
commutative ring and for every Lie subalgebra.

The $`U(H)`-module structure of $`W` is an argument, required to extend the bracket by the
hypothesis $`\iota(y) \cdot w = [y, w]`, as in
{name}`TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv`; the structure
{name}`TauCeti.UniversalEnvelopingAlgebra.asModule` built from the bracket is one. The Lie module
structure by left multiplication is defined for the extension of scalars along any ring homomorphism
to $`U(L)`; {syntax command}`open scoped TauCeti.BalancedExtension.LieAction` activates it,
together with the action of $`R` ({name}`TauCeti.BalancedExtension.moduleBase`).

## Main definitions

* {forward}`TauCeti.BalancedExtension.LieAction.instLieRingModule`,
  {forward}`TauCeti.BalancedExtension.LieAction.instLieModule`: the scoped Lie module structure, by
  left multiplication, of an extension of scalars along a ring homomorphism to $`U(L)`.
* {forward}`LieSubalgebra.balancedExtensionLieHomEquiv`: Frobenius reciprocity, the $`R`-linear
  equivalence $`\operatorname{Hom}_L(U(L) \otimes_{U(H)} W, M) \simeq \operatorname{Hom}_H(W, M)`.

## Main results

* {forward}`TauCeti.BalancedExtension.LieAction.lieSpan_range_one_tmul_eq_top`: an extension of
  scalars to $`U(L)` is generated as a Lie module by the elements $`1 \otimes p`.
* {forward}`TauCeti.BalancedExtension.LieAction.hom_ext`: a homomorphism of Lie modules out of an
  extension of scalars to $`U(L)` is determined by its values on the elements $`1 \otimes p`.
* {forward}`TauCeti.BalancedExtension.LieAction.hom_ext_tensorProduct`: a homomorphism of Lie
  modules out of the extension of scalars of a tensor product is determined by its values on the
  elements $`1 \otimes (p \otimes q)`.

## References

* J. Dixmier, _Enveloping Algebras_, §5.1.
-/

public section

open TauCeti

open scoped TensorProduct

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

namespace TauCeti.BalancedExtension.LieAction

attribute [scoped instance low] BalancedExtension.moduleBase

variable {A : Type*} [Ring A] (f : A →+* _root_.UniversalEnvelopingAlgebra R L)
  (P : Type*) [AddCommGroup P] [Module A P]

/-- {lean}`L` acts on an extension of scalars $`U(L) \otimes_A P` by left multiplication. -/
noncomputable scoped instance instLieRingModule : LieRingModule L (BalancedExtension f P) :=
  UniversalEnvelopingAlgebra.asLieRingModule R L _

/-- An extension of scalars $`U(L) \otimes_A P` is a Lie module over the ground ring of {lean}`L`.
-/
scoped instance instLieModule : LieModule R L (BalancedExtension f P) :=
  UniversalEnvelopingAlgebra.asLieModule R L _

variable {f P}

/-- The canonical generators of $`U(L)` act on $`U(L) \otimes_A P` by the bracket. -/
theorem ι_smul (x : L) (m : BalancedExtension f P) :
    _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆ :=
  (UniversalEnvelopingAlgebra.asLieRingModule_bracket R L _ x m).symm

/-- $`x \in L` acts on $`U(L) \otimes_A P` by left multiplication:
$`[x, u \otimes p] = x u \otimes p`. -/
@[simp]
theorem lie_tmul (x : L) (u : _root_.UniversalEnvelopingAlgebra R L) (p : P) :
    ⁅x, BalancedExtension.tmul f u p⁆ =
      BalancedExtension.tmul f (_root_.UniversalEnvelopingAlgebra.ι R x * u) p := by
  rw [← ι_smul, BalancedExtension.smul_tmul]

/-- *$`U(L) \otimes_A P` is generated as a Lie module by the elements $`1 \otimes p`.* -/
theorem lieSpan_range_one_tmul_eq_top :
    LieSubmodule.lieSpan R L (Set.range fun p : P ↦ BalancedExtension.tmul f 1 p) = ⊤ := by
  refine (UniversalEnvelopingAlgebra.lieSubmoduleOrderIso (ι_smul (R := R))).injective ?_
  rw [UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan, map_top, eq_top_iff]
  rintro m -
  induction m using BalancedExtension.induction_on with
  | tmul u p =>
    rw [BalancedExtension.tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem _ u (Submodule.subset_span ⟨p, rfl⟩)
  | add m m' hm hm' => exact add_mem hm hm'

/-- *Homomorphisms of Lie modules out of $`U(L) \otimes_A P` are determined by their values on the
elements $`1 \otimes p`.* -/
@[ext high]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M]
    {g h : BalancedExtension f P →ₗ⁅R,L⁆ M}
    (hgh : ∀ p, g (BalancedExtension.tmul f 1 p) = h (BalancedExtension.tmul f 1 p)) : g = h :=
  LieModuleHom.ext_of_lieSpan_eq_top lieSpan_range_one_tmul_eq_top (Set.forall_mem_range.2 hgh)

/-- *Homomorphisms of Lie modules out of $`U(L) \otimes_A (P \otimes Q)` are determined by their
values on the elements $`1 \otimes (p \otimes q)`.* -/
@[ext high + 1]
theorem hom_ext_tensorProduct {P Q M : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] [Module A (P ⊗[R] Q)] [AddCommGroup M] [Module R M] [LieRingModule L M]
    {g h : BalancedExtension f (P ⊗[R] Q) →ₗ⁅R,L⁆ M}
    (hgh : ∀ p q, g (BalancedExtension.tmul f 1 (p ⊗ₜ q)) =
      h (BalancedExtension.tmul f 1 (p ⊗ₜ q))) : g = h :=
  hom_ext fun t ↦ by
    induction t with
    | tmul p q => exact hgh p q
    | add s t hs ht => simp only [BalancedExtension.tmul_add, _root_.map_add, hs, ht]

end TauCeti.BalancedExtension.LieAction

namespace LieSubalgebra

open scoped BalancedExtension.LieAction

variable (H : LieSubalgebra R L)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "UH" => _root_.UniversalEnvelopingAlgebra R H
local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)

variable {W : Type*} [AddCommGroup W] [Module R W] [LieRingModule H W]
  [Module (_root_.UniversalEnvelopingAlgebra R H) W]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) W]
  {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- A homomorphism of Lie {lean}`H`-modules from {lean}`W` to a Lie module {lean}`M` over {lean}`L`
is semilinear over $`U(H) \to U(L)`. -/
private noncomputable def semilinearOfLieModuleHom
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (g : W →ₗ⁅R,H⁆ M) :
    letI := UniversalEnvelopingAlgebra.asModule R L M
    W →ₛₗ[Φ] M :=
  letI := UniversalEnvelopingAlgebra.asModule R L M
  { toFun := g
    map_add' := map_add g
    map_smul' := fun u w ↦ by
      -- `g` is `U(H)`-linear, and `U(H)` acts on `M` through the inclusion `U(H) → U(L)`.
      have h : g (u • w) = UniversalEnvelopingAlgebra.representation R H M u (g w) := by
        let := UniversalEnvelopingAlgebra.asModule R H M
        have := UniversalEnvelopingAlgebra.isScalarTower_asModule R H M
        simpa [UniversalEnvelopingAlgebra.asModule_smul_def] using
          UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul (g : W →ₗ[R] M)
            (fun y w ↦ by rw [hW, UniversalEnvelopingAlgebra.asModule_ι_smul]; simp) u w
      simpa [h, UniversalEnvelopingAlgebra.asModule_smul_def] using
        _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie H.incl
          (LinearMap.id : M →ₗ[R] M) (by simp) u (g w) }

private theorem semilinearOfLieModuleHom_apply
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (g : W →ₗ⁅R,H⁆ M) (w : W) :
    letI := UniversalEnvelopingAlgebra.asModule R L M
    semilinearOfLieModuleHom H hW g w = g w :=
  (rfl)

/-- The homomorphism $`w \mapsto 1 \otimes w` of Lie {lean}`H`-modules from {lean}`W` to the induced
module $`U(L) \otimes_{U(H)} W`. -/
private noncomputable def oneTmulLieModuleHom
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆) :
    W →ₗ⁅R,H⁆ BalancedExtension Φ W where
  toFun w := BalancedExtension.tmul Φ 1 w
  map_add' := BalancedExtension.tmul_add 1
  map_smul' r w := by
    rw [← algebraMap_smul UH r w, BalancedExtension.one_tmul_smul, RingHom.coe_coe,
      AlgHom.commutes, algebraMap_smul, RingHom.id_apply]
  map_lie' {y w} := by
    rw [coe_bracket_of_module, ← hW, BalancedExtension.one_tmul_smul, RingHom.coe_coe,
      UniversalEnvelopingAlgebra.map_ι, coe_incl, BalancedExtension.LieAction.ι_smul]

private theorem oneTmulLieModuleHom_apply
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆) (w : W) :
    oneTmulLieModuleHom H hW w = BalancedExtension.tmul Φ 1 w :=
  (rfl)

/-- The homomorphism $`u \otimes w \mapsto u \cdot g w` of Lie {lean}`L`-modules from the induced
module $`U(L) \otimes_{U(H)} W` to {lean}`M` that extends a homomorphism $`g : W \to M` of Lie
{lean}`H`-modules. -/
private noncomputable def liftLieModuleHom
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (g : W →ₗ⁅R,H⁆ M) : BalancedExtension Φ W →ₗ⁅R,L⁆ M :=
  letI := UniversalEnvelopingAlgebra.asModule R L M
  haveI := UniversalEnvelopingAlgebra.isScalarTower_asModule R L M
  (UniversalEnvelopingAlgebra.lieModuleHomEquiv BalancedExtension.LieAction.ι_smul
    (UniversalEnvelopingAlgebra.asModule_ι_smul R L M)).symm
    (BalancedExtension.lift (semilinearOfLieModuleHom H hW g))

private theorem liftLieModuleHom_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (g : W →ₗ⁅R,H⁆ M) (u : U) (w : W) :
    liftLieModuleHom H hW g (BalancedExtension.tmul Φ u w) =
      UniversalEnvelopingAlgebra.representation R L M u (g w) := by
  let := UniversalEnvelopingAlgebra.asModule R L M
  have := UniversalEnvelopingAlgebra.isScalarTower_asModule R L M
  rw [liftLieModuleHom, UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv_symm,
    BalancedExtension.lift_tmul, semilinearOfLieModuleHom_apply,
    UniversalEnvelopingAlgebra.asModule_smul_def]

/-- *Frobenius reciprocity for Lie modules.* For a Lie module {lean}`W` over a Lie subalgebra
{lean}`H` of {lean}`L` and a Lie module {lean}`M` over {lean}`L`, the homomorphisms $`f` of Lie
{lean}`L`-modules from the induced module $`U(L) \otimes_{U(H)} W` to {lean}`M` are the
homomorphisms $`w \mapsto f (1 \otimes w)` of Lie {lean}`H`-modules from {lean}`W` to {lean}`M`. -/
noncomputable def balancedExtensionLieHomEquiv
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆) :
    (BalancedExtension Φ W →ₗ⁅R,L⁆ M) ≃ₗ[R] (W →ₗ⁅R,H⁆ M) where
  toFun f := (f.restrictLie H).comp (oneTmulLieModuleHom H hW)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun := liftLieModuleHom H hW
  left_inv f := BalancedExtension.LieAction.hom_ext fun w ↦ by
    simp [liftLieModuleHom_tmul, oneTmulLieModuleHom_apply]
  right_inv g := LieModuleHom.ext fun w ↦ by
    simp [liftLieModuleHom_tmul, oneTmulLieModuleHom_apply]

variable {H}

/-- Frobenius reciprocity sends {lean}`f` to $`w \mapsto f (1 \otimes w)`. -/
@[simp]
theorem balancedExtensionLieHomEquiv_apply
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (f : BalancedExtension Φ W →ₗ⁅R,L⁆ M) (w : W) :
    H.balancedExtensionLieHomEquiv hW f w = f (BalancedExtension.tmul Φ 1 w) := by
  simp [balancedExtensionLieHomEquiv, oneTmulLieModuleHom_apply]

/-- The inverse of Frobenius reciprocity sends a homomorphism {lean}`g` of Lie {lean}`H`-modules to
$`u \otimes w \mapsto u \cdot g w`, where $`U(L)` acts on {lean}`M` through
{name}`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
@[simp]
theorem balancedExtensionLieHomEquiv_symm_apply_tmul
    (hW : ∀ (y : H) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (g : W →ₗ⁅R,H⁆ M) (u : U) (w : W) :
    (H.balancedExtensionLieHomEquiv hW).symm g (BalancedExtension.tmul Φ u w) =
      UniversalEnvelopingAlgebra.representation R L M u (g w) := by
  simp [balancedExtensionLieHomEquiv, liftLieModuleHom_tmul]

end LieSubalgebra
