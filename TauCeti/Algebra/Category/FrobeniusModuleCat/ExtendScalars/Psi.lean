/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Psi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The operator $`\psi` of a base change

Let $`f`, a ring homomorphism from $`S` to $`S'`, intertwine endomorphisms $`\sigma` of $`S` and
$`\sigma'` of $`S'`, and let $`r` and $`r'` be scalar $`\psi` operators on $`S` and $`S'` (additive
maps with $`r(\sigma(a) \cdot s) = a \cdot r(s)`, and likewise for $`r'`) compatible with $`f`, in
the sense that $`r'(f(s)) = f(r(s))`. For a linearized Frobenius module $`M` over $`(S, \sigma)`,
the operator $`\psi` of the base change $`S' \otimes_{S,f} M` along $`r'` then extends the operator
$`\psi` of $`M` along $`r`:

$`\psi (1 \otimes m) = 1 \otimes \psi m`.

Since $`\psi (\sigma' t \cdot x) = t \cdot \psi x`, this determines $`\psi` on the
$`\sigma' (S')`-span of the elements $`1 \otimes m`, but not on all of $`S' \otimes_{S,f} M`. The
compatibility of $`r` and $`r'` cannot be dropped: for the unit module $`S`, whose base change is
the unit module $`S'` and whose $`\psi` is $`r`, the conclusion is exactly this compatibility.

## Main results

* {forward}`TauCeti.FrobeniusModuleCat.extendScalars_psi_one_tmul`:
  $`\psi (1 \otimes m) = 1 \otimes \psi m`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
-/

public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S S' : Type u} [CommRing S] [CommRing S'] {σ : S →+* S} {σ' : S' →+* S'}
  (f : S →+* S') (h : f.comp σ = σ'.comp f)
  {r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S}
  {r' : (ModuleCat.restrictScalars σ').obj (ModuleCat.of S' S') →ₗ[S'] S'}

/-- *$`\psi` commutes with base change.* If the scalar $`\psi` operators satisfy
$`r'(f(s)) = f(r(s))`, then the operator $`\psi` of the base change along {lean}`f` sends
$`1 \otimes m` to $`1 \otimes \psi m`. -/
theorem extendScalars_psi_one_tmul (hr : ∀ s : S, r' (f s) = f (r s)) (M : FrobeniusModuleCat σ)
    (m : M.carrier) :
    ((extendScalars f h).obj M).psi r' ((1 : S') ⊗ₜ[S,f] m) = (1 : S') ⊗ₜ[S,f] M.psi r m := by
  -- Both sides are additive in `m`, and every `m` is a sum of elements `s • F m'`
  -- (`induction_on_smul_frobenius`). As in `extendScalars_frobenius_tmul`, the pure tensors live
  -- in `S' ⊗[S] M` rather than in the base change, where `ψ` and the scalar action are stated; the
  -- two agree only up to unfolding, so the steps are chained with `trans` rather than rewritten.
  have key (s : S) (m' : M.carrier) :
      ((extendScalars f h).obj M).psi r' ((1 : S') ⊗ₜ[S,f] (s • M.frobenius m')) =
        (1 : S') ⊗ₜ[S,f] M.psi r (s • M.frobenius m') := by
    have hF : ((extendScalars f h).obj M).frobenius ((1 : S') ⊗ₜ[S,f] m') =
        (1 : S') ⊗ₜ[S,f] M.frobenius m' := by
      rw [extendScalars_frobenius_tmul, map_one]
    have h₁ := (ModuleCat.ExtendScalars.one_tmul_smul f M.carrier s (M.frobenius m')).trans
      ((ModuleCat.ExtendScalars.smul_one_tmul f (f s) (M.frobenius m')).symm.trans
        (congrArg (fun x : ((extendScalars f h).obj M).carrier ↦ f s • x) hF.symm))
    refine (congrArg _ h₁).trans ((psi_smul_frobenius r' _ (f s) _).trans ?_)
    refine (congrArg (fun c : S' ↦ HSMul.hSMul (β := ((extendScalars f h).obj M).carrier) c
      ((1 : S') ⊗ₜ[S,f] m')) (hr s)).trans
      ((ModuleCat.ExtendScalars.smul_one_tmul f _ m').trans ?_)
    exact (ModuleCat.ExtendScalars.one_tmul_smul f M.carrier (r s) m').symm.trans
      (congrArg _ (psi_smul_frobenius r M s m').symm)
  induction m using M.induction_on_smul_frobenius with
  | smul s m' => exact key s m'
  | add x y hx hy =>
    -- `m ↦ 1 ⊗ m` is the unit of the extension-restriction adjunction, an additive map.
    let U := ((ModuleCat.extendRestrictScalarsAdj f).unit.app M.carrier).hom
    exact (congrArg _ (map_add U x y)).trans <| (map_add _ _ _).trans <|
      (congrArg₂ (· + ·) hx hy).trans <| (map_add U _ _).symm.trans
        (congrArg U (map_add _ x y).symm)

end TauCeti.FrobeniusModuleCat
