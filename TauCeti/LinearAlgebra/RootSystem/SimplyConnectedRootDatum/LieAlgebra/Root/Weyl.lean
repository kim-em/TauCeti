/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Basis
public import TauCeti.Algebra.Lie.Weights.Chevalley.Weyl
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Vector
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl automorphisms of the pinned Chevalley system

For a valid Dynkin type $`t`, the named Chevalley system $`e_{\gamma}` =
{name}`TauCeti.DynkinType.chevalleySystem` of the pinned rational Lie algebra is indexed by the root
numbers, the elements of {name}`Fin` applied to {name}`TauCeti.DynkinType.numRoots` $`t`, of
{name}`TauCeti.DynkinType.simplyConnectedRootDatum`. For a root
$`\alpha`, the vectors $`(\alpha^\vee, e_{\alpha}, e_{-\alpha})` form an $`sl_2` triple, whose Weyl
automorphism

```
w_α = exp (ad e_α) ∘ exp (ad (-e_{-α})) ∘ exp (ad e_α)
```

is the Lie-algebra form of Chevalley's element
$`n_{\alpha} = x_{\alpha}(1) x_{-\alpha}(-1) x_{\alpha}(1)`. This file proves, in the root
numbering, that it permutes the root vectors up to sign:

```
w_α (e_β) = ± e_{s_α β},
```

and deduces that every root vector is reached from the simple root vectors $`e_i` by the Weyl
automorphisms of the simple roots and signs. In a representation $`w_{\alpha}` is conjugation by
$`n_{\alpha}`, so these are the identities that express every root vector, and hence the root
subgroup $`x_{\gamma}` of every root $`\gamma` of the Chevalley group, through the simple ones:
$`e_{\gamma} = \pm w e_{\alpha_i}` for a composite $`w` of simple Weyl automorphisms.

## Main definitions

* {forward}`TauCeti.DynkinType.chevalleyWeylSign`: the sign $`\varepsilon` with
  $`w_{\alpha} e_{\beta} = \varepsilon e_{s_{\alpha} \beta}`.

## Main results

* {forward}`TauCeti.DynkinType.weylAut_chevalleySystem_eq_or_eq_neg`:
  $`w_{\alpha} (e_{\beta}) = \pm e_{s_{\alpha} \beta}`.
* {forward}`TauCeti.DynkinType.weylAut_chevalleySystem`:
  $`w_{\alpha} e_{\beta} = \varepsilon e_{s_{\alpha} \beta}` with the sign $`\varepsilon` =
  {forward}`TauCeti.DynkinType.chevalleyWeylSign` applied to $`\alpha` and $`\beta`.
* {forward}`TauCeti.DynkinType.chevalleyWeylSign_reflectionPerm_self`: the Weyl sign
  {forward_lean (ns := TauCeti.DynkinType)}`chevalleyWeylSign α` agrees at opposite roots $`\beta`
  and $`-\beta`, since $`w_{\alpha}` commutes with the Chevalley involution.
* {forward}`TauCeti.DynkinType.weylAut_simpleIndex_eq`: at a simple root $`\alpha_i`,
  $`w_{\alpha_i}` is the Weyl automorphism of any $`sl_2` triple $`(h, e_i, f_i)` on its numbered
  generators, such as the basis triple {name}`LieAlgebra.Basis.isSl2Triple_rootGenerator`.
* {forward}`TauCeti.DynkinType.chevalleySystem_induction`: a property of the Lie algebra that is
  invariant under negation and under the Weyl automorphisms of the simple roots, and holds at the
  simple root vectors $`e_i`, holds at every root vector $`e_{\gamma}`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, AMS University Lecture Series 66 (2016),
  Chapter 3.
* R. W. Carter, _Simple Groups of Lie Type_, §6.4.
-/

public section

namespace TauCeti.DynkinType

open LieAlgebra LieAlgebra.IsKilling LieModule

variable (t : DynkinType) (ht : t.Valid)

/-- *The Weyl automorphisms permute the named root vectors up to sign.* For root numbers {lean}`α`
and {lean}`β`, the Weyl automorphism of the triple $`(\alpha^\vee, e_{\alpha}, e_{-\alpha})` sends
$`e_{\beta}` to $`e_{s_{\alpha} \beta}` or to $`-e_{s_{\alpha} \beta}`, where $`s_{\alpha} \beta` is
the reflection of {lean}`β` in {lean}`α` in the pinned root datum. -/
theorem weylAut_chevalleySystem_eq_or_eq_neg (α β : Fin t.numRoots) :
    weylAut (t.isSl2Triple_chevalleySystem ht α)
          (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
          (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
          (t.chevalleySystem ht β) =
        t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) ∨
      weylAut (t.isSl2Triple_chevalleySystem ht α)
          (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
          (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
          (t.chevalleySystem ht β) =
        -t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) := by
  simpa only [← rootEquiv_reflectionPerm, extendRootFamily_rootEquiv,
    extendRootFamily_neg_rootEquiv] using
    (t.isChevalleySystem_chevalleySystem ht).weylAut_apply_eq_or_eq_neg (t.rootEquiv ht α)
      (t.rootEquiv ht β)

variable {t ht} in
/-- *Every root vector is reached from the simple ones by simple Weyl automorphisms.* A property
{lean}`p` of elements of the pinned Lie algebra that holds at the simple root vectors $`e_i`, is
invariant under negation, and is preserved by the Weyl automorphism of the triple
$`(\alpha_i^\vee, e_i, f_i)` of every simple root, holds at the root vector $`e_{\gamma}` of every
root {lean}`γ`. -/
theorem chevalleySystem_induction {p : t.lieAlgebra ht → Prop} (hneg : ∀ z, p z → p (-z))
    (hsimple : ∀ i, p ((t.lieBasis ht).e i))
    (hweyl : ∀ i z, p z → p (weylAut (t.isSl2Triple_chevalleySystem ht (t.simpleIndex ht i))
      (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
      (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero z))
    (γ : Fin t.numRoots) : p (t.chevalleySystem ht γ) := by
  -- a simple Weyl automorphism moves the root vector of `k` to that of `s_j k`, up to sign
  have step (i : Fin t.rank) (k : Fin t.numRoots) (hk : p (t.chevalleySystem ht k)) :
      p (t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) k)) := by
    rcases t.weylAut_chevalleySystem_eq_or_eq_neg ht (t.simpleIndex ht i) k with h | h
    · exact h ▸ hweyl i _ hk
    · have := hneg _ (hweyl i _ hk)
      rwa [h, neg_neg] at this
  refine (t.rationalBase ht).induction_simple_reflect γ (p := fun k => p (t.chevalleySystem ht k))
    (fun k hk => ?_) (fun k j hk hj => ?_)
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hk
    simpa using hsimple i
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hj
    simpa only [reflectionPerm_rationalRootSystem] using step i k hk

/-! ## The sign of a Weyl automorphism on a root vector -/

noncomputable section

/-- *The sign of a Weyl automorphism on a root vector*: the unit $`\varepsilon = \pm1` with
$`w_{\alpha} e_{\beta} = \varepsilon e_{s_{\alpha} \beta}`, where $`w_{\alpha}` is the Weyl
automorphism of the $`sl_2` triple $`(\alpha^\vee, e_{\alpha}, e_{-\alpha})` of the named Chevalley
system and $`s_{\alpha} \beta` is the reflection of {lean}`β` in {lean}`α` (Carter's
$`\eta_{\alpha,\beta}`). That it is such a sign is
{forward}`TauCeti.DynkinType.weylAut_chevalleySystem`. -/
def chevalleyWeylSign (α β : Fin t.numRoots) : ℤˣ :=
  open Classical in
  if weylAut (t.isSl2Triple_chevalleySystem ht α)
      (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
      (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero (t.chevalleySystem ht β) =
      t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) then 1 else -1

end

/-- *The Weyl automorphisms permute the named root vectors with a sign.* The Weyl automorphism of
the triple $`(\alpha^\vee, e_{\alpha}, e_{-\alpha})` sends $`e_{\beta}` to
$`\varepsilon e_{s_{\alpha} \beta}` for
$`\varepsilon = \operatorname{chevalleyWeylSign}(\alpha, \beta)`. -/
theorem weylAut_chevalleySystem (α β : Fin t.numRoots) :
    weylAut (t.isSl2Triple_chevalleySystem ht α)
        (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
        (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero (t.chevalleySystem ht β) =
      (t.chevalleyWeylSign ht α β : ℤ) •
        t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) := by
  rw [chevalleyWeylSign]
  split_ifs with h
  · rw [h, Units.val_one, one_zsmul]
  · rw [(t.weylAut_chevalleySystem_eq_or_eq_neg ht α β).resolve_left h, Units.val_neg,
      Units.val_one, neg_one_zsmul]

variable {t ht} in
/-- The sign {forward_lean}`chevalleyWeylSign α β` is the only unit {lean}`ε` with
$`w_{\alpha} e_{\beta} = \varepsilon e_{s_{\alpha} \beta}`, since the root vector
$`e_{s_{\alpha} \beta}` is nonzero. -/
theorem eq_chevalleyWeylSign_iff {α β : Fin t.numRoots} {ε : ℤˣ} :
    ε = t.chevalleyWeylSign ht α β ↔
      weylAut (t.isSl2Triple_chevalleySystem ht α)
          (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
          (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
          (t.chevalleySystem ht β) =
        (ε : ℤ) • t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α β) := by
  refine ⟨fun h => h ▸ t.weylAut_chevalleySystem ht α β, fun h => ?_⟩
  rw [t.weylAut_chevalleySystem ht α β, ← sub_eq_zero, ← sub_smul, ← Int.cast_smul_eq_zsmul ℚ,
    smul_eq_zero, Int.cast_eq_zero, sub_eq_zero, Units.val_inj] at h
  exact (h.resolve_right (t.isSl2Triple_chevalleySystem ht _).e_ne_zero).symm

/-- *A Weyl automorphism has the same sign at opposite roots*, since it commutes with the
Chevalley involution. -/
-- Concrete Dynkin-type rules rewrite `t.simplyConnectedRootDatum ht` inside the argument first.
@[simp↓] theorem chevalleyWeylSign_reflectionPerm_self (α β : Fin t.numRoots) :
    t.chevalleyWeylSign ht α ((t.simplyConnectedRootDatum ht).reflectionPerm β β) =
      t.chevalleyWeylSign ht α β := by
  symm
  apply eq_chevalleyWeylSign_iff.mpr
  have hp : (t.simplyConnectedRootDatum ht).reflectionPerm α
        ((t.simplyConnectedRootDatum ht).reflectionPerm β β) =
      (t.simplyConnectedRootDatum ht).reflectionPerm
        ((t.simplyConnectedRootDatum ht).reflectionPerm α β)
        ((t.simplyConnectedRootDatum ht).reflectionPerm α β) :=
    (t.simplyConnectedRootDatum ht).reflectionPerm_reflectionPerm_self_right α β
  have hinv := (t.chevalleyInvolution ht).toLieHom.map_weylAut
    (t.isSl2Triple_chevalleySystem ht α)
    (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
    (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
    (t.chevalleyInvolution_chevalleySystem ht α) (by simp)
    (t.chevalleySystem ht β)
  have H := congrArg (t.chevalleyInvolution ht).toLieHom (t.weylAut_chevalleySystem ht α β)
  simpa only [hinv, LieEquiv.coe_toLieHom, chevalleyInvolution_chevalleySystem,
    map_neg, map_zsmul, smul_neg, neg_inj, hp] using H

/-! ## The Weyl automorphisms of the simple roots -/

section Simple

variable {t ht}

/-- *The Weyl automorphism of a simple root, read off its numbered generators*: the triple of the
simple root $`\alpha_i` in the named Chevalley system is $`(\alpha_i^\vee, e_i, f_i)`, and the Weyl
automorphism depends only on its raising and lowering elements. -/
theorem weylAut_simpleIndex_eq (i : Fin t.rank) {h₀ : t.lieAlgebra ht}
    (T : IsSl2Triple h₀ ((t.lieBasis ht).rootGenerator (.inl i))
      ((t.lieBasis ht).rootGenerator (.inr i)))
    (he : IsNilpotent (ad ℚ (t.lieAlgebra ht) ((t.lieBasis ht).rootGenerator (.inl i))))
    (hf : IsNilpotent (ad ℚ (t.lieAlgebra ht) ((t.lieBasis ht).rootGenerator (.inr i)))) :
    weylAut (t.isSl2Triple_chevalleySystem ht (t.simpleIndex ht i))
        (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
        (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero =
      weylAut T he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero := by
  have key : ∀ (a b : t.lieAlgebra ht) (_ : a = (t.lieBasis ht).rootGenerator (.inl i))
      (_ : b = (t.lieBasis ht).rootGenerator (.inr i)) {h₁ : t.lieAlgebra ht}
      (T' : IsSl2Triple h₁ a b)
      (ha : IsNilpotent (ad ℚ (t.lieAlgebra ht) a)) (hb : IsNilpotent (ad ℚ (t.lieAlgebra ht) b)),
      weylAut T' ha.exists_pow_apply_eq_zero hb.exists_pow_apply_eq_zero =
        weylAut T he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero := by
    rintro a b rfl rfl h₁ T' ha hb
    ext y
    rw [weylAut_apply ha.exists_pow_apply_eq_zero hb.exists_pow_apply_eq_zero,
      weylAut_apply he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero]
  exact key _ _ ((t.chevalleySystem_simpleIndex ht i).trans (Basis.rootGenerator_inl _ i).symm)
    ((t.chevalleySystem_reflectionPerm_simpleIndex ht i).trans (Basis.rootGenerator_inr _ i).symm)
    _ (t.isNilpotent_ad_chevalleySystem ht _) (t.isNilpotent_ad_chevalleySystem ht _)

/-- The simple raising generator $`e_i` is ad-nilpotent. -/
theorem isNilpotent_ad_rootGenerator_inl (i : Fin t.rank) :
    IsNilpotent (ad ℚ (t.lieAlgebra ht) ((t.lieBasis ht).rootGenerator (.inl i))) := by
  simpa using t.isNilpotent_ad_chevalleySystem ht (t.simpleIndex ht i)

/-- The simple lowering generator $`f_i` is ad-nilpotent. -/
theorem isNilpotent_ad_rootGenerator_inr (i : Fin t.rank) :
    IsNilpotent (ad ℚ (t.lieAlgebra ht) ((t.lieBasis ht).rootGenerator (.inr i))) := by
  simpa using t.isNilpotent_ad_chevalleySystem ht
    ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i))

end Simple

end TauCeti.DynkinType
