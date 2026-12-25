/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteExistence
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.GroupTheory.Divisible.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of exponent $`p` prescribed on an open subgroup of the finite ideles

Let $`K` be a number field, $`C` a divisible commutative group (such as
$`\operatorname{Multiplicative}(\mathbb{Q}/\mathbb{Z})`) and $`\psi` a homomorphism from the finite
ideles $`\mathbb{A}_{K,f}^\times` to $`C` with open kernel and $`\psi^p = 1`. The existence theorem
({name}`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`) needs $`\psi` to
be trivial on $`K^\times`. Here $`\psi` is only assumed trivial on the principal ideles inside an
open subgroup $`U`, and the conclusion is a Galois character that agrees with $`\psi` on $`U`, still
killed by $`p`. Here $`U` is assumed to contain the $`p`-th powers of $`U^T`, the finite ideles that
are units outside a set $`T` of places with $`K^\times \cdot U^T = \mathbb{A}_{K,f}^\times`. Such
$`T` exist by
{name}`IsDedekindDomain.FiniteAdeleRing.exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one`: under
  these hypotheses there is a homomorphism $`\mu : G_K^{ab} \to C` with open kernel, killed by $`p`,
  with $`\mu(\operatorname{Art}_K(a)) = \psi(a)` for every $`a \in U`.

The proof extends $`\psi|_U` to a homomorphism $`\theta` on $`\mathbb{A}_{K,f}^\times` trivial on
$`K^\times`, by injectivity of divisible groups
({name}`MonoidHom.exists_le_ker_and_eqOn_of_inf_le_ker`). Its kernel contains $`\ker \psi \cap U`,
so it is open, and $`\theta^p` is trivial on $`K^\times` and on $`U^T`, hence everywhere. The
existence theorem is applied to $`\theta` with values in the $`p`-torsion of $`C`, which gives
$`\mu^p = 1` without surjectivity of $`\operatorname{Art}_K`.

## Provenance

The statement follows the private lemma
[exists\_nsmul\_eq\_zero\_abelianLift\_artinMap\_eq\_of\_apply\_principalIdele\_eq\_one][grh-115]
in [src/Lib/ClassField/Grunwald.lean][Grunwald] of [lsernau/grh-lean][grh] at
[72fead1][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic, PBC), for an arbitrary divisible
target instead of $`\mathbb{Q}/\mathbb{Z}` and without its hypothesis that $`K` is totally complex.
The step through the $`p`-torsion of $`C` replaces grh's use of the surjectivity of the Artin map.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean

[Grunwald]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grh-115]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean#L115
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {C : Type*} [CommGroup C] [IsRootableBy C ℕ]

/-- *Existence relative to an open subgroup.* Let {lean}`ψ` be a homomorphism from the finite ideles
of a number field {lean}`K` to a divisible commutative group {lean}`C`, with open kernel and killed
by {lean}`p`. Let {lean}`T` be a set of places such that $`K^\times` and the ideles that are units
outside {lean}`T` generate the finite ideles, and let {lean}`U` be an open subgroup containing the
{lean}`p`-th powers of those units. If {lean}`ψ` is trivial on the principal ideles in {lean}`U`,
then some homomorphism $`\mu : G_K^{ab} \to C` with open kernel and killed by {lean}`p` satisfies
$`\mu \circ \operatorname{Art}_K = \psi` on {lean}`U`. -/
theorem exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one {p : ℕ}
    (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) (hψ_pow : ∀ a, ψ a ^ p = 1)
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : FiniteAdeleRing.sIntegralUnits (𝓞 K) K T ⊔
      (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range = ⊤)
    {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU_open : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hU_pow : ∀ b ∈ FiniteAdeleRing.sIntegralUnits (𝓞 K) K T, b ^ p ∈ U)
    (hψU : ∀ x : Kˣ, FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈ U →
      ψ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃ μ : Field.absoluteGaloisGroupAbelianization K →* C,
      IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization K)) ∧
        (∀ g, μ g ^ p = 1) ∧ Set.EqOn (μ ∘ finiteIdeleArtinMap K) ψ U := by
  -- Extend `ψ|_U` to a homomorphism `θ` trivial on `K^×`.
  obtain ⟨θ, hθR, hθU⟩ := ψ.exists_le_ker_and_eqOn_of_inf_le_ker
    (R := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range) (U := U) fun a ha ↦ by
      obtain ⟨haR, haU⟩ := Subgroup.mem_inf.mp ha
      obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp haR
      exact MonoidHom.mem_ker.mpr (hψU x haU)
  have hθK (x : Kˣ) : θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 :=
    MonoidHom.mem_ker.mp (hθR (MonoidHom.mem_range.mpr ⟨x, rfl⟩))
  have hθ_open : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ U) (fun a ha ↦ (hθU ha.2).trans ha.1)
      (hψ_open.inter hU_open)
  -- `θ ^ p` is trivial on `U^T` and on `K^×`, which generate the finite ideles.
  let H := (powMonoidHom p : C →* C).ker
  have hθ_pow (a : (FiniteAdeleRing (𝓞 K) K)ˣ) : θ a ∈ H := by
    refine (sup_le (c := ((powMonoidHom p).comp θ).ker) (fun b hb ↦ ?_) (fun b hb ↦ ?_))
      (hT.ge (Subgroup.mem_top a))
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, ← map_pow,
        hθU (hU_pow b hb), map_pow, hψ_pow]
    · obtain ⟨x, rfl⟩ := hb
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hθK, powMonoidHom_apply, one_pow]
  obtain ⟨μ, hμ_open, hμ⟩ := exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker
    (θ.codRestrict H hθ_pow) (fun x ↦ Subtype.ext (hθK x))
    (by rwa [MonoidHom.ker_codRestrict])
  refine ⟨H.subtype.comp μ, Subgroup.isOpen_mono (fun g hg ↦ ?_) hμ_open, fun g ↦ (μ g).property,
    fun a ha ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  · exact (congrArg Subtype.val (DFunLike.congr_fun hμ a)).trans (hθU ha)

end TauCeti.ClassFieldTheory
