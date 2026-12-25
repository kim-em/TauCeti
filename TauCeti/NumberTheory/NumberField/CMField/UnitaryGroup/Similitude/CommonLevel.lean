/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# A common level for finitely many conjugates of principal levels of unitary similitudes

Let $`E` be a CM field, $`n` a finite type,
$`\operatorname{GU} \subseteq \operatorname{GL}_n(\mathbb{A}_f)` the unitary similitudes with
rational multipliers ({name}`TauCeti.unitarySimilitudes`) and
$`K(\mathfrak{N}) = \operatorname{GU} \cap \{g \in \operatorname{GL}_n(\hat{O}) : g \equiv 1 \bmod \mathfrak{N}\hat{O}\}`
the principal level of an ideal $`\mathfrak{N}` of $`\mathcal{O} E`
({name}`TauCeti.similitudePrincipalLevel`).

For a nonzero ideal $`\mathfrak{N}`, finitely many nonzero ideals $`\mathfrak{a}_k` and elements
$`g_k \in \operatorname{GU}`, there is a nonzero ideal $`\mathfrak{m}` with
$`g_k^{-1} K(\mathfrak{m}) g_k \subseteq K(\mathfrak{N}) \cap K(\mathfrak{a}_k)` for every $`k`.
Conjugation by $`g_k \in \operatorname{GU}` preserves $`\operatorname{GU}`, so this reduces to the
principal congruence levels of $`\operatorname{GL}_n(\mathbb{A}_f)`
({name}`IsDedekindDomain.FiniteAdeleRing.exists_forall_map_conj_principalLevel_le`) at the nonzero
ideals $`\mathfrak{N} \sqcap \mathfrak{a}_k`.

Only $`g_k \in \operatorname{GU}` is used, so the statement covers in particular the elements of the
monoid $`\operatorname{GU}^+ \subseteq \operatorname{GU}` ({name}`TauCeti.unitarySimilitudesPlus`).
The ideals $`\mathfrak{a}_k` must be nonzero: $`K(\bot)` is trivial, while $`K(\mathfrak{m})` is not
for $`\mathfrak{m} \ne \bot` and $`n` nonempty.

## Main results

* {forward}`TauCeti.exists_forall_map_conj_similitudePrincipalLevel_le`: the common level
  $`\mathfrak{m}`.

## References

* the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's lemma giving a common level for conjugates).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- *A common level for finitely many conjugates in $`\operatorname{GU}`.* For a nonzero ideal
{lean}`𝔑` of {lean}`𝓞 E`, finitely many nonzero ideals $`\mathfrak{a}_k` and unitary similitudes
$`g_k \in \operatorname{GU}`, there is a nonzero ideal $`\mathfrak{m}` with
$`g_k^{-1} K(\mathfrak{m}) g_k \le K(\mathfrak{N}) \sqcap K(\mathfrak{a}_k)` for every $`k`. -/
theorem exists_forall_map_conj_similitudePrincipalLevel_le {κ : Type*} [Finite κ]
    {𝔑 : Ideal (𝓞 E)} (h𝔑 : 𝔑 ≠ ⊥) {𝔞 : κ → Ideal (𝓞 E)} (h𝔞 : ∀ k, 𝔞 k ≠ ⊥)
    {g : κ → GL n 𝔸ᶠ[E]} (hg : ∀ k, g k ∈ unitarySimilitudes E n) :
    ∃ 𝔪 : Ideal (𝓞 E), 𝔪 ≠ ⊥ ∧ ∀ k,
      (similitudePrincipalLevel E n 𝔪).map (MulAut.conj (g k)⁻¹).toMonoidHom ≤
        similitudePrincipalLevel E n 𝔑 ⊓ similitudePrincipalLevel E n (𝔞 k) := by
  obtain ⟨𝔪, h𝔪, hle⟩ := exists_forall_map_conj_principalLevel_le E g fun k ↦
    Ideal.inf_ne_bot_of_ne_bot h𝔑 (h𝔞 k)
  refine ⟨𝔪, h𝔪, fun k ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_similitudePrincipalLevel_iff] at hx
  have hGU : (MulAut.conj (g k)⁻¹).toMonoidHom x ∈ unitarySimilitudes E n := by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact mul_mem (mul_mem (inv_mem (hg k)) hx.1) (hg k)
  have hK := hle k ⟨x, hx.2, rfl⟩
  exact ⟨mem_similitudePrincipalLevel_iff.2 ⟨hGU, principalLevel_mono E n inf_le_left hK⟩,
    mem_similitudePrincipalLevel_iff.2 ⟨hGU, principalLevel_mono E n inf_le_right hK⟩⟩

end TauCeti
