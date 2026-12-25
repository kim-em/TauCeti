/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Centralizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off the last letter of an extension of a centralizer

Let $`u` be an element of a group $`G` such that every conjugate of $`u` that commutes with $`u` is
$`u` itself: $`g^{-1} \cdot u \cdot g \in C_G(u)` only for $`g \in C_G(u)`. This holds in every CSA
group, for instance in a free group. Then the centralizer of $`u` in
$`G(u, \mathbb{Z}^n) = G *_{C_G(u)} (C_G(u) \times \mathbb{Z}^n)` is the factor
$`C_G(u) \times \mathbb{Z}^n`, so extending it once more by $`\mathbb{Z}` gives back
$`G(u, \mathbb{Z}^{n+1})`: $`G(u, \mathbb{Z}^{n+1}) \simeq_{*} G(u, \mathbb{Z}^n)(u, \mathbb{Z})`,
the identity on $`G` and on the first $`n` letters, and the last letter $`t_n` going to the new
letter. Applying this $`n` times, an extension of the centralizer of $`u` of rank $`n` is a
succession of $`n` extensions of the centralizer of $`u` by $`\mathbb{Z}`.

The hypothesis on $`u` cannot be dropped once $`n \ge 1`: in the Klein bottle group
$`\langle a, y \mid a \cdot y \cdot a^{-1} = y^{-1} \rangle` the element $`a^{-1} \cdot t_0 \cdot a`
of $`G(y, \mathbb{Z})` commutes with $`y`, so the next letter commutes with it in
$`G(y, \mathbb{Z})(y, \mathbb{Z})`, while $`t_1` does not commute with it in $`G(y, \mathbb{Z}^2)`.

## Main definitions

* {forward}`TauCeti.LimitGroup.CentralizerExt.succEquiv`: the isomorphism
  $`G(u, \mathbb{Z}^{n+1}) \simeq_{*} G(u, \mathbb{Z}^n)(u, \mathbb{Z})`.

## References

* A. G. Myasnikov, V. N. Remeslennikov, *Exponential groups 2: extensions of centralizers and
  tensor completion of CSA-groups*, Internat. J. Algebra Comput. 6 (1996), §6, Lemma 1 and
  Corollary 2.
-/

public section

open Subgroup

namespace TauCeti.LimitGroup.CentralizerExt

variable {G : Type*} [Group G] {u : G} {n : ℕ}

/-- The letters $`t_i` lie in the centralizer of {lean}`u` in $`G(u, \mathbb{Z}^n)`. -/
private theorem t_mem_centralizer (i : Fin n) : (t i : CentralizerExt u n) ∈ centralizer {of u} :=
  mem_centralizer_singleton_iff.2 (commute_of_t (mem_centralizer_singleton_iff.2 rfl) i).eq.symm

/-- The images of the letters of $`G(u, \mathbb{Z}^{n+1})` in $`G(u, \mathbb{Z}^n)(u, \mathbb{Z})`:
the letters of $`G(u, \mathbb{Z}^n)`, and the new letter for the last one. -/
private def succLetter (i : Fin (n + 1)) : CentralizerExt (of u : CentralizerExt u n) 1 :=
  Fin.lastCases (t 0) (fun j => of (t j)) i

/-- The images of the letters of $`G(u, \mathbb{Z}^{n+1})` in $`G(u, \mathbb{Z}^n)(u, \mathbb{Z})`
commute pairwise. -/
private theorem commute_succLetter (i j : Fin (n + 1)) :
    Commute (succLetter (u := u) i) (succLetter j) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [succLetter, Fin.lastCases_last, Fin.lastCases_castSucc]
  · exact .refl _
  · exact (commute_of_t (t_mem_centralizer _) 0).symm
  · exact commute_of_t (t_mem_centralizer _) 0
  · exact (commute_t_t _ _).map of

/-- The homomorphism from $`G(u, \mathbb{Z}^{n+1})` to $`G(u, \mathbb{Z}^n)(u, \mathbb{Z})` that is
the identity on {lean}`G` and on the first {lean}`n` letters and sends the last letter to the new
letter. -/
private def toSucc : CentralizerExt u (n + 1) →* CentralizerExt (of u : CentralizerExt u n) 1 :=
  lift (of.comp of) succLetter commute_succLetter fun c hc i => by
    have hc' : (of c : CentralizerExt u n) ∈ centralizer {of u} := by
      simpa using map_centralizer_le_centralizer_image {u} of (mem_map_of_mem of hc)
    induction i using Fin.lastCases <;>
      simp only [succLetter, Fin.lastCases_last, Fin.lastCases_castSucc, MonoidHom.comp_apply]
    · exact commute_of_t hc' 0
    · exact (commute_of_t hc _).map of

/-- The homomorphism from $`G(u, \mathbb{Z}^n)` to $`G(u, \mathbb{Z}^{n+1})` that is the identity on
{lean}`G` and on the letters.
-/
private def castSuccHom : CentralizerExt u n →* CentralizerExt u (n + 1) :=
  lift of (fun i => t i.castSucc) (fun _ _ => commute_t_t _ _) fun _ hc _ => commute_of_t hc _

/-- The inverse of {name}`toSucc`: the last letter commutes with the image of the centralizer of
{lean}`u` in $`G(u, \mathbb{Z}^n)`, because that centralizer is the factor
$`C_G(u) \times \mathbb{Z}^n`. -/
private def ofSucc (hu : ∀ g : G, g⁻¹ * u * g ∈ centralizer {u} → g ∈ centralizer {u}) :
    CentralizerExt (of u : CentralizerExt u n) 1 →* CentralizerExt u (n + 1) :=
  lift castSuccHom (fun _ => t (Fin.last n)) (fun _ _ => .refl _) fun x hx _ => by
    obtain ⟨p, rfl⟩ := (centralizer_of_eq_range_ofProd hu).le hx
    rw [castSuccHom, lift_ofProd]
    exact (commute_of_t p.1.property _).mul_left
      (commute_zpowersPiHom (fun _ => commute_t_t _ _) p.2).symm

/-- *Splitting off the last letter of an extension of a centralizer.* If every conjugate of
{lean}`u` that commutes with {lean}`u` is {lean}`u` itself (for instance in a CSA group), then
$`G(u, \mathbb{Z}^{n+1})` is the extension of the centralizer of {lean}`u` in $`G(u, \mathbb{Z}^n)`
by $`\mathbb{Z}`. The isomorphism is the identity on {lean}`G` and on the letters
$`t_0, \ldots, t_{n-1}`, and sends the last letter $`t_n` to the new letter. -/
def succEquiv (hu : ∀ g : G, g⁻¹ * u * g ∈ centralizer {u} → g ∈ centralizer {u}) (n : ℕ) :
    CentralizerExt u (n + 1) ≃* CentralizerExt (of u : CentralizerExt u n) 1 :=
  toSucc.toMulEquiv (ofSucc hu)
    (hom_ext (by ext; simp [toSucc, ofSucc, castSuccHom]) fun i => by
      induction i using Fin.lastCases <;> simp [toSucc, ofSucc, castSuccHom, succLetter])
    (hom_ext (hom_ext (by ext; simp [toSucc, ofSucc, castSuccHom]) fun i => by
        simp [toSucc, ofSucc, castSuccHom, succLetter]) fun i => by
      simp [toSucc, ofSucc, succLetter, Subsingleton.elim i 0])

variable (hu : ∀ g : G, g⁻¹ * u * g ∈ centralizer {u} → g ∈ centralizer {u})

@[simp] theorem succEquiv_of (g : G) : succEquiv hu n (of g) = of (of g) :=
  lift_of _ _ _ _ g

@[simp] theorem succEquiv_t_castSucc (i : Fin n) : succEquiv hu n (t i.castSucc) = of (t i) := by
  simp [succEquiv, toSucc, succLetter]

@[simp] theorem succEquiv_t_last : succEquiv hu n (t (Fin.last n)) = t 0 := by
  simp [succEquiv, toSucc, succLetter]

@[simp] theorem succEquiv_symm_of_of (g : G) : (succEquiv hu n).symm (of (of g)) = of g :=
  (succEquiv hu n).symm_apply_eq.2 (succEquiv_of hu g).symm

@[simp] theorem succEquiv_symm_of_t (i : Fin n) :
    (succEquiv hu n).symm (of (t i)) = t i.castSucc :=
  (succEquiv hu n).symm_apply_eq.2 (succEquiv_t_castSucc hu i).symm

@[simp] theorem succEquiv_symm_t (i : Fin 1) : (succEquiv hu n).symm (t i) = t (Fin.last n) :=
  (succEquiv hu n).symm_apply_eq.2 (by rw [succEquiv_t_last, Subsingleton.elim i 0])

end TauCeti.LimitGroup.CentralizerExt
