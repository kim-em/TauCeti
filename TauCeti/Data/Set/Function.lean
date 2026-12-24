/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Sym.Sym2
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity on a union, involutions and invariant sets of injective maps

* {forward}`Set.InjOn.union_of_disjoint_image`: a map injective on two sets with disjoint images is
  injective on their union.
* {forward}`Set.MapsTo.image_eq_of_involutive`: an involution mapping a set into itself maps it onto
  itself.
* {forward}`Set.MapsTo.image_inter_eq_preimage_of_involutive`: such an involution carries
  $`s \cap t` onto {forward_lean}`s ∩ f ⁻¹' t`.
* {forward}`Set.mapsTo_preimage_of_apply_eq`: a map compatible with maps $`q` and $`q'` to a common
  type carries preimages under $`q` into preimages under $`q'`.
* {forward}`Set.mem_univ_pi_sdiff_update_iff`: membership in
  $`\operatorname{pi}(\operatorname{univ}, A) \setminus \operatorname{pi}(\operatorname{univ}, \operatorname{update}(A, k, B))`.
* {forward}`Set.bijOn_preimage_iff`: a map restricts to a bijection from the preimage of $`t` onto
  $`t` if and only if it is injective on that preimage and $`t` is contained in its range.
* {forward}`Set.BijOn.preimage_eq_of_injective`: an injective map carrying $`s` bijectively onto
  $`t` has {forward_lean}`f ⁻¹' t = s`.
* {forward}`Set.BijOn.insert_exchange`: exchanging a point of the domain of a bijection for another
  point with the same image keeps a bijection.
* {forward}`Set.EqOn.eq_of_notMem`: functions that agree on $`s` and both vanish off $`s` are equal.
* {forward}`Set.exists_subset_one_side_of_involutive`: chooses a one-sided section above a set
  {forward_lean (ns := Set.BijOn)}`S ⊆ range f` disjoint from the fixed points of an involution
  $`\operatorname{conj}`.
* {forward}`Set.exists_bijOn_disjoint_image_union_image_eq_preimage`: a map whose fibres are the
  pairs $`\{x, \sigma(x)\}`, for a map $`\sigma` without fixed points, has a set of representatives
  of the pairs over each set in its range.
* {forward}`Function.involutive_of_forall_apply_eq_iff`: such a map $`\sigma` is an involution.
* {forward}`Function.Injective.mapsTo_of_eq_self`: an injective self-map fixing every point outside
  a set $`K` maps $`K` into itself.
* {forward}`Function.Injective.apply_mem_iff_of_eq_self`: such a map preserves membership in every
  set containing $`K`.
* {forward}`Function.Injective.apply_notMem_pair`: an injective map sends a point other than $`b`
  and $`c` outside the pair $`\{f(b), f(c)\}`.
* {forward}`Function.eq_of_comp_eq_of_eqOn_compl`: two functions agreeing after precomposition with
  $`f` and outside {forward_lean}`Set.range f` are equal.
* {forward}`Function.eq_of_fst_invFunOn_eq`: for a map $`G : \alpha \times \beta \to \gamma`
  recording the second coordinate through $`\pi : \gamma \to \beta`, two points of $`G '' K` with
  the same image under $`\pi` whose preimages chosen by $`\operatorname{invFunOn}(G, K)` have the
  same first coordinate are equal, by Mathlib's {name}`Function.invFunOn_injOn_image`.
* {forward}`Function.Injective.extend_mem_of_notMem_image`: extending $`f` along an injective map
  $`e` with a fallback taking values in $`V` outside {forward_lean}`Set.range e` lands in $`V` off
  $`e '' K` whenever {forward_lean}`Kᶜ ⊆ f ⁻¹' V`.
* {forward}`Function.Injective.val_mem_of_subset_insert`: an injective map into a set
  $`T \subseteq \operatorname{insert}(z_0, S)` sends every point other than a preimage of $`z_0`
  into $`S`.
* {forward}`Function.Injective.eq_of_apply_eq_of_range_inter_subset_singleton`: if $`f` is
  injective, {forward_lean (ns := Set.BijOn)}`range f ∩ range g ⊆ {z}`, $`f x_0 = z`, and
  $`f(x) = g(y)`, then $`x = x_0`.
-/

public section

namespace Set

variable {α β : Type*} {f : α → β} {s t : Set α}

/-- A map injective on two sets whose images are disjoint is injective on their union. -/
theorem InjOn.union_of_disjoint_image (hs : InjOn f s) (ht : InjOn f t)
    (h : Disjoint (f '' s) (f '' t)) : InjOn f (s ∪ t) :=
  (injOn_union h.of_image).2 ⟨hs, ht, fun _ hx _ hy hxy ↦
    disjoint_left.1 h (mem_image_of_mem f hx) (hxy ▸ mem_image_of_mem f hy)⟩

/-- An involution mapping a set into itself maps it onto itself. -/
theorem MapsTo.image_eq_of_involutive {f : α → α} {s : Set α} (hf : Function.Involutive f)
    (h : MapsTo f s s) : f '' s = s :=
  h.image_subset.antisymm fun x hx => ⟨f x, h hx, hf x⟩

/-- An involution mapping a set {lean}`s` into itself carries $`s \cap t` onto {lean}`s ∩ f ⁻¹' t`.
-/
theorem MapsTo.image_inter_eq_preimage_of_involutive {f : α → α} {s : Set α}
    (hf : Function.Involutive f) (h : MapsTo f s s) : f '' (s ∩ t) = s ∩ f ⁻¹' t := by
  have hs : f ⁻¹' s = s := by rw [← hf.image_eq_preimage_symm, h.image_eq_of_involutive hf]
  rw [hf.image_eq_preimage_symm, preimage_inter, hs]

/-- A map {lean}`f` compatible with maps {lean}`q` and {lean}`q'` to a common type, that is with
$`q' \circ f = q`, carries preimages under {lean}`q` into preimages under {lean}`q'`. -/
theorem mapsTo_preimage_of_apply_eq {γ : Type*} (f : α → β) {q : α → γ} {q' : β → γ}
    (hf : ∀ x, q' (f x) = q x) (S : Set γ) : MapsTo f (q ⁻¹' S) (q' ⁻¹' S) :=
  fun x hx ↦ by rw [mem_preimage, hf]; exact hx

/-- Removing from a full product {lean}`univ.pi A` the subproduct with coordinate {lean}`k` updated
to {lean}`B` leaves the tuples in {lean}`univ.pi A` whose {lean}`k`-th coordinate lies outside
{lean}`B`. -/
theorem mem_univ_pi_sdiff_update_iff {ι : Type*} [DecidableEq ι] {γ : ι → Type*}
    (A : ∀ i, Set (γ i)) (k : ι) (B : Set (γ k)) {x : ∀ i, γ i} :
    x ∈ univ.pi A \ univ.pi (Function.update A k B) ↔ (∀ i, x i ∈ A i) ∧ x k ∉ B := by
  rw [mem_sdiff, mem_univ_pi, mem_univ_pi]
  refine and_congr_right fun hx ↦ not_congr ?_
  refine ⟨fun h ↦ by simpa only [Function.update_self] using h k, fun h i ↦ ?_⟩
  rcases eq_or_ne i k with rfl | hik
  · simpa only [Function.update_self] using h
  · simpa only [Function.update_of_ne hik] using hx i

/-- A map restricts to a bijection from the preimage of {lean}`t` onto {lean}`t` if and only if it
is injective on that preimage and {lean}`t` is contained in its range. -/
theorem bijOn_preimage_iff {t : Set β} :
    BijOn f (f ⁻¹' t) t ↔ InjOn f (f ⁻¹' t) ∧ t ⊆ range f :=
  ⟨fun h ↦ ⟨h.injOn, h.surjOn.trans (image_subset_range _ _)⟩, fun ⟨hinj, hsub⟩ ↦ by
    simpa only [image_preimage_eq_of_subset hsub] using hinj.bijOn_image⟩

/-- An injective map carrying {lean}`s` bijectively onto {lean}`t` has {lean}`f ⁻¹' t = s`. -/
theorem BijOn.preimage_eq_of_injective {t : Set β} (h : BijOn f s t)
    (hf : Function.Injective f) : f ⁻¹' t = s := by
  rw [← h.image_eq, preimage_image_eq _ hf]

-- `Insert.insert`, since `insert` would resolve to `Set.BijOn.insert` in this namespace.
/-- Exchanging the point {lean}`a` of a domain {lean}`insert a s` of a bijection for a point
{lean}`b` with the same image keeps a bijection onto the same set. -/
theorem BijOn.insert_exchange {t : Set β} {a b : α} (h : BijOn f (Insert.insert a s) t)
    (ha : a ∉ s) (hf : f b = f a) : BijOn f (Insert.insert b s) t := by
  have hb : b ∉ s := fun hb ↦ ha (h.injOn (mem_insert_of_mem a hb) (mem_insert a s) hf ▸ hb)
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · rintro x (rfl | hx)
    · exact hf ▸ h.mapsTo (mem_insert a s)
    · exact h.mapsTo (mem_insert_of_mem a hx)
  · rw [injOn_insert hb, hf]
    exact (injOn_insert ha).mp h.injOn
  · obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    rcases hx with rfl | hx
    · exact ⟨b, mem_insert b s, hf⟩
    · exact ⟨x, mem_insert_of_mem b hx, rfl⟩

/-- Functions that agree on {lean}`s` and are both one off {lean}`s` are equal. -/
@[to_additive EqOn.eq_of_notMem
  /-- Functions that agree on `s` and both vanish off `s` are equal. -/]
theorem EqOn.eq_of_one_off [One β] {g : α → β} (hfg : EqOn f g s) (hf : ∀ x ∉ s, f x = 1)
    (hg : ∀ x ∉ s, g x = 1) : f = g :=
  funext fun x ↦ by
    by_cases hx : x ∈ s
    · exact hfg hx
    · rw [hf x hx, hg x hx]

/-- Given a map $`f : \alpha \to \beta`, an involution {lean}`conj : β → β`, and a set
{lean}`S ⊆ range f` disjoint from the fixed points of {lean}`conj`, there exists $`V` of type
{lean}`Set α` choosing exactly one preimage above each conjugate pair
$`\{w, \operatorname{conj}(w)\}` ($`w \in S`). -/
theorem exists_subset_one_side_of_involutive {S : Set β} (hf : S ⊆ range f) {conj : β → β}
    (hconj : Function.Involutive conj) (hS : ∀ w ∈ S, conj w ≠ w) :
    ∃ V : Set α, (∀ u ∈ V, f u ∈ S) ∧ InjOn f V ∧
      (∀ w ∈ f '' V, conj w ∉ f '' V) ∧ S ∪ conj '' S = f '' V ∪ conj '' (f '' V) := by
  let pair : α → Sym2 β := fun u ↦ s(f u, conj (f u))
  obtain ⟨V, hV, hbij⟩ := exists_subset_bijOn (f ⁻¹' S) pair
  have hcover : ∀ w ∈ S, ∃ v ∈ V, f v = w ∨ f v = conj w := fun w hw ↦ by
    obtain ⟨u, rfl⟩ := hf hw
    obtain ⟨v, hv, hp⟩ := hbij.surjOn (mem_image_of_mem pair hw)
    rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨v, hv, .inl h1⟩
    · exact ⟨v, hv, .inr h1⟩
  have hinj : InjOn f V := InjOn.of_comp (g := fun w : β ↦ s(w, conj w)) hbij.injOn
  refine ⟨V, fun _ hu ↦ hV hu, hinj, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hp : pair v = pair u := by simp only [pair, hvu, hconj (f u), Sym2.eq_swap]
    exact hS (f u) (hV hu) (hvu.symm.trans (congrArg f (hbij.injOn hv hu hp)))
  · rintro w (hw | ⟨w', hw', rfl⟩)
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w hw
      · exact .inl ⟨v, hv, h1⟩
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, by rw [h2, hconj]⟩
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w' hw'
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, h1 ▸ rfl⟩
      · exact .inl ⟨v, hv, h2⟩
  · rintro w (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · exact .inl (hV hv)
    · exact .inr ⟨f v, hV hv, rfl⟩

/-- *Representatives of the fibres of a two-to-one map.* Let the fibres of $`f : \alpha \to \beta`
be the pairs $`\{x, \sigma(x)\}`, for a map {lean}`σ` without fixed points. Then every set {lean}`B`
in the range of {lean}`f` is the bijective image of a set $`T`, and the preimage of {lean}`B` is the
disjoint union of $`T` and its image under {lean}`σ`. -/
theorem exists_bijOn_disjoint_image_union_image_eq_preimage {σ : α → α} {B : Set β}
    (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y) (hσ : ∀ x, σ x ≠ x) (hB : B ⊆ range f) :
    ∃ T : Set α, BijOn f T B ∧ Disjoint T (σ '' T) ∧ T ∪ σ '' T = f ⁻¹' B := by
  obtain ⟨T, -, hT⟩ := SurjOn.exists_bijOn_subset (s := univ) fun b hb ↦ by
    simpa using hB hb
  have hfσ (x : α) : f (σ x) = f x := (hf (σ x) x).mpr (Or.inr rfl)
  refine ⟨T, hT, disjoint_left.mpr ?_, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro _ ht' ⟨t, ht, rfl⟩
    exact hσ t (hT.injOn ht' ht (hfσ t))
  · rintro (hx | ⟨t, ht, rfl⟩)
    · exact hT.mapsTo hx
    · exact mem_preimage.mpr (hfσ t ▸ hT.mapsTo ht)
  · obtain ⟨t, ht, htx⟩ := hT.surjOn hx
    obtain rfl | rfl := (hf x t).mp htx.symm
    · exact Or.inl ht
    · exact Or.inr ⟨t, ht, rfl⟩

end Set

open Set

namespace Function

/-- A map {lean}`σ` without fixed points such that the fibres of a map {lean}`f` are the pairs
$`\{x, \sigma(x)\}` is an involution: {lean}`σ (σ x)` lies in the fibre of {lean}`x` and is not
{lean}`σ x`.
-/
theorem involutive_of_forall_apply_eq_iff {α β : Type*} {f : α → β} {σ : α → α}
    (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y) (hσ : ∀ x, σ x ≠ x) : Involutive σ := fun x ↦
  ((hf _ _).mp (((hf (σ (σ x)) (σ x)).mpr (Or.inr rfl)).trans
    ((hf (σ x) x).mpr (Or.inr rfl)))).resolve_right (hσ (σ x))

/-- Two functions agreeing after precomposition with {lean}`f` and outside {lean}`Set.range f` are
equal. -/
theorem eq_of_comp_eq_of_eqOn_compl {ι : Sort*} {α β : Type*} (f : ι → α) {g₁ g₂ : α → β}
    (h₁ : g₁ ∘ f = g₂ ∘ f) (h₂ : EqOn g₁ g₂ (range f)ᶜ) : g₁ = g₂ :=
  (eqOn_univ g₁ g₂).mp <| union_compl_self (range f) ▸ (eqOn_range.mpr h₁).union h₂

/-- *Points of an image determined by the first coordinate of their chosen preimages.* Let
$`G : \alpha \times \beta \to \gamma` record the second coordinate of its argument,
{lean}`∀ s, π (G s) = s.2`. Two points of $`G '' K` with the same image under {lean}`π`, whose
preimages chosen in {lean}`K` by {lean}`invFunOn G K` have the same first coordinate, are equal. -/
theorem eq_of_fst_invFunOn_eq {α β γ : Type*} [Nonempty (α × β)] {G : α × β → γ} {π : γ → β}
    (hG : ∀ s, π (G s) = s.2) {K : Set (α × β)} {e e' : γ} (he : e ∈ G '' K)
    (he' : e' ∈ G '' K) (hfst : (invFunOn G K e).1 = (invFunOn G K e').1) (hsnd : π e = π e') :
    e = e' :=
  -- The chosen preimages also have the same second coordinate, `π e = π e'`.
  invFunOn_injOn_image G K he he' <| Prod.ext hfst <| by
    rw [← hG (invFunOn G K e), ← hG (invFunOn G K e'), invFunOn_eq he, invFunOn_eq he', hsnd]

namespace Injective

/-- Extending $`f : \alpha \to \gamma` along an injective map $`e : \alpha \to \beta` with fallback
$`g' : \beta \to \gamma` lands in {lean}`V` at every $`z \notin e '' K` provided
{lean}`Kᶜ ⊆ f ⁻¹' V` and {lean}`g'` takes values in {lean}`V` outside {lean}`Set.range e`. -/
theorem extend_mem_of_notMem_image {α β γ : Type*} {e : α → β} (he : Injective e)
    (f : α → γ) (g' : β → γ) {V : Set γ} {K : Set α} {z : β}
    (hKV : Kᶜ ⊆ f ⁻¹' V) (hg' : ∀ y ∉ range e, g' y ∈ V) (hz : z ∉ e '' K) :
    extend e f g' z ∈ V := by
  by_cases hze : z ∈ range e
  · obtain ⟨x, rfl⟩ := hze
    rw [he.extend_apply]
    exact hKV fun hx => hz (mem_image_of_mem e hx)
  · rw [extend_apply' f g' z hze]
    exact hg' z hze

/-- An injective map fixing every point outside {lean}`K` maps {lean}`K` into itself. -/
theorem mapsTo_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K : Set α}
    (h : ∀ p ∉ K, f p = p) : MapsTo f K K := by
  have hs : SurjOn f Kᶜ Kᶜ := fun p hp ↦ ⟨p, hp, h p hp⟩
  simpa using hs.mapsTo_compl hf

/-- An injective map fixing every point outside {lean}`K` preserves membership in every set
{lean}`s` containing {lean}`K`. -/
theorem apply_mem_iff_of_eq_self {α : Type*} {f : α → α} (hf : Injective f) {K s : Set α}
    (h : ∀ p ∉ K, f p = p) (hKs : K ⊆ s) (x : α) : f x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ K
  · exact iff_of_true (hKs (hf.mapsTo_of_eq_self h hx)) (hKs hx)
  · rw [h x hx]

/-- An injective map sends a point other than {lean}`b` and {lean}`c` outside the pair
$`\{f(b), f(c)\}`.
-/
theorem apply_notMem_pair {α : Sort*} {β : Type*} {f : α → β} (hf : Injective f) {a b c : α}
    (hb : a ≠ b) (hc : a ≠ c) : f a ∉ ({f b, f c} : Set β) := by
  simp [hf.ne hb, hf.ne hc]

/-- An injective map {lean}`e` into a set {lean}`T ⊆ insert z₀ S` with {lean}`e a₀ = z₀` sends every
$`a \ne a_0` into {lean}`S`. -/
theorem val_mem_of_subset_insert {α : Sort*} {β : Type*} {T S : Set β} {z₀ : β} {e : α → T}
    (he : Injective e) (hT : T ⊆ insert z₀ S) {a₀ a : α} (he₀ : (e a₀).val = z₀)
    (ha : a ≠ a₀) : (e a).val ∈ S :=
  mem_of_mem_insert_of_ne (hT (e a).property) fun h ↦ ha (he (Subtype.ext (h.trans he₀.symm)))

/-- If {lean}`f` is injective, {lean}`range f ∩ range g ⊆ {z}`, {lean}`f x₀ = z`, and
{lean}`f x = g y`, then $`x = x_0`. -/
theorem eq_of_apply_eq_of_range_inter_subset_singleton {α β : Sort*} {γ : Type*}
    {f : α → γ} {g : β → γ} (hf : Injective f) {z : γ} {x₀ x : α} {y : β}
    (hfg : range f ∩ range g ⊆ {z}) (hx₀ : f x₀ = z) (h : f x = g y) : x = x₀ :=
  hf ((mem_singleton_iff.mp (hfg ⟨mem_range_self x, h ▸ mem_range_self y⟩)).trans hx₀.symm)

end Function.Injective
