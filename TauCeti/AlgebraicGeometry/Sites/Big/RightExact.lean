/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact
public import TauCeti.AlgebraicGeometry.Sites.Big.LocallySurjective
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness in the middle of big-site modules, locally

Let $`S` be a scheme and $`F' \longrightarrow F \longrightarrow F'' \longrightarrow 0` a right exact
sequence of $`\mathcal{O}_S`-modules. This file proves that a section of $`F^a` over an $`S`-scheme
$`T` whose image in $`F''^a` vanishes comes from $`F'^a` locally on $`T`, for the Zariski topology
on the big site {forward_lean}`CategoryTheory.Over (S : AlgebraicGeometry.Scheme)`
({forward}`AlgebraicGeometry.Scheme.Modules.imageSieve_bigPresheafFunctor_map_mem_of_exact`), hence
for every finer topology. Together with the local surjectivity of $`F^a \longrightarrow F''^a`
({name}`AlgebraicGeometry.Scheme.Modules.isLocallySurjective_bigPresheafFunctor_map`), this local
lifting of kernel sections is an ingredient of the right exactness of $`F \mapsto F^a`. No
quasi-coherence hypothesis is used.

For an $`S`-scheme $`(T, h)`, the pullback $`h^*` carries the right exact sequence to a right exact
sequence $`h^* F' \longrightarrow h^* F \longrightarrow h^* F''` of $`\mathcal{O}_T`-modules
({name}`AlgebraicGeometry.Scheme.Modules.exact_map_pullback`), in which a section killed by the
second map lifts near every point ({name}`AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_exact`).
The opens of $`T` on which the section lifts form a Zariski covering of $`(T, h)` by $`S`-schemes
({name}`AlgebraicGeometry.Scheme.Modules.imageSieve_bigPresheafFunctor_map_mem_of_forall_exists`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.imageSieve_bigPresheafFunctor_map_mem_of_exact`: for a
  right exact sequence $`F' \longrightarrow F \longrightarrow F'' \longrightarrow 0` of
  $`\mathcal{O}_S`-modules, a section of $`F^a` killed by $`F^a \longrightarrow F''^a` lifts to
  $`F'^a` locally for the Zariski topology on
  {forward_lean}`CategoryTheory.Over (S : AlgebraicGeometry.Scheme)`;
  {forward}`AlgebraicGeometry.Scheme.Modules.imageSieve_bigPresheafFunctor_map_mem_of_exact_of_le`
  for finer topologies.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- *Exactness in the middle of $`F \mapsto F^a`.* For an exact sequence
$`F' \longrightarrow F \longrightarrow F''` of $`\mathcal{O}_S`-modules whose second map is an
epimorphism, a section {lean}`s` of $`F^a` over an {lean}`S`-scheme {lean}`T` with image zero in
$`F''^a` comes from $`F'^a` locally on {lean}`T` for the Zariski topology: its image sieve under
$`F'^a \longrightarrow F^a` is a Zariski covering sieve of {lean}`T` in {lean}`Over S`. -/
theorem imageSieve_bigPresheafFunctor_map_mem_of_exact {S : Scheme.{u}}
    {K : ShortComplex S.Modules} (hK : K.Exact) [Epi K.g] {T : Over S}
    (s : Γ((pullback T.hom).obj K.X₂, ⊤)) (hs : ((pullback T.hom).map K.g).app ⊤ s = 0) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map ((bigPresheafFunctor S).map K.f))
      (U := T) s ∈ (zariskiTopology.over S) T :=
  imageSieve_bigPresheafFunctor_map_mem_of_forall_exists K.f s fun x ↦
    exists_app_eq_of_exact (exact_map_pullback T.hom hK) s hs (Set.mem_univ x)

/-- Exactness in the middle of $`F \mapsto F^a` holds locally for every topology on schemes finer
than the Zariski topology, such as the étale, fppf and fpqc topologies. -/
theorem imageSieve_bigPresheafFunctor_map_mem_of_exact_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {S : Scheme.{u}} {K : ShortComplex S.Modules} (hK : K.Exact)
    [Epi K.g] {T : Over S} (s : Γ((pullback T.hom).obj K.X₂, ⊤))
    (hs : ((pullback T.hom).map K.g).app ⊤ s = 0) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map ((bigPresheafFunctor S).map K.f))
      (U := T) s ∈ (J.over S) T :=
  GrothendieckTopology.over_mono hJ S T (imageSieve_bigPresheafFunctor_map_mem_of_exact hK s hs)

end AlgebraicGeometry.Scheme.Modules
