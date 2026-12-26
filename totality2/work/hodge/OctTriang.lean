/-
  hodge/OctTriang.lean — HODGE goal HC-T1b (P^1 has a C^1 triangulation): the octahedral datum octT
  (hodge/P1OctMap) satisfies every clause of IsTriang 1 [] (stmt/hodgef/Triang): the complex and its vertices
  (hodge/P1Oct), the dimension, smoothness (hodge/OctSmooth) and values in P^1 (hodge/P1OctPt) of each simplex
  map, the face clause (hodge/P1OctFace), the onto clause (hodge/OctOntoP) and uniform injectivity
  (hodge/OctInj). Hence the not-not existence of a triangulation of P^1 (the N = 1 case of TriangNN).
    len_pos       simplices of octK are nonempty
    len_d         (octSig s).d + 1 = s.length
    oct_triang    IsTriang 1 [] octT
    triang_nn1    not not there is a triangulation of P^1
  Lean 4 core plus the modules above. Proofs by hand.
-/
import hodge.OctInj
import hodge.OctOntoP
import hodge.OctSmooth
import hodge.P1OctPt
import hodge.P1OctFace

namespace OctTriang
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap

theorem all_ne : octK.all neNil = true := rfl

theorem len_pos (s : Simp) (hs : s ∈ octK) : s ≠ [] := neNil_sound s (mem_of_all _ all_ne hs)

theorem len_d (s : Simp) (hs : s ∈ octK) : (octSig s).d + 1 = s.length := by
  cases s with
  | nil => exact absurd rfl (len_pos [] hs)
  | cons x xs => rfl

/-- **The octahedron is a C^1 triangulation of P^1.** -/
theorem oct_triang : IsTriang 1 [] octT :=
  ⟨oct_complex, oct_vert,
   fun s hs => ⟨len_d s hs, OctSmooth.oct_smooth s hs, fun t _ => P1OctPt.oct_pt s hs t⟩,
   fun s hs h2 i hi u hu => P1OctFace.oct_face s hs h2 i hi u hu,
   fun z hz e he => OctOntoP.oct_onto z hz e he,
   OctInj.oct_inj_T⟩

/-- **Not not there is a C^1 triangulation of P^1.** -/
theorem triang_nn1 : ¬ ¬ ∃ T : Triang, IsTriang 1 [] T := fun k => k ⟨octT, oct_triang⟩

end OctTriang

#print axioms OctTriang.all_ne
#print axioms OctTriang.len_pos
#print axioms OctTriang.len_d
#print axioms OctTriang.oct_triang
#print axioms OctTriang.triang_nn1
