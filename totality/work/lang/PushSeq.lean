/-
  lang/PushSeq — root sequences climb the tower (LGL P2d-0, K7c, Tower.emb and Tower.closed). In an
  AlgClos.Tower whose levels are layer polynomials h_m = g_m ++ [1], a root sequence r of P in level m is carried by
  the fixed embeddings j_m, …, j_(m+d−1) (AlgClos.pushTo, one lang/SeqComp.rootseq_comp step per level) to a root
  sequence of P in every level m + d                                                              (push_rootseq)
  so a polynomial with a root at some level (Tower.closed) has roots at every higher level (closed_above).
    push_rootseq, closed_above
  Lean 4 core plus lang/SeqComp; proofs by hand, no axioms.
-/
import lang.SeqComp

namespace PushSeq

open LibInt (intR)
open NumField (ZP)
open AlgClos (RootSeq Tower pushTo)

/-- **a root sequence at level m gives one at every level m + d, along the fixed embeddings.** -/
theorem push_rootseq (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ)
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (P : ZP) (m : Nat) (r : Nat → ZP)
    (hr : RootSeq ℓ P (T.h m) r) : ∀ d, RootSeq ℓ P (T.h (m + d)) (fun N => pushTo T N m d (r N))
  | 0 => hr
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have he : RootSeq ℓ (T.h (m + d)) (g ++ [intR.one]) (T.j (m + d)) := by
      rw [← hg]
      exact T.emb (m + d)
    have h2 := SeqComp.rootseq_comp ℓ hℓ P (T.h (m + d)) g (fun N => pushTo T N m d (r N)) (T.j (m + d))
      (push_rootseq ℓ hℓ T hmon P m r hr d) he
    rw [← hg] at h2
    exact h2

/-- **a polynomial with a root sequence at some level has one at every level above it.** -/
theorem closed_above (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ)
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (P : ZP) (hP : GalRepW.CoefIrr ℓ P) :
    Exists fun m : Nat => ∀ d, Exists fun r : Nat → ZP => RootSeq ℓ P (T.h (m + d)) r := by
  obtain ⟨m, r, hr⟩ := T.closed P hP
  exact ⟨m, fun d => ⟨_, push_rootseq ℓ hℓ T hmon P m r hr d⟩⟩

end PushSeq

#print axioms PushSeq.push_rootseq
#print axioms PushSeq.closed_above
