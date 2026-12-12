/-
  hodge/G479cQProof.lean — T41: proof of the rational Fermat statement Open.Hodge.G479cQ (stmt/HodgeQ): every
  orbit representative at m = 140 and m = 144 is rationally algebraic. Representatives in the integral span
  use k = 1 (hodge/G479cCert140, G479cCert144); the 17 representatives whose class has order 2 in the quotient by
  the span (a2_stdm 32017230: 2·c in the span, c not) use k = 2 (hodge/G479cDbl140, G479cDbl144).
    allL, of_allL, p140, p144, g479cQ
  Lean 4 core plus stmt/HodgeQ and the certificate files.
-/
import stmt.HodgeQ
import hodge.G479cCert140
import hodge.G479cCert144
import hodge.G479cDbl140
import hodge.G479cDbl144

namespace G479cQProof
open AlgStd Open.Hodge

/-- Every element of the list satisfies P. -/
def allL (P : List Nat → Prop) : List (List Nat) → Prop
  | [] => True
  | c :: r => P c ∧ allL P r

theorem of_allL (P : List Nat → Prop) : ∀ L, allL P L → ∀ c, c ∈ L → P c
  | [], _, _, h => nomatch h
  | _ :: r, ⟨hx, hr⟩, _, h => match h with
    | List.Mem.head _ => hx
    | List.Mem.tail _ h' => of_allL P r hr _ h'

theorem p140 : allL (fun c => ∃ k, 0 < k ∧ AlgStd 140 (rep k c)) reps140 :=
  ⟨⟨1, Nat.succ_pos 0, G479cCert140C0.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert140C1.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert140C2.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl140C0.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert140C4.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert140C5.mem⟩,
    trivial⟩⟩⟩⟩⟩⟩

theorem p144 : allL (fun c => ∃ k, 0 < k ∧ AlgStd 144 (rep k c)) reps144 :=
  ⟨⟨1, Nat.succ_pos 0, G479cCert144C0.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C1.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C2.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C3.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C4.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C5.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C6.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C7.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C0.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C9.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C10.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C1.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C12.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C2.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C3.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C15.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C16.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C4.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C18.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C19.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C20.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C21.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C22.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C23.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C5.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C25.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C6.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C27.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C28.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C7.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C30.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C31.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C8.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C9.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C34.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C35.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C36.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C10.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C38.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C11.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C40.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C12.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C42.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C13.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C44.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C14.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C46.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C47.mem⟩,
    ⟨⟨1, Nat.succ_pos 0, G479cCert144C48.mem⟩,
    ⟨⟨2, Nat.succ_pos 1, G479cDbl144C15.mem⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Open.Hodge.G479cQ.** -/
theorem g479cQ : G479cQ := ⟨of_allL _ reps140 p140, of_allL _ reps144 p144⟩

end G479cQProof

#print axioms G479cQProof.of_allL
#print axioms G479cQProof.p140
#print axioms G479cQProof.p144
#print axioms G479cQProof.g479cQ
