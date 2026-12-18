/-
  hodge/LoSeq.lean — HODGE goal HC-T1c-e5 (the lower case for sequences): hodge/LoSplitU.lo_splitU gives one
  direction d and one parameter r, depending only on (b, u, e, E0), with P(r) within angle e of every z that is
  close to (b u, b) and has E(z) >= E0; for a sequence z(n) satisfying both from N0 on, the lines of z(n) and of
  the constant point P(r) make an angle at most e in the limit (the form of hodge/UpCase.up_case).
    lo_seq    the statement (hodge/AngMono.ang_from)
  Lean 4 core plus hodge/LoSplitU, hodge/AngMono. Proofs by hand.
-/
import hodge.LoSplitU
import hodge.AngMono

namespace LoSeq
open Open.HodgeF LibRat Open.RQ P1OctBox OctBis LoSplitU

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **Lower case for a sequence.** -/
theorem lo_seq (b u : GQ) (e E0 : Q) (he : ratPos.nn e)
    (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (LoWedge.nd u))))
    (hE0n : ratPos.nn E0) (hE0 : E0 ≠ zeroQ) (z0 z1 : CR) (N0 : Nat)
    (H1 : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
        (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub (z0 n) (gmul b u))) (gnorm2 (gsub (z1 n) b)))))))
    (H2 : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n)))) (N E0))) :
    ∃ (d : GQ) (r : Q), LoWedge.nd d = ratR.one ∧ ratPos.nn r ∧
      ratPos.nn (A (invQ (A (absQ d.1) (absQ d.2))) (N r)) ∧
      M (A (absQ d.1) (absQ d.2)) (invQ (A (absQ d.1) (absQ d.2))) = ratR.one ∧
      AngleLe [z0, z1] [P1OctMap.cst (M (fn (A (absQ d.1) (absQ d.2)) r) d.1,
          N (M (fn (A (absQ d.1) (absQ d.2)) r) d.2)),
        P1OctMap.cst (fd (A (absQ d.1) (absQ d.2)) r, ratR.zero)] e := by
  obtain ⟨d, r, h1, h2, h3, h4, hall⟩ := lo_splitU b u e E0 hL hE0n hE0
  exact ⟨d, r, h1, h2, h3, h4,
    AngMono.ang_from z0 z1 _ _ e he N0 (fun n hn => hall (z0 n) (z1 n) (H1 n hn) (H2 n hn))⟩

end LoSeq

#print axioms LoSeq.lo_seq
