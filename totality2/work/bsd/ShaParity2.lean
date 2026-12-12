/-
  bsd/ShaParity2.lean — T39 cycle 187: Ш_an against Monsky's 2-Selmer rank, all rank-0 squarefree 801 ≤ n ≤ 1000.

  Lean 4 core plus bsd/MonskyCheck (s2), rfl. For the 50 squarefree n in 801–1000 of computed analytic rank 0,
  the table lists (n, s₂(n), j) with #Ш_an(E_n) = j² (NUMERIC_BSD_CONGRUENT5.jsonl, rounded; the float values are
  within 10⁻⁶ of these squares). Checked as in ShaParity:
    s2_ok        s₂(n) is Monsky's 2-Selmer rank, recomputed here for every n
    sha_parity   s₂ = 0 ⇒ #Ш_an odd;   2^{s₂} ∣ #Ш_an
  Observed (s₂, #Ш_an): (0, 1) 22, (0, 9) 6, (0, 25) 3, (0, 81) 1, (2, 4) 11, (2, 16) 7.
-/
import bsd.MonskyCheck

namespace ShaParity2
open MonskyCheck

def tbl : List (Nat × Nat × Nat) := [(802, 2, 4), (803, 0, 1), (809, 2, 4), (811, 0, 1), (817, 0, 1), (818, 2, 2), (826, 0, 1), (827, 0, 1), (834, 0, 1), (835, 0, 1), (842, 0, 3), (843, 0, 1), (849, 0, 3), (851, 0, 1), (857, 2, 4), (858, 0, 1), (859, 0, 5), (865, 2, 2), (874, 0, 1), (881, 2, 4), (883, 0, 3), (897, 2, 2), (898, 2, 4), (899, 0, 1), (906, 0, 1), (907, 0, 9), (913, 0, 3), (914, 2, 2), (921, 0, 1), (922, 0, 1), (923, 0, 3), (929, 2, 2), (930, 0, 1), (937, 2, 2), (938, 2, 2), (939, 2, 4), (946, 0, 1), (947, 0, 5), (953, 2, 4), (955, 2, 2), (962, 0, 1), (969, 0, 1), (970, 0, 1), (971, 0, 5), (977, 2, 2), (978, 0, 3), (979, 2, 2), (986, 0, 1), (993, 0, 1), (994, 2, 2)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem s2_ok : tbl.all (fun (n, k, _) => Nat.beq (s2 n) k) = true := rfl

set_option maxRecDepth 200000 in
theorem sha_parity : tbl.all (fun (_, k, j) =>
    Nat.beq ((j * j) % (2 ^ k)) 0 && (!(Nat.beq k 0) || Nat.beq ((j * j) % 2) 1)) = true := rfl

set_option maxRecDepth 200000 in
theorem count : tbl.length = 50 := rfl

end ShaParity2

#print axioms ShaParity2.s2_ok
#print axioms ShaParity2.sha_parity
#print axioms ShaParity2.count
