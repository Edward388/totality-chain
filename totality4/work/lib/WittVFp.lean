/-
  lib/WittVFp.lean — T46 shared library: V F = F V = p on Witt vectors over a commutative ring with p = 0
  (lib/WittFVp, lib/WittFrobP).
    fv_comm_charp     F(V x) = V(F x)
    vf_charp          p · x = V(F x)
    pW_charp          p · x = (0, x_0^p, x_1^p, …)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFrobP

namespace LibWittVFp
open DetChain LibRing LibRingHm LibWittVT LibWittF LibWittFVp LibWittFrobP LibZp

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S) (hc : castN L (k + 2) = L.zero)

include hc in
/-- **F V = V F in characteristic p.** -/
theorem fv_comm_charp (x : Nat → S) (n : Nat) : Fw hp L (vsh L x) n = vsh L (Fw hp L x) n := by
  rw [fw_charp hp L hc]
  cases n with
  | zero => exact LibWittVT.pw_zero_pos L (k + 2) (Nat.zero_lt_succ _)
  | succ n => exact (fw_charp hp L hc x n).symm

include hc in
/-- **p = V F in characteristic p.** -/
theorem vf_charp (x : Nat → S) (n : Nat) : pW hp L x n = vsh L (Fw hp L x) n :=
  (fw_vsh hp L x n).symm.trans (fv_comm_charp hp L hc x n)

include hc in
theorem pW_charp (x : Nat → S) (n : Nat) : pW hp L x n = vsh L (fun i => pw L (x i) (k + 2)) n := by
  rw [vf_charp hp L hc]
  cases n with
  | zero => rfl
  | succ n => exact fw_charp hp L hc x n

end LibWittVFp

#print axioms LibWittVFp.fv_comm_charp
#print axioms LibWittVFp.vf_charp
#print axioms LibWittVFp.pW_charp
