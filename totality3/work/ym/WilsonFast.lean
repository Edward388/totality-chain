/-
  ym/WilsonFast — T45, G78i: a kernel-friendly form of the Wilson start cell check. The walk count
  P(n+2k, 0, n) (SU2Haar.P, memoised by the kernel separately for every target n) is replaced by the ballot form
  ch(n+2k, k) − cp(n+2k, k) (GaussCatalan.refl), whose Pascal table is shared by all n:
    PF_eq       PF n k = P (n+2k) 0 n
    WnF_eq      WnF = CertWilson.Wn
    cellOKF_eq  cellOKF = WilsonHeatLR.cellOK          (same Bool, so `decide +kernel` may check either)
  Lean 4 core only, no axioms.
-/
import ym.WilsonHeatLR
import ym.GaussCatalan
import lib.NatSub

namespace WilsonFast

open SU2Haar SU2CharExp GaussCatalan

def PF (n k : Nat) : Nat := ch (n + 2 * k) k - cp (n + 2 * k) k

theorem PF_eq (n k : Nat) : PF n k = P (n + 2 * k) 0 n := by
  show ch (n + 2 * k) k - cp (n + 2 * k) k = _
  rw [← refl (n + 2 * k) k n rfl, LibNatSub.add_sub_r]

def WnF (a b n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (WnF a b n k + PF n k * a ^ (n + 2 * k)) * (b * b * (n + 2 * k + 1) * (n + 2 * k + 2))

theorem WnF_eq (a b n : Nat) : ∀ k, WnF a b n k = CertWilson.Wn a b n k
  | 0 => rfl
  | k + 1 => by
    show (WnF a b n k + PF n k * a ^ (n + 2 * k)) * (b * b * (n + 2 * k + 1) * (n + 2 * k + 2))
      = (CertWilson.Wn a b n k + P (n + 2 * k) 0 n * a ^ (n + 2 * k)) * (b * b * (n + 2 * k + 1) * (n + 2 * k + 2))
    rw [WnF_eq a b n k, PF_eq]

def cellOKF (a1 b1 a2 b2 Kk : Nat) (H : List Nat) : Nat → Bool
  | 0 => true
  | N + 1 => cellOKF a1 b1 a2 b2 Kk H N &&
      Nat.ble (WnF a2 b2 (N + 1) Kk * HeatLadder.coN H N * CertWilson.Dn b1 N Kk)
        (WnF a1 b1 N Kk * HeatLadder.coN H (N + 1) * CertWilson.Dn b2 (N + 1) Kk)

theorem cellOKF_eq (a1 b1 a2 b2 Kk : Nat) (H : List Nat) :
    ∀ N, cellOKF a1 b1 a2 b2 Kk H N = WilsonHeatLR.cellOK a1 b1 a2 b2 Kk H N
  | 0 => rfl
  | N + 1 => by
    show (cellOKF a1 b1 a2 b2 Kk H N &&
      Nat.ble (WnF a2 b2 (N + 1) Kk * HeatLadder.coN H N * CertWilson.Dn b1 N Kk)
        (WnF a1 b1 N Kk * HeatLadder.coN H (N + 1) * CertWilson.Dn b2 (N + 1) Kk))
      = (WilsonHeatLR.cellOK a1 b1 a2 b2 Kk H N &&
      Nat.ble (CertWilson.Wn a2 b2 (N + 1) Kk * HeatLadder.coN H N * CertWilson.Dn b1 N Kk)
        (CertWilson.Wn a1 b1 N Kk * HeatLadder.coN H (N + 1) * CertWilson.Dn b2 (N + 1) Kk))
    rw [cellOKF_eq a1 b1 a2 b2 Kk H N, WnF_eq, WnF_eq]

/-- small sanity check -/
theorem small : cellOKF 1 2 3 4 5 [9, 4, 1] 2 = WilsonHeatLR.cellOK 1 2 3 4 5 [9, 4, 1] 2 := cellOKF_eq 1 2 3 4 5 _ 2

end WilsonFast

#print axioms WilsonFast.PF_eq
#print axioms WilsonFast.WnF_eq
#print axioms WilsonFast.cellOKF_eq
