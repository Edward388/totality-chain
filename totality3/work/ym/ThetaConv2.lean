/-
  ym/ThetaConv2 — T45, G78m route (f), part 6c(c): the odd convolution index.  With Q = Y² (half-integer exponents),
  w_i = (i − N) Y^{2|i−N|²} on the box [0, 2N]:
      4 · Σ_{i+l=2p+1} w_i w_l = Y^{|2p+1−2N|²} · Σ_{a+c=p, a+2c+1≤2N} 2 (S² − (2c+1)²) Y^{(2c+1)²},  S = |2p+1−2N|  (convO)
  Tools: anti_oddc (odd antidiagonal = antidiagonal of the pairs (a, a+2c+1)), SignedProd.sprod and rot2.
  Lean 4 core only, no axioms.
-/
import ym.ThetaConv

namespace ThetaConv2

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2 SignedProd ThetaConv

variable {R : Type} (K : DetChain.CRing R)

/-- odd pair sum: gO f a c = f a (a+2c+1) + f (a+2c+1) a -/
def gO (f : Nat → Nat → R) (a c : Nat) : R := K.add (f a (a + 2 * c + 1)) (f (a + 2 * c + 1) a)

theorem gO_shift (f : Nat → Nat → R) (a c : Nat) : gO K (fun j k => f (j + 1) (k + 1)) a c = gO K f (a + 1) c := by
  show K.add (f (a + 1) (a + 2 * c + 1 + 1)) (f (a + 2 * c + 1 + 1) (a + 1))
    = K.add (f (a + 1) (a + 1 + 2 * c + 1)) (f (a + 1 + 2 * c + 1) (a + 1))
  rw [show a + 2 * c + 1 + 1 = a + 1 + 2 * c + 1 by lib_nat]

/-- **odd antidiagonals**: Σ_{j+k=2p+1} f j k = Σ_{a+c=p} gO f a c -/
theorem anti_oddc : ∀ (p : Nat) (f : Nat → Nat → R), anti K f (2 * p + 1) = anti K (fun a c => gO K f a c) p
  | 0, _ => rfl
  | p + 1, f => by
    rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by lib_nat, anti_peel2, anti_oddc p (fun j k => f (j + 1) (k + 1))]
    show _ = K.add (gO K f 0 (p + 1)) (anti K (fun a c => gO K f (a + 1) c) p)
    rw [anti_ext K (fun a c => gO K (fun j k => f (j + 1) (k + 1)) a c) (fun a c => gO K f (a + 1) c)
      (gO_shift K f) p]
    show _ = K.add (K.add (f 0 (0 + 2 * (p + 1) + 1)) (f (0 + 2 * (p + 1) + 1) 0)) _
    rw [show 0 + 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by lib_nat]

def uWo (Y : R) (N a c : Nat) : R :=
  if a + 2 * c + 1 ≤ 2 * N then
    K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (a + (a + 2 * c + 1)) (2 * N) * dist (a + (a + 2 * c + 1)) (2 * N)))
      (K.neg (cN K (dist a (a + 2 * c + 1) * dist a (a + 2 * c + 1))))) (pwR K Y (dist a (a + 2 * c + 1) * dist a (a + 2 * c + 1))))
  else K.zero

theorem gOc_eval (Y : R) (N : Nat) (a c : Nat) :
    K.mul (cN K 4) (gO K (Fc K (K.mul Y Y) N) a c)
      = K.mul (pwR K Y (dist (2 * (a + c) + 1) (2 * N) * dist (2 * (a + c) + 1) (2 * N))) (uWo K Y N a c) := by
  show K.mul (cN K 4) (K.add (K.mul (co K (ws K (K.mul Y Y) N) a) (co K (ws K (K.mul Y Y) N) (a + 2 * c + 1)))
      (K.mul (co K (ws K (K.mul Y Y) N) (a + 2 * c + 1)) (co K (ws K (K.mul Y Y) N) a))) = _
  unfold uWo
  cases Nat.lt_or_ge (a + 2 * c + 1) (2 * N + 1) with
  | inl h =>
    have ha : a < 2 * N + 1 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right a (2 * c)) (Nat.le_succ _)) h
    rw [if_pos (Nat.le_of_lt_succ h), ws_lt K _ N a ha, ws_lt K _ N _ h, ← sprod K a (a + 2 * c + 1) N]
    have pp : K.mul (pwR K (K.mul Y Y) (dist a N * dist a N)) (pwR K (K.mul Y Y) (dist (a + 2 * c + 1) N * dist (a + 2 * c + 1) N))
        = K.mul (pwR K Y (dist (2 * (a + c) + 1) (2 * N) * dist (2 * (a + c) + 1) (2 * N)))
            (pwR K Y (dist a (a + 2 * c + 1) * dist a (a + 2 * c + 1))) := by
      rw [ThetaBound.pw_sq, ThetaBound.pw_sq, ← GKS.pwR_add, ← GKS.pwR_add,
        show 2 * (dist a N * dist a N) + 2 * (dist (a + 2 * c + 1) N * dist (a + 2 * c + 1) N)
          = 2 * (dist a N * dist a N + dist (a + 2 * c + 1) N * dist (a + 2 * c + 1) N) by lib_nat,
        rot2, show a + (a + 2 * c + 1) = 2 * (a + c) + 1 by lib_nat]
    unfold wv X sv
    generalize pwR K (K.mul Y Y) (dist a N * dist a N) = Aq at pp ⊢
    generalize pwR K (K.mul Y Y) (dist (a + 2 * c + 1) N * dist (a + 2 * c + 1) N) = Bq at pp ⊢
    generalize pwR K Y (dist (2 * (a + c) + 1) (2 * N) * dist (2 * (a + c) + 1) (2 * N)) = C at pp ⊢
    generalize pwR K Y (dist a (a + 2 * c + 1) * dist a (a + 2 * c + 1)) = D at pp ⊢
    generalize cN K 4 = f
    generalize cN K (a + 2 * c + 1) = Bc
    generalize cN K a = A
    generalize cN K N = Nn
    rw [show K.mul C (K.mul (AltDiff.two K) (K.mul (K.mul f (K.mul (K.add A (K.neg Nn)) (K.add Bc (K.neg Nn)))) D))
        = K.mul (K.mul (AltDiff.two K) (K.mul f (K.mul (K.add A (K.neg Nn)) (K.add Bc (K.neg Nn))))) (K.mul C D) by lib_ring,
      ← pp]
    unfold AltDiff.two
    lib_ring
  | inr h =>
    rw [if_neg (not_le_of_succ (2 * N) _ h), ws_ge K _ N _ h]
    generalize co K (ws K (K.mul Y Y) N) a = Z
    generalize pwR K Y (dist (2 * (a + c) + 1) (2 * N) * dist (2 * (a + c) + 1) (2 * N)) = P
    generalize cN K 4 = f
    lib_ring

/-- **odd convolution index** -/
theorem convO (Y : R) (N p : Nat) :
    K.mul (cN K 4) (anti K (Fc K (K.mul Y Y) N) (2 * p + 1))
      = K.mul (pwR K Y (dist (2 * p + 1) (2 * N) * dist (2 * p + 1) (2 * N))) (anti K (fun a c => uWo K Y N a c) p) := by
  rw [anti_oddc]
  exact ((anti_diag K (fun _ => cN K 4) (fun a c => gO K (Fc K (K.mul Y Y) N) a c) p).symm.trans
    (anti_ext K _ _ (gOc_eval K Y N) p)).trans
    (anti_diag K (fun t => pwR K Y (dist (2 * t + 1) (2 * N) * dist (2 * t + 1) (2 * N))) (fun a c => uWo K Y N a c) p)

end ThetaConv2

#print axioms ThetaConv2.gO_shift
#print axioms ThetaConv2.anti_oddc
#print axioms ThetaConv2.gOc_eval
#print axioms ThetaConv2.convO
