/-
  ym/ThetaConv — T45, G78m route (f), part 6c(b): the U(1) convolution of the odd-extended heat weight on the box
  [0, 2N] (a = i − N),  w_i = (i − N) Q^{|i−N|²},  at even index 2p:
      4 · Σ_{i+l=2p} w_i w_l = Q^{2|p−N|²} · Σ_{a+c=p, a+2c≤2N} u_c,
      u_0 = |2a−2N|² − 0,  u_{c} = 2 (|2p−2N|² − |2c|²) Q^{2c²}       (convE)
  i.e. Q^{2d²}(4d² α_W − 4 β_W) with windowed α_W = Σ_{|c|≤W} Q^{2c²}, β_W = Σ c² Q^{2c²}, d = |p − N|.
  Proof: anti_even, the centred pairs (a, a+2c), SignedProd.sprod (4(i−N)(l−N) = |i+l−2N|² − |i−l|²) and dsq.
  Lean 4 core only, no axioms.
-/
import ym.SignedProd

namespace ThetaConv

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2 SignedProd

variable {R : Type} (K : DetChain.CRing R)

/-- signed value i − N -/
def sv (N i : Nat) : R := K.add (cN K i) (K.neg (cN K N))
def wv (Q : R) (N i : Nat) : R := K.mul (sv K N i) (X K Q N i)
def ws (Q : R) (N : Nat) : List R := ListRow.listF (wv K Q N) 0 (2 * N + 1)
def Fc (Q : R) (N j k : Nat) : R := K.mul (co K (ws K Q N) j) (co K (ws K Q N) k)

def uWc (Q : R) (N a : Nat) : Nat → R
  | 0 => if a ≤ 2 * N then K.add (cN K (dist (a + a) (2 * N) * dist (a + a) (2 * N))) (K.neg (cN K (dist a a * dist a a)))
      else K.zero
  | c + 1 => if a + 2 * (c + 1) ≤ 2 * N then
      K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (a + (a + 2 * (c + 1))) (2 * N) * dist (a + (a + 2 * (c + 1))) (2 * N)))
        (K.neg (cN K (dist a (a + 2 * (c + 1)) * dist a (a + 2 * (c + 1)))))) (pwR K Q (2 * ((c + 1) * (c + 1)))))
      else K.zero

theorem lenw (Q : R) (N : Nat) : (ws K Q N).length = 2 * N + 1 := ThetaDup2.len_listF' _ _ _

theorem ws_lt (Q : R) (N j : Nat) (h : j < 2 * N + 1) : co K (ws K Q N) j = wv K Q N j := by
  show co K (ListRow.listF (wv K Q N) 0 (2 * N + 1)) j = _
  rw [ListRow.co_listF K _ _ _ _ h, Nat.zero_add]

theorem ws_ge (Q : R) (N j : Nat) (h : 2 * N + 1 ≤ j) : co K (ws K Q N) j = K.zero :=
  co_ge' K _ j (by rw [lenw]; exact h)

/-- **centred pair values**: 4 gE(Fc) a c = Q^{2|a+c−N|²} uWc a c -/
theorem gEc_eval (Q : R) (N : Nat) : ∀ a c, K.mul (cN K 4) (gE K (Fc K Q N) a c)
    = K.mul (pwR K Q (2 * (dist (a + c) N * dist (a + c) N))) (uWc K Q N a c)
  | a, 0 => by
    show K.mul (cN K 4) (K.mul (co K (ws K Q N) a) (co K (ws K Q N) a))
      = K.mul (pwR K Q (2 * (dist (a + 0) N * dist (a + 0) N)))
          (if a ≤ 2 * N then K.add (cN K (dist (a + a) (2 * N) * dist (a + a) (2 * N))) (K.neg (cN K (dist a a * dist a a)))
            else K.zero)
    rw [Nat.add_zero]
    cases Nat.lt_or_ge a (2 * N + 1) with
    | inl h =>
      rw [if_pos (Nat.le_of_lt_succ h), ws_lt K Q N a h, ← sprod K a a N]
      unfold wv X sv
      generalize dist a N = d
      rw [show 2 * (d * d) = d * d + d * d by lib_nat, GKS.pwR_add]
      generalize pwR K Q (d * d) = P
      generalize cN K 4 = f
      generalize cN K a = A
      generalize cN K N = B
      lib_ring
    | inr h =>
      rw [if_neg (not_le_of_succ (2 * N) a h), ws_ge K Q N a h]
      generalize pwR K Q (2 * (dist a N * dist a N)) = P
      generalize cN K 4 = f
      lib_ring
  | a, c + 1 => by
    show K.mul (cN K 4) (K.add (K.mul (co K (ws K Q N) a) (co K (ws K Q N) (a + 2 * (c + 1))))
        (K.mul (co K (ws K Q N) (a + 2 * (c + 1))) (co K (ws K Q N) a)))
      = K.mul (pwR K Q (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N)))
          (if a + 2 * (c + 1) ≤ 2 * N then
            K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (a + (a + 2 * (c + 1))) (2 * N) * dist (a + (a + 2 * (c + 1))) (2 * N)))
              (K.neg (cN K (dist a (a + 2 * (c + 1)) * dist a (a + 2 * (c + 1)))))) (pwR K Q (2 * ((c + 1) * (c + 1)))))
          else K.zero)
    cases Nat.lt_or_ge (a + 2 * (c + 1)) (2 * N + 1) with
    | inl h =>
      have ha : a < 2 * N + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a _) h
      rw [if_pos (Nat.le_of_lt_succ h), ws_lt K Q N a ha, ws_lt K Q N _ h, ← sprod K a (a + 2 * (c + 1)) N]
      have pp : K.mul (pwR K Q (dist a N * dist a N)) (pwR K Q (dist (a + 2 * (c + 1)) N * dist (a + 2 * (c + 1)) N))
          = K.mul (pwR K Q (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N))) (pwR K Q (2 * ((c + 1) * (c + 1)))) := by
        rw [← GKS.pwR_add, ← GKS.pwR_add, dsq a (c + 1) N]
      unfold wv X sv
      generalize pwR K Q (dist a N * dist a N) = Aq at pp ⊢
      generalize pwR K Q (dist (a + 2 * (c + 1)) N * dist (a + 2 * (c + 1)) N) = Bq at pp ⊢
      generalize pwR K Q (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N)) = C at pp ⊢
      generalize pwR K Q (2 * ((c + 1) * (c + 1))) = D at pp ⊢
      generalize cN K 4 = f
      generalize cN K (a + 2 * (c + 1)) = Bc
      generalize cN K a = A
      generalize cN K N = Nn
      rw [show K.mul C (K.mul (AltDiff.two K) (K.mul (K.mul f (K.mul (K.add A (K.neg Nn)) (K.add Bc (K.neg Nn)))) D))
          = K.mul (K.mul (AltDiff.two K) (K.mul f (K.mul (K.add A (K.neg Nn)) (K.add Bc (K.neg Nn))))) (K.mul C D) by lib_ring,
        ← pp]
      unfold AltDiff.two
      lib_ring
    | inr h =>
      rw [if_neg (not_le_of_succ (2 * N) _ h), ws_ge K Q N _ h]
      generalize co K (ws K Q N) a = Z
      generalize pwR K Q (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N)) = P
      generalize cN K 4 = f
      lib_ring

/-- **even convolution index**: 4 Σ_{i+l=2p} w_i w_l = Q^{2|p−N|²} Σ_{a+c=p} uWc a c -/
theorem convE (Q : R) (N p : Nat) :
    K.mul (cN K 4) (anti K (Fc K Q N) (2 * p))
      = K.mul (pwR K Q (2 * (dist p N * dist p N))) (anti K (fun a c => uWc K Q N a c) p) := by
  rw [anti_even]
  exact ((anti_diag K (fun _ => cN K 4) (fun a c => gE K (Fc K Q N) a c) p).symm.trans
    (anti_ext K _ _ (gEc_eval K Q N) p)).trans
    (anti_diag K (fun t => pwR K Q (2 * (dist t N * dist t N))) (fun a c => uWc K Q N a c) p)

end ThetaConv

#print axioms ThetaConv.lenw
#print axioms ThetaConv.ws_lt
#print axioms ThetaConv.ws_ge
#print axioms ThetaConv.gEc_eval
#print axioms ThetaConv.convE
