/-
  T330 piece 2251. found/Pnp2251 -- the gap theorem for the Cook-Levin CNF of a machine (gap reduction,
  window 5 side, assembled from Pnp2247, Pnp2249, Pnp2250).

  Yes side (tm_gap_yes): if an assignment s satisfies the tableau CNF full delta k W T ps (an accepting run,
  Pnp11, Pnp14), then with the multilinear extension of the computed table tbOf s as reader, the explicit
  honest prover is accepted in the three tests (Boolean value, step windows, units) at every weight and
  random string; the variables of the boundary and acceptance units are in range automatically
  (inRange_bound), the pins by hypothesis. No side (tm_gap_no): if no assignment satisfies the CNF, then for
  every polynomial P with DegLe d over the address variables, one of the three tests accepts few (weight,
  random string) pairs, whatever the prover strategies.
    * inRange_app, inRange_forR, inRange_bound, inRange_full, tm_gap_yes, tm_gap_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2250

namespace Found.Pnp2251

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv allBits)
open Found.Pnp9 (V forR Steps)
open Found.Pnp11 (full)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2228 (PwNe)
open Found.Pnp2231 (accS acnt)
open Found.Pnp2238 (honest)
open Found.Pnp2239 (tsum)
open Found.Pnp2240 (Wb)
open Found.Pnp2242 (tbOf)
open Found.Pnp2243 (sgnI posI S)
open Found.Pnp2244 (MP evM DegLe)
open Found.Pnp2245 (famG)
open Found.Pnp2246 (Bt tbQ)
open Found.Pnp2247 (step_complete_w step_complete_b)
open Found.Pnp2248 (UnitsOK usgn upos)
open Found.Pnp2249 (InRange unit_complete full_sound)
open Found.Pnp2250 (boundU pinU fullU fullU_pos full_iff)

theorem inRange_app (LT LW LK : Nat) (B : List (Bool × V)) : forall A : List (Bool × V),
    InRange LT LW LK A -> InRange LT LW LK B -> InRange LT LW LK (A ++ B)
  | [], _, hb => hb
  | _ :: A, ha, hb => And.intro ha.1 (inRange_app LT LW LK B A ha.2 hb)

theorem inRange_forR (LT LW LK : Nat) (g : Nat -> List (Bool × V)) :
    forall n, (forall i, i < n -> InRange LT LW LK (g i)) -> InRange LT LW LK (forR n g)
  | 0, _ => True.intro
  | n + 1, h => inRange_app LT LW LK _ _ (inRange_forR LT LW LK g n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

theorem inRange_bound (LT LW LK k W T : Nat) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK) :
    InRange LT LW LK (boundU k W T) :=
  inRange_forR LT LW LK _ (T + 1) (fun _ ht => inRange_forR LT LW LK _ k (fun _ hb =>
    And.intro (And.intro (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ht) hT) (And.intro hW (Nat.lt_of_lt_of_le hb hk))) True.intro))

theorem inRange_full (LT LW LK k W T : Nat) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk0 : 0 < k) (hk : k <= 2 ^ LK)
    (ps : List (Nat × (Nat × Bool))) (hp : InRange LT LW LK (pinU ps)) : InRange LT LW LK (fullU k W T ps) :=
  inRange_app LT LW LK _ _ (inRange_bound LT LW LK k W T hT hW hk)
    (And.intro (And.intro hT (And.intro (Nat.lt_of_le_of_lt (Nat.zero_le W) hW) (Nat.lt_of_lt_of_le hk0 hk))) hp)

variable {R : Type} (K : CRing R)

/-- Yes side: an accepting tableau makes the honest prover pass all three tests. -/
theorem tm_gap_yes (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat) (hd1 : 1 <= d)
    (hT0 : 0 < T) (hW0 : 0 < W) (hk0 : 0 < k) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK)
    (ps : List (Nat × (Nat × Bool))) (hp : InRange LT LW LK (pinU ps))
    (pw pb pu : List R) (hdw : Dist pw) (hdb : Dist pb) (hdu : Dist pu)
    (hlw : pw.length = 1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hlb : pb.length = 1 + (d + d) + 1) (hlu : pu.length = 1 + 1 * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (s : V -> Bool) (hs : cnfv s (full delta k W T ps) = true) (beta rs : List R) :
    (rs.length = LT + (LW + LK) + (k + (k + k)) ->
      accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
        (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
          (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)
        (honest K inv pw (LT + (LW + LK) + (k + (k + k)))
          (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
            (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta))
        K.zero rs = true) /\
    (rs.length = LT + (LW + LK) ->
      accS K deq (1 + (d + d)) (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta)
        (honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta))
        K.zero rs = true) /\
    (rs.length = LU ->
      accS K deq (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
        (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps))
          (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)
        (honest K inv pu LU
          (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps))
            (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta))
        K.zero rs = true) := by
  have h := (full_iff s delta k W T ps).1 hs
  exact And.intro
    (fun hr => step_complete_w delta LT LW LK k W T K hK h10 inv hinv deq hdeq d pw hdw hlw hT0 hW0 hk0 hT hW hk s h.1 beta rs hr)
    (And.intro
      (fun hr => step_complete_b K hK h10 inv hinv deq hdeq d hd1 pb hdb hlb _ (tbOf LT LW s) beta rs hr)
      (fun hr => unit_complete K hK h10 inv hinv deq hdeq LT LW LK LU d pu hdu hlu (fullU k W T ps) (fullU_pos k W T ps)
        (inRange_full LT LW LK k W T hT hW hk0 hk ps hp) s h.2 beta rs hr))

/-- No side: without an accepting tableau, every low-degree P fails one of the three tests. -/
theorem tm_gap_no (hK : NoZD K) (h10 : Not (K.one = K.zero))
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hd : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (ps : List (Nat × (Nat × Bool)))
    (hLU : (fullU k W T ps).length <= 2 ^ LU)
    (hno : forall s : V -> Bool, cnfv s (full delta k W T ps) = true -> False)
    (P : MP R (LT + (LW + LK))) (hP : DegLe (R := R) d (LT + (LW + LK)) P)
    (Pw Pb Pu : List R -> List R -> List R) :
    tsum els (LT + (LW + LK)) (fun beta => acnt els (LT + (LW + LK))
        (accS K deq (1 + (d + d)) (LT + (LW + LK)) (Wb K (Bt K (evM K (LT + (LW + LK)) P)) beta) (Pb beta) K.zero)) * els.length <=
      ((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK)))
    \/
    tsum els (LT + (LW + LK) + (k + (k + k))) (fun beta => acnt els (LT + (LW + LK) + (k + (k + k)))
        (accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
          (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
            (evM K (LT + (LW + LK)) P) (k + (k + k) + 1)) beta) (Pw beta) K.zero)) * els.length <=
      ((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) *
        (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k))))
    \/
    tsum els LU (fun beta => acnt els LU
        (accS K deq (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
          (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (evM K (LT + (LW + LK)) P) 1) beta)
          (Pu beta) K.zero)) * els.length <=
      (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) :=
  full_sound K hK h10 deq hdeq els hd delta LT LW LK k W T LU d hT hW hk (fullU k W T ps) hLU P hP
    (fun h1 h2 => hno _ ((full_iff _ delta k W T ps).2 h1 h2)) Pw Pb Pu

end Found.Pnp2251

#print axioms Found.Pnp2251.inRange_app
#print axioms Found.Pnp2251.inRange_forR
#print axioms Found.Pnp2251.inRange_bound
#print axioms Found.Pnp2251.inRange_full
#print axioms Found.Pnp2251.tm_gap_yes
#print axioms Found.Pnp2251.tm_gap_no
