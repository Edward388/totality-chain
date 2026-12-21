/-
  T330 piece 2267. found/Pnp2267 -- the oracle bound of Pnp2256 gives the no-instance half bound on decoded
  random bits.

  oA is the acceptance test of one block of the oracle verifier, so that the oracle count ocnt is the block
  sum blk of oA (ocnt_blk, by definition). no_half_or: if one of three blocks satisfies its oracle bound
  and each bound is small against the block size (2 b_i <= |els| nb_i), then twice the bit count of the
  decoded flat AND test is at most pow2 of the number of bits. orc_half feeds the three-way bound of
  orc_no (no-instance) into no_half_or: for a no instance and any oracle O close to a low-degree P (at most
  B disagreements), under the three size conditions, the decoded verifier accepts at most half of the
  random bit strings.
    * one_le_pow2f, oA, ocnt_blk, no_half_or, orc_half.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2266

namespace Found.Pnp2267

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv allBits)
open Found.Pnp9 (V pow2)
open Found.Pnp11 (full)
open Found.Pnp2228 (cnt PwNe)
open Found.Pnp2231 (accS)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2244 (MP evM DegLe)
open Found.Pnp2245 (clQ)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2250 (fullU)
open Found.Pnp2252 (Complete eqR)
open Found.Pnp2253 (scr)
open Found.Pnp2255 (btCs)
open Found.Pnp2256 (ocnt orc_no)
open Found.Pnp2239 (tsum)
open Found.Pnp2257 (blk nb and3)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP)
open Found.Pnp2265 (flatA)
open Found.Pnp2266 (gap1 gap2 gap3 half_bits)

variable {R : Type} (K : CRing R)

theorem one_le_pow2f : forall f : Nat, 1 <= 2 ^ f
  | 0 => Nat.le_refl 1
  | f + 1 => Nat.le_trans (one_le_pow2f f) (Nat.le_add_right (2 ^ f) (2 ^ f) |> fun h => by
      show 2 ^ f <= 2 ^ f * 2
      rw [Nat.mul_two]
      exact h)

/-- The acceptance test of one block of the oracle verifier (weight beta, random point rs, direction h). -/
def oA (deq : R -> Bool) (inv : R -> R) (O : List R -> R) (ts : List R) (dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (Pv : List R -> List R -> List R) (beta rs h : List R) : Bool :=
  accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs

theorem ocnt_blk (deq : R -> Bool) (inv : R -> R) (O : List R -> R) (ts els : List R) (F dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (Pv : List R -> List R -> List R) :
    ocnt K deq inv O ts els F dv m cs Pv = blk els m F (fun b r h => cnt (oA K deq inv O ts dv m cs Pv b r h)) := rfl

theorem no_half_or (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R)
    (els : List R) (hc : Complete els) (hp : PwNe els) (f : Nat) (hl : els.length = 2 ^ f)
    (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) (b1 b2 b3 : Nat)
    (horc : blk els m1 F (fun b r h => cnt (A1 b r h)) * els.length <= b1 \/
      blk els m2 F (fun b r h => cnt (A2 b r h)) * els.length <= b2 \/
      blk els m3 F (fun b r h => cnt (A3 b r h)) * els.length <= b3)
    (c1 : 2 * b1 <= els.length * nb els m1 F) (c2 : 2 * b2 <= els.length * nb els m2 F)
    (c3 : 2 * b3 <= els.length * nb els m3 F) :
    2 * Found.Owf1.count (fun w => flatA F m1 m2 m3 A1 A2 A3
        (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) w))
      (allBits (nbits f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))) <=
      pow2 (nbits f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))) := by
  have he : 1 <= els.length := by rw [hl]; exact one_le_pow2f f
  refine half_bits K deq hdeq d els hc hp f hl F m1 m2 m3 A1 A2 A3 ?_
  cases horc with
  | inl h => exact gap1 els he F m1 m2 m3 A1 A2 A3 b1 h c1
  | inr h =>
    cases h with
    | inl h => exact gap2 els he F m1 m2 m3 A1 A2 A3 b2 h c2
    | inr h => exact gap3 els he F m1 m2 m3 A1 A2 A3 b3 h c3

/-- No instance: the decoded oracle verifier accepts at most half of the random bit strings. -/
theorem orc_half (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hpw : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (ps : List (Nat × (Nat × Bool)))
    (hLU : (fullU k W T ps).length <= 2 ^ LU)
    (hno : forall s : V -> Bool, cnfv s (full delta k W T ps) = true -> False)
    (O : List R -> R) (P : MP R (LT + (LW + LK))) (hP : DegLe (R := R) d (LT + (LW + LK)) P) (B : Nat)
    (hB : tsum els (LT + (LW + LK)) (fun x => cnt (!(eqR K deq (O x) (evM K (LT + (LW + LK)) P x)))) <= B)
    (ts : List R) (hdt : Dist ts) (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (Pw Pb Pu : List R -> List R -> List R)
    (dd : R) (f : Nat) (hl : els.length = 2 ^ f)
    (c1 : 2 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK)) * (els.length ^ (LT + (LW + LK)) * (2 * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK)) (LT + (LW + LK)))
    (c2 : 2 * (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK) + (k + (k + k))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * ((famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)).length * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)))
    (c3 : 2 * ((LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) * els.length ^ (LT + (LW + LK)) + els.length ^ LU * (els.length ^ LU * ((famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1).length * (ts.length * B))) * els.length) <= els.length * nb els LU (LT + (LW + LK))) :
    2 * Found.Owf1.count (fun w => flatA (LT + (LW + LK)) (LT + (LW + LK)) (LT + (LW + LK) + (k + (k + k))) LU (oA K deq inv O ts (1 + (d + d)) (LT + (LW + LK)) (btCs K (LT + (LW + LK))) Pb) (oA K deq inv O ts (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k))) (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) Pw) (oA K deq inv O ts (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) Pu)
        (decV (decP dd els) f ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))) w))
      (allBits (nbits f ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))))) <=
      pow2 (nbits f ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK)))))) :=
  no_half_or K deq hdeq dd els hc hpw f hl _ _ _ _ _ _ _ _ _ _
    (orc_no K hK h10 inv hinv deq hdeq els hc hpw delta LT LW LK LU k W T d hT hW hk ps hLU hno O P hP B hB ts hdt hlt hts Pw Pb Pu)
    c1 c2 c3

end Found.Pnp2267

#print axioms Found.Pnp2267.one_le_pow2f
#print axioms Found.Pnp2267.oA
#print axioms Found.Pnp2267.ocnt_blk
#print axioms Found.Pnp2267.no_half_or
#print axioms Found.Pnp2267.orc_half
