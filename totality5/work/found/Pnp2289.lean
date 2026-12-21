/-
  T330 piece 2289. found/Pnp2289 -- the no side of the bitwise verifier with the fourth block.

  Qb4 is the bitwise verifier with a fourth test: the flat AND of the three bitwise blocks on the first N3 decoded
  field points and a fourth test T4 pi (any test that may read the proof) on the remaining N4 points. The bitwise
  blocks are the block tests with the oracle rdTb pi and the prover lists rdPb pi at the offsets o1, o2, o3, so
  for every proof string pi the count of the random bit strings on which Qb4 accepts is the count of Pnp2284.r1_orc
  with O = rdTb pi, T4 = T4 pi and the prover lists of pi (qb4_no): when the formula is unsatisfiable and window 4's
  dichotomy holds for the oracle read from pi, Qb4 accepts on at most half of the random bit strings, for every pi.
    * Qb4, qb4_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2288
import found.Pnp2284

namespace Found.Pnp2289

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
open Found.Pnp2239 (tsum tsum_mono_len tsum_mul_r tsum_const)
open Found.Pnp2257 (blk nb and3 tsum_eq_len)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP dec_exact)
open Found.Pnp2264 (tkR drR tkR_app drR_app tsum_split)
open Found.Pnp2265 (flatA and3_flat count_sumN)
open Found.Pnp2266 (gap1 gap2 gap3 pw_add pow2_nbits)
open Found.Pnp2267 (oA one_le_pow2f)
open Found.Pnp2252 (Complete)
open Found.Pnp2260 (decP)
open Found.Pnp2278 (rdTb)
open Found.Pnp2280 (rdPb Abb)
open Found.Pnp2284 (flat4 r1_orc)

variable {R : Type}

/-- The bitwise verifier with a fourth test on the last N4 decoded points. -/
def Qb4 (K : CRing R) (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R))) (N3 N4 : Nat)
    (T4 : List Bool -> List R -> Bool) (r pi : List Bool) : Bool :=
  flat4 N3 (T4 pi) F m1 m2 m3 (Abb K deq inv d els f ts o1 dv1 m1 cs1 pi) (Abb K deq inv d els f ts o2 dv2 m2 cs2 pi)
    (Abb K deq inv d els f ts o3 dv3 m3 cs3 pi) (decV (decP d els) f (N4 + N3) r)

/-- For every proof string, the bitwise verifier with the fourth block accepts on at most half of the random bits. -/
theorem qb4_no (K : CRing R) (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hpw : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (ps : List (Nat × (Nat × Bool)))
    (hLU : (fullU k W T ps).length <= 2 ^ LU)
    (hno : forall s : V -> Bool, cnfv s (full delta k W T ps) = true -> False)
    (dd : R) (f : Nat) (hl : els.length = 2 ^ f)
    (B : Nat) (N4 : Nat) (T4 : List Bool -> List R -> Bool) (o1 o2 o3 : Nat) (pi : List Bool)
    (hdich : (exists P : MP R (LT + (LW + LK)), DegLe (R := R) d (LT + (LW + LK)) P /\
      tsum els (LT + (LW + LK)) (fun x => cnt (!(eqR K deq (rdTb K deq dd els f pi x) (evM K (LT + (LW + LK)) P x)))) <= B) \/
      2 * tsum els N4 (fun v => cnt (T4 pi v)) <= els.length ^ N4)
    (ts : List R) (hdt : Dist ts) (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (c1 : 2 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK)) * (els.length ^ (LT + (LW + LK)) * (2 * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK)) (LT + (LW + LK)))
    (c2 : 2 * (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK) + (k + (k + k))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * ((famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)).length * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)))
    (c3 : 2 * ((LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) * els.length ^ (LT + (LW + LK)) + els.length ^ LU * (els.length ^ LU * ((famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1).length * (ts.length * B))) * els.length) <= els.length * nb els LU (LT + (LW + LK))) :
    2 * Found.Owf1.count (fun w => Qb4 K deq inv dd els f ts (LT + (LW + LK)) o1 (1 + (d + d)) (LT + (LW + LK)) o2 (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k))) o3 (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU (btCs K (LT + (LW + LK))) (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))) N4 T4 w pi)
      (allBits (nbits f (N4 + ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK)))))))) <= pow2 (nbits f (N4 + ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))))) :=
  r1_orc K hK h10 inv hinv deq hdeq els hc hpw delta LT LW LK LU k W T d hT hW hk ps hLU hno (rdTb K deq dd els f pi) B N4 (T4 pi)
    hdich ts hdt hlt hts (rdPb K deq dd els f (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) o2 pi) (rdPb K deq dd els f (LT + (LW + LK)) ((1 + (d + d)) + 1) o1 pi)
    (rdPb K deq dd els f LU ((1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + 1) o3 pi) dd f hl c1 c2 c3

end Found.Pnp2289

#print axioms Found.Pnp2289.Qb4
#print axioms Found.Pnp2289.qb4_no
