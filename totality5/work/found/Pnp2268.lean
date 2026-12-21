/-
  T330 piece 2268. found/Pnp2268 -- yes instances: the decoded flat AND verifier accepts every random bit
  string.

  The decoded list has the full length (len_decV). Slicing a flat list of the right length gives a weight,
  a random point of length m and a direction of length F in each block (blk_yes), so if each block test
  accepts every random point and direction of the right lengths, the flat AND test accepts the decoding of
  every bit string (flat_yes). With the honest oracle (the multilinear extension of the tableau of a
  satisfying assignment) and the honest prover tables, orc_yes of Pnp2256 gives exactly that, so for a yes
  instance every random bit string is accepted (orc_all).
    * len_decV, blk_yes, flat_yes, orc_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2267

namespace Found.Pnp2268

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv)
open Found.Pnp9 (V)
open Found.Pnp11 (full)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2238 (honest)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2242 (tbOf)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2245 (famG)
open Found.Pnp2246 (Bt)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2249 (InRange)
open Found.Pnp2250 (pinU fullU)
open Found.Pnp2255 (btCs)
open Found.Pnp2256 (orc_yes)
open Found.Pnp2259 (decV)
open Found.Pnp2260 (decP)
open Found.Pnp2264 (tkR drR len_tk len_dr)
open Found.Pnp2265 (blkA flatA)
open Found.Pnp2267 (oA)

variable {R : Type}

theorem len_decV (dec : List Bool -> R) (b : Nat) : forall (n : Nat) (w : List Bool), (decV dec b n w).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg Nat.succ (len_decV dec b n _)

theorem blk_yes (m F : Nat) (A : List R -> List R -> List R -> Bool)
    (hA : forall b r h, r.length = m -> h.length = F -> A b r h = true) (w : List R) (hw : w.length = (F + m) + m) :
    blkA m A w = true := by
  have h1 : w.length = m + (F + m) := by rw [hw, Nat.add_comm (F + m) m]
  have h2 : (drR m w).length = m + F := by rw [len_dr m (F + m) w h1, Nat.add_comm]
  exact hA _ _ _ (len_tk m F (drR m w) h2) (len_dr m F (drR m w) h2)

theorem flat_yes (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (h1 : forall b r h, r.length = m1 -> h.length = F -> A1 b r h = true)
    (h2 : forall b r h, r.length = m2 -> h.length = F -> A2 b r h = true)
    (h3 : forall b r h, r.length = m3 -> h.length = F -> A3 b r h = true)
    (v : List R) (hv : v.length = ((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) :
    flatA F m1 m2 m3 A1 A2 A3 v = true := by
  have hv' : v.length = (((F + m2) + m2) + ((F + m1) + m1)) + ((F + m3) + m3) := by rw [hv, Nat.add_comm]
  have ht := len_tk _ _ v hv'
  have ht' : (tkR (((F + m2) + m2) + ((F + m1) + m1)) v).length = ((F + m1) + m1) + ((F + m2) + m2) := by
    rw [ht, Nat.add_comm]
  have b1 := blk_yes m1 F A1 h1 _ (len_tk _ _ _ ht')
  have b2 := blk_yes m2 F A2 h2 _ (len_dr _ _ _ ht')
  have b3 := blk_yes m3 F A3 h3 _ (len_dr _ _ v hv')
  show (blkA m1 A1 _ && (blkA m2 A2 _ && blkA m3 A3 _)) = true
  rw [b1, b2, b3]
  rfl

variable (K : CRing R)

/-- Yes instance: with the honest oracle and prover tables every random bit string is accepted. -/
theorem orc_all (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat) (hd1 : 1 <= d)
    (hT0 : 0 < T) (hW0 : 0 < W) (hk0 : 0 < k) (hT : T < 2 ^ LT) (hW : W < 2 ^ LW) (hk : k <= 2 ^ LK)
    (ps : List (Nat × (Nat × Bool))) (hp : InRange LT LW LK (pinU ps))
    (pw pb pu ts : List R) (hdw : Dist pw) (hdb : Dist pb) (hdu : Dist pu) (hdt : Dist ts)
    (hlw : pw.length = 1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hlb : pb.length = 1 + (d + d) + 1) (hlu : pu.length = 1 + 1 * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (s : V -> Bool) (hs : cnfv s (full delta k W T ps) = true)
    (els : List R) (dd : R) (f : Nat) (w : List Bool) :
    flatA (LT + (LW + LK)) (LT + (LW + LK)) (LT + (LW + LK) + (k + (k + k))) LU (oA K deq inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) ts (1 + (d + d)) (LT + (LW + LK)) (btCs K (LT + (LW + LK))) (fun beta => honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta))) (oA K deq inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) ts (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k))) (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) (fun beta => honest K inv pw (LT + (LW + LK) + (k + (k + k))) (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta))) (oA K deq inv (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) ts (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) (fun beta => honest K inv pu LU (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta))) (decV (decP dd els) f ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))) w) = true := by
  refine flat_yes _ _ _ _ _ _ _ ?_ ?_ ?_ _ (len_decV _ _ _ w)
  · exact fun b r h hr hh => (orc_yes K hK h10 inv hinv deq hdeq delta LT LW LK LU k W T d hd1 hT0 hW0 hk0 hT hW hk ps hp
      pw pb pu ts hdw hdb hdu hdt hlw hlb hlu hlt s hs b r h hh).2.1 hr
  · exact fun b r h hr hh => (orc_yes K hK h10 inv hinv deq hdeq delta LT LW LK LU k W T d hd1 hT0 hW0 hk0 hT hW hk ps hp
      pw pb pu ts hdw hdb hdu hdt hlw hlb hlu hlt s hs b r h hh).1 hr
  · exact fun b r h hr hh => (orc_yes K hK h10 inv hinv deq hdeq delta LT LW LK LU k W T d hd1 hT0 hW0 hk0 hT hW hk ps hp
      pw pb pu ts hdw hdb hdu hdt hlw hlb hlu hlt s hs b r h hh).2.2 hr

end Found.Pnp2268

#print axioms Found.Pnp2268.len_decV
#print axioms Found.Pnp2268.blk_yes
#print axioms Found.Pnp2268.flat_yes
#print axioms Found.Pnp2268.orc_all
