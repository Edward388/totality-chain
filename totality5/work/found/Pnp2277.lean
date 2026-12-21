/-
  T330 piece 2277. found/Pnp2277 -- the yes side on the proof bit string.

  For a yes instance (a satisfying assignment of the Cook-Levin formula), the proof bit string piF made of
  the oracle table of the multilinear extension of the tableau, the three blocks of honest prover tables
  and any padding makes the decoded flat AND verifier accept every random bit string (pi_yes): each block
  on the proof bit string accepts because the honest block accepts (blk_ok with the three parts of orc_yes),
  the oracle read is the honest oracle at points of the oracle length (rd_tab_app) and the prover lists are
  read after their offsets (dr_o1, dr_o2, dr_o3). The verifier blocks are oA of the oracle read from the
  proof and the prover lists read from the proof (ablk_eq, by definition), so the no side is orc_half with
  these oracle and prover lists.
    * ablk_eq, pi_yes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2276

namespace Found.Pnp2277

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv allBits)
open Found.Pnp9 (V)
open Found.Pnp11 (full)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2238 (honest)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2242 (drL tbOf)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2245 (famG)
open Found.Pnp2246 (Bt)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2249 (InRange)
open Found.Pnp2250 (pinU fullU)
open Found.Pnp2252 (Complete)
open Found.Pnp2255 (btCs)
open Found.Pnp2256 (orc_yes)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP sR)
open Found.Pnp2265 (flatA)
open Found.Pnp2267 (oA)
open Found.Pnp2268 (len_decV)
open Found.Pnp2270 (rdT)
open Found.Pnp2273 (rd_tab_app)
open Found.Pnp2274 (Lsec rdPv)
open Found.Pnp2276 (piF Ablk dr_o1 dr_o2 dr_o3 flat_yesB blk_ok)

variable {R : Type} (K : CRing R)

theorem ablk_eq (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (pi : List Bool) :
    Ablk K deq inv d els f ts o dv m cs pi =
      oA K deq inv (rdT K deq d els f pi) ts dv m cs (fun beta => rdPv K deq d els f m (dv + 1) (drL o pi) beta) := rfl

/-- Yes instance: the honest proof bit string is accepted by every random bit string. -/
theorem pi_yes (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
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
    (els : List R) (hc : Complete els) (dd : R) (f : Nat) (hl : els.length = 2 ^ f) (pad : List Bool) (w : List Bool) :
    flatA (LT + (LW + LK)) (LT + (LW + LK)) (LT + (LW + LK) + (k + (k + k))) LU
      (Ablk K deq inv dd els f ts (2 ^ nbits f (LT + (LW + LK)) * f) (1 + (d + d)) (LT + (LW + LK)) (btCs K (LT + (LW + LK))) (piF K deq dd els f (LT + (LW + LK)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (LT + (LW + LK)) ((1 + (d + d)) + 1) (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) LU ((1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + 1) (fun beta => honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta)) (fun beta => honest K inv pw (LT + (LW + LK) + (k + (k + k))) (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)) (fun beta => honest K inv pu LU (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)) pad))
      (Ablk K deq inv dd els f ts (sR (fun i => Lsec f (LT + (LW + LK)) ((1 + (d + d)) + 1) (0 + i)) (LT + (LW + LK)) + (2 ^ nbits f (LT + (LW + LK)) * f)) (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k))) (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) (piF K deq dd els f (LT + (LW + LK)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (LT + (LW + LK)) ((1 + (d + d)) + 1) (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) LU ((1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + 1) (fun beta => honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta)) (fun beta => honest K inv pw (LT + (LW + LK) + (k + (k + k))) (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)) (fun beta => honest K inv pu LU (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)) pad))
      (Ablk K deq inv dd els f ts (sR (fun i => Lsec f (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) (0 + i)) (LT + (LW + LK) + (k + (k + k))) + (sR (fun i => Lsec f (LT + (LW + LK)) ((1 + (d + d)) + 1) (0 + i)) (LT + (LW + LK)) + (2 ^ nbits f (LT + (LW + LK)) * f))) (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) (piF K deq dd els f (LT + (LW + LK)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (LT + (LW + LK)) ((1 + (d + d)) + 1) (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) LU ((1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + 1) (fun beta => honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta)) (fun beta => honest K inv pw (LT + (LW + LK) + (k + (k + k))) (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)) (fun beta => honest K inv pu LU (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)) pad))
      (decV (decP dd els) f ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))) w) = true := by
  have hO : forall x : List R, x.length = (LT + (LW + LK)) -> rdT K deq dd els f (piF K deq dd els f (LT + (LW + LK)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (LT + (LW + LK)) ((1 + (d + d)) + 1) (LT + (LW + LK) + (k + (k + k))) ((1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + 1) LU ((1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + 1) (fun beta => honest K inv pb (LT + (LW + LK)) (Wb K (Bt K (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))) beta)) (fun beta => honest K inv pw (LT + (LW + LK) + (k + (k + k))) (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) (k + (k + k) + 1)) beta)) (fun beta => honest K inv pu LU (Wb K (famG K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)) pad) x = (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) x := fun x hx =>
    rd_tab_app K deq hdeq dd els hc f hl (LT + (LW + LK)) _ x hx _
  have Y := fun b r h (hh : h.length = (LT + (LW + LK))) => orc_yes K hK h10 inv hinv deq hdeq delta LT LW LK LU k W T d hd1 hT0 hW0 hk0 hT hW hk ps hp
    pw pb pu ts hdw hdb hdu hdt hlw hlb hlu hlt s hs b r h hh
  refine flat_yesB _ _ _ _ _ _ _ ?_ ?_ ?_ _ (len_decV _ _ _ w)
  · exact blk_ok K deq hdeq inv dd els hc f hl (LT + (LW + LK)) ts _ _ hO _ _ _ _ _ _
      (dr_o1 K deq hdeq dd els hc f hl _ _ _ _ _ _ _ _ _ _ _ pad) (fun b r h _ hr hh => (Y b r h hh).2.1 hr)
  · exact blk_ok K deq hdeq inv dd els hc f hl (LT + (LW + LK)) ts _ _ hO _ _ _ _ _ _
      (dr_o2 K deq hdeq dd els hc f hl _ _ _ _ _ _ _ _ _ _ _ pad) (fun b r h _ hr hh => (Y b r h hh).1 hr)
  · exact blk_ok K deq hdeq inv dd els hc f hl (LT + (LW + LK)) ts _ _ hO _ _ _ _ _ _
      (dr_o3 K deq hdeq dd els hc f hl _ _ _ _ _ _ _ _ _ _ _ pad) (fun b r h _ hr hh => (Y b r h hh).2.2 hr)

end Found.Pnp2277

#print axioms Found.Pnp2277.ablk_eq
#print axioms Found.Pnp2277.pi_yes
